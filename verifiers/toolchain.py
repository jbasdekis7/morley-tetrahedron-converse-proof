"""Locate a C compiler and build the integer checkers as shared libraries.

The checkers are plain C with 64-bit integers (and `__int128` in the widened engine), so any recent
clang or gcc for a 64-bit target works. On Windows the clang shipped with the Lean toolchain is used
when no compiler is on PATH; it has no C runtime, so the libraries are linked freestanding there.
"""
import hashlib
import os
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
BUILD = HERE / ".build"
WINDOWS = sys.platform == "win32"
SUFFIX = ".dll" if WINDOWS else (".dylib" if sys.platform == "darwin" else ".so")

TRAPS_CLANG = ["-fsanitize=signed-integer-overflow,integer-divide-by-zero,shift,bounds,float-cast-overflow,pointer-overflow",
               "-fsanitize-trap=all"]
EXTRA_TRAPS_CLANG = ["-fsanitize=alignment,object-size,float-divide-by-zero"]
TRAPS_GCC = ["-fsanitize=signed-integer-overflow,integer-divide-by-zero,shift,bounds",
             "-fsanitize-undefined-trap-on-error"]


def find_compiler():
    """Return (path, family) with family 'clang' or 'gcc'."""
    names = [os.environ["CC"]] if os.environ.get("CC") else []
    names += ["clang", "gcc", "cc"]
    for name in names:
        path = shutil.which(name)
        if path:
            return Path(path), _family(path)
    if WINDOWS:
        found = sorted((Path.home() / ".elan" / "toolchains").glob("*/bin/clang.exe"))
        pinned = [p for p in found if "v4.33.1" in p.parents[1].name]
        if pinned or found:
            return (pinned or found)[-1], "clang"
    raise RuntimeError("No C compiler found. Install clang or gcc, or set CC.")


def _family(path):
    out = subprocess.run([str(path), "--version"], capture_output=True, text=True).stdout.lower()
    return "clang" if "clang" in out else "gcc"


def version():
    path, _ = find_compiler()
    return subprocess.run([str(path), "--version"], capture_output=True, text=True).stdout.splitlines()[0]


def trap_flags(extra=False):
    _, family = find_compiler()
    if family == "clang":
        return TRAPS_CLANG + (EXTRA_TRAPS_CLANG if extra else [])
    return list(TRAPS_GCC)


def build(source, stem, defines=(), traps=False, extra_traps=False, include=()):
    """Compile `source` into a shared library and return its path. Rebuilt only when inputs change."""
    source = Path(source)
    compiler, _ = find_compiler()
    flags = ["-O2", "-fno-math-errno", "-ffp-contract=off", "-DCHECK_NORMAL_GRAM", *defines]
    for folder in include:
        flags += ["-I", str(folder)]
    if traps:
        flags += trap_flags(extra_traps)
    link = []
    if WINDOWS:
        flags += ["-shared", "-nostdlib", "-fno-stack-protector", "-fno-builtin",
                  "-Xlinker", "--entry=DllMainCRTStartup", "-Xlinker", "--no-insert-timestamp"]
        runtime = sorted(compiler.parents[1].glob("lib/clang/*/lib/windows/libclang_rt.builtins-x86_64.a"))
        if runtime:
            link = [str(runtime[-1])]          # supplies the stack probe for large frames
        else:
            flags += ["-mno-stack-arg-probe"]
    else:
        flags += ["-shared", "-fPIC", "-D__declspec(x)="]
        link = ["-lm"]
    deps = sorted(p for folder in {source.parent, *map(Path, include)} for p in folder.glob("*.[ch]"))
    key = hashlib.sha256(("\0".join(flags) + "\0").encode() + b"".join(p.read_bytes() for p in deps)).hexdigest()
    BUILD.mkdir(exist_ok=True)
    out = BUILD / ("%s-%s%s" % (stem, key[:12], SUFFIX))
    if not out.is_file():
        staging = out.with_name("%s-%d%s" % (out.stem, os.getpid(), SUFFIX))
        cmd = [str(compiler), *flags, str(source), *link, "-o", str(staging)]
        env = dict(os.environ, TMP=str(BUILD), TEMP=str(BUILD), TMPDIR=str(BUILD))
        proc = subprocess.run(cmd, cwd=source.parent, env=env, capture_output=True, text=True)
        if proc.returncode:
            raise RuntimeError("C build failed:\n" + " ".join(cmd) + "\n" + proc.stderr)
        try:
            staging.replace(out)
        except OSError:
            staging.unlink(missing_ok=True)
    return out
