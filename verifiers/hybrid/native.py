"""Build and load the native integer routines used by the certificate replay."""
import ctypes as ct
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import toolchain

NATIVE=HERE/"native"
OPTIONS=["-DNO_GEOMETRY_TEST","-DINTEGER_PRECONDITION","-DCORNER_SECANT","-DROW_HULL","-DSMEAR_SPLIT","-DLOOKAHEAD_SPLIT"]
IP=ct.POINTER(ct.c_int64)
OP=ct.POINTER(ct.c_int)


def _load(source):
    return ct.CDLL(str(toolchain.build(NATIVE/source,"hybrid-"+Path(source).stem,defines=OPTIONS,traps=True)))


def guided():
    """Distance leaves: frame, row bands and tensor signs on listed scale rectangles."""
    l=_load("guided.c")
    l.counts.argtypes=[ct.POINTER(ct.c_uint64)]
    l.guided.argtypes=[IP,IP,OP]+[ct.c_int]*5+[OP,ct.c_int]
    l.guide_counts.argtypes=[ct.POINTER(ct.c_uint64)]
    return l


def geometry():
    """Ordinary and dual leaves: the geometric screens and the 4 x 20 sign matrix."""
    l=_load("hint_leaf.c")
    l.verify_geometry.argtypes=[IP,IP,OP,ct.c_int,IP]
    return l


def columns():
    """Mixed-secant leaves: the twelve signed secant rows at an anchor, at all 64 corners."""
    l=_load("columns.c")
    l.anchor_rows.argtypes=[IP,IP,OP,ct.c_int,IP]
    return l
