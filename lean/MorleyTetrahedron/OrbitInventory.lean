import MorleyTetrahedron.RootKeys

/-! Kernel check that the 196 key lists contain every canonical cell of the 8^6 grid. -/

section
namespace OMA.Morley.Geometry.Seeds

def windows : Nat := 0xa71d85237016640d5e075b045b015b0100004a1238132e0b2906270326022601000000001d0a140a10050e030e010e010000000000000906060404030401040100000000000000000203010201010101000000000000000000000002000100010000000000000000000000000001000100000000000000000000000000000001

def selected (page : Nat) : List Header :=
  let w := (windows >>> (16*page)) % 65536
  ((OMA.Morley.CompactLP.rootHeaders).drop (w/256)).take (w%256)

def pageWord (page : Nat) := (headerWord (selected page) >>> (page*4096)) &&& ones 4096
abbrev Matches (p : Nat) := rowsWord p cachedRows = pageWord p

private theorem c0 : Matches 0 := by decide +kernel
private theorem c1 : Matches 1 := by decide +kernel
private theorem c2 : Matches 2 := by decide +kernel
private theorem c3 : Matches 3 := by decide +kernel
private theorem c4 : Matches 4 := by decide +kernel
private theorem c5 : Matches 5 := by decide +kernel
private theorem c6 : Matches 6 := by decide +kernel
private theorem c7 : Matches 7 := by decide +kernel
private theorem c8 : Matches 8 := by decide +kernel
private theorem c9 : Matches 9 := by decide +kernel
private theorem c10 : Matches 10 := by decide +kernel
private theorem c11 : Matches 11 := by decide +kernel
private theorem c12 : Matches 12 := by decide +kernel
private theorem c13 : Matches 13 := by decide +kernel
private theorem c14 : Matches 14 := by decide +kernel
private theorem c15 : Matches 15 := by decide +kernel
private theorem c16 : Matches 16 := by decide +kernel
private theorem c17 : Matches 17 := by decide +kernel
private theorem c18 : Matches 18 := by decide +kernel
private theorem c19 : Matches 19 := by decide +kernel
private theorem c20 : Matches 20 := by decide +kernel
private theorem c21 : Matches 21 := by decide +kernel
private theorem c22 : Matches 22 := by decide +kernel
private theorem c23 : Matches 23 := by decide +kernel
private theorem c24 : Matches 24 := by decide +kernel
private theorem c25 : Matches 25 := by decide +kernel
private theorem c26 : Matches 26 := by decide +kernel
private theorem c27 : Matches 27 := by decide +kernel
private theorem c28 : Matches 28 := by decide +kernel
private theorem c29 : Matches 29 := by decide +kernel
private theorem c30 : Matches 30 := by decide +kernel
private theorem c31 : Matches 31 := by decide +kernel
private theorem c32 : Matches 32 := by decide +kernel
private theorem c33 : Matches 33 := by decide +kernel
private theorem c34 : Matches 34 := by decide +kernel
private theorem c35 : Matches 35 := by decide +kernel
private theorem c36 : Matches 36 := by decide +kernel
private theorem c37 : Matches 37 := by decide +kernel
private theorem c38 : Matches 38 := by decide +kernel
private theorem c39 : Matches 39 := by decide +kernel
private theorem c40 : Matches 40 := by decide +kernel
private theorem c41 : Matches 41 := by decide +kernel
private theorem c42 : Matches 42 := by decide +kernel
private theorem c43 : Matches 43 := by decide +kernel
private theorem c44 : Matches 44 := by decide +kernel
private theorem c45 : Matches 45 := by decide +kernel
private theorem c46 : Matches 46 := by decide +kernel
private theorem c47 : Matches 47 := by decide +kernel
private theorem c48 : Matches 48 := by decide +kernel
private theorem c49 : Matches 49 := by decide +kernel
private theorem c50 : Matches 50 := by decide +kernel
private theorem c51 : Matches 51 := by decide +kernel
private theorem c52 : Matches 52 := by decide +kernel
private theorem c53 : Matches 53 := by decide +kernel
private theorem c54 : Matches 54 := by decide +kernel
private theorem c55 : Matches 55 := by decide +kernel
private theorem c56 : Matches 56 := by decide +kernel
private theorem c57 : Matches 57 := by decide +kernel
private theorem c58 : Matches 58 := by decide +kernel
private theorem c59 : Matches 59 := by decide +kernel
private theorem c60 : Matches 60 := by decide +kernel
private theorem c61 : Matches 61 := by decide +kernel
private theorem c62 : Matches 62 := by decide +kernel
private theorem c63 : Matches 63 := by decide +kernel

theorem exact_word (p : Fin 64) : Matches p := by
  fin_cases p
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63

end OMA.Morley.Geometry.Seeds
end

section
namespace OMA.Morley.Geometry.Seeds

open OMA.Morley.Orbit

theorem rootHeaders_cover (v : Fin 6 → Fin 8) (hv : MaxBin v) :
    ∃ h ∈ OMA.Morley.CompactLP.rootHeaders, binId v ∈ keys h := by
  let p : Fin 64 := ⟨binId v/4096, by have := bin_lt v; omega⟩
  have hb := orbit_at v hv permutations
  change (rowsWord p (permutations.map permRow)).testBit (binId v%4096) = true at hb
  rw [cache_eq,exact_word p,pageWord,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at hb
  have idx : p.val*4096+binId v%4096 = binId v := by dsimp [p]; omega
  rw [idx] at hb
  obtain ⟨h,hs,hm⟩ := header_mem (selected p) _ hb.1
  exact ⟨h,List.mem_of_mem_drop (List.mem_of_mem_take hs),hm⟩

end OMA.Morley.Geometry.Seeds
end
