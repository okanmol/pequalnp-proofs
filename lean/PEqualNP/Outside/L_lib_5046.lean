import PEqualNP.Defs

set_option maxRecDepth 4000

namespace PEqualNP.Outside.L_lib_5046

private def x0 : Fin 7 → Bool := fun i => Nat.testBit 0 i.val
private def p0 : Fin 7 → Bool := fun i => Nat.testBit 1 i.val
private def p1 : Fin 7 → Bool := fun i => Nat.testBit 8 i.val
private def p2 : Fin 7 → Bool := fun i => Nat.testBit 9 i.val

private def c0 : (Fin 7 → Bool) → ZMod 2 := fun p =>
  if p = p0 then (1 : ZMod 2) else if p = p1 then (1 : ZMod 2) else if p = p2 then (1 : ZMod 2) else 0

theorem _root_.PEqualNP.Outside.L_lib_5046 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 8, 9, 10, 12, 14, 19, 20, 22, 23, 28, 30, 33, 35, 40, 41, 43, 44, 49, 51, 53, 54, 55, 57, 59, 61, 62, 65, 66, 68, 70, 72, 73, 74, 76, 78, 83, 84, 86, 87, 92, 94, 97, 99, 104, 105, 107, 108, 113, 115, 117, 118, 119, 121, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  have hsub : ({p0, p1, p2} : Finset (Fin 7 → Bool)) ⊆ Finset.univ.filter (fun p : Fin 7 → Bool =>
      ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 8, 9, 10, 12, 14, 19, 20, 22, 23, 28, 30, 33, 35, 40, 41, 43, 44, 49, 51, 53, 54, 55, 57, 59, 61, 62, 65, 66, 68, 70, 72, 73, 74, 76, 78, 83, 84, 86, 87, 92, 94, 97, 99, 104, 105, 107, 108, 113, 115, 117, 118, 119, 121, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> (simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide)
  have hmem : x0 ∈ Finset.univ.filter (fun p : Fin 7 → Bool =>
      ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 8, 9, 10, 12, 14, 19, 20, 22, 23, 28, 30, 33, 35, 40, 41, 43, 44, 49, 51, 53, 54, 55, 57, 59, 61, 62, 65, 66, 68, 70, 72, 73, 74, 76, 78, 83, 84, 86, 87, 92, 94, 97, 99, 104, 105, 107, 108, 113, 115, 117, 118, 119, 121, 123, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    try simp only [eq_self_iff_true] at hsub
    refine ⟨c0, ?_, ?_⟩
    · rw [← Finset.sum_subset hsub (fun p _ hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [c0, hp.1, hp.2.1, hp.2.2])]
      decide
    · intro i
      rw [← Finset.sum_subset hsub (fun p _ hp => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [c0, hp.1, hp.2.1, hp.2.2])]
      revert i
      decide
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  revert hmem
  decide

end PEqualNP.Outside.L_lib_5046
