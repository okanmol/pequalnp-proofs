import PEqualNP.Defs

set_option maxRecDepth 4000

namespace PEqualNP.Outside.L_lib_5104

private def x0 : Fin 7 → Bool := fun i => Nat.testBit 18 i.val
private def p0 : Fin 7 → Bool := fun i => Nat.testBit 0 i.val
private def p1 : Fin 7 → Bool := fun i => Nat.testBit 19 i.val
private def p2 : Fin 7 → Bool := fun i => Nat.testBit 1 i.val

private def c0 : (Fin 7 → Bool) → ZMod 4 := fun p =>
  if p = p0 then (1 : ZMod 4) else if p = p1 then (1 : ZMod 4) else if p = p2 then (3 : ZMod 4) else 0

theorem _root_.PEqualNP.Outside.L_lib_5104 :
¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({18, 20, 21, 22, 23, 24, 26, 29, 30, 33, 36, 37, 40, 41, 42, 43, 45, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 84, 85, 86, 87, 90, 91, 94, 97, 98, 101, 103, 104, 105, 106, 107, 109} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  intro h
  have hsub : ({p0, p1, p2} : Finset (Fin 7 → Bool)) ⊆ Finset.univ.filter (fun p : Fin 7 → Bool =>
      ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({18, 20, 21, 22, 23, 24, 26, 29, 30, 33, 36, 37, 40, 41, 42, 43, 45, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 84, 85, 86, 87, 90, 91, 94, 97, 98, 101, 103, 104, 105, 106, 107, 109} : Finset Nat) ↔ (0 : Nat) = 1)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> (simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide)
  have hmem : x0 ∈ Finset.univ.filter (fun p : Fin 7 → Bool =>
      ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({18, 20, 21, 22, 23, 24, 26, 29, 30, 33, 36, 37, 40, 41, 42, 43, 45, 46, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 81, 82, 84, 85, 86, 87, 90, 91, 94, 97, 98, 101, 103, 104, 105, 106, 107, 109} : Finset Nat) ↔ (0 : Nat) = 1)) := by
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

end PEqualNP.Outside.L_lib_5104
