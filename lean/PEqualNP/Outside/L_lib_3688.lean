import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3688

private def x0 : Fin 5 → Bool := fun i => Nat.testBit 0 i.val
private def p0 : Fin 5 → Bool := fun i => Nat.testBit 1 i.val
private def p1 : Fin 5 → Bool := fun i => Nat.testBit 10 i.val
private def p2 : Fin 5 → Bool := fun i => Nat.testBit 11 i.val

private def c0 : (Fin 5 → Bool) → ZMod 3 := fun p =>
  if p = p0 then (1 : ZMod 3) else if p = p1 then (1 : ZMod 3) else if p = p2 then (2 : ZMod 3) else 0

theorem _root_.PEqualNP.Outside.L_lib_3688 :
¬ (let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 30} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 3 rel = rel) := by
  intro h
  have hsub : ({p0, p1, p2} : Finset (Fin 5 → Bool)) ⊆ Finset.univ.filter (fun p : Fin 5 → Bool =>
      ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 30} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hmem : x0 ∈ Finset.univ.filter (fun p : Fin 5 → Bool =>
      ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 30} : Finset Nat) ↔ (1 : Nat) = 1)) := by
    rw [← h]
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
  revert hmem
  decide

end PEqualNP.Outside.L_lib_3688
