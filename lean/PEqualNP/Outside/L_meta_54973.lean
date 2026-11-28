import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54973

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [12] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 14] }
  ],
  output := 16 }

end PEqualNP.Outside.L_meta_54973

theorem PEqualNP.Outside.L_meta_54973 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2113946 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_54973.witness, ?_, by decide, by decide⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_54973.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
