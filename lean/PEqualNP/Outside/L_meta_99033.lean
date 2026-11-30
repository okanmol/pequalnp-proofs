import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99033

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [16] }
  ],
  output := 17 }

end PEqualNP.Outside.L_meta_99033

theorem PEqualNP.Outside.L_meta_99033 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23925738098197503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17197782981199711232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99033.witness, ?_, by decide, ?_, 17, 14, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99033.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99033.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
