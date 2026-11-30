import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98967

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 16] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [18] }
  ],
  output := 19 }

end PEqualNP.Outside.L_meta_98967

theorem PEqualNP.Outside.L_meta_98967 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6293603867510661119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18445843337462992008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98967.witness, ?_, by decide, ?_, 19, 17, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98967.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_98967.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
