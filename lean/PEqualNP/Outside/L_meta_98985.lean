import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98985

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [3, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 17] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 0] }
  ],
  output := 16 }

end PEqualNP.Outside.L_meta_98985

theorem PEqualNP.Outside.L_meta_98985 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (17767280586743807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18374381549860612778 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98985.witness, ?_, by decide, ?_, 16, 20, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98985.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_98985.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
