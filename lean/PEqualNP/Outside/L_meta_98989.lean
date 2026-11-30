import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98989

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 1] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 13] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 11] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [7, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 17] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [16] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 18] }
  ],
  output := 19 }

end PEqualNP.Outside.L_meta_98989

theorem PEqualNP.Outside.L_meta_98989 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (6151740479777013759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446462508538440362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98989.witness, ?_, by decide, ?_, 19, 20, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98989.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_98989.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
