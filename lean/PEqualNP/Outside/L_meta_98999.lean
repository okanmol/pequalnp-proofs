import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98999

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 2] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [6, 4] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 10] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [13] }
  ],
  output := 14 }

end PEqualNP.Outside.L_meta_98999

theorem PEqualNP.Outside.L_meta_98999 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 5 + k) ∧ ∃ i j : ℕ, i < 5 + C.size ∧ j < 5 + C.size ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD i false = (218463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 5 → Bool, (C.wires (List.ofFn x)).getD j false = (4293700256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_98999.witness, ?_, by decide, ?_, 14, 10, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_98999.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_98999.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
