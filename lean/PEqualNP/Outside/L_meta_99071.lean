import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99071

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
{ gates := [
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [4, 5] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 6] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 3] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [2, 0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [0] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 9] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 8] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 14] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [15] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [1, 7] },
  { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 17] }
  ],
  output := 16 }

end PEqualNP.Outside.L_meta_99071

theorem PEqualNP.Outside.L_meta_99071 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23944472746201439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (17053140164947274912 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨PEqualNP.Outside.L_meta_99071.witness, ?_, by decide, ?_, 16, 18, by decide, by decide, by decide, by decide⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_99071.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro k g hg
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [PEqualNP.Outside.L_meta_99071.witness] at hg
    all_goals (subst hg; intro a ha; simp at ha; omega)
