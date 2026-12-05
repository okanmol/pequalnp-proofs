import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164600

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩], 11⟩

theorem _root_.PEqualNP.Outside.L_meta_164600 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13871298512331796720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, by decide⟩

end PEqualNP.Outside.L_meta_164600
