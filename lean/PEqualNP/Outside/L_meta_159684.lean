import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159684

private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 9]⟩], 13⟩

theorem _root_.PEqualNP.Outside.L_meta_159684 :
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5764730669678784512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, by decide⟩

end PEqualNP.Outside.L_meta_159684
