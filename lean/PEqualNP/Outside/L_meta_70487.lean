import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70487 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16096420 (5 * i.val + j.val)) C := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [5, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [19, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [22, 23] }], output := 24 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, by decide, by decide +kernel⟩
