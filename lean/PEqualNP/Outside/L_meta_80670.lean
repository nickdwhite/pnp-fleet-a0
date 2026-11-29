import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80670 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12109555877 (6 * i.val + j.val)) C := by
  exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [10, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 23] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 24] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [15, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [25, 26] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [28, 27] }], output := 29 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
