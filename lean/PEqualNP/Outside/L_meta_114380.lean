import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_114380

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def wit : Circuit := ⟨[⟨.and,[1,5]⟩, ⟨.or,[3,7]⟩, ⟨.and,[5,6]⟩, ⟨.or,[8,2]⟩, ⟨.and,[2,3]⟩, ⟨.and,[8,9]⟩, ⟨.and,[10,6]⟩, ⟨.and,[0,9]⟩, ⟨.and,[11,7]⟩, ⟨.or,[14,13]⟩, ⟨.or,[15,16]⟩, ⟨.or,[4,12]⟩, ⟨.and,[18,17]⟩],19⟩

end PEqualNP.Outside.L_meta_114380

open PEqualNP.Outside.L_meta_114380 in
theorem PEqualNP.Outside.L_meta_114380 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277170583424297608986083653184389120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩
