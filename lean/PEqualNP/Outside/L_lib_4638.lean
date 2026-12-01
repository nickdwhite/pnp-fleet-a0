import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4638 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  intro heq
  dsimp only at heq
  let rel : Finset (Fin 5 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
  let pt (m : Nat) : Fin 5 → Bool := fun i => m.testBit i.val
  let x0 : Fin 5 → Bool := pt 1
  let p0 : Fin 5 → Bool := pt 0
  let p1 : Fin 5 → Bool := pt 4
  let p2 : Fin 5 → Bool := pt 5
  let supp : Finset (Fin 5 → Bool) := {p0, p1, p2}
  let c0 : (Fin 5 → Bool) → ZMod 2 := fun p => if p = p0 then (1 : ZMod 2) else if p = p1 then (1 : ZMod 2) else if p = p2 then (1 : ZMod 2) else (0 : ZMod 2)
  have hsub : supp ⊆ rel := by
    intro p hp
    simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hzero : ∀ p ∈ rel, p ∉ supp → c0 p = 0 := by
    intro p _ hp
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [c0, hp]
  have hc1 : (∑ p ∈ rel, c0 p) = (1 : ZMod 2) := by
    rw [← Finset.sum_subset hsub hzero]
    decide
  have hci : ∀ i : Fin 5, (∑ p ∈ rel, c0 p * (if p i then (1 : ZMod 2) else 0)) = (if x0 i then (1 : ZMod 2) else 0) := by
    intro i
    rw [← Finset.sum_subset hsub (fun p hp hns => by rw [hzero p hp hns, zero_mul])]
    fin_cases i <;> decide
  have hx_not : x0 ∉ rel := by decide
  have hmem := congrArg (fun s => x0 ∈ s) heq
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at hmem hx_not
  exact hx_not (hmem.mpr ⟨c0, hc1, hci⟩)
