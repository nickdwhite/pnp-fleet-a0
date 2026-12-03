import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.V_meta_124774__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def buildN : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, nu, av => buildN k nu av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, buildN k nu (insert z av)) ∨
      (0 < nu ∧ ∃ a ∈ av, ∃ z ∈ uop a, buildN k (nu - 1) (insert z av))
def reachAvN : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | u + 1, un, av0, av => reachAvN u un av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAvN u un (insert z av0) av) ∨
      (0 < un ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAvN u (un - 1) (insert z av0) av)
def stepOkN (isU : Bool) (A : Finset α) (z : α) : Prop :=
  match isU with
  | false => ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b
  | true => ∃ a, A = {a} ∧ z ∈ uop a
def liveStepN (isU : Bool) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkN bop uop isU A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTraceN : ℕ → List α → Finset α → Prop
  | _, [], s => s = {goal}
  | nu, z :: zs, s => ∃ s',
      (liveStepN bop uop false s z s' ∧ liveTraceN nu zs s') ∨
      (0 < nu ∧ liveStepN bop uop true s z s' ∧ liveTraceN (nu - 1) zs s')
variable {bop uop goal}
theorem buildN_mono_nu {k nu1 nu2 : ℕ} {av : Finset α} (h : buildN bop uop goal k nu1 av) (hle : nu1 ≤ nu2) :
    buildN bop uop goal k nu2 av := by
  induction k generalizing nu1 nu2 av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem buildN_mono {k n nu1 nu2 : ℕ} {av : Finset α} (h : buildN bop uop goal k nu1 av)
    (hle : k ≤ n) (hnu : nu1 ≤ nu2) : buildN bop uop goal n nu2 av := by
  have h1 : buildN bop uop goal k nu2 av := buildN_mono_nu h hnu
  induction hle with
  | refl => exact h1
  | step _ ih => exact Or.inl ih
theorem buildN_subset {k nu : ℕ} {av1 av2 : Finset α} (h : buildN bop uop goal k nu av1) (hsub : av1 ⊆ av2) :
    buildN bop uop goal k nu av2 := by
  induction k generalizing nu av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨hpos, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAvN_mono_un {u un1 un2 : ℕ} {av0 av : Finset α}
    (h : reachAvN bop uop u un1 av0 av) (hle : un1 ≤ un2) : reachAvN bop uop u un2 av0 av := by
  induction u generalizing un1 un2 av0 with
  | zero => exact h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem reachAvN_subset_right {u un : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvN bop uop u un av0 av1) (hsub : av2 ⊆ av1) : reachAvN bop uop u un av0 av2 := by
  induction u generalizing un av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hpos, a, ha, z, hz, ih tail⟩)
theorem reachAvN_buildN {u un m mn : ℕ} {av0 av : Finset α}
    (hr : reachAvN bop uop u un av0 av) (hb : buildN bop uop goal m mn av) :
    buildN bop uop goal (u + m) (un + mn) av0 := by
  induction u generalizing un av0 with
  | zero => simpa using buildN_mono_nu (buildN_subset hb hr) (Nat.le_add_left mn un)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · have hsub : un - 1 + mn = un + mn - 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, hsub ▸ ih tail⟩)
theorem reachAvN_snoc_noop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av) :
    reachAvN bop uop (u + 1) un av0 av := Or.inl h
theorem reachAvN_snoc_bop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvN bop uop (u + 1) un av0 (insert z av) := by
  induction u generalizing un av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hpos, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨hpos, x, hx, w, hw, ih tail⟩)
theorem reachAvN_snoc_uop {u un : ℕ} {av0 av : Finset α} (h : reachAvN bop uop u un av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvN bop uop (u + 1) (un + 1) av0 (insert z av) := by
  induction u generalizing un av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨hpos, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · have heq : (un - 1) + 1 = un := by omega
      exact Or.inr (Or.inr ⟨Nat.zero_lt_succ un, x, hx, w, hw, by simpa [heq] using ih tail⟩)
theorem liveStepN_reachAvN {u un : ℕ} {av0 s s' : Finset α} {z : α} {isU : Bool}
    (hr : reachAvN bop uop u un av0 s) (hs : liveStepN bop uop isU s z s') :
    reachAvN bop uop (u + 1) (un + isU.toNat) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isU with
  | false =>
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvN_subset_right (reachAvN_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  | true =>
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvN_subset_right (reachAvN_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem liveTraceN_mono_nu {nu1 nu2 : ℕ} {zs : List α} {s : Finset α}
    (h : liveTraceN bop uop goal nu1 zs s) (hle : nu1 ≤ nu2) :
    liveTraceN bop uop goal nu2 zs s := by
  induction zs generalizing nu1 nu2 s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨hst, htl⟩ | ⟨hpos, hst, htl⟩⟩
    · exact ⟨s', Or.inl ⟨hst, ih htl hle⟩⟩
    · exact ⟨s', Or.inr ⟨by omega, hst, ih htl (by omega)⟩⟩
theorem compress_traceN {k nu : ℕ} {av : Finset α} (h : buildN bop uop goal k nu av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTraceN bop uop goal nu zs s := by
  induction k generalizing nu av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨hpos, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          Or.inl ⟨⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, liveTraceN_mono_nu htr (by omega)⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          Or.inr ⟨hpos, ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTraceN_to_buildN {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) :
    buildN bop uop goal zs.length nu s := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, _, hseq, rfl⟩, htl⟩ | ⟨hpos, ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩⟩
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, buildN_subset hb hsub⟩)
    · have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      rcases hok with ⟨a, rfl, hz⟩
      exact Or.inr (Or.inr ⟨hpos, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, buildN_subset hb hsub⟩)
theorem liveTraceN_card {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, _⟩, hout, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTraceN_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, hz⟩, _, rfl, rfl⟩, htl⟩⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTraceN_zero_mono (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal 0 zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩ | ⟨hpos, _, _⟩⟩
    · obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · exact absurd hpos (Nat.not_lt_zero 0)
theorem liveTraceN_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {nu : ℕ} {zs : List α} {s : Finset α} (h : liveTraceN bop uop goal nu zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing nu s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, _, rfl, hz⟩, hout, rfl, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPorN (isU : Bool) (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkN bop uop isU A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePorN : ℕ → ℕ → List ℕ → Finset ℕ → Prop
  | _, _, [], s => s = {goal}
  | nu, ls, z :: zs, s => ∃ s',
      (liveStepPorN bop uop false ls s z s' ∧ livePorN nu z zs s') ∨
      (0 < nu ∧ liveStepPorN bop uop true ls s z s' ∧ livePorN (nu - 1) z zs s')
variable {bop uop goal}
theorem livePorN_to_trace {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePorN bop uop goal nu ls zs s) :
    liveTraceN bop uop goal nu zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩ | ⟨hpos, ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩⟩
    · exact ⟨s', Or.inl ⟨⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩⟩
    · exact ⟨s', Or.inr ⟨hpos, ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩⟩
theorem livePorN_tight_zero {nu ls : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePorN bop uop goal nu ls zs s) (hc : s.card = zs.length + 1) :
    livePorN bop uop goal 0 ls zs s := by
  induction zs generalizing nu ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨⟨A, rest, hok, hpc, hout, hs, rfl⟩, htl⟩ | ⟨_, ⟨A, rest, hok, _, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have ht := liveTraceN_card (livePorN_to_trace htl); rw [Finset.card_insert_of_notMem hzr] at ht
      rcases hok with ⟨a, b, hab, rfl, hz⟩
      have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; rw [hs] at hc; simp only [List.length_cons] at hc; omega
      exact ⟨insert z rest, Or.inl ⟨⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, hpc, hout, hs, rfl⟩, ih htl hcard'⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have ht := liveTraceN_card (livePorN_to_trace htl); rw [Finset.card_insert_of_notMem hzr] at ht
      rcases hok with ⟨a, rfl, _⟩
      have hu := Finset.card_union_le ({a} : Finset ℕ) rest
      rw [hs] at hc; simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
lemma swap_or_shortenN {isU1 isU2 : Bool} {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStepN bop uop isU1 s0 z1 s1) (h2 : liveStepN bop uop isU2 s1 z2 s2)
    (hnot : ¬ liveStepPorN bop uop isU2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStepN bop uop isU1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepN bop uop isU2 s0 z2 sm ∧ liveStepN bop uop isU1 sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def traceReachN (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : ℕ → List ℕ → Finset ℕ → Finset ℕ → Prop
  | un, [], s0, s => un = 0 ∧ s = s0
  | un, z :: zs, s0, s => ∃ sm,
      (liveStepN bop uop false s0 z sm ∧ traceReachN bop uop un zs sm s) ∨
      (0 < un ∧ liveStepN bop uop true s0 z sm ∧ traceReachN bop uop (un - 1) zs sm s)
lemma traceReachN_append {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReachN bop uop u1 p s0 s1) (h2 : traceReachN bop uop u2 q s1 s2) :
    traceReachN bop uop (u1 + u2) (p ++ q) s0 s2 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨sm, ⟨hs, htr⟩ | ⟨hpos, hs, htr⟩⟩
    · exact ⟨sm, Or.inl ⟨hs, ih htr⟩⟩
    · have heq : (u1 - 1) + u2 = (u1 + u2) - 1 := by omega
      exact ⟨sm, Or.inr ⟨by omega, hs, heq ▸ ih htr⟩⟩
lemma traceReachN_snoc {un : ℕ} {isU : Bool} {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReachN bop uop un p s0 s1) (h2 : liveStepN bop uop isU s1 z s2) :
    traceReachN bop uop (un + isU.toNat) (p ++ [z]) s0 s2 := by
  apply traceReachN_append h1
  cases isU with
  | false => exact ⟨s2, Or.inl ⟨h2, rfl, rfl⟩⟩
  | true => exact ⟨s2, Or.inr ⟨Nat.zero_lt_one, h2, rfl, rfl⟩⟩
lemma traceReachN_to_liveTraceN {u1 u2 : ℕ} {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReachN bop uop u1 p s0 s1) (h2 : liveTraceN bop uop goal u2 q s1) :
    liveTraceN bop uop goal (u1 + u2) (p ++ q) s0 := by
  induction p generalizing u1 s0 with
  | nil => rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | cons z p ih =>
    rcases h1 with ⟨sm, ⟨hs, htr⟩ | ⟨hpos, hs, htr⟩⟩
    · exact ⟨sm, Or.inl ⟨hs, ih htr⟩⟩
    · have heq : (u1 - 1) + u2 = (u1 + u2) - 1 := by omega
      exact ⟨sm, Or.inr ⟨by omega, hs, heq ▸ ih htr⟩⟩
lemma traceReachN_reachAvN {un : ℕ} {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReachN bop uop un p s0 s) :
    reachAvN bop uop p.length un av0 s := by
  have go : ∀ (p : List ℕ) (u un0 un1 : ℕ) (s1 s2 : Finset ℕ),
      reachAvN bop uop u un0 av0 s1 → traceReachN bop uop un1 p s1 s2 →
      reachAvN bop uop (u + p.length) (un0 + un1) av0 s2 := by
    intro p; induction p with
    | nil =>
      intro u un0 un1 s1 s2 hr htr
      rcases htr with ⟨rfl, rfl⟩; simpa using hr
    | cons z p ih =>
      intro u un0 un1 s1 s2 hr htr
      rcases htr with ⟨sm, ⟨hst, htl⟩ | ⟨hpos, hst, htl⟩⟩
      · have hr' := liveStepN_reachAvN hr hst
        have res := ih (u + 1) un0 un1 sm s2 (by simpa using hr') htl
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
      · have hr' := liveStepN_reachAvN hr hst
        have res := ih (u + 1) (un0 + 1) (un1 - 1) sm s2 (by simpa using hr') htl
        have heq : (un0 + 1) + (un1 - 1) = un0 + un1 := by omega
        rw [heq] at res
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 0 un s0 s hsub h
lemma traceReachN_split_snoc : ∀ (L : List ℕ) (un : ℕ) (z1 : ℕ) (s_cur s : Finset ℕ),
    traceReachN bop uop un (L ++ [z1]) s_cur s →
    ∃ (isU1 : Bool) (u_prev : ℕ) (s_prev : Finset ℕ),
      u_prev + isU1.toNat = un ∧ traceReachN bop uop u_prev L s_cur s_prev ∧ liveStepN bop uop isU1 s_prev z1 s := by
  intro L; induction L with
  | nil =>
    intro un z1 s_cur s hr
    simp only [List.nil_append] at hr
    rcases hr with ⟨sm, ⟨hs1, rfl, rfl⟩ | ⟨hpos, hs1, h0, rfl⟩⟩
    · exact ⟨false, 0, s_cur, rfl, ⟨rfl, rfl⟩, hs1⟩
    · exact ⟨true, 0, s_cur, by simp only [Bool.toNat_true]; omega, ⟨rfl, rfl⟩, hs1⟩
  | cons u us ihp =>
    intro un z1 s_cur s hr
    rcases hr with ⟨sm, ⟨hsu, htr_u⟩ | ⟨hpos, hsu, htr_u⟩⟩
    · obtain ⟨isU1, u_prev, s_prev, hu_eq, htr_p, hst1⟩ := ihp un z1 sm s htr_u
      exact ⟨isU1, u_prev, s_prev, hu_eq, ⟨sm, Or.inl ⟨hsu, htr_p⟩⟩, hst1⟩
    · obtain ⟨isU1, u_prev, s_prev, hu_eq, htr_p, hst1⟩ := ihp (un - 1) z1 sm s htr_u
      exact ⟨isU1, u_prev + 1, s_prev, by omega, ⟨sm, Or.inr ⟨Nat.zero_lt_succ _, hsu, by simpa using htr_p⟩⟩, hst1⟩
lemma suffix_por_of_minN {nu_tot t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceN bop uop goal nu_tot zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTraceN bop uop goal nu_tot ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (un_pfx nu_sfx : ℕ) (s : Finset ℕ),
      un_pfx + nu_sfx ≤ nu_tot →
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReachN bop uop un_pfx pfx s0 s →
      liveTraceN bop uop goal nu_sfx sfx s →
      livePorN bop uop goal nu_sfx (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx un_pfx nu_sfx s _ _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx un_pfx nu_sfx s hsum heq_full hlen hreach htr
    have mk_step : ∀ (isU2 : Bool) (nu_tl : ℕ) (s_next : Finset ℕ),
        isU2.toNat + nu_tl ≤ nu_sfx →
        liveStepN bop uop isU2 s z2 s_next →
        liveTraceN bop uop goal nu_tl sfx s_next →
        liveStepPorN bop uop isU2 (pfx.getLastD 0) s z2 s_next ∧
        livePorN bop uop goal nu_tl z2 sfx s_next := by
      intro isU2 nu_tl s_next hnu2 hst2 htr_tl
      have hpor2 : liveStepPorN bop uop isU2 (pfx.getLastD 0) s z2 s_next := by
        cases hpeq : pfx.reverse with
        | nil =>
          have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
          subst hp
          rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
          exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
        | cons z1 prev_rev =>
          have hp : pfx = prev_rev.reverse ++ [z1] := by
            have := congrArg List.reverse hpeq; simpa using this
          have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
          rw [hlast]
          by_contra hnot
          obtain ⟨isU1, u_prev, s_prev, hu_eq, hr_prev, hst1⟩ :=
            traceReachN_split_snoc prev_rev.reverse un_pfx z1 s0 s (hp ▸ hreach)
          rcases swap_or_shortenN hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
          · have hr_av : reachAvN bop uop prev_rev.reverse.length u_prev av0 s' :=
              reachAvN_subset_right (traceReachN_reachAvN hs0 hr_prev) hs'sub
            have htr_short : liveTraceN bop uop goal (isU1.toNat + nu_tl) (z1 :: sfx) s' := by
              cases isU1 with
              | false => exact ⟨s_next, Or.inl ⟨hst_short, by simpa using htr_tl⟩⟩
              | true => exact ⟨s_next, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_short, by simpa using htr_tl⟩⟩
            have hb_tl : buildN bop uop goal (1 + sfx.length) (isU1.toNat + nu_tl) s' := by
              simpa [Nat.add_comm] using liveTraceN_to_buildN htr_short
            have hb_all : buildN bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) nu_tot av0 :=
              buildN_mono_nu (reachAvN_buildN hr_av hb_tl) (by omega)
            obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceN hb_all
            have hlt_t : zs'.length < t := by
              rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
            exact hmin_len zs' hlt_t s_w hs_w htr_w
          · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
            have htr_tail : liveTraceN bop uop goal (isU2.toNat + (isU1.toNat + nu_tl)) (z2 :: z1 :: sfx) s_prev := by
              have h1 : liveTraceN bop uop goal (isU1.toNat + nu_tl) (z1 :: sfx) sm := by
                cases isU1 with
                | false => exact ⟨s_next, Or.inl ⟨hst_b, by simpa using htr_tl⟩⟩
                | true => exact ⟨s_next, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_b, by simpa using htr_tl⟩⟩
              cases isU2 with
              | false => exact ⟨sm, Or.inl ⟨hst_a, by simpa using h1⟩⟩
              | true => exact ⟨sm, Or.inr ⟨by simp only [Bool.toNat_true]; omega, hst_a, by simpa using h1⟩⟩
            have htr_ys : liveTraceN bop uop goal nu_tot ys s0 :=
              liveTraceN_mono_nu (traceReachN_to_liveTraceN hr_prev htr_tail) (by omega)
            have hlen_ys : ys.length = t := by
              rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
            have hlex : listLex ys full_zs := by
              have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
              rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
            exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
      have hreach' : traceReachN bop uop (un_pfx + isU2.toNat) (pfx ++ [z2]) s0 s_next := traceReachN_snoc hreach hst2
      have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
      have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
      have htl_por := ih (pfx ++ [z2]) (un_pfx + isU2.toNat) nu_tl s_next (by omega) heq' hlen hreach' htr_tl
      rw [hlast'] at htl_por
      exact ⟨hpor2, htl_por⟩
    rcases htr with ⟨s_next, ⟨hst2, htr_tl⟩ | ⟨hpos, hst2, htr_tl⟩⟩
    · obtain ⟨hp2, htlp⟩ := mk_step false nu_sfx s_next (by simp) hst2 htr_tl
      exact ⟨s_next, Or.inl ⟨hp2, htlp⟩⟩
    · obtain ⟨hp2, htlp⟩ := mk_step true (nu_sfx - 1) s_next (by simp; omega) hst2 htr_tl
      exact ⟨s_next, Or.inr ⟨hpos, hp2, htlp⟩⟩
theorem exists_min_porN {k nu : ℕ} {av0 : Finset ℕ} (h : buildN bop uop goal k nu av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePorN bop uop goal nu 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceN h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceN bop uop goal nu zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTraceN bop uop goal nu zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTraceN bop uop goal nu zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTraceN bop uop goal nu xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_minN hs hmin_len hlex_min zs [] 0 nu s (by omega) rfl hzs_len ⟨rfl, rfl⟩ htr
  simpa using hpor
end Por
section Lists
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTraceN_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (nu : ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceN (bopM M) (uopM M) target nu zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildN (bopM M') (uopM M') (target &&& M') m nu av := by
  intro zs; induction zs with
  | nil =>
    intro nu s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro nu s av htr hinv
    rcases htr with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih nu (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih nu (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih nu (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildN_mono_nu hb' (by omega)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildN_mono_nu hb' (by omega)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (nu - 1) (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨hpos, a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]
def reach1W (nb : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nb))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (nb : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nb))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nbw =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nbw) target)
                         (Nat.beq (Nat.lor a.tt nbw) target))))))
               nb)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT
def mkSufL (d : Bool) : List W → List ℕ
  | [] => []
  | _ :: tl =>
    let rest := mkSufL d tl
    match tl, rest with
    | [], _ => [0]
    | w2 :: _, s2 :: _ => Nat.lor (wsep d w2) s2 :: rest
    | _, [] => [0]
def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
  st (Nat.xor zlo zhi) fun zs1 =>
  st (Nat.land zlo zs1) fun zs0 =>
  st (Nat.lor (Nat.lor pmCut sufPost) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (revK mid post fun m => revK pre m fun r =>
          callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
        (Nat.beq baseZ m60))
      (Nat.ble (Nat.sub sz 1) maxNext))
    (st (Nat.sub pz0 a.c) fun pza =>
     st (Nat.sub pz0 b.c) fun pzb =>
     st (Nat.sub pza b.c) fun pzab =>
     (fun (ok0 okA okB okAB : Bool) =>
       Bool.rec (motive := fun _ => Bool) false
         (revK mid post fun m => revK pre m fun r =>
          (fun (nw : W) =>
           orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (nw :: r)) ok0)
           (orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (nw :: a :: r)) okA)
           (orB (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (nw :: b :: r)) okB)
                (Bool.rec (motive := fun _ => Bool) false (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (nw :: a :: b :: r)) okAB))))
           ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩)
         (orB ok0 (orB okA (orB okB okAB))))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq baseZ m60) (Nat.ble (Nat.sub sz 1) maxNext))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ sa) m60) (Nat.beq (Nat.land pza guard) guard))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ sb) m60) (Nat.beq (Nat.land pzb guard) guard))
       (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.land pzab guard) guard) (Nat.ble (Nat.succ sz) maxNext)))
    (Nat.ble sz maxNext)
def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
     st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
     st (Nat.lor x y) fun zc =>
     st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
       Bool.rec (motive := fun _ => Bool) false
         (bOneG m60 guard d maxNext sz next a b sa sb pmCut sufPost pre mid post isOr tt x y zc pz0)
         (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut sufPost : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut sufPost pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem : List W) (sufs : List ℕ) (mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun b post ih sufs mid pmCut =>
      List.rec (motive := fun _ => Bool) false
        (fun sufPost sufsTl _ =>
          st (wsep d b) fun sb =>
            Bool.rec (motive := fun _ => Bool)
              (Bool.rec (motive := fun _ => Bool) (ih sufsTl (b :: mid) (Nat.lor pmCut sb)) true
                (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post true))
              true
              (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut sufPost pre mid post false))
        sufs)
    rem sufs mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem : List W) (sufs : List ℕ) (pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun a rest ih sufs pre preCut =>
      List.rec (motive := fun _ => Bool) false
        (fun _ sufsTl _ =>
          st (wsep d a) fun sa =>
            Bool.rec (motive := fun _ => Bool) (ih sufsTl (a :: pre) (Nat.lor preCut sa)) true
              (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest sufsTl [] preCut))
        sufs)
    rem sufs pre preCut
def uOneG1 (m60 guard : ℕ) (maxNext sz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  st (Nat.xor m60 a.lo) fun zlo =>
  st (Nat.xor m60 a.hi) fun zhi =>
  st (Nat.land a.hi a.s1) fun zs0 =>
  st (Nat.lor (Nat.lor preCut0 sufPost0) zs0) fun baseZ0 =>
  st (Nat.sub pz0 a.c) fun pza =>
  (fun (ok0 okA : Bool) =>
    Bool.rec (motive := fun _ => Bool) false
      (revK pre post fun r =>
       (fun (nw : W) =>
         orB (Bool.rec (motive := fun _ => Bool) false (next0 tt pz0 (nw :: r)) ok0)
             (Bool.rec (motive := fun _ => Bool) false (next0 tt pza (nw :: a :: r)) okA))
         ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩)
      (orB ok0 okA))
    (Bool.rec (motive := fun _ => Bool) false (Nat.beq baseZ0 m60) (Nat.ble sz maxNext))
    (Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.lor baseZ0 a.s0) m60) (Nat.beq (Nat.land pza guard) guard))
      (Nat.ble (Nat.succ sz) maxNext))
def uOneL1 (cell m60 guard : ℕ) (maxNext sz pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (st (Nat.sub pz a.c) fun pz0 =>
      Bool.rec (motive := fun _ => Bool) false
        (uOneG1 m60 guard maxNext sz next0 a preCut0 sufPost0 pre post tt pz0)
        (Nat.beq (Nat.land pz0 guard) guard))
    (isFreshW cell tt ws)
def uOne1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut0 sufPost0 : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL1 cell m60 guard maxNext sz pz next0 ws a preCut0 sufPost0 pre post tt)
      (porOk1 ls a.tt tt)
def uAux1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem : List W) (sufs : List ℕ) (pre : List W) (preCut0 : ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → List W → ℕ → Bool) (fun _ _ _ => false)
    (fun a post ih sufs pre preCut0 =>
      List.rec (motive := fun _ => Bool) false
        (fun sufPost0 sufsTl _ =>
          Bool.rec (motive := fun _ => Bool) (ih sufsTl (a :: pre) (Nat.lor preCut0 a.s0)) true
            (uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 sufPost0 pre post))
        sufs)
    rem sufs pre preCut0
def step1F (cell target m60 guard : ℕ) (nk : ℕ) (next0 next1 : ℕ → ℕ → List W → Bool) (nb : Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false
            (bOuter cell m60 guard false maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Bool.rec (motive := fun _ => Bool)
            (orB (bOuter cell m60 guard true maxNext sz ls pz next1 ws ws (mkSufL true ws) [] 0)
                 (uAux1 cell m60 guard maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0))
            (Bool.rec (motive := fun _ => Bool) false
              (bOuter cell m60 guard false maxNext sz ls pz next0 ws ws (mkSufL false ws) [] 0)
              (Nat.beq (ncuts false ws) m60))
            (Nat.beq sz (Nat.succ maxNext)))
          nb)
def nopt1F (cell target ngoal m60 guard : ℕ) : ℕ → Bool → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
        (fun nb _ _ ws => reach1W nb target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => Bool → ℕ → ℕ → List W → Bool)
            (fun nb _ _ ws => reach2W nb cell target ngoal ws)
            (fun k2 _ => step1F cell target m60 guard (Nat.succ (Nat.succ k2)) (ih false) (ih true))
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsU1One (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut0 : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ0 := Nat.lor (Nat.lor preCut0 (ncuts false post)) zs0
  (if Nat.ble sz maxNext && Nat.beq baseZ0 m60 then [⟨tt, pz0, nw :: r⟩] else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ0 a.s0) m60
   then [⟨tt, pza, nw :: a :: r⟩] else [])
def kidsU1 (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut0 =>
    kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post ++
    kidsU1 cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut0 a.s0)
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem mkSufL_spec (d : Bool) : ∀ ws : List W,
    mkSufL d ws = match ws with | [] => [] | _ :: tl => ncuts d tl :: mkSufL d tl := by
  intro ws; induction ws with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons w2 tl2 =>
      conv_lhs => unfold mkSufL
      simp only [ih]; rfl
lemma bool_guard4 (c0 c1 c2 c3 r0 r1 r2 r3 : Bool) :
    ((c0 || (c1 || (c2 || c3))) && ((c0 && r0) || ((c1 && r1) || ((c2 && r2) || (c3 && r3))))) =
    ((c0 && r0) || ((c1 && r1) || ((c2 && r2) || (c3 && r3)))) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp
lemma bool_guard2 (c0 c1 r0 r1 : Bool) :
    ((c0 || c1) && ((c0 && r0) || (c1 && r1))) = ((c0 && r0) || (c1 && r1)) := by
  cases c0 <;> cases c1 <;> simp
lemma ble_succ_of_false {a b : ℕ} (h : Nat.ble a b = false) : Nat.ble (Nat.succ a) b = false := by
  cases h2 : Nat.ble (Nat.succ a) b
  · rfl
  · exfalso
    have h1 := Nat.ble_eq.mp h2
    have h0 : a ≤ b := by omega
    rw [Nat.ble_eq.mpr h0] at h
    exact Bool.noConfusion h
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.land a.tt b.tt) ws
      · cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard <;> simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
        · simp
        · cases hle : Nat.ble sz maxNext
          · have hle2 := ble_succ_of_false hle
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hle2, List.any_append, List.any_nil, Bool.or_assoc, if_bool_any, hd, Bool.false_and, Bool.or_false, Bool.and_assoc]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc, if_bool_any, hd, Bool.true_and]
            rw [bool_guard4]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.lor a.tt b.tt) ws
      · cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard <;> simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
        · simp
        · cases hle : Nat.ble sz maxNext
          · have hle2 := ble_succ_of_false hle
            simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, hle2, List.any_append, List.any_nil, Bool.or_assoc, if_bool_any, hd, Bool.false_and, Bool.or_false, Bool.and_assoc]
          · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc, if_bool_any, hd, Bool.true_and]
            rw [bool_guard4]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem (mkSufL d rem) mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    rw [mkSufL_spec d (b :: post)]
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (mkSufL d post) (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut (ncuts d post) pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem (mkSufL d rem) pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    rw [mkSufL_spec d (a :: rest)]
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (mkSufL d rest) (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest (mkSufL d rest) [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne1_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut0 : ℕ) (pre post : List W) :
    uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (ncuts false post) pre post =
      (kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any
        (fun s => next0 s.ls s.pz s.ws) := by
  unfold uOne1 uOneL1 uOneG1 kidsU1One
  simp only [st_eq, brec, revK_eq, orB_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases isFreshW cell (Nat.xor cell a.tt) ws
    · cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard <;> simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, List.any_cons, List.any_nil, Bool.or_false]
        rw [bool_guard2]; simp only [Bool.and_assoc]
theorem uAux1_eq (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (next0 : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut0,
      uAux1 cell m60 guard maxNext sz ls pz next0 ws rem (mkSufL false rem) pre preCut0 =
        (kidsU1 cell m60 guard maxNext sz ls pz ws rem pre preCut0).any (fun s => next0 s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut0
    rw [mkSufL_spec false (a :: post)]
    change Bool.rec (motive := fun _ => Bool)
      (uAux1 cell m60 guard maxNext sz ls pz next0 ws post (mkSufL false post) (a :: pre) (Nat.lor preCut0 a.s0)) true
      (uOne1 cell m60 guard maxNext sz ls pz next0 ws a preCut0 (ncuts false post) pre post) = _
    rw [brec, ih, uOne1_eq]
    simp only [kidsU1, List.any_append]
    cases (kidsU1One cell m60 guard maxNext sz ls pz ws a preCut0 (pre.reverse ++ post) post).any (fun s => next0 s.ls s.pz s.ws) <;> simp
theorem step1F_eq (cell target m60 guard : ℕ) (nk : ℕ) (next0 next1 : ℕ → ℕ → List W → Bool) (nb : Bool) (st0 : St) :
    step1F cell target m60 guard nk next0 next1 nb st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws ||
        if !nb || Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk)) then
          if Nat.beq (ncuts false st0.ws) m60 then
            (kidsBOuter cell m60 guard false (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next0 s.ls s.pz s.ws)
          else false
        else
          (kidsBOuter cell m60 guard true (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next1 s.ls s.pz s.ws) ||
          (kidsU1 cell m60 guard (Nat.succ nk) (lenW st0.ws) st0.ls st0.pz st0.ws st0.ws [] 0).any (fun s => next0 s.ls s.pz s.ws)) := by
  unfold step1F
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux1_eq]
  congr 1
  cases nb
  · simp
  · cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
    · simp
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
def kids1St (cell m60 guard nk : ℕ) (p : Bool × St) : List (Bool × St) :=
  let sz := lenW p.2.ws
  let maxNext := Nat.succ nk
  if !p.1 || Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false p.2.ws) m60 then
      (kidsBOuter cell m60 guard false maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (false, s))
    else []
  else
    (kidsBOuter cell m60 guard true maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (true, s)) ++
    (kidsU1 cell m60 guard maxNext sz p.2.ls p.2.pz p.2.ws p.2.ws [] 0).map (fun s => (false, s))
theorem nopt1F_step_expandP (cell target ngoal m60 guard k2 : ℕ) (ps : List (Bool × St))
    (hgoal : ps.all (fun p => !isGoalW target p.2.ws) = true)
    (hkids : (ps.flatMap (kids1St cell m60 guard (Nat.succ (Nat.succ k2)))).all
      (fun q => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws) = true) :
    ps.all (fun p => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) p.1 p.2.ls p.2.pz p.2.ws) = true := by
  rw [List.all_eq_true] at hgoal hkids ⊢
  intro p hp
  have hg := hgoal p hp
  simp only [Bool.not_eq_true'] at hg ⊢
  change step1F cell target m60 guard (Nat.succ (Nat.succ k2))
    (nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) false)
    (nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) true)
    p.1 p.2.ls p.2.pz p.2.ws = false
  rw [step1F_eq, hg, Bool.false_or]
  have hall : ∀ q ∈ kids1St cell m60 guard (Nat.succ (Nat.succ k2)) p,
      nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws = false := by
    intro q hq
    have h1 := hkids q (List.mem_flatMap.mpr ⟨p, hp, hq⟩)
    simpa [Bool.not_eq_true'] using h1
  unfold kids1St at hall
  by_cases hc : (!p.1 || Nat.beq (lenW p.2.ws) (Nat.succ (Nat.succ (Nat.succ (Nat.succ k2))))) = true
  · simp only [hc, ↓reduceIte] at hall ⊢
    by_cases hm : Nat.beq (ncuts false p.2.ws) m60 = true
    · simp only [hm, ↓reduceIte] at hall ⊢
      rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (false, s) (List.mem_map.mpr ⟨s, hs, rfl⟩)) (by rw [htrue]; decide)
    · simp [hm]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hall ⊢
    rw [Bool.or_eq_false_iff]
    constructor
    · rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (true, s) (List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩))) (by rw [htrue]; decide)
    · rw [Bool.eq_false_iff]; intro hany
      obtain ⟨s, hs, htrue⟩ := List.any_eq_true.mp hany
      exact absurd (hall (false, s) (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))) (by rw [htrue]; decide)
theorem nopt1F_step_expand (cell target ngoal m60 guard k2 : ℕ) (rs : List St)
    (hgoal : rs.all (fun s => !isGoalW target s.ws) = true)
    (hkids : (rs.flatMap (fun s => kids1St cell m60 guard (Nat.succ (Nat.succ k2)) (true, s))).all
      (fun q => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ k2)) q.1 q.2.ls q.2.pz q.2.ws) = true) :
    rs.all (fun s => !nopt1F cell target ngoal m60 guard (Nat.succ (Nat.succ (Nat.succ k2))) true s.ls s.pz s.ws) = true := by
  have h1 := nopt1F_step_expandP cell target ngoal m60 guard k2 (rs.map (fun s => (true, s)))
    (by simpa [List.all_map, Function.comp] using hgoal)
    (by simpa [List.flatMap_map, Function.comp] using hkids)
  simpa [List.all_map, Function.comp] using h1
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
end FastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {nu : ℕ} {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTraceN_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_liveN0 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target 0 zs (ws.map W.tt).toFinset) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTraceN_zero_mono (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k nu : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTraceN_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTraceN_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (nu : ℕ) (s : Finset ℕ), liveTraceN (bopM M) (uopM M) target nu zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro nu s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro nu s htr hc
    rcases htr with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨_, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih nu (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceN_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTraceN_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_liveN {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k nu : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTraceN_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_liveN hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTraceN_slack1_split hp zs nu (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma reach1W_complete {M target : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTraceN (bopM M) (uopM M) target nb.toNat zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W nb target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩⟩
    · change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · cases nb with
      | false => simp at hpos
      | true =>
        change insert z rest = {target} at htl
        have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
        have hr0 : rest = ∅ := by
          have hc := congrArg Finset.card htl
          rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
          exact Finset.card_eq_zero.mp (by omega)
        subst hr0
        have hzg : z = target := Finset.singleton_injective (by simpa using htl)
        subst hzg
        have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
        obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
        simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
        have hae : a = M ^^^ z := by
          have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
        simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTraceN (bopM M) (uopM M) target nb.toNat zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W nb M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTraceN_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      have hex2 : ∃ isU1 isU2 s1 s2,
          isU1.toNat + isU2.toNat ≤ nb.toNat ∧
          liveStepN (bopM M) (uopM M) isU1 (ws.map W.tt).toFinset z1 s1 ∧
          liveStepN (bopM M) (uopM M) isU2 s1 z2 s2 ∧ s2 = {target} := by
        rcases h with ⟨s1, ⟨hs1, ⟨s2, ⟨hs2, htl⟩ | ⟨hp2, hs2, htl⟩⟩⟩ | ⟨hp1, hs1, ⟨s2, ⟨hs2, htl⟩ | ⟨hp2, hs2, htl⟩⟩⟩⟩
        · exact ⟨false, false, s1, s2, by simp, hs1, hs2, htl⟩
        · exact ⟨false, true, s1, s2, by simp; omega, hs1, hs2, htl⟩
        · exact ⟨true, false, s1, s2, by simp; omega, hs1, hs2, htl⟩
        · exact ⟨true, true, s1, s2, by cases nb <;> simp at hp1 hp2, hs1, hs2, htl⟩
      obtain ⟨isU1, isU2, s1, s2, hnu12, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩ := hex2
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases isU1
        · rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases isU1 with
        | false =>
          exfalso; rcases hok1 with ⟨a, b, hab, rfl, _⟩
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        | true =>
          rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := (Finset.mem_singleton.mp (hxfs ▸ Finset.mem_union_left _ (by simp))).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := fun u hu => by
            have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases isU2 with
          | false =>
            exfalso; rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          | true =>
            cases nb <;> simp at hnu12
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases isU1 with
        | false =>
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases isU2 with
          | false =>
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          | true =>
            cases nb with
            | false => simp at hnu12
            | true =>
              rcases hok2 with ⟨u, rfl, hz2⟩
              have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
              have hz2_eq : z1 = M ^^^ target := by
                have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
                rw [← hu_eq] at h1
                have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
              simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
              rcases hz1_op with he | he
              · right; right; right; right; left; exact he.symm.trans hz2_eq
              · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        | true =>
          cases nb with
          | false => simp at hnu12
          | true =>
            cases isU2 with
            | true => simp at hnu12
            | false =>
              rcases hok1 with ⟨a, rfl, hz1⟩
              rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
              have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
              have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
              have hz1_uv : z1 = u ∨ z1 = v := by
                have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
                simpa using this
              have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
                rcases hz1_uv with rfl | rfl
                · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                  exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
                · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                  exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
              obtain ⟨w, hw, hpair⟩ := hother
              simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
              have htz : target = z1 &&& w ∨ target = z1 ||| w := by
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hz2.1
                · rcases hz2.1 with h | h
                  · left; rw [h, Nat.and_comm]
                  · right; rw [h, Nat.or_comm]
              simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
              rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
              · exfalso
                have hza := hcomp_and_or x.tt (hsub x (by simp))
                rcases htz with h | h
                · exact ht0 (h.trans (hz1_eq ▸ hza.1))
                · exact ht1 (h.trans (hz1_eq ▸ hza.2))
              · rcases htz with h | h
                · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
                · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · rcases htz with h | h
                · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
                · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
              · exfalso
                have hza := hcomp_and_or y.tt (hsub y (by simp))
                rcases htz with h | h
                · exact ht0 (h.trans (hz1_eq ▸ hza.1))
                · exact ht1 (h.trans (hz1_eq ▸ hza.2))
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases isU1 with
        | true =>
          exfalso; rcases hok1 with ⟨a, rfl, _⟩
          have hrcard : rest1.card ≤ 1 := by
            cases isU2
            · rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
        | false =>
          rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases isU2 with
          | true =>
            exfalso; rcases hok2 with ⟨u, rfl, _⟩
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
          | false =>
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def LaneInvN (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k nu pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u un : ℕ, ∃ av : Finset ℕ,
      un + nu ≤ 1 ∧
      reachAvN (bopM M_l) (uopM M_l) u un (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInvN_mono_nu {avM_fn : ℕ → Finset ℕ} {lanes : List (ℕ × ℕ)} {k nu1 nu2 pz : ℕ} {ws : List W}
    (h : LaneInvN avM_fn lanes k nu2 pz ws) (hle : nu1 ≤ nu2) :
    LaneInvN avM_fn lanes k nu1 pz ws := by
  refine ⟨h.1, fun l hl => ?_⟩
  obtain ⟨h62, u, un, av, hun, hr, hav, heq⟩ := h.2 l hl
  exact ⟨h62, u, un, av, by omega, hr, hav, heq⟩
lemma laneInvN_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k nu pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes k nu pz ws)
    (htr : liveTraceN (bopM M) (uopM M) target nu zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTraceN_proj_submat hsub_l ht0_l ht1_l zs nu (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAvN_buildN hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (buildN_mono hb_all (by omega) hun)
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU1_app {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsU1One cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (ncuts false l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU1 cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU1, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU1, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut y.s0) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
lemma laneInvN_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k nu pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvN avM_fn lanes (k + 1) nu pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInvN avM_fn lanes k nu pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' un' : ℕ, ∃ av' : Finset ℕ,
        un' + nu ≤ 1 ∧
        reachAvN (bopM M_l) (uopM M_l) u' un' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, un, av, hun, reachAvN_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, un, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, hun, reachAvN_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, un, av, hun, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInvN_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvN avM_fn lanes (k + 1) 1 pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvN avM_fn lanes k 0 pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' un' : ℕ, ∃ av' : Finset ℕ,
        un' + 0 ≤ 1 ∧
        reachAvN (bopM M_l) (uopM M_l) u' un' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, un, av, hun, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, un, av, by omega, reachAvN_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, un + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, by omega, reachAvN_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, un, av, by omega, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', un', av', hun', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', un', av', hun', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', un', av', hun', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL1 {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1))
    {k ls pz : ℕ} {nb : Bool} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvN avM_fn lanes (k + 3) nb.toNat pz ws)
    (hpor : livePorN (bopM M) (uopM M) target nb.toNat ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ (c : St) (nb' : Bool),
      (if !nb || Nat.beq ws.length (k + 4) then
         ncuts false ws = 2 ^ pairs.length - 1 ∧ nb' = false ∧
         c ∈ kidsBOuter M (2 ^ pairs.length - 1) (packedGuard lanes.length) false (k + 3) ws.length ls pz ws ws [] 0
       else
         (nb' = true ∧ c ∈ kidsBOuter M (2 ^ pairs.length - 1) (packedGuard lanes.length) true (k + 3) ws.length ls pz ws ws [] 0) ∨
         (nb' = false ∧ c ∈ kidsU1 M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 3) ws.length ls pz ws ws [] 0)) ∧
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvN avM_fn lanes (k + 2) nb'.toNat c.pz c.ws ∧
        livePorN (bopM M) (uopM M) target nb'.toNat c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePorN_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvN_guard hL_ok hnd hwf hinv htr hle)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have hmem_chk : ∀ (nu_c : ℕ) (rest : Finset ℕ) (htl_tr : liveTraceN (bopM M) (uopM M) target nu_c zs' (insert z rest))
        (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro nu_c rest htl_tr chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_liveN hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_liveN hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hpor with ⟨s', ⟨⟨A, rest, ⟨a_tt, b_tt, hab_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩ |
                       ⟨hpos, ⟨A, rest, ⟨a_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩⟩
    · have htl_tr := livePorN_to_trace htl_por
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htr_card := liveTraceN_card htl_tr
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {nu_out : ℕ} {a b : W} {l0 l1 post : List W},
          nu_out ≤ nb.toNat →
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          livePorN (bopM M) (uopM M) target nu_out z zs' (insert z rest) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInvN avM_fn lanes (k + 2) nu_out c.pz c.ws ∧
              livePorN (bopM M) (uopM M) target nu_out c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d nu_out a b l0 l1 post hnu_le hws hset hz' hpor_ab htl_por_out hcut_c
        have htl_tr_out := livePorN_to_trace htl_por_out
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInvN_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm (laneInvN_mono_nu hinv hnu_le) hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInvN avM_fn lanes (k + 2) nu_out cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr_out) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk nu_out rest htl_tr_out (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por_out⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      by_cases hmono : (!nb || Nat.beq ws.length (k + 4)) = true
      · have hcut_ws : ncuts false ws = m60 := by
          rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
          · cases nb with
            | false => exact ncuts0_of_liveN0 hp hwf htr
            | true => simp at hnb0
          · exact ncuts0_of_liveN hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        have htl_por0 : livePorN (bopM M) (uopM M) target 0 z zs' (insert z rest) := by
          rcases Bool.or_eq_true_iff.mp hmono with hnb0 | htight
          · cases nb with
            | false => simpa using htl_por
            | true => simp at hnb0
          · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : (insert z rest).card = zs'.length + 1 := by
              rw [Finset.card_insert_of_notMem hzr]; omega
            exact livePorN_tight_zero htl_por hclen
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := fun cws _ hwfc hfc =>
          ncuts0_of_liveN0 hp hwfc (hfc ▸ livePorN_to_trace htl_por0)
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go (d := false) (nu_out := 0) (Nat.zero_le _) hws hs hz hpor_pair htl_por0 hcut_child
          exact ⟨c, false, by simp [hmono, hcut_ws, hc, m60, gd], rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go (d := false) (nu_out := 0) (Nat.zero_le _) hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) htl_por0 hcut_child
          exact ⟨c, false, by simp [hmono, hcut_ws, hc, m60, gd], rest_ex⟩
      · have hnb1 : nb = true := by
          cases nb with
          | false => simp at hmono
          | true => rfl
        subst hnb1
        have hne_len : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · exfalso; exact hmono (by simp [hb])
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (nu_out := 1) (le_refl _) hws hs hz hpor_pair htl_por (fun _ _ hwfc hfc => ncuts1_of_liveN hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, true, by simp [hne_len, hc, m60, gd], rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go (d := true) (nu_out := 1) (le_refl _) hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) htl_por (fun _ _ hwfc hfc => ncuts1_of_liveN hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, true, by simp [hne_len, hc, m60, gd], rest_ex⟩
    · cases nb with
      | false => simp at hpos
      | true =>
        have htl_por0 : livePorN (bopM M) (uopM M) target 0 z zs' (insert z rest) := by simpa using htl_por
        have htl_tr0 := livePorN_to_trace htl_por0
        have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
        have htr_card := liveTraceN_card htl_tr0
        rw [Finset.card_insert_of_notMem hzr] at htr_card
        have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
        obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
        have hz_props := Finset.mem_filter.mp hz
        have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
        have hws_le : ws.length ≤ k + 3 := by
          rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
          have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
          · exact Or.inr (Or.inr hlt))
        obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
        let r := l0 ++ post
        have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
        have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
        have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a ha_in
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
        have hwf_nw : WWF M pairs lanes nw := by
          subst hzeq
          exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            rcases he.mp (Or.inr hv) with h1 | hr
            · exact absurd h1 hne
            · exact ⟨hr, hne⟩
          · rintro ⟨hv, hne⟩
            rcases he.mpr (Or.inr hv) with h1 | hr
            · exact absurd h1 hne
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        have hli := laneInvN_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
        have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
        let cws := if keepA then nw :: a :: r else nw :: r
        let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
        have hnd_c : (cws.map W.tt).Nodup := by
          cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
          · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
          · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
        have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
          cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
          · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
        have hfc : (cws.map W.tt).toFinset = insert z rest := by
          cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
            constructor
            · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
            · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
            constructor
            · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
            · rintro (rfl | hv); exact Or.inl rfl
              by_cases h1 : v = a.tt
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr ⟨hv, h1⟩)
        have hlen_c : cws.length ≤ k + 3 := by
          rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
        have hcpz_gd : cpz &&& gd = gd := laneInvN_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr0) hle'
        have hpz0_gd : (pz - a.c) &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
          cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
          · exact h32c
          · have hac_bl := WWF_c_bitLane hwf_a
            have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
              (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
            rw [hsa.2 l hl] at h32c; omega
        have hcut0 : ncuts false cws = m60 := ncuts0_of_liveN0 hp hwfc (hfc ▸ htl_tr0)
        have hbase_cut : Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post) = ncuts false r := by
          simp [r, ncuts_append]
        have hun : ⟨z, cpz, cws⟩ ∈ kidsU1One M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts false l0)) r post := by
          unfold kidsU1One
          have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
          have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
          have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
            simp [nw, hzeq]
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts false l0)) (ncuts false post)) (Nat.land a.hi a.s1) =
              wsep false nw ||| ncuts false r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
          rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
          cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut0 ⊢
          · left
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
            have hcut_b : Nat.beq (wsep false nw ||| ncuts false r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut0
            simp [hle_b, hcut_b]
          · right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep false nw ||| ncuts false r) a.s0) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut0, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              change ((wsep false nw).testBit i || (ncuts false r).testBit i || (wsep false a).testBit i) =
                     ((wsep false nw).testBit i || ((wsep false a).testBit i || (ncuts false r).testBit i))
              cases (wsep false nw).testBit i <;> cases (ncuts false r).testBit i <;> cases (wsep false a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte, List.mem_singleton]; rfl
        have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU1 M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsU1 M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
            apply mem_kidsU1_app l0 [] 0 post ⟨z, cpz, cws⟩
            simpa [r] using hun
          rwa [← hws] at htmp
        have hne_cap : Nat.beq ws.length (k + 4) = false := by
          cases hb : Nat.beq ws.length (k + 4)
          · rfl
          · have := Nat.beq_eq.mp hb; omega
        exact ⟨⟨z, cpz, cws⟩, false, by simp [hne_cap, hmem_un, m60, gd], zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por0⟩
theorem nopt1F_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avM_fn p.1)) :
    ∀ (k : ℕ) (nb : Bool) (ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvN avM_fn lanes k nb.toNat pz ws →
      livePorN (bopM M) (uopM M) target nb.toNat ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k nb ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro nb ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [nopt1F, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro nb ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePorN_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro nb ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePorN_to_trace hpor) hle
      | succ k =>
        intro nb ls pz zs ws hnd hwf hinv hpor hle
        change step1F M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) false)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) true)
          nb ls pz ws = true
        have hst := step1F_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) false)
          (nopt1F M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) true)
          nb ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right
          obtain ⟨c, nb', hmem, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL1 hp hL_ok hnd hwf hinv hpor hle hg
          simp only [lenW_eq]
          by_cases hmono : (!nb || Nat.beq ws.length (k + 4)) = true
          · simp only [hmono, ↓reduceIte] at hmem ⊢
            obtain ⟨hcut_ws, rfl, hcb⟩ := hmem
            have hcb_eq : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true := Nat.beq_eq.mpr hcut_ws
            simp only [hcb_eq, ↓reduceIte, List.any_eq_true]
            exact ⟨c, hcb, ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
          · simp only [hmono, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at hmem ⊢
            rcases hmem with ⟨rfl, hcb⟩ | ⟨rfl, hcu⟩
            · left; exact ⟨c, hcb, ih true c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
            · right; exact ⟨c, hcu, ih false c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 5288731340
lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefute (M k : ℕ) : Prop := ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avM M)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
def isNotOp : GateOp → Bool
  | GateOp.not => true
  | _ => false
def notCountL (gs : List Gate) : ℕ :=
  (gs.filter fun g => isNotOp g.op).length
lemma notCountL_eq_notCount (C : Circuit) : notCountL C.gates = PEqualNP.NotBracket.notCount C := by
  unfold notCountL PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildNM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (notCountL gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    have hnc_le : notCountL gs ≤ notCountL (g :: gs) := by
      unfold notCountL; rw [List.filter_cons]; split_ifs <;> simp
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (buildN_mono_nu (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho) hnc_le)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        buildN_mono_nu (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho) hnc_le⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      have hnc_succ : notCountL (g :: gs) = notCountL gs + 1 := by
        unfold notCountL; rw [List.filter_cons, if_pos (by simp [isNotOp, hnot])]; simp
      have hsub : notCountL (g :: gs) - 1 = notCountL gs := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz,
        hsub.symm ▸ ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (5288731340 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)
def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)
theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]
theorem permGateWord_buildN (xs : List (Nat × Nat)) (m g : Nat) (k nu : Nat) (s : Finset Nat) :
    buildN (bopM m) (uopM m) g k nu s →
    buildN (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k nu (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing nu s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨hpos,a,ha,z,hz,next⟩)
    · exact Or.inl (ih nu s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih nu _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨hpos, f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih (nu - 1) _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avMA M A)
def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)
def inpA (am : ℕ) : List ℕ := maskList INP_ALL am
theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h
theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h
theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩
theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (buildN_subset hb (avMA_mono h))
theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'
theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))
theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h
theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)
def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePorN (bopM M) (uopM M) (TARGET_FULL &&& M) 1 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_porN hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem
def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]
theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots
theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_buildN xs M (TARGET_FULL &&& M) k 1 (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'
theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots
def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots
theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots
theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
theorem subRefuteFrom_mono_k {M k1 k2 : ℕ} {A : List ℕ} (hle : k1 ≤ k2)
    (h : SubRefuteFrom M A k2) : SubRefuteFrom M A k1 :=
  fun hb => h (buildN_mono hb hle (le_refl 1))
theorem rootFree_req_mono {M K : ℕ} {A req req' : List ℕ}
    (hsub : req'.all (fun r => req.contains r) = true) (h : RootFree M A K req') : RootFree M A K req :=
  fun zs S hle hS hreq hpor =>
    h zs S hle hS (fun r hr => hreq r (List.contains_iff_mem.mp (List.all_eq_true.mp hsub r hr))) hpor
theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (buildN_subset (buildN_mono (liveTraceN_to_buildN (livePorN_to_trace hpor)) hle (le_refl 1)) hS)
theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  exact hRoots l hl_root zs hzs_le hpor'
theorem prove_exactRootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hSingle : okRoot m60 guard binit K inpw = true →
      !nopt1F M target ngoal m60 guard K true 0 (Nat.sub binit (sumC inpw)) inpw = true) :
    RootFree M A K A := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_eq : l = inpw := by
    apply List.filter_eq_self.mpr
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw)
    have hru := hreq u hu_in
    rw [hu_eq] at hru
    exact decide_eq_true hru
  have hwf_l : ∀ w ∈ inpw, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  have hl_fs : (inpw.map W.tt).toFinset = S := by
    rw [← hl_eq]
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorN (bopM M) (uopM M) target 1 0 zs (inpw.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorN_to_trace hpor'
  have hcard_l : inpw.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hnd_inpw, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC inpw) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC inpw) inpw := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC inpw) &&& guard = guard := by
    rw [hguard]
    exact laneInvN_guard (avM_fn := fun M' => avMA M' A) hL_props hnd_inpw hwf_l hinv_l htr' hzs_le
  have hne : inpw.isEmpty = false := by
    cases hl : inpw
    · exfalso
      have h1 := ncuts1_of_liveN hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K inpw = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq inpw.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveN hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveN hpairs hnd_inpw hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveN hpairs hnd_inpw hwf_l htr' hzs_le h
      · rfl
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC inpw) zs inpw hnd_inpw hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := hSingle hok
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC inpw) inpw = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_exactRootKillS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hKill : !okRoot m60 guard binit K (mkInpwA M target lanes A) = true) :
    RootFree M A K A :=
  prove_exactRootFree (checkNodeA_mk hchk) hL (fun h => by rw [h] at hKill; exact Bool.noConfusion hKill)
theorem prove_exactRootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoot : ([⟨0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩] : List St).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K A :=
  prove_exactRootFree (checkNodeA_mk hchk) hL (fun _ => by simpa using hRoot)
theorem fullRootImpossible {K m : ℕ}
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (h : RootFree CELL_FULL (inpA m) K (inpA m)) (zs : List ℕ) (hk : zs.length ≤ K) :
    ¬ livePorN (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL 1 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& CELL_FULL = x ∧ x ≠ 0 ∧ x ≠ CELL_FULL := by
    have hp := List.all_eq_true.mp hprop x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true, land_eq, and_assoc] using hp
  have ht : TARGET_FULL &&& CELL_FULL = TARGET_FULL := hTARGET_proper.2.2
  rw [← ht]
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx
theorem fullRefute {K m60 ngoal : ℕ} {masks : List ℕ}
    (hchk : checkNodeS CELL_FULL TARGET_FULL ngoal m60 0 0 K [] = true)
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hcov : ((mkInpwA CELL_FULL TARGET_FULL [] INP_ALL).sublists.filter
      (fun l => reqIn CELL_FULL [] l && okRoot m60 0 0 K l)).all
      (fun l => masks.any (fun m => l.map W.tt == inpA m)) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) :
    SubRefute CELL_FULL K := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) hchk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp hcov l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible hprop (every m hm) zs hz hp
theorem srM {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true) (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k := subRefuteFrom_mono h h'
theorem srF (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k := subRefuteFrom_of_full am h
theorem srK {M k1 k2 : ℕ} {A : List ℕ} (hle : k1 ≤ k2) (h : SubRefuteFrom M A k2) : SubRefuteFrom M A k1 := subRefuteFrom_mono_k hle h
theorem srA {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h
theorem sOfA {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h
theorem trA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M') (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A') (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := transportA xs hM hT hA h
theorem rSp (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true) (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := rootFree_split w hA h1 h2
theorem rRm {M K : ℕ} {A req req' : List ℕ} (hsub : req'.all (fun r => req.contains r) = true) (h : RootFree M A K req') : RootFree M A K req := rootFree_req_mono hsub h
theorem rSub {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) : RootFree M A K req := rootFree_of_subRefuteFrom req h
theorem sRF {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) : SubRefuteFrom M A K := subRefuteFrom_of_rootFree h
theorem bL {a b : Bool} (h : (a && b) = true) : a = true := (Bool.and_eq_true a b ▸ h).1
theorem bR {a b : Bool} (h : (a && b) = true) : b = true := (Bool.and_eq_true a b ▸ h).2
theorem bLL {a b c : Bool} (h : ((a && b) && c) = true) : a = true := bL (bL h)
theorem bLR {a b c : Bool} (h : ((a && b) && c) = true) : b = true := bR (bL h)
theorem bRL {a b c : Bool} (h : (a && (b && c)) = true) : b = true := bL (bR h)
theorem bRR {a b c : Bool} (h : (a && (b && c)) = true) : c = true := bR (bR h)
def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun a => Nat.land a M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
lemma mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1⟩
    exact ⟨⟨a, ha, rfl⟩, fun h => by simp [h] at h0, fun h => by simp [h] at h1⟩
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1⟩
    exact ⟨⟨a, ha, rfl⟩, Bool.eq_false_iff.mpr (fun h => h0 (Nat.beq_eq.mp h)), Bool.eq_false_iff.mpr (fun h => h1 (Nat.beq_eq.mp h))⟩
def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  (avList M A).all (fun x => (avList M' A').contains (permGateWord xs x))
theorem trAF {xs : List (ℕ × ℕ)} {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12⟩ := hchk
  intro hb
  have hb' := permGateWord_buildN xs M (TARGET_FULL &&& M) k 1 (avMA M A) hb
  rw [hM, hT] at hb'
  apply h
  apply buildN_subset hb'
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact mem_avList_iff_mem_avMA.mp (h12 x (mem_avList_iff_mem_avMA.mpr hx))
lemma maskList_nodup : ∀ (xs : List ℕ) (m : ℕ), xs.Nodup → (maskList xs m).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, m, hnd => by
    rw [List.nodup_cons] at hnd
    unfold maskList
    split_ifs
    · rw [List.nodup_cons]
      exact ⟨fun hmem => hnd.1 (maskList_sub xs (m / 2) x hmem), maskList_nodup xs (m / 2) hnd.2⟩
    · exact maskList_nodup xs (m / 2) hnd.2
def checkSingleKill (M_sub K_sub K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land M_sub CELL_FULL) M_sub &&
  !Nat.beq (Nat.land TARGET_FULL M_sub) 0 &&
  !Nat.beq (Nat.land TARGET_FULL M_sub) M_sub &&
  Nat.ble K ((A.filter (fun u => isFlatOn M_sub u)).length + K_sub)
theorem prove_exactRootSingleKill {M_sub K_sub K m : ℕ}
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hnd : INP_ALL.Nodup)
    (hKill : checkSingleKill M_sub K_sub K (inpA m) = true)
    (hL : SubRefuteFrom M_sub (inpA m) K_sub) :
    RootFree CELL_FULL (inpA m) K (inpA m) := by
  unfold checkSingleKill at hKill
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq] at hKill
  obtain ⟨⟨⟨hM_sub, ht0_b⟩, ht1_b⟩, hlen_ge⟩ := hKill
  have ht0 : TARGET_FULL &&& M_sub ≠ 0 := fun h => by simp [h] at ht0_b
  have ht1 : TARGET_FULL &&& M_sub ≠ M_sub := fun h => by simp [h] at ht1_b
  have ht : TARGET_FULL &&& CELL_FULL = TARGET_FULL := hTARGET_proper.2.2
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& CELL_FULL = x ∧ x ≠ 0 ∧ x ≠ CELL_FULL := by
    have hp := List.all_eq_true.mp hprop x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true, land_eq, and_assoc] using hp
  intro zs S hzs_le hS_sub hreq hpor
  rw [ht] at hpor
  have hS_eq : S = (inpA m).toFinset := by
    ext x
    constructor
    · intro hx
      have hav := hS_sub hx
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
      rcases hav with ⟨⟨u, hu, rfl⟩, _, _⟩
      rw [(valid hu).1]; exact List.mem_toFinset.mpr hu
    · intro hx
      have hu := List.mem_toFinset.mp hx
      have hr := hreq x hu
      rwa [(valid hu).1] at hr
  subst hS_eq
  have htr := livePorN_to_trace hpor
  have hav_fs : ∀ t ∈ (inpA m).toFinset, inAvailM M_sub (avMA M_sub (inpA m)) (t &&& M_sub) := by
    intro t ht_in
    have hu := List.mem_toFinset.mp ht_in
    by_cases h0 : t &&& M_sub = 0
    · exact Or.inl h0
    · by_cases h1 : t &&& M_sub = M_sub
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc_le, hbm⟩ := liveTraceN_proj_submat hM_sub ht0 ht1 zs 1 (inpA m).toFinset (avMA M_sub (inpA m)) htr hav_fs
  have hnd_m : (inpA m).Nodup := maskList_nodup INP_ALL m hnd
  have hflt_eq : ((inpA m).toFinset.filter (fun w => isFlatOn M_sub w = true)) =
      ((inpA m).filter (fun w => isFlatOn M_sub w)).toFinset := by
    ext x; simp
  have hflt_card : ((inpA m).toFinset.filter (fun w => isFlatOn M_sub w = true)).card =
      ((inpA m).filter (fun w => isFlatOn M_sub w)).length := by
    rw [hflt_eq, List.toFinset_card_of_nodup (hnd_m.filter _)]
  have hmc_le_k : mc ≤ K_sub := by omega
  exact hL (buildN_mono hbm hmc_le_k (le_refl 1))
def genRootsGo (m60 guard K : ℕ) (req : List ℕ) (M : ℕ) :
    List W → List ℕ → ℕ → ℕ → ℕ → List W → List St
  | [], _, len, pz, cut1, acc =>
      Bool.rec (motive := fun _ => List St) []
        (let l := acc.reverse
         Bool.rec (motive := fun _ => List St) [] [⟨0, pz, l⟩]
           (Bool.rec (motive := fun _ => Bool)
             (Bool.rec (motive := fun _ => Bool) true (disjPair m60 l) (Nat.beq len K))
             (Nat.beq (ncuts false l) m60)
             (Nat.beq len (K + 1))))
        (!acc.isEmpty && Nat.beq cut1 m60)
  | w :: ws, sufs, len, pz, cut1, acc =>
      List.rec (motive := fun _ => List St) []
        (fun suf sufsTl _ =>
          let om :=
            Bool.rec (motive := fun _ => List St)
              (Bool.rec (motive := fun _ => List St) []
                (genRootsGo m60 guard K req M ws sufsTl len pz cut1 acc)
                (Nat.beq (Nat.lor cut1 suf) m60))
              []
              (req.any (fun r => Nat.beq (Nat.land r M) w.tt))
          let incl :=
            Bool.rec (motive := fun _ => List St) []
              (stT (Nat.sub pz w.c) fun pz' =>
                Bool.rec (motive := fun _ => List St) []
                  (stT (Nat.lor cut1 w.s1) fun cut1' =>
                    Bool.rec (motive := fun _ => List St) []
                      (genRootsGo m60 guard K req M ws sufsTl (Nat.succ len) pz' cut1' (w :: acc))
                      (Nat.beq (Nat.lor cut1' suf) m60))
                  (Nat.beq (Nat.land pz' guard) guard))
              (Nat.ble (Nat.succ len) (K + 1))
          om ++ incl)
        sufs
def genRoots (m60 guard binit K : ℕ) (req : List ℕ) (M : ℕ) (inpw : List W) : List St :=
  genRootsGo m60 guard K req M inpw (mkSufL true inpw) 0 binit 0 []
lemma sumC_append (l1 l2 : List W) : sumC (l1 ++ l2) = sumC l1 + sumC l2 := by
  induction l1 with
  | nil => simp [sumC]
  | cons w ws ih => change w.c + sumC (ws ++ l2) = (w.c + sumC ws) + sumC l2; omega
lemma sumC_reverse (l : List W) : sumC l.reverse = sumC l := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.reverse_cons, sumC_append, ih]
    change sumC ws + (w.c + 0) = w.c + sumC ws; omega
lemma testBit_m60 (n r : ℕ) : (2 ^ n - 1).testBit r = decide (r < n) := by
  have h1 := Nat.testBit_two_pow_sub_one n r
  exact h1
lemma WWF_s1_lt {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) (hr : pairs.length ≤ r) : w.s1.testBit r = false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  have hn : ¬ r < pairs.length := by omega
  simp [hn]
lemma ncuts_testBit_false_ge {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {d : Bool}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (r : ℕ) (hr : pairs.length ≤ r) :
    (ncuts d ws).testBit r = false := by
  rw [testBit_ncuts]
  simp only [List.any_eq_false]
  intro w hw
  have h1 := WWF_s1_lt (hwf w hw) r hr
  cases d
  · change ¬ (w.s0.testBit r = true)
    rw [(hwf w hw).hs0, Nat.testBit_land, h1, Bool.and_false]; decide
  · change ¬ (w.s1.testBit r = true)
    rw [h1]; decide
lemma ncuts_true_of_false {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (h : ncuts false ws = 2 ^ pairs.length - 1) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < pairs.length
  · have hm : (2 ^ pairs.length - 1).testBit r = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hr
    rw [hm]
    have hf := congrArg (fun x => x.testBit r) h
    rw [hm, testBit_ncuts, List.any_eq_true] at hf
    obtain ⟨w, hw, hws0⟩ := hf
    rw [testBit_ncuts, List.any_eq_true]
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true at hws0
    rw [(hwf w hw).hs0, Nat.testBit_land, Bool.and_eq_true] at hws0
    exact hws0.2
  · have hge : pairs.length ≤ r := by omega
    rw [ncuts_testBit_false_ge hwf r hge, Nat.testBit_two_pow_sub_one]
    simp [hr]
lemma lor_ncuts_sublist_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {l1 l2 ws : List W} (hsub : l2.Sublist ws)
    (hwf1 : ∀ w ∈ l1, WWF M pairs lanes w) (hwfw : ∀ w ∈ ws, WWF M pairs lanes w)
    (hfull : ncuts true (l1 ++ l2) = 2 ^ pairs.length - 1) :
    Nat.lor (ncuts true l1) (ncuts true ws) = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  change ((ncuts true l1) ||| (ncuts true ws)).testBit r = _
  rw [Nat.testBit_lor]
  by_cases hr : r < pairs.length
  · have hm : (2 ^ pairs.length - 1).testBit r = true := by rw [Nat.testBit_two_pow_sub_one]; simpa using hr
    rw [hm]
    have hf := congrArg (fun x => x.testBit r) hfull
    rw [hm, ncuts_append, Nat.testBit_lor, Bool.or_eq_true] at hf
    rcases hf with h1 | h2
    · rw [h1, Bool.true_or]
    · rw [testBit_ncuts, List.any_eq_true] at h2
      obtain ⟨w, hw, hwr⟩ := h2
      have hws : (ncuts true ws).testBit r = true := by
        rw [testBit_ncuts, List.any_eq_true]
        exact ⟨w, hsub.subset hw, hwr⟩
      rw [hws, Bool.or_true]
  · have hge : pairs.length ≤ r := by omega
    rw [ncuts_testBit_false_ge hwf1 r hge, ncuts_testBit_false_ge hwfw r hge, Nat.testBit_two_pow_sub_one]
    simp [hr]
lemma guard_prefix_mono {M K : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hK15 : K ≤ 15) (hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K)
    {p q : List W} (hwf_p : ∀ w ∈ p, WWF M pairs lanes w) (hwf_q : ∀ w ∈ q, WWF M pairs lanes w)
    (hlen : (p ++ q).length ≤ K + 1)
    (hg : (packedBInit K lanes - sumC (p ++ q)) &&& packedGuard lanes.length = packedGuard lanes.length) :
    (packedBInit K lanes - sumC p) &&& packedGuard lanes.length = packedGuard lanes.length := by
  have hbi := packedBInit_props K lanes (by omega)
    (fun r hr => ⟨(hL_bnd r hr).1, by have := (hL_bnd r hr).2; omega⟩)
  have hwf_pq : ∀ w ∈ p ++ q, WWF M pairs lanes w := fun w hw => by
    rcases List.mem_append.mp hw with hp | hq
    · exact hwf_p w hp
    · exact hwf_q w hq
  have hsc_pq := sumC_props hwf_pq (by omega)
  have hsc_p := sumC_props hwf_p (by simp at hlen; omega)
  have hsub_pq := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC (p ++ q)) hbi.1 hsc_pq.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc_pq.2 idx hidx).1]; have := (hsc_pq.2 idx hidx).2; omega)
  have hsub_p := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC p) hbi.1 hsc_p.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc_p.2 idx hidx).1]; have := (hsc_p.2 idx hidx).2; simp at hlen; omega)
  rw [laneVal_guard_iff lanes.length _ hsub_pq.1] at hg
  rw [laneVal_guard_iff lanes.length _ hsub_p.1]
  intro idx hidx
  have h1 := hg idx hidx
  rw [hsub_pq.2 idx hidx, (hsc_pq.2 idx hidx).1] at h1
  rw [hsub_p.2 idx hidx, (hsc_p.2 idx hidx).1]
  have hle_sl : sumLaneC p idx ≤ sumLaneC (p ++ q) idx := by
    clear h1 hsub_pq hsub_p hsc_pq hsc_p hbi hg hwf_pq hwf_p hwf_q hlen
    induction p with
    | nil => simp [sumLaneC]
    | cons w ws ih => simp only [List.cons_append, sumLaneC]; exact Nat.add_le_add_left ih _
  omega
lemma mem_genRootsGo_of_okRoot {M K : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {req : List ℕ}
    (hK15 : K ≤ 15) (hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K) :
    ∀ (ws acc l2 : List W),
      l2.Sublist ws →
      ((acc.reverse ++ ws).map W.tt).Nodup →
      (∀ w ∈ acc.reverse ++ ws, WWF M pairs lanes w) →
      reqIn M req (acc.reverse ++ l2) = true →
      okRoot (2 ^ pairs.length - 1) (packedGuard lanes.length) (packedBInit K lanes) K (acc.reverse ++ l2) = true →
      (⟨0, packedBInit K lanes - sumC (acc.reverse ++ l2), acc.reverse ++ l2⟩ : St) ∈
        genRootsGo (2 ^ pairs.length - 1) (packedGuard lanes.length) K req M ws (mkSufL true ws)
          acc.length (packedBInit K lanes - sumC acc.reverse) (ncuts true acc.reverse) acc := by
  intro ws; induction ws with
  | nil =>
    intro acc l2 hsub _ hwf _ hok
    cases hsub
    simp only [List.append_nil] at hwf hok ⊢
    unfold okRoot at hok
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_eq] at hok
    obtain ⟨⟨⟨⟨hne, hlen⟩, hgd⟩, hnc⟩, hdj⟩ := hok
    have hacc_ne : (!acc.isEmpty) = true := by
      cases acc with
      | nil => simp at hne
      | cons _ _ => rfl
    have hcut1 : ncuts true acc.reverse = 2 ^ pairs.length - 1 := by
      cases hlen_eq : acc.length.beq (K + 1)
      · simp [hlen_eq] at hnc; exact hnc
      · simp [hlen_eq] at hnc; exact ncuts_true_of_false hwf hnc
    unfold genRootsGo
    have hcond1 : (!acc.isEmpty && Nat.beq (ncuts true acc.reverse) (2 ^ pairs.length - 1)) = true := by
      simp [hacc_ne, hcut1]
    have hcond2 : Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true (disjPair (2 ^ pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
        (Nat.beq (ncuts false acc.reverse) (2 ^ pairs.length - 1))
        (Nat.beq acc.length (K + 1)) = true := by
      cases h1 : acc.length.beq (K + 1)
      · simp only [brec, Bool.false_eq_true, ↓reduceIte]
        cases h2 : acc.length.beq K
        · rfl
        · simp only [brec, ↓reduceIte]
          have hKeq : acc.length = K := Nat.beq_eq.mp h2
          simp [hKeq] at hdj; exact hdj
      · simp only [brec, ↓reduceIte]; simp [h1] at hnc; exact Nat.beq_eq.mpr hnc
    rw [hcond1]
    change (⟨0, packedBInit K lanes - sumC acc.reverse, acc.reverse⟩ : St) ∈
      Bool.rec (motive := fun _ => List St) [] [⟨0, packedBInit K lanes - sumC acc.reverse, acc.reverse⟩]
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) true (disjPair (2 ^ pairs.length - 1) acc.reverse) (Nat.beq acc.length K))
          (Nat.beq (ncuts false acc.reverse) (2 ^ pairs.length - 1))
          (Nat.beq acc.length (K + 1)))
    rw [hcond2]
    exact List.mem_singleton_self _
  | cons w ws ih =>
    intro acc l2 hsub hnd hwf hreq hok
    have hwf_acc : ∀ x ∈ acc.reverse, WWF M pairs lanes x := fun x hx => hwf x (List.mem_append_left _ hx)
    have hwf_w : WWF M pairs lanes w := hwf w (List.mem_append_right _ (List.mem_cons_self))
    have hwf_ws : ∀ x ∈ ws, WWF M pairs lanes x := fun x hx => hwf x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hwf_l : ∀ x ∈ acc.reverse ++ l2, WWF M pairs lanes x := fun x hx => by
      rcases List.mem_append.mp hx with ha | hl
      · exact hwf_acc x ha
      · exact hwf x (List.mem_append_right _ (hsub.subset hl))
    have hok_u := hok
    unfold okRoot at hok_u
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, Nat.beq_eq, land_eq] at hok_u
    have hcut_full : ncuts true (acc.reverse ++ l2) = 2 ^ pairs.length - 1 := by
      have hnc := hok_u.1.2
      cases hlen_eq : (acc.length + l2.length).beq (K + 1)
      · simp [hlen_eq] at hnc; exact hnc
      · simp [hlen_eq] at hnc; exact ncuts_true_of_false hwf_l hnc
    rw [mkSufL_spec true (w :: ws)]
    unfold genRootsGo
    simp only [List.mem_append]
    cases hsub with
    | cons _ hsub' =>
      left
      have hnot_req : req.any (fun r => Nat.beq (Nat.land r M) w.tt) = false := by
        cases hr_any : req.any (fun r => Nat.beq (Nat.land r M) w.tt)
        · rfl
        · exfalso
          obtain ⟨r, hr_in, hr_eq⟩ := List.any_eq_true.mp hr_any
          have hreq_all := List.all_eq_true.mp hreq r hr_in
          rw [List.contains_iff_mem] at hreq_all
          have hwt_eq : Nat.land r M = w.tt := Nat.beq_eq.mp hr_eq
          rw [hwt_eq] at hreq_all
          rw [List.map_append, List.nodup_append] at hnd
          obtain ⟨hnd1, hnd2, hdisj⟩ := hnd
          rw [List.map_cons, List.nodup_cons] at hnd2
          rw [List.map_append, List.mem_append] at hreq_all
          rcases hreq_all with h_in_acc | h_in_l2
          · exact hdisj w.tt h_in_acc w.tt (List.mem_cons_self) rfl
          · exact hnd2.1 ((List.Sublist.map W.tt hsub').subset h_in_l2)
      have hsuf_ok : Nat.lor (ncuts true acc.reverse) (ncuts true ws) = 2 ^ pairs.length - 1 :=
        lor_ncuts_sublist_eq_m60 hsub' hwf_acc hwf_ws hcut_full
      simp only [hnot_req, hsuf_ok, Nat.beq_refl, brec, Bool.false_eq_true, ↓reduceIte]
      have hnd' : ((acc.reverse ++ ws).map W.tt).Nodup := by
        have hsub_all : (acc.reverse ++ ws).Sublist (acc.reverse ++ (w :: ws)) :=
          List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self w ws)
        exact hnd.sublist (hsub_all.map W.tt)
      have hwf' : ∀ x ∈ acc.reverse ++ ws, WWF M pairs lanes x := fun x hx => by
        rcases List.mem_append.mp hx with ha | hw2
        · exact hwf_acc x ha
        · exact hwf_ws x hw2
      exact ih acc l2 hsub' hnd' hwf' hreq hok
    | cons_cons _ hsub' =>
      rename_i l2'
      right
      have hlen_succ : Nat.ble (Nat.succ acc.length) (K + 1) = true := by
        apply Nat.ble_eq.mpr
        have hl := hok_u.1.1.1.2
        simp only [List.length_append, List.length_reverse, List.length_cons] at hl
        omega
      have happ : (w :: acc).reverse ++ l2' = acc.reverse ++ (w :: l2') := by simp
      have hsum_w : sumC (w :: acc).reverse = sumC acc.reverse + w.c := by
        rw [List.reverse_cons, sumC_append]; change sumC acc.reverse + (w.c + 0) = _; omega
      have hpz_eq : Nat.sub (packedBInit K lanes - sumC acc.reverse) w.c =
          packedBInit K lanes - sumC (w :: acc).reverse := by
        rw [hsum_w]; exact Nat.sub_sub _ _ _
      have hwf_wacc : ∀ x ∈ (w :: acc).reverse, WWF M pairs lanes x := fun x hx => by
        rw [List.reverse_cons, List.mem_append, List.mem_singleton] at hx
        rcases hx with ha | rfl
        · exact hwf_acc x ha
        · exact hwf_w
      have hwf_l2' : ∀ x ∈ l2', WWF M pairs lanes x := fun x hx => hwf_ws x (hsub'.subset hx)
      have hgd_pref : (packedBInit K lanes - sumC (w :: acc).reverse) &&& packedGuard lanes.length =
          packedGuard lanes.length := by
        apply guard_prefix_mono hK15 hL_bnd hwf_wacc hwf_l2'
        · rw [happ]; exact hok_u.1.1.1.2
        · rw [happ]; exact hok_u.1.1.2
      have hcut1_eq : Nat.lor (ncuts true acc.reverse) w.s1 = ncuts true (w :: acc).reverse := by
        rw [List.reverse_cons, ncuts_append]
        change (ncuts true acc.reverse) ||| w.s1 = (ncuts true acc.reverse) ||| (w.s1 ||| 0)
        simp
      have hsuf_ok : Nat.lor (ncuts true (w :: acc).reverse) (ncuts true ws) = 2 ^ pairs.length - 1 := by
        apply lor_ncuts_sublist_eq_m60 hsub' hwf_wacc hwf_ws
        rw [happ]; exact hcut_full
      simp only [hlen_succ, brec, ↓reduceIte, stT_eq, hpz_eq, land_eq, hgd_pref, Nat.beq_refl, hcut1_eq, hsuf_ok]
      have hnd' : (((w :: acc).reverse ++ ws).map W.tt).Nodup := by
        simpa [List.reverse_cons, List.append_assoc] using hnd
      have hwf' : ∀ x ∈ (w :: acc).reverse ++ ws, WWF M pairs lanes x := by
        simpa [List.reverse_cons, List.append_assoc] using hwf
      have hres := ih (w :: acc) l2' hsub' hnd' hwf' (by rw [happ]; exact hreq) (by rw [happ]; exact hok)
      simpa [happ] using hres
theorem prove_rootFreeG {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K req M inpw).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  have hchk0 := hchk
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) 1 (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := fun p hp => ⟨(hL_chk p hp).1.2, (hL_chk p hp).2⟩
  have hwf_all : ∀ w ∈ inpw, WWF M pairs lanes w := fun w hw => checkW_WWF (hwf_inpw w hw)
  apply coverByRoots hchk0 hL
  intro l hl zs hzs_le hpor'
  obtain ⟨hl_sub_mem, hl_cond⟩ := List.mem_filter.mp hl
  have hl_sub : l.Sublist inpw := List.mem_sublists.mp hl_sub_mem
  obtain ⟨hreq_l, hok_l⟩ := Bool.and_eq_true _ _ ▸ hl_cond
  have hmem_gen : (⟨0, binit - sumC l, l⟩ : St) ∈ genRoots m60 guard binit K req M inpw := by
    unfold genRoots
    rw [hm60, hguard, hbinit]
    have h1 := mem_genRootsGo_of_okRoot hK15 hL_bnd inpw [] l hl_sub
      (by simpa using hnd_inpw) (by simpa using hwf_all)
      (by simpa using hreq_l) (by simpa [hm60, hguard, hbinit] using hok_l)
    simpa [sumC, ncuts] using h1
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw => hwf_all w (hl_sub.subset hw)
  have hl_nd : (l.map W.tt).Nodup := hnd_inpw.sublist (hl_sub.map W.tt)
  have htr' := livePorN_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceN_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvN (fun M' => avMA M' A) lanes K 1 (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMA (lanes.getD idx (0, 0)).1 A, by omega, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w (hl_sub.subset hw))
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have h1 := nopt1F_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K true 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, binit - sumC l, l⟩ hmem_gen
  change !nopt1F M target ngoal m60 guard K true 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_rootFreeGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K req M (mkInpwA M target lanes A)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFreeG (checkNodeA_mk hchk) hL hRoots
theorem prove_submatAGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K [] M (mkInpwA M target lanes A)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  subRefuteFrom_of_rootFree (prove_rootFreeGS hchk hL hRoots)
theorem prove_submatGS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (genRoots m60 guard binit K [] M (mkInpwA M target lanes INP_ALL)).all
      (fun s => !nopt1F M target ngoal m60 guard K true s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  subRefute_of_all (prove_submatAGS hchk (fun p hp => subRefuteFrom_all (hL p hp)) hRoots)
theorem fullRefuteG {K m60 ngoal : ℕ} {masks : List ℕ}
    (hchk : checkNodeS CELL_FULL TARGET_FULL ngoal m60 0 0 K [] = true)
    (hprop : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true)
    (hcov : (genRoots m60 0 0 K [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL)).all
      (fun s => masks.any (fun m => s.ws.map W.tt == inpA m)) = true)
    (every : ∀ m ∈ masks, RootFree CELL_FULL (inpA m) K (inpA m)) :
    SubRefute CELL_FULL K := by
  have hchkA := checkNodeA_mk (A := INP_ALL) hchk
  have hchk0 := hchkA
  unfold checkNodeA at hchkA
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchkA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, _⟩,
    hnd_inpw⟩, hwf_inpw⟩, _⟩, _⟩ := hchkA
  let pairs := mkPairs CELL_FULL TARGET_FULL (List.range NM)
  have hwf_all : ∀ w ∈ mkInpwA CELL_FULL TARGET_FULL [] INP_ALL, WWF CELL_FULL pairs [] w :=
    fun w hw => checkW_WWF (hwf_inpw w hw)
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  apply coverByRoots hchk0 ball_nil
  intro l hl zs hz hp
  obtain ⟨hl_sub_mem, hl_cond⟩ := List.mem_filter.mp hl
  have hl_sub : l.Sublist (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) := List.mem_sublists.mp hl_sub_mem
  obtain ⟨hreq_l, hok_l⟩ := Bool.and_eq_true _ _ ▸ hl_cond
  have hmem_gen : (⟨0, 0 - sumC l, l⟩ : St) ∈
      genRoots m60 0 0 K [] CELL_FULL (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) := by
    unfold genRoots
    have h1 := mem_genRootsGo_of_okRoot (lanes := []) hK15 (fun _ h => by cases h)
      (mkInpwA CELL_FULL TARGET_FULL [] INP_ALL) [] l hl_sub
      (by simpa using hnd_inpw) (by simpa using hwf_all)
      (by simpa using hreq_l) (by simpa [hm60, packedGuard, packedBInit] using hok_l)
    rw [hm60]
    simpa [sumC, ncuts, packedGuard, packedBInit] using h1
  have h := List.all_eq_true.mp hcov ⟨0, 0 - sumC l, l⟩ hmem_gen
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible hprop (every m hm) zs hz hp
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x CELL_FULL == x) && (x != 0) && (x != CELL_FULL)) = true := by decide +kernel
lemma fullInputNodup : INP_ALL.Nodup := by decide +kernel

abbrev M0 : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev Lnil : List (ℕ × ℕ) := []
abbrev RF (m : ℕ) := RootFree 68719476735 (inpA m) 13 (inpA m)
abbrev SR (M am k : ℕ) := SubRefuteFrom M (inpA am) k
lemma mS {M k : ℕ} {A A' : List ℕ} (h' : SubRefuteFrom M A' k) (h : A.all (fun a => A'.contains a) = true) : SubRefuteFrom M A k := srM h h'
abbrev pA := @prove_submatAGS
abbrev pG := @prove_rootFreeGS
abbrev mI := mkInpwA
abbrev cS := checkNodeS
abbrev gR := genRoots
abbrev pSK {Ms Ks m : ℕ} (hL : SR Ms m Ks) (hk : checkSingleKill Ms Ks 13 (inpA m) = true) : RF m := prove_exactRootSingleKill fullInputProper fullInputNodup hk hL
abbrev okA (M t ng m6 g bi k : ℕ) (l : List (ℕ × ℕ)) (A : List ℕ) : Bool := cS M t ng m6 g bi k l && (gR m6 g bi k [] M (mI M t l A)).all (fun s => !nopt1F M t ng m6 g k true s.ls s.pz s.ws)
lemma pAO {M k : ℕ} {A : List ℕ} (t ng m6 g bi : ℕ) (l : List (ℕ × ℕ)) (h : okA M t ng m6 g bi k l A = true) (hL : ∀ p ∈ l, SubRefuteFrom p.1 A (p.2 - 1)) : SubRefuteFrom M A k := by have h' := Bool.and_eq_true _ _ ▸ h; exact pA h'.1 hL h'.2
abbrev okG (M t ng m6 g bi k : ℕ) (l : List (ℕ × ℕ)) (A req : List ℕ) : Bool := cS M t ng m6 g bi k l && (gR m6 g bi k req M (mI M t l A)).all (fun s => !nopt1F M t ng m6 g k true s.ls s.pz s.ws)
lemma pGO {M k : ℕ} {A req : List ℕ} (t ng m6 g bi : ℕ) (l : List (ℕ × ℕ)) (h : okG M t ng m6 g bi k l A req = true) (hL : ∀ p ∈ l, SubRefuteFrom p.1 A (p.2 - 1)) : RootFree M A k req := by have h' := Bool.and_eq_true _ _ ▸ h; exact pG h'.1 hL h'.2
lemma tF {M M' k : ℕ} {A A' : List ℕ} (h' : SubRefuteFrom M' A' k) (xs : List (ℕ × ℕ)) (h : checkTransportA xs M M' A A' = true) : SubRefuteFrom M A k := trAF h h'
lemma rSp2 (w : ℕ) {M K : ℕ} {A A' req : List ℕ} (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) (hA : A.all (fun a => a == w || A'.contains a) = true) : RootFree M A K req := rootFree_split w hA h1 h2
lemma hFullChk : cS 68719476735 5288731340 63430745395 M0 0 0 13 Lnil = true := by decide +kernel
lemma s62 : SR 153957 1021 7 := pAO 131140 22817 0x3ffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s62_325 : SR 153957 325 7 := mS s62 (by decide +kernel)
lemma s69 : SR 87381 1022 7 := tF s62_325 [(16,17),(12,14),(10,11),(5,10),(4,5),(2,6),(0,8)] (by decide +kernel)
lemma s1 : SR 22900901184 4063 6 := pAO 4580180032 18320721152 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s1_1362 : SR 22900901184 1362 6 := mS s1 (by decide +kernel)
lemma s70 : SR 91542 4094 6 := tF s1_1362 [(33,34),(31,33),(29,32),(27,31),(25,30),(24,25),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(9,15),(7,12),(6,7),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel)
lemma s71 : SR 352322901 4094 6 := tF s1_1362 [(33,34),(31,33),(29,32),(27,31),(25,30),(23,29),(22,27),(21,25),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(9,13),(7,12),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel)
lemma s72 : SR 352407573 4094 6 := tF s1_1362 [(33,34),(31,33),(29,32),(27,31),(25,30),(24,28),(23,29),(22,27),(21,25),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,15),(12,13),(10,12),(9,10),(8,14),(7,9),(6,16),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] (by decide +kernel)
lemma s73 : SR 369100182 4094 6 := tF s1_1362 [(33,34),(31,33),(29,32),(27,31),(25,30),(24,25),(23,29),(22,27),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(9,13),(7,12),(6,7),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel)
lemma s5 : SR 23991508992 4063 4 := pAO 4597030912 19394478080 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s5_1428 : SR 23991508992 1428 4 := mS s5 (by decide +kernel)
lemma s74 : SR 369188886 4094 4 := tF s5_1428 [(33,34),(31,33),(30,33),(29,32),(27,31),(24,30),(23,29),(22,27),(21,24),(20,23),(19,22),(18,21),(17,20),(15,19),(12,18),(11,17),(10,15),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,3)] (by decide +kernel)
lemma s74_1022 : SR 369188886 1022 4 := mS s74 (by decide +kernel)
lemma s73_1022 : SR 369100182 1022 6 := mS s73 (by decide +kernel)
lemma s72_1022 : SR 352407573 1022 6 := mS s72 (by decide +kernel)
lemma s71_1022 : SR 352322901 1022 6 := mS s71 (by decide +kernel)
lemma s70_1022 : SR 91542 1022 6 := mS s70 (by decide +kernel)
abbrev Ls75 := [(87381,8),(91542,7),(352322901,7),(352407573,7),(369100182,7),(369188886,5)]
abbrev Is75 := mI 385971671 318841028 Ls75 (inpA 1022)
abbrev fs75 (k : ℕ) (s : St) := !nopt1F 385971671 318841028 67130643 0xffffffffffffffff 0x820820820 k true s.ls s.pz s.ws
abbrev fps75 (k : ℕ) (p : Bool × St) := !nopt1F 385971671 318841028 67130643 0xffffffffffffffff 0x820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs75 : List St := gR 0xffffffffffffffff 0x820820820 0x9638e38e2 10 [] 385971671 Is75
lemma cs75 : cS 385971671 318841028 67130643 0xffffffffffffffff 0x820820820 0x9638e38e2 10 Ls75 = true := by decide +kernel
abbrev Ks75 (k : ℕ) := kids1St 385971671 0xffffffffffffffff 0x820820820 k
abbrev ESs75 := nopt1F_step_expand 385971671 318841028 67130643 0xffffffffffffffff 0x820820820
abbrev EPs75 := nopt1F_step_expandP 385971671 318841028 67130643 0xffffffffffffffff 0x820820820
abbrev Hx1 : List St := rs75
abbrev Cx1 : List (Bool × St) := Hx1.flatMap (fun s => Ks75 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx1 : Cx1.all (fps75 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex1 : Hx1.all (fs75 10) = true := ESs75 7 Hx1 (by decide +kernel) hx1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os75 : rs75.all (fs75 10) = true := ex1
lemma s75 : SR 385971671 1022 10 := pA cs75 (bc s69 (bc s70_1022 (bc s71_1022 (bc s72_1022 (bc s73_1022 (bc s74_1022 ball_nil)))))) os75
lemma s75_470 : SR 385971671 470 10 := mS s75 (by decide +kernel)
lemma s6 : SR 25082033600 991 10 := tF s75_470 [(33,34),(32,34),(31,32),(30,32),(29,31),(27,34),(23,30),(22,32),(21,31),(20,34),(19,30),(18,32),(17,31),(15,34),(11,30),(9,32),(5,31),(4,34),(3,30),(2,32),(1,31),(0,30)] (by decide +kernel)
lemma s7 : SR 647495718 4079 6 := pAO 571998212 75497506 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s8 : SR 238551054 4079 5 := pAO 171442188 67108866 16383 0 0 Lnil (by decide +kernel) ball_nil
lemma s9 : SR 749731884 4079 5 := pAO 674234380 75497504 0x3ffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s10 : SR 783810606 4079 7 := pAO 708313100 75497506 0xffffffff 0x20820 0x21860 [(647495718,7),(238551054,6),(749731884,6)] (by decide +kernel) (bc s7 (bc s8 (bc s9 ball_nil)))
lemma s7_2441 : SR 647495718 2441 6 := mS s7 (by decide +kernel)
lemma s11 : SR 15267266574 4079 6 := tF s7_2441 [(31,33),(30,31),(29,32),(28,33),(27,32),(25,27),(24,31),(23,33),(22,32),(21,31),(20,32),(19,31),(5,31),(4,5),(3,4),(2,32),(1,33)] (by decide +kernel)
lemma s12 : SR 41449684992 4079 6 := tF s7_2441 [(34,35),(33,35),(32,35),(31,32),(30,31),(28,35),(27,32),(24,31),(22,35),(21,32),(18,31),(17,35),(16,32),(15,31),(14,35),(13,32),(12,31),(11,35),(10,32),(9,31),(8,35),(7,32),(6,31),(5,35),(4,32),(3,31),(2,32),(1,31)] (by decide +kernel)
lemma s13 : SR 47982837804 4079 6 := tF s7_2441 [(34,35),(32,35),(31,32),(30,33),(28,35),(27,32),(25,27),(24,33),(23,35),(22,32),(21,33),(20,32),(19,33),(5,35),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s14 : SR 47994372096 4079 6 := tF s7_2441 [(34,35),(32,35),(31,32),(30,33),(28,35),(27,32),(25,27),(24,33),(22,35),(21,32),(19,21),(18,33),(17,35),(16,32),(15,33),(14,35),(13,32),(12,33),(11,35),(10,32),(9,33),(8,35),(7,32),(6,33),(5,35),(4,32),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s15 : SR 50175934510 4079 9 := pAO 5003280396 45172654114 0x7fffffffffffffff 0x20820820 0x228a28a1 [(783810606,8),(15267266574,7),(41449684992,7),(47982837804,7),(47994372096,7)] (by decide +kernel) (bc s10 (bc s11 (bc s12 (bc s13 (bc s14 ball_nil)))))
lemma s16 : SR 647498112 4079 5 := pAO 571998336 75499776 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s17 : SubRefuteFrom 637536678 INP_ALL 5 := pAO 570425476 67111202 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s17_1007 : SR 637536678 1007 5 := mS s17 (by decide +kernel)
lemma s16_1007 : SR 647498112 1007 5 := mS s16 (by decide +kernel)
lemma s7_1007 : SR 647495718 1007 6 := mS s7 (by decide +kernel)
lemma s18 : SR 647498150 1007 8 := pAO 571998340 75499810 0xfffffffff 0x20820 0x228a1 [(647495718,7),(647498112,6),(637536678,6)] (by decide +kernel) (bc s7_1007 (bc s16_1007 (bc s17_1007 ball_nil)))
lemma s18_395 : SR 647498150 395 8 := mS s18 (by decide +kernel)
lemma s21 : SR 47982840620 1007 8 := tF s18_395 [(34,35),(32,35),(31,32),(30,33),(28,35),(27,32),(25,27),(24,33),(23,35),(22,32),(21,33),(20,32),(19,33),(7,9),(5,35),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s23 : SR 41449687424 1007 8 := tF s18_395 [(34,35),(33,35),(32,35),(31,32),(30,31),(28,35),(27,32),(24,31),(22,35),(21,32),(18,31),(17,35),(16,32),(15,31),(14,35),(13,32),(12,31),(10,35),(9,32),(6,31),(5,35),(4,32),(3,31),(2,32),(1,31)] (by decide +kernel)
lemma s24 : SR 715653162 1007 4 := pAO 707264520 8388642 0x3ffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s25 : SR 45812809728 1007 4 := pAO 707264512 45105545216 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s26 : SR 45801799722 4079 3 := pAO 704643080 45097156642 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s26_1007 : SR 45801799722 1007 3 := mS s26 (by decide +kernel)
lemma s27 : SR 45812809770 1007 6 := pAO 707264520 45105545250 0xfffffffff 0x20820 0x22861 [(715653162,5),(45812809728,5),(45801799722,4)] (by decide +kernel) (bc s24 (bc s25 (bc s26_1007 ball_nil)))
lemma s15_1007 : SR 50175934510 1007 9 := mS s15 (by decide +kernel)
lemma s28 : SR 50175937454 1007 11 := pAO 5003281036 45172656418 0x7ffffffffffffffffffffffff 0x20820820 0x248a28a1 [(50175934510,10),(647498150,9),(47982840620,9),(41449687424,9),(45812809770,7)] (by decide +kernel) (bc s15_1007 (bc s18 (bc s21 (bc s23 (bc s27 ball_nil)))))
lemma s29 : SR 392000983 1011 11 := pAO 320413892 71587091 0xfffffffffffffffffffffffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s30 : SR 5592384 1015 7 := tF s62_325 [(21,22),(20,22),(19,20),(17,22),(16,22),(15,20),(13,18),(12,14),(11,22),(9,20),(8,18),(7,8),(6,20),(5,10),(4,6),(3,8),(2,6),(1,8),(0,8)] (by decide +kernel)
lemma s31 : SR 5768598 1015 5 := pAO 1572996 4195602 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s32 : SR 6030807 1015 7 := pAO 1573060 4457747 0x7ffffffff 32 33 [(5768598,6)] (by decide +kernel) (bc s31 ball_nil)
lemma s33 : SR 357827904 4087 6 := tF s1_1362 [(33,34),(31,33),(29,32),(27,31),(25,30),(23,29),(22,27),(21,25),(20,23),(19,21),(18,19)] (by decide +kernel)
lemma s34 : SR 357912576 4087 6 := tF s1_1362 [(33,34),(31,33),(30,31),(29,32),(27,31),(25,30),(24,28),(23,29),(22,27),(21,25),(20,23),(19,21),(18,19),(15,16),(13,16),(12,16),(11,14),(10,12),(9,16),(8,14),(7,16),(6,16)] (by decide +kernel)
lemma s16_2442 : SR 647498112 2442 5 := mS s16 (by decide +kernel)
lemma s35 : SR 5858688 4087 5 := tF s16_2442 [(28,29),(27,28),(25,27),(24,27),(22,26),(21,25),(20,21),(19,24),(18,24),(17,23),(16,21),(15,18),(14,17),(13,15),(10,11),(8,10)] (by decide +kernel)
lemma s36 : SR 374867328 4087 5 := tF s16_2442 [(28,29),(23,26),(22,23),(20,28),(19,25),(10,11),(8,10)] (by decide +kernel)
lemma s9_2825 : SR 749731884 2825 5 := mS s9 (by decide +kernel)
lemma s37 : SR 374956032 4087 5 := tF s9_2825 [(28,29),(25,27),(23,26),(22,23),(21,25),(20,28),(19,21),(15,16),(13,16),(12,13),(11,14),(10,16),(9,13),(8,14),(7,16),(6,13),(5,14),(4,16),(3,13),(2,16)] (by decide +kernel)
lemma s38 : SubRefuteFrom 5857302 INP_ALL 5 := pAO 1646596 4210706 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s38_1015 : SR 5857302 1015 5 := mS s38 (by decide +kernel)
lemma s37_1015 : SR 374956032 1015 5 := mS s37 (by decide +kernel)
lemma s36_1015 : SR 374867328 1015 5 := mS s36 (by decide +kernel)
lemma s35_1015 : SR 5858688 1015 5 := mS s35 (by decide +kernel)
lemma s34_1015 : SR 357912576 1015 6 := mS s34 (by decide +kernel)
lemma s33_1015 : SR 357827904 1015 6 := mS s33 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma F39_2 : RootFree 392000983 (inpA 1015) 11 [258048] := pGO 320413892 71587091 0xfffffffffffffffffffffffff 0x20820820820820 0x259659659248e3 [(5592384,8),(6030807,8),(357827904,7),(357912576,7),(5768598,6),(5858688,6),(374867328,6),(374956032,6),(5857302,6)] (by decide +kernel) (bc s30 (bc s32 (bc s33_1015 (bc s34_1015 (bc s31 (bc s35_1015 (bc s36_1015 (bc s37_1015 (bc s38_1015 ball_nil)))))))))
lemma t39_0 : RootFree 392000983 (inpA 1015) 11 [] := rSp2 258048 (rSub _ s29) F39_2 (by decide +kernel)
lemma s39 : SR 392000983 1015 11 := sRF t39_0
lemma s28_939 : SR 50175937454 939 11 := mS s28 (by decide +kernel)
lemma s61 : SR 49404373934 1019 11 := tF s28_939 [(28,29),(25,28),(24,28),(22,27),(18,26),(17,25),(16,24),(15,22),(14,18),(13,16)] (by decide +kernel)
lemma s63 : SR 39728601408 1021 7 := tF s62_325 [(34,35),(33,35),(32,35),(31,32),(29,35),(28,32),(27,30),(26,35),(25,32),(24,30),(23,35),(22,32),(21,30),(20,35),(19,32),(18,30),(16,35),(15,32),(13,30),(10,35),(9,32),(7,30),(5,35),(4,32),(3,30),(2,32),(1,30),(0,30)] (by decide +kernel)
lemma s64 : SR 13958644557 4093 6 := tF s7_2441 [(32,33),(31,32),(30,33),(29,30),(28,32),(27,33),(26,32),(25,33),(23,33),(22,23),(21,22),(20,32),(19,30),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,7),(5,30),(4,5),(3,4),(2,32),(1,33),(0,1)] (by decide +kernel)
lemma s65 : SR 48318385005 4093 7 := pAO 4294967884 44023417121 0x7ffffffff 32 32 [(13958644557,7)] (by decide +kernel) (bc s64 ball_nil)
lemma s66 : SR 170601 4093 5 := tF s16_2442 [(28,29),(27,28),(25,27),(24,27),(23,24),(22,26),(21,25),(20,23),(19,21),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,16),(9,14),(8,10),(6,13),(5,10),(4,8),(3,7),(2,4),(1,2),(0,1)] (by decide +kernel)
lemma s67 : SR 44023585344 4093 5 := pAO 164416 44023420928 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s17_2451 : SR 637536678 2451 5 := mS s17 (by decide +kernel)
lemma s50 : SubRefuteFrom 47244823296 INP_ALL 5 := tF s17_2451 [(34,35),(31,35),(30,33),(29,32),(28,35),(27,33),(26,35),(25,33),(17,32),(16,32),(15,33),(14,35),(13,32),(12,33),(10,35),(9,32),(7,9),(6,33),(5,35),(4,32),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s50_1021 : SR 47244823296 1021 5 := mS s50 (by decide +kernel)
lemma s67_1021 : SR 44023585344 1021 5 := mS s67 (by decide +kernel)
lemma s66_1021 : SR 170601 1021 5 := mS s66 (by decide +kernel)
lemma s65_1021 : SR 48318385005 1021 7 := mS s65 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s68 : SR 48318569325 1021 10 := pAO 4295131724 44023437601 0x7fffffffffffffff 0x820820820 0x9249228a2 [(153957,8),(39728601408,8),(48318385005,8),(170601,6),(44023585344,6),(47244823296,6)] (by decide +kernel) (bc s62 (bc s63 (bc s65_1021 (bc s66_1021 (bc s67_1021 (bc s50_1021 ball_nil))))))
lemma s76 : SubRefuteFrom 45108166698 INP_ALL 3 := pAO 2621448 45105545250 0x3ffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s77 : SubRefuteFrom 45812981802 INP_ALL 5 := pAO 707436552 45105545250 0x3fffffffffffff 32 33 [(45108166698,4)] (by decide +kernel) (bc s76 ball_nil)
lemma s78 : SubRefuteFrom 62292233914 INP_ALL 4 := pAO 2622088 62289611826 0x7fffffffffffff 32 32 [(45108166698,4)] (by decide +kernel) (bc s76 ball_nil)
lemma s79 : SubRefuteFrom 63265550010 INP_ALL 6 := pAO 975938184 62289611826 0x7fffffffffffffffffffffffffffffffffff 2080 2144 [(45812981802,6),(62292233914,5)] (by decide +kernel) (bc s77 (bc s78 ball_nil))
lemma s76_2729 : SR 45108166698 2729 3 := mS s76 (by decide +kernel)
lemma s80 : SubRefuteFrom 9177315 INP_ALL 3 := tF s76_2729 [(34,35),(32,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,26),(21,25),(20,25),(19,21),(18,24),(17,22),(16,21),(15,20),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,10),(7,9),(6,8),(5,23),(3,19),(2,3),(1,18),(0,2)] (by decide +kernel)
lemma s81 : SubRefuteFrom 27924103194 INP_ALL 3 := tF s76_2729 [(34,35),(22,23),(4,5)] (by decide +kernel)
lemma s82 : SubRefuteFrom 37590141120 INP_ALL 3 := tF s76_2729 [(32,33),(31,32),(30,32),(20,21),(18,20),(11,23),(10,23),(9,23),(8,23),(7,18),(6,19),(5,23),(4,18),(3,19),(2,18),(1,18)] (by decide +kernel)
lemma s83 : SubRefuteFrom 44034165312 INP_ALL 3 := tF s76_2729 [(30,31),(19,21),(18,19),(11,23),(10,23),(9,18),(8,23),(7,18),(6,21),(5,23),(4,18),(3,21),(2,18),(1,18)] (by decide +kernel)
lemma s84 : SubRefuteFrom 45097159338 INP_ALL 3 := tF s76_2729 [(22,23),(20,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,10),(7,8)] (by decide +kernel)
lemma s85 : SubRefuteFrom 63366237947 INP_ALL 6 := pAO 2622152 63363615795 0xfffffffffffffffffffff 0x820820820 0x8628a28a2 [(9177315,4),(27924103194,4),(37590141120,4),(44034165312,4),(45097159338,4),(62292233914,5)] (by decide +kernel) (bc s80 (bc s81 (bc s82 (bc s83 (bc s84 (bc s78 ball_nil))))))
lemma s86 : SubRefuteFrom 64356093691 INP_ALL 7 := pAO 992477896 63363615795 0x3ffffffffffffffffffffffffffffffffffffff 32 32 [(63366237947,7)] (by decide +kernel) (bc s85 ball_nil)
lemma s38_1421 : SR 5857302 1421 5 := mS s38 (by decide +kernel)
lemma s87 : SubRefuteFrom 47256354816 INP_ALL 5 := tF s38_1421 [(34,35),(31,35),(30,33),(29,32),(28,35),(27,33),(26,32),(25,35),(24,33),(23,32),(22,23),(21,35),(19,21),(18,33),(17,32),(16,17),(15,35),(13,15),(12,33),(11,32),(10,35),(9,33),(8,32),(7,35),(6,33),(5,32),(4,35),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s88 : SubRefuteFrom 47994372096 INP_ALL 5 := tF s38_1421 [(34,35),(33,35),(32,33),(31,32),(30,35),(29,32),(28,33),(27,33),(26,32),(25,29),(24,35),(23,26),(22,23),(21,27),(19,21),(18,33),(17,32),(16,29),(15,35),(14,26),(13,27),(12,33),(11,32),(10,35),(9,33),(8,32),(7,35),(6,33),(5,32),(4,35),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s89 : SubRefuteFrom 749912064 INP_ALL 4 := pAO 674398208 75513856 0x3ffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s90 : SubRefuteFrom 47983017984 INP_ALL 3 := pAO 4966219776 43016798208 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s91 : SubRefuteFrom 47994552320 INP_ALL 6 := pAO 4969365504 43025186816 0x7ffffffff 0x820820 0x8a1820 [(47256354816,6),(47994372096,6),(749912064,5),(47983017984,4)] (by decide +kernel) (bc s87 (bc s88 (bc s89 (bc s90 ball_nil))))
lemma s92 : SubRefuteFrom 67628687360 INP_ALL 7 := pAO 5271953408 62356733952 0xffffffffffffffffffffffff 32 32 [(47994552320,7)] (by decide +kernel) (bc s91 ball_nil)
lemma s20 : SubRefuteFrom 47982840576 INP_ALL 5 := tF s17_2451 [(34,35),(32,35),(31,32),(30,33),(28,35),(27,32),(25,27),(24,33),(23,35),(22,32),(21,33),(20,35),(19,32),(18,33),(17,35),(16,32),(15,33),(14,35),(13,32),(12,33),(10,35),(9,32),(7,9),(6,33),(5,35),(4,32),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s93 : SubRefuteFrom 67612184448 INP_ALL 6 := pAO 5268046464 62344137984 0xffffffffffffff 32 32 [(47982840576,6)] (by decide +kernel) (bc s20 ball_nil)
lemma s94 : SubRefuteFrom 67628691328 INP_ALL 8 := pAO 5271954048 62356737280 0x3ffffffffffffffffffffffffffffffffffffff 2080 2144 [(67628687360,8),(67612184448,7)] (by decide +kernel) (bc s92 (bc s93 ball_nil))
lemma s95 : SubRefuteFrom 630607872 INP_ALL 5 := tF s17_2451 [(25,29),(24,25),(22,23),(21,23),(20,23),(19,20),(18,23),(17,23),(16,18),(15,20),(13,17),(12,23),(11,12),(10,18),(9,20),(8,14),(7,17),(6,23),(5,18),(4,20),(3,23),(2,20),(1,23)] (by decide +kernel)
lemma s96 : SubRefuteFrom 766955520 INP_ALL 6 := pAO 691175424 75780096 0x7ffffffff 32 32 [(630607872,6)] (by decide +kernel) (bc s95 ball_nil)
lemma s96_2908 : SR 766955520 2908 6 := mS s96 (by decide +kernel)
lemma s162 : SubRefuteFrom 664537536 INP_ALL 6 := tF s96_2908 [(25,27),(24,29),(19,21),(18,23),(16,17),(14,15),(13,16),(12,15),(11,15),(10,14),(9,13),(8,12),(7,10),(6,9)] (by decide +kernel)
lemma s91_2876 : SR 47994552320 2876 6 := mS s91 (by decide +kernel)
lemma s167 : SubRefuteFrom 119275975 INP_ALL 6 := tF s91_2876 [(34,35),(33,34),(31,34),(30,33),(29,30),(28,32),(27,31),(25,31),(24,30),(23,27),(22,29),(21,28),(19,28),(18,27),(17,21),(16,23),(15,22),(13,22),(12,21),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel)
lemma s97 : SubRefuteFrom 40349356032 INP_ALL 5 := tF s17_2451 [(34,35),(33,35),(32,35),(31,32),(30,35),(29,35),(28,30),(27,32),(25,29),(24,35),(23,30),(22,32),(21,35),(20,30),(19,32),(18,35),(17,35),(16,30),(15,32),(13,17),(12,35),(11,12),(10,30),(9,32),(8,14),(7,17),(6,35),(5,30),(4,32),(3,35),(2,32),(1,35)] (by decide +kernel)
lemma s98 : SubRefuteFrom 40358903808 INP_ALL 3 := pAO 4849664000 35509239808 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s99 : SubRefuteFrom 40359055360 INP_ALL 6 := pAO 4849795072 35509260288 0x7ffffffff 0x20820 0x22820 [(630607872,6),(40349356032,6),(40358903808,4)] (by decide +kernel) (bc s95 (bc s97 (bc s98 ball_nil)))
lemma s99_2428 : SR 40359055360 2428 6 := mS s99 (by decide +kernel)
lemma s170 : SubRefuteFrom 630458725 INP_ALL 6 := tF s99_2428 [(34,35),(33,34),(32,33),(31,33),(28,32),(27,31),(25,30),(24,29),(23,25),(22,28),(21,27),(20,21),(19,25),(18,22),(16,22),(15,21),(13,19),(12,17),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,10),(4,9),(3,7),(2,4),(1,3),(0,1)] (by decide +kernel)
lemma s132 : SubRefuteFrom 15032386446 INP_ALL 5 := tF s38_1421 [(31,33),(30,31),(29,32),(28,33),(27,31),(26,32),(25,33),(24,31),(23,32),(22,33),(21,31),(20,32),(19,31),(15,16),(13,15),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(4,31),(3,4),(2,32),(1,33)] (by decide +kernel)
lemma s100 : SubRefuteFrom 13962104832 INP_ALL 4 := pAO 4298145792 9663959040 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s100_876 : SR 13962104832 876 4 := mS s100 (by decide +kernel)
lemma s140 : SubRefuteFrom 47244643116 INP_ALL 4 := tF s100_876 [(34,35),(31,35),(30,35),(20,21),(19,21),(18,19),(17,20),(16,19),(13,18),(12,17),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,10),(4,7),(3,6),(2,4)] (by decide +kernel)
lemma s141 : SubRefuteFrom 49392126894 INP_ALL 6 := pAO 4294967948 45097158946 0x7ffffffff 0x20820 0x22860 [(15032386446,6),(47244643116,5),(45097159338,4)] (by decide +kernel) (bc s132 (bc s140 (bc s84 ball_nil)))
lemma s141_2979 : SR 49392126894 2979 6 := mS s141 (by decide +kernel)
lemma s172 : SubRefuteFrom 10226151 INP_ALL 6 := tF s141_2979 [(34,35),(31,34),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(22,26),(21,25),(20,24),(19,22),(18,21),(7,9),(6,9),(5,23),(3,19),(2,20),(1,18),(0,3)] (by decide +kernel)
lemma s164 : SubRefuteFrom 119275527 INP_ALL 5 := tF s38_1421 [(23,26),(22,25),(21,24),(18,25),(17,26),(16,24),(15,25),(14,26),(13,25),(3,4),(0,3)] (by decide +kernel)
lemma s173 : SubRefuteFrom 647495718 INP_ALL 5 := tF s38_1421 [(28,29),(27,29),(25,29),(24,25),(23,26),(22,23),(21,29),(18,25),(17,26),(16,29),(15,25),(14,26),(13,25),(4,5)] (by decide +kernel)
lemma s168 : SubRefuteFrom 620759397 INP_ALL 5 := tF s17_2451 [(24,25),(6,7),(0,1)] (by decide +kernel)
lemma s161 : SubRefuteFrom 630458688 INP_ALL 5 := tF s17_2451 [(24,25),(22,23),(21,23),(20,23),(19,20),(17,23),(16,20),(15,18),(14,23),(13,20),(12,18),(10,23),(9,20),(7,18),(6,18),(5,23),(4,20),(3,18),(2,20),(1,18)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s174 : SubRefuteFrom 664537575 INP_ALL 8 := pAO 588775620 75761955 0xffffffffffffffff 0x820820820820820 0x9228a28a2861861 [(664537536,7),(119275975,7),(630458725,7),(10226151,7),(119275527,6),(647495718,6),(620759397,6),(630458688,6),(637536678,6),(9177315,4)] (by decide +kernel) (bc s162 (bc s167 (bc s170 (bc s172 (bc s164 (bc s173 (bc s168 (bc s161 (bc s17 (bc s80 ball_nil))))))))))
lemma s174_2523 : SR 664537575 2523 8 := mS s174 (by decide +kernel)
lemma s105 : SubRefuteFrom 49085337600 INP_ALL 8 := tF s174_2523 [(34,35),(33,35),(32,35),(31,33),(30,35),(28,32),(27,30),(25,27),(24,29),(22,33),(21,35),(19,21),(18,23),(17,32),(16,17),(14,17),(13,30),(12,33),(11,12),(10,35),(9,32),(8,14),(7,15),(6,17),(5,30),(4,33),(3,35),(2,32),(1,33),(0,35)] (by decide +kernel)
lemma s106 : SubRefuteFrom 68719472640 INP_ALL 9 := pAO 5288730624 63430742016 0x7fffffffffffffffffffffffffffffffffff 32 32 [(49085337600,9)] (by decide +kernel) (bc s105 ball_nil)
lemma s107 : SubRefuteFrom 145635 INP_ALL 4 := tF s100_876 [(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,22),(20,21),(19,24),(18,22),(17,23),(16,22),(15,18),(14,18),(13,21),(12,18),(11,20),(10,19),(9,18),(8,16),(7,15),(6,14),(5,10),(4,9),(3,8),(2,4),(1,3),(0,2)] (by decide +kernel)
lemma s108 : SubRefuteFrom 178923 INP_ALL 5 := pAO 172744 6179 0x7ffffffff 32 32 [(145635,5)] (by decide +kernel) (bc s107 ball_nil)
lemma s109 : SubRefuteFrom 9320675 INP_ALL 5 := pAO 663744 8656931 0x7ffffffff 32 32 [(145635,5)] (by decide +kernel) (bc s107 ball_nil)
lemma s110 : SubRefuteFrom 11451072 INP_ALL 4 := pAO 2794176 8656896 0xffffffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s111 : SubRefuteFrom 11451115 INP_ALL 6 := pAO 2794184 8656931 0x7fffffffffffffff 0x20820 0x21820 [(178923,6),(9320675,6),(11451072,5)] (by decide +kernel) (bc s108 (bc s109 (bc s110 ball_nil)))
lemma s109_2255 : SR 9320675 2255 5 := mS s109 (by decide +kernel)
lemma s113 : SubRefuteFrom 37590284480 INP_ALL 5 := tF s109_2255 [(34,35),(33,35),(32,35),(30,31),(29,35),(28,30),(27,31),(26,35),(25,30),(24,31),(22,35),(21,30),(20,31),(16,35),(15,30),(14,31),(10,35),(9,30),(8,31),(5,35),(4,30),(3,31),(2,30),(1,31),(0,30)] (by decide +kernel)
lemma s115 : SubRefuteFrom 44034333248 INP_ALL 5 := tF s109_2255 [(34,35),(32,35),(31,33),(29,35),(28,33),(27,30),(26,35),(25,33),(24,30),(22,35),(21,30),(20,33),(19,21),(16,35),(15,33),(14,30),(13,15),(10,35),(9,30),(8,33),(7,9),(5,35),(4,30),(3,33),(2,30),(1,33),(0,30)] (by decide +kernel)
lemma s114 : SubRefuteFrom 44023585344 INP_ALL 4 := tF s100_876 [(34,35),(32,35),(30,35),(21,33),(20,30),(19,21),(18,33),(17,20),(16,19),(15,30),(14,30),(13,18),(12,30),(11,16),(10,14),(9,13),(8,10),(7,8),(6,7)] (by decide +kernel)
lemma s116 : SubRefuteFrom 46182349504 INP_ALL 6 := pAO 2794176 46179555328 0xffffffffffffffff 0x820820 0x861820 [(37590284480,6),(44034333248,6),(44023585344,5),(11451072,5)] (by decide +kernel) (bc s113 (bc s115 (bc s114 (bc s110 ball_nil))))
lemma s117 : SubRefuteFrom 44023585385 INP_ALL 5 := tF s109_2255 [(34,35),(32,35),(31,33),(30,33),(29,35),(28,30),(27,33),(26,35),(25,30),(24,33),(23,35),(22,30),(21,33),(20,30),(19,33),(18,30),(14,15),(13,15),(8,9),(7,9),(5,35),(3,33),(2,33),(1,33),(0,30)] (by decide +kernel)
lemma s112 : SubRefuteFrom 37581109440 INP_ALL 4 := tF s100_876 [(34,35),(33,35),(31,32),(30,35),(21,30),(20,31),(19,21),(18,31),(17,20),(16,19),(14,30),(13,18),(12,30),(11,16),(10,15),(9,14),(8,10),(7,9),(6,8)] (by decide +kernel)
lemma s118 : SubRefuteFrom 11811205131 INP_ALL 3 := tF s76_2729 [(34,35),(32,34),(30,32),(22,23),(20,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,14),(4,5),(2,4),(0,2)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s119 : SubRefuteFrom 46182349547 INP_ALL 8 := pAO 2794184 46179555363 0x7ffffffffffffffffffffffff 0x20820820820820 0x249238e28a2861 [(11451115,7),(46182349504,7),(37590284480,6),(44023585385,6),(44034333248,6),(145635,5),(37581109440,5),(11811205131,4),(45097159338,4)] (by decide +kernel) (bc s111 (bc s116 (bc s113 (bc s117 (bc s115 (bc s107 (bc s112 (bc s118 (bc s84 ball_nil)))))))))
lemma s120 : SubRefuteFrom 596523235 INP_ALL 6 := pAO 587866304 8656931 0xffffffffffffff 32 32 [(9320675,6)] (by decide +kernel) (bc s109 ball_nil)
lemma s121 : SubRefuteFrom 732871403 INP_ALL 7 := pAO 724214472 8656931 0x7ffffffffffffffffffffff 2080 2080 [(11451115,7),(596523235,7)] (by decide +kernel) (bc s111 (bc s120 ball_nil))
lemma s120_2271 : SR 596523235 2271 6 := mS s120 (by decide +kernel)
lemma s122 : SubRefuteFrom 44711451241 INP_ALL 6 := tF s120_2271 [(34,35),(32,35),(31,33),(28,35),(27,30),(26,33),(25,27),(23,35),(22,30),(21,33),(20,30),(19,33),(18,30),(14,15),(13,15),(8,9),(7,9),(5,35),(3,33),(2,33),(1,33),(0,30)] (by decide +kernel)
lemma s77_2749 : SR 45812981802 2749 5 := mS s77 (by decide +kernel)
lemma s123 : SubRefuteFrom 11995755211 INP_ALL 5 := tF s77_2749 [(34,35),(32,34),(30,32),(28,29),(26,28),(24,26),(22,23),(21,22),(20,22),(19,20),(18,21),(16,20),(15,19),(14,19),(13,16),(12,18),(11,17),(10,16),(9,14),(8,11),(7,10),(6,8),(4,5),(2,4),(0,2)] (by decide +kernel)
lemma s124 : SubRefuteFrom 45801974442 INP_ALL 5 := tF s77_2749 [(22,23),(20,22),(18,21),(16,20),(14,19),(12,18),(11,16),(10,14),(9,12),(8,10),(7,8)] (by decide +kernel)
lemma s125 : SubRefuteFrom 46892497643 INP_ALL 7 := pAO 721593032 46170904611 0x7ffffffffffffffffffffffff 0x20820820 0x218628a0 [(44711451241,7),(145635,5),(37581109440,5),(11995755211,6),(45801974442,6)] (by decide +kernel) (bc s122 (bc s107 (bc s112 (bc s123 (bc s124 ball_nil)))))
lemma s126 : SubRefuteFrom 38177487040 INP_ALL 6 := tF s120_2271 [(34,35),(33,35),(32,35),(30,31),(28,35),(27,30),(26,31),(22,35),(21,30),(20,31),(16,35),(15,30),(14,31),(10,35),(9,30),(8,31),(5,35),(4,30),(3,31),(2,30),(1,31),(0,30)] (by decide +kernel)
lemma s127 : SubRefuteFrom 44722199104 INP_ALL 6 := tF s120_2271 [(34,35),(32,35),(31,33),(30,33),(28,35),(27,33),(26,30),(25,27),(22,35),(21,30),(20,33),(19,21),(16,35),(15,33),(14,30),(13,15),(10,35),(9,30),(8,33),(7,9),(5,35),(4,30),(3,33),(2,30),(1,33),(0,30)] (by decide +kernel)
lemma s129 : SubRefuteFrom 11998593739 INP_ALL 5 := tF s77_2749 [(34,35),(32,34),(30,32),(28,29),(26,28),(24,26),(22,23),(20,22),(18,20),(16,17),(14,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,8),(4,5),(2,4),(0,2)] (by decide +kernel)
lemma s130 : SubRefuteFrom 46903769835 INP_ALL 9 := pAO 724214472 46179555363 0x7fffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a28a1860 [(46182349547,9),(732871403,8),(46892497643,8),(38177487040,7),(44711451241,7),(44722199104,7),(11998593739,6),(45812981802,6)] (by decide +kernel) (bc s119 (bc s121 (bc s125 (bc s126 (bc s122 (bc s127 (bc s129 (bc s77 ball_nil))))))))
lemma s143 : SubRefuteFrom 49392315310 INP_ALL 8 := tF s174_2523 [(34,35),(33,35),(31,32),(30,33),(29,35),(28,31),(27,32),(26,33),(25,31),(24,32),(23,35),(22,23),(21,22),(20,32),(19,31),(18,33),(17,21),(16,20),(15,19),(14,18),(13,16),(7,9),(6,7),(5,35),(3,31),(2,32),(1,33),(0,31)] (by decide +kernel)
lemma s152 : SubRefuteFrom 50163878830 INP_ALL 8 := tF s174_2523 [(34,35),(31,35),(30,31),(28,33),(27,32),(25,27),(24,25),(23,35),(22,31),(21,33),(20,32),(19,31),(18,33),(7,9),(6,7),(5,35),(3,31),(2,32),(1,33),(0,31)] (by decide +kernel)
lemma s157 : SubRefuteFrom 30534647836 INP_ALL 6 := tF s91_2876 [(34,35),(28,29),(22,23),(19,22),(18,21),(17,20),(16,20),(13,19),(12,18),(11,17),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5)] (by decide +kernel)
lemma s158 : SubRefuteFrom 23991420288 INP_ALL 5 := tF s17_2451 [(33,34),(32,34),(31,32),(30,31),(29,34),(28,34),(27,32),(24,31),(23,34),(22,32),(21,31),(20,34),(19,32),(18,31),(17,34),(16,32),(15,31),(14,34),(13,32),(12,31),(11,34),(10,34),(9,32),(6,31),(5,34),(4,32),(3,31),(2,32),(1,31)] (by decide +kernel)
lemma s159 : SubRefuteFrom 30534534912 INP_ALL 5 := tF s17_2451 [(32,34),(31,32),(30,33),(29,34),(28,34),(27,32),(25,27),(24,33),(23,34),(22,32),(21,33),(20,34),(19,32),(18,33),(17,34),(16,32),(15,33),(14,34),(13,32),(12,33),(11,34),(10,34),(9,32),(7,9),(6,33),(5,34),(4,32),(3,33),(2,32),(1,33)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s160 : SubRefuteFrom 67612438462 INP_ALL 9 := pAO 5268284044 62344154418 0xfffffffffffffffffffffffffffffffffffffff 0x820820820 0x8e38e2820 [(49392315310,9),(50163878830,9),(30534647836,7),(637536678,6),(23991420288,6),(30534534912,6)] (by decide +kernel) (bc s143 (bc s152 (bc s157 (bc s17 (bc s158 (bc s159 ball_nil))))))
lemma s184 : SubRefuteFrom 42540468672 INP_ALL 8 := tF s174_2523 [(34,35),(33,35),(31,32),(30,32),(28,35),(27,31),(22,30),(21,32),(17,35),(16,31),(15,30),(14,32),(13,35),(12,31),(10,30),(9,32),(5,35),(4,31),(3,30),(2,32),(1,31),(0,30)] (by decide +kernel)
lemma s187 : SubRefuteFrom 23991420310 INP_ALL 6 := tF s99_2428 [(34,35),(31,34),(30,34),(28,29),(25,28),(24,28),(22,23),(21,22),(20,21),(19,21),(18,19),(17,18),(16,20),(15,19),(13,18),(12,16),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel)
lemma s189 : SubRefuteFrom 40349206885 INP_ALL 6 := tF s99_2428 [(30,35),(24,29),(22,23),(21,22),(20,21),(19,21),(18,20),(16,20),(15,19),(13,18),(12,17),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,10),(4,9),(3,7),(2,4),(1,3),(0,1)] (by decide +kernel)
lemma s183 : SubRefuteFrom 41449684992 INP_ALL 5 := tF s38_1421 [(34,35),(33,35),(30,35),(29,32),(28,29),(27,31),(26,32),(25,29),(24,35),(23,26),(22,23),(21,25),(18,31),(17,32),(16,29),(15,35),(14,26),(13,25),(12,31),(11,32),(10,35),(9,31),(8,32),(7,35),(6,31),(5,32),(4,35),(3,31),(2,32),(1,31)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s190 : SubRefuteFrom 59992968695 INP_ALL 9 := pAO 5152178372 54840790323 0x3fffffffffffffffffffffffffffffffffffff 0x820820820 0x8e28a2820 [(664537575,9),(42540468672,9),(23991420310,7),(40349206885,7),(10226151,7),(41449684992,6)] (by decide +kernel) (bc s174 (bc s184 (bc s187 (bc s189 (bc s172 (bc s183 ball_nil))))))
lemma s198 : SubRefuteFrom 49085156160 INP_ALL 8 := tF s174_2523 [(34,35),(33,35),(32,33),(31,32),(30,32),(28,35),(27,33),(25,27),(22,30),(21,32),(19,21),(17,35),(16,33),(15,30),(14,32),(13,35),(12,33),(10,30),(9,32),(7,9),(5,35),(4,33),(3,30),(2,32),(1,33),(0,30)] (by decide +kernel)
lemma s210 : SubRefuteFrom 31632773120 INP_ALL 8 := tF s174_2523 [(33,34),(32,34),(31,33),(30,34),(29,32),(28,32),(27,30),(25,27),(24,28),(23,33),(22,33),(21,34),(19,21),(18,22),(17,32),(14,16),(13,30),(12,33),(11,12),(10,34),(9,32),(8,14),(7,15),(6,16),(5,30),(4,33),(3,34),(2,32),(1,33),(0,34)] (by decide +kernel)
lemma s213 : SubRefuteFrom 31146116928 INP_ALL 6 := tF s141_2979 [(34,35),(30,31),(21,22),(19,21),(18,20),(17,22),(16,18),(15,21),(14,20),(13,22),(12,18),(11,21),(10,21),(7,20),(6,20),(5,22),(4,18),(3,21),(2,20),(1,18)] (by decide +kernel)
lemma s209 : SubRefuteFrom 31146233856 INP_ALL 6 := tF s141_2979 [(34,35),(31,34),(30,31),(20,21),(19,22),(18,21),(17,20),(16,20),(15,16),(14,20),(13,18),(12,22),(11,12),(10,21),(9,15),(8,14),(7,16),(6,20),(5,18),(4,22),(3,21),(2,20),(1,22)] (by decide +kernel)
lemma s192 : SubRefuteFrom 13962052416 INP_ALL 5 := tF s38_1421 [(31,33),(30,33),(29,32),(28,30),(27,33),(26,32),(25,30),(24,33),(23,32),(22,30),(21,33),(19,21),(18,30),(17,32),(16,33),(15,30),(14,32),(13,30),(9,30),(8,32),(7,30),(6,33),(5,32),(4,30),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s201 : SubRefuteFrom 30072225792 INP_ALL 5 := tF s38_1421 [(31,34),(30,33),(29,32),(28,34),(27,33),(26,32),(25,34),(24,33),(23,32),(21,34),(19,21),(18,33),(17,32),(15,34),(13,15),(12,33),(11,32),(10,34),(9,33),(8,32),(7,34),(6,33),(5,32),(4,34),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s214 : SubRefuteFrom 13958697792 INP_ALL 5 := tF s17_2451 [(32,33),(31,32),(30,32),(29,33),(28,30),(27,32),(26,30),(25,32),(15,30),(14,15),(13,30),(12,15),(11,12),(10,30),(9,32),(8,14),(7,15),(6,33),(5,30),(4,32),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s215 : SubRefuteFrom 30064887552 INP_ALL 5 := tF s17_2451 [(31,34),(30,33),(29,32),(28,34),(27,33),(26,34),(25,33),(16,32),(15,33),(14,34),(13,32),(12,33),(11,34),(10,34),(9,32),(7,9),(6,33),(5,34),(4,32),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s216 : SubRefuteFrom 22554170688 INP_ALL 5 := pAO 4296081472 18258089216 0xffffffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s217 : SubRefuteFrom 26843649600 INP_ALL 4 := tF s100_876 [(33,34),(32,33),(30,34),(21,33),(19,21),(18,33),(17,20),(16,19),(15,17),(14,30),(13,18),(12,30),(11,17),(10,14),(9,13),(8,11),(7,8),(6,7)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s218 : SubRefuteFrom 31146235712 INP_ALL 8 := pAO 4298211904 26848023808 0x7fffffffffffffff 0x820820820820 0x8e28a28a2861 [(31146116928,7),(31146233856,7),(13962052416,6),(30072225792,6),(13958697792,6),(30064887552,6),(22554170688,6),(26843649600,5)] (by decide +kernel) (bc s213 (bc s209 (bc s192 (bc s201 (bc s214 (bc s215 (bc s216 (bc s217 ball_nil))))))))
lemma s218_1902 : SR 31146235712 1902 8 := mS s218 (by decide +kernel)
lemma s220 : SubRefuteFrom 48330365760 INP_ALL 8 := tF s218_1902 [(34,35),(22,23),(16,17),(10,11)] (by decide +kernel)
lemma s221 : SubRefuteFrom 47256357632 INP_ALL 6 := pAO 4298277376 42958080256 0xfffffffff 2080 2080 [(47256354816,6),(47244823296,6)] (by decide +kernel) (bc s87 (bc s50 ball_nil))
lemma s221_2862 : SR 47256357632 2862 6 := mS s221 (by decide +kernel)
lemma s222 : SubRefuteFrom 47994374912 INP_ALL 6 := tF s221_2862 [(28,29),(26,29),(25,26),(24,27),(22,29),(19,26),(18,27),(17,29),(16,26),(15,27),(14,26)] (by decide +kernel)
lemma s223 : SubRefuteFrom 630610240 INP_ALL 6 := pAO 554827840 75782400 0x7ffffffff 2080 2080 [(630458688,6),(630607872,6)] (by decide +kernel) (bc s161 (bc s95 ball_nil))
lemma s223_2398 : SR 630610240 2398 6 := mS s223 (by decide +kernel)
lemma s224 : SubRefuteFrom 40349358400 INP_ALL 6 := tF s223_2398 [(34,35),(33,35),(32,35),(31,32),(28,35),(27,32),(25,30),(23,35),(22,32),(21,30),(20,32),(19,30),(18,30)] (by decide +kernel)
lemma s225 : SubRefuteFrom 48318569280 INP_ALL 6 := tF s223_2398 [(34,35),(32,35),(31,32),(30,33),(29,30),(28,35),(27,32),(26,33),(25,35),(24,32),(23,35),(20,32),(19,20),(18,30),(16,19),(15,18),(14,35),(13,16),(11,12),(10,13),(9,10),(8,30)] (by decide +kernel)
lemma s191 : SubRefuteFrom 766774080 INP_ALL 6 := tF s96_2908 [(24,29),(18,23),(16,17),(15,16),(14,15),(13,16),(12,15),(11,15),(10,14),(9,13),(8,12),(7,10),(6,7)] (by decide +kernel)
lemma s180 : SubRefuteFrom 40358906176 INP_ALL 6 := tF s99_2428 [(30,35),(24,29),(18,23),(16,17),(15,16),(14,15),(13,15),(12,14),(11,14),(10,13),(9,12),(8,10),(7,9),(6,7)] (by decide +kernel)
abbrev Ls226 := [(49085156160,9),(31632773120,9),(31146235712,9),(48330365760,9),(47256357632,7),(47994374912,7),(630610240,7),(40349358400,7),(48318569280,7),(766774080,7),(766955520,7),(47994552320,7),(40358906176,7),(40359055360,7)]
abbrev Is226 := mI 66537905984 5254644288 Ls226 INP_ALL
abbrev fs226 (k : ℕ) (s : St) := !nopt1F 66537905984 5254644288 61283261696 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k true s.ls s.pz s.ws
abbrev fps226 (k : ℕ) (p : Bool × St) := !nopt1F 66537905984 5254644288 61283261696 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs226 : List St := gR 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x8e38e38e38e38e3861861 10 [] 66537905984 Is226
lemma cs226 : cS 66537905984 5254644288 61283261696 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x8e38e38e38e38e3861861 10 Ls226 = true := by decide +kernel
abbrev Ks226 (k : ℕ) := kids1St 66537905984 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k
abbrev ESs226 := nopt1F_step_expand 66537905984 5254644288 61283261696 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820
abbrev EPs226 := nopt1F_step_expandP 66537905984 5254644288 61283261696 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820
abbrev Hx2 : List St := ((rs226.drop 0).take 1)
abbrev Cx2 : List (Bool × St) := Hx2.flatMap (fun s => Ks226 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_0 : (Cx2.take 19).all (fps226 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx2c_1 : (Cx2.drop 19).all (fps226 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx2 : Cx2.all (fps226 9) = true := all_first Cx2 (fps226 9) 19 jx2c_0 jx2c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex2 : Hx2.all (fs226 10) = true := ESs226 7 Hx2 (by decide +kernel) hx2
abbrev Hx3 : List St := ((rs226.drop 1).take 1)
abbrev Cx3 : List (Bool × St) := Hx3.flatMap (fun s => Ks226 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_0 : (Cx3.take 16).all (fps226 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx3c_1 : (Cx3.drop 16).all (fps226 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx3 : Cx3.all (fps226 9) = true := all_first Cx3 (fps226 9) 16 jx3c_0 jx3c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex3 : Hx3.all (fs226 10) = true := ESs226 7 Hx3 (by decide +kernel) hx3
abbrev Hx4 : List St := ((rs226.drop 2).take 1)
abbrev Cx4 : List (Bool × St) := Hx4.flatMap (fun s => Ks226 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx4 : Cx4.all (fps226 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex4 : Hx4.all (fs226 10) = true := ESs226 7 Hx4 (by decide +kernel) hx4
abbrev Hx5 : List St := ((rs226.drop 3).take 1)
abbrev Cx5 : List (Bool × St) := Hx5.flatMap (fun s => Ks226 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx5 : Cx5.all (fps226 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex5 : Hx5.all (fs226 10) = true := ESs226 7 Hx5 (by decide +kernel) hx5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js226_4 : (rs226.drop 4).all (fs226 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os226 : rs226.all (fs226 10) = true := all_first rs226 (fs226 10) 1 ex2 (all_next rs226 (fs226 10) 1 1 ex3 (all_next rs226 (fs226 10) 2 1 ex4 (all_next rs226 (fs226 10) 3 1 ex5 js226_4)))
lemma s226 : SubRefuteFrom 66537905984 INP_ALL 10 := pA cs226 (bc s198 (bc s210 (bc s218 (bc s220 (bc s221 (bc s222 (bc s223 (bc s224 (bc s225 (bc s191 (bc s96 (bc s91 (bc s180 (bc s99 ball_nil)))))))))))))) os226
lemma s226_3966 : SR 66537905984 3966 10 := mS s226 (by decide +kernel)
lemma s263 : SubRefuteFrom 937393655 INP_ALL 10 := tF s226_3966 [(33,35),(31,35),(30,33),(27,34),(25,34),(21,33),(19,33),(15,32),(13,32),(9,31),(7,31),(5,30),(4,27),(3,21),(2,15),(1,9),(0,3)] (by decide +kernel)
lemma s282 : SR 153957 2047 5 := pAO 131140 22817 0x3ffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s282_327 : SR 153957 327 5 := mS s282 (by decide +kernel)
lemma s283 : SR 39728601408 2047 5 := tF s282_327 [(34,35),(33,35),(32,35),(31,32),(29,35),(28,32),(27,30),(26,35),(25,32),(24,30),(23,35),(22,32),(21,30),(20,35),(19,32),(18,30),(16,35),(15,32),(13,30),(12,14),(11,35),(10,11),(9,32),(8,30),(7,8),(6,32),(5,11),(4,6),(3,8),(2,6),(1,8),(0,8)] (by decide +kernel)
lemma s284 : SR 39728599077 2047 4 := pAO 4295098372 35433500705 0x3ffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s285 : SR 39728601445 2047 6 := pAO 4295098436 35433503009 0xffffffff 0x20820 0x21820 [(153957,6),(39728601408,6),(39728599077,5)] (by decide +kernel) (bc s282 (bc s283 (bc s284 ball_nil)))
lemma s285_359 : SR 39728601445 359 6 := mS s285 (by decide +kernel)
lemma s433 : SR 39738300736 4031 6 := tF s285_359 [(30,35),(22,23),(21,23),(20,23),(19,20),(18,23),(16,18),(15,20),(13,23),(11,12),(10,18),(9,20),(8,14),(7,23),(6,17),(5,18),(4,20),(3,23),(2,20),(1,23),(0,23)] (by decide +kernel)
lemma s430 : SR 9853248 4031 5 := tF s282_327 [(22,23),(21,23),(20,23),(19,20),(17,20),(16,23),(15,17),(14,18),(13,14),(12,23),(11,18),(10,12),(9,17),(8,23),(7,14),(6,20),(5,12),(4,17),(3,14),(2,17),(1,14),(0,14)] (by decide +kernel)
lemma s431 : SR 39728601408 4031 5 := tF s282_327 [(34,35),(33,35),(32,35),(31,32),(29,35),(28,32),(27,30),(26,35),(25,32),(24,30),(23,35),(22,32),(21,30),(20,35),(19,32),(18,30),(17,32),(16,35),(15,17),(14,30),(13,14),(12,35),(11,30),(10,12),(9,17),(8,35),(7,14),(6,32),(5,12),(4,17),(3,14),(2,17),(1,14),(0,14)] (by decide +kernel)
lemma s8_905 : SR 238551054 905 5 := mS s8 (by decide +kernel)
lemma s434 : SR 688036416 4031 5 := tF s8_905 [(28,29),(27,29),(26,27),(25,29),(24,25),(21,27),(20,21),(19,20),(18,21),(17,20),(16,19),(15,18),(14,16),(13,14),(12,13),(11,17),(10,17),(9,11),(8,17),(7,11),(6,29),(5,17),(4,11),(3,29),(2,17),(1,11)] (by decide +kernel)
lemma s103 : SubRefuteFrom 14180155392 INP_ALL 5 := tF s38_1421 [(31,33),(29,32),(28,33),(26,32),(25,30),(24,30),(23,26),(22,33),(21,27),(19,21),(18,33),(17,32),(16,24),(15,30),(14,26),(13,27),(12,33),(11,32),(10,30),(9,33),(8,32),(7,30),(6,33),(5,32),(4,30),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s104 : SubRefuteFrom 14176800768 INP_ALL 5 := tF s17_2451 [(31,33),(29,32),(28,33),(27,30),(25,27),(24,32),(23,33),(22,30),(21,32),(20,33),(19,30),(18,32),(17,33),(16,30),(15,32),(13,15),(12,33),(11,12),(10,30),(9,32),(8,14),(7,15),(6,33),(5,30),(4,32),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s179 : SubRefuteFrom 40349206848 INP_ALL 5 := tF s17_2451 [(34,35),(33,35),(32,35),(31,32),(28,35),(27,32),(25,30),(24,30),(23,35),(22,32),(21,30),(20,35),(19,32),(18,30),(17,35),(16,32),(15,30),(14,35),(13,32),(12,30),(10,35),(9,32),(7,30),(6,30),(5,35),(4,32),(3,30),(2,32),(1,30)] (by decide +kernel)
lemma s179_4031 : SR 40349206848 4031 5 := mS s179 (by decide +kernel)
lemma s104_4031 : SR 14176800768 4031 5 := mS s104 (by decide +kernel)
lemma s214_4031 : SR 13958697792 4031 5 := mS s214 (by decide +kernel)
lemma s95_4031 : SR 630607872 4031 5 := mS s95 (by decide +kernel)
lemma s161_4031 : SR 630458688 4031 5 := mS s161 (by decide +kernel)
lemma s103_4031 : SR 14180155392 4031 5 := mS s103 (by decide +kernel)
lemma s192_4031 : SR 13962052416 4031 5 := mS s192 (by decide +kernel)
lemma s99_4031 : SR 40359055360 4031 6 := mS s99 (by decide +kernel)
lemma s220_4031 : SR 48330365760 4031 8 := mS s220 (by decide +kernel)
lemma s105_4031 : SR 49085337600 4031 8 := mS s105 (by decide +kernel)
lemma s198_4031 : SR 49085156160 4031 8 := mS s198 (by decide +kernel)
abbrev Ls435 := [(49085156160,9),(49085337600,9),(48330365760,9),(39738300736,7),(40359055360,7),(9853248,6),(39728601408,6),(688036416,6),(13962052416,6),(14180155392,6),(630458688,6),(630607872,6),(13958697792,6),(14176800768,6),(40349206848,6)]
abbrev Is435 := mI 49085340480 4986143296 Ls435 (inpA 4031)
abbrev fs435 (k : ℕ) (s : St) := !nopt1F 49085340480 4986143296 44099197184 0xfffffffffffffffffffffffff 0x20820820820820820820820 k true s.ls s.pz s.ws
abbrev fps435 (k : ℕ) (p : Bool × St) := !nopt1F 49085340480 4986143296 44099197184 0xfffffffffffffffffffffffff 0x20820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs435 : List St := gR 0xfffffffffffffffffffffffff 0x20820820820820820820820 0x249249249249249238e1861 10 [] 49085340480 Is435
lemma cs435 : cS 49085340480 4986143296 44099197184 0xfffffffffffffffffffffffff 0x20820820820820820820820 0x249249249249249238e1861 10 Ls435 = true := by decide +kernel
abbrev Ks435 (k : ℕ) := kids1St 49085340480 0xfffffffffffffffffffffffff 0x20820820820820820820820 k
abbrev ESs435 := nopt1F_step_expand 49085340480 4986143296 44099197184 0xfffffffffffffffffffffffff 0x20820820820820820820820
abbrev EPs435 := nopt1F_step_expandP 49085340480 4986143296 44099197184 0xfffffffffffffffffffffffff 0x20820820820820820820820
abbrev Hx6 : List St := ((rs435.drop 0).take 1)
abbrev Cx6 : List (Bool × St) := Hx6.flatMap (fun s => Ks435 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx6 : Cx6.all (fps435 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex6 : Hx6.all (fs435 10) = true := ESs435 7 Hx6 (by decide +kernel) hx6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js435_1 : ((rs435.drop 1).take 2).all (fs435 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js435_2 : ((rs435.drop 3).take 2).all (fs435 10) = true := by decide +kernel
abbrev Hx7 : List St := (rs435.drop 5)
abbrev Cx7 : List (Bool × St) := Hx7.flatMap (fun s => Ks435 9 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx7 : Cx7.all (fps435 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex7 : Hx7.all (fs435 10) = true := ESs435 7 Hx7 (by decide +kernel) hx7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os435 : rs435.all (fs435 10) = true := all_first rs435 (fs435 10) 1 ex6 (all_next rs435 (fs435 10) 1 2 js435_1 (all_next rs435 (fs435 10) 3 2 js435_2 ex7))
lemma s435 : SR 49085340480 4031 10 := pA cs435 (bc s198_4031 (bc s105_4031 (bc s220_4031 (bc s433 (bc s99_4031 (bc s430 (bc s431 (bc s434 (bc s192_4031 (bc s103_4031 (bc s161_4031 (bc s95_4031 (bc s214_4031 (bc s104_4031 (bc s179_4031 ball_nil))))))))))))))) os435
lemma s435_2878 : SR 49085340480 2878 10 := mS s435 (by decide +kernel)
lemma s288 : SR 49073544045 2047 10 := tF s435_2878 [(30,35),(24,29),(22,23),(21,22),(20,21),(19,22),(18,21),(16,21),(13,20),(11,12),(10,19),(9,15),(8,14),(7,18),(6,17),(5,16),(4,13),(3,10),(2,7),(1,4),(0,1)] (by decide +kernel)
lemma s289 : SR 51254590447 2047 11 := pAO 5016560332 46238030115 0xfffffffffffffffffffffffffffffffffffffff 32 32 [(49073544045,11)] (by decide +kernel) (bc s288 ball_nil)
lemma s89_2844 : SR 749912064 2844 4 := mS s89 (by decide +kernel)
lemma s290 : SubRefuteFrom 15036056448 INP_ALL 4 := tF s89_2844 [(32,33),(31,33),(30,32),(29,31),(28,33),(27,32),(26,33),(23,31),(22,23),(21,32),(20,32),(19,22),(16,17),(15,19),(14,31),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10)] (by decide +kernel)
lemma s291 : SubRefuteFrom 15036056462 INP_ALL 6 := pAO 4298637964 10737418498 0xffffffff 2080 2144 [(15032386446,6),(15036056448,5)] (by decide +kernel) (bc s132 (bc s290 ball_nil))
lemma s171 : SubRefuteFrom 9963942 INP_ALL 4 := tF s100_876 [(31,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,24),(19,24),(18,23),(17,22),(16,21),(14,16),(13,18),(12,16),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,10),(4,9),(3,6),(2,4),(1,3)] (by decide +kernel)
lemma s196 : SubRefuteFrom 47256177408 INP_ALL 4 := tF s100_876 [(34,35),(31,35),(30,35),(22,23),(19,23),(18,23),(14,15),(13,15),(12,14),(11,14),(10,13),(9,12),(8,10)] (by decide +kernel)
lemma s292 : SubRefuteFrom 49404185518 INP_ALL 7 := pAO 4298637964 45105547554 0xffffffffffffffff 0x820820 0x8a2820 [(15036056462,7),(49392126894,7),(9963942,5),(47256177408,5)] (by decide +kernel) (bc s291 (bc s141 (bc s171 (bc s196 ball_nil))))
lemma s291_939 : SR 15036056462 939 6 := mS s291 (by decide +kernel)
lemma s294 : SubRefuteFrom 12247086 INP_ALL 6 := tF s291_939 [(32,33),(31,33),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(20,24),(18,24),(17,22),(16,18),(15,16),(13,20),(12,14),(11,20),(10,14),(9,20),(8,14),(7,13),(6,7),(5,6),(3,19),(2,13)] (by decide +kernel)
lemma s296 : SubRefuteFrom 15036112910 INP_ALL 6 := tF s291_939 [(12,15),(11,14),(10,13),(9,15),(8,14),(7,13)] (by decide +kernel)
lemma s297 : SubRefuteFrom 40812306432 INP_ALL 5 := tF s38_1421 [(34,35),(33,35),(31,35),(30,31),(29,32),(28,35),(27,31),(26,32),(25,35),(24,31),(23,32),(22,23),(21,35),(18,31),(17,32),(16,17),(15,35),(12,31),(11,32),(10,35),(9,31),(8,32),(7,35),(6,31),(5,32),(4,35),(3,31),(2,32),(1,31)] (by decide +kernel)
lemma s181 : SubRefuteFrom 40812153216 INP_ALL 4 := tF s100_876 [(34,35),(33,35),(31,35),(30,35),(22,23),(21,23),(19,23),(18,23),(14,15),(13,15),(12,14),(11,14),(10,13),(9,12),(8,10),(7,9)] (by decide +kernel)
lemma s293 : SubRefuteFrom 11714604 INP_ALL 4 := tF s89_2844 [(28,29),(25,28),(24,27),(23,26),(22,26),(21,24),(20,25),(19,25),(18,24),(17,19),(16,22),(15,18),(14,16),(13,19),(12,18),(11,16),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,4)] (by decide +kernel)
lemma s295 : SubRefuteFrom 15036112896 INP_ALL 4 := tF s89_2844 [(32,33),(31,33),(30,32),(29,31),(28,33),(27,32),(26,33),(23,31),(22,23),(21,32),(20,32),(19,22),(16,17),(15,19),(14,31),(13,16)] (by decide +kernel)
lemma s298 : SubRefuteFrom 49404373934 INP_ALL 9 := pAO 4298809996 45105563938 0x7ffffffffffffffffffffffff 0x820820820820820 0x9249248e38a2860 [(49392315310,9),(49404185518,8),(12247086,7),(15036112910,7),(40812306432,6),(47256354816,6),(40812153216,5),(47256177408,5),(11714604,5),(15036112896,5)] (by decide +kernel) (bc s143 (bc s292 (bc s294 (bc s296 (bc s297 (bc s87 (bc s181 (bc s196 (bc s293 (bc s295 ball_nil))))))))))
lemma s182 : SubRefuteFrom 41886157248 INP_ALL 6 := tF s141_2979 [(31,33),(30,33),(22,23),(21,23),(18,20),(17,23),(16,18),(15,19),(14,20),(13,23),(12,18),(10,19),(9,20),(7,20),(6,20),(5,23),(4,18),(3,19),(2,20),(1,18)] (by decide +kernel)
lemma s270 : SubRefuteFrom 48318385005 INP_ALL 6 := tF s141_2979 [(30,31),(6,7),(0,1)] (by decide +kernel)
lemma s197 : SubRefuteFrom 48330181440 INP_ALL 6 := tF s141_2979 [(30,31),(22,23),(21,23),(19,21),(18,20),(17,23),(16,18),(15,21),(14,20),(13,23),(12,18),(10,21),(7,20),(6,20),(5,23),(4,18),(3,21),(2,20),(1,18)] (by decide +kernel)
lemma s76_2047 : SR 45108166698 2047 3 := mS s76 (by decide +kernel)
lemma s299 : SR 45108169386 2047 4 := pAO 2622088 45105547298 0x7ffffffff 32 32 [(45108166698,4)] (by decide +kernel) (bc s76_2047 ball_nil)
lemma s84_2047 : SR 45097159338 2047 3 := mS s84 (by decide +kernel)
lemma s83_2047 : SR 44034165312 2047 3 := mS s83 (by decide +kernel)
lemma s82_2047 : SR 37590141120 2047 3 := mS s82 (by decide +kernel)
lemma s80_2047 : SR 9177315 2047 3 := mS s80 (by decide +kernel)
lemma s300 : SR 46182173419 2047 6 := pAO 2622152 46179551267 0xfffffffffffffff 0x820820820 0x8a28a28a1 [(45108169386,5),(9177315,4),(37590141120,4),(44034165312,4),(45097159338,4),(45108166698,4)] (by decide +kernel) (bc s299 (bc s80_2047 (bc s82_2047 (bc s83_2047 (bc s84_2047 (bc s76_2047 ball_nil))))))
lemma s301 : SubRefuteFrom 49404182574 INP_ALL 4 := pAO 4298637324 45105545250 0xfffffffff 32 32 [(45108166698,4)] (by decide +kernel) (bc s76 ball_nil)
lemma s301_2047 : SR 49404182574 2047 4 := mS s301 (by decide +kernel)
lemma s196_2047 : SR 47256177408 2047 4 := mS s196 (by decide +kernel)
lemma s171_2047 : SR 9963942 2047 4 := mS s171 (by decide +kernel)
lemma s172_2047 : SR 10226151 2047 6 := mS s172 (by decide +kernel)
lemma s141_2047 : SR 49392126894 2047 6 := mS s141 (by decide +kernel)
lemma s197_2047 : SR 48330181440 2047 6 := mS s197 (by decide +kernel)
lemma s270_2047 : SR 48318385005 2047 6 := mS s270 (by decide +kernel)
lemma s182_2047 : SR 41886157248 2047 6 := mS s182 (by decide +kernel)
lemma s292_2047 : SR 49404185518 2047 7 := mS s292 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s302 : SR 50478189551 2047 9 := pAO 4298638028 46179551523 0x7ffffffffffffffffffffffff 0x820820820820820 0x9249228a28a28a1 [(49404185518,8),(41886157248,7),(48318385005,7),(48330181440,7),(49392126894,7),(10226151,7),(46182173419,7),(9963942,5),(47256177408,5),(49404182574,5)] (by decide +kernel) (bc s292_2047 (bc s182_2047 (bc s270_2047 (bc s197_2047 (bc s141_2047 (bc s172_2047 (bc s300 (bc s171_2047 (bc s196_2047 (bc s301_2047 ball_nil))))))))))
lemma s307 : SubRefuteFrom 41886316992 INP_ALL 8 := tF s218_1902 [(34,35),(31,33),(22,23),(19,21),(16,17),(13,15),(10,11),(7,9)] (by decide +kernel)
lemma s281 : SubRefuteFrom 48318569325 INP_ALL 8 := tF s218_1902 [(34,35),(21,22),(19,22),(18,20),(17,21),(16,17),(13,20),(11,19),(10,11),(7,18),(5,16),(4,13),(3,10),(2,7),(1,4),(0,1)] (by decide +kernel)
lemma s252 : SubRefuteFrom 10385895 INP_ALL 8 := tF s218_1902 [(33,34),(32,34),(31,34),(30,31),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(22,23),(21,26),(19,26),(17,25),(16,17),(15,24),(13,24),(11,22),(10,11),(9,21),(7,21),(5,16),(4,15),(3,10),(2,9),(1,4),(0,3)] (by decide +kernel)
lemma s87_2047 : SR 47256354816 2047 5 := mS s87 (by decide +kernel)
lemma s308 : SR 50478379008 2047 7 := pAO 4298809344 46179569664 0xffffffffffffff 32 33 [(47256354816,6)] (by decide +kernel) (bc s87_2047 ball_nil)
lemma s50_2047 : SR 47244823296 2047 5 := mS s50 (by decide +kernel)
lemma s309 : SR 49404373888 2047 7 := pAO 4298809984 45105563904 0x7fffffffffffffff 2080 2145 [(47256354816,6),(47244823296,6)] (by decide +kernel) (bc s87_2047 (bc s50_2047 ball_nil))
lemma s131 : SubRefuteFrom 191406 INP_ALL 6 := tF s96_2908 [(28,29),(26,28),(25,28),(24,26),(22,27),(21,22),(20,25),(19,26),(18,25),(17,19),(16,25),(15,21),(14,20),(13,24),(12,23),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,16),(4,12),(3,10),(2,6),(1,4)] (by decide +kernel)
lemma s310 : SubRefuteFrom 12250030 INP_ALL 7 := pAO 3842700 8407330 0xfffffffffffffff 2080 2080 [(191406,7),(12247086,7)] (by decide +kernel) (bc s131 (bc s294 ball_nil))
lemma s250 : SubRefuteFrom 10383399 INP_ALL 6 := tF s141_2979 [(34,35),(31,33),(30,34),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(22,26),(21,25),(20,24),(19,22),(18,21),(16,17),(15,17),(14,17),(12,14),(11,12),(10,17),(9,13),(8,14),(7,17),(5,18),(3,19),(2,20),(1,23),(0,3)] (by decide +kernel)
lemma s311 : SubRefuteFrom 12513327 INP_ALL 7 := pAO 3842060 8671267 0xffffffffffffff 2080 2080 [(12247086,7),(10383399,7)] (by decide +kernel) (bc s294 (bc s250 ball_nil))
lemma s140_2047 : SR 47244643116 2047 4 := mS s140 (by decide +kernel)
lemma s312 : SR 47256177452 2047 5 := pAO 4298113548 42958063904 0xfffffffff 2080 2080 [(47244643116,5),(47256177408,5)] (by decide +kernel) (bc s140_2047 (bc s196_2047 ball_nil))
lemma s313 : SR 48330181485 2047 7 := pAO 4298113612 44032067873 0x7fffffffffffffff 0x20820 0x21820 [(48318385005,7),(48330181440,7),(47256177452,6)] (by decide +kernel) (bc s270_2047 (bc s197_2047 (bc s312 ball_nil)))
lemma s314 : SR 187245 2047 6 := pAO 164428 22817 0xfffffffff 32 32 [(153957,6)] (by decide +kernel) (bc s282 ball_nil)
lemma s311_2047 : SR 12513327 2047 7 := mS s311 (by decide +kernel)
lemma s310_2047 : SR 12250030 2047 7 := mS s310 (by decide +kernel)
lemma s119_2047 : SR 46182349547 2047 8 := mS s119 (by decide +kernel)
lemma s252_2047 : SR 10385895 2047 8 := mS s252 (by decide +kernel)
lemma s220_2047 : SR 48330365760 2047 8 := mS s220 (by decide +kernel)
lemma s281_2047 : SR 48318569325 2047 8 := mS s281 (by decide +kernel)
lemma s307_2047 : SR 41886316992 2047 8 := mS s307 (by decide +kernel)
lemma s143_2047 : SR 49392315310 2047 8 := mS s143 (by decide +kernel)
lemma s298_2047 : SR 49404373934 2047 9 := mS s298 (by decide +kernel)
abbrev Ls315 := [(49404373934,10),(50478189551,10),(49392315310,9),(41886316992,9),(48318569325,9),(48330365760,9),(10385895,9),(46182349547,9),(50478379008,8),(49404373888,8),(12250030,8),(12513327,8),(48330181485,8),(187245,7)]
abbrev Is315 := mI 50478382063 4298810060 Ls315 (inpA 2047)
abbrev fs315 (k : ℕ) (s : St) := !nopt1F 50478382063 4298810060 46179572003 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k true s.ls s.pz s.ws
abbrev fps315 (k : ℕ) (p : Bool × St) := !nopt1F 50478382063 4298810060 46179572003 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs315 : List St := gR 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9238e38e38a28a28a2861 11 [] 50478382063 Is315
lemma cs315 : cS 50478382063 4298810060 46179572003 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9238e38e38a28a28a2861 11 Ls315 = true := by decide +kernel
abbrev Ks315 (k : ℕ) := kids1St 50478382063 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k
abbrev ESs315 := nopt1F_step_expand 50478382063 4298810060 46179572003 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820
abbrev EPs315 := nopt1F_step_expandP 50478382063 4298810060 46179572003 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820
abbrev Hx8 : List St := ((rs315.drop 0).take 1)
abbrev Cx8 : List (Bool × St) := Hx8.flatMap (fun s => Ks315 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx8 : Cx8.all (fps315 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex8 : Hx8.all (fs315 11) = true := ESs315 8 Hx8 (by decide +kernel) hx8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js315_1 : ((rs315.drop 1).take 2).all (fs315 11) = true := by decide +kernel
abbrev Hx9 : List St := ((rs315.drop 3).take 1)
abbrev Cx9 : List (Bool × St) := Hx9.flatMap (fun s => Ks315 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx9 : Cx9.all (fps315 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex9 : Hx9.all (fs315 11) = true := ESs315 8 Hx9 (by decide +kernel) hx9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js315_3 : (rs315.drop 4).all (fs315 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os315 : rs315.all (fs315 11) = true := all_first rs315 (fs315 11) 1 ex8 (all_next rs315 (fs315 11) 1 2 js315_1 (all_next rs315 (fs315 11) 3 1 ex9 js315_3))
lemma s315 : SR 50478382063 2047 11 := pA cs315 (bc s298_2047 (bc s302 (bc s143_2047 (bc s307_2047 (bc s281_2047 (bc s220_2047 (bc s252_2047 (bc s119_2047 (bc s308 (bc s309 (bc s310_2047 (bc s311_2047 (bc s313 (bc s314 ball_nil)))))))))))))) os315
lemma s298_2991 : SR 49404373934 2991 9 := mS s298 (by decide +kernel)
lemma s328 : SubRefuteFrom 32723437470 INP_ALL 9 := tF s298_2991 [(34,35),(25,28),(24,25),(23,27),(22,27),(18,26),(17,28),(16,25),(15,27),(14,26),(13,25),(10,11),(4,5)] (by decide +kernel)
lemma s302_1003 : SR 50478189551 1003 9 := mS s302 (by decide +kernel)
lemma s336 : SR 33294125023 3071 9 := tF s302_1003 [(34,35),(22,23),(10,11),(4,5)] (by decide +kernel)
lemma s341 : SubRefuteFrom 391906775 INP_ALL 8 := tF s174_2523 [(28,29),(22,23),(10,11),(4,5)] (by decide +kernel)
lemma s344 : SubRefuteFrom 25087968704 INP_ALL 8 := tF s174_2523 [(33,34),(31,32),(30,32),(29,34),(28,34),(27,31),(23,30),(22,30),(21,32),(17,34),(16,31),(15,30),(14,32),(13,34),(12,31),(11,30),(10,30),(9,32),(5,34),(4,31),(3,30),(2,32),(1,31),(0,30)] (by decide +kernel)
lemma s348 : SubRefuteFrom 31625054045 INP_ALL 8 := tF s174_2523 [(31,34),(30,33),(29,30),(28,30),(27,32),(25,27),(23,34),(22,33),(21,30),(20,32),(19,33),(18,30),(10,11),(7,9),(5,34),(4,5),(3,33),(2,32),(1,33),(0,30)] (by decide +kernel)
lemma s350 : SubRefuteFrom 31632656192 INP_ALL 8 := tF s174_2523 [(33,34),(32,33),(31,32),(30,32),(29,34),(28,34),(27,33),(25,27),(23,30),(22,30),(21,32),(19,21),(17,34),(16,33),(15,30),(14,32),(13,34),(12,33),(11,30),(10,30),(9,32),(7,9),(5,34),(4,33),(3,30),(2,32),(1,33),(0,30)] (by decide +kernel)
lemma s320 : SubRefuteFrom 32715573150 INP_ALL 8 := tF s174_2523 [(31,34),(30,31),(29,33),(28,33),(27,32),(25,27),(24,25),(23,34),(22,31),(21,33),(20,32),(19,31),(18,33),(10,11),(7,9),(6,7),(5,34),(4,5),(3,31),(2,32),(1,33),(0,31)] (by decide +kernel)
lemma s145 : SubRefuteFrom 15267266574 INP_ALL 5 := tF s38_1421 [(31,33),(30,31),(29,32),(28,33),(27,31),(26,32),(25,31),(24,27),(23,26),(22,33),(21,25),(20,32),(19,31),(18,27),(17,26),(16,25),(15,27),(14,26),(13,27),(4,31),(3,4),(2,32),(1,33)] (by decide +kernel)
lemma s326 : SubRefuteFrom 23997186048 INP_ALL 5 := tF s38_1421 [(33,34),(30,34),(29,32),(27,31),(26,32),(25,28),(24,34),(23,26),(21,25),(18,31),(17,32),(16,28),(15,34),(14,26),(13,25),(12,31),(11,32),(10,34),(9,31),(8,32),(7,34),(6,31),(5,32),(4,34),(3,31),(2,32),(1,31)] (by decide +kernel)
lemma s154 : SubRefuteFrom 30534533148 INP_ALL 5 := tF s38_1421 [(33,34),(31,33),(30,34),(29,32),(28,34),(27,28),(26,32),(25,33),(24,27),(23,26),(22,34),(21,28),(20,32),(19,33),(18,27),(17,26),(16,28),(15,27),(14,26),(13,27),(4,34),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s202 : SubRefuteFrom 30541873152 INP_ALL 5 := tF s38_1421 [(33,34),(31,33),(30,34),(29,32),(28,33),(27,33),(26,32),(25,28),(24,34),(23,26),(21,27),(19,21),(18,33),(17,32),(16,28),(15,34),(14,26),(13,27),(12,33),(11,32),(10,34),(9,33),(8,32),(7,34),(6,33),(5,32),(4,34),(3,33),(2,32),(1,33)] (by decide +kernel)
lemma s351 : SubRefuteFrom 32723435550 INP_ALL 7 := pAO 4734844940 27988590610 0x7fffffffffffffff 0x820820 0x861861 [(15267266574,6),(23997186048,6),(30534533148,6),(30541873152,6)] (by decide +kernel) (bc s145 (bc s326 (bc s154 (bc s202 ball_nil))))
lemma s345 : SubRefuteFrom 486541149 INP_ALL 6 := tF s96_2908 [(28,29),(24,28),(22,23),(21,22),(20,21),(19,22),(17,21),(16,21),(15,17),(14,16),(13,20),(12,18),(11,19),(10,18),(9,17),(8,16),(7,15),(6,14),(5,13),(4,12),(3,11),(2,7),(1,5),(0,1)] (by decide +kernel)
lemma s349 : SubRefuteFrom 494143296 INP_ALL 6 := tF s96_2908 [(28,29),(24,28),(22,23),(18,22),(16,17),(15,16),(13,16),(12,14),(11,15),(10,14),(9,13),(8,12),(7,11),(6,7)] (by decide +kernel)
lemma s340 : SubRefuteFrom 357827925 INP_ALL 6 := tF s99_2428 [(34,35),(33,34),(31,33),(30,32),(29,32),(28,32),(27,31),(25,30),(24,28),(23,25),(22,29),(21,27),(20,23),(19,25),(18,21),(17,23),(16,23),(15,21),(13,19),(12,16),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel)
lemma s352 : SubRefuteFrom 3408717 INP_ALL 4 := tF s89_2844 [(28,29),(26,27),(25,28),(24,27),(22,26),(21,22),(20,25),(19,25),(18,24),(16,23),(15,22),(14,16),(13,22),(12,19),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel)
lemma s322 : SubRefuteFrom 477102108 INP_ALL 4 := tF s89_2844 [(28,29),(23,26),(22,23),(21,27),(20,28),(16,17),(14,16),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5)] (by decide +kernel)
lemma s353 : SubRefuteFrom 494143325 INP_ALL 7 := pAO 422576716 71566609 0x7fffffffffffffff 0x20820820 0x228a0820 [(486541149,7),(494143296,7),(357827925,7),(3408717,5),(477102108,5)] (by decide +kernel) (bc s345 (bc s349 (bc s340 (bc s352 (bc s322 ball_nil)))))
lemma s292_2987 : SR 49404185518 2987 7 := mS s292 (by decide +kernel)
lemma s321 : SubRefuteFrom 32220120990 INP_ALL 7 := tF s292_2987 [(34,35),(22,23),(10,11),(4,5)] (by decide +kernel)
lemma s313_875 : SR 48330181485 875 7 := mS s313 (by decide +kernel)
lemma s355 : SR 31146116957 3071 7 := tF s313_875 [(34,35),(22,23),(10,11),(4,5)] (by decide +kernel)
lemma s202_3071 : SR 30541873152 3071 5 := mS s202 (by decide +kernel)
lemma s356 : SR 32723435520 3071 6 := pAO 4734844928 27988590592 0x7ffffffff 32 32 [(30541873152,6)] (by decide +kernel) (bc s202_3071 ball_nil)
lemma s357 : SubRefuteFrom 374867350 INP_ALL 6 := tF s221_2862 [(34,35),(31,34),(30,33),(29,32),(28,31),(27,30),(26,29),(25,27),(22,23),(19,21),(17,28),(16,17),(15,25),(14,26),(13,16),(12,15),(11,14),(10,14),(9,13),(7,13),(6,12),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel)
lemma s358 : SubRefuteFrom 30541874944 INP_ALL 6 := tF s221_2862 [(34,35),(26,28),(25,26),(24,27),(23,28),(22,28),(19,26),(18,27),(17,28),(16,26),(15,27),(14,26),(10,11)] (by decide +kernel)
lemma s358_3071 : SR 30541874944 3071 6 := mS s358 (by decide +kernel)
lemma s357_3071 : SR 374867350 3071 6 := mS s357 (by decide +kernel)
lemma s321_3071 : SR 32220120990 3071 7 := mS s321 (by decide +kernel)
lemma s353_3071 : SR 494143325 3071 7 := mS s353 (by decide +kernel)
lemma s351_3071 : SR 32723435550 3071 7 := mS s351 (by decide +kernel)
lemma s320_3071 : SR 32715573150 3071 8 := mS s320 (by decide +kernel)
lemma s350_3071 : SR 31632656192 3071 8 := mS s350 (by decide +kernel)
lemma s348_3071 : SR 31625054045 3071 8 := mS s348 (by decide +kernel)
lemma s344_3071 : SR 25087968704 3071 8 := mS s344 (by decide +kernel)
lemma s341_3071 : SR 391906775 3071 8 := mS s341 (by decide +kernel)
lemma s328_3071 : SR 32723437470 3071 9 := mS s328 (by decide +kernel)
abbrev Ls359 := [(32723437470,10),(33294125023,10),(391906775,9),(25087968704,9),(31625054045,9),(31632656192,9),(32715573150,9),(32723435550,8),(494143325,8),(32220120990,8),(31146116957,8),(32723435520,7),(374867350,7),(30541874944,7)]
abbrev Is359 := mI 33814218719 4751622860 Ls359 (inpA 3071)
abbrev fs359 (k : ℕ) (s : St) := !nopt1F 33814218719 4751622860 29062595859 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k true s.ls s.pz s.ws
abbrev fps359 (k : ℕ) (p : Bool × St) := !nopt1F 33814218719 4751622860 29062595859 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rs359 : List St := gR 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9249238e38e28a28a2861 11 [] 33814218719 Is359
lemma cs359 : cS 33814218719 4751622860 29062595859 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 0x9249238e38e28a28a2861 11 Ls359 = true := by decide +kernel
abbrev Ks359 (k : ℕ) := kids1St 33814218719 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820 k
abbrev ESs359 := nopt1F_step_expand 33814218719 4751622860 29062595859 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820
abbrev EPs359 := nopt1F_step_expandP 33814218719 4751622860 29062595859 0xfffffffffffffffffffffffffffffffffffffff 0x820820820820820820820
abbrev Hx10 : List St := ((rs359.drop 0).take 1)
abbrev Cx10 : List (Bool × St) := Hx10.flatMap (fun s => Ks359 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx10 : Cx10.all (fps359 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex10 : Hx10.all (fs359 11) = true := ESs359 8 Hx10 (by decide +kernel) hx10
lemma js359_1 : ((rs359.drop 1).take 1).all (fs359 11) = true := by decide +kernel
abbrev Hx11 : List St := ((rs359.drop 2).take 1)
abbrev Cx11 : List (Bool × St) := Hx11.flatMap (fun s => Ks359 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx11c_0 : (Cx11.take 13).all (fps359 10) = true := by decide +kernel
lemma jx11c_1 : (Cx11.drop 13).all (fps359 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx11 : Cx11.all (fps359 10) = true := all_first Cx11 (fps359 10) 13 jx11c_0 jx11c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex11 : Hx11.all (fs359 11) = true := ESs359 8 Hx11 (by decide +kernel) hx11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js359_3 : ((rs359.drop 3).take 2).all (fs359 11) = true := by decide +kernel
abbrev Hx12 : List St := (rs359.drop 5)
abbrev Cx12 : List (Bool × St) := Hx12.flatMap (fun s => Ks359 10 (true, s))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx12c_0 : (Cx12.take 8).all (fps359 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx12c_1 : ((Cx12.drop 8).take 10).all (fps359 10) = true := by decide +kernel
lemma jx12c_2 : (Cx12.drop 18).all (fps359 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx12 : Cx12.all (fps359 10) = true := all_first Cx12 (fps359 10) 8 jx12c_0 (all_next Cx12 (fps359 10) 8 10 jx12c_1 jx12c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex12 : Hx12.all (fs359 11) = true := ESs359 8 Hx12 (by decide +kernel) hx12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os359 : rs359.all (fs359 11) = true := all_first rs359 (fs359 11) 1 ex10 (all_next rs359 (fs359 11) 1 1 js359_1 (all_next rs359 (fs359 11) 2 1 ex11 (all_next rs359 (fs359 11) 3 2 js359_3 ex12)))
lemma s359 : SR 33814218719 3071 11 := pA cs359 (bc s328_3071 (bc s336 (bc s341_3071 (bc s344_3071 (bc s348_3071 (bc s350_3071 (bc s320_3071 (bc s351_3071 (bc s353_3071 (bc s321_3071 (bc s355 (bc s356 (bc s357_3071 (bc s358_3071 ball_nil)))))))))))))) os359
lemma s361 : SubRefuteFrom 7516221895 INP_ALL 6 := tF s99_2428 [(34,35),(33,34),(31,33),(28,29),(27,28),(26,27),(25,27),(24,26),(23,24),(22,26),(21,25),(19,24),(17,21),(16,23),(15,22),(13,21),(11,20),(10,19),(9,18),(8,17),(7,16),(6,15),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel)
lemma s139 : SubRefuteFrom 40802347430 INP_ALL 6 := tF s99_2428 [(31,35),(30,35),(28,29),(27,28),(25,27),(24,26),(23,24),(22,26),(21,25),(20,24),(19,24),(18,19),(17,22),(16,23),(15,22),(14,16),(13,21),(12,20),(11,20),(10,19),(9,18),(8,16),(7,15),(6,12),(5,10),(4,9),(3,6),(2,4),(1,3)] (by decide +kernel)
lemma s305 : SubRefuteFrom 41886314496 INP_ALL 6 := tF s141_2979 [(33,35),(31,35),(30,33),(22,23),(21,23),(20,23),(19,23),(18,19),(17,18),(16,20),(15,17),(14,20),(13,18),(12,23),(11,12),(10,19),(9,13),(8,14),(7,17),(6,20),(5,18),(4,23),(3,19),(2,20),(1,23)] (by decide +kernel)
lemma s175 : SubRefuteFrom 7518028224 INP_ALL 5 := tF s38_1421 [(30,31),(29,32),(28,30),(27,31),(26,32),(25,30),(24,31),(23,32),(22,30),(21,31),(18,30),(17,32),(16,31),(15,30),(14,32),(13,30),(8,32),(7,30),(6,31),(5,32),(4,30),(3,31),(2,32),(1,31)] (by decide +kernel)
lemma s304 : SubRefuteFrom 37590282240 INP_ALL 3 := tF s76_2729 [(33,35),(32,33),(31,35),(30,32),(21,23),(20,21),(19,20),(18,20),(17,18),(16,18),(15,18),(14,18),(13,23),(12,19),(11,18),(10,23),(9,19),(8,18),(7,23),(6,19),(5,18),(4,23),(3,19),(2,23),(1,23)] (by decide +kernel)
lemma s362 : SubRefuteFrom 37590284515 INP_ALL 6 := pAO 663744 37589620771 0x3ffffffffffff 0x820820 0x8a2860 [(37590284480,6),(145635,5),(37590141120,4),(37590282240,4)] (by decide +kernel) (bc s113 (bc s107 (bc s82 (bc s304 ball_nil))))
lemma s216_1390 : SR 22554170688 1390 5 := mS s216 (by decide +kernel)
lemma s280 : SubRefuteFrom 39728601445 INP_ALL 5 := tF s216_1390 [(34,35),(21,22),(20,21),(19,21),(17,20),(16,17),(15,19),(13,18),(11,16),(10,11),(9,15),(7,13),(5,10),(4,9),(3,7),(2,4),(1,3),(0,1)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s363 : SubRefuteFrom 41886317031 INP_ALL 9 := pAO 4296679620 37589637411 0xffffffffffffffffffffffff 0x820820820820820 0x8e28e38a28a2820 [(41886316992,9),(10385895,9),(7516221895,7),(40802347430,7),(10226151,7),(41886314496,7),(7518028224,6),(40812306432,6),(37590284515,7),(39728601445,6)] (by decide +kernel) (bc s307 (bc s252 (bc s361 (bc s139 (bc s172 (bc s305 (bc s175 (bc s297 (bc s362 (bc s280 ball_nil))))))))))
lemma s416 : SR 7516221888 3839 6 := tF s1_1362 [(33,34),(31,33),(27,28),(26,31),(25,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(10,12),(9,10),(8,30),(7,9)] (by decide +kernel)
lemma s417 : SR 23622411648 3839 6 := tF s1_1362 [(30,31),(27,28),(26,31),(25,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,15),(8,34),(7,16),(6,16)] (by decide +kernel)
lemma s418 : SR 22548665664 3839 5 := tF s282_327 [(33,34),(31,34),(30,34),(29,32),(28,30),(27,34),(26,32),(25,30),(24,34),(23,32),(22,30),(21,34),(20,32),(19,30),(18,34),(17,32),(16,30),(15,16),(14,30),(13,34),(12,34),(11,14),(10,12),(9,16),(8,12),(7,10),(6,16),(5,8),(4,6),(3,10),(2,6),(1,10),(0,10)] (by decide +kernel)
lemma s419 : SR 24696157632 3839 8 := pAO 4295041216 20401116416 0x7ffffffff 0x20820 0x22861 [(7516221888,7),(23622411648,7),(22548665664,6)] (by decide +kernel) (bc s416 (bc s417 (bc s418 ball_nil)))
lemma s419_1254 : SR 24696157632 1254 8 := mS s419 (by decide +kernel)
lemma s367 : SR 630610240 4087 8 := tF s419_1254 [(33,34),(32,33),(30,31),(29,33),(28,32),(27,31),(26,30),(25,28),(24,27),(23,25),(20,29),(19,29),(18,24),(17,29),(16,17),(15,24),(14,23),(13,29),(12,24),(11,24),(10,12),(9,24),(8,18),(7,24)] (by decide +kernel)
lemma s15_2985 : SR 50175934510 2985 9 := mS s15 (by decide +kernel)
lemma s48 : SR 49404370990 4091 9 := tF s15_2985 [(28,29),(25,28),(24,28),(22,27),(18,26),(17,25),(16,24),(15,22),(14,18),(13,16)] (by decide +kernel)
lemma s369 : SR 22900987200 4063 8 := tF s419_1254 [(29,31),(28,29),(26,28),(25,28),(23,28),(22,24),(21,28),(20,24),(19,28),(18,24),(17,28),(15,24),(14,34),(13,28),(11,24),(10,12),(9,24),(8,30),(7,24)] (by decide +kernel)
lemma s376 : SR 392000983 3071 10 := tF s435_2878 [(34,35),(31,34),(29,33),(28,33),(27,32),(25,32),(24,28),(23,31),(22,31),(21,30),(19,30),(18,22),(17,29),(16,29),(15,21),(13,27),(12,23),(11,12),(10,23),(9,13),(8,14),(7,21),(6,16),(5,17),(4,15),(3,11),(2,9),(1,5),(0,3)] (by decide +kernel)
lemma s378 : SR 357913920 4087 8 := tF s419_1254 [(33,34),(30,31),(29,33),(28,32),(27,31),(26,30),(25,29),(24,27),(23,25),(22,23),(20,28),(19,28),(18,24),(17,28),(15,24),(14,22),(13,28),(11,24),(10,12),(9,24),(8,18),(7,24)] (by decide +kernel)
lemma s380 : SR 352408917 4094 8 := tF s419_1254 [(33,34),(32,33),(30,31),(29,33),(28,32),(27,31),(26,30),(25,29),(24,27),(23,25),(22,23),(21,22),(20,21),(19,20),(18,19),(17,18),(15,17),(14,28),(13,28),(11,15),(10,12),(9,13),(8,24),(7,24),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel)
lemma s381 : SR 528349151 3071 11 := pAO 456762060 71587091 0x3fffffffffffffffffffffffffffffffffffff 32 32 [(392000983,11)] (by decide +kernel) (bc s376 ball_nil)
lemma s382 : SR 3461952 3583 5 := pAO 3179072 282880 0xfffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s382_334 : SR 3461952 334 5 := mS s382 (by decide +kernel)
lemma s383 : SR 10918464 3583 5 := tF s382_334 [(22,23),(20,23),(17,23),(16,23),(15,21),(14,23),(12,18),(10,11),(8,11)] (by decide +kernel)
lemma s384 : SR 11717376 3583 5 := tF s382_334 [(22,23),(19,23),(18,23),(16,17),(13,17),(12,17),(11,17),(10,17),(9,15),(8,14),(7,17),(6,17)] (by decide +kernel)
lemma s385 : SR 11983680 3583 7 := pAO 3310144 8673536 0xfffffffff 0x20820 0x21861 [(3461952,6),(10918464,6),(11717376,6)] (by decide +kernel) (bc s382 (bc s383 (bc s384 ball_nil)))
lemma s114_3583 : SR 44023585344 3583 4 := mS s114 (by decide +kernel)
lemma s50_3583 : SR 47244823296 3583 5 := mS s50 (by decide +kernel)
lemma s214_3583 : SR 13958697792 3583 5 := mS s214 (by decide +kernel)
lemma s386 : SR 48318569280 3583 7 := pAO 4295131712 44023437568 0x7ffffffff 0x20820 0x22861 [(13958697792,6),(47244823296,6),(44023585344,5)] (by decide +kernel) (bc s214_3583 (bc s50_3583 (bc s114_3583 ball_nil)))
lemma s387 : SR 44034333248 3583 6 := pAO 2261568 44032071680 0x7ffffffff 2080 2144 [(10918464,6),(44023585344,5)] (by decide +kernel) (bc s383 (bc s114_3583 ball_nil))
lemma s67_2660 : SR 44023585344 2660 5 := mS s67 (by decide +kernel)
lemma s388 : SR 13962104832 3583 5 := tF s67_2660 [(34,35),(32,34),(30,32),(21,33),(20,32),(19,33),(18,21),(17,32),(16,33),(15,20),(14,15),(13,21),(12,14),(11,33),(10,15),(9,21),(8,15),(7,15),(6,15)] (by decide +kernel)
lemma s389 : SR 47256177408 3583 5 := tF s67_2660 [(32,33),(31,33),(30,33),(23,32),(22,32),(21,32),(20,32),(19,21),(18,20),(17,32),(16,21),(15,20),(14,21),(13,21),(12,21),(11,33),(9,21),(8,9),(7,9),(6,9)] (by decide +kernel)
lemma s87_3583 : SR 47256354816 3583 5 := mS s87 (by decide +kernel)
lemma s192_3583 : SR 13962052416 3583 5 := mS s192 (by decide +kernel)
abbrev Ls390 := [(11983680,8),(48318569280,8),(44034333248,7),(13962104832,6),(47256177408,6),(3461952,6),(10918464,6),(11717376,6),(13962052416,6),(47256354816,6),(13958697792,6),(47244823296,6)]
abbrev Is390 := mI 48330365760 4298277440 Ls390 (inpA 3583)
abbrev fs390 (k : ℕ) (s : St) := !nopt1F 48330365760 4298277440 44032088320 0x7fffffffffffffff 0x820820820820820820 k true s.ls s.pz s.ws
abbrev rs390 : List St := gR 0x7fffffffffffffff 0x820820820820820820 0x8e38e38e38e38e2861 9 [] 48330365760 Is390
lemma cs390 : cS 48330365760 4298277440 44032088320 0x7fffffffffffffff 0x820820820820820820 0x8e38e38e38e38e2861 9 Ls390 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js390_0 : (rs390.take 4).all (fs390 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js390_1 : (rs390.drop 4).all (fs390 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os390 : rs390.all (fs390 9) = true := all_first rs390 (fs390 9) 4 js390_0 js390_1
lemma s390 : SR 48330365760 3583 9 := pA cs390 (bc s385 (bc s386 (bc s387 (bc s388 (bc s389 (bc s382 (bc s383 (bc s384 (bc s192_3583 (bc s87_3583 (bc s214_3583 (bc s50_3583 ball_nil)))))))))))) os390
lemma s397 : SR 16361717775 4079 9 := tF s15_2985 [(34,35),(30,34),(28,29),(24,28),(22,23),(18,22),(4,5),(0,4)] (by decide +kernel)
lemma s405 : SR 16110060495 4093 9 := tF s15_2985 [(34,35),(30,34),(28,29),(27,28),(26,28),(25,26),(24,28),(23,26),(22,27),(18,26),(17,25),(16,24),(15,23),(14,22),(13,17),(12,16),(11,15),(10,14),(9,13),(8,12),(7,11),(6,10),(4,5),(0,4)] (by decide +kernel)
lemma s406 : SR 29127 4094 6 := tF s1_1362 [(33,34),(31,33),(30,31),(29,32),(28,30),(27,31),(25,30),(24,27),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,12),(9,16),(8,14),(7,15),(6,13),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel)
lemma s379 : SR 87381 4094 5 := tF s282_327 [(16,17),(12,14),(11,12),(10,11),(8,10),(6,16),(5,12),(4,5),(2,6),(0,12)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s407 : SR 95703 4094 8 := pAO 73924 21779 0x7ffffffff 0x20820 0x22861 [(29127,7),(91542,7),(87381,6)] (by decide +kernel) (bc s406 (bc s70 (bc s379 ball_nil)))
lemma s408 : SR 116508 4094 5 := tF s16_2442 [(28,29),(27,28),(26,27),(25,27),(24,27),(23,26),(22,26),(21,25),(20,22),(19,21),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,17),(9,13),(8,10),(7,9),(6,12),(5,11),(4,7),(3,6),(2,5)] (by decide +kernel)
lemma s409 : SR 58254 4094 5 := tF s9_2825 [(28,29),(26,28),(25,28),(24,27),(23,25),(22,26),(20,25),(19,25),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,16),(9,12),(8,11),(7,10),(5,8),(4,5),(3,9),(2,7),(1,4)] (by decide +kernel)
lemma s410 : SR 124830 4094 7 := pAO 107148 17682 0x7ffffffff 0x20820 0x21860 [(91542,7),(116508,6),(58254,6)] (by decide +kernel) (bc s70 (bc s408 (bc s409 ball_nil)))
lemma s410_1926 : SR 124830 1926 7 := mS s410 (by decide +kernel)
lemma s412 : SR 62415 4094 7 := tF s410_1926 [(12,16),(10,12),(9,15),(8,14),(7,13),(6,10),(0,4)] (by decide +kernel)
lemma s411 : SR 54093 4094 5 := tF s16_2442 [(28,29),(27,28),(26,27),(24,27),(23,24),(22,26),(21,25),(20,22),(19,22),(18,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,14),(10,17),(9,16),(8,12),(7,15),(6,13),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel)
lemma s108_2759 : SR 178923 2759 5 := mS s108 (by decide +kernel)
lemma s413 : SubRefuteFrom 112347 INP_ALL 5 := tF s108_2759 [(16,17),(10,11),(4,5)] (by decide +kernel)
lemma s413_4094 : SR 112347 4094 5 := mS s413 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s414 : SR 128991 4094 9 := pAO 107212 21779 0xffffffffffffff 0x820820820 0x8e38e1860 [(95703,9),(124830,8),(62415,8),(54093,6),(116508,6),(112347,6)] (by decide +kernel) (bc s407 (bc s410 (bc s412 (bc s411 (bc s408 (bc s413_4094 ball_nil))))))
lemma s415 : SR 65514495808 3583 10 := pAO 4298342976 61216152832 0xffffffffffffffffffffffff 32 32 [(48330365760,10)] (by decide +kernel) (bc s390 ball_nil)
lemma s390_2414 : SR 48330365760 2414 9 := mS s390 (by decide +kernel)
lemma s428 : SR 41886316992 3967 9 := tF s390_2414 [(31,33),(19,21),(13,15),(7,9)] (by decide +kernel)
lemma s415_3438 : SR 65514495808 3438 10 := mS s415 (by decide +kernel)
lemma s429 : SR 59070447040 3967 10 := tF s415_3438 [(31,33),(19,21),(13,15),(7,9)] (by decide +kernel)
lemma s436 : SR 66537905984 4031 11 := pAO 5254644288 61283261696 0xfffffffffffffffffffffffffffffffffffffff 32 32 [(49085340480,11)] (by decide +kernel) (bc s435 ball_nil)
lemma s239 : SubRefuteFrom 391999511 INP_ALL 8 := tF s174_2523 [(28,29),(24,28),(22,23),(18,22),(15,16),(14,16),(13,16),(12,14),(11,12),(10,13),(9,16),(8,14),(7,13),(6,16),(4,5),(0,4)] (by decide +kernel)
lemma s338 : SubRefuteFrom 391906752 INP_ALL 6 := tF s96_2908 [(28,29),(25,27),(24,28),(22,23),(19,21),(18,22),(16,17),(13,16),(12,14),(11,15),(10,14),(9,13),(8,12),(7,11),(6,9)] (by decide +kernel)
lemma s193 : SubRefuteFrom 221512512 INP_ALL 4 := tF s89_2844 [(28,29),(25,28),(24,25),(22,23),(19,22),(18,19),(16,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,7)] (by decide +kernel)
lemma s110_2766 : SR 11451072 2766 4 := mS s110 (by decide +kernel)
lemma s500 : SubRefuteFrom 511182720 INP_ALL 4 := tF s110_2766 [(25,28),(24,25),(23,27),(22,27),(20,26),(18,20),(17,28),(16,25),(15,27),(14,26),(13,25),(12,26),(11,22),(10,11),(9,21),(8,20),(7,19),(6,20)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s501 : SubRefuteFrom 528222144 INP_ALL 7 := pAO 456655552 71566592 0x3ffffffffffff 0x820820 0x8a2820 [(391906752,7),(494143296,7),(221512512,5),(511182720,5)] (by decide +kernel) (bc s338 (bc s349 (bc s193 (bc s500 ball_nil))))
lemma s501_2010 : SR 528222144 2010 7 := mS s501 (by decide +kernel)
lemma s438 : SubRefuteFrom 528347136 INP_ALL 7 := tF s501_2010 [(24,28),(18,22),(14,15),(13,14),(12,13),(11,16),(10,12),(9,15),(8,14),(7,13),(6,16)] (by decide +kernel)
lemma s439 : SubRefuteFrom 251719695 INP_ALL 6 := tF s96_2908 [(28,29),(25,28),(22,23),(21,22),(20,21),(19,22),(18,21),(17,20),(16,21),(13,20),(11,19),(10,18),(9,17),(8,16),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel)
lemma s440 : SubRefuteFrom 486658077 INP_ALL 6 := tF s96_2908 [(28,29),(22,23),(21,22),(20,21),(19,22),(18,21),(17,21),(16,21),(13,20),(11,19),(10,18),(9,17),(8,13),(7,11),(6,10),(5,9),(4,8),(3,7),(2,6),(1,5),(0,1)] (by decide +kernel)
lemma s200 : SubRefuteFrom 494260224 INP_ALL 6 := tF s96_2908 [(28,29),(22,23),(16,17)] (by decide +kernel)
lemma s442 : SubRefuteFrom 7987230 INP_ALL 6 := tF s291_939 [(32,33),(31,32),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(20,23),(18,24),(17,23),(16,18),(15,17),(13,20),(12,14),(11,20),(10,14),(9,20),(8,14),(7,13),(6,7),(5,6),(4,5),(3,19),(2,13)] (by decide +kernel)
lemma s444 : SubRefuteFrom 255590415 INP_ALL 6 := tF s291_939 [(32,33),(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,27),(22,27),(20,27),(18,26),(17,20),(16,26),(15,20),(14,26),(13,20),(12,26),(11,20),(10,26),(9,20),(8,26),(7,25),(6,7),(5,6),(4,5),(3,19),(2,25),(0,4)] (by decide +kernel)
lemma s323 : SubRefuteFrom 511180830 INP_ALL 6 := tF s291_939 [(31,32),(30,33),(29,32),(28,31),(27,30),(26,29),(25,26),(24,26),(23,26),(22,27),(20,27),(18,26),(17,20),(16,26),(15,20),(14,26),(13,20),(12,26),(11,20),(10,26),(9,20),(8,26),(7,25),(6,7),(5,6),(4,5),(3,19),(2,25)] (by decide +kernel)
lemma s445 : SubRefuteFrom 528347167 INP_ALL 9 := pAO 456761356 71585811 0xffffffffffffffffffffffff 0x820820820820 0x8a28a28a2860 [(391999511,9),(528347136,8),(251719695,7),(486658077,7),(494260224,7),(7987230,7),(255590415,7),(511180830,7)] (by decide +kernel) (bc s239 (bc s438 (bc s439 (bc s440 (bc s200 (bc s442 (bc s444 (bc s323 ball_nil))))))))
lemma s247 : SubRefuteFrom 6125015 INP_ALL 8 := tF s218_1902 [(32,34),(31,34),(30,31),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,27),(21,26),(19,26),(17,25),(15,24),(13,24),(11,23),(9,21),(7,21),(5,17),(4,15),(3,11),(2,9),(1,5),(0,3)] (by decide +kernel)
lemma s446 : SubRefuteFrom 62415 INP_ALL 6 := tF s96_2908 [(28,29),(27,28),(26,27),(25,28),(24,25),(23,24),(22,27),(21,23),(20,22),(19,26),(18,25),(17,24),(16,25),(13,24),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,17),(4,16),(3,11),(2,10),(1,5),(0,4)] (by decide +kernel)
lemma s447 : SubRefuteFrom 124830 INP_ALL 6 := tF s96_2908 [(28,29),(26,27),(25,28),(24,25),(23,26),(22,27),(21,23),(20,22),(19,26),(18,22),(17,19),(16,25),(15,21),(14,20),(13,24),(12,22),(11,23),(10,22),(9,21),(8,20),(7,19),(6,18),(5,17),(4,12),(3,11),(2,6),(1,5)] (by decide +kernel)
lemma s448 : SubRefuteFrom 3933135 INP_ALL 6 := tF s291_939 [(30,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(18,24),(17,23),(16,22),(15,17),(14,16),(13,15),(12,14),(11,13),(10,12),(9,20),(6,11),(5,10),(4,5),(3,19),(2,7),(0,4)] (by decide +kernel)
lemma s449 : SubRefuteFrom 8255424 INP_ALL 6 := pAO 3777216 4478208 0x3fffffffffffff 0 0 Lnil (by decide +kernel) ball_nil
lemma s441 : SubRefuteFrom 7454748 INP_ALL 4 := tF s89_2844 [(28,29),(25,28),(24,27),(23,25),(22,26),(21,24),(20,23),(19,25),(18,24),(16,23),(15,18),(14,19),(13,19),(12,18),(11,17),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s450 : SubRefuteFrom 8255455 INP_ALL 9 := pAO 3777228 4478227 0x7ffffffffffffffffffffffff 0x20820820820820 0x249238a28a28a0 [(6125015,9),(62415,7),(124830,7),(3933135,7),(7987230,7),(8255424,7),(112347,6),(3408717,5),(7454748,5)] (by decide +kernel) (bc s247 (bc s446 (bc s447 (bc s448 (bc s442 (bc s449 (bc s413 (bc s352 (bc s441 ball_nil)))))))))
lemma s451 : SubRefuteFrom 528349151 INP_ALL 10 := pAO 456762060 71587091 0x3fffffffffffffffffffffffffffffffffffff 2080 2080 [(528347167,10),(8255455,10)] (by decide +kernel) (bc s445 (bc s450 ball_nil))
lemma s451_2015 : SR 528349151 2015 10 := mS s451 (by decide +kernel)
lemma s459 : SubRefuteFrom 801045487 INP_ALL 10 := tF s451_2015 [(28,29),(22,23),(16,17),(10,11),(4,5)] (by decide +kernel)
lemma s271 : SubRefuteFrom 49073359725 INP_ALL 8 := tF s174_2523 [(34,35),(31,35),(30,33),(28,30),(27,32),(25,27),(23,35),(22,33),(21,30),(20,32),(19,33),(18,30),(7,9),(5,35),(3,33),(2,32),(1,33),(0,30)] (by decide +kernel)
lemma s460 : SubRefuteFrom 51266718703 INP_ALL 10 := pAO 5020058316 46246660387 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 [(42540468672,9),(49073359725,9),(49085156160,9),(50163878830,9)] (by decide +kernel) (bc s184 (bc s271 (bc s198 (bc s152 ball_nil))))
lemma s460_3067 : SR 51266718703 3067 10 := mS s460 (by decide +kernel)
lemma s472 : SubRefuteFrom 51266908207 INP_ALL 10 := tF s460_3067 [(30,35),(24,29),(18,23),(16,17),(15,17),(14,15),(13,14),(12,13),(11,12),(10,17),(9,15),(8,14),(7,13),(6,17),(0,5)] (by decide +kernel)
lemma s476 : SubRefuteFrom 32212379550 INP_ALL 8 := tF s174_2523 [(33,34),(32,34),(31,34),(30,33),(29,32),(28,31),(27,34),(26,33),(25,31),(24,34),(23,34),(22,23),(21,22),(20,32),(19,31),(18,33),(17,21),(16,20),(15,19),(14,18),(13,17),(10,11),(7,9),(6,7),(5,34),(4,5),(3,31),(2,32),(1,33),(0,31)] (by decide +kernel)
lemma s480 : SubRefuteFrom 31625170973 INP_ALL 8 := tF s174_2523 [(31,34),(30,33),(29,30),(28,30),(27,32),(25,27),(24,28),(23,34),(22,33),(21,30),(20,32),(19,33),(18,30),(14,15),(13,16),(12,14),(11,12),(10,15),(9,16),(8,14),(7,15),(6,16),(5,30),(4,5),(3,33),(2,32),(1,33),(0,34)] (by decide +kernel)
lemma s482 : SubRefuteFrom 31138633565 INP_ALL 8 := tF s218_1902 [(21,22),(20,21),(19,22),(18,21),(17,21),(13,20),(11,19),(7,18),(5,17),(4,13),(3,11),(2,7),(1,5),(0,1)] (by decide +kernel)
lemma s483 : SubRefuteFrom 33806219231 INP_ALL 10 := pAO 4748059340 29058159891 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 [(32212379550,9),(32715573150,9),(31625170973,9),(31138633565,9)] (by decide +kernel) (bc s476 (bc s320 (bc s480 (bc s482 ball_nil))))
lemma s483_2039 : SR 33806219231 2039 10 := mS s483 (by decide +kernel)
lemma s484 : SubRefuteFrom 51254590447 INP_ALL 10 := tF s483_2039 [(34,35),(28,29),(16,17),(10,11),(4,5)] (by decide +kernel)
lemma s485 : SubRefuteFrom 50478382063 INP_ALL 10 := pAO 4298810060 46179572003 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x861861 [(41886316992,9),(48318569325,9),(48330365760,9),(10385895,9)] (by decide +kernel) (bc s307 (bc s281 (bc s220 (bc s252 ball_nil))))
lemma s490 : SubRefuteFrom 24702186944 INP_ALL 8 := tF s218_1902 [(31,33),(19,21),(13,15),(7,9)] (by decide +kernel)
lemma s473 : SubRefuteFrom 23622411648 INP_ALL 5 := tF s17_2451 [(33,34),(32,34),(31,34),(30,32),(29,31),(28,34),(27,32),(26,34),(25,32),(16,31),(15,31),(14,34),(13,32),(12,31),(11,34),(10,34),(9,32),(6,31),(5,34),(4,32),(3,31),(2,32),(1,31)] (by decide +kernel)
lemma s491 : SubRefuteFrom 33286125504 INP_ALL 7 := pAO 4295074496 28991051008 0xffffffffffffff 0x20820 0x22861 [(13958697792,6),(23622411648,6),(26843649600,5)] (by decide +kernel) (bc s214 (bc s473 (bc s217 ball_nil)))
lemma s116_2798 : SR 46182349504 2798 6 := mS s116 (by decide +kernel)
lemma s495 : SubRefuteFrom 28998219456 INP_ALL 6 := tF s116_2798 [(34,35),(22,23),(16,17),(10,11)] (by decide +kernel)
abbrev Ls496 := [(24702186944,9),(31146235712,9),(33286125504,8),(13958697792,6),(30064887552,6),(8255424,7),(28998219456,7),(15036056448,5),(15036112896,5)]
abbrev Is496 := mI 33294251968 4298744512 Ls496 INP_ALL
abbrev fs496 (k : ℕ) (s : St) := !nopt1F 33294251968 4298744512 28995507456 0xfffffffffffffffffffffffff 0x20820820820820 k true s.ls s.pz s.ws
abbrev rs496 : List St := gR 0xfffffffffffffffffffffffff 0x20820820820820 0x249228a38e1820 9 [] 33294251968 Is496
lemma cs496 : cS 33294251968 4298744512 28995507456 0xfffffffffffffffffffffffff 0x20820820820820 0x249228a38e1820 9 Ls496 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js496_0 : (rs496.take 3).all (fs496 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js496_1 : (rs496.drop 3).all (fs496 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os496 : rs496.all (fs496 9) = true := all_first rs496 (fs496 9) 3 js496_0 js496_1
lemma s496 : SubRefuteFrom 33294251968 INP_ALL 9 := pA cs496 (bc s490 (bc s218 (bc s491 (bc s214 (bc s215 (bc s449 (bc s495 (bc s290 (bc s295 ball_nil))))))))) os496
lemma s499 : SubRefuteFrom 25088061440 INP_ALL 8 := tF s174_2523 [(33,34),(32,34),(30,34),(29,32),(28,32),(27,30),(24,28),(23,31),(22,31),(21,34),(18,22),(17,32),(15,30),(14,16),(13,30),(12,31),(11,12),(10,34),(9,32),(8,14),(7,13),(6,16),(5,30),(4,31),(3,34),(2,32),(1,31),(0,34)] (by decide +kernel)
lemma s195 : SubRefuteFrom 14180156224 INP_ALL 6 := tF s91_2876 [(34,35),(31,34),(30,31),(28,29),(25,28),(24,25),(22,23),(19,22),(18,19),(16,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,11),(7,10),(6,7)] (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma s502 : SubRefuteFrom 33814345664 INP_ALL 10 := pAO 4751729344 29062616320 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820820 0x238e28a1860 [(33294251968,10),(25088061440,9),(31632773120,9),(33286125504,8),(528222144,8),(30541874944,7),(14180156224,7)] (by decide +kernel) (bc s496 (bc s499 (bc s210 (bc s491 (bc s501 (bc s358 (bc s195 ball_nil)))))))
lemma s502_2046 : SR 33814345664 2046 10 := mS s502 (by decide +kernel)
lemma s507 : SubRefuteFrom 51266911168 INP_ALL 10 := tF s502_2046 [(34,35),(28,29),(22,23),(16,17),(10,11)] (by decide +kernel)
lemma s509 : SubRefuteFrom 66521915261 INP_ALL 10 := tF s226_3966 [(22,23),(20,22),(19,23),(18,21),(13,22),(7,21),(5,20),(4,19),(3,18),(2,13),(1,7),(0,1)] (by decide +kernel)
lemma s513 : SubRefuteFrom 59993193920 INP_ALL 10 := tF s226_3966 [(31,33),(25,27),(19,21),(13,15),(7,9)] (by decide +kernel)
lemma s514 : SubRefuteFrom 32220243870 INP_ALL 9 := tF s298_2991 [(34,35),(22,23),(16,17),(10,11),(4,5)] (by decide +kernel)
lemma s516 : SubRefuteFrom 16361779215 INP_ALL 9 := tF s298_2991 [(34,35),(30,34),(25,27),(24,27),(23,25),(22,26),(18,25),(17,24),(16,27),(15,27),(14,26),(13,25),(12,14),(11,12),(10,13),(9,15),(8,14),(7,13),(4,5),(0,4)] (by decide +kernel)
lemma tM991 : RF 991 := pSK s6 (by decide +kernel)
lemma tM1007 : RF 1007 := pSK s28 (by decide +kernel)
lemma tM1015 : RF 1015 := pSK s39 (by decide +kernel)
lemma tM1019 : RF 1019 := pSK s61 (by decide +kernel)
lemma tM1021 : RF 1021 := pSK s68 (by decide +kernel)
lemma tM1022 : RF 1022 := pSK s75 (by decide +kernel)
abbrev LM1023 := [(63265550010,7),(64356093691,8),(67628691328,9),(68719472640,10),(46903769835,10),(67612438462,10),(59992968695,10),(66537905984,11),(937393655,11),(51254590447,12),(50478382063,12),(33814218719,12),(32723437470,10),(49404373934,10),(41886317031,10)]
lemma cM1023 : cS 68719476735 5288731340 63430745395 M0 0x20820820820820820820820 0x238e38618628a38e38e4966 13 LM1023 = true := by decide +kernel
abbrev IM1023 := mI 68719476735 5288731340 LM1023 (inpA 1023)
abbrev fM1023 (k : ℕ) (s : St) := !nopt1F 68719476735 5288731340 63430745395 M0 0x20820820820820820820820 k true s.ls s.pz s.ws
abbrev fpM1023 (k : ℕ) (p : Bool × St) := !nopt1F 68719476735 5288731340 63430745395 M0 0x20820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rM1023 : List St := gR M0 0x20820820820820820820820 0x238e38618628a38e38e4966 13 (inpA 1023) 68719476735 IM1023
lemma s363_1023 : SR 41886317031 1023 9 := mS s363 (by decide +kernel)
lemma s298_1023 : SR 49404373934 1023 9 := mS s298 (by decide +kernel)
lemma s328_1023 : SR 32723437470 1023 9 := mS s328 (by decide +kernel)
lemma s359_1023 : SR 33814218719 1023 11 := mS s359 (by decide +kernel)
lemma s315_1023 : SR 50478382063 1023 11 := mS s315 (by decide +kernel)
lemma s289_1023 : SR 51254590447 1023 11 := mS s289 (by decide +kernel)
lemma s263_1023 : SR 937393655 1023 10 := mS s263 (by decide +kernel)
lemma s226_1023 : SR 66537905984 1023 10 := mS s226 (by decide +kernel)
lemma s190_1023 : SR 59992968695 1023 9 := mS s190 (by decide +kernel)
lemma s160_1023 : SR 67612438462 1023 9 := mS s160 (by decide +kernel)
lemma s130_1023 : SR 46903769835 1023 9 := mS s130 (by decide +kernel)
lemma s106_1023 : SR 68719472640 1023 9 := mS s106 (by decide +kernel)
lemma s94_1023 : SR 67628691328 1023 8 := mS s94 (by decide +kernel)
lemma s86_1023 : SR 64356093691 1023 7 := mS s86 (by decide +kernel)
lemma s79_1023 : SR 63265550010 1023 6 := mS s79 (by decide +kernel)
abbrev KM1023 (k : ℕ) := kids1St 68719476735 M0 0x20820820820820820820820 k
abbrev ESM1023 := nopt1F_step_expand 68719476735 5288731340 63430745395 M0 0x20820820820820820820820
abbrev EPM1023 := nopt1F_step_expandP 68719476735 5288731340 63430745395 M0 0x20820820820820820820820
abbrev Hx13 : List St := rM1023
abbrev Cx13 : List (Bool × St) := Hx13.flatMap (fun s => KM1023 12 (true, s))
abbrev Hx14 : List (Bool × St) := ((Cx13.drop 0).take 1)
abbrev Cx14 : List (Bool × St) := Hx14.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx14c_0 : (Cx14.take 7).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx14c_1 : (Cx14.drop 7).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx14 : Cx14.all (fpM1023 11) = true := all_first Cx14 (fpM1023 11) 7 jx14c_0 jx14c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex14 : Hx14.all (fpM1023 12) = true := EPM1023 9 Hx14 (by decide +kernel) hx14
abbrev Hx15 : List (Bool × St) := ((Cx13.drop 1).take 1)
abbrev Cx15 : List (Bool × St) := Hx15.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx15c_0 : (Cx15.take 2).all (fpM1023 11) = true := by decide +kernel
abbrev Hx16 : List (Bool × St) := ((Cx15.drop 2).take 1)
abbrev Cx16 : List (Bool × St) := Hx16.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx16 : Cx16.all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex16 : Hx16.all (fpM1023 11) = true := EPM1023 8 Hx16 (by decide +kernel) hx16
abbrev Hx17 : List (Bool × St) := ((Cx15.drop 3).take 1)
abbrev Cx17 : List (Bool × St) := Hx17.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx17 : Cx17.all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex17 : Hx17.all (fpM1023 11) = true := EPM1023 8 Hx17 (by decide +kernel) hx17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx15c_3 : ((Cx15.drop 4).take 1).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx15c_4 : ((Cx15.drop 5).take 5).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx15c_5 : ((Cx15.drop 10).take 4).all (fpM1023 11) = true := by decide +kernel
abbrev Hx18 : List (Bool × St) := ((Cx15.drop 14).take 1)
abbrev Cx18 : List (Bool × St) := Hx18.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx18c_0 : (Cx18.take 16).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx18c_1 : (Cx18.drop 16).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx18 : Cx18.all (fpM1023 10) = true := all_first Cx18 (fpM1023 10) 16 jx18c_0 jx18c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex18 : Hx18.all (fpM1023 11) = true := EPM1023 8 Hx18 (by decide +kernel) hx18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx15c_7 : ((Cx15.drop 15).take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx15c_8 : (Cx15.drop 18).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx15 : Cx15.all (fpM1023 11) = true := all_first Cx15 (fpM1023 11) 2 jx15c_0 (all_next Cx15 (fpM1023 11) 2 1 ex16 (all_next Cx15 (fpM1023 11) 3 1 ex17 (all_next Cx15 (fpM1023 11) 4 1 jx15c_3 (all_next Cx15 (fpM1023 11) 5 5 jx15c_4 (all_next Cx15 (fpM1023 11) 10 4 jx15c_5 (all_next Cx15 (fpM1023 11) 14 1 ex18 (all_next Cx15 (fpM1023 11) 15 3 jx15c_7 jx15c_8)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex15 : Hx15.all (fpM1023 12) = true := EPM1023 9 Hx15 (by decide +kernel) hx15
abbrev Hx19 : List (Bool × St) := ((Cx13.drop 2).take 1)
abbrev Cx19 : List (Bool × St) := Hx19.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_0 : (Cx19.take 10).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_1 : ((Cx19.drop 10).take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_2 : ((Cx19.drop 13).take 6).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_3 : ((Cx19.drop 19).take 7).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx19c_4 : (Cx19.drop 26).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx19 : Cx19.all (fpM1023 11) = true := all_first Cx19 (fpM1023 11) 10 jx19c_0 (all_next Cx19 (fpM1023 11) 10 3 jx19c_1 (all_next Cx19 (fpM1023 11) 13 6 jx19c_2 (all_next Cx19 (fpM1023 11) 19 7 jx19c_3 jx19c_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex19 : Hx19.all (fpM1023 12) = true := EPM1023 9 Hx19 (by decide +kernel) hx19
abbrev Hx20 : List (Bool × St) := ((Cx13.drop 3).take 1)
abbrev Cx20 : List (Bool × St) := Hx20.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx20c_0 : (Cx20.take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx20c_1 : ((Cx20.drop 3).take 2).all (fpM1023 11) = true := by decide +kernel
abbrev Hx21 : List (Bool × St) := ((Cx20.drop 5).take 1)
abbrev Cx21 : List (Bool × St) := Hx21.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx21 : Cx21.all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex21 : Hx21.all (fpM1023 11) = true := EPM1023 8 Hx21 (by decide +kernel) hx21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx20c_3 : ((Cx20.drop 6).take 2).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx20c_4 : ((Cx20.drop 8).take 2).all (fpM1023 11) = true := by decide +kernel
abbrev Hx22 : List (Bool × St) := ((Cx20.drop 10).take 1)
abbrev Cx22 : List (Bool × St) := Hx22.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx22 : Cx22.all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex22 : Hx22.all (fpM1023 11) = true := EPM1023 8 Hx22 (by decide +kernel) hx22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx20c_6 : ((Cx20.drop 11).take 1).all (fpM1023 11) = true := by decide +kernel
abbrev Hx23 : List (Bool × St) := ((Cx20.drop 12).take 1)
abbrev Cx23 : List (Bool × St) := Hx23.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx23 : Cx23.all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex23 : Hx23.all (fpM1023 11) = true := EPM1023 8 Hx23 (by decide +kernel) hx23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx20c_8 : (Cx20.drop 13).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx20 : Cx20.all (fpM1023 11) = true := all_first Cx20 (fpM1023 11) 3 jx20c_0 (all_next Cx20 (fpM1023 11) 3 2 jx20c_1 (all_next Cx20 (fpM1023 11) 5 1 ex21 (all_next Cx20 (fpM1023 11) 6 2 jx20c_3 (all_next Cx20 (fpM1023 11) 8 2 jx20c_4 (all_next Cx20 (fpM1023 11) 10 1 ex22 (all_next Cx20 (fpM1023 11) 11 1 jx20c_6 (all_next Cx20 (fpM1023 11) 12 1 ex23 jx20c_8)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex20 : Hx20.all (fpM1023 12) = true := EPM1023 9 Hx20 (by decide +kernel) hx20
abbrev Hx24 : List (Bool × St) := ((Cx13.drop 4).take 1)
abbrev Cx24 : List (Bool × St) := Hx24.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx24c_0 : (Cx24.take 16).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx24c_1 : (Cx24.drop 16).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx24 : Cx24.all (fpM1023 11) = true := all_first Cx24 (fpM1023 11) 16 jx24c_0 jx24c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex24 : Hx24.all (fpM1023 12) = true := EPM1023 9 Hx24 (by decide +kernel) hx24
abbrev Hx25 : List (Bool × St) := ((Cx13.drop 5).take 1)
abbrev Cx25 : List (Bool × St) := Hx25.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx25c_0 : (Cx25.take 9).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx25c_1 : ((Cx25.drop 9).take 5).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx25c_2 : ((Cx25.drop 14).take 7).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx25c_3 : (Cx25.drop 21).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx25 : Cx25.all (fpM1023 11) = true := all_first Cx25 (fpM1023 11) 9 jx25c_0 (all_next Cx25 (fpM1023 11) 9 5 jx25c_1 (all_next Cx25 (fpM1023 11) 14 7 jx25c_2 jx25c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex25 : Hx25.all (fpM1023 12) = true := EPM1023 9 Hx25 (by decide +kernel) hx25
abbrev Hx26 : List (Bool × St) := ((Cx13.drop 6).take 1)
abbrev Cx26 : List (Bool × St) := Hx26.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx26c_0 : (Cx26.take 10).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx26c_1 : ((Cx26.drop 10).take 11).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx26c_2 : (Cx26.drop 21).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx26 : Cx26.all (fpM1023 11) = true := all_first Cx26 (fpM1023 11) 10 jx26c_0 (all_next Cx26 (fpM1023 11) 10 11 jx26c_1 jx26c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex26 : Hx26.all (fpM1023 12) = true := EPM1023 9 Hx26 (by decide +kernel) hx26
abbrev Hx27 : List (Bool × St) := ((Cx13.drop 7).take 1)
abbrev Cx27 : List (Bool × St) := Hx27.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx27c_0 : (Cx27.take 10).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx27c_1 : ((Cx27.drop 10).take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx27c_2 : ((Cx27.drop 13).take 6).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx27c_3 : (Cx27.drop 19).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx27 : Cx27.all (fpM1023 11) = true := all_first Cx27 (fpM1023 11) 10 jx27c_0 (all_next Cx27 (fpM1023 11) 10 3 jx27c_1 (all_next Cx27 (fpM1023 11) 13 6 jx27c_2 jx27c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex27 : Hx27.all (fpM1023 12) = true := EPM1023 9 Hx27 (by decide +kernel) hx27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx13c_8 : ((Cx13.drop 8).take 1).all (fpM1023 12) = true := by decide +kernel
abbrev Hx28 : List (Bool × St) := ((Cx13.drop 9).take 1)
abbrev Cx28 : List (Bool × St) := Hx28.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx28c_0 : (Cx28.take 15).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx28c_1 : (Cx28.drop 15).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx28 : Cx28.all (fpM1023 11) = true := all_first Cx28 (fpM1023 11) 15 jx28c_0 jx28c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex28 : Hx28.all (fpM1023 12) = true := EPM1023 9 Hx28 (by decide +kernel) hx28
abbrev Hx29 : List (Bool × St) := ((Cx13.drop 10).take 1)
abbrev Cx29 : List (Bool × St) := Hx29.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx29 : Cx29.all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex29 : Hx29.all (fpM1023 12) = true := EPM1023 9 Hx29 (by decide +kernel) hx29
abbrev Hx30 : List (Bool × St) := ((Cx13.drop 11).take 1)
abbrev Cx30 : List (Bool × St) := Hx30.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx30c_0 : (Cx30.take 11).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx30c_1 : (Cx30.drop 11).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx30 : Cx30.all (fpM1023 11) = true := all_first Cx30 (fpM1023 11) 11 jx30c_0 jx30c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex30 : Hx30.all (fpM1023 12) = true := EPM1023 9 Hx30 (by decide +kernel) hx30
abbrev Hx31 : List (Bool × St) := ((Cx13.drop 12).take 1)
abbrev Cx31 : List (Bool × St) := Hx31.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx31c_0 : (Cx31.take 1).all (fpM1023 11) = true := by decide +kernel
abbrev Hx32 : List (Bool × St) := ((Cx31.drop 1).take 1)
abbrev Cx32 : List (Bool × St) := Hx32.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_0 : (Cx32.take 6).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx32c_1 : (Cx32.drop 6).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx32 : Cx32.all (fpM1023 10) = true := all_first Cx32 (fpM1023 10) 6 jx32c_0 jx32c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex32 : Hx32.all (fpM1023 11) = true := EPM1023 8 Hx32 (by decide +kernel) hx32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx31c_2 : ((Cx31.drop 2).take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx31c_3 : (Cx31.drop 5).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx31 : Cx31.all (fpM1023 11) = true := all_first Cx31 (fpM1023 11) 1 jx31c_0 (all_next Cx31 (fpM1023 11) 1 1 ex32 (all_next Cx31 (fpM1023 11) 2 3 jx31c_2 jx31c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex31 : Hx31.all (fpM1023 12) = true := EPM1023 9 Hx31 (by decide +kernel) hx31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx13c_13 : ((Cx13.drop 13).take 1).all (fpM1023 12) = true := by decide +kernel
abbrev Hx33 : List (Bool × St) := ((Cx13.drop 14).take 1)
abbrev Cx33 : List (Bool × St) := Hx33.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx33c_0 : (Cx33.take 9).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx33c_1 : ((Cx33.drop 9).take 6).all (fpM1023 11) = true := by decide +kernel
abbrev Hx34 : List (Bool × St) := ((Cx33.drop 15).take 1)
abbrev Cx34 : List (Bool × St) := Hx34.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx34 : Cx34.all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex34 : Hx34.all (fpM1023 11) = true := EPM1023 8 Hx34 (by decide +kernel) hx34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx33c_3 : (Cx33.drop 16).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx33 : Cx33.all (fpM1023 11) = true := all_first Cx33 (fpM1023 11) 9 jx33c_0 (all_next Cx33 (fpM1023 11) 9 6 jx33c_1 (all_next Cx33 (fpM1023 11) 15 1 ex34 jx33c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex33 : Hx33.all (fpM1023 12) = true := EPM1023 9 Hx33 (by decide +kernel) hx33
abbrev Hx35 : List (Bool × St) := ((Cx13.drop 15).take 1)
abbrev Cx35 : List (Bool × St) := Hx35.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx35 : Cx35.all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex35 : Hx35.all (fpM1023 12) = true := EPM1023 9 Hx35 (by decide +kernel) hx35
abbrev Hx36 : List (Bool × St) := ((Cx13.drop 16).take 1)
abbrev Cx36 : List (Bool × St) := Hx36.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx36c_0 : (Cx36.take 8).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx36c_1 : ((Cx36.drop 8).take 10).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx36c_2 : (Cx36.drop 18).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx36 : Cx36.all (fpM1023 11) = true := all_first Cx36 (fpM1023 11) 8 jx36c_0 (all_next Cx36 (fpM1023 11) 8 10 jx36c_1 jx36c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex36 : Hx36.all (fpM1023 12) = true := EPM1023 9 Hx36 (by decide +kernel) hx36
abbrev Hx37 : List (Bool × St) := ((Cx13.drop 17).take 1)
abbrev Cx37 : List (Bool × St) := Hx37.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_0 : (Cx37.take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_1 : ((Cx37.drop 3).take 7).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_2 : ((Cx37.drop 10).take 8).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_3 : ((Cx37.drop 18).take 7).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx37c_4 : (Cx37.drop 25).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx37 : Cx37.all (fpM1023 11) = true := all_first Cx37 (fpM1023 11) 3 jx37c_0 (all_next Cx37 (fpM1023 11) 3 7 jx37c_1 (all_next Cx37 (fpM1023 11) 10 8 jx37c_2 (all_next Cx37 (fpM1023 11) 18 7 jx37c_3 jx37c_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex37 : Hx37.all (fpM1023 12) = true := EPM1023 9 Hx37 (by decide +kernel) hx37
abbrev Hx38 : List (Bool × St) := ((Cx13.drop 18).take 1)
abbrev Cx38 : List (Bool × St) := Hx38.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx38c_0 : (Cx38.take 16).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx38c_1 : (Cx38.drop 16).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx38 : Cx38.all (fpM1023 11) = true := all_first Cx38 (fpM1023 11) 16 jx38c_0 jx38c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex38 : Hx38.all (fpM1023 12) = true := EPM1023 9 Hx38 (by decide +kernel) hx38
abbrev Hx39 : List (Bool × St) := ((Cx13.drop 19).take 1)
abbrev Cx39 : List (Bool × St) := Hx39.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx39c_0 : (Cx39.take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx39c_1 : ((Cx39.drop 3).take 8).all (fpM1023 11) = true := by decide +kernel
abbrev Hx40 : List (Bool × St) := ((Cx39.drop 11).take 1)
abbrev Cx40 : List (Bool × St) := Hx40.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx40c_0 : (Cx40.take 9).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx40c_1 : (Cx40.drop 9).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx40 : Cx40.all (fpM1023 10) = true := all_first Cx40 (fpM1023 10) 9 jx40c_0 jx40c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex40 : Hx40.all (fpM1023 11) = true := EPM1023 8 Hx40 (by decide +kernel) hx40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx39c_3 : (Cx39.drop 12).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx39 : Cx39.all (fpM1023 11) = true := all_first Cx39 (fpM1023 11) 3 jx39c_0 (all_next Cx39 (fpM1023 11) 3 8 jx39c_1 (all_next Cx39 (fpM1023 11) 11 1 ex40 jx39c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex39 : Hx39.all (fpM1023 12) = true := EPM1023 9 Hx39 (by decide +kernel) hx39
abbrev Hx41 : List (Bool × St) := ((Cx13.drop 20).take 1)
abbrev Cx41 : List (Bool × St) := Hx41.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx41c_0 : (Cx41.take 5).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx41c_1 : ((Cx41.drop 5).take 9).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx41c_2 : (Cx41.drop 14).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx41 : Cx41.all (fpM1023 11) = true := all_first Cx41 (fpM1023 11) 5 jx41c_0 (all_next Cx41 (fpM1023 11) 5 9 jx41c_1 jx41c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex41 : Hx41.all (fpM1023 12) = true := EPM1023 9 Hx41 (by decide +kernel) hx41
abbrev Hx42 : List (Bool × St) := ((Cx13.drop 21).take 1)
abbrev Cx42 : List (Bool × St) := Hx42.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx42c_0 : (Cx42.take 9).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx42c_1 : ((Cx42.drop 9).take 11).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx42c_2 : (Cx42.drop 20).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx42 : Cx42.all (fpM1023 11) = true := all_first Cx42 (fpM1023 11) 9 jx42c_0 (all_next Cx42 (fpM1023 11) 9 11 jx42c_1 jx42c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex42 : Hx42.all (fpM1023 12) = true := EPM1023 9 Hx42 (by decide +kernel) hx42
abbrev Hx43 : List (Bool × St) := ((Cx13.drop 22).take 1)
abbrev Cx43 : List (Bool × St) := Hx43.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx43c_0 : (Cx43.take 18).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx43c_1 : (Cx43.drop 18).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx43 : Cx43.all (fpM1023 11) = true := all_first Cx43 (fpM1023 11) 18 jx43c_0 jx43c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex43 : Hx43.all (fpM1023 12) = true := EPM1023 9 Hx43 (by decide +kernel) hx43
abbrev Hx44 : List (Bool × St) := ((Cx13.drop 23).take 1)
abbrev Cx44 : List (Bool × St) := Hx44.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx44 : Cx44.all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex44 : Hx44.all (fpM1023 12) = true := EPM1023 9 Hx44 (by decide +kernel) hx44
abbrev Hx45 : List (Bool × St) := ((Cx13.drop 24).take 1)
abbrev Cx45 : List (Bool × St) := Hx45.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx45 : Cx45.all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex45 : Hx45.all (fpM1023 12) = true := EPM1023 9 Hx45 (by decide +kernel) hx45
abbrev Hx46 : List (Bool × St) := ((Cx13.drop 25).take 1)
abbrev Cx46 : List (Bool × St) := Hx46.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx46c_0 : (Cx46.take 4).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx46c_1 : ((Cx46.drop 4).take 11).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx46c_2 : ((Cx46.drop 15).take 9).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx46c_3 : (Cx46.drop 24).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx46 : Cx46.all (fpM1023 11) = true := all_first Cx46 (fpM1023 11) 4 jx46c_0 (all_next Cx46 (fpM1023 11) 4 11 jx46c_1 (all_next Cx46 (fpM1023 11) 15 9 jx46c_2 jx46c_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex46 : Hx46.all (fpM1023 12) = true := EPM1023 9 Hx46 (by decide +kernel) hx46
abbrev Hx47 : List (Bool × St) := ((Cx13.drop 26).take 1)
abbrev Cx47 : List (Bool × St) := Hx47.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx47c_0 : (Cx47.take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx47c_1 : ((Cx47.drop 3).take 10).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx47c_2 : ((Cx47.drop 13).take 5).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx47c_3 : ((Cx47.drop 18).take 1).all (fpM1023 11) = true := by decide +kernel
abbrev Hx48 : List (Bool × St) := ((Cx47.drop 19).take 1)
abbrev Cx48 : List (Bool × St) := Hx48.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx48c_0 : (Cx48.take 8).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx48c_1 : (Cx48.drop 8).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx48 : Cx48.all (fpM1023 10) = true := all_first Cx48 (fpM1023 10) 8 jx48c_0 jx48c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex48 : Hx48.all (fpM1023 11) = true := EPM1023 8 Hx48 (by decide +kernel) hx48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx47c_5 : (Cx47.drop 20).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx47 : Cx47.all (fpM1023 11) = true := all_first Cx47 (fpM1023 11) 3 jx47c_0 (all_next Cx47 (fpM1023 11) 3 10 jx47c_1 (all_next Cx47 (fpM1023 11) 13 5 jx47c_2 (all_next Cx47 (fpM1023 11) 18 1 jx47c_3 (all_next Cx47 (fpM1023 11) 19 1 ex48 jx47c_5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex47 : Hx47.all (fpM1023 12) = true := EPM1023 9 Hx47 (by decide +kernel) hx47
abbrev Hx49 : List (Bool × St) := ((Cx13.drop 27).take 1)
abbrev Cx49 : List (Bool × St) := Hx49.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx49c_0 : (Cx49.take 8).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx49c_1 : (Cx49.drop 8).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx49 : Cx49.all (fpM1023 11) = true := all_first Cx49 (fpM1023 11) 8 jx49c_0 jx49c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex49 : Hx49.all (fpM1023 12) = true := EPM1023 9 Hx49 (by decide +kernel) hx49
abbrev Hx50 : List (Bool × St) := ((Cx13.drop 28).take 1)
abbrev Cx50 : List (Bool × St) := Hx50.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx50c_0 : (Cx50.take 2).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx50c_1 : ((Cx50.drop 2).take 3).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx50c_2 : ((Cx50.drop 5).take 3).all (fpM1023 11) = true := by decide +kernel
abbrev Hx51 : List (Bool × St) := ((Cx50.drop 8).take 1)
abbrev Cx51 : List (Bool × St) := Hx51.flatMap (KM1023 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx51c_0 : (Cx51.take 12).all (fpM1023 10) = true := by decide +kernel
abbrev Hx52 : List (Bool × St) := ((Cx51.drop 12).take 1)
abbrev Cx52 : List (Bool × St) := Hx52.flatMap (KM1023 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx52c_0 : (Cx52.take 20).all (fpM1023 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx52c_1 : (Cx52.drop 20).all (fpM1023 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx52 : Cx52.all (fpM1023 9) = true := all_first Cx52 (fpM1023 9) 20 jx52c_0 jx52c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex52 : Hx52.all (fpM1023 10) = true := EPM1023 7 Hx52 (by decide +kernel) hx52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx51c_2 : (Cx51.drop 13).all (fpM1023 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx51 : Cx51.all (fpM1023 10) = true := all_first Cx51 (fpM1023 10) 12 jx51c_0 (all_next Cx51 (fpM1023 10) 12 1 ex52 jx51c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex51 : Hx51.all (fpM1023 11) = true := EPM1023 8 Hx51 (by decide +kernel) hx51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx50c_4 : (Cx50.drop 9).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx50 : Cx50.all (fpM1023 11) = true := all_first Cx50 (fpM1023 11) 2 jx50c_0 (all_next Cx50 (fpM1023 11) 2 3 jx50c_1 (all_next Cx50 (fpM1023 11) 5 3 jx50c_2 (all_next Cx50 (fpM1023 11) 8 1 ex51 jx50c_4)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex50 : Hx50.all (fpM1023 12) = true := EPM1023 9 Hx50 (by decide +kernel) hx50
abbrev Hx53 : List (Bool × St) := ((Cx13.drop 29).take 1)
abbrev Cx53 : List (Bool × St) := Hx53.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx53 : Cx53.all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex53 : Hx53.all (fpM1023 12) = true := EPM1023 9 Hx53 (by decide +kernel) hx53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx13c_30 : ((Cx13.drop 30).take 3).all (fpM1023 12) = true := by decide +kernel
abbrev Hx54 : List (Bool × St) := ((Cx13.drop 33).take 1)
abbrev Cx54 : List (Bool × St) := Hx54.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx54c_0 : (Cx54.take 8).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx54c_1 : ((Cx54.drop 8).take 15).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx54c_2 : (Cx54.drop 23).all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx54 : Cx54.all (fpM1023 11) = true := all_first Cx54 (fpM1023 11) 8 jx54c_0 (all_next Cx54 (fpM1023 11) 8 15 jx54c_1 jx54c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex54 : Hx54.all (fpM1023 12) = true := EPM1023 9 Hx54 (by decide +kernel) hx54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx13c_32 : ((Cx13.drop 34).take 1).all (fpM1023 12) = true := by decide +kernel
abbrev Hx55 : List (Bool × St) := ((Cx13.drop 35).take 1)
abbrev Cx55 : List (Bool × St) := Hx55.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx55 : Cx55.all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex55 : Hx55.all (fpM1023 12) = true := EPM1023 9 Hx55 (by decide +kernel) hx55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx13c_34 : ((Cx13.drop 36).take 1).all (fpM1023 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx13c_35 : ((Cx13.drop 37).take 1).all (fpM1023 12) = true := by decide +kernel
abbrev Hx56 : List (Bool × St) := ((Cx13.drop 38).take 1)
abbrev Cx56 : List (Bool × St) := Hx56.flatMap (KM1023 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx56 : Cx56.all (fpM1023 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex56 : Hx56.all (fpM1023 12) = true := EPM1023 9 Hx56 (by decide +kernel) hx56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx13c_37 : (Cx13.drop 39).all (fpM1023 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx13 : Cx13.all (fpM1023 12) = true := all_first Cx13 (fpM1023 12) 1 ex14 (all_next Cx13 (fpM1023 12) 1 1 ex15 (all_next Cx13 (fpM1023 12) 2 1 ex19 (all_next Cx13 (fpM1023 12) 3 1 ex20 (all_next Cx13 (fpM1023 12) 4 1 ex24 (all_next Cx13 (fpM1023 12) 5 1 ex25 (all_next Cx13 (fpM1023 12) 6 1 ex26 (all_next Cx13 (fpM1023 12) 7 1 ex27 (all_next Cx13 (fpM1023 12) 8 1 jx13c_8 (all_next Cx13 (fpM1023 12) 9 1 ex28 (all_next Cx13 (fpM1023 12) 10 1 ex29 (all_next Cx13 (fpM1023 12) 11 1 ex30 (all_next Cx13 (fpM1023 12) 12 1 ex31 (all_next Cx13 (fpM1023 12) 13 1 jx13c_13 (all_next Cx13 (fpM1023 12) 14 1 ex33 (all_next Cx13 (fpM1023 12) 15 1 ex35 (all_next Cx13 (fpM1023 12) 16 1 ex36 (all_next Cx13 (fpM1023 12) 17 1 ex37 (all_next Cx13 (fpM1023 12) 18 1 ex38 (all_next Cx13 (fpM1023 12) 19 1 ex39 (all_next Cx13 (fpM1023 12) 20 1 ex41 (all_next Cx13 (fpM1023 12) 21 1 ex42 (all_next Cx13 (fpM1023 12) 22 1 ex43 (all_next Cx13 (fpM1023 12) 23 1 ex44 (all_next Cx13 (fpM1023 12) 24 1 ex45 (all_next Cx13 (fpM1023 12) 25 1 ex46 (all_next Cx13 (fpM1023 12) 26 1 ex47 (all_next Cx13 (fpM1023 12) 27 1 ex49 (all_next Cx13 (fpM1023 12) 28 1 ex50 (all_next Cx13 (fpM1023 12) 29 1 ex53 (all_next Cx13 (fpM1023 12) 30 3 jx13c_30 (all_next Cx13 (fpM1023 12) 33 1 ex54 (all_next Cx13 (fpM1023 12) 34 1 jx13c_32 (all_next Cx13 (fpM1023 12) 35 1 ex55 (all_next Cx13 (fpM1023 12) 36 1 jx13c_34 (all_next Cx13 (fpM1023 12) 37 1 jx13c_35 (all_next Cx13 (fpM1023 12) 38 1 ex56 jx13c_37))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex13 : Hx13.all (fM1023 13) = true := ESM1023 10 Hx13 (by decide +kernel) hx13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM1023 : rM1023.all (fM1023 13) = true := ex13
lemma tM1023 : RF 1023 := pG cM1023 (bc s79_1023 (bc s86_1023 (bc s94_1023 (bc s106_1023 (bc s130_1023 (bc s160_1023 (bc s190_1023 (bc s226_1023 (bc s263_1023 (bc s289_1023 (bc s315_1023 (bc s359_1023 (bc s328_1023 (bc s298_1023 (bc s363_1023 ball_nil))))))))))))))) oM1023
lemma s288_2015 : SR 49073544045 2015 10 := mS s288 (by decide +kernel)
lemma tM2015 : RF 2015 := pSK s288_2015 (by decide +kernel)
lemma s288_2031 : SR 49073544045 2031 10 := mS s288 (by decide +kernel)
lemma tM2031 : RF 2031 := pSK s288_2031 (by decide +kernel)
lemma s367_2039 : SR 630610240 2039 8 := mS s367 (by decide +kernel)
lemma tM2039 : RF 2039 := pSK s367_2039 (by decide +kernel)
lemma s48_2043 : SR 49404370990 2043 9 := mS s48 (by decide +kernel)
lemma tM2043 : RF 2043 := pSK s48_2043 (by decide +kernel)
lemma s288_2045 : SR 49073544045 2045 10 := mS s288 (by decide +kernel)
lemma tM2045 : RF 2045 := pSK s288_2045 (by decide +kernel)
lemma s288_2046 : SR 49073544045 2046 10 := mS s288 (by decide +kernel)
lemma tM2046 : RF 2046 := pSK s288_2046 (by decide +kernel)
lemma tM2047 : RF 2047 := pSK s289 (by decide +kernel)
lemma s369_3039 : SR 22900987200 3039 8 := mS s369 (by decide +kernel)
lemma tM3039 : RF 3039 := pSK s369_3039 (by decide +kernel)
lemma s376_3055 : SR 392000983 3055 10 := mS s376 (by decide +kernel)
lemma tM3055 : RF 3055 := pSK s376_3055 (by decide +kernel)
lemma s378_3063 : SR 357913920 3063 8 := mS s378 (by decide +kernel)
lemma tM3063 : RF 3063 := pSK s378_3063 (by decide +kernel)
lemma s376_3067 : SR 392000983 3067 10 := mS s376 (by decide +kernel)
lemma tM3067 : RF 3067 := pSK s376_3067 (by decide +kernel)
lemma s376_3069 : SR 392000983 3069 10 := mS s376 (by decide +kernel)
lemma tM3069 : RF 3069 := pSK s376_3069 (by decide +kernel)
lemma s380_3070 : SR 352408917 3070 8 := mS s380 (by decide +kernel)
lemma tM3070 : RF 3070 := pSK s380_3070 (by decide +kernel)
lemma tM3071 : RF 3071 := pSK s381 (by decide +kernel)
lemma s390_3551 : SR 48330365760 3551 9 := mS s390 (by decide +kernel)
lemma tM3551 : RF 3551 := pSK s390_3551 (by decide +kernel)
lemma s397_3567 : SR 16361717775 3567 9 := mS s397 (by decide +kernel)
lemma tM3567 : RF 3567 := pSK s397_3567 (by decide +kernel)
lemma s390_3575 : SR 48330365760 3575 9 := mS s390 (by decide +kernel)
lemma tM3575 : RF 3575 := pSK s390_3575 (by decide +kernel)
lemma s48_3579 : SR 49404370990 3579 9 := mS s48 (by decide +kernel)
lemma tM3579 : RF 3579 := pSK s48_3579 (by decide +kernel)
lemma s405_3581 : SR 16110060495 3581 9 := mS s405 (by decide +kernel)
lemma tM3581 : RF 3581 := pSK s405_3581 (by decide +kernel)
lemma s414_3582 : SR 128991 3582 9 := mS s414 (by decide +kernel)
lemma tM3582 : RF 3582 := pSK s414_3582 (by decide +kernel)
lemma tM3583 : RF 3583 := pSK s415 (by decide +kernel)
lemma s369_3807 : SR 22900987200 3807 8 := mS s369 (by decide +kernel)
lemma tM3807 : RF 3807 := pSK s369_3807 (by decide +kernel)
lemma s397_3823 : SR 16361717775 3823 9 := mS s397 (by decide +kernel)
lemma tM3823 : RF 3823 := pSK s397_3823 (by decide +kernel)
lemma s378_3831 : SR 357913920 3831 8 := mS s378 (by decide +kernel)
lemma tM3831 : RF 3831 := pSK s378_3831 (by decide +kernel)
lemma s48_3835 : SR 49404370990 3835 9 := mS s48 (by decide +kernel)
lemma tM3835 : RF 3835 := pSK s48_3835 (by decide +kernel)
lemma s405_3837 : SR 16110060495 3837 9 := mS s405 (by decide +kernel)
lemma tM3837 : RF 3837 := pSK s405_3837 (by decide +kernel)
lemma s380_3838 : SR 352408917 3838 8 := mS s380 (by decide +kernel)
lemma tM3838 : RF 3838 := pSK s380_3838 (by decide +kernel)
lemma tM3839 : RF 3839 := pSK s419 (by decide +kernel)
lemma s428_3935 : SR 41886316992 3935 9 := mS s428 (by decide +kernel)
lemma tM3935 : RF 3935 := pSK s428_3935 (by decide +kernel)
lemma s397_3951 : SR 16361717775 3951 9 := mS s397 (by decide +kernel)
lemma tM3951 : RF 3951 := pSK s397_3951 (by decide +kernel)
lemma s428_3959 : SR 41886316992 3959 9 := mS s428 (by decide +kernel)
lemma tM3959 : RF 3959 := pSK s428_3959 (by decide +kernel)
lemma s428_3963 : SR 41886316992 3963 9 := mS s428 (by decide +kernel)
lemma tM3963 : RF 3963 := pSK s428_3963 (by decide +kernel)
lemma s428_3965 : SR 41886316992 3965 9 := mS s428 (by decide +kernel)
lemma tM3965 : RF 3965 := pSK s428_3965 (by decide +kernel)
lemma s407_3966 : SR 95703 3966 8 := mS s407 (by decide +kernel)
lemma tM3966 : RF 3966 := pSK s407_3966 (by decide +kernel)
lemma tM3967 : RF 3967 := pSK s429 (by decide +kernel)
lemma s436_3999 : SR 66537905984 3999 11 := mS s436 (by decide +kernel)
lemma tM3999 : RF 3999 := pSK s436_3999 (by decide +kernel)
lemma s436_4015 : SR 66537905984 4015 11 := mS s436 (by decide +kernel)
lemma tM4015 : RF 4015 := pSK s436_4015 (by decide +kernel)
lemma s436_4023 : SR 66537905984 4023 11 := mS s436 (by decide +kernel)
lemma tM4023 : RF 4023 := pSK s436_4023 (by decide +kernel)
lemma s436_4027 : SR 66537905984 4027 11 := mS s436 (by decide +kernel)
lemma tM4027 : RF 4027 := pSK s436_4027 (by decide +kernel)
lemma s436_4029 : SR 66537905984 4029 11 := mS s436 (by decide +kernel)
lemma tM4029 : RF 4029 := pSK s436_4029 (by decide +kernel)
lemma s380_4030 : SR 352408917 4030 8 := mS s380 (by decide +kernel)
lemma tM4030 : RF 4030 := pSK s380_4030 (by decide +kernel)
lemma tM4031 : RF 4031 := pSK s436 (by decide +kernel)
lemma tM4063 : RF 4063 := pSK s369 (by decide +kernel)
lemma tM4079 : RF 4079 := pSK s397 (by decide +kernel)
lemma tM4087 : RF 4087 := pSK s378 (by decide +kernel)
lemma tM4091 : RF 4091 := pSK s48 (by decide +kernel)
lemma tM4093 : RF 4093 := pSK s405 (by decide +kernel)
lemma tM4094 : RF 4094 := pSK s380 (by decide +kernel)
abbrev LM4095 := [(528349151,11),(801045487,11),(51266718703,11),(51266908207,11),(33806219231,11),(51254590447,11),(50478382063,11),(33814345664,11),(51266911168,11),(66537905984,11),(66521915261,11),(937393655,11),(59993193920,11),(46903769835,10),(67612438462,10),(32220243870,10),(32723437470,10),(16361779215,10)]
lemma cM4095 : cS 68719476735 5288731340 63430745395 M0 0x820820820820820820820820820 0x8e38e38e28a28a28a28a28a28a2 13 LM4095 = true := by decide +kernel
abbrev IM4095 := mI 68719476735 5288731340 LM4095 (inpA 4095)
abbrev fM4095 (k : ℕ) (s : St) := !nopt1F 68719476735 5288731340 63430745395 M0 0x820820820820820820820820820 k true s.ls s.pz s.ws
abbrev fpM4095 (k : ℕ) (p : Bool × St) := !nopt1F 68719476735 5288731340 63430745395 M0 0x820820820820820820820820820 k p.1 p.2.ls p.2.pz p.2.ws
abbrev rM4095 : List St := gR M0 0x820820820820820820820820820 0x8e38e38e28a28a28a28a28a28a2 13 (inpA 4095) 68719476735 IM4095
abbrev KM4095 (k : ℕ) := kids1St 68719476735 M0 0x820820820820820820820820820 k
abbrev ESM4095 := nopt1F_step_expand 68719476735 5288731340 63430745395 M0 0x820820820820820820820820820
abbrev EPM4095 := nopt1F_step_expandP 68719476735 5288731340 63430745395 M0 0x820820820820820820820820820
abbrev Hx57 : List St := rM4095
abbrev Cx57 : List (Bool × St) := Hx57.flatMap (fun s => KM4095 12 (true, s))
abbrev Hx58 : List (Bool × St) := ((Cx57.drop 0).take 1)
abbrev Cx58 : List (Bool × St) := Hx58.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx58c_0 : (Cx58.take 14).all (fpM4095 11) = true := by decide +kernel
abbrev Hx59 : List (Bool × St) := ((Cx58.drop 14).take 1)
abbrev Cx59 : List (Bool × St) := Hx59.flatMap (KM4095 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx59 : Cx59.all (fpM4095 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex59 : Hx59.all (fpM4095 11) = true := EPM4095 8 Hx59 (by decide +kernel) hx59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx58c_2 : (Cx58.drop 15).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx58 : Cx58.all (fpM4095 11) = true := all_first Cx58 (fpM4095 11) 14 jx58c_0 (all_next Cx58 (fpM4095 11) 14 1 ex59 jx58c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex58 : Hx58.all (fpM4095 12) = true := EPM4095 9 Hx58 (by decide +kernel) hx58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_1 : ((Cx57.drop 1).take 5).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_2 : ((Cx57.drop 6).take 1).all (fpM4095 12) = true := by decide +kernel
abbrev Hx60 : List (Bool × St) := ((Cx57.drop 7).take 1)
abbrev Cx60 : List (Bool × St) := Hx60.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx60c_0 : (Cx60.take 15).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx60c_1 : (Cx60.drop 15).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx60 : Cx60.all (fpM4095 11) = true := all_first Cx60 (fpM4095 11) 15 jx60c_0 jx60c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex60 : Hx60.all (fpM4095 12) = true := EPM4095 9 Hx60 (by decide +kernel) hx60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_4 : ((Cx57.drop 8).take 7).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_5 : ((Cx57.drop 15).take 2).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_6 : ((Cx57.drop 17).take 4).all (fpM4095 12) = true := by decide +kernel
abbrev Hx61 : List (Bool × St) := ((Cx57.drop 21).take 1)
abbrev Cx61 : List (Bool × St) := Hx61.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx61c_0 : (Cx61.take 13).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx61c_1 : (Cx61.drop 13).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx61 : Cx61.all (fpM4095 11) = true := all_first Cx61 (fpM4095 11) 13 jx61c_0 jx61c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex61 : Hx61.all (fpM4095 12) = true := EPM4095 9 Hx61 (by decide +kernel) hx61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_8 : ((Cx57.drop 22).take 8).all (fpM4095 12) = true := by decide +kernel
abbrev Hx62 : List (Bool × St) := ((Cx57.drop 30).take 1)
abbrev Cx62 : List (Bool × St) := Hx62.flatMap (KM4095 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx62c_0 : (Cx62.take 1).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx62c_1 : ((Cx62.drop 1).take 6).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx62c_2 : (Cx62.drop 7).all (fpM4095 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx62 : Cx62.all (fpM4095 11) = true := all_first Cx62 (fpM4095 11) 1 jx62c_0 (all_next Cx62 (fpM4095 11) 1 6 jx62c_1 jx62c_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex62 : Hx62.all (fpM4095 12) = true := EPM4095 9 Hx62 (by decide +kernel) hx62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_10 : ((Cx57.drop 31).take 9).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx57c_11 : (Cx57.drop 40).all (fpM4095 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx57 : Cx57.all (fpM4095 12) = true := all_first Cx57 (fpM4095 12) 1 ex58 (all_next Cx57 (fpM4095 12) 1 5 jx57c_1 (all_next Cx57 (fpM4095 12) 6 1 jx57c_2 (all_next Cx57 (fpM4095 12) 7 1 ex60 (all_next Cx57 (fpM4095 12) 8 7 jx57c_4 (all_next Cx57 (fpM4095 12) 15 2 jx57c_5 (all_next Cx57 (fpM4095 12) 17 4 jx57c_6 (all_next Cx57 (fpM4095 12) 21 1 ex61 (all_next Cx57 (fpM4095 12) 22 8 jx57c_8 (all_next Cx57 (fpM4095 12) 30 1 ex62 (all_next Cx57 (fpM4095 12) 31 9 jx57c_10 jx57c_11))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex57 : Hx57.all (fM4095 13) = true := ESM4095 10 Hx57 (by decide +kernel) hx57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM4095 : rM4095.all (fM4095 13) = true := ex57
lemma tM4095 : RF 4095 := pG cM4095 (bc s451 (bc s459 (bc s460 (bc s472 (bc s483 (bc s484 (bc s485 (bc s502 (bc s507 (bc s226 (bc s509 (bc s263 (bc s513 (bc s130 (bc s160 (bc s514 (bc s328 (bc s516 ball_nil)))))))))))))))))) oM4095
abbrev allMasks : List ℕ := [991,1007,1015,1019,1021,1022,1023,2015,2031,2039,2043,2045,2046,2047,3039,3055,3063,3067,3069,3070,3071,3551,3567,3575,3579,3581,3582,3583,3807,3823,3831,3835,3837,3838,3839,3935,3951,3959,3963,3965,3966,3967,3999,4015,4023,4027,4029,4030,4031,4063,4079,4087,4091,4093,4094,4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : (gR M0 0 0 13 [] 68719476735 (mI 68719476735 5288731340 Lnil INP_ALL)).all (fun s => allMasks.any (fun m => s.ws.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := fullRefuteG hFullChk fullInputProper rootsCovered (bc (P := RF) tM991 (bc (P := RF) tM1007 (bc (P := RF) tM1015 (bc (P := RF) tM1019 (bc (P := RF) tM1021 (bc (P := RF) tM1022 (bc (P := RF) tM1023 (bc (P := RF) tM2015 (bc (P := RF) tM2031 (bc (P := RF) tM2039 (bc (P := RF) tM2043 (bc (P := RF) tM2045 (bc (P := RF) tM2046 (bc (P := RF) tM2047 (bc (P := RF) tM3039 (bc (P := RF) tM3055 (bc (P := RF) tM3063 (bc (P := RF) tM3067 (bc (P := RF) tM3069 (bc (P := RF) tM3070 (bc (P := RF) tM3071 (bc (P := RF) tM3551 (bc (P := RF) tM3567 (bc (P := RF) tM3575 (bc (P := RF) tM3579 (bc (P := RF) tM3581 (bc (P := RF) tM3582 (bc (P := RF) tM3583 (bc (P := RF) tM3807 (bc (P := RF) tM3823 (bc (P := RF) tM3831 (bc (P := RF) tM3835 (bc (P := RF) tM3837 (bc (P := RF) tM3838 (bc (P := RF) tM3839 (bc (P := RF) tM3935 (bc (P := RF) tM3951 (bc (P := RF) tM3959 (bc (P := RF) tM3963 (bc (P := RF) tM3965 (bc (P := RF) tM3966 (bc (P := RF) tM3967 (bc (P := RF) tM3999 (bc (P := RF) tM4015 (bc (P := RF) tM4023 (bc (P := RF) tM4027 (bc (P := RF) tM4029 (bc (P := RF) tM4030 (bc (P := RF) tM4031 (bc (P := RF) tM4063 (bc (P := RF) tM4079 (bc (P := RF) tM4087 (bc (P := RF) tM4091 (bc (P := RF) tM4093 (bc (P := RF) tM4094 (bc (P := RF) tM4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g)
    (hN : PEqualNP.NotBracket.notCount C ≤ 1) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (5288731340 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := buildN_mono (nu2 := 1) (to_buildNM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs (by rw [notCountL_eq_notCount]; exact hN)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_124774__k14_aux

namespace PEqualNP.Outside.V_meta_124774__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit := ⟨[⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [4, 9]⟩,
    ⟨GateOp.or, [12, 5]⟩,
    ⟨GateOp.or, [14, 3]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [8, 1]⟩,
    ⟨GateOp.or, [13, 16]⟩,
    ⟨GateOp.or, [14, 8]⟩,
    ⟨GateOp.and, [15, 17]⟩,
    ⟨GateOp.not, [19]⟩,
    ⟨GateOp.and, [12, 13]⟩,
    ⟨GateOp.and, [18, 21]⟩,
    ⟨GateOp.or, [20, 23]⟩,
    ⟨GateOp.or, [22, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
lemma oneNot : PEqualNP.NotBracket.notCount wit ≤ 1 := by decide
end PEqualNP.Outside.V_meta_124774__k14.Wit

open PEqualNP.Outside.V_meta_124774__k14.Wit in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124774__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5288731340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5288731340 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, oneNot, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hn hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124774__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) hn (by omega) hr
