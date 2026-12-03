import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_125333__k14_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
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
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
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
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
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

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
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
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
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

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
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
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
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
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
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
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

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

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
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

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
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

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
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
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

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

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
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

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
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
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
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
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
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

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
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
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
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
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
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
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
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
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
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
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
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
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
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
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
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
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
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

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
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

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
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
    LaneInv avM_fn lanes k pz' cws ∧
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
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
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
      refine ⟨u, av, hr_av, ?_, ?_⟩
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
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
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
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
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
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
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
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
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
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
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
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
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
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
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
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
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
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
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
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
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
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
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
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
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
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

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
def TARGET_FULL : ℕ := 6594475654

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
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
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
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

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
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
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (6594475654 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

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
  fun hb => h' (build_subset hb (avMA_mono h))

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
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K)) &&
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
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
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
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
  Nat.ble K 18 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (13 + K))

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
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

theorem coverByRoots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ∀ l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K → ¬ livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 13 + K := by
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
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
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
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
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
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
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

theorem boolAndL {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
theorem boolAndR {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2
theorem boolAnd40 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : a = true := boolAndL (boolAndL h)
theorem boolAnd41 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : b = true := boolAndR (boolAndL h)
theorem boolAnd42 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : c = true := boolAndL (boolAndR h)
theorem boolAnd43 {a b c d : Bool} (h : ((a && b) && (c && d)) = true) : d = true := boolAndR (boolAndR h)

def avList (M : ℕ) (A : List ℕ) : List ℕ :=
  (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)

def checkTransportA (xs : List (ℕ × ℕ)) (M M' : ℕ) (A A' : List ℕ) : Bool :=
  Nat.beq (permGateWord xs M) M' &&
  Nat.beq (permGateWord xs (Nat.land TARGET_FULL M)) (Nat.land TARGET_FULL M') &&
  let L1 := (avList M A).map (permGateWord xs)
  let L2 := avList M' A'
  L1.all (fun x => L2.contains x) && L2.all (fun x => L1.contains x)

theorem mem_avList_iff_mem_avMA {M : ℕ} {A : List ℕ} {x : ℕ} :
    x ∈ avList M A ↔ x ∈ avMA M A := by
  simp only [avList, avMA, List.mem_filter, List.mem_map, Finset.mem_filter, List.mem_toFinset,
    Bool.and_eq_true, Bool.not_eq_true', land_eq]
  have hne : ∀ a b : ℕ, a.beq b = false ↔ a ≠ b := fun a b => by
    constructor
    · intro h he; subst he; simp at h
    · intro h; cases hb : a.beq b
      · rfl
      · exact absurd (Nat.beq_eq.mp hb) h
  simp only [hne]

theorem transportAFast (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hchk : checkTransportA xs M M' A A' = true)
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  unfold checkTransportA at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq, land_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨hM, hT⟩, h12, h21⟩ := hchk
  apply transportA xs hM hT ?_ h
  ext y
  simp only [Finset.mem_image, ← mem_avList_iff_mem_avMA]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h12 _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (h21 y hy)
    exact ⟨x, hx, rfl⟩

theorem sublist_eq_of_map_sub {l inpw : List W}
    (hsub : l.Sublist inpw) (hnd : (inpw.map W.tt).Nodup)
    (hcov : ∀ x ∈ inpw, x.tt ∈ l.map W.tt) : l = inpw := by
  have hle : inpw.length ≤ l.length := by
    have hcard : (inpw.map W.tt).toFinset.card ≤ (l.map W.tt).toFinset.card :=
      Finset.card_le_card (fun y hy => List.mem_toFinset.mpr (by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
        exact hcov x hx))
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    exact hcard.trans ((List.toFinset_card_le _).trans (by simp))
  exact List.Sublist.eq_of_length hsub (Nat.le_antisymm hsub.length_le hle)

theorem prove_rootFreeExact {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hOne : (let inpw := mkInpwA M target lanes A
             if okRoot m60 guard binit K inpw then
               !noptF M target ngoal m60 guard K 0 (Nat.sub binit (sumC inpw)) inpw
             else true) = true) :
    RootFree M A K A := by
  have hchkA := checkNodeA_mk (A := A) hchk
  apply prove_rootFree hchkA hL
  rw [List.all_eq_true]
  intro s hs
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hs
  rw [List.mem_filter, List.mem_sublists, Bool.and_eq_true] at hl
  obtain ⟨hsub, hreq, hok⟩ := hl
  have hnd : ((mkInpwA M target lanes A).map W.tt).Nodup := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchkA
    exact hchkA.1.1.1.2
  have hsubA : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ A.map (fun x => Nat.land x M) := by
    unfold checkNodeA at hchkA
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hchkA
    exact hchkA.2
  have hreq' : ∀ r ∈ A, Nat.land r M ∈ l.map W.tt := by
    simp only [reqIn, List.all_eq_true, List.contains_iff_mem] at hreq
    exact hreq
  have hcov : ∀ w ∈ mkInpwA M target lanes A, w.tt ∈ l.map W.tt := fun w hw => by
    obtain ⟨r, hr, heq⟩ := List.mem_map.mp (hsubA w hw)
    exact heq ▸ hreq' r hr
  have hleq : l = mkInpwA M target lanes A := sublist_eq_of_map_sub hsub hnd hcov
  subst hleq
  simpa [hok] using hOne

theorem noptF_step1 (cell target ngoal m60 guard k : ℕ) (st0 : St)
    (h1 : !isGoalW target st0.ws = true)
    (h2 : (kidsL cell m60 guard (k + 2) st0).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    !noptF cell target ngoal m60 guard (k + 3) st0.ls st0.pz st0.ws = true := by
  have h := expand_refute cell target ngoal m60 guard k [st0] (by simpa using h1) (by simpa using h2)
  simpa using h

theorem prove_rootFreeExactStep1 {M target ngoal m60 guard binit k : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit (k + 3) lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (h1 : !isGoalW target (mkInpwA M target lanes A) = true)
    (h2 : (kidsL M m60 guard (k + 2) ⟨0, Nat.sub binit (sumC (mkInpwA M target lanes A)), mkInpwA M target lanes A⟩).all
      (fun s => !noptF M target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    RootFree M A (k + 3) A := by
  apply prove_rootFreeExact hchk hL
  dsimp only
  split_ifs
  · exact noptF_step1 M target ngoal m60 guard k _ h1 h2
  · rfl

abbrev M0 : ℕ := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev mkR (m60 g b K : ℕ) (I : List W) : List St := (I.sublists.filter (okRoot m60 g b K)).map (fun l => ⟨0, Nat.sub b (sumC l), l⟩)
abbrev okE (g b : ℕ) (w : List W) : Bool := if okRoot M0 g b 13 w then !noptF 68719476735 6594475654 62125001081 M0 g 13 0 (Nat.sub b (sumC w)) w else true
abbrev RF (m : ℕ) : Prop := RootFree 68719476735 (inpA m) 13 (inpA m)
abbrev SR (M a k : ℕ) : Prop := SubRefuteFrom M (inpA a) k
abbrev tF := @transportAFast
abbrev mS := @subRefuteFrom_mono
abbrev pS := @prove_submatAS
abbrev pE := @prove_rootFreeExact
abbrev mI := mkInpwA
abbrev cS := checkNodeS
abbrev Lnil : List (ℕ × ℕ) := []
abbrev Is0 := mI 13962104832 4295266304 Lnil (inpA 4063)
abbrev fs0 (k : ℕ) (s : St) := !noptF 13962104832 4295266304 9666838528 0xfffff 0 k s.ls s.pz s.ws
abbrev rs0 := mkR 0xfffff 0 0 6 Is0
lemma cs0 : cS 13962104832 4295266304 9666838528 0xfffff 0 0 6 Lnil = true := by decide +kernel
lemma os0 : rs0.all (fs0 6) = true := by decide +kernel
lemma s0 : SR 13962104832 4063 6 := pS cs0 ball_nil os0
lemma s0_a844 : SR 13962104832 844 6 := mS (by decide +kernel) s0
lemma s7 : SR 13958697792 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(30,33),(19,21),(17,20),(16,19),(13,18),(12,15),(11,17),(10,16),(9,13),(8,11),(7,10),(6,7)] (by decide +kernel) s0_a844
lemma s15 : SR 14176748352 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(30,33),(25,27),(23,26),(22,27),(21,24),(20,26),(19,27),(18,27),(15,24),(14,26),(13,15),(12,27),(11,14),(10,13),(9,12),(8,11),(7,10),(6,7)] (by decide +kernel) s0_a844
lemma s28 : SR 40349356032 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(34,35),(33,35),(28,29),(27,29),(25,29),(24,29),(23,26),(22,24),(21,29),(20,26),(19,24),(18,24),(16,17),(15,17)] (by decide +kernel) s0_a844
lemma s29 : SR 47244823296 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(34,35),(33,35),(31,33),(30,33),(19,21),(18,20),(17,20),(16,19),(15,17),(13,18),(12,15),(11,16),(10,13),(9,12),(8,10)] (by decide +kernel) s0_a844
lemma s30 : SR 47983017984 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(34,35),(33,35),(31,33),(30,33),(28,29),(27,29),(25,27),(24,29),(23,26),(22,27),(21,29),(20,26),(19,27),(18,27),(16,17),(15,17),(13,15),(12,15)] (by decide +kernel) s0_a844
abbrev Is5 := mI 14176800768 4445999104 Lnil (inpA 4063)
abbrev fs5 (k : ℕ) (s : St) := !noptF 14176800768 4445999104 9730801664 0xfffff 0 k s.ls s.pz s.ws
abbrev rs5 := mkR 0xfffff 0 0 4 Is5
lemma cs5 : cS 14176800768 4445999104 9730801664 0xfffff 0 0 4 Lnil = true := by decide +kernel
lemma os5 : rs5.all (fs5 4) = true := by decide +kernel
lemma s5 : SR 14176800768 4063 4 := pS cs5 ball_nil os5
abbrev Ls31 := [(13958697792,7),(14176748352,7),(40349356032,7),(47244823296,7),(47983017984,7),(14176800768,5)]
abbrev Is31 := mI 49073544000 4446130688 Ls31 (inpA 4063)
abbrev fs31 (k : ℕ) (s : St) := !noptF 49073544000 4446130688 44627413312 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs31 := mkR 0x7fffffffffffffff 0x820820820 0x9228a28a2 9 Is31
lemma cs31 : cS 49073544000 4446130688 44627413312 0x7fffffffffffffff 0x820820820 0x9228a28a2 9 Ls31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os31 : rs31.all (fs31 9) = true := by decide +kernel
lemma s31 : SR 49073544000 4063 9 := pS cs31 (bc s7 (bc s15 (bc s28 (bc s29 (bc s30 (bc s5 ball_nil)))))) os31
lemma s31_a2902 : SR 49073544000 2902 9 := mS (by decide +kernel) s31
lemma s6 : SR 31632773120 4063 9 := tF (M' := 49073544000) (A' := (inpA 2902)) [(34,35),(30,33),(28,29),(24,27),(19,22),(18,21),(17,18),(16,18),(13,20),(12,15),(11,22),(10,21),(9,18),(8,20),(7,21),(6,21)] (by decide +kernel) s31_a2902
abbrev Is8 := mI 13962052416 4295229952 Lnil (inpA 4063)
abbrev fs8 (k : ℕ) (s : St) := !noptF 13962052416 4295229952 9666822464 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs8 := mkR 0x3ffff 0 0 5 Is8
lemma cs8 : cS 13962052416 4295229952 9666822464 0x3ffff 0 0 5 Lnil = true := by decide +kernel
lemma os8 : rs8.all (fs8 5) = true := by decide +kernel
lemma s8 : SR 13962052416 4063 5 := pS cs8 ball_nil os8
abbrev Ls9 := [(13958697792,7),(13962104832,7),(13962052416,6)]
abbrev Is9 := mI 13962105664 4295266816 Ls9 (inpA 4063)
abbrev fs9 (k : ℕ) (s : St) := !noptF 13962105664 4295266816 9666838848 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs9 := mkR 0x7ffffffff 0x20820 0x22861 8 Is9
lemma cs9 : cS 13962105664 4295266816 9666838848 0x7ffffffff 0x20820 0x22861 8 Ls9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os9 : rs9.all (fs9 8) = true := by decide +kernel
lemma s9 : SR 13962105664 4063 8 := pS cs9 (bc s7 (bc s0 (bc s8 ball_nil))) os9
lemma s9_a846 : SR 13962105664 846 8 := mS (by decide +kernel) s9
lemma s12 : SR 22554170688 4063 8 := tF (M' := 13962105664) (A' := (inpA 846)) [(33,34),(21,22),(15,16),(9,10)] (by decide +kernel) s9_a846
lemma s14 : SR 22900987200 4063 8 := tF (M' := 13962105664) (A' := (inpA 846)) [(33,34),(27,28),(25,28),(24,28),(23,26),(22,24),(21,28),(20,26),(19,24),(18,24),(15,16),(9,10)] (by decide +kernel) s9_a846
lemma s317 : SR 218104653 3839 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(31,33),(30,32),(29,32),(28,31),(27,30),(26,29),(25,28),(24,25),(21,27),(20,21),(19,21),(18,24),(17,20),(16,19),(14,18),(13,18),(12,27),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel) s0_a844
lemma s318 : SR 221511693 3839 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(31,33),(30,32),(29,32),(28,31),(27,30),(26,29),(25,28),(24,25),(20,24),(18,27),(15,18),(14,15),(13,15),(12,24),(11,14),(10,13),(9,12),(8,11),(7,10),(6,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s0_a844
lemma s8_a842 : SR 13962052416 842 5 := mS (by decide +kernel) s8
lemma s319 : SR 3408717 3839 5 := tF (M' := 13962052416) (A' := (inpA 842)) [(31,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(20,24),(19,24),(17,23),(16,22),(15,19),(14,17),(13,16),(12,15),(11,14),(10,13),(9,18),(8,10),(7,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel) s8_a842
abbrev Ls320 := [(218104653,7),(221511693,7),(3408717,6)]
abbrev Is320 := mI 221512525 151257604 Ls320 (inpA 3839)
abbrev fs320 (k : ℕ) (s : St) := !noptF 221512525 151257604 70254921 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs320 := mkR 0x7ffffffff 0x20820 0x22861 8 Is320
lemma cs320 : cS 221512525 151257604 70254921 0x7ffffffff 0x20820 0x22861 8 Ls320 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os320 : rs320.all (fs320 8) = true := by decide +kernel
lemma s320 : SR 221512525 3839 8 := pS cs320 (bc s317 (bc s318 (bc s319 ball_nil))) os320
lemma s320_a603 : SR 221512525 603 8 := mS (by decide +kernel) s320
lemma s17 : SR 31625054016 4063 8 := tF (M' := 221512525) (A' := (inpA 603)) [(33,34),(32,33),(31,32),(30,32),(29,34),(28,34),(26,33),(25,26),(23,30),(22,32),(21,28),(20,34),(19,26),(18,30),(17,32),(16,26),(15,32),(14,26),(13,32),(12,26),(11,32),(10,30),(9,24),(8,30),(7,26),(5,32),(4,8),(3,26),(2,32),(1,8),(0,8)] (by decide +kernel) s320_a603
lemma s4 : SR 30534647808 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(33,34),(31,33),(30,33),(27,28),(25,27),(24,28),(23,26),(22,27),(21,28),(20,26),(19,27),(18,27),(15,16),(13,15),(12,15)] (by decide +kernel) s0_a844
abbrev Is18 := mI 425985600 151258624 Lnil INP_ALL
abbrev fs18 (k : ℕ) (s : St) := !noptF 425985600 151258624 274726976 0xfffff 0 k s.ls s.pz s.ws
abbrev rs18 := mkR 0xfffff 0 0 5 Is18
lemma cs18 : cS 425985600 151258624 274726976 0xfffff 0 0 5 Lnil = true := by decide +kernel
lemma os18 : rs18.all (fs18 5) = true := by decide +kernel
lemma s18 : SubRefuteFrom 425985600 INP_ALL 5 := pS cs18 ball_nil os18
lemma s18_a1626 : SR 425985600 1626 5 := mS (by decide +kernel) s18
lemma s99 : SubRefuteFrom 11995710144 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(32,33),(31,33),(29,31),(28,33),(26,30),(25,33),(23,31),(22,30),(21,33),(20,31),(19,31),(18,31),(10,24),(9,27),(8,10),(7,8),(6,25)] (by decide +kernel) s18_a1626
abbrev Is19 := mI 27262977600 150996480 Lnil INP_ALL
abbrev fs19 (k : ℕ) (s : St) := !noptF 27262977600 150996480 27111981120 0xfffff 0 k s.ls s.pz s.ws
abbrev rs19 := mkR 0xfffff 0 0 4 Is19
lemma cs19 : cS 27262977600 150996480 27111981120 0xfffff 0 0 4 Lnil = true := by decide +kernel
lemma os19 : rs19.all (fs19 4) = true := by decide +kernel
lemma s19 : SubRefuteFrom 27262977600 INP_ALL 4 := pS cs19 ball_nil os19
lemma s19_a1650 : SR 27262977600 1650 4 := mS (by decide +kernel) s19
lemma s104 : SubRefuteFrom 45801802368 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(34,35),(31,33),(30,33),(29,33),(28,33),(25,27),(24,27),(11,31),(10,31),(9,25),(7,25),(6,25)] (by decide +kernel) s19_a1650
abbrev Is20 := mI 27269529600 151257088 Lnil INP_ALL
abbrev fs20 (k : ℕ) (s : St) := !noptF 27269529600 151257088 27118272512 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs20 := mkR 0x3ffff 0 0 3 Is20
lemma cs20 : cS 27269529600 151257088 27118272512 0x3ffff 0 0 3 Lnil = true := by decide +kernel
lemma os20 : rs20.all (fs20 3) = true := by decide +kernel
lemma s20 : SubRefuteFrom 27269529600 INP_ALL 3 := pS cs20 ball_nil os20
lemma s20_a1656 : SR 27269529600 1656 3 := mS (by decide +kernel) s20
lemma s105 : SubRefuteFrom 44711283264 INP_ALL 3 := tF (M' := 27269529600) (A' := (inpA 1656)) [(34,35),(30,33),(28,29),(24,27),(20,22),(19,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,10),(7,8),(6,7)] (by decide +kernel) s20_a1656
abbrev Ls106 := [(11995710144,6),(45801802368,5),(44711283264,4)]
abbrev Is106 := mI 46892321472 2298479232 Ls106 INP_ALL
abbrev fs106 (k : ℕ) (s : St) := !noptF 46892321472 2298479232 44593842240 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs106 := mkR 0x7ffffffff 0x20820 0x22860 6 Is106
lemma cs106 : cS 46892321472 2298479232 44593842240 0x7ffffffff 0x20820 0x22860 6 Ls106 = true := by decide +kernel
lemma os106 : rs106.all (fs106 6) = true := by decide +kernel
lemma s106 : SubRefuteFrom 46892321472 INP_ALL 6 := pS cs106 (bc s99 (bc s104 (bc s105 ball_nil))) os106
lemma s106_a2802 : SR 46892321472 2802 6 := mS (by decide +kernel) s106
lemma s21 : SubRefuteFrom 27269531200 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(31,33),(29,30),(28,31),(27,33),(26,29),(25,26),(24,33),(23,26),(22,25),(21,23),(18,33),(17,33),(16,33),(15,33),(14,33),(13,33),(12,33),(11,33),(10,27),(9,27),(8,9),(7,9),(6,21)] (by decide +kernel) s106_a2802
abbrev Ls22 := [(31632773120,10),(13962105664,9),(22554170688,9),(22900987200,9),(31625054016,9),(13958697792,7),(30534647808,7),(27269531200,7)]
abbrev Is22 := mI 31632774976 4446328320 Ls22 (inpA 4063)
abbrev fs22 (k : ℕ) (s : St) := !noptF 31632774976 4446328320 27186446656 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs22 := mkR 0x7ffffffffffffffffffffffff 0x820820820820 0x9249228a28a1 11 Is22
lemma cs22 : cS 31632774976 4446328320 27186446656 0x7ffffffffffffffffffffffff 0x820820820820 0x9249228a28a1 11 Ls22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os22 : rs22.all (fs22 11) = true := by decide +kernel
lemma s21_a4063 : SR 27269531200 4063 6 := mS (by decide +kernel) s21
lemma s22 : SR 31632774976 4063 11 := pS cs22 (bc s6 (bc s9 (bc s12 (bc s14 (bc s17 (bc s7 (bc s4 (bc s21_a4063 ball_nil)))))))) os22
lemma s23 : SR 14180156224 4063 8 := tF (M' := 13962105664) (A' := (inpA 846)) [(25,27),(24,27),(23,26),(22,24),(19,27),(17,26),(16,24),(15,27),(14,26),(13,24),(12,24)] (by decide +kernel) s9_a846
lemma s1 : SR 14180155392 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(25,27),(24,27),(23,26),(22,24),(19,27),(17,26),(16,24),(15,27),(14,26),(13,24),(12,24)] (by decide +kernel) s0_a844
lemma s16 : SR 30534534912 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(33,34),(31,33),(30,33),(27,28),(25,27),(24,28),(23,26),(22,27),(21,28),(20,26),(19,27),(18,27),(13,15),(11,14),(10,13),(9,12),(8,11)] (by decide +kernel) s0_a844
abbrev Ls24 := [(13962052416,6)]
abbrev Is24 := mI 48330181440 4295229952 Ls24 (inpA 4063)
abbrev fs24 (k : ℕ) (s : St) := !noptF 48330181440 4295229952 44034951488 0x7ffffff 0x20 k s.ls s.pz s.ws
abbrev rs24 := mkR 0x7ffffff 0x20 0x20 6 Is24
lemma cs24 : cS 48330181440 4295229952 44034951488 0x7ffffff 0x20 0x20 6 Ls24 = true := by decide +kernel
lemma os24 : rs24.all (fs24 6) = true := by decide +kernel
lemma s24 : SR 48330181440 4063 6 := pS cs24 (bc s8 ball_nil) os24
lemma s24_a2890 : SR 48330181440 2890 6 := mS (by decide +kernel) s24
lemma s25 : SR 56922213696 4063 6 := tF (M' := 48330181440) (A' := (inpA 2890)) [(33,34),(21,22),(9,10)] (by decide +kernel) s24_a2890
lemma s26 : SR 57797512512 4063 6 := tF (M' := 48330181440) (A' := (inpA 2890)) [(33,34),(27,29),(25,28),(24,26),(23,29),(22,24),(21,28),(20,26),(19,24),(18,24),(9,10)] (by decide +kernel) s24_a2890
abbrev Ls27 := [(14180156224,9),(31625054016,9),(14176748352,7),(14180155392,7),(30534534912,7),(48330181440,7),(56922213696,7),(57797512512,7)]
abbrev Is27 := mI 66537656128 4446225920 Ls27 (inpA 4063)
abbrev fs27 (k : ℕ) (s : St) := !noptF 66537656128 4446225920 62091430208 0xfffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs27 := mkR 0xfffffffffffffffffffff 0x820820820820 0x8e38e38e3861 10 Is27
lemma cs27 : cS 66537656128 4446225920 62091430208 0xfffffffffffffffffffff 0x820820820820 0x8e38e38e3861 10 Ls27 = true := by decide +kernel
abbrev Hx1 : List St := (rs27.drop 0)
abbrev Cx1 : List St := (Hx1.flatMap (kidsL 66537656128 0xfffffffffffffffffffff 0x820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_0 : (Cx1.take 11).all (fs27 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx1c_1 : (Cx1.drop 11).all (fs27 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx1 : Cx1.all (fs27 9) = true := all_first Cx1 (fs27 9) 11 jx1c_0 jx1c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx1 : Hx1.all (fun s => !isGoalW 4446225920 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex1 : Hx1.all (fs27 10) = true := expand_refute 66537656128 4446225920 62091430208 0xfffffffffffffffffffff 0x820820820820 7 Hx1 gx1 hx1
lemma os27 : rs27.all (fs27 10) = true := ex1
lemma s27 : SR 66537656128 4063 10 := pS cs27 (bc s23 (bc s17 (bc s15 (bc s1 (bc s16 (bc s24 (bc s25 (bc s26 ball_nil)))))))) os27
lemma s34 : SR 65431392000 4063 9 := tF (M' := 49073544000) (A' := (inpA 2902)) [(31,34),(30,34),(25,28),(24,28),(13,16),(12,16),(11,29),(10,28),(9,27),(8,26),(7,28),(6,28)] (by decide +kernel) s31_a2902
lemma s36 : SR 49085337600 4063 9 := tF (M' := 49073544000) (A' := (inpA 2902)) [(30,33),(24,27),(22,23),(19,23),(18,21),(16,18),(13,20),(12,15),(11,23),(10,21),(9,18),(8,20),(7,21),(6,21)] (by decide +kernel) s31_a2902
lemma s35 : SR 39738298368 4063 6 := tF (M' := 13962104832) (A' := (inpA 844)) [(34,35),(33,35),(22,23),(21,23),(16,17),(15,17)] (by decide +kernel) s0_a844
abbrev Is37 := mI 39728601408 4295102464 Lnil (inpA 4063)
abbrev fs37 (k : ℕ) (s : St) := !noptF 39728601408 4295102464 35433498944 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs37 := mkR 0x3ffff 0 0 4 Is37
lemma cs37 : cS 39728601408 4295102464 35433498944 0x3ffff 0 0 4 Lnil = true := by decide +kernel
lemma os37 : rs37.all (fs37 4) = true := by decide +kernel
lemma s37 : SR 39728601408 4063 4 := pS cs37 ball_nil os37
lemma s37_a2374 : SR 39728601408 2374 4 := mS (by decide +kernel) s37
lemma s38 : SR 47256354816 4063 4 := tF (M' := 39728601408) (A' := (inpA 2374)) [(31,33),(30,33),(22,23),(21,23),(20,23),(19,21),(18,20),(16,23),(15,20),(13,21),(12,15),(11,23),(10,20),(9,21),(8,20),(7,21),(6,21)] (by decide +kernel) s37_a2374
abbrev Ls39 := [(13962105664,9),(39738298368,7),(47244823296,7),(48330181440,7),(39728601408,5),(47256354816,5)]
abbrev Is39 := mI 48330365760 4295397888 Ls39 (inpA 4063)
abbrev fs39 (k : ℕ) (s : St) := !noptF 48330365760 4295397888 44034967872 0xfffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs39 := mkR 0xfffffffffffffff 0x820820820 0x9248a28a0 9 Is39
lemma cs39 : cS 48330365760 4295397888 44034967872 0xfffffffffffffff 0x820820820 0x9248a28a0 9 Ls39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os39 : rs39.all (fs39 9) = true := by decide +kernel
lemma s39 : SR 48330365760 4063 9 := pS cs39 (bc s9 (bc s35 (bc s29 (bc s24 (bc s37 (bc s38 ball_nil)))))) os39
lemma s39_a2894 : SR 48330365760 2894 9 := mS (by decide +kernel) s39
lemma s41 : SR 57797729600 4063 9 := tF (M' := 48330365760) (A' := (inpA 2894)) [(33,34),(27,29),(25,28),(24,26),(23,29),(22,24),(21,28),(20,26),(19,24),(18,24),(15,16),(9,10)] (by decide +kernel) s39_a2894
abbrev Ls42 := [(47983017984,7)]
abbrev Is42 := mI 47994552320 4429348864 Ls42 (inpA 4063)
abbrev fs42 (k : ℕ) (s : St) := !noptF 47994552320 4429348864 43565203456 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs42 := mkR 0xffffffff 0x20 0x20 7 Is42
lemma cs42 : cS 47994552320 4429348864 43565203456 0xffffffff 0x20 0x20 7 Ls42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os42 : rs42.all (fs42 7) = true := by decide +kernel
lemma s42 : SR 47994552320 4063 7 := pS cs42 (bc s30 ball_nil) os42
abbrev Ls43 := [(31632774976,12),(66537656128,11),(49073544000,10),(65431392000,10),(49085337600,10),(48330365760,10),(57797729600,10),(47994552320,8)]
abbrev Is43 := mI 66537905984 4446459392 Ls43 (inpA 4063)
abbrev fs43 (k : ℕ) (s : St) := !noptF 66537905984 4446459392 62091446592 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs43 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x9228a28a2860 12 Is43
lemma cs43 : cS 66537905984 4446459392 62091446592 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x9228a28a2860 12 Ls43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os43 : rs43.all (fs43 12) = true := by decide +kernel
lemma s43 : SR 66537905984 4063 12 := pS cs43 (bc s22 (bc s27 (bc s31 (bc s34 (bc s36 (bc s39 (bc s41 (bc s42 ball_nil)))))))) os43
abbrev Is44 := mI 732695232 151782016 Lnil (inpA 2031)
abbrev fs44 (k : ℕ) (s : St) := !noptF 732695232 151782016 580913216 0xfffffffff 0 k s.ls s.pz s.ws
abbrev rs44 := mkR 0xfffffffff 0 0 7 Is44
lemma cs44 : cS 732695232 151782016 580913216 0xfffffffff 0 0 7 Lnil = true := by decide +kernel
lemma os44 : rs44.all (fs44 7) = true := by decide +kernel
lemma s44 : SR 732695232 2031 7 := pS cs44 ball_nil os44
lemma s48 : SubRefuteFrom 869010624 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(32,34),(31,32),(30,33),(29,31),(28,33),(27,32),(26,32),(25,30),(24,27),(23,31),(22,30),(21,27),(20,26),(19,21),(18,20),(11,23),(10,19),(9,19),(7,18),(6,22)] (by decide +kernel) s106_a2802
lemma s51 : SubRefuteFrom 971247168 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(33,34),(32,34),(31,33),(28,33),(26,32),(25,28),(23,31),(22,30),(21,26),(20,25),(19,20),(18,19),(11,29),(10,24),(9,27),(8,24),(7,24),(6,28)] (by decide +kernel) s106_a2802
lemma s52 : SubRefuteFrom 715655808 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(32,34),(31,33),(30,32),(29,32),(28,30),(27,30),(26,31),(25,30),(24,27),(23,28),(22,26),(21,24),(20,22),(19,20),(11,19),(10,19),(9,25),(7,25),(6,25)] (by decide +kernel) s19_a1650
lemma s47 : SubRefuteFrom 851971200 INP_ALL 3 := tF (M' := 27269529600) (A' := (inpA 1656)) [(32,34),(31,33),(29,32),(28,31),(27,31),(26,31),(25,30),(23,27),(22,23),(21,22),(20,26),(19,24),(18,19),(17,21),(16,20),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,9),(7,8)] (by decide +kernel) s20_a1656
lemma s50 : SubRefuteFrom 954207744 INP_ALL 3 := tF (M' := 27269529600) (A' := (inpA 1656)) [(33,34),(32,34),(31,33),(29,32),(28,30),(26,31),(25,30),(24,27),(23,26),(22,29),(21,28),(20,25),(19,24),(18,27),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12)] (by decide +kernel) s20_a1656
abbrev Ls53 := [(715655808,5),(851971200,4),(954207744,4)]
abbrev Is53 := mI 988286592 134743680 Ls53 (inpA 2047)
abbrev fs53 (k : ℕ) (s : St) := !noptF 988286592 134743680 853542912 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs53 := mkR 0x7ffffffff 0x20820 0x228a1 6 Is53
lemma cs53 : cS 988286592 134743680 853542912 0x7ffffffff 0x20820 0x228a1 6 Ls53 = true := by decide +kernel
lemma os53 : rs53.all (fs53 6) = true := by decide +kernel
lemma s50_a2047 : SR 954207744 2047 3 := mS (by decide +kernel) s50
lemma s47_a2047 : SR 851971200 2047 3 := mS (by decide +kernel) s47
lemma s52_a2047 : SR 715655808 2047 4 := mS (by decide +kernel) s52
lemma s53 : SR 988286592 2047 6 := pS cs53 (bc s52_a2047 (bc s47_a2047 (bc s50_a2047 ball_nil))) os53
abbrev Ls54 := [(732695232,8),(869010624,7),(971247168,7),(988286592,7)]
abbrev Is54 := mI 1005326016 151783040 Ls54 (inpA 2031)
abbrev fs54 (k : ℕ) (s : St) := !noptF 1005326016 151783040 853542976 0xffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs54 := mkR 0xffffffffffffff 0x820820 0x8a28a1 9 Is54
lemma cs54 : cS 1005326016 151783040 853542976 0xffffffffffffff 0x820820 0x8a28a1 9 Ls54 = true := by decide +kernel
abbrev Hx2 : List St := (rs54.drop 0)
abbrev Cx2 : List St := (Hx2.flatMap (kidsL 1005326016 0xffffffffffffff 0x820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx2 : Cx2.all (fs54 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx2 : Hx2.all (fun s => !isGoalW 151783040 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex2 : Hx2.all (fs54 9) = true := expand_refute 1005326016 151783040 853542976 0xffffffffffffff 0x820820 6 Hx2 gx2 hx2
lemma os54 : rs54.all (fs54 9) = true := ex2
lemma s53_a2031 : SR 988286592 2031 6 := mS (by decide +kernel) s53
lemma s51_a2031 : SR 971247168 2031 6 := mS (by decide +kernel) s51
lemma s48_a2031 : SR 869010624 2031 6 := mS (by decide +kernel) s48
lemma s54 : SR 1005326016 2031 9 := pS cs54 (bc s44 (bc s48_a2031 (bc s51_a2031 (bc s53_a2031 ball_nil)))) os54
lemma s54_a1738 : SR 1005326016 1738 9 := mS (by decide +kernel) s54
lemma s56 : SR 1005326016 2039 9 := tF (M' := 1005326016) (A' := (inpA 1738)) [(23,29),(22,28),(21,25),(19,27),(18,24),(7,9)] (by decide +kernel) s54_a1738
abbrev Ls57 := [(1005326016,10)]
abbrev Is57 := mI 1005326075 151783042 Ls57 (inpA 2039)
abbrev fs57 (k : ℕ) (s : St) := !noptF 1005326075 151783042 853543033 0xffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs57 := mkR 0xffffffffffffffffffffffff 0x20 0x20 10 Is57
lemma cs57 : cS 1005326075 151783042 853543033 0xffffffffffffffffffffffff 0x20 0x20 10 Ls57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os57 : rs57.all (fs57 10) = true := by decide +kernel
lemma s57 : SR 1005326075 2039 10 := pS cs57 (bc s56 ball_nil) os57
abbrev Is58 := mI 13958697792 4295004672 Lnil INP_ALL
abbrev fs58 (k : ℕ) (s : St) := !noptF 13958697792 4295004672 9663693120 0xfffff 0 k s.ls s.pz s.ws
abbrev rs58 := mkR 0xfffff 0 0 5 Is58
lemma cs58 : cS 13958697792 4295004672 9663693120 0xfffff 0 0 5 Lnil = true := by decide +kernel
lemma os58 : rs58.all (fs58 5) = true := by decide +kernel
lemma s58 : SubRefuteFrom 13958697792 INP_ALL 5 := pS cs58 ball_nil os58
lemma s58_a870 : SR 13958697792 870 5 := mS (by decide +kernel) s58
lemma s59 : SubRefuteFrom 13962104832 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(30,33),(19,21),(17,20),(16,21),(13,18),(12,15),(11,20),(10,21),(9,18),(8,20),(7,21),(6,21)] (by decide +kernel) s58_a870
lemma s60 : SubRefuteFrom 3461952 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(29,32),(28,30),(27,30),(26,31),(25,30),(24,28),(23,29),(22,28),(21,27),(20,26),(19,25),(18,24),(17,23),(16,22),(15,19),(14,17),(13,16),(12,13),(10,18),(9,12),(8,10)] (by decide +kernel) s19_a1650
abbrev Ls61 := [(13958697792,6),(13962104832,6),(3461952,5)]
abbrev Is61 := mI 13962105664 4295266816 Ls61 (inpA 4091)
abbrev fs61 (k : ℕ) (s : St) := !noptF 13962105664 4295266816 9666838848 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs61 := mkR 0x7ffffffff 0x20820 0x22861 7 Is61
lemma cs61 : cS 13962105664 4295266816 9666838848 0x7ffffffff 0x20820 0x22861 7 Ls61 = true := by decide +kernel
lemma os61 : rs61.all (fs61 7) = true := by decide +kernel
lemma s60_a4091 : SR 3461952 4091 4 := mS (by decide +kernel) s60
lemma s59_a4091 : SR 13962104832 4091 5 := mS (by decide +kernel) s59
lemma s58_a4091 : SR 13958697792 4091 5 := mS (by decide +kernel) s58
lemma s61 : SR 13962105664 4091 7 := pS cs61 (bc s58_a4091 (bc s59_a4091 (bc s60_a4091 ball_nil))) os61
abbrev Is62 := mI 10918464 430592 Lnil (inpA 4091)
abbrev fs62 (k : ℕ) (s : St) := !noptF 10918464 430592 10487872 0xfffff 0 k s.ls s.pz s.ws
abbrev rs62 := mkR 0xfffff 0 0 4 Is62
lemma cs62 : cS 10918464 430592 10487872 0xfffff 0 0 4 Lnil = true := by decide +kernel
lemma os62 : rs62.all (fs62 4) = true := by decide +kernel
lemma s62 : SR 10918464 4091 4 := pS cs62 ball_nil os62
abbrev Is63 := mI 44023585344 168448 Lnil (inpA 4091)
abbrev fs63 (k : ℕ) (s : St) := !noptF 44023585344 168448 44023416896 0xfffff 0 k s.ls s.pz s.ws
abbrev rs63 := mkR 0xfffff 0 0 3 Is63
lemma cs63 : cS 44023585344 168448 44023416896 0xfffff 0 0 3 Lnil = true := by decide +kernel
lemma os63 : rs63.all (fs63 3) = true := by decide +kernel
lemma s63 : SR 44023585344 4091 3 := pS cs63 ball_nil os63
lemma s63_a2658 : SR 44023585344 2658 3 := mS (by decide +kernel) s63
lemma s64 : SR 44034330624 4091 3 := tF (M' := 44023585344) (A' := (inpA 2658)) [(30,33),(22,23),(20,23),(19,21),(16,23),(14,21),(13,18),(12,15),(11,23),(10,21),(9,18),(8,21),(7,21),(6,21)] (by decide +kernel) s63_a2658
abbrev Ls65 := [(10918464,5),(44023585344,4),(44034330624,4)]
abbrev Is65 := mI 44034333248 430592 Ls65 (inpA 4091)
abbrev fs65 (k : ℕ) (s : St) := !noptF 44034333248 430592 44033902656 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs65 := mkR 0x7ffffffff 0x20820 0x228a1 6 Is65
lemma cs65 : cS 44034333248 430592 44033902656 0x7ffffffff 0x20820 0x228a1 6 Ls65 = true := by decide +kernel
lemma os65 : rs65.all (fs65 6) = true := by decide +kernel
lemma s65 : SR 44034333248 4091 6 := pS cs65 (bc s62 (bc s63 (bc s64 ball_nil))) os65
lemma s66 : SubRefuteFrom 39738298368 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(34,35),(33,35),(30,35),(22,23),(21,23),(20,23),(19,20),(17,20),(16,23),(15,17),(13,18),(12,17),(11,20),(10,23),(9,18),(8,20),(7,23),(6,23)] (by decide +kernel) s58_a870
lemma s67 : SubRefuteFrom 47244823296 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(34,35),(31,35),(30,35),(16,17),(13,17),(12,17),(10,11),(7,11),(6,11)] (by decide +kernel) s58_a870
abbrev Ls68 := [(13962105664,8),(44034333248,7),(39738298368,6),(47244823296,6),(10918464,5)]
abbrev Is68 := mI 48330365760 4295397888 Ls68 (inpA 4091)
abbrev fs68 (k : ℕ) (s : St) := !noptF 48330365760 4295397888 44034967872 0xfffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs68 := mkR 0xfffffffffffffff 0x20820820 0x238a2860 8 Is68
lemma cs68 : cS 48330365760 4295397888 44034967872 0xfffffffffffffff 0x20820820 0x238a2860 8 Ls68 = true := by decide +kernel
lemma os68 : rs68.all (fs68 8) = true := by decide +kernel
lemma s67_a4091 : SR 47244823296 4091 5 := mS (by decide +kernel) s67
lemma s66_a4091 : SR 39738298368 4091 5 := mS (by decide +kernel) s66
lemma s68 : SR 48330365760 4091 8 := pS cs68 (bc s61 (bc s65 (bc s66_a4091 (bc s67_a4091 (bc s62 ball_nil))))) os68
abbrev Ls69 := [(10918464,5)]
abbrev Is69 := mI 698784320 151425536 Ls69 (inpA 4091)
abbrev fs69 (k : ℕ) (s : St) := !noptF 698784320 151425536 547358784 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs69 := mkR 0x7ffffffff 0x20 0x21 6 Is69
lemma cs69 : cS 698784320 151425536 547358784 0x7ffffffff 0x20 0x21 6 Ls69 = true := by decide +kernel
lemma os69 : rs69.all (fs69 6) = true := by decide +kernel
lemma s69 : SR 698784320 4091 6 := pS cs69 (bc s62 ball_nil) os69
abbrev Ls70 := [(44023585344,4)]
abbrev Is70 := mI 44711451200 151163392 Ls70 (inpA 4091)
abbrev fs70 (k : ℕ) (s : St) := !noptF 44711451200 151163392 44560287808 0xfffffffff 0x20 k s.ls s.pz s.ws
abbrev rs70 := mkR 0xfffffffff 0x20 0x21 5 Is70
lemma cs70 : cS 44711451200 151163392 44560287808 0xfffffffff 0x20 0x21 5 Ls70 = true := by decide +kernel
lemma os70 : rs70.all (fs70 5) = true := by decide +kernel
lemma s70 : SR 44711451200 4091 5 := pS cs70 (bc s63 ball_nil) os70
lemma s70_a2674 : SR 44711451200 2674 5 := mS (by decide +kernel) s70
lemma s71 : SR 44722196480 4091 5 := tF (M' := 44711451200) (A' := (inpA 2674)) [(30,33),(24,27),(22,23),(20,23),(19,21),(16,23),(14,21),(13,18),(12,15),(11,23),(10,21),(9,18),(8,21),(7,21),(6,21)] (by decide +kernel) s70_a2674
abbrev Ls72 := [(698784320,7),(44034333248,7),(44711451200,6),(44722196480,6),(44023585344,4),(44034330624,4)]
abbrev Is72 := mI 44722199104 151425536 Ls72 (inpA 4091)
abbrev fs72 (k : ℕ) (s : St) := !noptF 44722199104 151425536 44570773568 0xffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs72 := mkR 0xffffffffffffff 0x820820820 0x9248a2861 8 Is72
lemma cs72 : cS 44722199104 151425536 44570773568 0xffffffffffffff 0x820820820 0x9248a2861 8 Ls72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os72 : rs72.all (fs72 8) = true := by decide +kernel
lemma s72 : SR 44722199104 4091 8 := pS cs72 (bc s69 (bc s65 (bc s70 (bc s71 (bc s63 (bc s64 ball_nil)))))) os72
abbrev Ls73 := [(698784320,7),(3461952,5)]
abbrev Is73 := mI 766958400 151425536 Ls73 (inpA 4091)
abbrev fs73 (k : ℕ) (s : St) := !noptF 766958400 151425536 615532864 0x7fffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs73 := mkR 0x7fffffffffffffff 0x820 0x8a0 7 Is73
lemma cs73 : cS 766958400 151425536 615532864 0x7fffffffffffffff 0x820 0x8a0 7 Ls73 = true := by decide +kernel
lemma os73 : rs73.all (fs73 7) = true := by decide +kernel
lemma s73 : SR 766958400 4091 7 := pS cs73 (bc s69 (bc s60_a4091 ball_nil)) os73
lemma s74 : SubRefuteFrom 40349356032 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(34,35),(33,35),(30,35),(28,29),(27,29),(26,29),(25,26),(23,29),(22,26),(21,24),(20,29),(19,26),(18,24),(17,26),(16,29),(15,17),(13,24),(12,17),(11,26),(10,29),(9,24),(8,26),(7,29),(6,29)] (by decide +kernel) s58_a870
lemma s75 : SubRefuteFrom 47983017984 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(34,35),(31,35),(30,35),(28,29),(27,29),(26,29),(25,27),(24,26),(23,29),(22,27),(21,26),(20,29),(19,27),(18,26),(17,26),(16,29),(13,27),(12,17),(11,26),(10,29),(9,27),(8,26),(7,29),(6,29)] (by decide +kernel) s58_a870
abbrev Ls76 := [(48330365760,9),(44722199104,9),(13962105664,8),(766958400,8),(698784320,7),(44034333248,7),(13958697792,6),(13962104832,6),(39738298368,6),(40349356032,6),(47244823296,6),(47983017984,6),(44711451200,6),(44722196480,6),(10918464,5)]
abbrev Is76 := mI 49085340480 4446392832 Ls76 (inpA 4091)
abbrev fs76 (k : ℕ) (s : St) := !noptF 49085340480 4446392832 44638947648 0xffffffffffffffffffffffff 0x20820820820820820820820 k s.ls s.pz s.ws
abbrev rs76 := mkR 0xffffffffffffffffffffffff 0x20820820820820820820820 0x259249249249248e38a2861 10 Is76
lemma cs76 : cS 49085340480 4446392832 44638947648 0xffffffffffffffffffffffff 0x20820820820820820820820 0x259249249249248e38a2861 10 Ls76 = true := by decide +kernel
abbrev Hx3 : List St := ((rs76.drop 0).take 1)
abbrev Cx3 : List St := (Hx3.flatMap (kidsL 49085340480 0xffffffffffffffffffffffff 0x20820820820820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx3 : Cx3.all (fs76 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx3 : Hx3.all (fun s => !isGoalW 4446392832 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex3 : Hx3.all (fs76 10) = true := expand_refute 49085340480 4446392832 44638947648 0xffffffffffffffffffffffff 0x20820820820820820820820 7 Hx3 gx3 hx3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js76_1 : ((rs76.drop 1).take 1).all (fs76 10) = true := by decide +kernel
abbrev Hx4 : List St := ((rs76.drop 2).take 1)
abbrev Cx4 : List St := (Hx4.flatMap (kidsL 49085340480 0xffffffffffffffffffffffff 0x20820820820820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx4 : Cx4.all (fs76 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx4 : Hx4.all (fun s => !isGoalW 4446392832 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex4 : Hx4.all (fs76 10) = true := expand_refute 49085340480 4446392832 44638947648 0xffffffffffffffffffffffff 0x20820820820820820820820 7 Hx4 gx4 hx4
abbrev Hx5 : List St := ((rs76.drop 3).take 1)
abbrev Cx5 : List St := (Hx5.flatMap (kidsL 49085340480 0xffffffffffffffffffffffff 0x20820820820820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx5c_0 : (Cx5.take 16).all (fs76 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx5c_1 : (Cx5.drop 16).all (fs76 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx5 : Cx5.all (fs76 9) = true := all_first Cx5 (fs76 9) 16 jx5c_0 jx5c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx5 : Hx5.all (fun s => !isGoalW 4446392832 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex5 : Hx5.all (fs76 10) = true := expand_refute 49085340480 4446392832 44638947648 0xffffffffffffffffffffffff 0x20820820820820820820820 7 Hx5 gx5 hx5
abbrev Hx6 : List St := (rs76.drop 4)
abbrev Cx6 : List St := (Hx6.flatMap (kidsL 49085340480 0xffffffffffffffffffffffff 0x20820820820820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx6 : Cx6.all (fs76 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx6 : Hx6.all (fun s => !isGoalW 4446392832 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex6 : Hx6.all (fs76 10) = true := expand_refute 49085340480 4446392832 44638947648 0xffffffffffffffffffffffff 0x20820820820820820820820 7 Hx6 gx6 hx6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os76 : rs76.all (fs76 10) = true := all_first rs76 (fs76 10) 1 ex3 (all_next rs76 (fs76 10) 1 1 js76_1 (all_next rs76 (fs76 10) 2 1 ex4 (all_next rs76 (fs76 10) 3 1 ex5 ex6)))
lemma s75_a4091 : SR 47983017984 4091 5 := mS (by decide +kernel) s75
lemma s74_a4091 : SR 40349356032 4091 5 := mS (by decide +kernel) s74
lemma s76 : SR 49085340480 4091 10 := pS cs76 (bc s68 (bc s72 (bc s61 (bc s73 (bc s69 (bc s65 (bc s58_a4091 (bc s59_a4091 (bc s66_a4091 (bc s74_a4091 (bc s67_a4091 (bc s75_a4091 (bc s70 (bc s71 (bc s62 ball_nil))))))))))))))) os76
abbrev Is77 := mI 6657600 366080 Lnil INP_ALL
abbrev fs77 (k : ℕ) (s : St) := !noptF 6657600 366080 6291520 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs77 := mkR 0x3ffff 0 0 4 Is77
lemma cs77 : cS 6657600 366080 6291520 0x3ffff 0 0 4 Lnil = true := by decide +kernel
lemma os77 : rs77.all (fs77 4) = true := by decide +kernel
lemma s77 : SubRefuteFrom 6657600 INP_ALL 4 := pS cs77 ball_nil os77
abbrev Ls78 := [(425985600,6),(6657600,5)]
abbrev Is78 := mI 426088000 151361024 Ls78 INP_ALL
abbrev fs78 (k : ℕ) (s : St) := !noptF 426088000 151361024 274726976 0xffffffff 0x820 k s.ls s.pz s.ws
abbrev rs78 := mkR 0xffffffff 0x820 0x860 6 Is78
lemma cs78 : cS 426088000 151361024 274726976 0xffffffff 0x820 0x860 6 Ls78 = true := by decide +kernel
lemma os78 : rs78.all (fs78 6) = true := by decide +kernel
lemma s78 : SubRefuteFrom 426088000 INP_ALL 6 := pS cs78 (bc s18 (bc s77 ball_nil)) os78
lemma s80 : SR 954437120 4091 5 := tF (M' := 44711451200) (A' := (inpA 2674)) [(34,35),(33,34),(32,34),(31,33),(28,32),(26,31),(25,30),(24,28),(23,26),(22,25),(21,24),(14,16),(13,16),(12,16),(11,29),(10,28),(9,27),(8,28),(7,28),(6,28)] (by decide +kernel) s70_a2674
lemma s62_a2634 : SR 10918464 2634 4 := mS (by decide +kernel) s62
lemma s81 : SR 822287424 4091 4 := tF (M' := 10918464) (A' := (inpA 2634)) [(28,29),(27,28),(26,29),(25,28),(24,28),(23,29),(22,24),(21,28),(20,24),(19,24),(18,24),(15,16),(9,10)] (by decide +kernel) s62_a2634
abbrev Ls82 := [(822287424,5)]
abbrev Is82 := mI 956538432 151229952 Ls82 (inpA 4091)
abbrev fs82 (k : ℕ) (s : St) := !noptF 956538432 151229952 805308480 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs82 := mkR 0xffffffff 0x20 0x20 5 Is82
lemma cs82 : cS 956538432 151229952 805308480 0xffffffff 0x20 0x20 5 Ls82 = true := by decide +kernel
lemma os82 : rs82.all (fs82 5) = true := by decide +kernel
lemma s82 : SR 956538432 4091 5 := pS cs82 (bc s81 ball_nil) os82
lemma s83 : SR 13048896 4091 4 := tF (M' := 10918464) (A' := (inpA 2634)) [(21,22),(15,16),(9,10)] (by decide +kernel) s62_a2634
lemma s79 : SR 954433536 4091 3 := tF (M' := 44023585344) (A' := (inpA 2658)) [(34,35),(33,34),(32,34),(31,33),(29,32),(28,31),(27,30),(23,28),(22,27),(21,29),(20,28),(19,27),(18,29),(16,29),(14,28),(13,27),(12,16),(11,29),(10,28),(9,27),(8,28),(7,28),(6,28)] (by decide +kernel) s63_a2658
abbrev Ls84 := [(698784320,7),(426088000,7),(954437120,6),(956538432,6),(10918464,5),(13048896,5),(822287424,5),(6657600,5),(954433536,4)]
abbrev Is84 := mI 971480640 151492096 Ls84 (inpA 4091)
abbrev fs84 (k : ℕ) (s : St) := !noptF 971480640 151492096 819988544 0x7fffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs84 := mkR 0x7fffffffffffffff 0x20820820820820 0x248e38e38a2861 8 Is84
lemma cs84 : cS 971480640 151492096 819988544 0x7fffffffffffffff 0x20820820820820 0x248e38e38a2861 8 Ls84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os84 : rs84.all (fs84 8) = true := by decide +kernel
lemma s77_a4091 : SR 6657600 4091 4 := mS (by decide +kernel) s77
lemma s78_a4091 : SR 426088000 4091 6 := mS (by decide +kernel) s78
lemma s84 : SR 971480640 4091 8 := pS cs84 (bc s69 (bc s78_a4091 (bc s80 (bc s82 (bc s62 (bc s83 (bc s81 (bc s77_a4091 (bc s79 ball_nil))))))))) os84
lemma s61_a874 : SR 13962105664 874 7 := mS (by decide +kernel) s61
lemma s88 : SR 22554170688 4091 7 := tF (M' := 13962105664) (A' := (inpA 874)) [(33,34),(21,22),(15,16),(9,10)] (by decide +kernel) s61_a874
lemma s91 : SR 22900987200 4091 7 := tF (M' := 13962105664) (A' := (inpA 874)) [(33,34),(27,28),(25,28),(24,28),(23,26),(22,24),(21,28),(20,26),(19,24),(18,24),(15,16),(9,10)] (by decide +kernel) s61_a874
lemma s89 : SubRefuteFrom 22900985856 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(33,34),(30,34),(27,28),(25,28),(23,26),(22,28),(21,24),(20,26),(19,28),(18,24),(17,26),(16,28),(15,16),(13,24),(12,16),(11,26),(10,28),(9,24),(8,26),(7,28),(6,28)] (by decide +kernel) s58_a870
abbrev Ls92 := [(22900985856,6)]
abbrev Is92 := mI 22906490880 4312076288 Ls92 (inpA 4091)
abbrev fs92 (k : ℕ) (s : St) := !noptF 22906490880 4312076288 18594414592 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs92 := mkR 0x7ffffffff 0x20 0x20 6 Is92
lemma cs92 : cS 22906490880 4312076288 18594414592 0x7ffffffff 0x20 0x20 6 Ls92 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os92 : rs92.all (fs92 6) = true := by decide +kernel
lemma s89_a4091 : SR 22900985856 4091 5 := mS (by decide +kernel) s89
lemma s92 : SR 22906490880 4091 6 := pS cs92 (bc s89_a4091 ball_nil) os92
lemma s93 : SubRefuteFrom 30534647808 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,34),(30,34),(27,28),(25,27),(24,28),(23,26),(22,27),(21,28),(20,26),(19,27),(18,28),(17,26),(16,28),(13,27),(12,16),(11,26),(10,28),(9,27),(8,26),(7,28),(6,28)] (by decide +kernel) s58_a870
abbrev Ls94 := [(30534647808,6)]
abbrev Is94 := mI 30541987840 4429283328 Ls94 (inpA 4091)
abbrev fs94 (k : ℕ) (s : St) := !noptF 30541987840 4429283328 26112704512 0xffffffff 0x20 k s.ls s.pz s.ws
abbrev rs94 := mkR 0xffffffff 0x20 0x20 6 Is94
lemma cs94 : cS 30541987840 4429283328 26112704512 0xffffffff 0x20 0x20 6 Ls94 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os94 : rs94.all (fs94 6) = true := by decide +kernel
lemma s93_a4091 : SR 30534647808 4091 5 := mS (by decide +kernel) s93
lemma s94 : SR 30541987840 4091 6 := pS cs94 (bc s93_a4091 ball_nil) os94
lemma s94_a1848 : SR 30541987840 1848 6 := mS (by decide +kernel) s94
lemma s96 : SR 55848422656 4091 6 := tF (M' := 30541987840) (A' := (inpA 1848)) [(34,35),(33,34),(27,28),(26,27),(25,28),(24,27),(23,26),(22,23),(21,22),(19,25),(18,24),(17,21),(16,17),(15,16),(13,19),(12,18),(11,15),(10,13),(9,12),(8,9)] (by decide +kernel) s94_a1848
lemma s97 : SR 56707206400 4091 6 := tF (M' := 30541987840) (A' := (inpA 1848)) [(34,35),(33,34),(27,29),(26,28),(22,29),(21,28),(20,26),(19,22),(18,21),(17,20),(16,17),(15,16),(13,19),(12,18),(11,15),(10,13),(9,12),(8,9)] (by decide +kernel) s94_a1848
abbrev Ls98 := [(49085340480,11),(971480640,9),(22554170688,8),(22900987200,8),(22906490880,7),(30541987840,7),(55848422656,7),(56707206400,7)]
abbrev Is98 := mI 66537905984 4446459392 Ls98 (inpA 4091)
abbrev fs98 (k : ℕ) (s : St) := !noptF 66537905984 4446459392 62091446592 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs98 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x9249248e38a0 11 Is98
lemma cs98 : cS 66537905984 4446459392 62091446592 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x9249248e38a0 11 Ls98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os98 : rs98.all (fs98 11) = true := by decide +kernel
lemma s98 : SR 66537905984 4091 11 := pS cs98 (bc s76 (bc s84 (bc s88 (bc s91 (bc s92 (bc s94 (bc s96 (bc s97 ball_nil)))))))) os98
lemma s100 : SubRefuteFrom 15267267456 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(32,33),(31,32),(30,31),(29,33),(28,32),(27,33),(24,31),(23,27),(22,26),(21,25),(20,27),(19,27),(18,27),(10,32),(9,31),(8,10),(7,33),(6,33)] (by decide +kernel) s18_a1626
lemma s101 : SubRefuteFrom 7633633728 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(32,33),(31,33),(26,30),(25,32),(24,31),(23,30),(22,32),(21,31),(20,30),(19,32),(18,31),(17,30),(16,32),(15,31),(14,30),(13,32),(12,32),(7,9),(6,8)] (by decide +kernel) s58_a870
lemma s102 : SubRefuteFrom 14176748352 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(25,27),(24,27),(23,26),(22,24),(21,27),(20,26),(19,24),(18,27),(17,26),(16,24),(15,27),(14,26),(13,24),(12,24)] (by decide +kernel) s58_a870
abbrev Ls103 := [(11995710144,6),(15267267456,6),(7633633728,6),(14176748352,6)]
abbrev Is103 := mI 16357786560 6593446528 Ls103 INP_ALL
abbrev fs103 (k : ℕ) (s : St) := !noptF 16357786560 6593446528 9764340032 0xfffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs103 := mkR 0xfffffffff 0x820820 0x861861 7 Is103
lemma cs103 : cS 16357786560 6593446528 9764340032 0xfffffffff 0x820820 0x861861 7 Ls103 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os103 : rs103.all (fs103 7) = true := by decide +kernel
lemma s103 : SubRefuteFrom 16357786560 INP_ALL 7 := pS cs103 (bc s99 (bc s100 (bc s101 (bc s102 ball_nil)))) os103
lemma s108 : SubRefuteFrom 50163878784 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(30,32),(29,35),(27,31),(26,32),(25,33),(24,32),(7,9),(6,8)] (by decide +kernel) s106_a2802
abbrev Ls109 := [(16357786560,8),(46892321472,7),(50163878784,7)]
abbrev Is109 := mI 51254397888 6593446528 Ls109 (inpA 4093)
abbrev fs109 (k : ℕ) (s : St) := !noptF 51254397888 6593446528 44660951360 0x3fffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs109 := mkR 0x3fffffffffffff 0x20820 0x21860 8 Is109
lemma cs109 : cS 51254397888 6593446528 44660951360 0x3fffffffffffff 0x20820 0x21860 8 Ls109 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os109 : rs109.all (fs109 8) = true := by decide +kernel
lemma s108_a4093 : SR 50163878784 4093 6 := mS (by decide +kernel) s108
lemma s106_a4093 : SR 46892321472 4093 6 := mS (by decide +kernel) s106
lemma s103_a4093 : SR 16357786560 4093 7 := mS (by decide +kernel) s103
lemma s109 : SR 51254397888 4093 8 := pS cs109 (bc s103_a4093 (bc s106_a4093 (bc s108_a4093 ball_nil))) os109
lemma s44_a714 : SR 732695232 714 7 := mS (by decide +kernel) s44
lemma s110 : SR 732695232 2045 7 := tF (M' := 732695232) (A' := (inpA 714)) [(23,29),(21,25),(19,24),(18,27),(11,23),(9,19),(7,18),(6,21)] (by decide +kernel) s44_a714
lemma s112 : SR 48330181440 4093 6 := tF (M' := 48330181440) (A' := (inpA 2890)) [(23,35),(21,30),(20,33),(18,32),(11,23),(9,18),(8,21),(6,20)] (by decide +kernel) s24_a2890
abbrev Ls113 := [(51254397888,9),(732695232,8),(48330181440,7),(46892321472,7),(50163878784,7)]
abbrev Is113 := mI 51266718656 6594232960 Ls113 (inpA 2045)
abbrev fs113 (k : ℕ) (s : St) := !noptF 51266718656 6594232960 44672485696 0xffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs113 := mkR 0xffffffffffffffffffffffff 0x20820820 0x238e38a1 10 Is113
lemma cs113 : cS 51266718656 6594232960 44672485696 0xffffffffffffffffffffffff 0x20820820 0x238e38a1 10 Ls113 = true := by decide +kernel
abbrev Hx7 : List St := (rs113.drop 0)
abbrev Cx7 : List St := (Hx7.flatMap (kidsL 51266718656 0xffffffffffffffffffffffff 0x20820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx7c_0 : (Cx7.take 14).all (fs113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx7c_1 : (Cx7.drop 14).all (fs113 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx7 : Cx7.all (fs113 9) = true := all_first Cx7 (fs113 9) 14 jx7c_0 jx7c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx7 : Hx7.all (fun s => !isGoalW 6594232960 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex7 : Hx7.all (fs113 10) = true := expand_refute 51266718656 6594232960 44672485696 0xffffffffffffffffffffffff 0x20820820 7 Hx7 gx7 hx7
lemma os113 : rs113.all (fs113 10) = true := ex7
lemma s108_a2045 : SR 50163878784 2045 6 := mS (by decide +kernel) s108
lemma s106_a2045 : SR 46892321472 2045 6 := mS (by decide +kernel) s106
lemma s112_a2045 : SR 48330181440 2045 6 := mS (by decide +kernel) s112
lemma s109_a2045 : SR 51254397888 2045 8 := mS (by decide +kernel) s109
lemma s113 : SR 51266718656 2045 10 := pS cs113 (bc s109_a2045 (bc s110 (bc s112_a2045 (bc s106_a2045 (bc s108_a2045 ball_nil))))) os113
abbrev Ls114 := [(51266718656,11)]
abbrev Is114 := mI 51266718703 6594232966 Ls114 (inpA 2045)
abbrev fs114 (k : ℕ) (s : St) := !noptF 51266718703 6594232966 44672485737 0x3fffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs114 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x20 0x20 11 Is114
lemma cs114 : cS 51266718703 6594232966 44672485737 0x3fffffffffffffffffffffffffffffffffffff 0x20 0x20 11 Ls114 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os114 : rs114.all (fs114 11) = true := by decide +kernel
lemma s114 : SR 51266718703 2045 11 := pS cs114 (bc s113 ball_nil) os114
lemma s121 : SR 1006882620 4094 9 := tF (M' := 49073544000) (A' := (inpA 2902)) [(34,35),(32,33),(31,34),(30,32),(28,33),(25,32),(24,31),(23,31),(22,30),(21,25),(20,24),(19,23),(18,22),(16,21),(13,20),(12,16),(11,29),(10,19),(9,27),(8,26),(7,18),(6,28),(5,13),(4,12),(3,7),(2,6)] (by decide +kernel) s31_a2902
lemma s127 : SubRefuteFrom 54093 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(13,18),(11,17),(10,16),(7,13),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel) s58_a870
abbrev Ls128 := [(54093,6)]
abbrev Is128 := mI 62415 45702 Ls128 INP_ALL
abbrev fs128 (k : ℕ) (s : St) := !noptF 62415 45702 16713 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs128 := mkR 0x7ffffffff 0x20 0x20 6 Is128
lemma cs128 : cS 62415 45702 16713 0x7ffffffff 0x20 0x20 6 Ls128 = true := by decide +kernel
lemma os128 : rs128.all (fs128 6) = true := by decide +kernel
lemma s128 : SubRefuteFrom 62415 INP_ALL 6 := pS cs128 (bc s127 ball_nil) os128
lemma s128_a967 : SR 62415 967 6 := mS (by decide +kernel) s128
lemma s136 : SubRefuteFrom 16106189760 INP_ALL 6 := tF (M' := 62415) (A' := (inpA 967)) [(31,33),(30,32),(29,31),(28,30),(27,33),(26,32),(25,31),(24,30),(23,33),(22,32),(21,31),(20,30),(19,33),(18,32),(17,31),(16,30),(11,33),(10,32),(5,31),(4,30),(3,33),(2,32),(1,31),(0,30)] (by decide +kernel) s128_a967
lemma s78_a1630 : SR 426088000 1630 6 := mS (by decide +kernel) s78
lemma s166 : SubRefuteFrom 11995755200 INP_ALL 6 := tF (M' := 426088000) (A' := (inpA 1630)) [(32,33),(31,33),(29,31),(28,33),(26,30),(25,33),(23,31),(22,30),(21,33),(20,31),(19,31),(18,31),(14,16),(13,14),(12,13),(10,24),(9,27),(8,10),(7,8),(6,25)] (by decide +kernel) s78_a1630
lemma s131 : SubRefuteFrom 117469191 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(26,28),(25,27),(22,26),(21,25),(20,22),(19,21),(18,24),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(8,10),(7,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s18_a1626
lemma s132 : SubRefuteFrom 234938382 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(26,28),(25,27),(24,27),(22,26),(21,25),(20,22),(19,21),(18,27),(17,20),(16,19),(15,18),(14,17),(13,16),(8,10),(7,9),(5,8),(4,7),(3,6),(2,5),(1,4)] (by decide +kernel) s18_a1626
lemma s77_a1614 : SR 6657600 1614 4 := mS (by decide +kernel) s77
lemma s129 : SubRefuteFrom 184594443 INP_ALL 4 := tF (M' := 6657600) (A' := (inpA 1614)) [(26,27),(24,27),(23,24),(22,25),(21,27),(20,24),(19,24),(18,24),(15,16),(14,16),(13,14),(12,13),(10,27),(9,24),(8,10),(7,9),(6,25),(5,8),(4,7),(3,6),(2,5),(1,4),(0,2)] (by decide +kernel) s77_a1614
abbrev Is133 := mI 218157069 151031812 Lnil INP_ALL
abbrev fs133 (k : ℕ) (s : St) := !noptF 218157069 151031812 67125257 0xfffff 0 k s.ls s.pz s.ws
abbrev rs133 := mkR 0xfffff 0 0 3 Is133
lemma cs133 : cS 218157069 151031812 67125257 0xfffff 0 0 3 Lnil = true := by decide +kernel
lemma os133 : rs133.all (fs133 3) = true := by decide +kernel
lemma s133 : SubRefuteFrom 218157069 INP_ALL 3 := pS cs133 ball_nil os133
abbrev Ls134 := [(117469191,6),(234938382,6),(184594443,5),(218157069,4)]
abbrev Is134 := mI 251719695 151040006 Ls134 INP_ALL
abbrev fs134 (k : ℕ) (s : St) := !noptF 251719695 151040006 100679689 0x7ffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs134 := mkR 0x7ffffffff 0x820820 0x8a1820 6 Is134
lemma cs134 : cS 251719695 151040006 100679689 0x7ffffffff 0x820820 0x8a1820 6 Ls134 = true := by decide +kernel
lemma os134 : rs134.all (fs134 6) = true := by decide +kernel
lemma s134 : SubRefuteFrom 251719695 INP_ALL 6 := pS cs134 (bc s131 (bc s132 (bc s129 (bc s133 ball_nil)))) os134
lemma s134_a981 : SR 251719695 981 6 := mS (by decide +kernel) s134
lemma s168 : SubRefuteFrom 16357847040 INP_ALL 6 := tF (M' := 251719695) (A' := (inpA 981)) [(31,33),(30,32),(29,31),(28,30),(23,33),(22,32),(21,31),(20,30),(19,33),(18,32),(17,31),(16,30),(11,33),(10,32),(9,31),(8,30),(7,33),(6,32),(5,31),(4,30),(3,33),(2,32),(1,31),(0,30)] (by decide +kernel) s134_a981
lemma s142 : SubRefuteFrom 7633661952 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(31,32),(30,32),(29,31),(28,30),(27,32),(24,31),(23,24),(22,26),(21,25),(20,24),(19,24),(18,24),(14,30),(13,32),(12,31),(11,30),(10,32),(9,31),(8,30),(7,30),(6,30)] (by decide +kernel) s18_a1626
lemma s145 : SubRefuteFrom 15267323904 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(31,33),(30,31),(29,32),(28,33),(27,32),(24,31),(23,27),(22,26),(21,25),(20,27),(19,27),(18,27),(15,31),(14,33),(13,32),(12,31),(11,33),(10,32),(9,31),(8,33),(7,33),(6,33)] (by decide +kernel) s18_a1626
lemma s165 : SubRefuteFrom 11995754496 INP_ALL 4 := tF (M' := 6657600) (A' := (inpA 1614)) [(32,33),(31,33),(30,31),(29,30),(28,33),(27,30),(26,31),(25,27),(24,31),(23,25),(22,33),(21,30),(20,24),(19,27),(18,31),(17,25),(16,24),(15,24),(14,27),(13,24),(12,13),(11,25),(10,27),(9,24),(8,25),(7,25),(6,25)] (by decide +kernel) s77_a1614
abbrev Ls169 := [(16357786560,8),(16106189760,7),(11995755200,7),(16357847040,7),(7633661952,6),(15267323904,6),(13958697792,6),(11995754496,5)]
abbrev Is169 := mI 16357848000 6593491584 Ls169 INP_ALL
abbrev fs169 (k : ℕ) (s : St) := !noptF 16357848000 6593491584 9764356416 0x7fffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs169 := mkR 0x7fffffffffffffff 0x820820820820 0x8e28a2861860 8 Is169
lemma cs169 : cS 16357848000 6593491584 9764356416 0x7fffffffffffffff 0x820820820820 0x8e28a2861860 8 Ls169 = true := by decide +kernel
lemma os169 : rs169.all (fs169 8) = true := by decide +kernel
lemma s169 : SubRefuteFrom 16357848000 INP_ALL 8 := pS cs169 (bc s103 (bc s136 (bc s166 (bc s168 (bc s142 (bc s145 (bc s58 (bc s165 ball_nil)))))))) os169
lemma s169_a1014 : SR 16357848000 1014 8 := mS (by decide +kernel) s169
lemma s196 : SubRefuteFrom 255651855 INP_ALL 8 := tF (M' := 16357848000) (A' := (inpA 1014)) [(32,33),(30,31),(29,33),(28,32),(24,27),(23,31),(22,30),(21,29),(20,28),(19,23),(18,22),(12,15),(9,18),(8,20),(7,19),(6,21),(5,9),(4,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) s169_a1014
lemma s103_a1010 : SR 16357786560 1010 7 := mS (by decide +kernel) s103
lemma s201 : SubRefuteFrom 16361717760 INP_ALL 7 := tF (M' := 16357786560) (A' := (inpA 1010)) [(30,33),(24,27),(18,21),(17,18),(16,20),(15,19),(14,21),(13,18),(12,20),(11,19),(10,21),(9,18),(8,20),(7,19),(6,21)] (by decide +kernel) s103_a1010
abbrev Is137 := mI 13958696973 4295004164 Lnil INP_ALL
abbrev fs137 (k : ℕ) (s : St) := !noptF 13958696973 4295004164 9663692809 0xfffff 0 k s.ls s.pz s.ws
abbrev rs137 := mkR 0xfffff 0 0 3 Is137
lemma cs137 : cS 13958696973 4295004164 9663692809 0xfffff 0 0 3 Lnil = true := by decide +kernel
lemma os137 : rs137.all (fs137 3) = true := by decide +kernel
lemma s137 : SubRefuteFrom 13958696973 INP_ALL 3 := pS cs137 ball_nil os137
abbrev Ls138 := [(54093,6),(13958697792,6),(13958696973,4)]
abbrev Is138 := mI 13958697805 4295004676 Ls138 INP_ALL
abbrev fs138 (k : ℕ) (s : St) := !noptF 13958697805 4295004676 9663693129 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs138 := mkR 0x7ffffffff 0x20820 0x22820 6 Is138
lemma cs138 : cS 13958697805 4295004676 9663693129 0x7ffffffff 0x20820 0x22820 6 Ls138 = true := by decide +kernel
lemma os138 : rs138.all (fs138 6) = true := by decide +kernel
lemma s138 : SubRefuteFrom 13958697805 INP_ALL 6 := pS cs138 (bc s127 (bc s58 (bc s137 ball_nil))) os138
lemma s139 : SubRefuteFrom 7516221447 INP_ALL 4 := tF (M' := 6657600) (A' := (inpA 1614)) [(30,31),(29,32),(28,30),(27,31),(26,32),(25,30),(24,31),(23,32),(22,30),(21,31),(20,32),(19,32),(18,32),(16,31),(15,32),(14,16),(13,15),(12,13),(10,32),(9,10),(8,10),(7,9),(6,14),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s77_a1614
lemma s140 : SubRefuteFrom 15032386446 INP_ALL 4 := tF (M' := 6657600) (A' := (inpA 1614)) [(32,33),(31,33),(30,32),(29,31),(28,33),(27,32),(26,31),(25,33),(24,32),(23,31),(22,33),(21,32),(20,31),(19,31),(18,31),(16,31),(15,32),(14,16),(13,15),(11,14),(10,32),(9,11),(8,13),(7,12),(6,8),(5,11),(4,10),(3,6),(2,5),(1,4)] (by decide +kernel) s77_a1614
abbrev Ls141 := [(62415,7),(16106189760,7),(13958697805,7),(7516221447,5),(15032386446,5)]
abbrev Is141 := mI 16106189775 6442496646 Ls141 INP_ALL
abbrev fs141 (k : ℕ) (s : St) := !noptF 16106189775 6442496646 9663693129 0x7fffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs141 := mkR 0x7fffffffffffffff 0x20820820 0x228a0820 7 Is141
lemma cs141 : cS 16106189775 6442496646 9663693129 0x7fffffffffffffff 0x20820820 0x228a0820 7 Ls141 = true := by decide +kernel
lemma os141 : rs141.all (fs141 7) = true := by decide +kernel
lemma s141 : SubRefuteFrom 16106189775 INP_ALL 7 := pS cs141 (bc s128 (bc s136 (bc s138 (bc s139 (bc s140 ball_nil))))) os141
lemma s141_a999 : SR 16106189775 999 7 := mS (by decide +kernel) s141
lemma s205 : SubRefuteFrom 16110120975 INP_ALL 7 := tF (M' := 16106189775) (A' := (inpA 999)) [(30,33),(18,21),(17,18),(16,20),(12,15),(11,19),(10,21),(9,18),(8,20),(7,19),(6,21),(0,3)] (by decide +kernel) s141_a999
lemma s144 : SubRefuteFrom 7633661959 INP_ALL 6 := tF (M' := 251719695) (A' := (inpA 981)) [(31,32),(30,32),(29,31),(28,30),(27,32),(23,31),(22,30),(21,31),(20,30),(19,31),(18,30),(17,31),(16,30),(15,31),(14,25),(11,30),(10,30),(9,30),(8,30),(7,30),(6,30),(5,30),(4,30),(3,30),(2,24),(1,12)] (by decide +kernel) s134_a981
lemma s148 : SubRefuteFrom 15267323918 INP_ALL 6 := tF (M' := 251719695) (A' := (inpA 981)) [(32,33),(31,33),(30,32),(29,31),(28,33),(27,32),(24,27),(23,31),(22,33),(21,31),(20,33),(19,31),(18,33),(17,31),(16,33),(15,31),(14,25),(12,15),(11,33),(10,33),(9,33),(8,33),(7,33),(6,33),(5,33),(4,33),(3,33),(2,27),(1,15),(0,3)] (by decide +kernel) s134_a981
lemma s138_a871 : SR 13958697805 871 6 := mS (by decide +kernel) s138
lemma s206 : SubRefuteFrom 14180155405 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(30,33),(25,27),(24,27),(23,26),(22,24),(21,24),(20,26),(19,27),(18,27),(17,20),(16,21),(15,24),(14,26),(13,18),(12,27),(11,20),(10,21),(9,18),(8,20),(7,21),(6,21),(0,3)] (by decide +kernel) s138_a871
lemma s198 : SubRefuteFrom 11998593024 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(32,33),(31,33),(30,33),(29,31),(28,30),(27,31),(26,33),(25,27),(23,25),(22,33),(21,30),(20,27),(19,24),(18,31),(17,25),(16,27),(15,24),(14,25),(13,27),(12,24),(11,25),(10,27),(9,24),(8,25),(7,25),(6,25)] (by decide +kernel) s18_a1626
abbrev Ls207 := [(255651855,9),(16361717760,8),(16110120975,8),(7633661959,7),(15267323918,7),(14180155405,7),(11998593024,6)]
abbrev Is207 := mI 16361779215 6594277382 Ls207 INP_ALL
abbrev fs207 (k : ℕ) (s : St) := !noptF 16361779215 6594277382 9767501833 0x7ffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs207 := mkR 0x7ffffffffffffffffffffffff 0x20820820820 0x238a28a1860 9 Is207
lemma cs207 : cS 16361779215 6594277382 9767501833 0x7ffffffffffffffffffffffff 0x20820820820 0x238a28a1860 9 Ls207 = true := by decide +kernel
lemma os207 : rs207.all (fs207 9) = true := by decide +kernel
lemma s207 : SubRefuteFrom 16361779215 INP_ALL 9 := pS cs207 (bc s196 (bc s201 (bc s205 (bc s144 (bc s148 (bc s206 (bc s198 ball_nil))))))) os207
lemma s207_a1021 : SR 16361779215 1021 9 := mS (by decide +kernel) s207
lemma s151 : SubRefuteFrom 16357848015 INP_ALL 9 := tF (M' := 16361779215) (A' := (inpA 1021)) [(30,33),(24,27),(18,21),(17,21),(16,20),(12,15),(11,19),(10,18),(9,17),(8,16),(7,11),(6,10),(0,3)] (by decide +kernel) s207_a1021
lemma s135 : SubRefuteFrom 251720655 INP_ALL 8 := tF (M' := 16357848000) (A' := (inpA 1014)) [(31,33),(30,32),(29,33),(28,32),(23,31),(22,30),(21,29),(20,28),(19,23),(18,22),(17,21),(16,20),(11,19),(10,18),(5,17),(4,16),(3,11),(2,10),(1,5),(0,4)] (by decide +kernel) s169_a1014
lemma s130 : SubRefuteFrom 184595147 INP_ALL 6 := tF (M' := 426088000) (A' := (inpA 1630)) [(26,28),(25,26),(21,24),(20,22),(19,21),(18,24),(17,20),(16,18),(14,19),(13,18),(12,13),(11,17),(10,24),(9,27),(8,16),(7,14),(6,25),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] (by decide +kernel) s78_a1630
lemma s154 : SubRefuteFrom 721423083 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(33,34),(32,34),(31,32),(28,33),(26,32),(23,31),(22,30),(21,28),(20,26),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(10,15),(8,14),(5,13),(4,12),(3,10),(2,8),(1,4),(0,2)] (by decide +kernel) s106_a2802
lemma s152 : SubRefuteFrom 704645802 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(30,32),(29,32),(28,30),(26,31),(25,30),(24,27),(23,28),(22,26),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,13),(9,12),(8,13),(7,12),(6,25),(5,10),(4,8),(3,6),(2,4),(1,2)] (by decide +kernel) s19_a1650
abbrev Ls155 := [(704645802,5)]
abbrev Is155 := mI 704817834 134390402 Ls155 INP_ALL
abbrev fs155 (k : ℕ) (s : St) := !noptF 704817834 134390402 570427432 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs155 := mkR 0x7ffffffff 0x20 0x20 5 Is155
lemma cs155 : cS 704817834 134390402 570427432 0x7ffffffff 0x20 0x20 5 Ls155 = true := by decide +kernel
lemma os155 : rs155.all (fs155 5) = true := by decide +kernel
lemma s155 : SubRefuteFrom 704817834 INP_ALL 5 := pS cs155 (bc s152 ball_nil) os155
abbrev Ls156 := [(184595147,7),(721423083,7),(704817834,6)]
abbrev Is156 := mI 721599211 151171714 Ls156 INP_ALL
abbrev fs156 (k : ℕ) (s : St) := !noptF 721599211 151171714 570427497 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs156 := mkR 0x7fffffffffffffff 0x20820 0x21820 7 Is156
lemma cs156 : cS 721599211 151171714 570427497 0x7fffffffffffffff 0x20820 0x21820 7 Ls156 = true := by decide +kernel
lemma os156 : rs156.all (fs156 7) = true := by decide +kernel
lemma s156 : SubRefuteFrom 721599211 INP_ALL 7 := pS cs156 (bc s130 (bc s154 (bc s155 ball_nil))) os156
lemma s158 : SubRefuteFrom 771754926 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(33,34),(32,34),(31,32),(30,32),(29,33),(28,33),(27,30),(26,32),(25,31),(24,30),(23,31),(22,30),(21,28),(20,24),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(10,15),(8,14),(7,9),(6,8),(5,13),(4,12),(3,10),(2,6),(1,4)] (by decide +kernel) s106_a2802
lemma s159 : SubRefuteFrom 183084 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(13,18),(12,17),(11,16),(10,13),(7,12),(6,11),(5,10),(4,7),(3,6),(2,4)] (by decide +kernel) s58_a870
lemma s160 : SubRefuteFrom 620908581 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(32,33),(31,33),(30,31),(29,32),(28,31),(27,30),(26,28),(25,27),(24,25),(16,17),(15,17),(12,17),(9,24),(8,26),(7,9),(6,29),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] (by decide +kernel) s58_a870
lemma s161 : SubRefuteFrom 738377772 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(32,33),(31,33),(30,31),(29,32),(28,31),(27,30),(26,28),(16,17),(13,17),(12,17),(9,27),(8,26),(7,9),(6,29),(5,8),(4,7),(3,6),(2,4)] (by decide +kernel) s58_a870
lemma s162 : SubRefuteFrom 117469632 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(29,32),(28,30),(27,28),(26,31),(25,30),(24,27),(23,29),(22,28),(21,27),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(10,24),(9,12),(8,10),(7,9)] (by decide +kernel) s19_a1650
abbrev Ls163 := [(117469632,5)]
abbrev Is163 := mI 654473664 16920704 Ls163 INP_ALL
abbrev fs163 (k : ℕ) (s : St) := !noptF 654473664 16920704 637552960 0x7ffffffff 0x20 k s.ls s.pz s.ws
abbrev rs163 := mkR 0x7ffffffff 0x20 0x20 5 Is163
lemma cs163 : cS 654473664 16920704 637552960 0x7ffffffff 0x20 0x20 5 Ls163 = true := by decide +kernel
lemma os163 : rs163.all (fs163 5) = true := by decide +kernel
lemma s163 : SubRefuteFrom 654473664 INP_ALL 5 := pS cs163 (bc s162 ball_nil) os163
abbrev Ls164 := [(251720655,9),(721599211,8),(771754926,7),(183084,6),(620908581,6),(738377772,6),(654473664,6)]
abbrev Is164 := mI 788724719 151171718 Ls164 INP_ALL
abbrev fs164 (k : ℕ) (s : St) := !noptF 788724719 151171718 637553001 0xfffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs164 := mkR 0xfffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9 Is164
lemma cs164 : cS 788724719 151171718 637553001 0xfffffffffffffffffffffffff 0x20820820820 0x238e38e2860 9 Ls164 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os164 : rs164.all (fs164 9) = true := by decide +kernel
lemma s164 : SubRefuteFrom 788724719 INP_ALL 9 := pS cs164 (bc s135 (bc s156 (bc s158 (bc s159 (bc s160 (bc s161 (bc s163 ball_nil))))))) os164
lemma s164_a3031 : SR 788724719 3031 9 := mS (by decide +kernel) s164
lemma s172 : SubRefuteFrom 51254590400 INP_ALL 9 := tF (M' := 788724719) (A' := (inpA 3031)) [(34,35),(30,35),(28,30),(23,33),(22,32),(21,31),(20,35),(19,30),(18,33),(16,32),(10,31),(5,35),(4,30),(3,33),(2,32),(1,31),(0,30)] (by decide +kernel) s164_a3031
lemma s174 : SubRefuteFrom 40349356069 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(34,35),(33,35),(30,35),(28,29),(27,29),(26,29),(25,26),(23,29),(22,26),(21,24),(20,29),(19,26),(18,24),(17,26),(16,29),(15,17),(13,24),(12,17),(11,26),(10,29),(9,24),(8,26),(7,29),(6,29),(4,5),(3,5),(0,5)] (by decide +kernel) s138_a871
lemma s176 : SubRefuteFrom 47983018028 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(34,35),(31,35),(30,35),(28,29),(27,29),(26,29),(25,27),(24,26),(23,29),(22,27),(21,26),(20,29),(19,27),(18,26),(17,26),(16,29),(13,27),(12,17),(11,26),(10,29),(9,27),(8,26),(7,29),(6,29),(4,5),(1,5),(0,5)] (by decide +kernel) s138_a871
abbrev Ls177 := [(40349356069,7),(47983018028,7),(14176748352,6),(47244823296,6)]
abbrev Is177 := mI 49073544045 4446130692 Ls177 INP_ALL
abbrev fs177 (k : ℕ) (s : St) := !noptF 49073544045 4446130692 44627413353 0xffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs177 := mkR 0xffffffffffffffffffffffff 0x820820 0x8a2861 8 Is177
lemma cs177 : cS 49073544045 4446130692 44627413353 0xffffffffffffffffffffffff 0x820820 0x8a2861 8 Ls177 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os177 : rs177.all (fs177 8) = true := by decide +kernel
lemma s177 : SubRefuteFrom 49073544045 INP_ALL 8 := pS cs177 (bc s174 (bc s176 (bc s102 (bc s67 ball_nil)))) os177
abbrev Ls178 := [(7633661959,7),(40349356069,7)]
abbrev Is178 := mI 42530402343 6459371526 Ls178 INP_ALL
abbrev fs178 (k : ℕ) (s : St) := !noptF 42530402343 6459371526 36071030817 0xffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs178 := mkR 0xffffffffffffffff 0x820 0x820 7 Is178
lemma cs178 : cS 42530402343 6459371526 36071030817 0xffffffffffffffff 0x820 0x820 7 Ls178 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os178 : rs178.all (fs178 7) = true := by decide +kernel
lemma s178 : SubRefuteFrom 42530402343 INP_ALL 7 := pS cs178 (bc s144 (bc s174 ball_nil)) os178
lemma s178_a2549 : SR 42530402343 2549 7 := mS (by decide +kernel) s178
lemma s179 : SubRefuteFrom 50164064302 INP_ALL 7 := tF (M' := 42530402343) (A' := (inpA 2549)) [(30,33),(24,27),(12,15),(0,3)] (by decide +kernel) s178_a2549
lemma s184 : SubRefuteFrom 49392315310 INP_ALL 7 := tF (M' := 16106189775) (A' := (inpA 999)) [(34,35),(30,35),(16,17),(12,17),(10,11),(6,11),(4,5),(0,5)] (by decide +kernel) s141_a999
lemma s185 : SubRefuteFrom 15267267470 INP_ALL 6 := tF (M' := 251719695) (A' := (inpA 981)) [(32,33),(31,33),(30,32),(29,31),(28,33),(27,32),(25,33),(24,27),(23,31),(22,25),(21,31),(20,25),(19,31),(18,25),(17,31),(16,25),(15,31),(14,25),(13,33),(12,13),(11,13),(10,12),(9,11),(8,10),(7,33),(6,33),(5,33),(4,33),(3,33),(2,27),(1,9),(0,3)] (by decide +kernel) s134_a981
abbrev Ls186 := [(15267267470,7),(771754926,7),(50163878784,7)]
abbrev Is186 := mI 50163878830 6576669318 Ls186 INP_ALL
abbrev fs186 (k : ℕ) (s : St) := !noptF 50163878830 6576669318 43587209512 0x7fffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs186 := mkR 0x7fffffffffffffff 0x20820 0x20820 7 Is186
lemma cs186 : cS 50163878830 6576669318 43587209512 0x7fffffffffffffff 0x20820 0x20820 7 Ls186 = true := by decide +kernel
lemma os186 : rs186.all (fs186 7) = true := by decide +kernel
lemma s186 : SubRefuteFrom 50163878830 INP_ALL 7 := pS cs186 (bc s185 (bc s158 (bc s108 ball_nil))) os186
abbrev Ls187 := [(16357848015,10),(788724719,10),(51254590400,10),(49073544045,9),(42530402343,8),(50164064302,8),(49392315310,8),(721599211,8),(50163878830,8)]
abbrev Is187 := mI 51254590447 6593622662 Ls187 INP_ALL
abbrev fs187 (k : ℕ) (s : St) := !noptF 51254590447 6593622662 44660967785 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs187 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x228a28a2860820 10 Is187
lemma cs187 : cS 51254590447 6593622662 44660967785 0xfffffffffffffffffffffffffffffffffffffff 0x20820820820820 0x228a28a2860820 10 Ls187 = true := by decide +kernel
lemma os187 : rs187.all (fs187 10) = true := by decide +kernel
lemma s187 : SubRefuteFrom 51254590447 INP_ALL 10 := pS cs187 (bc s151 (bc s164 (bc s172 (bc s177 (bc s178 (bc s179 (bc s184 (bc s156 (bc s186 ball_nil))))))))) os187
lemma s187_a3063 : SR 51254590447 3063 10 := mS (by decide +kernel) s187
lemma s236 : SubRefuteFrom 51266908207 INP_ALL 10 := tF (M' := 51254590447) (A' := (inpA 3063)) [(30,33),(24,27),(22,23),(21,23),(20,21),(19,20),(18,20),(16,19),(12,15),(11,23),(10,21),(9,18),(8,20),(7,19),(6,21),(0,3)] (by decide +kernel) s187_a3063
lemma s192 : SubRefuteFrom 255590415 INP_ALL 7 := tF (M' := 16357786560) (A' := (inpA 1010)) [(31,32),(29,33),(28,32),(27,31),(26,30),(25,29),(24,28),(23,31),(22,30),(21,29),(20,28),(19,23),(18,22),(9,19),(8,21),(7,18),(6,20),(5,9),(4,8),(3,7),(2,6),(1,5),(0,4)] (by decide +kernel) s103_a1010
lemma s189 : SubRefuteFrom 187432971 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(27,28),(26,28),(25,26),(24,25),(22,25),(21,27),(20,22),(19,20),(18,24),(10,27),(9,24),(8,10),(7,9),(6,25),(5,8),(4,7),(3,6),(2,5),(1,4),(0,2)] (by decide +kernel) s18_a1626
abbrev Ls237 := [(187432971,6),(11995710144,6)]
abbrev Is237 := mI 11998593739 2299265666 Ls237 INP_ALL
abbrev fs237 (k : ℕ) (s : St) := !noptF 11998593739 2299265666 9699328073 0xffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs237 := mkR 0xffffffffffffff 0x820 0x861 7 Is237
lemma cs237 : cS 11998593739 2299265666 9699328073 0xffffffffffffff 0x820 0x861 7 Ls237 = true := by decide +kernel
lemma os237 : rs237.all (fs237 7) = true := by decide +kernel
lemma s237 : SubRefuteFrom 11998593739 INP_ALL 7 := pS cs237 (bc s189 (bc s99 ball_nil)) os237
lemma s234 : SubRefuteFrom 7635468295 INP_ALL 6 := tF (M' := 251719695) (A' := (inpA 981)) [(30,32),(29,30),(28,31),(27,32),(25,31),(23,30),(22,25),(21,30),(20,31),(19,25),(18,19),(17,18),(16,30),(15,31),(14,25),(13,19),(12,18),(11,30),(10,30),(9,30),(8,30),(7,30),(6,30),(5,30),(4,30),(3,30),(2,24),(1,18)] (by decide +kernel) s134_a981
lemma s150 : SubRefuteFrom 14176748365 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(25,27),(24,27),(23,26),(22,24),(21,27),(20,26),(19,24),(18,27),(17,26),(16,24),(15,27),(14,26),(13,24),(12,24)] (by decide +kernel) s138_a871
lemma s200 : SubRefuteFrom 15270936576 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(30,31),(27,32),(26,31),(25,33),(24,32),(23,31),(22,33),(21,31),(20,33),(18,32),(17,21),(16,20),(15,31),(14,33),(13,19),(12,32),(11,21),(10,20),(9,19),(8,21),(7,20),(6,20)] (by decide +kernel) s58_a870
abbrev Ls238 := [(255590415,8),(16357786560,8),(11998593739,8),(7635468295,7),(15267267470,7),(14176748365,7),(14180155405,7),(7633633728,6),(15270936576,6)]
abbrev Is238 := mI 16361718735 6594232966 Ls238 INP_ALL
abbrev fs238 (k : ℕ) (s : St) := !noptF 16361718735 6594232966 9767485769 0xfffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs238 := mkR 0xfffffffffffffffffffffffff 0x20820820820820 0x238e28a28a1861 9 Is238
lemma cs238 : cS 16361718735 6594232966 9767485769 0xfffffffffffffffffffffffff 0x20820820820820 0x238e28a28a1861 9 Ls238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os238 : rs238.all (fs238 9) = true := by decide +kernel
lemma s238 : SubRefuteFrom 16361718735 INP_ALL 9 := pS cs238 (bc s192 (bc s103 (bc s237 (bc s234 (bc s185 (bc s150 (bc s206 (bc s101 (bc s200 ball_nil))))))))) os238
lemma s126 : SubRefuteFrom 251659215 INP_ALL 7 := tF (M' := 16357786560) (A' := (inpA 1010)) [(31,33),(30,32),(29,33),(28,32),(27,29),(26,28),(25,31),(24,30),(23,31),(22,30),(21,29),(20,28),(19,23),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(11,15),(10,14),(7,9),(6,8),(5,13),(4,12),(3,11),(2,10),(1,5),(0,4)] (by decide +kernel) s103_a1010
abbrev Is239 := mI 187433664 151782016 Lnil INP_ALL
abbrev fs239 (k : ℕ) (s : St) := !noptF 187433664 151782016 35651648 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs239 := mkR 0x3ffff 0 0 5 Is239
lemma cs239 : cS 187433664 151782016 35651648 0x3ffff 0 0 5 Lnil = true := by decide +kernel
lemma os239 : rs239.all (fs239 5) = true := by decide +kernel
lemma s239 : SubRefuteFrom 187433664 INP_ALL 5 := pS cs239 ball_nil os239
lemma s46 : SubRefuteFrom 596379840 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(32,34),(31,33),(30,31),(29,32),(28,30),(27,31),(26,31),(25,30),(24,27),(23,28),(22,27),(21,26),(20,22),(19,21),(18,20),(11,24),(10,24),(9,18),(8,9),(7,8)] (by decide +kernel) s19_a1650
lemma s49 : SubRefuteFrom 698616384 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(30,31),(29,32),(28,30),(26,31),(25,30),(23,28),(22,26),(21,25),(20,22),(19,20),(18,19),(11,18),(10,18),(9,24)] (by decide +kernel) s19_a1650
abbrev Ls240 := [(187433664,6),(596379840,5),(698616384,5),(715655808,5)]
abbrev Is240 := mI 732695232 151782016 Ls240 INP_ALL
abbrev fs240 (k : ℕ) (s : St) := !noptF 732695232 151782016 580913216 0xfffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs240 := mkR 0xfffffffff 0x820820 0x861860 6 Is240
lemma cs240 : cS 732695232 151782016 580913216 0xfffffffff 0x820820 0x861860 6 Ls240 = true := by decide +kernel
lemma os240 : rs240.all (fs240 6) = true := by decide +kernel
lemma s240 : SubRefuteFrom 732695232 INP_ALL 6 := pS cs240 (bc s239 (bc s46 (bc s49 (bc s52 ball_nil)))) os240
lemma s226 : SubRefuteFrom 664535079 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(32,34),(30,32),(29,30),(28,33),(27,31),(26,32),(25,28),(24,27),(23,31),(22,30),(21,28),(20,27),(19,22),(18,21),(11,23),(10,11),(9,19),(8,10),(7,18),(6,20),(5,9),(4,8),(3,7),(2,6),(1,4),(0,3)] (by decide +kernel) s106_a2802
lemma s222 : SubRefuteFrom 732692523 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(32,34),(28,33),(26,32),(24,27),(23,31),(22,30),(21,28),(20,26),(19,22),(18,20),(11,23),(10,11),(9,18),(8,10),(7,19),(6,21),(5,9),(4,8),(3,7),(2,6),(1,4),(0,2)] (by decide +kernel) s106_a2802
lemma s124 : SubRefuteFrom 117440967 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(30,32),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(13,15),(12,14),(11,14),(10,13),(9,12),(7,12),(6,8),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel) s58_a870
lemma s191 : SubRefuteFrom 238551054 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(30,32),(29,32),(28,31),(27,30),(26,29),(25,28),(19,21),(18,19),(17,20),(16,21),(15,19),(14,20),(13,21),(12,21),(9,19),(8,21),(7,9),(6,20),(5,8),(4,7),(3,6),(2,5),(1,4)] (by decide +kernel) s58_a870
abbrev Ls241 := [(251659215,8),(255590415,8),(732695232,7),(771754926,7),(664535079,7),(721423083,7),(732692523,7),(117440967,6),(238551054,6),(596379840,5),(698616384,5),(715655808,5)]
abbrev Is241 := mI 800852975 151782022 Ls241 INP_ALL
abbrev fs241 (k : ℕ) (s : St) := !noptF 800852975 151782022 649070953 0xffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs241 := mkR 0xffffffffffffffffffffffff 0x820820820820820820 0x9249238e28a28a2861 9 Is241
lemma cs241 : cS 800852975 151782022 649070953 0xffffffffffffffffffffffff 0x820820820820820820 0x9249238e28a28a2861 9 Ls241 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os241 : rs241.all (fs241 9) = true := by decide +kernel
lemma s241 : SubRefuteFrom 800852975 INP_ALL 9 := pS cs241 (bc s126 (bc s192 (bc s240 (bc s158 (bc s226 (bc s154 (bc s222 (bc s124 (bc s191 (bc s46 (bc s49 (bc s52 ball_nil)))))))))))) os241
lemma s241_a3035 : SR 800852975 3035 9 := mS (by decide +kernel) s241
lemma s242 : SubRefuteFrom 51266718656 INP_ALL 9 := tF (M' := 800852975) (A' := (inpA 3035)) [(34,35),(30,35),(28,30),(22,33),(17,32),(16,31),(15,35),(14,30),(13,33),(12,32),(10,31),(5,35),(4,30),(3,33),(2,32),(1,31),(0,30)] (by decide +kernel) s241_a3035
lemma s186_a2995 : SR 50163878830 2995 7 := mS (by decide +kernel) s186
lemma s235 : SubRefuteFrom 42540466215 INP_ALL 7 := tF (M' := 50163878830) (A' := (inpA 2995)) [(30,33),(24,27),(22,23),(21,23),(19,23),(18,19),(17,18),(16,20),(15,23),(14,19),(13,18),(12,20),(11,23),(10,19),(9,18),(8,20),(7,19),(0,3)] (by decide +kernel) s186_a2995
abbrev Ls243 := [(16361718735,10),(800852975,10),(51266718656,10),(50163878830,8),(42540466215,8),(14176748365,7),(14180155405,7),(732692523,7)]
abbrev Is243 := mI 51266718703 6594232966 Ls243 INP_ALL
abbrev fs243 (k : ℕ) (s : St) := !noptF 51266718703 6594232966 44672485737 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs243 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e28a0820 10 Is243
lemma cs243 : cS 51266718703 6594232966 44672485737 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e28a0820 10 Ls243 = true := by decide +kernel
abbrev Hx8 : List St := (rs243.drop 0)
abbrev Cx8 : List St := (Hx8.flatMap (kidsL 51266718703 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx8 : Cx8.all (fs243 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx8 : Hx8.all (fun s => !isGoalW 6594232966 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex8 : Hx8.all (fs243 10) = true := expand_refute 51266718703 6594232966 44672485737 0x3fffffffffffffffffffffffffffffffffffff 0x820820820820 7 Hx8 gx8 hx8
lemma os243 : rs243.all (fs243 10) = true := ex8
lemma s243 : SubRefuteFrom 51266718703 INP_ALL 10 := pS cs243 (bc s238 (bc s241 (bc s242 (bc s186 (bc s235 (bc s150 (bc s206 (bc s222 ball_nil)))))))) os243
lemma s244 : SubRefuteFrom 87381 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,16),(13,18),(11,17),(10,15),(9,10),(7,13),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel) s58_a870
lemma s245 : SubRefuteFrom 216372 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(32,33),(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,16),(13,18),(12,17),(11,15),(10,13),(9,10),(7,12),(6,11),(5,9),(4,7),(3,6),(2,3)] (by decide +kernel) s58_a870
lemma s125 : SubRefuteFrom 218104653 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,25),(15,27),(14,26),(13,15),(12,24),(11,14),(10,13),(7,12),(5,11),(4,10),(3,7),(2,5),(1,4),(0,1)] (by decide +kernel) s58_a870
lemma s246 : SubRefuteFrom 352407573 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(25,27),(24,25),(15,16),(12,16),(9,24),(8,26),(7,9),(6,28),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] (by decide +kernel) s58_a870
lemma s247 : SubRefuteFrom 469763868 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(15,27),(14,26),(13,15),(12,13),(11,14),(10,13),(9,27),(8,26),(7,12),(6,28),(5,11),(4,7),(3,6),(2,5)] (by decide +kernel) s58_a870
lemma s248 : SubRefuteFrom 469876764 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(13,16),(12,16),(9,27),(8,26),(7,9),(6,28),(5,8),(4,7),(3,6),(2,5)] (by decide +kernel) s58_a870
lemma s163_a2518 : SR 654473664 2518 5 := mS (by decide +kernel) s163
lemma s249 : SubRefuteFrom 889412928 INP_ALL 5 := tF (M' := 654473664) (A' := (inpA 2518)) [(27,28),(25,28),(15,16),(13,16),(9,10),(7,10)] (by decide +kernel) s163_a2518
abbrev Ls250 := [(889412928,6)]
abbrev Is250 := mI 1023663936 151229952 Ls250 INP_ALL
abbrev fs250 (k : ℕ) (s : St) := !noptF 1023663936 151229952 872433984 0xffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs250 := mkR 0xffffffffffffff 0x20 0x20 6 Is250
lemma cs250 : cS 1023663936 151229952 872433984 0xffffffffffffff 0x20 0x20 6 Ls250 = true := by decide +kernel
lemma os250 : rs250.all (fs250 6) = true := by decide +kernel
lemma s250 : SubRefuteFrom 1023663936 INP_ALL 6 := pS cs250 (bc s249 ball_nil) os250
lemma s90 : SubRefuteFrom 352408896 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(29,32),(26,31),(25,30),(23,29),(22,27),(21,25),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,15),(12,13),(10,24),(9,12),(8,9)] (by decide +kernel) s19_a1650
lemma s251 : SubRefuteFrom 419432025 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(30,32),(29,32),(26,31),(25,30),(23,29),(22,26),(21,25),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(8,13),(7,12),(5,11),(4,8),(3,7),(2,5),(1,2),(0,1)] (by decide +kernel) s19_a1650
abbrev Ls252 := [(87381,6),(183084,6),(216372,6),(218104653,6),(352407573,6),(469763868,6),(469876764,6),(620908581,6),(738377772,6),(1023663936,7),(352408896,5),(419432025,5)]
abbrev Is252 := mI 1023663997 151229956 Ls252 INP_ALL
abbrev fs252 (k : ℕ) (s : St) := !noptF 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev rs252 := mkR 0x7ffffffffffffffffffffffff 0x820820820820820820 0x9248a38e38e38e38e3 9 Is252
lemma cs252 : cS 1023663997 151229956 872434041 0x7ffffffffffffffffffffffff 0x820820820820820820 0x9248a38e38e38e38e3 9 Ls252 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js252_0 : (rs252.take 28).all (fs252 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js252_1 : (rs252.drop 28).all (fs252 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os252 : rs252.all (fs252 9) = true := all_first rs252 (fs252 9) 28 js252_0 js252_1
lemma s252 : SubRefuteFrom 1023663997 INP_ALL 9 := pS cs252 (bc s244 (bc s159 (bc s245 (bc s125 (bc s246 (bc s247 (bc s248 (bc s160 (bc s161 (bc s250 (bc s90 (bc s251 ball_nil)))))))))))) os252
lemma s252_a3927 : SR 1023663997 3927 9 := mS (by decide +kernel) s252
lemma s254 : SubRefuteFrom 66521915200 INP_ALL 9 := tF (M' := 1023663997) (A' := (inpA 3927)) [(31,35),(30,35),(25,34),(23,33),(22,32),(21,30),(20,35),(19,34),(18,33),(13,32),(7,30),(5,35),(4,34),(3,33),(2,32),(1,30),(0,30)] (by decide +kernel) s252_a3927
lemma s256 : SubRefuteFrom 22548665685 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(33,34),(15,16),(9,10),(3,4)] (by decide +kernel) s138_a871
lemma s257 : SubRefuteFrom 22900985877 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(33,34),(30,34),(27,28),(25,28),(23,26),(22,28),(21,24),(20,26),(19,28),(18,24),(17,26),(16,28),(15,16),(13,24),(12,16),(11,26),(10,28),(9,24),(8,26),(7,28),(6,28),(3,4),(0,4)] (by decide +kernel) s138_a871
lemma s259 : SubRefuteFrom 30534534940 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(31,34),(30,34),(25,28),(24,27),(23,26),(22,28),(21,27),(20,26),(19,28),(18,27),(17,26),(16,28),(15,27),(14,26),(13,28),(12,28),(10,28),(9,27),(8,26),(7,28),(6,28),(1,4),(0,4)] (by decide +kernel) s138_a871
lemma s182 : SubRefuteFrom 47244823340 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(34,35),(31,35),(30,35),(16,17),(13,17),(12,17),(10,11),(7,11),(6,11),(4,5),(1,5),(0,5)] (by decide +kernel) s138_a871
lemma s261 : SubRefuteFrom 55834791220 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(34,35),(33,34),(31,35),(30,35),(16,17),(15,16),(13,17),(12,17),(10,11),(9,10),(7,11),(6,11),(4,5),(3,4),(1,5),(0,5)] (by decide +kernel) s138_a871
abbrev Ls262 := [(1023663997,10),(66521915200,10),(14176748365,7),(22548665685,7),(22900985877,7),(30534534940,7),(47244823340,7),(47983018028,7),(55834791220,7)]
abbrev Is262 := mI 66521915261 4446197252 Ls262 INP_ALL
abbrev fs262 (k : ℕ) (s : St) := !noptF 66521915261 4446197252 62075718009 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs262 := mkR 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820 0x238e38e38e3820 10 Is262
lemma cs262 : cS 66521915261 4446197252 62075718009 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820 0x238e38e38e3820 10 Ls262 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os262 : rs262.all (fs262 10) = true := by decide +kernel
lemma s262 : SubRefuteFrom 66521915261 INP_ALL 10 := pS cs262 (bc s252 (bc s254 (bc s150 (bc s256 (bc s257 (bc s259 (bc s182 (bc s176 (bc s261 ball_nil))))))))) os262
lemma s193 : SubRefuteFrom 3461133 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,22),(18,19),(12,15),(9,18),(8,20),(7,9),(6,21),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s58_a870
lemma s263 : SubRefuteFrom 5591061 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,23),(19,21),(18,19),(15,16),(12,16),(9,18),(8,20),(7,9),(6,22),(5,8),(4,7),(3,6),(2,5),(1,3),(0,1)] (by decide +kernel) s58_a870
lemma s227 : SubRefuteFrom 9850917 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(32,33),(31,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,22),(19,21),(18,19),(16,17),(15,17),(12,17),(9,18),(8,20),(7,9),(6,23),(5,8),(4,7),(3,6),(2,4),(1,3),(0,1)] (by decide +kernel) s58_a870
abbrev Ls264 := [(216372,6)]
abbrev Is264 := mI 15978300 230916 Ls264 INP_ALL
abbrev fs264 (k : ℕ) (s : St) := !noptF 15978300 230916 15747384 0xfffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs264 := mkR 0xfffffffffffffff 0x20 0x20 6 Is264
lemma cs264 : cS 15978300 230916 15747384 0xfffffffffffffff 0x20 0x20 6 Ls264 = true := by decide +kernel
lemma os264 : rs264.all (fs264 6) = true := by decide +kernel
lemma s264 : SubRefuteFrom 15978300 INP_ALL 6 := pS cs264 (bc s245 ball_nil) os264
abbrev Is265 := mI 7604061 263684 Lnil INP_ALL
abbrev fs265 (k : ℕ) (s : St) := !noptF 7604061 263684 7340377 0xffffffff 0 k s.ls s.pz s.ws
abbrev rs265 := mkR 0xffffffff 0 0 5 Is265
lemma cs265 : cS 7604061 263684 7340377 0xffffffff 0 0 5 Lnil = true := by decide +kernel
lemma os265 : rs265.all (fs265 5) = true := by decide +kernel
lemma s265 : SubRefuteFrom 7604061 INP_ALL 5 := pS cs265 ball_nil os265
abbrev Ls266 := [(87381,6),(183084,6),(3461133,6),(5591061,6),(9850917,6),(15978300,7),(7604061,6),(6657600,5)]
abbrev Is266 := mI 16244605 497156 Ls266 INP_ALL
abbrev fs266 (k : ℕ) (s : St) := !noptF 16244605 497156 15747449 0xffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs266 := mkR 0xffffffffffffffffffffffff 0x820820820820 0x8e28628a28a2 8 Is266
lemma cs266 : cS 16244605 497156 15747449 0xffffffffffffffffffffffff 0x820820820820 0x8e28628a28a2 8 Ls266 = true := by decide +kernel
lemma os266 : rs266.all (fs266 8) = true := by decide +kernel
lemma s266 : SubRefuteFrom 16244605 INP_ALL 8 := pS cs266 (bc s244 (bc s159 (bc s193 (bc s263 (bc s227 (bc s264 (bc s265 (bc s77 ball_nil)))))))) os266
lemma s267 : SubRefuteFrom 224694 INP_ALL 6 := tF (M' := 62415) (A' := (inpA 967)) [(16,17),(15,16),(12,17),(10,11),(9,10),(6,11),(4,5),(3,4),(0,5)] (by decide +kernel) s128_a967
lemma s230 : SubRefuteFrom 10383399 INP_ALL 6 := tF (M' := 62415) (A' := (inpA 967)) [(22,23),(21,23),(20,23),(18,23),(17,18),(16,20),(15,17),(12,17),(11,19),(10,23),(9,18),(8,20),(7,19),(6,23),(4,5),(3,5),(0,5)] (by decide +kernel) s128_a967
abbrev Ls268 := [(16244605,9),(224694,7),(10383399,7)]
abbrev Is268 := mI 16777215 1029766 Ls268 INP_ALL
abbrev fs268 (k : ℕ) (s : St) := !noptF 16777215 1029766 15747449 0xffffffffffffffffffffffffffffffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs268 := mkR 0xffffffffffffffffffffffffffffffffffff 0x20820 0x228a0 9 Is268
lemma cs268 : cS 16777215 1029766 15747449 0xffffffffffffffffffffffffffffffffffff 0x20820 0x228a0 9 Ls268 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os268 : rs268.all (fs268 9) = true := by decide +kernel
lemma s268 : SubRefuteFrom 16777215 INP_ALL 9 := pS cs268 (bc s266 (bc s267 (bc s230 ball_nil))) os268
lemma s231 : SubRefuteFrom 41886314496 INP_ALL 6 := tF (M' := 62415) (A' := (inpA 967)) [(34,35),(33,35),(31,32),(29,35),(28,31),(27,32),(26,30),(25,35),(24,31),(23,30),(22,32),(21,23),(18,23),(17,31),(16,35),(15,17),(12,17),(11,30),(10,32),(9,18),(8,20),(7,19),(6,23),(5,31),(4,35),(3,30),(2,32),(1,31),(0,35)] (by decide +kernel) s128_a967
lemma s232 : SubRefuteFrom 39738298405 INP_ALL 6 := tF (M' := 13958697805) (A' := (inpA 871)) [(34,35),(33,35),(30,35),(22,23),(21,23),(20,23),(19,20),(17,20),(16,23),(15,17),(13,18),(12,17),(11,20),(10,23),(9,18),(8,20),(7,23),(6,23),(4,5),(3,5),(0,5)] (by decide +kernel) s138_a871
abbrev Ls269 := [(49392315310,8),(41886314496,7),(39738298405,7),(13958697792,6),(13962104832,6)]
abbrev Is269 := mI 50478382063 6443414150 Ls269 INP_ALL
abbrev fs269 (k : ℕ) (s : St) := !noptF 50478382063 6443414150 44034967913 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs269 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e28a1 9 Is269
lemma cs269 : cS 50478382063 6443414150 44034967913 0xfffffffffffffffffffffffffffffffffffffff 0x20820820 0x238e28a1 9 Ls269 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os269 : rs269.all (fs269 9) = true := by decide +kernel
lemma s269 : SubRefuteFrom 50478382063 INP_ALL 9 := pS cs269 (bc s184 (bc s231 (bc s232 (bc s58 (bc s59 ball_nil))))) os269
lemma s269_a3055 : SR 50478382063 3055 9 := mS (by decide +kernel) s269
lemma s273 : SubRefuteFrom 59070447095 INP_ALL 9 := tF (M' := 50478382063) (A' := (inpA 3055)) [(33,34),(21,22),(15,16),(9,10),(3,4)] (by decide +kernel) s269_a3055
abbrev Ls274 := [(50163878830,8),(988286592,7)]
abbrev Is274 := mI 67628437438 6577194630 Ls274 (inpA 2047)
abbrev fs274 (k : ℕ) (s : St) := !noptF 67628437438 6577194630 61051242808 0xffffffffffffffffffffffffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs274 := mkR 0xffffffffffffffffffffffffffffffffffff 0x820 0x8a1 9 Is274
lemma cs274 : cS 67628437438 6577194630 61051242808 0xffffffffffffffffffffffffffffffffffff 0x820 0x8a1 9 Ls274 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os274 : rs274.all (fs274 9) = true := by decide +kernel
lemma s186_a2047 : SR 50163878830 2047 7 := mS (by decide +kernel) s186
lemma s274 : SR 67628437438 2047 9 := pS cs274 (bc s186_a2047 (bc s53 ball_nil)) os274
lemma s270 : SubRefuteFrom 57982283136 INP_ALL 6 := tF (M' := 62415) (A' := (inpA 967)) [(33,35),(31,32),(30,34),(29,35),(28,31),(27,32),(26,34),(25,35),(24,31),(23,32),(22,34),(21,35),(20,31),(19,32),(18,34),(17,31),(16,35),(15,16),(12,17),(11,34),(10,32),(9,10),(6,11),(5,31),(4,35),(3,34),(2,32),(1,31),(0,35)] (by decide +kernel) s128_a967
abbrev Ls275 := [(57982283136,7),(7633661959,7),(22548665685,7),(22900985877,7),(40349356069,7)]
abbrev Is275 := mI 59978776055 6459438214 Ls275 INP_ALL
abbrev fs275 (k : ℕ) (s : St) := !noptF 59978776055 6459438214 53519337841 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs275 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x228a28a2 9 Is275
lemma cs275 : cS 59978776055 6459438214 53519337841 0x3ffffffffffffffffffffffffffffffffffffff 0x20820820 0x228a28a2 9 Ls275 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os275 : rs275.all (fs275 9) = true := by decide +kernel
lemma s275 : SubRefuteFrom 59978776055 INP_ALL 9 := pS cs275 (bc s270 (bc s144 (bc s256 (bc s257 (bc s174 ball_nil))))) os275
lemma s156_a2775 : SR 721599211 2775 7 := mS (by decide +kernel) s156
lemma s277 : SubRefuteFrom 971480640 INP_ALL 7 := tF (M' := 721599211) (A' := (inpA 2775)) [(26,28),(25,28),(21,24),(20,23),(19,22),(18,24),(16,23),(14,18),(13,16),(12,16),(11,29),(10,21),(9,27),(8,22),(7,24),(6,28),(5,23),(4,18),(3,21),(2,22),(1,18),(0,22)] (by decide +kernel) s156_a2775
lemma s279 : SubRefuteFrom 323826880 INP_ALL 6 := tF (M' := 426088000) (A' := (inpA 1630)) [(26,27),(25,26),(22,28),(21,25),(20,21),(19,20),(18,24),(14,15),(13,14),(8,9),(7,8)] (by decide +kernel) s78_a1630
lemma s282 : SubRefuteFrom 460062747 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(32,34),(31,32),(30,31),(29,33),(28,33),(26,32),(24,27),(23,31),(22,30),(21,29),(20,26),(19,23),(18,20),(11,22),(10,11),(9,18),(8,10),(7,19),(6,21),(5,9),(4,8),(3,7),(2,6),(1,5),(0,2)] (by decide +kernel) s106_a2802
abbrev Ls283 := [(971480640,8),(323826880,7),(460062747,7),(732692523,7)]
abbrev Is283 := mI 1005567739 152024706 Ls283 INP_ALL
abbrev fs283 (k : ℕ) (s : St) := !noptF 1005567739 152024706 853543033 0xfffffffffffffffffffffffffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs283 := mkR 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x8a28a1 9 Is283
lemma cs283 : cS 1005567739 152024706 853543033 0xfffffffffffffffffffffffffffffffffffffff 0x820820 0x8a28a1 9 Ls283 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os283 : rs283.all (fs283 9) = true := by decide +kernel
lemma s283 : SubRefuteFrom 1005567739 INP_ALL 9 := pS cs283 (bc s277 (bc s279 (bc s282 (bc s222 ball_nil)))) os283
lemma s53_a1690 : SR 988286592 1690 6 := mS (by decide +kernel) s53
lemma s286 : SR 973082298 2047 6 := tF (M' := 988286592) (A' := (inpA 1690)) [(22,23),(21,22),(20,23),(19,22),(18,22),(17,21),(16,20),(15,19),(14,18),(13,17),(12,16),(8,15),(6,14),(5,13),(4,12),(3,8),(2,6),(1,2)] (by decide +kernel) s53_a1690
abbrev Ls287 := [(973082298,7),(704817834,6)]
abbrev Is287 := mI 973319866 134456962 Ls287 (inpA 2047)
abbrev fs287 (k : ℕ) (s : St) := !noptF 973319866 134456962 838862904 0x7fffffffffffffff 0x820 k s.ls s.pz s.ws
abbrev rs287 := mkR 0x7fffffffffffffff 0x820 0x860 7 Is287
lemma cs287 : cS 973319866 134456962 838862904 0x7fffffffffffffff 0x820 0x860 7 Ls287 = true := by decide +kernel
lemma os287 : rs287.all (fs287 7) = true := by decide +kernel
lemma s155_a2047 : SR 704817834 2047 5 := mS (by decide +kernel) s155
lemma s287 : SR 973319866 2047 7 := pS cs287 (bc s286 (bc s155_a2047 ball_nil)) os287
lemma s288 : SubRefuteFrom 369100182 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(30,32),(29,32),(28,29),(27,29),(26,31),(25,30),(24,29),(23,29),(22,27),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,11),(8,13),(7,12),(6,9),(5,11),(4,9),(3,6),(2,5),(1,3)] (by decide +kernel) s19_a1650
lemma s289 : SubRefuteFrom 637689894 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(30,32),(29,32),(27,28),(26,31),(25,30),(24,28),(23,28),(22,27),(21,24),(20,23),(19,22),(18,21),(17,20),(16,19),(15,18),(14,16),(13,15),(9,10),(8,10),(7,9),(6,8),(5,8),(4,7),(3,6),(2,4),(1,3)] (by decide +kernel) s19_a1650
lemma s290 : SubRefuteFrom 637692288 INP_ALL 3 := tF (M' := 27269529600) (A' := (inpA 1656)) [(33,34),(32,34),(31,33),(29,32),(27,28),(26,31),(25,30),(23,28),(21,22),(20,27),(19,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,16),(10,15),(9,12),(8,10),(7,9)] (by decide +kernel) s20_a1656
lemma s284 : SubRefuteFrom 838864050 INP_ALL 3 := tF (M' := 27269529600) (A' := (inpA 1656)) [(32,34),(31,33),(29,32),(28,31),(27,31),(26,31),(25,30),(23,27),(22,26),(21,26),(20,26),(19,24),(17,23),(16,22),(15,21),(14,20),(13,19),(12,18),(11,17),(10,16),(9,15),(8,14),(7,13),(6,12),(5,9),(4,8),(3,6),(2,3),(1,2)] (by decide +kernel) s20_a1656
abbrev Ls291 := [(224694,7),(216372,6),(369100182,5),(637689894,5),(637692288,4),(838864050,4)]
abbrev Is291 := mI 906194358 205958 Ls291 INP_ALL
abbrev fs291 (k : ℕ) (s : St) := !noptF 906194358 205958 905988400 0x7fffffffffffffff 0x820820820 k s.ls s.pz s.ws
abbrev rs291 := mkR 0x7fffffffffffffff 0x820820820 0x8e38a2860 7 Is291
lemma cs291 : cS 906194358 205958 905988400 0x7fffffffffffffff 0x820820820 0x8e38a2860 7 Ls291 = true := by decide +kernel
lemma os291 : rs291.all (fs291 7) = true := by decide +kernel
lemma s291 : SubRefuteFrom 906194358 INP_ALL 7 := pS cs291 (bc s267 (bc s245 (bc s288 (bc s289 (bc s290 (bc s284 ball_nil)))))) os291
abbrev Ls292 := [(973319866,8),(906194358,8),(771754926,7),(183084,6),(738377772,6)]
abbrev Is292 := mI 1040445374 134456966 Ls292 (inpA 2047)
abbrev fs292 (k : ℕ) (s : St) := !noptF 1040445374 134456966 905988408 0xfffffffffffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs292 := mkR 0xfffffffffffffffffffffffff 0x20820820 0x238e2861 9 Is292
lemma cs292 : cS 1040445374 134456966 905988408 0xfffffffffffffffffffffffff 0x20820820 0x238e2861 9 Ls292 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os292 : rs292.all (fs292 9) = true := by decide +kernel
lemma s161_a2047 : SR 738377772 2047 5 := mS (by decide +kernel) s161
lemma s159_a2047 : SR 183084 2047 5 := mS (by decide +kernel) s159
lemma s158_a2047 : SR 771754926 2047 6 := mS (by decide +kernel) s158
lemma s291_a2047 : SR 906194358 2047 7 := mS (by decide +kernel) s291
lemma s292 : SR 1040445374 2047 9 := pS cs292 (bc s287 (bc s291_a2047 (bc s158_a2047 (bc s159_a2047 (bc s161_a2047 ball_nil))))) os292
lemma s155_a2711 : SR 704817834 2711 5 := mS (by decide +kernel) s155
lemma s293 : SubRefuteFrom 596523200 INP_ALL 5 := tF (M' := 704817834) (A' := (inpA 2711)) [(26,27),(24,26),(22,23),(21,23),(20,23),(16,23),(15,19),(14,18),(12,19),(11,23),(10,11),(9,18),(8,19),(7,19),(5,11),(4,7),(3,6),(2,7),(1,7)] (by decide +kernel) s155_a2711
lemma s276 : SubRefuteFrom 698784320 INP_ALL 5 := tF (M' := 704817834) (A' := (inpA 2711)) [(24,25),(23,29),(22,29),(21,24),(20,29),(19,24),(18,27),(16,29),(15,27),(14,24),(13,15),(12,27),(11,29),(10,11),(9,24),(8,9),(7,27),(5,11),(4,9),(3,6),(2,9),(1,9)] (by decide +kernel) s155_a2711
lemma s294 : SubRefuteFrom 715827840 INP_ALL 5 := tF (M' := 704817834) (A' := (inpA 2711)) [(22,23),(20,23),(18,21),(16,23),(14,19),(12,21),(10,23),(8,19),(6,21),(5,23),(4,19),(3,21),(2,19),(1,19)] (by decide +kernel) s155_a2711
abbrev Ls295 := [(732695232,7),(596523200,6),(698784320,6),(715827840,6)]
abbrev Is295 := mI 732871360 151958144 Ls295 INP_ALL
abbrev fs295 (k : ℕ) (s : St) := !noptF 732871360 151958144 580913216 0xfffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs295 := mkR 0xfffffffffffffff 0x820820 0x861860 7 Is295
lemma cs295 : cS 732871360 151958144 580913216 0xfffffffffffffff 0x820820 0x861860 7 Ls295 = true := by decide +kernel
lemma os295 : rs295.all (fs295 7) = true := by decide +kernel
lemma s295 : SubRefuteFrom 732871360 INP_ALL 7 := pS cs295 (bc s240 (bc s293 (bc s276 (bc s294 ball_nil)))) os295
lemma s296 : SubRefuteFrom 11983680 INP_ALL 5 := tF (M' := 654473664) (A' := (inpA 2518)) [(28,29),(27,28),(24,26),(23,27),(22,26),(21,25),(20,24),(19,22),(18,19),(13,15),(7,9)] (by decide +kernel) s163_a2518
lemma s218 : SubRefuteFrom 783998976 INP_ALL 5 := tF (M' := 654473664) (A' := (inpA 2518)) [(24,27),(22,23),(19,23),(18,19),(16,21),(15,20),(12,15),(11,23),(10,19),(9,21),(8,20),(7,19),(6,21)] (by decide +kernel) s163_a2518
abbrev Ls297 := [(732871360,8),(732695232,7),(596523200,6),(698784320,6),(715827840,6),(11983680,6),(654473664,6),(783998976,6),(596379840,5),(698616384,5),(715655808,5)]
abbrev Is297 := mI 801045440 151958144 Ls297 (inpA 2047)
abbrev fs297 (k : ℕ) (s : St) := !noptF 801045440 151958144 649087296 0xfffffffffffffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rs297 := mkR 0xfffffffffffffffffffffffff 0x20820820820820820 0x249248e38e38e38a1 9 Is297
lemma cs297 : cS 801045440 151958144 649087296 0xfffffffffffffffffffffffff 0x20820820820820820 0x249248e38e38e38a1 9 Ls297 = true := by decide +kernel
abbrev Hx9 : List St := ((rs297.drop 0).take 1)
abbrev Cx9 : List St := (Hx9.flatMap (kidsL 801045440 0xfffffffffffffffffffffffff 0x20820820820820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx9 : Cx9.all (fs297 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx9 : Hx9.all (fun s => !isGoalW 151958144 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex9 : Hx9.all (fs297 9) = true := expand_refute 801045440 151958144 649087296 0xfffffffffffffffffffffffff 0x20820820820820820 6 Hx9 gx9 hx9
abbrev Hx10 : List St := ((rs297.drop 1).take 1)
abbrev Cx10 : List St := (Hx10.flatMap (kidsL 801045440 0xfffffffffffffffffffffffff 0x20820820820820820 8))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx10 : Cx10.all (fs297 8) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx10 : Hx10.all (fun s => !isGoalW 151958144 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex10 : Hx10.all (fs297 9) = true := expand_refute 801045440 151958144 649087296 0xfffffffffffffffffffffffff 0x20820820820820820 6 Hx10 gx10 hx10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js297_2 : ((rs297.drop 2).take 2).all (fs297 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js297_3 : (rs297.drop 4).all (fs297 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os297 : rs297.all (fs297 9) = true := all_first rs297 (fs297 9) 1 ex9 (all_next rs297 (fs297 9) 1 1 ex10 (all_next rs297 (fs297 9) 2 2 js297_2 js297_3))
lemma s49_a2047 : SR 698616384 2047 4 := mS (by decide +kernel) s49
lemma s46_a2047 : SR 596379840 2047 4 := mS (by decide +kernel) s46
lemma s218_a2047 : SR 783998976 2047 5 := mS (by decide +kernel) s218
lemma s163_a2047 : SR 654473664 2047 5 := mS (by decide +kernel) s163
lemma s296_a2047 : SR 11983680 2047 5 := mS (by decide +kernel) s296
lemma s294_a2047 : SR 715827840 2047 5 := mS (by decide +kernel) s294
lemma s276_a2047 : SR 698784320 2047 5 := mS (by decide +kernel) s276
lemma s293_a2047 : SR 596523200 2047 5 := mS (by decide +kernel) s293
lemma s240_a2047 : SR 732695232 2047 6 := mS (by decide +kernel) s240
lemma s295_a2047 : SR 732871360 2047 7 := mS (by decide +kernel) s295
lemma s297 : SR 801045440 2047 9 := pS cs297 (bc s295_a2047 (bc s240_a2047 (bc s293_a2047 (bc s276_a2047 (bc s294_a2047 (bc s296_a2047 (bc s163_a2047 (bc s218_a2047 (bc s46_a2047 (bc s49_a2047 (bc s52_a2047 ball_nil))))))))))) os297
lemma s45 : SubRefuteFrom 323749056 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(26,27),(25,26),(22,28),(21,25),(20,21),(19,20),(18,24),(8,9),(7,8)] (by decide +kernel) s18_a1626
abbrev Ls298 := [(323749056,6),(425985600,6)]
abbrev Is298 := mI 460064448 151783040 Ls298 (inpA 3071)
abbrev fs298 (k : ℕ) (s : St) := !noptF 460064448 151783040 308281408 0x7ffffffff 0x820 k s.ls s.pz s.ws
abbrev rs298 := mkR 0x7ffffffff 0x820 0x861 7 Is298
lemma cs298 : cS 460064448 151783040 308281408 0x7ffffffff 0x820 0x861 7 Ls298 = true := by decide +kernel
lemma os298 : rs298.all (fs298 7) = true := by decide +kernel
lemma s18_a3071 : SR 425985600 3071 5 := mS (by decide +kernel) s18
lemma s45_a3071 : SR 323749056 3071 5 := mS (by decide +kernel) s45
lemma s298 : SR 460064448 3071 7 := pS cs298 (bc s45_a3071 (bc s18_a3071 ball_nil)) os298
lemma s299 : SubRefuteFrom 425985625 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(32,34),(31,32),(29,31),(28,33),(27,31),(26,32),(25,29),(24,31),(23,31),(22,30),(21,29),(20,26),(19,25),(18,23),(17,20),(16,19),(15,17),(14,16),(13,15),(12,14),(11,27),(10,13),(9,27),(8,12),(7,9),(6,21),(5,11),(4,8),(3,7),(2,5),(1,2),(0,1)] (by decide +kernel) s106_a2802
lemma s300 : SubRefuteFrom 318768339 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(30,31),(29,32),(28,31),(27,30),(26,29),(25,27),(24,26),(13,15),(12,13),(11,14),(10,13),(9,11),(8,11),(7,12),(6,9),(5,11),(4,9),(3,8),(2,5),(1,3),(0,2)] (by decide +kernel) s58_a870
abbrev Ls301 := [(460064448,8),(425985625,7),(460062747,7),(318768339,6)]
abbrev Is301 := mI 460064475 151783042 Ls301 (inpA 3071)
abbrev fs301 (k : ℕ) (s : St) := !noptF 460064475 151783042 308281433 0xffffffffffffffff 0x820820 k s.ls s.pz s.ws
abbrev rs301 := mkR 0xffffffffffffffff 0x820820 0x8a1860 8 Is301
lemma cs301 : cS 460064475 151783042 308281433 0xffffffffffffffff 0x820820 0x8a1860 8 Ls301 = true := by decide +kernel
lemma os301 : rs301.all (fs301 8) = true := by decide +kernel
lemma s300_a3071 : SR 318768339 3071 5 := mS (by decide +kernel) s300
lemma s282_a3071 : SR 460062747 3071 6 := mS (by decide +kernel) s282
lemma s299_a3071 : SR 425985625 3071 6 := mS (by decide +kernel) s299
lemma s301 : SR 460064475 3071 8 := pS cs301 (bc s298 (bc s299_a3071 (bc s282_a3071 (bc s300_a3071 ball_nil)))) os301
lemma s304 : SubRefuteFrom 494143296 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(33,34),(32,34),(29,32),(28,33),(26,32),(25,28),(24,26),(23,31),(22,30),(21,29),(20,25),(19,23),(18,19),(11,26),(10,11),(9,27),(8,24),(7,24),(6,28)] (by decide +kernel) s106_a2802
lemma s190 : SubRefuteFrom 221511693 INP_ALL 5 := tF (M' := 13958697792) (A' := (inpA 870)) [(31,33),(29,32),(28,31),(27,30),(26,29),(25,28),(24,25),(21,27),(20,26),(19,27),(18,24),(17,26),(16,27),(15,24),(14,26),(13,27),(12,27),(9,18),(8,20),(7,9),(6,21),(5,8),(4,7),(3,6),(2,5),(1,4),(0,1)] (by decide +kernel) s58_a870
lemma s265_a1867 : SR 7604061 1867 5 := mS (by decide +kernel) s265
lemma s305 : SubRefuteFrom 357827925 INP_ALL 5 := tF (M' := 7604061) (A' := (inpA 1867)) [(27,28),(25,28),(23,26),(22,28),(21,22),(20,26),(19,24),(18,24),(17,20),(16,18),(15,20),(14,18),(13,20),(12,18),(11,20),(10,24),(9,18),(7,20),(5,20),(4,26),(3,20),(0,8)] (by decide +kernel) s265_a1867
abbrev Ls306 := [(425985625,7),(494143296,7),(218104653,6),(221511693,6),(469763868,6),(7604061,6),(357827925,6)]
abbrev Is306 := mI 494143325 151258628 Ls306 INP_ALL
abbrev fs306 (k : ℕ) (s : St) := !noptF 494143325 151258628 342884697 0xfffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs306 := mkR 0xfffffffffffffff 0x20820820820 0x228a28a2861 8 Is306
lemma cs306 : cS 494143325 151258628 342884697 0xfffffffffffffff 0x20820820820 0x228a28a2861 8 Ls306 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os306 : rs306.all (fs306 8) = true := by decide +kernel
lemma s306 : SubRefuteFrom 494143325 INP_ALL 8 := pS cs306 (bc s299 (bc s304 (bc s125 (bc s190 (bc s247 (bc s265 (bc s305 ball_nil))))))) os306
lemma s308 : SubRefuteFrom 391905303 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(33,34),(32,34),(30,32),(29,30),(28,33),(27,31),(26,32),(25,29),(24,27),(23,31),(22,30),(21,29),(20,27),(19,23),(18,21),(11,22),(10,11),(9,19),(8,10),(7,18),(6,20),(5,9),(4,8),(3,7),(2,6),(1,5),(0,3)] (by decide +kernel) s106_a2802
lemma s311 : SubRefuteFrom 391906752 INP_ALL 6 := tF (M' := 46892321472) (A' := (inpA 2802)) [(34,35),(32,34),(30,33),(29,31),(28,33),(27,29),(26,32),(25,30),(24,27),(23,31),(22,30),(21,29),(20,27),(19,23),(18,21),(11,20),(10,11),(9,19),(8,9),(7,18),(6,22)] (by decide +kernel) s106_a2802
lemma s188 : SubRefuteFrom 119275527 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(26,28),(25,27),(22,26),(21,25),(20,22),(19,21),(18,24),(8,10),(7,9),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s18_a1626
abbrev Ls312 := [(391905303,7),(391906752,7),(119275527,6),(323749056,6),(117440967,6),(318768339,6),(357827925,6),(369100182,5)]
abbrev Is312 := mI 391906775 17564806 Ls312 INP_ALL
abbrev fs312 (k : ℕ) (s : St) := !noptF 391906775 17564806 374341969 0x7fffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev rs312 := mkR 0x7fffffffffffffff 0x820820820820 0x8e28a28a2861 8 Is312
lemma cs312 : cS 391906775 17564806 374341969 0x7fffffffffffffff 0x820820820820 0x8e28a28a2861 8 Ls312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os312 : rs312.all (fs312 8) = true := by decide +kernel
lemma s312 : SubRefuteFrom 391906775 INP_ALL 8 := pS cs312 (bc s308 (bc s311 (bc s188 (bc s45 (bc s124 (bc s300 (bc s305 (bc s288 ball_nil)))))))) os312
lemma s313 : SR 5506389 3071 5 := tF (M' := 13962052416) (A' := (inpA 842)) [(31,33),(30,32),(29,32),(28,31),(27,30),(26,29),(25,28),(24,27),(23,26),(22,25),(21,24),(20,24),(19,24),(18,23),(17,23),(16,21),(15,19),(14,17),(13,16),(12,15),(11,14),(10,13),(9,18),(8,12),(7,12),(6,7),(5,11),(4,9),(3,7),(2,5),(1,3),(0,1)] (by decide +kernel) s8_a842
abbrev Ls314 := [(460064475,9),(494143325,9),(391906775,9),(460064448,8),(391905303,7),(5506389,6),(323749056,6),(318768339,6),(469763868,6)]
abbrev Is314 := mI 528222175 151783046 Ls314 (inpA 3071)
abbrev fs314 (k : ℕ) (s : St) := !noptF 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev rs314 := mkR 0x7ffffffffffffffffffffffff 0x20820820820820 0x249249238a1861 10 Is314
lemma cs314 : cS 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 0x20820820820820 0x249249238a1861 10 Ls314 = true := by decide +kernel
abbrev Hx11 : List St := ((rs314.drop 0).take 1)
abbrev Cx11 : List St := (Hx11.flatMap (kidsL 528222175 0x7ffffffffffffffffffffffff 0x20820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx11 : Cx11.all (fs314 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx11 : Hx11.all (fun s => !isGoalW 151783046 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex11 : Hx11.all (fs314 10) = true := expand_refute 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 0x20820820820820 7 Hx11 gx11 hx11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js314_1 : ((rs314.drop 1).take 1).all (fs314 10) = true := by decide +kernel
abbrev Hx12 : List St := ((rs314.drop 2).take 1)
abbrev Cx12 : List St := (Hx12.flatMap (kidsL 528222175 0x7ffffffffffffffffffffffff 0x20820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx12c_0 : (Cx12.take 15).all (fs314 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jx12c_1 : (Cx12.drop 15).all (fs314 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx12 : Cx12.all (fs314 9) = true := all_first Cx12 (fs314 9) 15 jx12c_0 jx12c_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx12 : Hx12.all (fun s => !isGoalW 151783046 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex12 : Hx12.all (fs314 10) = true := expand_refute 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 0x20820820820820 7 Hx12 gx12 hx12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js314_3 : ((rs314.drop 3).take 1).all (fs314 10) = true := by decide +kernel
abbrev Hx13 : List St := (rs314.drop 4)
abbrev Cx13 : List St := (Hx13.flatMap (kidsL 528222175 0x7ffffffffffffffffffffffff 0x20820820820820 9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx13 : Cx13.all (fs314 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx13 : Hx13.all (fun s => !isGoalW 151783046 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex13 : Hx13.all (fs314 10) = true := expand_refute 528222175 151783046 376439129 0x7ffffffffffffffffffffffff 0x20820820820820 7 Hx13 gx13 hx13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os314 : rs314.all (fs314 10) = true := all_first rs314 (fs314 10) 1 ex11 (all_next rs314 (fs314 10) 1 1 js314_1 (all_next rs314 (fs314 10) 2 1 ex12 (all_next rs314 (fs314 10) 3 1 js314_3 ex13)))
lemma s247_a3071 : SR 469763868 3071 5 := mS (by decide +kernel) s247
lemma s308_a3071 : SR 391905303 3071 6 := mS (by decide +kernel) s308
lemma s312_a3071 : SR 391906775 3071 8 := mS (by decide +kernel) s312
lemma s306_a3071 : SR 494143325 3071 8 := mS (by decide +kernel) s306
lemma s314 : SR 528222175 3071 10 := pS cs314 (bc s301 (bc s306_a3071 (bc s312_a3071 (bc s298 (bc s308_a3071 (bc s313 (bc s45_a3071 (bc s300_a3071 (bc s247_a3071 ball_nil))))))))) os314
abbrev Ls315 := [(528222175,11)]
abbrev Is315 := mI 1073483775 151783046 Ls315 (inpA 3071)
abbrev fs315 (k : ℕ) (s : St) := !noptF 1073483775 151783046 921700729 0x7fffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs315 := mkR 0x7fffffffffffffffffffffffffffffffff 0x20 0x20 11 Is315
lemma cs315 : cS 1073483775 151783046 921700729 0x7fffffffffffffffffffffffffffffffff 0x20 0x20 11 Ls315 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os315 : rs315.all (fs315 11) = true := by decide +kernel
lemma s315 : SR 1073483775 3071 11 := pS cs315 (bc s314 ball_nil) os315
abbrev Ls316 := [(66537905984,12)]
abbrev Is316 := mI 66537906045 4446459396 Ls316 (inpA 4091)
abbrev fs316 (k : ℕ) (s : St) := !noptF 66537906045 4446459396 62091446649 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs316 := mkR 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 12 Is316
lemma cs316 : cS 66537906045 4446459396 62091446649 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffff 0x20 0x20 12 Ls316 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os316 : rs316.all (fs316 12) = true := by decide +kernel
lemma s316 : SR 66537906045 4091 12 := pS cs316 (bc s98 ball_nil) os316
abbrev Ls321 := [(221512525,9)]
abbrev Is321 := mI 255591375 151782022 Ls321 (inpA 3839)
abbrev fs321 (k : ℕ) (s : St) := !noptF 255591375 151782022 103809353 0xffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs321 := mkR 0xffffffffffffffff 0x20 0x20 9 Is321
lemma cs321 : cS 255591375 151782022 103809353 0xffffffffffffffff 0x20 0x20 9 Ls321 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os321 : rs321.all (fs321 9) = true := by decide +kernel
lemma s321 : SR 255591375 3839 9 := pS cs321 (bc s320 ball_nil) os321
abbrev Is322 := mI 184550091 150995586 Lnil (inpA 3967)
abbrev fs322 (k : ℕ) (s : St) := !noptF 184550091 150995586 33554505 0xfffff 0 k s.ls s.pz s.ws
abbrev rs322 := mkR 0xfffff 0 0 6 Is322
lemma cs322 : cS 184550091 150995586 33554505 0xfffff 0 0 6 Lnil = true := by decide +kernel
lemma os322 : rs322.all (fs322 6) = true := by decide +kernel
lemma s322 : SR 184550091 3967 6 := pS cs322 ball_nil os322
lemma s322_a595 : SR 184550091 595 6 := mS (by decide +kernel) s322
lemma s329 : SR 11995710144 3967 6 := tF (M' := 184550091) (A' := (inpA 595)) [(32,33),(30,33),(29,30),(28,31),(26,33),(23,30),(22,31),(21,33),(20,30),(19,31),(18,33),(17,30),(16,31),(15,33),(14,30),(13,31),(12,33),(11,30),(10,31),(8,33),(5,30),(4,31),(3,33),(2,30),(1,31),(0,30)] (by decide +kernel) s322_a595
lemma s330 : SR 11998593024 3967 6 := tF (M' := 184550091) (A' := (inpA 595)) [(32,33),(29,33),(28,31),(26,30),(24,27),(23,33),(22,31),(20,30),(18,21),(17,33),(16,31),(15,18),(14,30),(13,19),(12,21),(11,33),(10,31),(9,18),(8,30),(7,19),(6,21),(5,33),(4,31),(3,30),(2,33),(1,31),(0,33)] (by decide +kernel) s322_a595
abbrev Ls331 := [(11995710144,7),(11998593024,7),(187433664,6)]
abbrev Is331 := mI 11998593728 2299265664 Ls331 (inpA 3967)
abbrev fs331 (k : ℕ) (s : St) := !noptF 11998593728 2299265664 9699328064 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs331 := mkR 0x7ffffffff 0x20820 0x22861 8 Is331
lemma cs331 : cS 11998593728 2299265664 9699328064 0x7ffffffff 0x20820 0x22861 8 Ls331 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os331 : rs331.all (fs331 8) = true := by decide +kernel
lemma s239_a3967 : SR 187433664 3967 5 := mS (by decide +kernel) s239
lemma s331 : SR 11998593728 3967 8 := pS cs331 (bc s329 (bc s330 (bc s239_a3967 ball_nil))) os331
lemma s331_a634 : SR 11998593728 634 8 := mS (by decide +kernel) s331
lemma s324 : SR 187433675 3967 8 := tF (M' := 11998593728) (A' := (inpA 634)) [(32,33),(30,32),(29,32),(28,31),(26,30),(23,29),(22,28),(20,26),(17,23),(16,22),(15,20),(14,17),(13,16),(12,15),(11,14),(10,13),(8,12),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] (by decide +kernel) s331_a634
abbrev Ls325 := [(187433675,9)]
abbrev Is325 := mI 255591375 151782022 Ls325 (inpA 3967)
abbrev fs325 (k : ℕ) (s : St) := !noptF 255591375 151782022 103809353 0xffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs325 := mkR 0xffffffffffffffff 0x20 0x20 9 Is325
lemma cs325 : cS 255591375 151782022 103809353 0xffffffffffffffff 0x20 0x20 9 Ls325 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os325 : rs325.all (fs325 9) = true := by decide +kernel
lemma s325 : SR 255591375 3967 9 := pS cs325 (bc s324 ball_nil) os325
lemma s240_a2778 : SR 732695232 2778 6 := mS (by decide +kernel) s240
lemma s327 : SubRefuteFrom 255591360 INP_ALL 6 := tF (M' := 732695232) (A' := (inpA 2778)) [(28,29),(26,28),(22,23),(20,22),(10,11),(8,10)] (by decide +kernel) s240_a2778
lemma s122 : SubRefuteFrom 184550091 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(26,28),(25,26),(20,22),(19,21),(18,24),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,24),(9,27),(8,13),(7,12),(6,25),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] (by decide +kernel) s18_a1626
lemma s123 : SubRefuteFrom 234881934 INP_ALL 5 := tF (M' := 425985600) (A' := (inpA 1626)) [(26,28),(25,26),(24,26),(22,26),(21,25),(20,22),(19,21),(18,27),(17,20),(16,19),(15,18),(14,17),(13,16),(12,15),(11,14),(10,11),(9,10),(8,13),(7,12),(5,11),(4,10),(3,6),(2,5),(1,4)] (by decide +kernel) s18_a1626
lemma s309 : SubRefuteFrom 119275968 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(33,34),(32,34),(31,33),(29,32),(28,30),(27,28),(26,31),(25,30),(24,27),(23,29),(22,28),(21,27),(20,23),(19,22),(18,21),(10,24),(9,18),(8,10),(7,9)] (by decide +kernel) s19_a1650
lemma s302 : SubRefuteFrom 221512512 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(32,34),(31,33),(29,32),(28,30),(26,31),(25,30),(23,29),(22,28),(21,25),(20,23),(19,22),(18,19),(10,18),(9,24),(8,10)] (by decide +kernel) s19_a1650
lemma s326 : SubRefuteFrom 238551936 INP_ALL 4 := tF (M' := 27262977600) (A' := (inpA 1650)) [(32,34),(31,33),(30,31),(29,32),(28,30),(27,30),(26,31),(25,30),(24,27),(23,29),(22,28),(21,24),(20,23),(19,22),(10,19),(9,25),(8,10),(7,25),(6,25)] (by decide +kernel) s19_a1650
abbrev LF328_4 := [(251659215,8),(255590415,8),(255591360,7),(119275527,6),(184550091,6),(187432971,6),(234881934,6),(187433664,6),(117440967,6),(218104653,6),(221511693,6),(238551054,6),(119275968,5),(221512512,5),(238551936,5)]
abbrev IF328_4 := mI 255591375 151782022 LF328_4 INP_ALL
abbrev fF328_4 (k : ℕ) (s : St) := !noptF 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820820820820820 k s.ls s.pz s.ws
abbrev rF328_4 : List St := (IF328_4.sublists.filter (fun l => reqIn 255591375 [2181570690,4363141380] l && okRoot 0xffffffffffffffff 0x20820820820820820820820 0x249248e38e38e38e38e2861 9 l)).map (fun l => ⟨0, Nat.sub 0x249248e38e38e38e38e2861 (sumC l), l⟩)
lemma cF328_4 : cS 255591375 151782022 103809353 0xffffffffffffffff 0x20820820820820820820820 0x249248e38e38e38e38e2861 9 LF328_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_0 : (rF328_4.take 3).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_1 : ((rF328_4.drop 3).take 1).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_2 : ((rF328_4.drop 4).take 1).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_3 : ((rF328_4.drop 5).take 1).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_4 : ((rF328_4.drop 6).take 1).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_5 : ((rF328_4.drop 7).take 1).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_6 : ((rF328_4.drop 8).take 3).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_7 : ((rF328_4.drop 11).take 3).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jF328_4_8 : (rF328_4.drop 14).all (fF328_4 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oF328_4 : rF328_4.all (fF328_4 9) = true := all_first rF328_4 (fF328_4 9) 3 jF328_4_0 (all_next rF328_4 (fF328_4 9) 3 1 jF328_4_1 (all_next rF328_4 (fF328_4 9) 4 1 jF328_4_2 (all_next rF328_4 (fF328_4 9) 5 1 jF328_4_3 (all_next rF328_4 (fF328_4 9) 6 1 jF328_4_4 (all_next rF328_4 (fF328_4 9) 7 1 jF328_4_5 (all_next rF328_4 (fF328_4 9) 8 3 jF328_4_6 (all_next rF328_4 (fF328_4 9) 11 3 jF328_4_7 jF328_4_8)))))))
lemma F328_4 : RootFree 255591375 INP_ALL 9 [2181570690,4363141380] := prove_rootFreeS cF328_4 (bc s126 (bc s192 (bc s327 (bc s188 (bc s122 (bc s189 (bc s123 (bc s239 (bc s124 (bc s125 (bc s190 (bc s191 (bc s309 (bc s302 (bc s326 ball_nil))))))))))))))) oF328_4
lemma t328_2 : RootFree 255591375 INP_ALL 9 [4363141380] := rootFree_split 2181570690 (by decide +kernel) (rootFree_of_subRefuteFrom _ s325) F328_4
lemma t328_0 : RootFree 255591375 INP_ALL 9 [] := rootFree_split 4363141380 (by decide +kernel) (rootFree_of_subRefuteFrom _ s321) t328_2
lemma s328 : SubRefuteFrom 255591375 INP_ALL 9 := subRefuteFrom_of_rootFree t328_0
lemma s332 : SR 1835463 3967 4 := tF (M' := 10918464) (A' := (inpA 2634)) [(22,23),(21,22),(20,22),(19,21),(16,17),(15,19),(14,16),(13,15),(12,14),(11,18),(10,14),(9,18),(8,13),(7,12),(6,9),(5,11),(4,10),(3,9),(2,5),(1,4),(0,3)] (by decide +kernel) s62_a2634
lemma s333 : SR 2884299 3967 4 := tF (M' := 10918464) (A' := (inpA 2634)) [(22,23),(20,22),(19,20),(16,17),(15,19),(14,16),(13,15),(10,14),(9,18),(8,13),(7,12),(5,11),(4,10),(3,8),(2,5),(1,4),(0,2)] (by decide +kernel) s62_a2634
lemma s334 : SR 3670926 3967 4 := tF (M' := 10918464) (A' := (inpA 2634)) [(22,23),(21,22),(20,22),(19,20),(18,20),(17,19),(16,17),(15,16),(14,16),(13,15),(11,20),(10,14),(9,11),(8,13),(7,12),(6,8),(5,11),(4,10),(3,6),(2,5),(1,4)] (by decide +kernel) s62_a2634
abbrev Ls335 := [(1835463,5),(2884299,5),(3670926,5)]
abbrev Is335 := mI 3933135 787078 Ls335 (inpA 3967)
abbrev fs335 (k : ℕ) (s : St) := !noptF 3933135 787078 3146057 0xfffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs335 := mkR 0xfffffffff 0x20820 0x228a2 7 Is335
lemma cs335 : cS 3933135 787078 3146057 0xfffffffff 0x20820 0x228a2 7 Ls335 = true := by decide +kernel
lemma os335 : rs335.all (fs335 7) = true := by decide +kernel
lemma s335 : SR 3933135 3967 7 := pS cs335 (bc s332 (bc s333 (bc s334 ball_nil))) os335
lemma s335_a843 : SR 3933135 843 7 := mS (by decide +kernel) s335
lemma s339 : SR 16110060480 3967 7 := tF (M' := 3933135) (A' := (inpA 843)) [(31,33),(30,32),(29,31),(28,30),(27,33),(26,32),(25,31),(24,30),(23,33),(22,32),(21,30),(20,33),(19,31),(18,32),(17,19),(16,21),(15,20),(14,18),(13,19),(12,21),(11,20),(10,18),(9,18),(8,21),(7,19),(6,20),(5,7),(4,8),(3,6),(2,9),(1,7),(0,8)] (by decide +kernel) s335_a843
lemma s204 : SubRefuteFrom 7518027783 INP_ALL 4 := tF (M' := 6657600) (A' := (inpA 1614)) [(30,31),(29,32),(28,30),(27,31),(26,32),(25,30),(24,31),(23,32),(22,30),(21,31),(20,31),(19,32),(17,19),(16,31),(15,32),(14,19),(13,19),(12,19),(10,32),(9,10),(8,10),(7,9),(6,20),(5,8),(4,7),(3,6),(2,5),(1,4),(0,3)] (by decide +kernel) s77_a1614
lemma s340 : SR 11814043659 3967 3 := tF (M' := 44023585344) (A' := (inpA 2658)) [(34,35),(33,34),(32,34),(31,32),(21,31),(20,31),(18,19),(17,31),(16,18),(15,19),(14,18),(13,18),(12,18),(11,30),(10,11),(9,18),(8,10),(7,9),(6,8),(5,8),(4,7),(3,6),(2,5),(1,4),(0,2)] (by decide +kernel) s63_a2658
abbrev Ls341 := [(3933135,8),(16110060480,8),(7518027783,5),(15032386446,5),(11814043659,4)]
abbrev Is341 := mI 16110060495 6443238022 Ls341 (inpA 3967)
abbrev fs341 (k : ℕ) (s : St) := !noptF 16110060495 6443238022 9666822473 0xffffffffffffffff 0x20820820 k s.ls s.pz s.ws
abbrev rs341 := mkR 0xffffffffffffffff 0x20820820 0x248e3820 8 Is341
lemma cs341 : cS 16110060495 6443238022 9666822473 0xffffffffffffffff 0x20820820 0x248e3820 8 Ls341 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os341 : rs341.all (fs341 8) = true := by decide +kernel
lemma s140_a3967 : SR 15032386446 3967 4 := mS (by decide +kernel) s140
lemma s204_a3967 : SR 7518027783 3967 4 := mS (by decide +kernel) s204
lemma s341 : SR 16110060495 3967 8 := pS cs341 (bc s335 (bc s339 (bc s204_a3967 (bc s140_a3967 (bc s340 ball_nil))))) os341
abbrev Ls342 := [(11998593728,9),(187433675,9),(16110060495,9),(7635468295,7),(15267267470,7),(117440967,6),(238551054,6)]
abbrev Is342 := mI 16361718735 6594232966 Ls342 (inpA 3967)
abbrev fs342 (k : ℕ) (s : St) := !noptF 16361718735 6594232966 9767485769 0xfffffffffffffffffffffffff 0x20820820820 k s.ls s.pz s.ws
abbrev rs342 := mkR 0xfffffffffffffffffffffffff 0x20820820820 0x249238e1861 10 Is342
lemma cs342 : cS 16361718735 6594232966 9767485769 0xfffffffffffffffffffffffff 0x20820820820 0x249238e1861 10 Ls342 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os342 : rs342.all (fs342 10) = true := by decide +kernel
lemma s191_a3967 : SR 238551054 3967 5 := mS (by decide +kernel) s191
lemma s124_a3967 : SR 117440967 3967 5 := mS (by decide +kernel) s124
lemma s185_a3967 : SR 15267267470 3967 6 := mS (by decide +kernel) s185
lemma s234_a3967 : SR 7635468295 3967 6 := mS (by decide +kernel) s234
lemma s342 : SR 16361718735 3967 10 := pS cs342 (bc s331 (bc s324 (bc s341 (bc s234_a3967 (bc s185_a3967 (bc s124_a3967 (bc s191_a3967 ball_nil))))))) os342
abbrev Ls343 := [(16361718735,11)]
abbrev Is343 := mI 33814218719 6594233990 Ls343 (inpA 3967)
abbrev fs343 (k : ℕ) (s : St) := !noptF 33814218719 6594233990 27219984729 0x3ffffffffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs343 := mkR 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 11 Is343
lemma cs343 : cS 33814218719 6594233990 27219984729 0x3ffffffffffffffffffffffffffffffffffffff 0x20 0x20 11 Ls343 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os343 : rs343.all (fs343 11) = true := by decide +kernel
lemma s343 : SR 33814218719 3967 11 := pS cs343 (bc s342 ball_nil) os343
abbrev Is344 := mI 184594443 151040002 Lnil (inpA 3967)
abbrev fs344 (k : ℕ) (s : St) := !noptF 184594443 151040002 33554441 0x3ffff 0 k s.ls s.pz s.ws
abbrev rs344 := mkR 0x3ffff 0 0 5 Is344
lemma cs344 : cS 184594443 151040002 33554441 0x3ffff 0 0 5 Lnil = true := by decide +kernel
lemma os344 : rs344.all (fs344 5) = true := by decide +kernel
lemma s344 : SR 184594443 3967 5 := pS cs344 ball_nil os344
abbrev Is345 := mI 184595136 151040640 Lnil (inpA 3967)
abbrev fs345 (k : ℕ) (s : St) := !noptF 184595136 151040640 33554496 0x3fff 0 k s.ls s.pz s.ws
abbrev rs345 := mkR 0x3fff 0 0 5 Is345
lemma cs345 : cS 184595136 151040640 33554496 0x3fff 0 0 5 Lnil = true := by decide +kernel
lemma os345 : rs345.all (fs345 5) = true := by decide +kernel
lemma s345 : SR 184595136 3967 5 := pS cs345 ball_nil os345
abbrev Ls346 := [(184550091,7),(184594443,6),(184595136,6)]
abbrev Is346 := mI 184595147 151040642 Ls346 (inpA 3967)
abbrev fs346 (k : ℕ) (s : St) := !noptF 184595147 151040642 33554505 0xffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs346 := mkR 0xffffffff 0x20820 0x21860 7 Is346
lemma cs346 : cS 184595147 151040642 33554505 0xffffffff 0x20820 0x21860 7 Ls346 = true := by decide +kernel
lemma os346 : rs346.all (fs346 7) = true := by decide +kernel
lemma s346 : SR 184595147 3967 7 := pS cs346 (bc s322 (bc s344 (bc s345 ball_nil))) os346
lemma s347 : SubRefuteFrom 58254 INP_ALL 4 := tF (M' := 6657600) (A' := (inpA 1614)) [(21,22),(20,22),(19,21),(18,20),(17,20),(16,18),(14,19),(13,18),(12,15),(11,17),(10,15),(8,16),(7,12),(5,11),(4,10),(3,6),(2,5),(1,4)] (by decide +kernel) s77_a1614
abbrev Ls348 := [(234881934,6),(234938382,6),(58254,5)]
abbrev Is348 := mI 234939278 134259334 Ls348 (inpA 3967)
abbrev fs348 (k : ℕ) (s : St) := !noptF 234939278 134259334 100679944 0x7ffffffff 0x20820 k s.ls s.pz s.ws
abbrev rs348 := mkR 0x7ffffffff 0x20820 0x21820 6 Is348
lemma cs348 : cS 234939278 134259334 100679944 0x7ffffffff 0x20820 0x21820 6 Ls348 = true := by decide +kernel
lemma os348 : rs348.all (fs348 6) = true := by decide +kernel
lemma s347_a3967 : SR 58254 3967 4 := mS (by decide +kernel) s347
lemma s132_a3967 : SR 234938382 3967 5 := mS (by decide +kernel) s132
lemma s123_a3967 : SR 234881934 3967 5 := mS (by decide +kernel) s123
lemma s348 : SR 234939278 3967 6 := pS cs348 (bc s123_a3967 (bc s132_a3967 (bc s347_a3967 ball_nil))) os348
abbrev Is349 := mI 117469632 16789632 Lnil (inpA 3967)
abbrev fs349 (k : ℕ) (s : St) := !noptF 117469632 16789632 100680000 0xfffff 0 k s.ls s.pz s.ws
abbrev rs349 := mkR 0xfffff 0 0 5 Is349
lemma cs349 : cS 117469632 16789632 100680000 0xfffff 0 0 5 Lnil = true := by decide +kernel
lemma os349 : rs349.all (fs349 5) = true := by decide +kernel
lemma s349 : SR 117469632 3967 5 := pS cs349 ball_nil os349
abbrev Ls350 := [(184595147,8),(184550091,7),(62415,7),(234939278,7),(184595136,6),(117469632,6),(117469191,6),(234881934,6),(234938382,6),(117440967,6),(58254,5)]
abbrev Is350 := mI 251720655 151040646 Ls350 (inpA 3967)
abbrev fs350 (k : ℕ) (s : St) := !noptF 251720655 151040646 100680009 0x7fffffffffffffff 0x20820820820820820 k s.ls s.pz s.ws
abbrev rs350 := mkR 0x7fffffffffffffff 0x20820820820820820 0x248e38e38e38a28a1 9 Is350
lemma cs350 : cS 251720655 151040646 100680009 0x7fffffffffffffff 0x20820820820820820 0x248e38e38e38a28a1 9 Ls350 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js350_0 : (rs350.take 3).all (fs350 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma js350_1 : (rs350.drop 3).all (fs350 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os350 : rs350.all (fs350 9) = true := all_first rs350 (fs350 9) 3 js350_0 js350_1
lemma s131_a3967 : SR 117469191 3967 5 := mS (by decide +kernel) s131
lemma s128_a3967 : SR 62415 3967 6 := mS (by decide +kernel) s128
lemma s350 : SR 251720655 3967 9 := pS cs350 (bc s346 (bc s322 (bc s128_a3967 (bc s348 (bc s345 (bc s349 (bc s131_a3967 (bc s123_a3967 (bc s132_a3967 (bc s124_a3967 (bc s347_a3967 ball_nil))))))))))) os350
abbrev Ls351 := [(251720655,10)]
abbrev Is351 := mI 788724719 151171718 Ls351 (inpA 3967)
abbrev fs351 (k : ℕ) (s : St) := !noptF 788724719 151171718 637553001 0xfffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs351 := mkR 0xfffffffffffffffffffffffff 0x20 0x20 10 Is351
lemma cs351 : cS 788724719 151171718 637553001 0xfffffffffffffffffffffffff 0x20 0x20 10 Ls351 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os351 : rs351.all (fs351 10) = true := by decide +kernel
lemma s351 : SR 788724719 3967 10 := pS cs351 (bc s350 ball_nil) os351
abbrev Ls352 := [(49085340480,11)]
abbrev Is352 := mI 49085340525 4446392836 Ls352 (inpA 4091)
abbrev fs352 (k : ℕ) (s : St) := !noptF 49085340525 4446392836 44638947689 0x7fffffffffffffffffffffffffffffffff 0x20 k s.ls s.pz s.ws
abbrev rs352 := mkR 0x7fffffffffffffffffffffffffffffffff 0x20 0x20 11 Is352
lemma cs352 : cS 49085340525 4446392836 44638947689 0x7fffffffffffffffffffffffffffffffff 0x20 0x20 11 Ls352 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma os352 : rs352.all (fs352 11) = true := by decide +kernel
lemma s352 : SR 49085340525 4091 11 := pS cs352 (bc s76 ball_nil) os352
abbrev LM2014 := [(66537905984,13)]
lemma cM2014 : cS 68719476735 6594475654 62125001081 M0 0x20 0x20 13 LM2014 = true := by decide +kernel
abbrev IM2014 := mI 68719476735 6594475654 LM2014 (inpA 2014)
lemma s43_a2014 : SR 66537905984 2014 12 := mS (by decide +kernel) s43
lemma oM2014 : okE 0x20 0x20 IM2014 = true := by decide +kernel
lemma tM2014 : RF 2014 := pE cM2014 (bc s43_a2014 ball_nil) oM2014
abbrev LM2015 := [(31632774976,12)]
lemma cM2015 : cS 68719476735 6594475654 62125001081 M0 0x20 0x21 13 LM2015 = true := by decide +kernel
abbrev IM2015 := mI 68719476735 6594475654 LM2015 (inpA 2015)
lemma s22_a2015 : SR 31632774976 2015 11 := mS (by decide +kernel) s22
lemma oM2015 : okE 0x20 0x21 IM2015 = true := by decide +kernel
lemma tM2015 : RF 2015 := pE cM2015 (bc s22_a2015 ball_nil) oM2015
abbrev LM2031 := [(1005326016,10)]
lemma cM2031 : cS 68719476735 6594475654 62125001081 M0 0x20 0x23 13 LM2031 = true := by decide +kernel
abbrev IM2031 := mI 68719476735 6594475654 LM2031 (inpA 2031)
lemma oM2031 : okE 0x20 0x23 IM2031 = true := by decide +kernel
lemma tM2031 : RF 2031 := pE cM2031 (bc s54 ball_nil) oM2031
abbrev LM2039 := [(1005326075,11)]
lemma cM2039 : cS 68719476735 6594475654 62125001081 M0 0x20 0x22 13 LM2039 = true := by decide +kernel
abbrev IM2039 := mI 68719476735 6594475654 LM2039 (inpA 2039)
lemma oM2039 : okE 0x20 0x22 IM2039 = true := by decide +kernel
lemma tM2039 : RF 2039 := pE cM2039 (bc s57 ball_nil) oM2039
abbrev LM2043 := [(66537905984,12)]
lemma cM2043 : cS 68719476735 6594475654 62125001081 M0 0x20 0x21 13 LM2043 = true := by decide +kernel
abbrev IM2043 := mI 68719476735 6594475654 LM2043 (inpA 2043)
lemma s98_a2043 : SR 66537905984 2043 11 := mS (by decide +kernel) s98
lemma oM2043 : okE 0x20 0x21 IM2043 = true := by decide +kernel
lemma tM2043 : RF 2043 := pE cM2043 (bc s98_a2043 ball_nil) oM2043
abbrev LM2045 := [(51266718703,12)]
lemma cM2045 : cS 68719476735 6594475654 62125001081 M0 0x20 0x21 13 LM2045 = true := by decide +kernel
abbrev IM2045 := mI 68719476735 6594475654 LM2045 (inpA 2045)
lemma oM2045 : okE 0x20 0x21 IM2045 = true := by decide +kernel
lemma tM2045 : RF 2045 := pE cM2045 (bc s114 ball_nil) oM2045
abbrev LM2046 := [(1006882620,10)]
lemma cM2046 : cS 68719476735 6594475654 62125001081 M0 0x20 0x23 13 LM2046 = true := by decide +kernel
abbrev IM2046 := mI 68719476735 6594475654 LM2046 (inpA 2046)
lemma s121_a2046 : SR 1006882620 2046 9 := mS (by decide +kernel) s121
lemma oM2046 : okE 0x20 0x23 IM2046 = true := by decide +kernel
lemma tM2046 : RF 2046 := pE cM2046 (bc s121_a2046 ball_nil) oM2046
abbrev LM2047 := [(51254590447,11),(51266908207,11),(51266718703,11),(66521915261,11),(16777215,10),(50478382063,10),(59070447095,10),(67628437438,10),(59978776055,10),(1005567739,10),(1040445374,10),(801045440,10)]
lemma cM2047 : cS 68719476735 6594475654 62125001081 M0 0x820820820820820820 0x8e38e38e38e38a28a2 13 LM2047 = true := by decide +kernel
abbrev IM2047 := mI 68719476735 6594475654 LM2047 (inpA 2047)
lemma s283_a2047 : SR 1005567739 2047 9 := mS (by decide +kernel) s283
lemma s275_a2047 : SR 59978776055 2047 9 := mS (by decide +kernel) s275
lemma s273_a2047 : SR 59070447095 2047 9 := mS (by decide +kernel) s273
lemma s269_a2047 : SR 50478382063 2047 9 := mS (by decide +kernel) s269
lemma s268_a2047 : SR 16777215 2047 9 := mS (by decide +kernel) s268
lemma s262_a2047 : SR 66521915261 2047 10 := mS (by decide +kernel) s262
lemma s243_a2047 : SR 51266718703 2047 10 := mS (by decide +kernel) s243
lemma s236_a2047 : SR 51266908207 2047 10 := mS (by decide +kernel) s236
lemma s187_a2047 : SR 51254590447 2047 10 := mS (by decide +kernel) s187
abbrev fM2047 (k : ℕ) (s : St) := !noptF 68719476735 6594475654 62125001081 M0 0x820820820820820820 k s.ls s.pz s.ws
abbrev KM2047 : List St := kidsL 68719476735 M0 0x820820820820820820 12 ⟨0, Nat.sub 0x8e38e38e38e38a28a2 (sumC IM2047), IM2047⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_0 : (KM2047.take 2).all (fM2047 12) = true := by decide +kernel
abbrev Hx14 : List St := ((KM2047.drop 2).take 1)
abbrev Cx14 : List St := (Hx14.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx14 : Cx14.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx14 : Hx14.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex14 : Hx14.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx14 gx14 hx14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_2 : ((KM2047.drop 3).take 4).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_3 : ((KM2047.drop 7).take 1).all (fM2047 12) = true := by decide +kernel
abbrev Hx15 : List St := ((KM2047.drop 8).take 1)
abbrev Cx15 : List St := (Hx15.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx15 : Cx15.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx15 : Hx15.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex15 : Hx15.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx15 gx15 hx15
abbrev Hx16 : List St := ((KM2047.drop 9).take 1)
abbrev Cx16 : List St := (Hx16.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
abbrev Hx17 : List St := Cx16
abbrev Cx17 : List St := (Hx17.flatMap (kidsL 68719476735 M0 0x820820820820820820 10))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx17 : Cx17.all (fM2047 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx17 : Hx17.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex17 : Hx17.all (fM2047 11) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 8 Hx17 gx17 hx17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx16 : Cx16.all (fM2047 11) = true := ex17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx16 : Hx16.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex16 : Hx16.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx16 gx16 hx16
abbrev Hx18 : List St := ((KM2047.drop 10).take 1)
abbrev Cx18 : List St := (Hx18.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx18 : Cx18.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx18 : Hx18.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex18 : Hx18.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx18 gx18 hx18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_7 : ((KM2047.drop 11).take 1).all (fM2047 12) = true := by decide +kernel
abbrev Hx19 : List St := ((KM2047.drop 12).take 1)
abbrev Cx19 : List St := (Hx19.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx19 : Cx19.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx19 : Hx19.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex19 : Hx19.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx19 gx19 hx19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_9 : ((KM2047.drop 13).take 1).all (fM2047 12) = true := by decide +kernel
abbrev Hx20 : List St := ((KM2047.drop 14).take 1)
abbrev Cx20 : List St := (Hx20.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx20 : Cx20.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx20 : Hx20.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex20 : Hx20.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx20 gx20 hx20
abbrev Hx21 : List St := ((KM2047.drop 15).take 1)
abbrev Cx21 : List St := (Hx21.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx21 : Cx21.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx21 : Hx21.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex21 : Hx21.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx21 gx21 hx21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_12 : ((KM2047.drop 16).take 3).all (fM2047 12) = true := by decide +kernel
abbrev Hx22 : List St := ((KM2047.drop 19).take 1)
abbrev Cx22 : List St := (Hx22.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx22 : Cx22.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx22 : Hx22.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex22 : Hx22.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx22 gx22 hx22
abbrev Hx23 : List St := ((KM2047.drop 20).take 1)
abbrev Cx23 : List St := (Hx23.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx23 : Cx23.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx23 : Hx23.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex23 : Hx23.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx23 gx23 hx23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_15 : ((KM2047.drop 21).take 1).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_16 : ((KM2047.drop 22).take 4).all (fM2047 12) = true := by decide +kernel
abbrev Hx24 : List St := ((KM2047.drop 26).take 1)
abbrev Cx24 : List St := (Hx24.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx24 : Cx24.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx24 : Hx24.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex24 : Hx24.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx24 gx24 hx24
abbrev Hx25 : List St := ((KM2047.drop 27).take 1)
abbrev Cx25 : List St := (Hx25.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx25 : Cx25.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx25 : Hx25.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex25 : Hx25.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx25 gx25 hx25
abbrev Hx26 : List St := ((KM2047.drop 28).take 1)
abbrev Cx26 : List St := (Hx26.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx26 : Cx26.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx26 : Hx26.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex26 : Hx26.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx26 gx26 hx26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_20 : ((KM2047.drop 29).take 1).all (fM2047 12) = true := by decide +kernel
abbrev Hx27 : List St := ((KM2047.drop 30).take 1)
abbrev Cx27 : List St := (Hx27.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx27 : Cx27.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx27 : Hx27.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex27 : Hx27.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx27 gx27 hx27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_22 : ((KM2047.drop 31).take 6).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_23 : ((KM2047.drop 37).take 5).all (fM2047 12) = true := by decide +kernel
abbrev Hx28 : List St := ((KM2047.drop 42).take 1)
abbrev Cx28 : List St := (Hx28.flatMap (kidsL 68719476735 M0 0x820820820820820820 11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma hx28 : Cx28.all (fM2047 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gx28 : Hx28.all (fun s => !isGoalW 6594475654 s.ws) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ex28 : Hx28.all (fM2047 12) = true := expand_refute 68719476735 6594475654 62125001081 M0 0x820820820820820820 9 Hx28 gx28 hx28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma jM2047_25 : (KM2047.drop 43).all (fM2047 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma oM2047 : KM2047.all (fM2047 12) = true := all_first KM2047 (fM2047 12) 2 jM2047_0 (all_next KM2047 (fM2047 12) 2 1 ex14 (all_next KM2047 (fM2047 12) 3 4 jM2047_2 (all_next KM2047 (fM2047 12) 7 1 jM2047_3 (all_next KM2047 (fM2047 12) 8 1 ex15 (all_next KM2047 (fM2047 12) 9 1 ex16 (all_next KM2047 (fM2047 12) 10 1 ex18 (all_next KM2047 (fM2047 12) 11 1 jM2047_7 (all_next KM2047 (fM2047 12) 12 1 ex19 (all_next KM2047 (fM2047 12) 13 1 jM2047_9 (all_next KM2047 (fM2047 12) 14 1 ex20 (all_next KM2047 (fM2047 12) 15 1 ex21 (all_next KM2047 (fM2047 12) 16 3 jM2047_12 (all_next KM2047 (fM2047 12) 19 1 ex22 (all_next KM2047 (fM2047 12) 20 1 ex23 (all_next KM2047 (fM2047 12) 21 1 jM2047_15 (all_next KM2047 (fM2047 12) 22 4 jM2047_16 (all_next KM2047 (fM2047 12) 26 1 ex24 (all_next KM2047 (fM2047 12) 27 1 ex25 (all_next KM2047 (fM2047 12) 28 1 ex26 (all_next KM2047 (fM2047 12) 29 1 jM2047_20 (all_next KM2047 (fM2047 12) 30 1 ex27 (all_next KM2047 (fM2047 12) 31 6 jM2047_22 (all_next KM2047 (fM2047 12) 37 5 jM2047_23 (all_next KM2047 (fM2047 12) 42 1 ex28 jM2047_25))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma gM2047 : !isGoalW 6594475654 IM2047 = true := by decide +kernel
lemma tM2047 : RF 2047 := prove_rootFreeExactStep1 (k := 10) cM2047 (bc s187_a2047 (bc s236_a2047 (bc s243_a2047 (bc s262_a2047 (bc s268_a2047 (bc s269_a2047 (bc s273_a2047 (bc s274 (bc s275_a2047 (bc s283_a2047 (bc s292 (bc s297 ball_nil)))))))))))) gM2047 oM2047
abbrev IM3038 := mI 68719476735 6594475654 LM2015 (inpA 3038)
lemma s22_a3038 : SR 31632774976 3038 11 := mS (by decide +kernel) s22
lemma oM3038 : okE 0x20 0x21 IM3038 = true := by decide +kernel
lemma tM3038 : RF 3038 := pE cM2015 (bc s22_a3038 ball_nil) oM3038
abbrev LM3039 := [(22900987200,9)]
lemma cM3039 : cS 68719476735 6594475654 62125001081 M0 0x20 0x24 13 LM3039 = true := by decide +kernel
abbrev IM3039 := mI 68719476735 6594475654 LM3039 (inpA 3039)
lemma s14_a3039 : SR 22900987200 3039 8 := mS (by decide +kernel) s14
lemma oM3039 : okE 0x20 0x24 IM3039 = true := by decide +kernel
lemma tM3039 : RF 3039 := pE cM3039 (bc s14_a3039 ball_nil) oM3039
abbrev LM3055 := [(1073483775,12)]
lemma cM3055 : cS 68719476735 6594475654 62125001081 M0 0x20 0x21 13 LM3055 = true := by decide +kernel
abbrev IM3055 := mI 68719476735 6594475654 LM3055 (inpA 3055)
lemma s315_a3055 : SR 1073483775 3055 11 := mS (by decide +kernel) s315
lemma oM3055 : okE 0x20 0x21 IM3055 = true := by decide +kernel
lemma tM3055 : RF 3055 := pE cM3055 (bc s315_a3055 ball_nil) oM3055
abbrev IM3063 := mI 68719476735 6594475654 LM3055 (inpA 3063)
lemma s315_a3063 : SR 1073483775 3063 11 := mS (by decide +kernel) s315
lemma oM3063 : okE 0x20 0x21 IM3063 = true := by decide +kernel
lemma tM3063 : RF 3063 := pE cM3055 (bc s315_a3063 ball_nil) oM3063
abbrev LM3067 := [(66537906045,13)]
lemma cM3067 : cS 68719476735 6594475654 62125001081 M0 0x20 0x20 13 LM3067 = true := by decide +kernel
abbrev IM3067 := mI 68719476735 6594475654 LM3067 (inpA 3067)
lemma s316_a3067 : SR 66537906045 3067 12 := mS (by decide +kernel) s316
lemma oM3067 : okE 0x20 0x20 IM3067 = true := by decide +kernel
lemma tM3067 : RF 3067 := pE cM3067 (bc s316_a3067 ball_nil) oM3067
abbrev IM3069 := mI 68719476735 6594475654 LM3055 (inpA 3069)
lemma s315_a3069 : SR 1073483775 3069 11 := mS (by decide +kernel) s315
lemma oM3069 : okE 0x20 0x21 IM3069 = true := by decide +kernel
lemma tM3069 : RF 3069 := pE cM3055 (bc s315_a3069 ball_nil) oM3069
abbrev IM3070 := mI 68719476735 6594475654 LM3055 (inpA 3070)
lemma s315_a3070 : SR 1073483775 3070 11 := mS (by decide +kernel) s315
lemma oM3070 : okE 0x20 0x21 IM3070 = true := by decide +kernel
lemma tM3070 : RF 3070 := pE cM3055 (bc s315_a3070 ball_nil) oM3070
abbrev IM3071 := mI 68719476735 6594475654 LM3055 (inpA 3071)
lemma oM3071 : okE 0x20 0x21 IM3071 = true := by decide +kernel
lemma tM3071 : RF 3071 := pE cM3055 (bc s315 ball_nil) oM3071
abbrev IM3550 := mI 68719476735 6594475654 LM2015 (inpA 3550)
lemma s22_a3550 : SR 31632774976 3550 11 := mS (by decide +kernel) s22
lemma oM3550 : okE 0x20 0x21 IM3550 = true := by decide +kernel
lemma tM3550 : RF 3550 := pE cM2015 (bc s22_a3550 ball_nil) oM3550
abbrev LM3551 := [(31625054016,9)]
lemma cM3551 : cS 68719476735 6594475654 62125001081 M0 0x20 0x24 13 LM3551 = true := by decide +kernel
abbrev IM3551 := mI 68719476735 6594475654 LM3551 (inpA 3551)
lemma s17_a3551 : SR 31625054016 3551 8 := mS (by decide +kernel) s17
lemma oM3551 : okE 0x20 0x24 IM3551 = true := by decide +kernel
lemma tM3551 : RF 3551 := pE cM3551 (bc s17_a3551 ball_nil) oM3551
abbrev LM3567 := [(255591375,10)]
lemma cM3567 : cS 68719476735 6594475654 62125001081 M0 0x20 0x23 13 LM3567 = true := by decide +kernel
abbrev IM3567 := mI 68719476735 6594475654 LM3567 (inpA 3567)
lemma s328_a3567 : SR 255591375 3567 9 := mS (by decide +kernel) s328
lemma oM3567 : okE 0x20 0x23 IM3567 = true := by decide +kernel
lemma tM3567 : RF 3567 := pE cM3567 (bc s328_a3567 ball_nil) oM3567
abbrev IM3575 := mI 68719476735 6594475654 LM3567 (inpA 3575)
lemma s328_a3575 : SR 255591375 3575 9 := mS (by decide +kernel) s328
lemma oM3575 : okE 0x20 0x23 IM3575 = true := by decide +kernel
lemma tM3575 : RF 3575 := pE cM3567 (bc s328_a3575 ball_nil) oM3575
abbrev LM3579 := [(49085340480,11)]
lemma cM3579 : cS 68719476735 6594475654 62125001081 M0 0x20 0x22 13 LM3579 = true := by decide +kernel
abbrev IM3579 := mI 68719476735 6594475654 LM3579 (inpA 3579)
lemma s76_a3579 : SR 49085340480 3579 10 := mS (by decide +kernel) s76
lemma oM3579 : okE 0x20 0x22 IM3579 = true := by decide +kernel
lemma tM3579 : RF 3579 := pE cM3579 (bc s76_a3579 ball_nil) oM3579
abbrev IM3581 := mI 68719476735 6594475654 LM3567 (inpA 3581)
lemma s328_a3581 : SR 255591375 3581 9 := mS (by decide +kernel) s328
lemma oM3581 : okE 0x20 0x23 IM3581 = true := by decide +kernel
lemma tM3581 : RF 3581 := pE cM3567 (bc s328_a3581 ball_nil) oM3581
abbrev IM3582 := mI 68719476735 6594475654 LM3567 (inpA 3582)
lemma s328_a3582 : SR 255591375 3582 9 := mS (by decide +kernel) s328
lemma oM3582 : okE 0x20 0x23 IM3582 = true := by decide +kernel
lemma tM3582 : RF 3582 := pE cM3567 (bc s328_a3582 ball_nil) oM3582
abbrev IM3583 := mI 68719476735 6594475654 LM3567 (inpA 3583)
lemma s328_a3583 : SR 255591375 3583 9 := mS (by decide +kernel) s328
lemma oM3583 : okE 0x20 0x23 IM3583 = true := by decide +kernel
lemma tM3583 : RF 3583 := pE cM3567 (bc s328_a3583 ball_nil) oM3583
abbrev IM3806 := mI 68719476735 6594475654 LM2015 (inpA 3806)
lemma s22_a3806 : SR 31632774976 3806 11 := mS (by decide +kernel) s22
lemma oM3806 : okE 0x20 0x21 IM3806 = true := by decide +kernel
lemma tM3806 : RF 3806 := pE cM2015 (bc s22_a3806 ball_nil) oM3806
abbrev IM3807 := mI 68719476735 6594475654 LM3039 (inpA 3807)
lemma s14_a3807 : SR 22900987200 3807 8 := mS (by decide +kernel) s14
lemma oM3807 : okE 0x20 0x24 IM3807 = true := by decide +kernel
lemma tM3807 : RF 3807 := pE cM3039 (bc s14_a3807 ball_nil) oM3807
abbrev IM3823 := mI 68719476735 6594475654 LM3567 (inpA 3823)
lemma s328_a3823 : SR 255591375 3823 9 := mS (by decide +kernel) s328
lemma oM3823 : okE 0x20 0x23 IM3823 = true := by decide +kernel
lemma tM3823 : RF 3823 := pE cM3567 (bc s328_a3823 ball_nil) oM3823
abbrev IM3831 := mI 68719476735 6594475654 LM3567 (inpA 3831)
lemma s328_a3831 : SR 255591375 3831 9 := mS (by decide +kernel) s328
lemma oM3831 : okE 0x20 0x23 IM3831 = true := by decide +kernel
lemma tM3831 : RF 3831 := pE cM3567 (bc s328_a3831 ball_nil) oM3831
abbrev IM3835 := mI 68719476735 6594475654 LM3579 (inpA 3835)
lemma s76_a3835 : SR 49085340480 3835 10 := mS (by decide +kernel) s76
lemma oM3835 : okE 0x20 0x22 IM3835 = true := by decide +kernel
lemma tM3835 : RF 3835 := pE cM3579 (bc s76_a3835 ball_nil) oM3835
abbrev IM3837 := mI 68719476735 6594475654 LM3567 (inpA 3837)
lemma s328_a3837 : SR 255591375 3837 9 := mS (by decide +kernel) s328
lemma oM3837 : okE 0x20 0x23 IM3837 = true := by decide +kernel
lemma tM3837 : RF 3837 := pE cM3567 (bc s328_a3837 ball_nil) oM3837
abbrev IM3838 := mI 68719476735 6594475654 LM3567 (inpA 3838)
lemma s328_a3838 : SR 255591375 3838 9 := mS (by decide +kernel) s328
lemma oM3838 : okE 0x20 0x23 IM3838 = true := by decide +kernel
lemma tM3838 : RF 3838 := pE cM3567 (bc s328_a3838 ball_nil) oM3838
abbrev IM3839 := mI 68719476735 6594475654 LM3567 (inpA 3839)
lemma s328_a3839 : SR 255591375 3839 9 := mS (by decide +kernel) s328
lemma oM3839 : okE 0x20 0x23 IM3839 = true := by decide +kernel
lemma tM3839 : RF 3839 := pE cM3567 (bc s328_a3839 ball_nil) oM3839
abbrev LM3934 := [(33814218719,12)]
lemma cM3934 : cS 68719476735 6594475654 62125001081 M0 0x20 0x21 13 LM3934 = true := by decide +kernel
abbrev IM3934 := mI 68719476735 6594475654 LM3934 (inpA 3934)
lemma s343_a3934 : SR 33814218719 3934 11 := mS (by decide +kernel) s343
lemma oM3934 : okE 0x20 0x21 IM3934 = true := by decide +kernel
lemma tM3934 : RF 3934 := pE cM3934 (bc s343_a3934 ball_nil) oM3934
abbrev IM3935 := mI 68719476735 6594475654 LM2015 (inpA 3935)
lemma s22_a3935 : SR 31632774976 3935 11 := mS (by decide +kernel) s22
lemma oM3935 : okE 0x20 0x21 IM3935 = true := by decide +kernel
lemma tM3935 : RF 3935 := pE cM2015 (bc s22_a3935 ball_nil) oM3935
abbrev IM3951 := mI 68719476735 6594475654 LM3567 (inpA 3951)
lemma s325_a3951 : SR 255591375 3951 9 := mS (by decide +kernel) s325
lemma oM3951 : okE 0x20 0x23 IM3951 = true := by decide +kernel
lemma tM3951 : RF 3951 := pE cM3567 (bc s325_a3951 ball_nil) oM3951
abbrev IM3959 := mI 68719476735 6594475654 LM3567 (inpA 3959)
lemma s325_a3959 : SR 255591375 3959 9 := mS (by decide +kernel) s325
lemma oM3959 : okE 0x20 0x23 IM3959 = true := by decide +kernel
lemma tM3959 : RF 3959 := pE cM3567 (bc s325_a3959 ball_nil) oM3959
abbrev LM3963 := [(788724719,11)]
lemma cM3963 : cS 68719476735 6594475654 62125001081 M0 0x20 0x22 13 LM3963 = true := by decide +kernel
abbrev IM3963 := mI 68719476735 6594475654 LM3963 (inpA 3963)
lemma s351_a3963 : SR 788724719 3963 10 := mS (by decide +kernel) s351
lemma oM3963 : okE 0x20 0x22 IM3963 = true := by decide +kernel
lemma tM3963 : RF 3963 := pE cM3963 (bc s351_a3963 ball_nil) oM3963
abbrev IM3965 := mI 68719476735 6594475654 LM3567 (inpA 3965)
lemma s325_a3965 : SR 255591375 3965 9 := mS (by decide +kernel) s325
lemma oM3965 : okE 0x20 0x23 IM3965 = true := by decide +kernel
lemma tM3965 : RF 3965 := pE cM3567 (bc s325_a3965 ball_nil) oM3965
abbrev IM3966 := mI 68719476735 6594475654 LM3567 (inpA 3966)
lemma s325_a3966 : SR 255591375 3966 9 := mS (by decide +kernel) s325
lemma oM3966 : okE 0x20 0x23 IM3966 = true := by decide +kernel
lemma tM3966 : RF 3966 := pE cM3567 (bc s325_a3966 ball_nil) oM3966
abbrev IM3967 := mI 68719476735 6594475654 LM3567 (inpA 3967)
lemma oM3967 : okE 0x20 0x23 IM3967 = true := by decide +kernel
lemma tM3967 : RF 3967 := pE cM3567 (bc s325 ball_nil) oM3967
abbrev IM3998 := mI 68719476735 6594475654 LM2015 (inpA 3998)
lemma s22_a3998 : SR 31632774976 3998 11 := mS (by decide +kernel) s22
lemma oM3998 : okE 0x20 0x21 IM3998 = true := by decide +kernel
lemma tM3998 : RF 3998 := pE cM2015 (bc s22_a3998 ball_nil) oM3998
abbrev IM3999 := mI 68719476735 6594475654 LM3039 (inpA 3999)
lemma s14_a3999 : SR 22900987200 3999 8 := mS (by decide +kernel) s14
lemma oM3999 : okE 0x20 0x24 IM3999 = true := by decide +kernel
lemma tM3999 : RF 3999 := pE cM3039 (bc s14_a3999 ball_nil) oM3999
abbrev IM4015 := mI 68719476735 6594475654 LM3567 (inpA 4015)
lemma s328_a4015 : SR 255591375 4015 9 := mS (by decide +kernel) s328
lemma oM4015 : okE 0x20 0x23 IM4015 = true := by decide +kernel
lemma tM4015 : RF 4015 := pE cM3567 (bc s328_a4015 ball_nil) oM4015
abbrev IM4023 := mI 68719476735 6594475654 LM3567 (inpA 4023)
lemma s328_a4023 : SR 255591375 4023 9 := mS (by decide +kernel) s328
lemma oM4023 : okE 0x20 0x23 IM4023 = true := by decide +kernel
lemma tM4023 : RF 4023 := pE cM3567 (bc s328_a4023 ball_nil) oM4023
abbrev IM4027 := mI 68719476735 6594475654 LM3579 (inpA 4027)
lemma s76_a4027 : SR 49085340480 4027 10 := mS (by decide +kernel) s76
lemma oM4027 : okE 0x20 0x22 IM4027 = true := by decide +kernel
lemma tM4027 : RF 4027 := pE cM3579 (bc s76_a4027 ball_nil) oM4027
abbrev IM4029 := mI 68719476735 6594475654 LM3567 (inpA 4029)
lemma s328_a4029 : SR 255591375 4029 9 := mS (by decide +kernel) s328
lemma oM4029 : okE 0x20 0x23 IM4029 = true := by decide +kernel
lemma tM4029 : RF 4029 := pE cM3567 (bc s328_a4029 ball_nil) oM4029
abbrev IM4030 := mI 68719476735 6594475654 LM3567 (inpA 4030)
lemma s328_a4030 : SR 255591375 4030 9 := mS (by decide +kernel) s328
lemma oM4030 : okE 0x20 0x23 IM4030 = true := by decide +kernel
lemma tM4030 : RF 4030 := pE cM3567 (bc s328_a4030 ball_nil) oM4030
abbrev IM4031 := mI 68719476735 6594475654 LM3567 (inpA 4031)
lemma s328_a4031 : SR 255591375 4031 9 := mS (by decide +kernel) s328
lemma oM4031 : okE 0x20 0x23 IM4031 = true := by decide +kernel
lemma tM4031 : RF 4031 := pE cM3567 (bc s328_a4031 ball_nil) oM4031
abbrev IM4062 := mI 68719476735 6594475654 LM2015 (inpA 4062)
lemma s22_a4062 : SR 31632774976 4062 11 := mS (by decide +kernel) s22
lemma oM4062 : okE 0x20 0x21 IM4062 = true := by decide +kernel
lemma tM4062 : RF 4062 := pE cM2015 (bc s22_a4062 ball_nil) oM4062
abbrev IM4063 := mI 68719476735 6594475654 LM3039 (inpA 4063)
lemma oM4063 : okE 0x20 0x24 IM4063 = true := by decide +kernel
lemma tM4063 : RF 4063 := pE cM3039 (bc s14 ball_nil) oM4063
abbrev IM4079 := mI 68719476735 6594475654 LM3567 (inpA 4079)
lemma s328_a4079 : SR 255591375 4079 9 := mS (by decide +kernel) s328
lemma oM4079 : okE 0x20 0x23 IM4079 = true := by decide +kernel
lemma tM4079 : RF 4079 := pE cM3567 (bc s328_a4079 ball_nil) oM4079
abbrev IM4087 := mI 68719476735 6594475654 LM3567 (inpA 4087)
lemma s328_a4087 : SR 255591375 4087 9 := mS (by decide +kernel) s328
lemma oM4087 : okE 0x20 0x23 IM4087 = true := by decide +kernel
lemma tM4087 : RF 4087 := pE cM3567 (bc s328_a4087 ball_nil) oM4087
abbrev LM4091 := [(49085340525,12)]
lemma cM4091 : cS 68719476735 6594475654 62125001081 M0 0x20 0x21 13 LM4091 = true := by decide +kernel
abbrev IM4091 := mI 68719476735 6594475654 LM4091 (inpA 4091)
lemma oM4091 : okE 0x20 0x21 IM4091 = true := by decide +kernel
lemma tM4091 : RF 4091 := pE cM4091 (bc s352 ball_nil) oM4091
abbrev IM4093 := mI 68719476735 6594475654 LM3567 (inpA 4093)
lemma s328_a4093 : SR 255591375 4093 9 := mS (by decide +kernel) s328
lemma oM4093 : okE 0x20 0x23 IM4093 = true := by decide +kernel
lemma tM4093 : RF 4093 := pE cM3567 (bc s328_a4093 ball_nil) oM4093
abbrev IM4094 := mI 68719476735 6594475654 LM3567 (inpA 4094)
lemma s328_a4094 : SR 255591375 4094 9 := mS (by decide +kernel) s328
lemma oM4094 : okE 0x20 0x23 IM4094 = true := by decide +kernel
lemma tM4094 : RF 4094 := pE cM3567 (bc s328_a4094 ball_nil) oM4094
abbrev IM4095 := mI 68719476735 6594475654 LM3567 (inpA 4095)
lemma oM4095 : okE 0x20 0x23 IM4095 = true := by decide +kernel
lemma tM4095 : RF 4095 := pE cM3567 (bc s328 ball_nil) oM4095
abbrev allMasks : List ℕ := [2014,2015,2031,2039,2043,2045,2046,2047,3038,3039,3055,3063,3067,3069,3070,3071,3550,3551,3567,3575,3579,3581,3582,3583,3806,3807,3823,3831,3835,3837,3838,3839,3934,3935,3951,3959,3963,3965,3966,3967,3998,3999,4015,4023,4027,4029,4030,4031,4062,4063,4079,4087,4091,4093,4094,4095]
abbrev allRootW : List W := mkInpwA 68719476735 6594475654 [] INP_ALL
abbrev validRoots : List (List W) := allRootW.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot M0 0 0 13 l)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma rootsCovered : validRoots.all (fun l => allMasks.any (fun m => l.map W.tt == inpA m)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fullInputProper : INP_ALL.all (fun x => (Nat.land x 68719476735 == x) && (x != 0) && (x != 68719476735)) = true := by decide +kernel
theorem fullRootImpossible {m : ℕ} (h : RF m) (zs : List ℕ)
    (hk : zs.length ≤ 13) :
    ¬livePor (bopM 68719476735) (uopM 68719476735) 6594475654 0 zs (inpA m).toFinset := by
  have valid {x : ℕ} (hx : x ∈ inpA m) : x &&& 68719476735 = x ∧ x ≠ 0 ∧ x ≠ 68719476735 := by
    have hp := List.all_eq_true.mp fullInputProper x (maskList_sub INP_ALL m x hx)
    simpa [Bool.and_eq_true,land_eq,and_assoc] using hp
  apply h zs (inpA m).toFinset hk
  · intro x hx
    have hm := List.mem_toFinset.mp hx
    have hp := valid hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hm, hp.1⟩), hp.2⟩
  · intro x hx
    rw [(valid hx).1]
    exact List.mem_toFinset.mpr hx

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullRefute
    (every : ∀ m ∈ allMasks, RF m) : SubRefute 68719476735 13 := by
  apply subRefute_of_all
  apply subRefuteFrom_of_rootFree
  have chk : checkNodeS 68719476735 6594475654 62125001081 M0 0 0 13 [] = true := by decide +kernel
  apply coverByRoots (checkNodeA_mk (A := INP_ALL) chk) ball_nil
  intro l hl zs hz hp
  have h := List.all_eq_true.mp rootsCovered l hl
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp h
  have e := beq_iff_eq.mp he
  rw [e] at hp
  exact fullRootImpossible (every m hm) zs hz hp
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma main_refute : SubRefute 68719476735 13 := fullRefute (bc (P := RF) tM2014 (bc (P := RF) tM2015 (bc (P := RF) tM2031 (bc (P := RF) tM2039 (bc (P := RF) tM2043 (bc (P := RF) tM2045 (bc (P := RF) tM2046 (bc (P := RF) tM2047 (bc (P := RF) tM3038 (bc (P := RF) tM3039 (bc (P := RF) tM3055 (bc (P := RF) tM3063 (bc (P := RF) tM3067 (bc (P := RF) tM3069 (bc (P := RF) tM3070 (bc (P := RF) tM3071 (bc (P := RF) tM3550 (bc (P := RF) tM3551 (bc (P := RF) tM3567 (bc (P := RF) tM3575 (bc (P := RF) tM3579 (bc (P := RF) tM3581 (bc (P := RF) tM3582 (bc (P := RF) tM3583 (bc (P := RF) tM3806 (bc (P := RF) tM3807 (bc (P := RF) tM3823 (bc (P := RF) tM3831 (bc (P := RF) tM3835 (bc (P := RF) tM3837 (bc (P := RF) tM3838 (bc (P := RF) tM3839 (bc (P := RF) tM3934 (bc (P := RF) tM3935 (bc (P := RF) tM3951 (bc (P := RF) tM3959 (bc (P := RF) tM3963 (bc (P := RF) tM3965 (bc (P := RF) tM3966 (bc (P := RF) tM3967 (bc (P := RF) tM3998 (bc (P := RF) tM3999 (bc (P := RF) tM4015 (bc (P := RF) tM4023 (bc (P := RF) tM4027 (bc (P := RF) tM4029 (bc (P := RF) tM4030 (bc (P := RF) tM4031 (bc (P := RF) tM4062 (bc (P := RF) tM4063 (bc (P := RF) tM4079 (bc (P := RF) tM4087 (bc (P := RF) tM4091 (bc (P := RF) tM4093 (bc (P := RF) tM4094 (bc (P := RF) tM4095 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (6594475654 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP
end PEqualNP.Outside.V_meta_125333__k14_aux

namespace PEqualNP.Outside.V_meta_125333__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit := ⟨[⟨GateOp.or, [10, 9]⟩,
    ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.not, [14]⟩,
    ⟨GateOp.or, [7, 2]⟩,
    ⟨GateOp.or, [0, 6]⟩,
    ⟨GateOp.or, [5, 17]⟩,
    ⟨GateOp.or, [9, 15]⟩,
    ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [18, 19]⟩,
    ⟨GateOp.and, [17, 3]⟩,
    ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [13, 22]⟩,
    ⟨GateOp.or, [24, 23]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end PEqualNP.Outside.V_meta_125333__k14.Wit

open PEqualNP.Outside.V_meta_125333__k14.Wit in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_125333__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6594475654 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6594475654 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125333__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
