import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_109267

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)

def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
def sBase : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def sGoal : Nat := 0x841463
def s0Mask : Nat := 0x1ef781e
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 2, 3, 4, 6, 7, 8, 9]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 6, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := (0xc05c2c170a85c26170885c20170705c1a170585c08170185c04170c0482c120a8482612088482012070481a120584808120184804120c0302c0c0a830260c08830200c070301a0c05830080c01830040c0c0042c010a8042601088042001070041a01058040801018040401, 48)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x808080808079787169615951342204 0x6838d04180e30105e68a0d139a231c386860a0b8e102819c6234c2598073 8 3 10 4 1 4
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x10e085cd2068f3458e20d1050b1c214138c1a60b30398 i
def s0Tags := dagTraceTags s0Mask 48 (dagTagBases s0StockWords 0xffffff000000000000fff000000000000ffffff000000000000fff000000000000fff000000000000fff 0x924924924924012012012012481481481481248248248248e00e00e00e001c01c01c01c0038038038038007007007007 48) 5 s0Data
def s0States := dagTrace s0Mask s0StockWords 5 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 14 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 5 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 14 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 64 s0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock64 : treeBlock 64 64 s0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock128 : treeBlock 128 64 s0RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock192 : treeBlock 192 64 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 14 s0States s0Moves s0Links 0) s0StockWords 5 = true := (@treeBlock_merge 0 128 128 _ (@treeBlock_merge 0 64 64 _ s0RootBlock0 s0RootBlock64) (@treeBlock_merge 128 64 64 _ s0RootBlock128 s0RootBlock192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 14 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 14 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 6 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp [s0Cuts]
def s1Mask : Nat := 0x1ef7bc0
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 2, 3, 4, 6, 7, 8, 9]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 6, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : (Nat × Nat) := (0xc05c2c170a85c26170885c20170705c1a170585c12170405c0e170c0482c120a8482612088482012070481a12058481212040480e120c0302c0c0a830260c08830200c070301a0c05830120c040300e0c0c0182c060a8182606088182006070181a06058181206040180e06, 48)
def s1Witnesses := unpackWitnesses s1StockWords []
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x808080808079787169615951342204 0x6838d04180e30105e68a0d139a231c386860a0b8e102819c6234c2598073 8 3 10 4 1 4
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x10e085cd2068f3458e20d1050b1c214138c1a60b30398 i
def s1Tags := dagTraceTags s1Mask 48 (dagTagBases s1StockWords 0xffffff000000000000fff000000000000ffffff000000000000fff000000000000fff000000000000fff 0x924924924924012012012012481481481481248248248248e00e00e00e001c01c01c01c0038038038038007007007007 48) 5 s1Data
def s1States := dagTrace s1Mask s1StockWords 5 s1Data
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 25 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 14 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 5 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 14 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 64 s1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock64 : treeBlock 64 64 s1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock128 : treeBlock 128 64 s1RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock192 : treeBlock 192 64 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 14 s1States s1Moves s1Links 0) s1StockWords 5 = true := (@treeBlock_merge 0 128 128 _ (@treeBlock_merge 0 64 64 _ s1RootBlock0 s1RootBlock64) (@treeBlock_merge 128 64 64 _ s1RootBlock128 s1RootBlock192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 14 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 14 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 6 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp [s1Cuts]
def s2Mask : Nat := 0x1e07bde
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 2, 4, 6, 7, 8, 9]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 6, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : (Nat × Nat) := (0xc05c2c170a85c1c170685c16170485c10170385c08170185c04170c0302c0c0a8301c0c06830160c04830100c03830080c01830040c0c0182c060a8181c060681816060481810060381808060181804060c0042c010a8041c01068041601048041001038040801018040401, 48)
def s2Witnesses := unpackWitnesses s2StockWords []
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x80808080797871707069614439312204 0x7020ec71a0e33285e68ac7121a20283e6860d0b94103419d8237025e007c 8 3 10 4 1 4
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x31c9071b285cd131c40d10284cd0c342ca043413b00dc02f007c0 i
def s2Tags := dagTraceTags s2Mask 48 (dagTagBases s2StockWords 0xfff000000000000fff000000000000fffffffff000000000000fff000000000000fff000000000000fff 0x924924924924092092092092409409409409240240240240e00e00e00e001c01c01c01c0038038038038007007007007 48) 5 s2Data
def s2States := dagTrace s2Mask s2StockWords 5 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 25 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 15 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 5 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 15 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 64 s2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock64 : treeBlock 64 64 s2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock128 : treeBlock 128 64 s2RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock192 : treeBlock 192 64 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 15 s2States s2Moves s2Links 0) s2StockWords 5 = true := (@treeBlock_merge 0 128 128 _ (@treeBlock_merge 0 64 64 _ s2RootBlock0 s2RootBlock64) (@treeBlock_merge 128 64 64 _ s2RootBlock128 s2RootBlock192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 15 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 15 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 6 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp [s2Cuts]
def s3Mask : Nat := 0x1d077bd
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2, 4, 5, 7, 8, 9]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 6, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : (Nat × Nat) := (0x30170b05c28170705c1a170485c10170385c08170185c04170c0302c0c0a0301c0c06830120c040300e0c02030060c01030300a0b028280a070281a0a04828100a03828080a01828040a0c0142c050a0141c05068141205040140e050201406050101430000b0002800070001a00048001000038000800018000400, 55)
def s3Witnesses := unpackWitnesses s3StockWords []
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x8888888888888179787169615242392304 0x3c107e50e071b94301c5e68ac7139a201c38686ca0a1a102419d8237025e007c 8 3 10 4 1 4
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0xca241c7ca181c5cd131c4cd0c1c30d0b2810d042413b00dc02f007c0 i
def s3Tags := dagTraceTags s3Mask 55 (dagTagBases s3StockWords 0x1ffc00000000000007ff00000000000001ffffffffffe00000000000003fffff00000000000001ffc00000000000007ff 0x949292524a4948148290520a414904a094128250490020040080100e01c0380700e00300600c01803001c0380700e01c00700e01c03807 55) 5 s3Data
def s3States := dagTrace s3Mask s3StockWords 5 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 25 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 16 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 5 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 16 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 64 s3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock64 : treeBlock 64 64 s3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock128 : treeBlock 128 64 s3RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock192 : treeBlock 192 64 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 16 s3States s3Moves s3Links 0) s3StockWords 5 = true := (@treeBlock_merge 0 128 128 _ (@treeBlock_merge 0 64 64 _ s3RootBlock0 s3RootBlock64) (@treeBlock_merge 128 64 64 _ s3RootBlock128 s3RootBlock192))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 16 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 16 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 6 := by
  apply lowerDag _ _ _ _ s3Autos _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · simp [s3Cuts]
def s4Mask : Nat := 0x1ffffff
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 9, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact, s3Fact]
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : (Nat × Nat) := (0xc05c2c170a85c28170985c22170805c1e170705c1a170585c12170405c0e170205c06170105c30120b0482a120a0482612088482012078481c120684816120484810120384808120184804120c0302c0c0a830280c09830220c080301e0c070301a0c05830120c040300e0c02030060c01030300a0b0282a0a0a028260a08828200a078281c0a06828160a04828100a03828080a01828040a0c0182c060a8182806098182206080181e06070181a06058181206040180e060201806060101830050b0142a050a0142605088142005078141c050681416050481410050381408050181404050c0042c010a8042801098042201080041e01070041a01058041201040040e010200406010100430000b0002a000a0002600088002000078001c00068001600048001000038000800018000400, 136)
def s4Witnesses := unpackWitnesses s4StockWords []
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x82800827c1827818274182701826c1826818264182601825c1825c0825c0825c0825c0825c0825c0825c0825c0825c0825c0825428254082483823c38230382243821c2821038208281fc381f4281f0181f0081f0081f0081f0081f0081f0081f0081f0081e8281e0281d4381d0181d0081d0081cc181cc081cc081cc081cc081c8181c8081c0281b8281b0281b0081a4381a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a4081a0181a0081a0081a0081a00819c1819c081981819808198081980819808198081980819808198081980819808198081941819408194081901819008190081900818c1818c0818c0818c0818c0818c0818c0818c0818c0818c0818c0818c0818c0818c0818818188081880818808184181801817c1817c0817818178081741817408174081701816c1816c0816c0816c0816c0816818164181601816008160081600816008160081600816008160081600815c1815c081581815418154081540815408154081501814c18148181480814808148081480814418140181400814008140081400814008140081400814008140081400813c1813818134181301812c18128181280812808128081280812808128081280812808128081241812408124081240812408124081201812008120081200811c181181811808118081180811808118081141811018110081100811008110081100810c1810c0810c0810c0810c0810c0810c0810c0810c0810c0810818108081041810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408104081040810408100180fc180f8180f4180f0180ec180ec080ec080ec080ec080ec080ec080ec080e8180e8080e8080e4180e0180e0080e0080e0080e0080dc180d8180d8080d8080d8080d8080d4180d0180d0080d0080d0080d0080d0080d0080d0080d0080d0080d0080d0080cc180cc080cc080cc080c8180c4180c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c4080c0180bc180bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080bc080b8180b4180b0180ac180a8180a4180a01809c180942808448080180686806808064180601805c1804c4804c0804818048080480804418040180400803c18034280301802828020280200801828008480041800017ffc17ffc07ff427ff407ff017ff007fec17fec07fe427fdc27fd817fd417fd017fcc17fcc07fc817fc417fc407fc407fc017fbc17fbc07fb817fb807fb807fb417fb017fb007fac17fa427fa017f9437f8447f7c27f7c07f7c07f7427f7017f6c17f6427f6407f6017f6007f6007f5827f5417f5017f4c17f4c07f4817f4807f4807f4417f4017f4007f4007f3827f3807f3807f3027f3007f3007f2827f2027f2007f2007f1c17f1817f0c37f0817f0417efc27ef817ef807ef807ef807ef807ef027eec17ee817ee807ee417ee017ee007edc17edc07edc07ed427ecc27ebc47eb817eb807eb027eb007eb007eb007eb007eb007eb007eac17ea427ea017ea007ea007ea007e9c17e9c07e9427e8c27e8c07e8427e8017e8007e8007e7c17e7c07e7817e7807e7417e7407e7407e7407e7407e7017e6c17e6037e5c17e5427e5017e4827e4417e3837e3027e2827e2417e1057e1007e1007e1007e0c17e0427e0017dfc17df817df027de827de807de417de017ddc17dd817dd417dd017dd007dd007dcc17dc817dc807dc807dc417dbc27db817db417db017da827da027d9827d9417d8c27d8817d8027d7c17d7817d7027d6c17d6817d6417d5c27d5427d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5407d5017d5007d5007d4c17d4817d4027d3827d3417d2c27d2817d2807d2417d2017d1827d1027d0827d0807d0027cf437cec27ce037cdc17cd817cd417cd407cd017cd007cd007ccc17ccc07ccc07ccc07ccc07cc817cc417cc407cc017cc007cbc17cbc07cb817cb027ca827ca417ca017c9c17c9427c9017c8827c8807c8417c8407c8017c7c17c7c07c7c07c7817c7807c7417c7407c7407c7017c7007c6827c5c37c5817c5417c4c27c4037c3c17c3c07c3c07c3c07c3817c3027c2827c2417c1c27c1c07c1c07c1817c1417c1407c1017c0c17c0817c0027bfc17bfc07bfc07bf817bf807bf417bf017bf007bf007bf007bf007bec17be817be417be017be007bdc17bdc07bdc07bdc07bdc07bd817bd417bd407bd407bd407bd407bd017bd007bcc17bc037bb827bb807bb807bb417bac27ba037b9c17b9c07b9817b9027b8c17b8c07b8037b8007b8007b7c17b7c07b7817b7807b7807b7807b7807b7417b7407b6c27b6817b6417b6017b5827b5417b5017b4827b4027b4007b4007b3c17b3817b3807b3807b3807b3807b3417b3407b3017b3007b2c17b2817b2807b2807b2417b2017b1827b1417b0837b0027b0007af827af027aec17aec07ae817ae417ae017ae007adc17adc07adc07ad817ad027ac827ac417ab837ab027aac17aa817aa417a9c27a9427a8837a8027a7827a7807a7807a7417a6c27a6817a6807a6807a6807a6417a6017a5c17a5817a5807a5417a5017a4827a4807a4417a4017a4007a3c17a3817a3027a2437a2017a1c17a1427a0c279e8979dc379d4279d4079cc279c0379b8279b4179b0179ac179ac079ac079a8179a8079a8079a41799c2799c0799817998079980799807994179901798c1798c0798c0798c07988179841798017980079800798007980079800797c179781797417970179700796c179681796027960079600795c1795c0795c0795817954179501795007950079500794c1794c0794c07948179441794407944079401794007940079400793c1793817934179301792c17928179241791c279103790c1790427904078f8378ec378e0378d4378d0178c8278bc378b4278b0178ac178a8178a8078a02789437890178882787c37878178741786c278642785837854178501784c178481784417840178382782c378242781c2781037808277fc377f8177f4177f4077f0177e4377d8377d0277c8277c8077c4177c0177b8277ac377a42779c27794277940778c277881778807784177840777c277703776c177642775c277389772c37724277240771c27710377082770417700176f8276f8076f8076f8076f8076f8076f8076f8076f8076f8076f8076f8076f8076f8076f8076f0276ec176e4276e0176d8276d4176cc276c8176c4176c0176b8276b4176b0176ac176a8176a4176a01769c176981769417690176900768c17688176880768807688076880768807688076880768807684176840768017680076800767c1767c0767817670276700766c17668176641766407664076640766407664076640766407664076601765c1765c0765c0765c0765c0765c0765c0765c0765c0765817654176501764c1764817644176401763c1763817634176301762827624176201761c17618176102760c176081760417600175f4375ec275e4275e0175dc175d8175d4175d0175cc175c8175c4175c0175bc175b8175b4175a8375a02759827594175901758c17588175841757837574175701756c17568175641756017558275541754c2754817544175401753c17538175302752c17524275201751c1751817514175101750c175081750417500174fc174f8174f0274e8274e0274d8274d0274cc174c4274c4074c0174bc174b4274ac274a8174a4174a01749c174903748c1748427478374741747017470074700746c174642745c274542744c27448174402743c1743c07438174341743017424374201741c17418174141741017404373fc273f0373ec173e8173e0273dc173dc073d8173d4173cc273c4273c4073bc273b4273b4073ac273a4273a01739827398073941738c2738427368773641735c2735427350173482733c37330373282731c3731037304372fc272f8172f4172f0172e8272e4172e0172dc172dc072dc072d8172d8072d4172d4072d0172d0072d0072cc172cc072cc072cc072cc072c8172c8072c8072c8072c4172c4072c0172c0072bc172b8172b4172b0172ac172ac072a8172a8072a8072a4172a0172a00729c1729c0729c0729c0729c0729c0729c0729c0729c0729c0729c0729c07298172980729417294072940729407294072940729407290172900729007290072900728c1728c0728817280272800727c1727817274172701727007270072700727007270072700727007270072700726c1726c072642726407264072640726407264072601726007258272541725017250072500725007250072500724c1724817248072480724807248072480724807248072480724807248072441724407244072440724407240172400723c1723c0723c0723817230272300722c172242721c2721c0721c0721c0721c0721c0721817214172101720c1720817204172040720407200171fc171fc071fc071f4271f4071ec271e4271e0171e0071dc171d8171d8071d8071d8071d8071d8071d8071d8071d8071d8071d4171d0171d0071cc171c8171c0271bc171b8171b8071b8071b4171b0171ac171a8171a4171a01719c1719427190171900718c1718817184171801717c17178171702716827164171640715c271581715417154071540715407154071540715407154071540715407154071540715407150171500715007150071500714c1714817144171401713c17138171302712c1712c0712817124171201711c171181711807110271100711007110071100711007110071100711007110071100710c171081710807108071080710807108071080710807108071080710417100170fc170f4270f0170e8270e4170e4070e4070e4070e0170dc170dc070d8170d4170d4070d4070d0170cc170c8170bc370b4270b4070b0170ac170a8170a02709c1709817098070902708c1708c0708c0708c070881708417084070801707c1707c0707c0707c0707c0707c07078170780707417074070701706c1706817064170601705c170503704827048070402703c17034270301702c170281700887008070080700807008070080700807008070041700016ffc16ff816ff416ff016fec16fe816fe416fd836fd416fd016fc826fc026fbc16fb816fb806fb026fa826fa806fa416fa016f9c16f9816f8c36f8426f7c26f7816f7416f7016f6c16f6426f6406f5c26f5816f5416f5016f4c16f4c06f4426f4406f3c26f3c06f3c06f3426f3406f2c26f2816f2026f1826f1806f1416f1406f1016f0c16f0816f0026efc16ef816ef026ee826ee026ed826ed026ec826ec026eb826eb026ea826ea026e9826e9026e8826e8026e7826e7026e6c16e6c06e6c06e6c06e6c06e6c06e6c06e6c06e6816e6806e6026e6006e5c16e5c06e5816e5806e5416e5406e4c26e4816e4416e4406e4016e3c16e3816e3416e3016e3006e2826e2416e1c26e1426e1016e0c16e0816e0416e0406e0016dfc16dfc06dfc06df426df016dec16de816de806de416de016ddc16dd816dd416dcc26dcc06dc816dc416dc016dbc16db816db416db016db006da826da026d9c16d9426d9406d9016d9006d8c16d8816d8416d8406d8016d7c16d7c06d7816d7806d7416d7016d6c16d6426d5c26d4856d4806d4026d3c16d3426d2c26d2426d2016d1c16d1816d1416d1016d0c16d0816d0416d0016d0006cfc16cf816cf416cf406cec26ce426ce016cdc16cd426cd016ccc16cc816cc416cc016cbc16cb816cb416cb016cb006ca826ca026ca006c9c16c9816c9026c8826c8026c8006c7826c7806c7416c7016c7006c6826c6026c4c56c4c06c4426c3c26c3426c2c26c2816c2416c1c26c1426c1016c0c16c0816c0416c0016bfc16bf816bf806bf416bf016bec16be816be416be406be406be406be406be406be406be406be406be016bdc16bd816bd416bd016bcc16bc816bc416bc016bbc16bbc06bbc06bb816bb416bb016bac16ba816ba416ba016b9c16b9816b9416b9016b8c16b8c06b8816b8416b8016b7c16b7816b7416b7406b7016b6c16b6816b6416b6016b5c16b5c06b5816b5416b5016b4c16b4816b4806b4806b4806b4806b4806b4416b4016b3c16b3c06b3816b3806b3416b3016b2c16b2816b2416b2016b1826b1806b1416b0c26b0816b0026afc16af816af416af016aec16ae816ae416ae016adc16ad816ad026ad006ac826ac416ac016abc16ab816aa066aa006a9826a9416a9016a9006a9006a9006a9006a9006a8c16a8c06a8c06a8816a8416a8406a8016a8006a7c16a7816a7416a7016a6c16a6816a6416a6406a6016a6006a6006a5c16a5c06a5816a5416a5016a4c16a4816a4416a4016a3826a3026a2826a2026a1826a1416a1016a0c16a0816a0416a00169f8269f0269e8269e0269d8269d4169d0169c4369b4469a8369984699026988269802697c16974269644695c2694c46948169402693436930169282691c369181691416908368fc368f0368dc568c8568bc368b0368a0468904687c5686c468603684c56838568188681026804367fc267ec467e4267e0167d8267cc367c4267bc267b8167a84679846784567744676836738c672c36720367182670c36704266f4466e8366e0266d8266d4166c8366bc366b8166ac366a036698266884667456664466583664846618c6608465f8465f0265e8265e8065e8065e0265d4365cc265bc465b4265ac265a4265a0165904657c565703656826538c652c3652c065203651046500464fc164f8164ec364e4264d4464c8364c0264b4364b0164a436498364902647c5646c4645c4645036420c64143641406408363fc363ec463e0363dc163d8163cc363c4263c0163bc163b4263a83639846360e635c1634c4633c463342632c26320362e8e62d8462c8462bc362b0362ac162a03628c56278562645625c2624c4623c46234262283621c3621426204461fc261ec461dc461d0361bc561b0361a04619436184461744616c261642615c261542614c261442613c26138161302612c1612816124161201611826118061102610826100260f8260f0260ec160e8160e4160e0160dc160d4260cc260c4260bc260b4260b4060b4060b4060b4060b4060b4060b0160ac160a8160a4160a01609c1609816094160901608c1608816084160801607c1607816074160701606c1606816064160601605c1605816054160501604c1604816044160401603c1603c060381603416034060340603406034060340603406034060244601c2601c060103600435ffc25ff035fec15fe035fd435fcc25fc035fb825fb025fac15fa035fa005f9825f8c35f8815f7c35f7425f6835f6805f6805f6805f6415f6015f5c15f5815f5415f5015f4c15f4425f4405f4015f4005f3c15f3815f3415f2c25f2425f1c25f1425f0c25f0815f0415f0015efc15ef815ef415eec25eec05ee815ee805ee415ee015edc15ed425ecc25ec425ebc25eb425eac25ea425e9445e8055e7435e6055e5825e5025e4435e4015e3435e2055e1435e0055dfc15df425de445de015dd825dc845dc415db835dac35d9c45d8c45d7855d6455d5835d4845d3c35d3035d1c55d0c45cfc45cec45cd465cc835cb845cac35c9855c9025c7865c7415c6c25c6035c5825c5025c4c15c4035c3435c2445c1445c0835bd4d5bcc25bc425bbc25bb035ba435b9055b8435b7445b6835b5845b4c35b4425b3445b2445b1c25b0c45b0035af825ae845ad455ac835ab845aa455a70d5a6045a5045a4435a3835a08c59fc359ec459ec059e8159e8059e4159d8359c8459bc359a8559a025998259902598c1598035970459643595c25928d5920259200591435908358f8458f4158ec258e4258d8358c4558b8358a84589c358942588445878358702585c558503583c5582c457f8d57ec357e8157d8457c8457b8457a8457a0257982578c357803577435768357584574455730556f4f56ec256d8556c4556b8356a84569455655056405562c5561c4560c45600355f0455dc555c8555b0655a825598455884554cf553c45530354f1054e4354dc254cc454c4254b4454a445494454844547445468354641545c254542545015448254384542c354242541c2541c054181541025408253fc353f0353b4f53ac253a0353982538c353881538025374353644535c25350353482533c35330353243531835300652f0452ec152d4652c4452ac6529c4528c4527c4524cc523c452381522c3522035210451f8651e8451a90519845159051541514c25148151441513c251303512825120251143510c25104250f8350ec350e4250d0550c4350b8350ac350a03509435088350802507825070250682506025058250502504825040250343503405034050340503405034050340503405034050301502c1502815024150201501c150142501015008250041500014ff434ff014fe824fd844fd414fcc24fc424fb834fac34fa814fa414fa014f9c14f9814f9024f8434f8014f7c14f7814f7414f7014f7004f6c14f6424f5834f5414f5014f4c14f4c04f4814f3844f3024f2c14f2034f1434f0834ef844ef414eec24ee034ed434ecc24ec424e94c4e8c24e8c04e8034e7434e6834e6024e5824e5414e4c24e4814e4804e4804e4414e4014e3c14e3c04e3c04e3814e3804e3804e3414e3014e2c14e2c04e2c04e2424e1c24e0c44dfc44df424dec24de424ddc24dc854dc024db044d9c54d9424d8c24d8424d7444d6c24d5c44d5034d4044d3824d3024d2c14d2424d2014d1824d0844cf844cec34ce034cd044cc434cb834cb024ca824ca024c9c14c9424c8c24c8814c8024c7044c6434c5444c4834c4414c3444c2834c1844c1414c1404c0834bf844bf414bec24be424bd444bc444b98b4b9024b8044b7044b6824b5844b4454b3054b2434b1444b0444af834ae844ad844ad024ac824ac024ab824aa844a9844a9024a8824a8024a7824a7024a6044a5434a4834a3844a3414a3014a2824a2024a1434a08349fc349e8549d4549c4449b444990949804497c1496854954549405493044920448ecd48dc4489d0488c448842487c248703486824868048680486804864148601485c14854248501484c148442483c248381483414830148243481c2481034808247fc347f4247ec247e4247d8347d0247cc147c4247bc247b0347ac147a42479834790247843477444770147643476404764047640476404764047640476404764047601475c1475814754147501474c147481473c347381472c3472814724147201471c1471814714147101470434700146fc146f8146f8046f0246ec146e4246d8346d4146cc246c4246bc246b4246ac246a8146a0246982469414690146900469004688246841467c246703466c146642465c246542464c246442464014638246341462c246281462804624146144460c24608145fc345f0345e4345d4445d0145c8245bc345b0345a4345983458c345842457c245742456c2453cc4534245301452824528045280452804528045280452804528045280452804528045280452804528045241452014514345101450434500144fc144f8144e8444e4144dc244cc444c8144c4144c0144b4344b0144a8244a0244904448c144881448414484044801447c144742446c24468144584445804454144501444c1444c0444814440244382443414424444144441014400443f4343e8343e4143d4443c4443b8343a8443a8043a02439824378843702436c14368143641435c24354243501434c1433c4432c4431c4431c043103430434300142f0442f0042d0842c4342bc242b8142b4142b4042b0142ac142a8142a4142a4042a4042a01429c1429814294142901428c142881428804284142840428404280142800427c142781427804274142740427404270142700426c142681426414260142582424c342442423444228342184420c342081420414200141f8241f0241ec141e4241dc241d4241cc241c8141bc341b0341a43418c6417c441781416c3416034154341444413c241303412824114541101410824104140fc240f4240ec240e4240d8340d0240c8240c0240b8240ac340a42409834090240843407c24070340643405c2404c44040340382402c34020340104400043ff433fe833fbcb3fb423fa833f9c33f9033f8433f7c23f6853f5c33f4c43f4813f4023f3c13f3423f2c23f2423f1c23f1033f0823f0023ef823ef023ee433edc23eb0b3ea823ea023e9433e8c23e8033e7823e6843e6023e5433e4833e4023e3043e2433e1c23e1033e0433df443de443dd833dcc33da0b3d9823d8843d5cb3d5033d4823d3c33d3033d2823d2023d1823d1023cfc53ce853cdc33cc853cb453ca443c9443c8833c7843c6453c5053c4043c3043bf8e3be843bdc33ba0f3b9823b8843b7843b40e3b3043b2433ae8f3ae023ad823ad023acc13ac033abc13ab033aa433a9c23a9033a8433a7833a7413a6c23a6813a5c33a5423a4833a3843a3023a2433a1443a08339f8439e8439d8439c8439b8439ac339a033994339883397c3396c4396033954339483393c3392c4391c4391423908338fc338f0338e4338d4438d0138c0438b8238b4138a4438944388053870438604384c5382c8381853810237fc537f4237f0137ec137e8137e8037e8037e4137e0137dc137dc037dc037d8137d4137d0137d0037d0037cc137c8137c4137c4037c4037c0137bc137b4237ac237a8137a41379833788437841377c2376c437681375c3375423748337441373c23734237244371c237142371013700436fc136f8136ec336e0336d4336cc236c0336b8236b023694736883368023678236702366c1366813660236582365413650136443363c2362c436203361c1361033604335f8335f4135f0135e4335e0135d8235d0235c8235c4135b4435a833578c35702356823564135544354443534435283351c3350c4350813500234f4334c4c34b8334ac334a42349c234942348c234842347833474134644345443444434344341873408433f8433f4133e8333dc333cc433a0b339043360c3354333444333c233342332c233203331433308332fc332f4232f0132ec132ec032e8132e0232dc132d4232d4032d0132cc132c8132c0232b8232ac332a42329c232942328c232842327c232742326c232642325c232542324833244132401324003240032400323c1323813234132301323003230032300322c1322813224132201321c132142320833200231fc131f0331ec131e4231dc231d4231c8331bc331b0331a8231984319413188331784316c3315c431542314c2314033138231302312c1312423118331141310833100230f4330ec230e4230c4830c0130b8230b0230a82309c330981309023088230841307c230703306c13060330582304c330442303c2301c83018130102300c13004230001300002ff822fec32fdc42fd812fcc32fbc42fb422fac22fa812f9842f8c32f8032f7432f6832f6022f5432f1ce2f1812f0c32f0422ef832ec0e2eb432eb012eac12ea812e9c32e9032e8432e7832e6452e6012e5432e4832e4412e3832e3022e2432e1c22e1032e0042df432de832ddc32dd032dc432db052da432d9832d8c32d8032d7432d6052d5432d3c62d2462d1052cf472cd872cc452cb052ca432c8482c6482c4482c2872c1062bc532bac62b9852b4d32b3462b2c22b1072ab182a9862a3982a20629b9a299c729807296c5295852944529305291c5291032904328f8328ec328e0328cc528c8128c4128c0128b4328b0128ac128a81289c328981288062874328701285c528485283c32828528241281442804427f8327e8427dc327d0327c8227b4527b0127a4327905278822774527644276012758227541275402740527304272c12724227201271822710226a1c26a00269432684426783266842654526501264432630526243261442608325f8425e4525e0125d4325c0525b0425947257872560625408252082508624f0624dc524bc8249c824789245882438823e9423c8823ac723595233c7232c4230c822a99228882221a22008218dd21707215082105320e8720d06207d52068520506203862020620104200041ff041fe041fd041fc041fbc11fb811fb411fb011fa041f9c11f9811f9411f9011f8041f7c11f6461f5831f5021f3c51f2851f1841f0061ef821eec31edc41ecc41ebc41eac41e78d1e6841e6411e5051e3c51e2c41e1851e0451df441d9581d8c21d8421d7441d6831d6411d6011d5821d5021d4041d3431d3011d2c11d2031d0c51cf851ce841ccc71cb071c9861c8061c6861c5061c18e1c0061bec51be421bcc61b8131b6861b1161af861ae061ac861ab841a6941a5451a4831a3c31a2c41a2031a0c51a00319ec519d0719c4319b0519a43199051974719701196c119681196411960119504194c1194811944119401193c1192c419242190c61900318f4318e4418d4418c0518a86189c318903187c5186851854518405182c5181851808417f8417bcf17ac4179c41760f1750416f1816e4316e0116dc116d8116cc316c8116c4116c0116bc116a8516945168c216746165c61648516306161861600615fc115e4615cc615c421579315684155841528c15184151411504414f4414f0114e4314dc214d4214cc214c8114bc314b4214a8314a0214943148441480114743146c21460314582144c3143c4142c4140c813ec813d8513bc713a0713886137061358613406132471304812e8712c881290e12747125c6121d01208511ec711a131184711354111c61100710b531098710494103060fc1c0fac50f9460f7870f6450f4c60f3070f04b0eec60edc40ec070eb040e9470e8440e58b0e5020e4820e3840e2c30e2810e2410e1c20e1420e0440df830df410df010de430dd830dcc30dc420dac60d9460d8050d6860d5450d4050d08e0cf060cdc50cd420cc050c7530c5c60c0170bf040bdc50b9d00b8850b7060b6430b5440b4440b3830b2840b1840b0840af840ae840ad840ad410ad010acc10ac030ab820ab020a9c50a9810a9410a9010a8430a7c20a7420a6050a5040a4040a2860a2020a0c509f4609e8309dc309d0309b8609a8409945097c6096850958409445090ce0900308f0408b1008a0408904085100840407d9a07b88079c707846076c606ea106d0606c0406b04062240600805e080552405386052450510504b1804986048060415b03eca03d4603bc6035d8034c4033c402e1702d0402b47029870221e01e8e01d0601b86014db013460118700fc70099900026 0x7bc8071ef231c7bc8c71ef201c7bc8c71ef20107bc8071ef231c7bc8c71ee63287b80071ef06287b800a1ee801c7bc18a1eee0287ba8071eee6287b88ca1ee031c7bc0ca1ee40287ba8041ee63287bc0071ef06287b880a1eec01c7b998a1eec0107bb18a1ee83287bb8c71ee63287bb0071ee60187b98ca1eea01c7b98c71ee80287ba98a1ee80287b88071ee600c7b98061ee600c7b98ca1ee401c7b998a1ee20107b998a1ee00107b918a1ee20287b80071eda01c7b70041eda0107b70071eda01c7b680a1eda0287b600a1ede0287b78ca1eda6287b68ca1eda6287b680a1ede01c7b60041eda6287b70c71edc31c7b68c71eda3287b68ca1eda6287b60071ed80287b58071ed60287b50041ed40107b50071ed40107b500a1ed401c7b518a1ed431c7b58071ed601c7b50041ed40107b518a1ed20287b480a1ed00287b400a1ed001c7b40071ed20287b48071ed29307b400a1ed09307b380a1ece9307b30041ecc01c7b30071ecc31c7b30c71e949347a918d1ea43347a518d1ea49347a424d1e6c01c7a418d1e8c6347b28031ebe6287b28ca1ea031c7b180d1ec801c7b1a4d1ec46347af18a1eb80347a780a1ec201c7aa0cd1e8e3347a28cd1ebe6347a20cd1ea231c7b000a1ea83347a70c71ea60107a980a1e7803479a0041e6801c7a30cd1ebe0187a324d1eba00c7ad0cd1ebe0247afa4d1e863347ae8ca1ebc01c7a48cd1e943347a40cd1eb46347a18091e926347ab8ca1eb46287ae80c1eae6347ac8071e6c0107ac8071e7e03479f00d1e7a03479b0041ea43347a918d1e923347a398a1e8a6287a3a4d1e8e62879b80a1e8a9347a318d1e8a6287a20031eb66287a80ca1e8831c7ae00d1e8c6347ad8031eb43287ad80c1e6c0287ad0ca1eae3347ac8041eb20107ac0cd1eaa0107ac18a1eb06347ab8c71eae3347ab0071eaa6287a30cd1ea20187a318a1ea000c7a518a1e760287a418a1e6a0287a50cd1ea43347a924d1e9462879d00a1e9033479a00a1e906287988071e923347aa0ca1ea602879a0071ea83287a98ca1e6831c7a918a1e9c3347a88061e9c6287a80031ea26347a80cd1e8631c7a780a1e9c31c7a724d1e8600c7a68ca1e9a3287a600a1e980287a58ca1e9431c79f8071e9031c79e8071e966287a180c1e923287a30c71e8e31c7a28c71e923347a50cd1e926347a50c71e7c01c7a4a4d1e8e31c79e0071e903347a40ca1e620107a3a4d1e8c3347a28ca1e880187a324d1e8600c7a324d1e8400c7a2a4d1e889347a18cd1e843287a080a1e8001c79f8cd1e7e31c79f0071e7c03479e0071e7a33479e8ca1e6201079e24d1e6203479d80d1e7693479d00d1e7463479c80d1e7003479d80a1e7402879c98d1e7262879c0ca1e7033479a80d1e6a93479b80d1e6802879ba4d1e6263479900d1e6801c79980d1e6203479b00a1e6c31c79b24d1e6e62879b18a1e6a02879a24d1e6202879a18a1e6432879998d1e666287988c71e649347988cd1e1431c7840c71e4693479498d1db00287948cd1e0202879198d1e5293476c0071e4293479098d1e1431c78f98d1dac02878d8cd1e1031c76b8cd1dac32878900d1e560287808cd1e1e0347798041e5e3347958ca1e263347958ca1de60287950cd1e4033478f0cd1e543347940c71e3e33478fa4d1e3603478880d1e4c0287970cd1e0401c7910cd1e0201c7918cd1e423347980071e5c63477f8041e5e01c79118d1dee0107960ca1e5c62879618d1e3a03478d00d1e320347810ca1e600287808ca1e2603479780a1e2a03478a00d1e6062877f80a1e2693479798d1dee01c7788041df40287948cd1dee02879498d1df202877c00a1e4433477b8071e4062878f18a1e4093479018a1e3c93478f98d1e3c62878f98d1e5c3287970ca1e583347968cd1e5a62879698d1e5831c7960cd1dec02878f8cd1e3e62877a80a1e4662878700a1daa01079098a1e0c0287918cd1e5233477980a1e5293479198a1de801c7908cd1e426287910cd1de601c7958071de632878980d1e560287950ca1e543287788071e5262877600d1dd602877500a1e5033479418a1dd20347940c71e4e01c79424d1dce01c79380a1dce0107930071e4c3347728041dca0347928ca1e4a32878c0071e2e3287920ca1e2c01c78a8071e4631c76a80a1e3a01c7908c71e3401c79218a1dc00107910ca1e2601c7890071e3e31c7888071e4031c78f0c71e2001c78e0071db60107910cd1e1e01c7918cd1e446347918c71db201079124d1db00107900c71e423347908ca1e4093478500a1e3e33478f0ca1e3e93478d80a1dae01c78fa4d1dac01c78f24d1e1002878e8cd1daa32878e8c71e3201c78e00a1e360107850041e1001078e00a1e1401078d80d1e1001c78d0cd1e3432878c80a1e3233478c0ca1e200287898cd1e2432878780a1e2a33478a0cd1e3062876d80a1e2232876b8041e2e92c78b18a9e2662978a9881daa31e78a0c75da631477000a9db201e789a4d1e2463476c0071e2233476b0041e2062876d80a1e1e63476c80d1db001c76b80d1dac02878700d1e1c93478680d1e1c02878698d1e1a62876a8071e0602878500d1e1003478480d1e1801c7838041e120287858ca1e1231c78518a1e106287858ca1e1462878498d1e1062878380a1e0c03478324d1e0a03478300a1e0a63478298a1e0803478200a1e0863478180d1e06028781a4d1dea03477aa4d1df40347790071df493476c18a1dbe33477b00d1dec93476b18a1e0293476c00d1dd8028780a4d1df203477980a1e0293477a00d1dee02877ca4d1de863476c18a1dac03476f00d1de402878098d1db40347798071dfc63477918a1dba03476b80d1dcc02878118a1e0002878098a1dbe03477f00a1dc203478118a1dfe02878098d1db203477b8071daa03476a00d1dfa32876980d1e0062877f8ca1dbe93477f18d1dee31c7788071dca03477800d1de063477780d1dde93477e8c71dda03477e18a1ddc02877d8071dda6347690041df062877d0ca1dee9347760cd1df232877c24d1de432877c24d1dee62876f8cd1dec02876b80a1dea028779a4d1dd803477a00a1de662876f80d1de402877898a1dcc01c77898a1dca01c7780071dde0287770ca1dda01c77624d1dd663476f8c71dd203477500a1dd203477380a1dd00287738071dcc3287728c71dcc6347728cd1dc862876e0ca1dbe63476f18a1db432877098d1dc862876d8ca1dba62876b8c71dc692c77118a9dbe6297709881dc032a76c8c79daa01e76a0075da600876fa4d1dbc63476c0c71dba63476b0c71db862876d8ca1db463476c8cd1db031c76b98d1dac62876a8cd1da86347698cd1da402876700a1d9e01076780d1d9a0287688071da20347680c71d9c0107680cd1d9e3287668041d9e33476700a1d9a02876718a1d9a0287660041d980107660041d980347660c71d989347658041d9401076480a1d920287640071d9001c7658cd1d9433476480a1d9631c7650c71d9001c7658c71d9432876498a1d900347640ca1d420287508071d3e02874f8071d7c01075e8041d3601074d0041d7201074a8041d820287628cd1d7001c7600041d7e0287608ca1d7e02875c0c71d8803474880a1d6a01c74e0041d6601c76298a1d860287590071d8a9347570041d8a62874b0041d200287588071d580107578041d6001075780a1d5e02875600a1d5e0107548041d1e0287540c71d8e32876300a1d4e0107638ca1d4c0347630ca1d4c0347528041d480107518041d440107508041d8a31c7620071d4001074f8041d3c02874e80a1d3802874d8071d3401c7628c71d2c02874a8071d8a93474a0041d3c03474e80d1d3802874d8071d3401c7620c71d2c02874a8071d8893474a0041d7c01c75e8071d3801074d8041d3401074c0041d2e01075d0071d2e01c74c8041d7201c75c0ca1d86034761a4d1d2801c75c0c71d8403476198a1d5c03476118a1d2c01074a8041d8493474a0041d4a01c7528031d4262875f00a1d3e62875c80a1d66034759a4d1d4203475a80d1d6a93475098a1d7a02874f80d1d7032875900d1d6493474f98a1d2801c75100d1d3803475200d1d8232876000a1d7031c75000d1d8232875f80a1d7031c74b00d1d260347600ca1d7e02875480d1d7c02875e80a1d6803475a24d1d7862875d8ca1d7402874b80a1d3203474c8071d7202875c24d1d5c03474a00a1d7062875680d1d5a93475b98a1d2831c75500d1d6c01c75524d1d2402875a8ca1d6801c7598ca1d6462875700d1d5231c7480071d623287560041d6031c7578041d5c9347568c71d580287558071d5401c7548c71d1e01075498d1d4632874f00a1d4432874e00a1d5092c7521881d4e32a7500c79d4c02a74b0079d260087528091d4231c74d8071d3e31c74a8071d4863475198a1d3a02875118d1d4231c74d0071d4093474f8ca1d2801074f18a1d3a02874e18d1d3631c74d0071d3203474c00a1d2e01c74b24d1d2a32874a0041d2663474918a1d1e0347488071d220287480c71d1e0107480ca1d1e02874798d1d1c01c7470071d1c0107470041d1c0347470071d1c33474680d1d1a01c74698d1d1803474580d1d1203474600d1d1603474480d1d1803474580d1d1203474500a1d1831c7458c71d1201c7460c71d1632874518a1d1232874400d1d106347410c71d0e03474398d1d0431c74300d1d0a03474400a1d0e02874300a1d0a02874100a1d023287430c71d0a01c74098d1d0c3347410041d0a3347410041d0403474200d1d0603474000d1d0003474080d1d0802874180a1d086287418ca1d0893474118a1d0693474118a1d020347408071d0001c73d8041cf401073c8041cf001073e80d1cee02873b00d1cea03473a00a1ce401c73880a1ce001c73780a1cdc02873680a1cd803473f00a1cfe0287348071cd00287338071ccc01c73f8071cfe63473f00d1cee02873f18d1cfa62873f0071cd863473f18a1cec03473a80d1ce80287390071ce20287380071cde02873700a1cda02873600d1cfa02873e00a1cd201c73400a1cce01c7330071cfa01c73618d1cfa62873e0071cf863473c8c71ce401c73c0c71cf633473b00d1ce202873d0cd1cea0347380071cf631c73d0c71cf631c73d0ca1cde02873700a1cda02873c8ca1cd803473b80a1cf032873a00a1cd201c73400a1cce01c73c98a1ccc01c73c18d1cee01c73618d1cee62873980a1cec31c73a8c71cec31c73a8ca1ce801c73a18d1ce60347398071cda01c7360071cd601c7350071ce432873480d1ce00287388c71cde01c7390ca1ccc0107388cd1cd23347380ca1cdc01c7378cd1cdc034736a4b1cd862a73598a5cd46207348ca9cd03297338c51ccc02a72f8041cbc01072e80d1cba03472e0041cb603472d80d1cb401072c8041cca33473200d1cb001072b80d1cac0347328ca1caa034732b0f1ca802872b80d1cac0347320ca1caa03473230f1ca80287298041ca40107288041ca00107318cd1cc40347278041cc6c3c72700a1cc4c3c72700a1cba02872d80a1cae01c72b0071cc233472a8071cc2c3c7270071cba02872d80a1cae01c72b0071cc033472a8071cc0c3c7270071cb434072e0c71cae34072d8c71cbe33472c8d01cbe32872b0d01cba31c72f0cd1cba03472e0cd1cb603472c0ca1caa03472d0cd1cae03472c8cd1cac03472d2501cb234072c30f1ca802872b9901cac34072ab0f1ca801c7288d01ca43287280d01ca6334729a4d1ca23287292501ca0328728b101ca0640727b0f1c9c0287258d01c983287250d01c9a328726a4d1c9632872624d1c94328725a501c94640724b0f1c9002872400a1c8a03472298d1c3431c71da4d1c7663472200d1c8863470d0c71c6803471880d1c5a01c71d8cd1c8e01c7230071c740347168ca1c8e02871a80d1c5a32872300a1c8e32872300a1c6003471f80d1c7c0347150041c8a02872200a1c7662871780a1c7633471d98a1c5401c72180a1c4e03472100a1c8202872000a1c8201c7200041c7e01c71f8cd1c7c01c71f0cd1c7a63471c8cd1c7a02871e0ca1c7001c71e0ca1c6e01c71b0071c7631c71d0071c680287198071c6401c71d8c71c7633471880a1c3402871d0c71c743347180071c6c32871980a1c6831c7188071c7292c70c1881c7032a71a8c79c6e02a71b0ca1c6402871a8cd1c6833470d0041c6632871900a1c6233470d0041c6002871818d1c5e034717a4d1c5c03471780a1c5c62871718d1c2402870d00d1c3c03470d80d1c5a62871600a1c5a62871580a1c3203470c00d1c586287158ca1c4803471180d1c5401c71480d1c5293471400d1c5093470f00a1c3602871518a1c4801c71518a1c4601c71480a1c5001c71380d1c4c02871380d1c4a02871300a1c4a01c7120ca1c4631c71218d1c4663470f98a1c3a32870f18a1c3632871124b1c4262a7100ca9c3201d70c0021c3e62870e0ca1c3c93470d18a1c3a62870e0ca1c3693470d18a1c3263470c18d1c2a03470b8041c2803470b0071c2803470b80a1c2c02870a80d1c2a02870a0071c2603470980a1c2663470900d1c2432870924d1c2202870880a1c220107088041c2203470880a1c2233470800d1c2001c70818d1c1a0107060041c180107058041c1401070480a1c0e01c70300a1c0a02870200a1c0602870780a1c000286ff8071bfc01c7078071c1e63470480a1c0e01c70300a1c0a02870200a1c0602870700a1c000286ff8071bfc01c7070071c1c6347058c71c0e01c7050c71c0c0287068ca1c1832870280a1c0802870180a1c163287050ca1c1202870000a1c1a31c7060041bfe01c70598a1bfc01c70518d1c100287048071c1263470400d1c1001c7018071c0401c7008071c0e3287030c71c0a01c7038ca1bfc0107030cd1c0801c7028cd1c08034701a4b1c046297009881c003296ff8c51bfc02a6fe8071bf80106fe80a1bf80286fd8101bf20106fd80a1bf66406fd0101bf401c6fd2501bf20406fc8c71bf2c406fc00a1bf00286fc00a1bf001c6fa8071bee01c6fb00a1bea0286fa0071be601c6fa0d01bea3286f98d01bee3346fb24d1be86286faa501be66286fa3101be66406f80071be401c6f880a1be00286f78071bdc01c6f78d01be03286f70d01be43346f8a4d1bde6286f82501bdc6286f7b101bdc6406c40d01b109406e324d1b0e34069900d1b0e9406f6a4d1bce63469880d1b8a9346c30d01a460346c32501bd69346f118d1a440346d68d01b0a3346c20d01b5c3346d6b101b089406f68cd1b663406be0c71b66c406f624d1bcc6346ab0d01b1c3406c58c71b1c9406f4a4d1bbe6286a98d01bd63346eca4d1b583406d63101bd49346a198a1bd23346ec24d1b563406d5b101bd093469f98a1b543406d53101b8cc406c18d01bce3346f2a4d1bcc3346b88ca1bca9406d88d01b043286f2b101b8c9346c08d01b6433469800d1b62c406f224d1b026406f198d1a5e0346e2b101b003406f10cd1bb2c406d48d01a863346eca4d1b503406bf8ca1a420346e2a4d1afc3406f08cd1a3a0286d43101bc09346bf1901a8662869000a1b989346ef8cd1b143286ef0061bb0c406d38d01a7e3346e62501bb09346d30d01b1a3286eb8061b4cc406a09901a8063469f98a1a7c00c6ef2501bae6406e418a1b4a3406b60ca1a7c31c6ee8101bb80346aa8d01af83346e39901a943406be8c71b846406be18d1aac6406be18d1afa3346ed80d1a760406ed8071ba86346af8d01ba63286ed18d1aec3406eb0cd1bb26286a88d01bb06286a78d01a9a3406ed18d1baa3346bc0c71ba20346ec98a1a8c3406bb8c71b9c0286e61901bb06346a10d01b1a31c6eb8091aec6406eb18d1baa3346e800d1aa69406e51901b1a31c6ea30e1ba692c6bb18d9ba46356ba9881af03366bb8ca9adc31e6e780d9b9a02a6848075a0e0086e88cd1ba00346e78071b9c32869b8101b9a01c6998d01a123286e618a1aa63406e50ca1aa43406c58cd1b98c406a08d01b963346e40061aa6c406c598d1b9631c6e53101b166346b30d01ace3346e01901b926346cf8d01b883346e398d1aac3406e10cd1ab63406e318a1ab43406dc80a1b8a6286ac8d01b6c0286ac0d01b7c3286e4a4d1b863346de8ca1b9003c6e3a501b8c6286a40d01b823286dc00a1b8a6346a20d01b7633468e8071b3e9406e224d1b863346ab3101b849406e08ca1b6e0286e030e1b3e9366dfa4d5b3a92c6df1881b7a3366de0ca9b7631e68500d5b7402a6da8079a0c0086dc98a1b7032869c8101b6e0286db18d1a3a31c69a8101b6a0346b28d01ae431c6b20d01b683286d818a1b663286d924d1ae23346d88ca1b609406be0ca1b60c406d798d1aac34069580d1b5c9406d68ca1b52c406d618a1b4ec406d598a1b543286d4b101b409346d418a1a360406d3b101b489346c518d1b4c6286d28031b486286a98d01b163286cd98a1acc31c6d1b0e1b4492c6d098d9b4062a6cf8cd9b2c3356cf0c75b3a31468900d5a3402a6ce0049a0a0086cd98a1aca31c6870071b2c6286cc0cd1b343286cca4d1b303346cb8ca1b200106cb2501b2a3286ca0c71b260106c918d1a249406c898d1b200286c78071b186286c70ca1b1a9406c50d01a823286b60061b189406c698a1aa63406c63101b163346c524d1b126346a98c71b103286c1b101b0e3286950101b00c406c30ca1a320406c2a501b083286c1b101b049406b88d01b023286948101b00c406bfa501afc32868c00d1afa6346ab0d01af83346bd80d1ae46286b38c71a1a01c6bd30e1af292c6bc18d9aee62a6bb0cd9ad63356b70c75aea3146ba00d9ae602a6848045a080086b918d1ac831c6860071ae29406b81901aac31c6b598a1ada3346b78ca1adc9406b68d01ad23286b60061ad6c406b50cd1ad231c6b419019bc3406b30ca1aca31c6858041ace3346b20c71ace6406b32501aca9406b20d01abc6346a60cd1a7a0346ab1901aaa6346a50cd1a760346b1b0e1abe92c6b118d9aa66356a898a9a9e6296a69881ac23366a30ca9a8431e6b000d9a6e02a6998075a060086ad9901ab46406aa18a1a9232869d00a1ab26406a818a1a8a32869b00a1abe9406ac1901abc9346a58cd1aa6c406a918d1a8231c6aeb0e1ab89366ab24d5ab692c6ad18a9ab26296ac1881aae3366a40ca9a8831e66f00d5a7202a69a8079a040086ab3101aaa9406aa18a1a8e3286a9b101aa46406a718a1a8031c6a8b101aa06346a18c71a9ec406a718d1a7e31c6a6a501a989346a58cd1a780346a52501a926286a40d01a8e32869c00a1a8cc406a298d1a883406a18c71a6801c6a13101a823406a00cd1a7e32869f0061a7a93469e00d1a7694069d18a1a7234069c00a1a6ec4069b18d1a6a34069a0071a66c4066f1901a649406950101a6202869824d1a5203469780a1a4e04069400a1a5c93469698d1a4a04069600d1a566346938c71a54c40694a501a506406928071a4ec4069324d1a4a6406920cd1a4694068c8101a44028690a501a3a93468d8101a3003469000a1a3e63468b0101a2e02868f24d1a3a62868a0101a3803468da501a3463468b0c71a32c4068c24d1a2e64068a0071a2cc4068aa4d1a286406898ca1a223406848c71a226286890ca1a22c4066f0d01a160406880071a1e0286860041a1c31c6858041a1a3346860c71a1694066f0d01a1433468519019bc6406848ca19bc34068419019bc31c68180d1a0e01c68100d1a0c0286828ca1a060106820cd1a04010681a4d1a043346808041a0001067f80419fc01067e80419fc34067f8c719fa3406808cd1a0062867f0c719fe64067e8c719fcc4067e8d019f801067d80419f401067c00419ee01067b00419ea01067a00419e601067900419e201067800419de01067700419da01067600419d601067500419d201067400419d001067380419cc03467280d19c803467180a19c402867300d19ca03467200d19c602867100a19f893467c18d19dc33467300d19f693467b18d19f893467b98d19ca03467d24d19e662867180a19f694067a98a19f494067918a19c402867c80f19f093467b98d19da33467a18d19e26286760c719ec94067a98a19e864067818a19d631c67999019e463467899019e06346778cf19dc9346768cd19c80346760d019d63346750d019d233467400419ce34067324d19ca63467200d19c664067118d19c204067000d19be01c66f19019b201c66d80719ba34066d00a19b202866c00719ba32866b80719ba64066e0d019b832866e25019b034066c8ca19ae34066d8cd19b493466c18a19b294066b98a19b0c4066b99019a401c66a00719ac34066980a19a402866880719ac32866800719ac64066a8d019aa32866aa5019a23406690ca19a034066a0cd19a693466898a19a494066818a19a2c4066819018ae3405d080d18ae9405d000d194093462b0d017c20345c480718ac940667a4d198e6345f000d16aa01064fa4d18aa3405db80d18aa940666a4d19846345db00d175801063e0d018a83346298d018fa33463e31018a69405ea00d199e3346410d0189631c5cf80d1904c4066724d198c63460e0d0173c02862f8d018b831c5ce80d18be94066524d197c62860c8d017380346668cd196a93463d8d018f6c4066624d181262866580d199433465a24d18f434063d310199293460298a199003463c8d018f2c405e980d173602865031018a43406638cd198a9346630cd187a3285cd010198a9406400d018a23285cc80d198ac4065024d18a03406408cd1730028640310198893462819019866345cb80a193ec406278d0198433465ab1018f03406048cd17a404065aa4d18ee3406270ca193e9346268d0198233463bb101980934626990181262865f80d195493465f0cd18b23285cb0101968c4063b0d0180a3345e8810195494065a24d18ea34062f0ca18eac40603990180c63460298a197a03465e00a18363406258cd197402865099018203406260c7197202864e190189663465c00a183864062598d189833465d80d196e028601810197601c645990197463465c8cd17da04065c00d196e01c65898d184a3406580ca196c6346220d0196633465a98a182e34065a18a182a3406098d0196c6346590cd188c31c65a98a18183406228c7195464065a18d181034062f0c7188864065998d196433465700d183294065419018bc31c658b0e196092c62218d995e635621988188c3366228ca987431e65680d969c03565600a99560295a1802195c03465680717e804065600717e23406558ca195462860c8d0195032860c0d018b833465280a1954c406038d0195233465380d172202860cb1018b86346548c71950c4062e18d194c03465200a194e31c5fd810194c01c65298d172231c5f4810194801c6180d0186433465180a193464064680d19446346378d0193c33464600a194263460e0d0193833464580a184234064500a19406286100d0171203464980a193e62860f8d0192202860f0d0193032865124d193a33464b8ca171601c650a5019406286070d019363285c5007193e6346050d0192a334637a50193c93464e8cd191001c60e310193894064d8ca19240286438071934c38637a4d9932935636a4b193062064b8cd992c32a64a8c7992802a5a600a592001e64780756820085c498d192662860081019240286000d0169833464700a169601064898d17e404064800d17e03406478cd191c034646b0e1918936645a4d591492c5c498a99126295c398817163365c50ca99100365f400d190e02a6168d0187e31c64300a18583406428ca19080285c1807190603464180a18fe6286410ca16f6040640a4d187a3346400ca16f404063fa5018963285bc80d18fec4063f18d18383405ee80d16f002863ea5018f832863c31018f662863b31018f462863c8ca18f0c4063824d18ee62863b31018e893462c98d18ea62863a18a183234062e0ca18d66286180c718e6c3863924b18e263663818a98de3366330cd58dc31d6368c5176402a5d480a58d80125a6004567e00863598a185a31c63318a18d03346350ca18d29346340cd18ce32863325018ca3286320c718c601063118d16123405a280418c263463000718ba62862f8ca16ee04062f25018b23406038ca17940405bb00d18ba94062f18a183234062eb1018b833462d80d18b402862ca4d18b063460c8c718ae3285ba01018a4c4062b0ca17b80405b7007189ec4062a8ca176204062a25018a632862931018a294061e8d018a03285b980d189ec40627250189a32862618d18383406258cd189403462480a187e6286190c716e20345a88071890c38623a4b188c63662298a988833661c0cd587431d6218c518840365eb80d588202a62000a567a00861f98d185831c5b800a187c03461ea50187864060e0c716d603461c18a187233461d8ca16d404061d250187234061b0ca16d203461c310186e33461b0c7186a02861a19016ce0345ebb1018660346180ca185a31c5a800418643346160c716cc028619190169e03461880a186094061780a185c01c616a50185834061580a185401c61218d18243345de01018080345f700a183864060d98d182033460180d17da028614b0e184a92c61418d983263560b98a982a629609988184e3366060ca981031e61300d96120355fa00a97e202959e00218426405f600a184064060d18a181e3285aa80d180402860f990182c6286058ca17580345f980a184a94060f19017fa02861224d18223345fe00a17d401c60cb1018306346038c717f60345f480a1846c3861124d9838935610a4b184062a60f98a583c62060e8cd981c32a6050c7980202a60000a57e401e5f800757d001c59d8021838c4060da5018346286068ca17ce01c60cb10183064060a18a180c31c5f300a182ec4060b18d181231c5fd00d182ac4060a18d180a31c5fc80d18269405fc00a17ca01c60924d18223345fb80a17c801c608250181e6286070d0181a3285f18071818c4060598d18143406048c717ec034604310180e3406030cd180a3285fa80d17c40285de2501808934601a5016aa63460118a1802340584b10180064058401017de02858630e17789365ffa4d577492c5ff18a97586295fe98817f83365fd8cd57f431e5fc8c757f03145fb80d97ec01e5fa80497e8c405d624d17e66345f90d017e2c405f819017de034585b0e17dc9365f6a4d57d892c5aa98a97d66295a998817d43365f48cd57d03345f38ca97cc3295f28c517c80365f180a97c40125f0a5017b80405f000a17b40405ed80a17be9345c48ca17b00405ef00d17ba6345ed0c717b8c405ed99016dc3345ec00717b4c405eca4d17b06405aa80a17ac3405a60c717480345a400417ae6285eb0ca17460405ea80a17ac9405848d0168e0405d100d168e0405ea80a168a0105ea00a17a4c405e100a17a2c405e080a17a60285e9310177c0285e8b1017a09345e500d177a0285e818a17860405e480a179e6285e4007179e6285e3807179c0285dc810179a0105e60ca179601c5e524d17926345e180717903285e38c7169e0105e330e178a92c5e218d97866355e118a97826295e0188177e3365df0ca977a31e5de00d97720355d600a97760295dd002177231c5dc007176e9405d8810176c0285d781017600285daa4d175a0405da00d176601c5d918d175e31c5d8b1017606405d6807175ec405d724d175a6405d600d174e3405d40cd174c3405d58cd17540345d4a50174e6285d4250174c3285d1810174ec405d3250174a0345d225017460405d100a17429405ba01017400285cd310173e9405c698a16f60405cf00a16d601c5cb310173a9405bb81017380285cd80a1734c405cca5017309345bd01016e60345cb80a172cc405c8a4d16ec0345ab00a171a9405caa4d17286345b001017260345b900a17206345c218a16e20345b280717249345c898a16ba0405ba80a17206345c198a16cc0405b2007171ec385c724d971a9355c624b17166365c518a971232a5c40ca570e3145c300d96b80345c280a97086345c198a16e00285b180716de0345c118d16dc0345c080717009405b681016fe0285bf18d16fa3285b600d16f801c5bdb1016f49405bc99016f06345b58cd16c031c5bbb1016ec9345ba98d16ba01c5ba30e16e69365b918d96e26355b818a56de6205b70cd96da3355b60c516d60365b500d56d20295b300796d001d5ae00716ce0085b325016ca3345b20ca16c631c5b130e16c29365b024d56be92c5af18d96ba6355ae18d16b662a5ad18a56b26205ac0cd96ae32a5ab0c796aa02a5aa00a56a60085a780416a00405a900716a00105a88cd16a09405a7a4d16123405a70ca168c010584b10168a0345a7310169a034584010168a0345a680716123405a301016983345a580d16946345848c7169201c5a418d168c31c5a3807168cc405a280d16883345a10c7168003459f00716740105a20d016780345a1807168434059d80d16820285a0190167e32859e004167c64059e8cd167601059e24d167633459d010167231c59c007166e01059c8d0166c01c59c98a166a01059cb10166801059c0d0166c01c59c18a166a01059c310166801059b8d0166c01c59b8c7166a02859bb10166801059b190166a04059a00716540105948041650010593804164c01059280416666405920041646010599190164401059080416400105988cd166003458f804163c01059998a163a01059918a165c32859680a163801058d804166662858d004166463458c804166293458c010165e03459824d163004059780d162e01058b00d162a03458a00d16200285970d0161e02859718d161c0285960071618010585804162c03458a80d162803458800a165a34058780a165a63458700a165801c5960101618010585804165603c59524d164e6345908cd162c034594a4d164a63458f0cd165493459318d162a03459424d164662858800a165294059218a163a340594250164462858e0d0161e02858d8cd164e93459318d164a94059218a1634340591990164463458c8d0164293458a00d162e3345860041640c3858fa4d963c92c58e98a963862958d988163432a58c8c79630036587007961a011584002162e340585804162c93458a98d16280345898101624034588807162064058798d161c0405868d0161401058601016160345850071612c4058400d160e31c5838d0160e628583b10160c31c5830d0160c628583310156601c56f00315bc31c55a00a160a93458098d158e034559007160693457e98d157a03455880715e234055800a15e2c40557807160a33455701015e634055680a15e6c4058224d160063456300d155801c5818cd155604057d24d15e034055e00d1554028578310160493456818a1576028554807160233454d807160033454d00715e434055380715e4c4057fa4d15fc63453880415fa33454980715f4c405778d015a033454900715f49345770d0154001c57731015f893456818a14de01056d8d0155001c56a8d0154e034553004154e334566810154a02856e8d0154801c57d98d15f233457b80d154601c57d18a15b234057a80a154401c57d98d15f033455081015f46285690d0154003457c98d15f033457b00d153c01057b98d154234057b00d15ea6285500cd15940405720d0153a01c5718d014da03457a0ca14d803454e00715e632854600d15e4328545007151601c5788ca1512034577b1015e062855c8101510034577b1015dc62854100415da6285720c7150e02853480715da6285718c714d404054300a15d63345760ca150a03457300415d63345750ca150201c5748ca15d031c54200715ce01054180a150232857300d15ca01c5720ca15c631c53f80714d001053f00415c894053e80415c694053380d15b863456b8cd159e03453e00415b663456a8cd159a03453d80415c4c3856ea4b15c263656c98a95c03365690ca95be03656500a956a01153d00414ca00856f00c14f201056d18a15a832856600a14f001056c18a15a232856480a14ee01056ea5014ec01056e24d15ac33456700d14ea01056da5015b46285698ca159602853a00415b2c4056c18d15a031c56400714e601056ba4d15ac33453901015aa94056a18a15a632853880d15a4c4056898d15a031c53780a159e9345670cd14e4040566a5015986285658ca14e203456531015926345640c714de02854d8cd158e02854d0cd158c0285538c7158a0405628c71514028562b10158893456198d14e20105380c7157c04056100d15820285600ca152e03455f8ca152c03455f0d0152a01c55f0c715280285498cd157a02855e250152433455c810157602855d24d154031c55c0101572c4055c0c7150402855c310156e93455b18a14de01055a8d0156a62855ab1014e003055a0c61566028557310153634055900a1556c405498d01562028558250151204055780a155cc40556a5015343405460101558028555b1015549405490cd151004055480a15506345538cd14f604055300d153a6285368c714fe04053f007154ac3855224b154663655118a95423365500ca953e31454f00d94f403454e98d14d831c54380d14fa01c54e0101536c4054d2501532640545010153001c5380ca152e04054b00d152a02854a0041526c4054924d1522640541010152001c547990151c340540010151a01c546250151664053d8c71514040544b0e151093654398a550c6205428ca54fe31e5420c754f431c5418c51504036535007950201254000214fec4053f0cd14fa31c533804143cc3853e24d94f693553d24d14f292c53c18a94ee62953b18814ea33653a0ca94e631e53900d94e202a53800954de01e53700214da3345360c714d403453380414da33453401014d833453580a14d46405348ca14d001053425014ce03453300414ca03453280414cc940532a4d14b401052c80414c834052c00a14c434052c00a14ae01052b00414aa0105320ca14c402852a00414a603453080a14c864053180d14a402852980d14c602853119014c203452900a14b603452980414c034052c00714c032852780714c094052f80d14a401052f00d14a601052f00a14ba34052c00714ba32852780714ba94052e00d14a401052d80a14aa34052d0ca14a834052c8cd14b002852b98d14aa31c52b19014a831c52780d14aac4052a19014a603452900a14a201c52818d149e034527007147e01051f004147a01051e004147601051d00414720105268d0148e04051c004146e0105260d0148c04051b004146a01051a0041466010519004146201051880414600105250d01488040517804145c01051680d14580345258cd149203451480d149a62851401014986285250ca144e04051300d149a6285128101498634512010149693452400d149463451101014420405200041440034524a4d1490034520810143c01051680d14580345228cd148603451480d148e628514010148c6285220ca144e04051300d148e628512810148c634512010148a93452100d148863451101014420405208041440034521a4d1484034520807148004050f004148001c51f8cf147c93451d98d146a33451680d147a93451c98d145203451f24d147463451a0cd147893451b98a146032851ea501470628514010147894051b18a145e328513810144c03451da4d147463451ca501470628512810146e64051b18d144804051aa4d146863451600d14663405190cd1462010518190145e634511010144204050f004145cc4051000d145a93451600d143e03450e8041456c3851524d945292c51418a944e629513188144a32a5120c794460365110079442011510002143e04050e004143c01c50e81014380344ff8cf1414340505310143693450a98d140e340503b10143293450898d13cc03450d8cd1412340504b10143493450a18d13d203450c8cd140c34050c00d140c94050ba4d13e662850b00d142a33450a0cd1410340504310142693450918d14223344f98cd13ca0405028d01420034502a50141e9344f998a141c0344ff0d013f83404fc0d013e40404fe8d013f434050680d13ea34050600d141603450698a14183284f781014160285050ca14123285040ca140e3285030ca13ba0405028ca13b804050200d13fc9344fe18d13f03344f900d140693450118d140233450000d13fec3c4fea4d13f46284fa8ca13de0344ff25013f66284fb8ca13fa9404fc98a13e83284f700a13f89404fd98a13ec3284f880a13f46404fc98d13e631c4f600d13f09404fb98a13ec3284fa99013e86344f98c713d60344f925013e232849581013d401c49730e13e09354ea24b13de6354f718813da32a4f60c793d601e49501013d40344f480a13d00404f40c713d0c404f398d139c0404e780a139c0404f300a13cac404f225013ba0404eb80a13cac404f1a5013b80404eb00a13c89344f198d13b20404ed80d13c43284f080a13a40104f00ca13a60404ef80413bc01c4eeb1013b89404ed99013b201c4ed30e13b29354ec24b13ae62a4eb0ca93a60354ea80753a80084e98c713a40344e8807139a0404e800d139e0284e68101256040495010139c01c4e680713980344e600d13980104e600413980344e5807139401c4e500713940344e500d13920344e480d13920344e480a12e80104b980412e40104e298a12e20104de8ca132c0284b800413886284b780413906404e10d013520404b700413783344ca80d12da0104e399013823404d401012d80104dd8ca13280284b580412d40104b480412d00104e418a12ce0104e398a12cc0104b280413906284b2004138e6344b180412c40404e300d12c40404e300d12c20104dd0cd13260344b000413723344c900d12be0104dc0cd13220344af004138a6344db8d013863344c8010135c0344ae80413886344df0cd13360344ae00412b60104da0ca131a0284ad00413663344c600d12b20104d90ca13160284ac004138a9344d88ca13140284ab80413889404ab00413863284c481012aa0344aa00d13100284dba5013869344a9810135a0344c380a130c0344c281013800344a780d13846284a701013826284a681012980344c180a13846284a581013826344a501013040344df80d13020284a401013000344a381012fe0344a300d12fc0284c2a5013809344df80d128a0404cd00d137c3284cc81012880344a180d13300284df25012840344cb80a137032849f00d136e32849e81013580344db0ca13460404d800d136a3284d100d137a6344da0d0137633449d00a13786284dd0ca12720344d080d12700284de98d136231c49b80a13786404d0010126c0344da19013766344d580d126a0284dc8ca12f004049a00d12ee0104dd190133c04049980d13723404ce81012640344dc30e136e9364db24d536a92c4da18d93666354d918813623364d500d935e02a49880a133803449800a1346c404d8250135e01c49781012f40344bb00412ea0404bc80d125c0104d70ca13580404aa80d12a80344d580a13209404d724d12a60404d680d13540284d625013129344d6807127a9404d624d13560344d5007134a0344d2010134e0344a780d13526284a701013506284a681012980344d080a13526284a581013506344a501013400344d300d133e0284a4010133c0344a3810133a0344a300d13380284d2250134e9344d300d128ac404cca50134ac384d224d93469354d124b13426204d00c7933e0364bc00d533c01e4ce80753380084978d012ea0404a281013320344cd8ca13340404a200d12860344cc00a13369404a100d132e0284a2b1013349404cd31013329404cc010132e01c4c88ca127c0344c80ca127a0404c480d131e3284be81012f80344c70ca13080344cb18d131a3404ca0cd12740284ca98a132632849c80d130603449c00a132c6344c50c7126e0284ca990130404049b00d131a6404ca18d131003449a80a13243284bd01012680344bc80413266404c001012660344c90d012fe04049900d1322c384c824d931e9354c724b131a6364c618d53166204c50cd930e0364bd80a92620284bf00d126002849ea5013129344c400d130e01c4c330e130a9364bea4d530892c4c1988130431e4c080d92f40354c000792fe01d4bf00212fac404be25012f601c4bd0d012f204049781012f00344ba80412ec0404bb80d125c0104978d012ec0404bc0d012ee0404bb0d012ea0404af0ca127c0344ba24d12e26344ae8ca127a0404aa80d12e69344b798d12b83284a281012880344b48cd12b63284a780d12e89344b818d12b43404b58cd12740284b924d12da6284b08d012c032849c80d12e69404b718a12ce3404a701012e49404b618a12cc3404a681012ca3344a600d12700284b8a4d12e06344ab8c7126e0284b7a5012dc6284b20d012ac31c4a581012da6404b618d12c63404a5010126c0344ad19012d66344aa00d126a0284af8ca125e04049a00d125c0104b530e12d292c4b418d92c26354b398a92cc6294b298812c832a4b18c792c403649680d528602a4a080a52560084b0a5012c06404a401012660344af8d0128e04049900d12bcc384aea4d92b89354ada4b12b46364ac98d52b06204ab8cd92ac32a4a980d92a40354a100a928002949880a12540084a300d126002849ea5012aa9344aa00d12a601c4968d012a432849f80d12580104a8b0e12a09364a2a4d529e92c4a718a929a6294a6188129632a4a50c7929203649780d529001e4a3807528c0084a2b1012889404a1810128401c4a08d0128032849f810127cc3849ea4d927893549da4b127463649c98d527062049b8cd926c31e49a80d9268035499807926401d49880712600084978d0125c0404968d0125804049580d125401c47f004124464c49298a11fa01047e004123e64c49218a11f604048d993124662847d810125264047d004124264c49498d11f201048f193124e62847c010123464c49318a11f004047b804125064047b00411ea0104938d0124c04047a004124a640479804124834049181011e401049018d123a34048c01011e201049119011e001048f8d01236040477804124264048f0d012340404770041244c4c49099311da0104903d2123833448b80d11d801048fa53123c64c475810122c03448ebd2123832848c81011d403448da53123464c475810123203448c3d2122e32848b01011d40344899931228634474804122464c48a99011d001048ab1012266344738041228c4c48918d11cc010489bd3122494c4728041222f484880cd121e034472004121864c48698d11f6028485993121c63447c00a121cc4048618d11c2028486b10121663447000a1218c4c485a5311fe0404758071214f484840cd1212040475007121033446e80a120a64c48318d11f6028482193120e63447c00a120ec4048298d11c2028483310120863447000a120ac4c482253120604047580712063344813d2120033448081011d401c4800cd11ba02847f8cd11e064c47f18d11e662847e8d011de64c47e18d11e462847d81011dc64c47d18d11e862847c8d011f004047ba5011ec93447818a11ce34c47aa5011e893447798a11c204c479a5011e493447718a11cc34c47001311e2f4847831311de94c47719311da3404760ca11d604047500d11d294c47424d11ce34c4730cd11ca3284720ca11ba040471a5011c49344708d011c033446f8ca11bc32846e81011b834046e0cd11b894046d8d011b632846db1011b434046d0cd11b494046c8d011b232846cb10116a34045ab1011b093446918d11ac93446718d10f603446c0cd118c93445a0d0110403445a25011ae93446898d110203446b0cd117034046a80d117094046a24d112462846980d11a433446331011663404688cd118c9344590d0116494046824d119e6344670cd112433443d010116e34046680d116e94046624d112462846580d113634046500d112834046480d119003446518a11923284460101190028461010114234046398d118a33446080a118c62844e8d0118602846398d118833445f80a118c62844b8d0118a6344620cd117c02846198a11200404470d0117a02846130e10e692c46098d918062a45f8cd917c03644580d110834045e80d10780104540d011780284530d011760284588c7117402845c810117203445c0ca10d404045b8ca10d204045b00d116a328459b10116832843f8101166c404590ca11626284540c710ce03441f00711626284530c710cc034458010115c3344578ca10c40404570cd115a32843081011583284558c7115403442f810108c0284540ca114c31c42f00d1152028454190114e028453190114a0284512501148034450a50114493044f18d113233444680a113662844a0ca1118034451b0e1144932450a4b114063644e98a913e33644b8ca912002a44700a5116028442007507200844e18a112c32844d18a112632844500a113c63444c0cd112203444480a113a64044e18a112a32844780a113664044d18d112431c44380d113263444c0cd110c02844b990112c62844a8ca112864044998d112431c44280d1122334448190111e328447250109e0244418070fbec3842824b111a63644618d511663442798991146204448cd911032a4438c7910c03644280791089403ee810110603444125010fe04044080a110093443f01010fec4043f00710fc94043e98d10f834042180d10f832842101010f8c4042700c108202843d80a10f4c4043ca5010d404042a00a10f4c4043c25010d204042900a10f293443c18d10b004043400d10e263443818a10bc04042e80710eec3843b24d90ea63643a0ca50e631443900d90ae03443898d10de62843380d10b801c43818d10de62843300d10b601c43281010dc94043201010da02843619010c604043580710d4c40434a5010d064042c00710ce63543318a50ca6204320cd50c631443100d50c202942f00790c001d42b80710be00842f31010ba33442e0ca10b631c42d30e10b293642c24d50ae93442b24b10aa63642a18a90a63364290ca909c02542880750a00084278cd1092040426007109c32842580d109a0284240041098328425810109234042500d109231c424010108a34042380d107601042298a108404042300a108a94041d0101088034421a50108404042080a107404042000a107e01c41f0ca107a01c3ee810107a02841e00a107663441d007107203441c804107263441c0d0106803441b8d0106803441c0cd106e034419804107064041900d106e64041900d106c34041a007106c328418007106c940419004106a34041a007106a328418007106a940419004106634041a00d106631c418010106664041900d106263441800d105e01c417007105c01c41700d105c03441680d105a03441680d105a02840500410120104040041052628403804104c32840c00a100c01041418a100a010402004104a33440b80d1006010401004105863440080410566344000041054634400004104833440b00d0ffe0104118cd102a0343ff004104433440a00d0ffa01041498d0ff801041418d104e33440d00d0ff60103fd004103e33440880d0ff201041618a105631c4150070ff001040f0ca10200283fb804105293440e8ca101e0283fb00410509403fa804104e3283f980d104e9403f900d10320284110ca0fde0344108ca10380344100ca104c6343f600a104a6284120ca0fd60343f500a104c63440e8c70fd20284129900fd00344118ca0fce03440580410486403f300d10463403f280d1044c38410a4d504092c40f98d503c62040e8cd903602a3f200a0fc602840e250103601c40600d0fbe01040d0ca0fe603440d2500fe403440c80a103201c40a0ca0fde0344098ca101c0344090ca10306343f600a102e62840b0ca0fd60343f500a10306344078c70fd202840b9900fd003440a8ca0fce034406004102c6403f300d102a3403f280d1028c38409a4d502492c40898d50206204078cd901a02a3f200a0fc6028407250101a01c40601010160343ef80410160403fe8ca0fde03440524d100e6343fe0ca101293440298d0ff63283f980d0ff432840524d100c6343f600a101093440198a0ffe3283f580d101294040218a101094040118a0fd4028403a4d100c6343fb0c70fd2028402a5010086283fa8c7100664040118d0fd00343ff0ca0fce0343ef8040ff06344008ca10000103ff9900fcc0343ff0d00ff03303f280d0ffac383fe24d8ff69353fd24b0ff26353fc1894fee6203fb0cd8fea32a3fa00d4fe402a3f880a4fc80283ee8020fc60283fa0ca0fe00343ef0040fe69403f90070fe23283f80100fc40243f7b0e0fdc9353f6a4b0fd86363f598d4fc46263f51880fd23363f40c78fce0353f30078fca01d3f20070fc60083f10cd0fc20283f00070fbe0403ef0100fba01c3eb8d30fb83343e78070fac34c3ed8d00fb40343ec9900fae31c3e700a0fb064c3eb0c70fa20403ebbd30fac94c3ea8100fa80343e68040fa601c3e91900fa20403e80070f9e64c3e70130f9a01c3e40040f983343e500d0f8e0103e30130f920343e60ca0f9604c3e280d0f8c04c3e580d0f943283e48130f8a0343e40d30f8e3283e30130f8a0343e01930f886343df00a0f7e64c3e19900f7a0283e12500f806283de00d0f8294c3df98a0f760343e03d30f7e94c3dd0070f7c94c3dea4d0f7834c3dd8cd0f743283da9930f726343d980a0f6864c3dc1900f640283dba500f6a6283d880d0f6c94c3da18a0f600343dabd30f6894c3d78070f6694c3d924d0f6234c3d80cd0f5e3283d72500e843403d68ca0f4af4c3cc3130f589403a08d00f5632838a8130f40f4c3c9b130f549403a00d00f523283870130f5094c3d3a500eb034c39f8d00f4c3283d2bd30f2ec4c3d22530eda6283ae0d30f4632839b8c70f3af4c3c73100f449403ba98a0e8e3403d08ca0e8631c3d03d30f24c403cfa530eae34c3cf0ca0f3af4c3c6b100f3894c3ab0d30f363283cd2530eaa34c3cc8ca0f30f4c3cbb130f2c94c3caa4d0eb634c39f0cd0f2832838a0130f26f4c3c93100f2294c3c824d0ea834c39e8cd0f1e3283868100f1cc4c3c6b100f1894c3b9a4d0ea634c3a30cd0f163283c50060eda94c3c4a500f106403958d30f0e3403c30ca0f0a0403b818d0ec06283988d30e763343978c70e0801c3c23d10f06c383c12508eea9413c0a4d8f009353bfa4b0efc6423be98d8ef862a3bd8d08e543403bd0ca8ef23283bc0108eee0363bb00a4df801137c0020eeaf4c3ba2500ee66283920d30ee43403b88ca0ee06403af98a0e6034c3a88d00e5c31c3b7bd10edcc423b6b104ed8c383b5a4d8ed49353b4a4b0ed06423b398d8ecc62a3b28d08e463403b20cd8ec633437f8104ec40363b080a8df601137b8020ec06403af98a0e9e34039c8ca0e5a31c3818070ebc34c3ae8cd0eb8c4c3ada530eb464c3ac98d0e6e3343958c70e2204c3ac3d10eaec423ab3104eaac383aa2508ea69363a918d8ea26353a818d0e9e6293a71880e863363a68cd4e983293988c78e9631d3950c70e943143850108e0c0353810078e9201d3a40048dec0083a3b130e8c9343a29930e886343a18d30e4831c3a13d10e82c423a03104e7ec3839f2508e7a93639e1908e7664139d1900e7262939c1880e6e34239b0d04e6a3293980c78e6831d3918c70e663143880108e120363808078e6401d37d0044dea008398bd30e6094c3978d00e5c3283968c70e00010351bd10e58c42395b104e54c40394b0e0e50936393a4d4e4c92c3929908e486413919900e4463639098d4e4062a38f98a4e3c62038e8d08e3833638d8ca8e3431e38c8108d4204138c00d8e2e02a38b0074de800838abd30e2894c3899930e246343888130e200343878070e1cf4c386a500e1864c38598d0e1404c38480d0e1001c383a530dfe6283830d30e0a32837d0c70e083403818c70e0404038080a0e0001037fa530d4234c37f0d00dfa32837c8040df864c37d98d0df43343508c70df201c37c0d00dee32837b0100dea02837a0040de064c37898a0ddc0103779930de66403768040de493437818a0dd8010378a530dde6283758040de0f4c3779930dd40103771930dda6283760d30dd63283750c70dd20103740040dce0103749930dd063437398a0dcc0103728040dc80103731930dca63437218a0d78010371b100dc094036b1900d9a3403640100d760103713100dbc94035d0040d72010371b100dbe9403660d00d8e04035c0040dc2c4036da4d0d9433436200d0d6e0103713130dba93435b0040dc2c4c36d24d0d9233436180d0d6a01035a0040dc0c4036fa500daa6403598040db894036ca4d0da86283590040dbcc4c36ea4d0d6201036e2530db093436998a0d6001036da530db49403578040db294c36c2500d5c01036b9920d5a01036b3100daa6403658d00d8c0403560040d5601036a1930da66403550040da464c3689900da031c3678070d520103671930d50010366b100d989403658d00d4e04c3628100d9494c364a500d4c03436100a0d800103518070d8201035f8040d90c40363a500d8c3403538130d8a0403622530d8694035300d0d8402835f0040d4601c3608040d7a01036000a0d7e01c35f00a0d7a01c35e3d10d76c4235d3104d72c3835c2508d6e94135b24d8d6a93535a24b0d666423591904d6263635818d4d5e62a35718a4d5a6203560d08d563293550c78d523193540c50d4e04235300a8d4a0253520074d460123510044d4200834d9930d4063434980a0d3464c34f9900d3c33434900a0d3a94034d98a0d2203434e2530d3462834a8d00d2003434dbd30d3494c34c8d00d303343478070d2e32834b2500d2a34034a0ca0d2694c34924d0d2234c3480cd0d1e3283449930d1c63434080a0d1064c3469900d1833434000a0d1694034498a0cfe0343452530d106283418d00cfc034344bd30d1094c3438d00d0c33433e8070d0a3283422500d063403410ca0d0294c34024d0cfe34c33f0cd0cfa32833e2500c1234033d8ca0b6204c339bd30cccc4c33d2500c1034033c8ca0bb204c2d20070cdcf4c330b130cf09403038d00cee3282df0130b7601c33b2530cea94030f8d30c0c34033a0ca0b9e04c339bd30ccac4c3392530c726283118d30ce23282ff0c70b60040335bd30cb8c403382500c866283070d00cde3283050c70b5e04c3373d30cc0c40336a530c3c34c3360ca0b9c04c335bd30cb6c403352530c3a34c3348ca0b9a04c3342530c3834c3338ca0b9804c2d70100cccf4c332b130cc894c331a4d0c4434c3028cd0cc43282d68100cc2f4c3303100cbe94c32f24d0c3634c3020cd0cba3282e58130cb8c4c32db100cb494c320a4d0c3434c3068cd0cb23282e50130b5804031ca530cb094032b9900be434c32b0d00caa32832a0100ca603431e18d0c526282fc0d30c043342fb0c70b3804c2d50100b3601c3293d10ca2c383282508c86941327a4d8c9c935326a4b0c9864232598d8c9462a3248d08be23403240ca8c8e3283230108b2e04132280d8c880352c98044b1a008321bd30c8494032098a0bd634c3200d00c7e32831f0100c7a03431e1900c506282fb8d30c303402fa8c70b900402d400d0c76f4431d3108c72c4131c30e0c6e93631b24d4c6a92c31a1908c6663631918a8c623422f50d00c603363178cd0c5c03631680d4c5802a31580a4c540282c90044b180083149900c5062830b0d00c003282fa0c70b8e0402d300d0c4e34c3130cd0c4a04c3120100c46c4c3112530c4264c31018d0bfc3342f90c70bac04c2d08100c3ef4430f3108c3ac4130e30e0c3694230d24d8c3263630c18d4c2e63430b18a4c2a6203050cd8c283353098ca4bf031e3090c74be231c3088c50b740422da8104b3401e3080074c1e0122c88044b160083073130c1a9343061930c166343050d30bd631c2e10130b40040304bd10c10c42303b104c0cc38302a508c089363019908c046413009900c006292ff9880bfc3422fe8d04bf83292fb8c78bf631d2f50c70bf43142ea8108ba40412dc80d8b680352cf80d0b3201e2fc8074b140082fc3d30bee94c2fb0d00bea3282fa0c70b820402cf00d0b3001029c3d10be6c422f93104be2c402f830e0bde9362f724d4bda92c2f61908bd66412f51900bd26362f418d4bce62a2f318a4bca6202f20d08bc63362f10ca8bc231e2f00108a6c0412ef80d8bbc0352ee80d0bb802a2ed80a4bb40282c48020bb2f4c2ec1930bae6342d20d00bac04c2ea80d0ba801c2e9a500b2e6282e90d00ba23282c88c70b6404c2e800a0b200102e7bd10b9cc422e6b104b98c382e5a508b949362e498d8b906352e398a4b8c6202dd8d08b8a3412ce0c78b8831d2e18c50b840362e08078b8001c2df8048b7cf4c2de9930b786342dd8d30b7404c2dc80d0b7001c2dba530b6c9402da8d30b683402d98ca0b6404c2d8bd10b60c422d7b104b5cc382d6a508b589362d59908b546412d498d8b506352d398d0b4c6292d29880b483422d18d04b443142d08108b400362cf80d0b3c01e2ce8070b38f4c2cd8d00b340402cc80a0b300102cbbd30a6c34c2cb0d00b2a3282ca0100b1e0102c99930b246342c88d30a6c31c2c80130b1e01c2c71930b1a3402c60ca0b160402c500a0b120102c41930b0e3282c200a0b020102c418a0b0c3342c180d0b000102c43d30b0a31c2c10070afe0102c3a530b0c34c2c28ca0afc01c2c22530b0634c2c10ca0afc01c2c09930b0034c2bf8c70afc0282be8040af80102bd8040af40102be9930af86342bd98a0af434c2bc8040af00102bb8040aec0102bc9930af06342bb98a0aec34c2a68040aeac402b92500ad86402b00d00ab00402a60040ae8c402b82500a960102b49900a940102bab100ae29402af8d00aae0402a48040ae6c402b724d0aba3342aa00d0a900102ba3130ade9342b41930a8e0102b9b130ada9342b39930ab83342a980d0a8c0102b31900a8a0102b93100ae29402a20040ae0c4c2b7a4d0aca64c2a18040adc94c2b6a500ac864c2a10040ad8c402af0d00aac0402a08040ac26402ad0c70aa001c2a00040ad6f442b53108ad2c382b424d8ace9352b324b0aca6362b218a8ac63422ad8ca8ac40422a900a8a7e0102b09930ab231c2a78070a7c01029e8040ac0c402afa500abc34029e0130aaa0402aea530ab89402ad8d30a740342a880a0ab434c2ac8d00a7001c2a70040ab0c402aba500aac34029e0130aaa0402aa2530aa69402a90d30a740342a880a0aa034c2a78d00a7001c2a70040a9af442a63108a96c412a530e0a929422a42504a8e9362a324d4a8a92c2a21908a866362a118a8a823422a00d04a7e34029f0cd4a7a31429e0108a7603d29d00a8a7201d29c0048a6e01129b0020a6a64c2990ca0a6a6282988cd0a6af4c2980c70a6804029980d0a6494c2988d30a603282978ca0a5c3282969930a5432829698a0a52334296bd30a5031c2960100a560342952530a5234c2940ca0a4e3282930ca0a4a32826580d0a4801828fbd30a32c4c2918ca09ba04c26500d0a38f4c28ab130a443282698130992034290a5309fa34c2900ca099003428fbd30a30c4c28f2530a0034c28e8ca09b804c26380d0a38f4c28a3100a3694c27e0d30a34328269010098c03428cbd30a30c4c28ba5309fe34c28b0ca098001c28abd30a28c40289a5309f634c2890ca097c01c288a500a206402760d30a1e340287010098a01c28218d0a066282788d309e031c26200a096e01c286bd10a18c38285a508a149362849908a106362838d089d63402830108a0a036267007498601c259004495e0082821900a0462827d0d009de31c26100a096c01c2819900a0462827c8d009dc31c25c0130a0234c26080a0a00c4c27fa5309fc64c2760c709b404c25e00a09faf4427e31089f694227d18d49f262927c18809ee33527b0ca49e231e27a8c749d631c27a0c509a004226680a497602825a80789e601d279004895c008278bd309e03402778ca09dc31c25d007096801021dbd109dac4227631049d6c4027530e09d293627424d49ce92c27319089ca63627218a89c63422710cd89c232a270010887204126f80d89b003126f00a899801125c804095a00826ebd309b8c4c26d993098032826d01309b201c26c18a097e33426b81309ac04026a80a09a801c269bd309a4c40268993097c328268013099e01c267253099a34c2660ca097e048265bd10994c42264b104990c38263a50898c93626299089886412619900984629260988098034225f8cf497c33625c0c7897a31425e010897604025d007897201c25c193096e34025b0ca096a04025a004087234c2598d00962010259193087231c2588070960f4c2578d0095c040256804094c64c25618d092c01025299309566402550cd095203424a804095094025318a0928010253a53094a62824f0d00932040249804094cf4c252a5309483402518cd094404025080d09240102500ca092e04c248807093e94024f0d0093a32824d813092001c24e0ca093604c248807093494024c8d0093032824b813092001c24b193092a63424a0d309263342490c7092204c248010091e010247004091a010246007091801c247993091c63424698a091804c2458040914010244804091004c244013091664c24518d0912628244013090e648228004090cc40241a5008fa64023a0d008c8040227804090ac40240a50089c0102380d008be040226804090cc4024125008f86402260040908c4023fa4d08ee634225804090ac4c24024d08de34c22f013089401024231308fc93423b18d08dc34c22e81308920102368d008b80402240040906c40241250088e010240b1309009342360d308b604c22300408fe94c23f25008d634c22d013088a01023eb1008f89402398d008c604022200408f664c23d19008f231c23c007088601023ba5308ec9402348d308b004c22100408d034c2328c708ae04c229807088201023abd308ce34022b010088001023a31008e634021f81308c40402393d108e2c4223830e08de93623724d48da92c23618d88d662a2350d088d232a2340c748ce314233010887a04022900488ca32822a013087601c22880408c8c402318d0087e04c23101008c2f4423031088bec3822f24d88ba93522e24b08b663622d18a88b234222c0ca88ae31d22b0c508aa04221e81008a80122298ca08a404c21d80708a20102283d1089ec42227310489ac38226250889694122524d889293522424b088e64222318d888a62a2220d0888633d2210ca888231d2200c5087e04221f010487a04021e00d487601221d004487200821c0d0086e04021b00d086a32821a0ca08663282190d0086204021800d085e3282170ca085a3282160ca084cf4c210313085694c2068d30854328211bd30838c4c214a53081234c2140ca084e3281f7813084cf4c20fb13084a94c2060d308483281fa8130846f4c20db1008449402040d008423281f70130840f4c20fb13083c94c2058d3083a32820e3d30836c4020d250080e34020c8ca07da04c20c310082e94020b190080a34c20a8d00828040209b10082493420898d080434c2080cd081e040207013081af4c206313081694c205193080a31c1f98130812f4c204310080e940203190080431c1f381307cc0401f00040662f44202b104808c3e201b0e0804941200a4d88009351ffa4b07fc6361fe98a87f83361fd8ca87f404219781047f20361fc00d47ee0341fb00747b40081fab1307e864c1f981307e401c1f88ca07c40401f800a07ba0101f7bd107dcc421f6a5087d86421f598807d43351f48c747d03141f381087cc01e1f280707c80121f18ca07c404c1f080a07b80101f0004065e34c1ef81007bc0281ed804065e31c1ee81307b80341ed80707b40101ec8d007b00401ea80407ae3281ea00707ac3281ea00707aa31c1ea013079e0101e98d007a20401e700407a004c1e680707a63401e9013079801c1e9013079a01c1e88d007a004c1e6007079e34c1e70cd079a04c1e6010078e0101e58d007920401e3004078a04c1e401007963341e501307880401e281307940401e48cd079004c1e2010078e34c1e30cd078a04c1e201007586341c78d006c40401a50040786c401e025007566341c70d307463401b081306fa0401a48040784c401df25007546341c98d307243401b401306ce0401a400407706401d498d073c3401bb010068e0101e1b10077e9401d419307746401c58cd06bc0341a30040782c401de24d075e64c1d718d07143401ae810068a0101e1313077a9341db193073a34c1ba81306880101e0b1307769341da993073834c1ba01306860101da19007363401c48cd06e60401ae00d06840101e0310077e9401d298a07103341ad80d06820101df313077a9341d999307486281cd0d306e404c1a0004077894c1dda50076464c1cc8d3070e3401b881306b404019f804075094c1dd25007443401c30cd06f80401ac80d067c0101d698d06fe34c1c28d006fc31c1a781306b00401a7007067a0101dcbd10770c381dba50875e9411db24d876a9351da24b07666361d918a87623421c88cd87600421b300d86780101d7b13075c94c1cb8d307083401b781306ae04019d804075a64c1cb0d307063401b701306ac04019d0040758f441d5b108754c411d4b0e07509421d3a50474c92c1d299087486361d08d087203361c10cd06f60421b280d86aa03419c804072a3401c08cd06da0401aa00d06700101c73130746c401d10d0074232819b81306f40401a980d0740f441cfb108726c411cf30e073a9361ce24d473692c1cd18d873262a1cc0d086fe3411cb8ca872c3291ca8c5072804219a81006c80361a900d069a0121c9bd30724c4c1c88d307203281b581306680401b180d071ef441c7310871ac411c630e07169421c5250471292c1c4190870e62a1c30d0870a3411c20ca87063291c10ca07023141bc81086d40401c000d86640341a600486fe64c1bf0d306d204c1a8010066201c1a580406c2c4c1beb1006f83401bd8ca066e04c1bd01006f20341bc3d106eec421b431046ecc381baa4d86e89351b9a4b06e46361b898a86e03421a78d046de32a1b70ca46da3141b6010866a0401b580d86d40341b480486d0f4c1b3b1306cc34c1b28ca06c804c19a01006c60341b13d106c2c421b031046bec381af25086ba9411ae24b06b66421ad18a86b23421ac0d046ae32a1ab0ca46aa3281aa0c506a60421a901006a203619900d06a00121a7993069c34c1a6813069804019880706960101a53d10692c421a4310468ec381a3250868a9411a224d86869351a124b06826421a018d867e62a19f0d0867a34119e0d0067632a19d0ca467232819c0c5066e04219b010466a04019a00d866603519900d0662012198004465e00818f256065c940190a4d065a64c17f804063a95819625006409341958d3065404c17f0040638958194a500644934194193064e34c19301305fa010192b130648c4018f24d062665817e0040646c4c191310063a9341868d6060c05817d8040642c4c1903100638934189196061835818281605f401018fc95063cf5818eb16063895818d993063463418c8d3063034018b813062c04017c804062ac5818a3100626658189190062263417c00406206341848d3060204c17b804061ec4c187310061a64c186190061663418001605ec02818518d061234c18181605ea028184313060ec40183193060a64018218d060605817b00a06046341808d3060005817a80a05fe94c17f25005fa93417e19305f664017d18d05f262817c0d605ee34017b01605ea04c17999305e834017998a05dc34c179b1305e434017881005e0034177a5305dc34c1768ca05d83281758ca05d264c1750d005d26281720d305d2c4c1740d005ce04017300d05ca94c1720d305c63281710ca05c2328170253056c34c16f8ca05b6f4c16ab1305bc32816c3d305a2c4c16e8ca05b832814681305b6f4c16a31305b494015a8d005b232814a01305b0f4c16831005ae94015c8d005ac32814601305aaf4c16a31305a694015a0d005a4328168bd305a0c40167a5005703401670ca051604c166a4d05986341520d30596334165010057c63415e98a055634c1550c70512040164bd10590c38163a50858c93616299085886361618d0854634016100d858203516000d057e02913780444d800815f18d05786281598cd055231c14381004e801c15e98d05786281590cd055031c143010057634015d0130572c4015c250056e6401520c7050404c15b3d1056ac4215a250856663515918a45626201580cd455e3291558c7855c31d1518c7055a314149010851e04114081004f0035139807855801d1358020556c4c1550cd05523281540c7050004013900403f0f44153b0f854cc38152a508548941151a500544936150a4d454092c14f990853c63614e98a853834214d8cd853432a14c81083ec04114c00d852e03514b00d04fc02514a80744d400814a3130526640149010052201c148253051e34c1470ca04fa04813b010051af4414631085169421451908512641144190050e63514318a450a62013e8cf45083351418c50504042140810050001e13f80704fc62813e8d304f803413d80a04f401c13ca5004f034013b8ca04ec04c13a80a04dc01013a0ca04e603413900403ec34c1388cd04e002813680404de6400fb0c704dc03413680704d833413580d04d401013399304d234013401004bc01013398a04c634c13001304ba010133a5304cc34013281004b801013225004c63401310ca04b601c130a5004c034012f8ca04b601c12f18d04ba33412e0c704b604c12c00404ae01012b00404b434012c81004aa01012d0d004a801c12c8d004a801c12c19004ae63412b18a04aa33412a01004a2010128004049e0101298d004a404012700404a633412681004a433412681004a264012818d049e6281270cd049a04011f18d0466340110810041e010126310049294011e98d041c010125b10048e94011e18d046a340112010041a01011d98d041801012631004909401180cd043c0341058040494c40122a4d04806341178d0043a0401050040496c4c12324d04120101253130488934104004045c33410e00d040e010124b10049094011b98a045a33410d80d040c010123b13048c93411b18a040a010122a5304889401160d00434040102004047e6341158d0044a31c10c810042401c101804047294012198d048431c1208070404010120253045434010c010040201011f993047263c1148d0042e040100004047cf4411eb108478c4111db0e047494111ca4c447092c11b990846c63611a0cd845033411180d842c0340ff804044e33410a80d03fc01011ab1304683280fe0100444034119bd10464c41118b0e0460942117a50445c92c116990845862a1158d0445432a1148ca44503281138c5044c0360fd00d04220121128d304260400fc007042001011231304463280fe0100444034110bd10440c4110fb0e043c94210ea50443892c10d990843462a10c8d0443032a10b8ca442c32810a8c504280360fd00d04260121090d304220400fc0070420010107bd1041cc42106b104418c38105a508414941104a4d8410935103a4b040c64210298d840862a1018d044043311008ca84003290ff8ca03fc3140fe81043f80360fd80d43f40340fc80943f00120fb80443ec0080fa99603e86400f98d603e43400f88c703e00580f781303dc0280f699603d86340f58d603d43400f481603d00400f380403cc9580f2a5003c86580f199003c46280f080d03c09580efa5003bc6580ee99003b86280ed80d03b52500ecbd383b0f4d0ebbd103acc4e0eab1343a8c420e9b1043a4c380e8a5383a09420e7a4d839c64e0e6993439864c0e598d83946350e498d03906290e3988038c34e0e28d303883360e18cd038431e0e08c7038004e0df810837c0350de807837801d0dd80443740080dca5603709340db996036c6340da98a03680100d9a5603649400d8a4d03600100d7a56035c9400d6a4d03580100d5c940354f4e0d4bd34350f440d3b13834cc4d0d2b108348c410d1b0e034494e0d0a5343409420cfa50433c9360cea4d433892c0cd99383346350cc98a83306250cb988032c34e0ca8cd83283290c98c7832431d0c88c5032004e0c780d831c0290c6807831801d0c580483140110c480403100080c3a56030c9400c299603086400c198a03043580c08d303000340bfa5602fc9400be99602f86400bd98a02f43580bc8d302f00340bbc9402ecf4e0babd342e8f440b9b1382e4c4d0b8b1082e0c410b7b0e02dc94e0b6a5082d89360b599382d464d0b499302d06360b398d42cc6340b298a42c86200b18d382c434c0b08cd82c03340af8c782bc31c0ae81382b804d0ad81302b40420ac81042b00400ab80782ac01d0aa80442a80080a9a5602a46580a898a02a03340a780d029c0100a6a5602989400a5a4d02946580a480402909580a3a50028c9340a299602880100a1c940284f4e0a0bd34280f4409fb13827cc4d09eb108278c4109db0e027494e09ca50827093609b993826c64d09a9930268641099988026434e0988cd826031e097813825c0360968078258010095a56025465809498a0250334093816024c04c092a56024865809198a0244334090816024004c08fc94023cf4e08ebd34238f4408db138234c4208ca53823094208b993822c64d08a993022863508998a42246200888d3822034c0878c7821c31c0868138218049085810821402908480a021001e083807420c0110828020208958081a500204658080990020062807f8d601fc34c07e81601f804c07d80401f495807ca5001f093407b8d601ec05807a80401e8958079a5001e49340788d601e005807780401dd250076bd381d8f4d075bd101d4c4e074b1341d0c42073b1041ccc38072a5381c8942071a4d81c464e07099241c063606f98a41bc62006e8d381b834c06d8c781b404e06c81301b001e06b80401ac62806a8d601a805806981301a46280688d601a0058067813019d250066bd38198f4d065bd10194c4e064b10819094e063a50818c64e06299081886200618d381843420608c7818031c05f813817c04d05e813017803505d807817401d05c804417000805b98a016c35805a816016801005999601646400588d6016034c057816015c04c056804015865805599001543580548d30150058053813014c010052c940148f4e051bd34144f44050b138140c4d04fb10813cc4104eb0e013894e04da50813493604c993813064d04b993012c63604a98d4128634049988012434e0488d301203420478d0011c31e046813811804c04581081140400448078110010043b16010cc4c042b100108958041a530104940040a4d010066403f99300fc36403e8d600f806403d81600f401003ca5300f064c03b98a00ec35803a81600e804c039a5300e464c03898a00e035803781600dc04c036c9400d8f4e035bd340d4f44034b1380d0c42033a5380cc94203299080c864103199000c463503098a40c062002f8d080bc34002e8c780b831c02d81380b404d02c81300b003d02b80d40ac01e02a80740a801102980200a494002899000a06280278d6009c058026804009894c025a500094934024990009034c023813008c010022a530088940021a4d00846400208d3008004c01f804007d25001ebd38078f4d01dbd10074c4e01cb134070c4201bb10406cc3801aa538068942019a4d806464d01898f406063601798d405c63401698800583420158d0005431e0148108050040013807804c0100128ff00483e70118f780443dd0108f700403db00f8f5c03c3cf00e8f1c0383be00d8ef40343bc00c8eec0303b700b8ebc02c3a700a8df802837d0098df002437b0088ddc02036f0078d9c01c2fe0068bf40182fc0058bec0142f70048bbc0102e700387fc00c1fe00287f40081fc00187ec0041f700087bc0001e7 20 6 13 12 1 7
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x639ee2628f5f18e7ae8073d70c51ea0028f503147a198a3d04051e8201cf4100e7778c73b84c51db2028ed300e75398a3a55261caa930e4f4987248c73884651bbe01cdde49a6ee98d3774039bba028dd849a6e48073724061b7c034da60186d10ca3680021b3a634d9819a6ca8073648c51b22328d771946ba98a35c8c69ada334d6d0146b6a4d35a8651ac4028d613146ac0c73525269a90328d4549a6a224d3505269a80934d3f19a69f8ca34fc051a7e01cd3f18e69d00d34e4651a6c934d3501469580a34a8c51a4c334d2531468e18a346c051a34628d1831468aa4d3450669a28628c8931a6440ca31c0c698d0334c650146250ca3114c5187c934c3701461b0cd30c8651850628c1e18e607a4d3038651816934c0a49a603a4d3018639804028bf801a5fb0ca2fcc6697e0628beb4965f498aafa4c417d231dbe949a5f418d2fa06697ce628be531a5f200a2f74c517b201cbcd1945e018a2efcc6977c628bbe0145dd80a2ec8c5175c634ba649a5d198a2e30c69716628b871945c398d2e186396fe628b7e00e5bf0ca2df06516f6934b793145bc80a2de00516ea028b743145b980a2dccc516e201cb6f0145b70ca2db40396da934b6c31a5b600a2dac0696d4028b6900e5b498d2d986696c8628b5f4965ae98aad74c416ba32ab5d49a5ae18d2d70c696b6628b591945ac98d2d606696b031cb5831a5ab98a2d5c6696ac634b5519a5aa00a2d50069684334b4019a59f18a2cec051676934b3518e58d8ca2c68c51632328b0f1945708ca2b812695a2934ac931455d24d2adc651544328a9f01454f80a2a70051536628a9919454c80a2a60051528628a923145488072a3c65151a01ca8b19454518a2a2465150c31ca85008542a4d2a0c639506028a8200e5410072a04c694fc92ca7b19553d80aa9ec0494f4634a7731453b18d29d46394ea934a7419453a18a29cc0514e6634a7218e53900729c80694e2028a7100e538a4d29c06514e0010a7031a53798a29bc0514d8328a6a31a5340cd294cc6949e31ca2619451298a2890651446028a070145030cd27b46693d89349d849a4eb98a275c0393a801c9d331a4d818a26acc5131063497c18e4b28ca2590c512b06349573144aa0c7253065129663494300e4a00ca24e066926e32893619a49a00d24cd25926462a932314c9918824c865526432993218a49900aa4c987923ac3c91861e488b0f2441879212c3c90119447d0cd23dc0691ea3348f401a479a5023b86811dcc3c8ed3204760d023b18791d601c8eb49a474250239d8811cc6408e661e47280a23952691c49348e14a047019023818791be0288de19445f80a22fc0511720288b801445800a22b80391560108ab19a4540cd22980511463288a019a44b0cd224125911832a88c0154460ca222866911233488819444380a221c66910c63488401444018d21f8c510ec62887319443998a219c0510ca01c86401a43100a21840390c263485d31a42e24b2160c550b032a85831442b24d2154c510a832885449a42998a214cc690a463485101442680a213005109401c84931a422a4d210866906663483031a40e18d2038638ff20107f93143fb98d1fd8c68fe601c7f11943f50cd1fa4668fce0347e64963f298a5f94c40fca3297e518a3f280a9f94050fc40287e13203eaa501f45880f9c01c7c619a3df24d1ef5280f78c407bb3203dd8cd1ecd268f649407b16203d81901ec0668f4c9347a419a3d0a4d1e7c668f3c93479c19a3cc8cd1e61880f2c93479531a3ca8cd1e50668f2293479019a3c7a501e2c080f1603478b00e3c318d1dfcc50efc63477d0123be98d1df0668ef8c3877a4963bd18d5de8668ef203477900e3bc8ca1de0038ef0c4077418e3b9b101dc9268ed203c7694a03b418a1da0c68ece93476619a3b32501d94650ecac3876449abb21881d9066cec832a76418f3b200a9d90c50ec63287630143b198d1d88068ec43287601943aea4d1d70650eb8c4075a31a3ad2501d64650eb26287583143ab8ca1d59880eaa6287556203aa18a1d50018ea862875361c3a8a4b1d44c6cea262a75119b3a88c75d44628ea20127513143a80ca1d39268e9a33474d1943a6a501d30650e9831c74c0083a618d1d2cc68e9202874900e3a48ca1d20c50e8cc4074519a3a2a4d1d10c68e883287431943a10ca1d05280e8032874062039fa501cfc650e7ec4073e4a039f0ca1cf8c68e7a33473d01a39eb0e1ced258e7663673b31539d8cd9cec628e7603673b01539d98d1ce9280e7064073819439ba501cd8680e6c01873662039a8cd1cd4638e6a6407343203982501cbd280e5c34072e61c39598d9cac66ce5603672b4a0393a4d1c99870e4893672449639218a9c90c52e4862072419b3923101c8d280e466287236203911901c89880e4263472162039018d1c81280e3e93471e19a38f2501c74c50e3a34071d19438eb101c70c68e3834071c18e38e3101c6c680e3633471b19438d8061c6d268e3403471a4a038c98a1c64680e3202871962038c18d1c60680e3001c71862038ba501c58050e2c93471501438aa4d1c4cc68e2603471331a3893101c45280e2264071162038824d1c40c80e203347104a038780a1c3d280e1c02870e31a386a4d1c30c50e1803470c4a038598d1c2d880e1493470a3203853101c25268e126407091943848ca1c1d880e0c01c7050143820c71c0c668e0431c7024a03809901bfc650dfa6406fb00e37c80a1be0650dee3346f649a37a8cd1bd4668ddc6286ed3203763101bac680dd69346b94a035ba501ad8078d6a9346b431a35a2501ac8c50d646406b132035818d1ac0c80d5e6346af19e35724d1ab4668d5a3406ab19a3558d01aa8668d540106aa1a0354a4d1aa0c68d500346a832035398d1a9c080d4c0346a600e3531901a88c80d3294069519a349a4d1a49280d22c406903203481901a1d280d0633468149a34025019fd880cfc64067e19a33a24d19c8668cde93466d01a3368cd19b1268cd403466a19a3338cd1999880cc893466331a3318cd1988668cbe93465e01a32f0cd1974068cb402865a00e32a98d1950668ca803465400e32a18d1934c50c9863464b31a3250cd1929870c9092c64831ab2400d191c038c8e01c646194322b101908638c82c4064018e31f80718fcc68c7c01c63e01431ea4d18d5280c6862863431a319a4d18c8668c64940631194318b0e18c126ac6062063019b3180ca98c063cc6002a63031431780a18bcc68c5a03462d19a31600d18b1870c5693662b49ab15a4b18acc52c5603662b01531580a18a8650c520286290143128ca1891268c4632862362031098d1885280c4032862031430f98a1878650c3ac4061c31430e310186cc50c3662861a61c30c24b1860c6cc3062a61819b30c0c75860628c3001261831430b8ca1855268c2833461419430a250184c650c2631c61300830998d1848c68c2001c61019430798a1835880c1833460c01a30600a1831268c1663460b1943050ca1824650c10940607194303b101819280c0c328606620302a501814650c0a63460419a30200d1810050c08c3860249630118d9808c54c0433660218a30100d9808054c0402960231a30080d1801280bfe6405ff1942ff25017f4680bfac405fc19a2fe0c717f0050bf86405fb01a2fd19017dc050bee9405f60142fb00717d9280bea3405f50142fa80717d5870be46365f219b2f900d97c9280bdc9345ed61c2f5a4d97ad258bd662a5eb314af598817ac66cbd6c405ea4a02f518a17a9880bd26405e96202f418d17a1880bce6345e74a02f324d1794668bca9405e43142f20d01790650bc8c405e331a2f18d0178c638bc6c405e21a02f10cd1788650bc49345e14a02f018a1780680bc06405df49aaef18a9778c40bbc3365de19aaef0c7977863abbc3145de01b2ef0079778024bbcc405dd31a2ee8d01775880bb86405dc01a2ee24d976d26abb692c5db314aed8cd976c66abb63345db1952ed8ca576c628bb60365db0152ed804976d280bb40285da49a2ec00d1760c68baec405d63202eb3101755268baa6405d53142e9a501748050ba20285d00142e6b101731880b966285ca3142e400a1718020b8a3285c400e2e224d170cc68b863285c218e2e130e1705258b826365c131aae098a9704c52b826205c119b2e08ca970463cb820365c1014ae08021704638b8001c5c04a02df80a16fd268b7a0345bd00e2de18d16ed880b746405ba6202dca4d16e4c80b720345b919a2db80d16dd280b6c9405b56202da25016d0068b689405b30202d980a16cd280b640285b24a02d880a16c5280b600285b00142d7b1016b9280b5c9345ae0142d731016b5268b586345ac01a2d624d16a8c50b546345a961c2d424d96a126ab5092c5a831b2d418a96a0654b503295a818a2d400d96a0054b506345a73142d398d1694038b4a9405a40142d218d168c650b4601c5a36202d12501688c80b446345a26202d0a4d1684c68b42c385a049b2d018d9680c6ab406295a03102d00cd968066ab403145a001b2d000d5680052b4001d5a00042d0250167c668b3e32859f18e2cfb0e167926cb3c93559e4962cf18d9678c6ab3c63459e3152cf18a5678c40b3c33659e1952cf0c79678054b3c02959e0042cf0071670668b3494059949a2ccb101658038b2a33459301a2c998d1648038b2463459100e2c8b101640068b2034058e00e2c70d01634050b1a64058c1942c6190162c668b1693458a19a2c50101629880b0cc405836202c019015fc080afe01c57f3142b318d1595268ac893456301a2b198d1570c68aa604055201e2a724d1529280a9094054749a2a298d1515280a886285443202a198d150d268a84c3854049b2a024b1500c54a806295403102a00ca950063ca800365401a029fa4d14f4c68a7a03453d02029e00d14f0038a7864053b31a29d81014ec680a7404053901a29c80714e1880a6e034537620298b1014a4668a4093451e19a28ea4d146c668a3433451949a28b98d145c668a2c93451331a28518a1424c68a1033450831a28380d141cc50a0c3285031942808ca14006509fc6284fd62027e18a13f0c509f43284f819a27b8ca13dc6509ec31c4f600827b00d13cc0389e69404f04a0277b0e13b0c6c9d83364ec01b27600c13ad2809d09344e74a027318a13998809ca6344e549a2720cd13912809c66284e3194271b101388c689c431c4e249a2708cd13852809c06284e0194270310137cc689be31c4df01426f00a13758809b49344da31a26d00d13640509b23284d819426b8c713540509a89404d3014269a4d13498809a2c404d049a26818a134188099a3184cc01426600a132c0509949404c9014264b1013212809900284c8620263a50131c05098e6344c619a26300d131987098892c4c431b26218a931066c98832a4c418a26200d9310c689860404c2620260a501304c8098201c4c102026000d13000509800104c062025fa4d12fcc8097e01c4bf32025f0d012f803897c9404bd32025e81012f58709789364bc314a5e18812f065297831d4bc18a25e00d92f00249780084bc62025d8cd12ec6389769364ba49aa5d24d12e925897462a4ba314a5d18812e866c97432a4ba18f25d00d92e80549740254ba00f25d00212e86689703344b701425b99012d865096c9404b501a25aa5012b926895c6404a4014251990128806894494049e01a24f00a127128093203449901424c0ca125c66892c02849631a24a990125188092664049301a24980a124c03892463449101a2488071244c508da63446c49a23598d11a92688ce03446731422e18d116d2688b463445949a22b00d11580388aa01c45319e228a4d113528089694044a49a22418d112128088e62844732022318d111926888a6344451a02220cd111002088864044331a221b10110526888003444061c21f24d90f925887c62a43e314a1f18810f865487c31e43e01b21f00790f802287c00843e02021e80710f008087603443b19a213a4d109466884803442349a21100d108866884233442049a20f18d107866883a03441b49a20d00d1068c508203284100142080ca103865081a32840c1942050ca102465081003440749a20298d101466880a03440561e20225010092808029403ff3141ff9900ff8c687fc9403fd3141fe8ca0ff4c807f86343fc18e1fe2500fe86507f49353f831a9fc1880fe06547f031e3f800f1fc00d0fdc0507ecc403f331a1f980a0fc18807dc9343ed31a1f68ca0fac0507d63283ea0081f50070fa58807d09403e83201f430e0f9926a7cc92c3e63151f30ca8f9803a7cc0083e618e1f280d0f940387ca0343e40141f18070f780387ba0343d600e1ea80d0f3405078a6283b431a1d980d0ec526874c9403a549a1d118a0e6cc6873493439501a1caa500e44c6871264038831a1c39900e14680708c3838349b1c1a4d4e0d25870663638331a9c19880e0c66c70694038100e1c0a4d0df00386f693437a01a1bd0070de8c506e663437249a1b680d0db58706d693636b49a9b5a4b0dacc406d631e36b01b1b58078dac03a6d600836b4a01b33100d912806c804036400e1b218d0d70c806b663435a3201ac0d00d5d8706ac93635649a9ab24b0d58c6c6ac6353563101ab0cd8d592686a803435400e1aa30e0d4d26c6a692c3533101a98c78d4c06c6a601e35300e9a98020d4d8806a494035200e1a90d00d440806a234034d0201a68d00d300806989343474a01a2a500d112686846343424a01a098a0d04c8068063434031a19fb0e0cf525867a63633d31519e98a4cf4c4067a32a33d18f19e80d8cf528067864033c1a019db0e0ce926c67493533a49619d18d8ce8c6a67462033a19b19d0ca8ce926867003433800e19c0ca0cdd87066c93633649619b18a8cd8c5266c62033619519b0c78cd806c66c01e33600e99b0020cd988066a94033502019a8070cd468066832833402019a30e0ccd26c66693533349619998d8cccc6a66662033319b1998c78ccc06c66603533300f1998074ccc0386660083331a01990100cc868066204033101a1980070cc0c686526403251a01918100c8cc80644340321020190b130c70c98638f4831b4a618d1930c69e906323283194a618c1930c60068630f4831719418b8100c5d880628c4c3137a61892530c49e9062233431101a188b100c3988061ac4c30c4a61863d20c2c08061633430a620183b100c1989860a94c30519a1823d20c0c08060633430219a18098d0c006806006342ff02017f98d0bf86805fc0402fe4a017ea4d0bf52805f89342fc4a017da4d0bede905f4c4c2fa4a617d1930be86805f43282fa02017d00d0be92985f29342f91a617c8cd0be46505f23282f84a017ba4d0bdc6805ee3342f719417b8ca0bd80805ec9402f36201772500ba58805c83342dc49a16d0cd0b640685b09342d701a16b8cd0b586685aa9342d331a1698cd0b480685a09342cf01a16798a0b2c6505960282cb31a16318a0b14c685883342c4314161b0e0b04c6c58262a2c119b16080d8b040685800282bf01415f00a0af40685763282ba19415c80d0ae065056e3282b662015a8ca0ad4c505660402b21941588cd0ac06505603282af18e15780d0abc0505566402aa0141551900aa40505520342a861c15224c8a912585486362a419b15218d0a80c8053e62829f32014f18d0a78c6853a33429d32014e18a0a7065053864029b31a14d8c70a6c66853464029919414ca500a60c6c52e63529731a14b9880a5c66c52e32a29718f14b80d8a5c03c52e94029601a14b2500a5405052a934294620149a500a48c68524c4028f0141473100a3126851663428b61c144a4d8a24c6c51232928918a14480d8a24c68510634287314143a500a1405050a64028400e1423100a0d28050664028331a94118a4a08c4050433528218a14100d4a0805250401d2820041413100a0466850232828118e140b0e0a0126c50093528049a14024b0a00c6c50062a28019b1400ca8a0003a50000828019a13f8ca09f80504fc32827d02013e80d09f06384f604027b01a13d00a09e52804f00342784a013b81009dc0504ee02827600e13a8ca09d00504e202827031a13780709bcc684d6640267320133250098d2804c003425f32012e80d0974c684b803425c00e12e00d095405049c62823a18e11d00708e92684709402374a011a98d08b8c8045a64022b1a011530e08a526a45292c22931a91498808a466c45294022700e113a50089003844663421c32010d9900864680430c3821749a90ba4b085cc6a42e62021719b10ba50085403842a04021402010924d083128041494020949a10398d081d28040c62820632010298d08146504060102033201010d0080587040093620049a90024b0800c6a4006252003101000cd88006544003281fe4a00fe80707f46503f80401fc61c0fda4d47ed2583f66361fb31a8fd98807ec66c3f631e1fb01a8fd80787ec03a3f601c1fb0040fd8cd07e80503f401c1fa0200fc81007e00383ee3341f61a00fa80d07d4c803e864c1f37a60f925307c80803e40341f200e0f899007c00803e001c1f03260f781307bc0383de3281eb01a0f50ca07a40983d234c1e81940f401307a00683d06341e73200f325007952983c8f4c1e34a60f1a5307892683c434c1e219a0f10ca0788c683c26401e04a00efa530779e983ba94c1dd4a60ee24d07706983b83341dc1940ee250076c6503b69401da1940ed25007646503b294c1d84a00ec0ca0761e983ae94c1d71940eba5007586503acf4c1d54a60ea8ca0755e983a894c1d41940ea253074c6503a6f4c1d26260e925307492683a43281d27a60e8b1007452983a29341d11940e8b1307418803a094c1d01940e8006074128039e6401cf1a00e78ca073c08039ef441cd61c0e6a50873526c39a9351cd4960e69908734c6c39a62a1cd1a10e68ca873465039a0421cd01b0e680a4735e983989401cc3140e60d007306503986401cb7a20e53108729882394c381ca49b0e524d47292583946421ca31b0e518a87286843943361ca19a0e500d87280543946401c93140e48d30720668390c4c1c74a60e3993071cc6838ef441c66210e3310471987038c9421c649b0e318d8718c6a38c6341c63148e3188071866a38c3291c618e8e30c5071803a38c0121c66260e2a4d0714c9838a6341c51a60e2bd10711884388c411c461c0e2250871126c3886421c43208e21900710c523886201c41a10e20d0471065238831d1c418a0e20074711e9838694c1c31a00e18ca070c638386c421c26208e131007098703849361c249a8e124b0708c843846411c23200e118d8708c6a38462a1c23148e118807086843843361c21950e10c787080843840361c20150e10074709e9838294c1c13260e098d07040983820341c100e0e0bd3070128038064c1c031a0e0013070006838001c1c04a60df8d306fc65037e3401be18e0df01006f805037c0101be4a60de8d006f465037a64c1bc31a0de0cd06f00383783401bb1940dd81006ec0503760101bb3200dca4d06e129836ef4c1b63260db19306d4c5036a34c1b51940da8c706d4c983626341b13140d899306b4c6835a6281ad6200d4313069989834ac401a34a00d1b13068526834294c1a04a60cfa50067d29833c94019e3240ceb100670c8033864c19a3200cd1930664c8033231c19900e0cc993066188032e9401971a00cba53065928032cc401914a00c88d0064408032294c1904a00c800a064002031c02818c00e0c600a062c038316f4418a6210c5310462987031494218a4a08c524d862926a31492c18a3210c51904628c6c31463518a3150c518a4628c4031434218a1948c50c7862863231431418a0210c500a862804a31401d18a0090c500446280103146341883200c38cd061d28030c94c1857a60c225306106803083341841940c1a5006086803043281824a60c0a4d06046983023341811940c098d0600c802fe33417f4a00bf25305f5e982f894c17c1a00be0cd05f06502f694017a1a00bd0ca05e92982f29341791a60bc8cd05e46502f29401781940bc25005dc6502ee9401761940bb25305d52802ea3281757a60ba25305d06502e89401731940b9bd305c92982e43281727a60b8a5305c46502e294c1701940b83d305bd8982de94c16f49a0b78ca05bde982dcc4016e4a60b724d05b86502dcc4c16d6200b6a5305b46502da94016c3200b60d005b06502d804016c01a0b63d105a98702d494216a49b0b524d45a92582d464216a31b0b518a85a86842d432a16a1940b501085a806c2d403516a7a60b4a5005a4c502d23401691940b481005a40682d26401687a20b3b10859d8822cec3816749b0b3a4d459d2582ce64216731b0b398a859c6842ce33616719a0b380d859c06a2ce02a1670148b380a059cc802cc6281661a60b28cd05940982ca0401656260b22530590c982c86341647a20b1b10858d8822c6c381634a10b1a4d858cc6c2c663516331a0b198a458cc402c63351631948b18c7458c6282c601d1630090b1b1305892682c464c16231a0b10d30589e882c2c421616208b0b0e05852842c29361613210b09904584c802c26291613100b08d085846822c232916118e8b08c5058403a2c2f4c1604a60b00d005806502c031c1606210afb10457d8802bec3815f49b0afa4d457d2582be64215f3208af990057cc6c2be63515f3150af98a457cc402be34215f19b0af8ca857c63c2be04215f01b0af80d457c0682be02a15f0148af80a057de982bc64c15e31a0af01305780682bc01c15e4a00ae8d005746502ba02815d7a20ae31085718822b8c3815c4a10ae24d8570c6c2b863515c3148ae18805706822b831d15c18a0ae00d857003c2b801c15c0090ae3d3056cc982b663415b1a60ad813056c0682b601c15b4a60ad25005686982b434015a1940ad0130569e882b2c421596208acb0e05652842b29361593210ac9904564c6c2b263515931a0ac98a4564c402b23421591a08ac8c505640842b203615901a0ac80785640382b2f4c1581a00ac01005600502b00101587a60ab8d0055c6502ae0401573260ab18d05586982ac04c15600e0ab19305546802aa3281550200aa80a05540202aaf4c1524a60a88d305446502a294c1501a60a80ca0540c9829e34c14f18e0a780a053cc9829463414a3140a50d30528c9828a6341453140a28d30515880280c4c13e62609eb1004ed280276c4c13a49a09d25304e5280272c401387a209b31084d987026c93613649a89b24b04d8c6c26c62a1361a109b01084d8c9826ac401334a00998d004cd2982649401321a60990d304c4680262c401304a00980d004c008026094c12f4a00978d304bc05025e34c12e1a009700404b9e8825ac4212d620896b0e04b528425a94112d49b096a4d44b525825a64212d31b09698a84b468425a34112d1a00968cd44b462825a04212d01e89680a84b403a25a01212d00889680204b5e9825404012a01a09525304a46982523281291940940ca049de9824804012401a092253048c6982463281231940910ca048465024001812019408f8ca047929823a32811d7a608e2530470650238f4c11b4a608d8ca046de98234c4c11a4a608d0ca0469e98232c401194a608c8ca04652802306401181a008c0100461e8822cc381164a108b24d8458c8422c6361161a108b010845806c22c64011532008a18a0450698226c4c1124a60891930449e88222c421114a108898d4444c5222262011119a8888ca444463a22231411100e8888048445e982203401101940880c7044188421ec4110f620087b0e043d26c21e93510f496087990843cc6c21e62a10f1a10878cd843c65421e04210f01b08780a843de9821cc4c10e326087013043803821c62810d026086810043405021a01c10d7a60863100430c9821804c10c00e086253042c69821632810b7a20853108429882214c3810a4a108524d8428c8421464110a32008518a4428c4021434210a19e8850cd842862821404210a020085007842803821464c1091a00848ca04240802120101091a0084193041c03820ef4c1061a0083010041802020c6341053200820cd04100682089401034a60813d3040529820234010119a08081004040682023281004a007f8d003fc6501fe3280fe02607f25003f46801fa3280fd02607e99303f0c681f834c0fc19a07e0c703f00981f80400fc32607b18d03d8c501ec04c0f632607818d03c0c501e004c0f0324077b1003ad8981d2c4c0e862007325003998981ca9340e54a607225003918801c69400e332607119003886381c401c0e24a6070a500385e981bec400de1a006f3d103758841bac380dd49b06ea4d43752581ba6360dd31506e8d083746541ba31d0dd18a06e81083746501b8c400db1a006d810036de881b4c420da61c06d24d836926a1b492c0da31b06d18a83686841b432a0da18e86d0c503680841b40120da19406c81303640201b2f440d862106c31043618701b09420d84a086c24d836126a1b092c0d832106c18d8360c541b03420d819e86c0ca836063a1b03140d802106c01043600801b00350d800906c00443600101b03400d702006b80d035c6501ac3280d519406a0d0034c0801a60340d31940690ca03446501a03280cf4a60670ca033929819a3280cd1940663d3032d2981963280cb7a60652500328650194f4c0c9626064a530324650192f4c0c86200642500320650190c400c74a0063990031c68018e0400c762006324d0318c6818c3340c60200630130315e98188c4c0c44a60621930311e98186c400c34a0061990030d882182c3e0c161c060a50430526c1829350c149606098d8304c541823360c1195060810830406c1820350c101a060807430589818064c0c0026060007030065017e0280bf7a205f31082f928417c6420be31005f0cd42f863a17c3140be02105f00782f803817c0120be19405e81302f405017a0100bc02005d80a02ec0981740340ba00e05d00402e46801700400b819405b8ca02d863816a04c0b51a005881302c068015e04c0af1a60570cd02b809815c0400ae19a05501002a466815004c0a81a60538cd029c09814e0400a7620051313028189813ec4009d4a004eb13027126813894c09b4a004da500269e88130c380984a104c24d826126a13092c09831b04c18a826068413004209862604ba53025cc9812cf4409562104ab10425587012a9420954a084aa4b0254c8412a6360956200498d0024c650126f4409262104930e024926c12493509249604918d8248c541243420921950490ca42486281240420927a6048b1302446981223280917a20483108241882120c380904a104825042412581206420903150480d0824068212032a0901948480ca02406281200360903260478d3023d88011c34008e194047010023806811cf4408d621046b0e023526c11a93508d49604698d8234c5411a34208d1950468ca423462811a04208d01b04680d023402411af4c08c6260460d3023065011804c08c01a0463d1022d884116c4108b61c045a50822d28211692c08b32104598a822c68411634108b1950458ca422c65011631408b021045810022c06c11601208b3260450d3022809811404008a0080453d10225884112c4108961c044a50822528211293608949a844a4b0224c841126360893150448d082246821123400891950448ca4224650112314089021044810422408011203608901a84480d0224024112011089004044a500220c981109400871a6043813021d28010c64c0861a6043013021989810ac400856260423100211898106c4008392a0413d602098b010495808232604118d020869810434008202604101002098b0102c4008132c0409900204c6810263408062603fb1001fcc980fe64007f31a03f98d01f86980fcc4c07d62003e99301f4c800fa63407d02c03e98d01f06980f805807c4a603da5001ed2680f664c07b32003d98d01ecc500f635807b1a003d81601ec0980f634007a62603c0d001e00800f00340784a603b8d301dc6500ee32807619403a8d001d18980e434007202003900d01c92980e234c0711940388ca01c06500de94c06e1940370ca01b46500d832806b7a603525001a86500d4f4c0694a00348ca01a5e980d0c4c0684a00340ca01a1e980cec400674a00338ca019d2680cc63406619a0330100199e880c8c380644a103224d8190c840c86360641a103200d819006a0c803406401483218d018cc680c46280621a003081301858800c09400603200303d1017d8840be94205f31a82f98a417cc400be33505f19482f8c7417c6280be01d05f62602f0cd01786500bc31c05e61f02eb0e01752840ba94105d4a002ea4d817526a0ba92c05d32102e98d8174c540ba34205d19b02e8ca81740840ba03605d01a82e80d017403a0bac4c05c32002e01001700380b894c05b1a602d8ca016de880b4c4205a4a102d1908168c820b464005a31a82d18a4168c400b433505a18a02d01081680800b401e05a00e02d18a01646980b203405901402c80701652800b034005819402c01301600500b032805701a02b804015c6680ac02805632002a80d01540380aa33405401a02a00401506800a60400534a60288d001440800a29400501a00280ca014128009e34004f19402798d013866809c31c04e0260270d0012468009064004731a02398a011c66808e04004719a0210cd0104c800806340403140200cd0100080080c4003b62601cb1300e188006c94003662601aa4d00d529806894003431a0190c700c803806494c0313260183d100bd88405ec4102f61c017a5040bd26205e92c02f32101798d80bd89805a32802d7a201631040b187005894202c4a081624b00b0c8405862a02c1a08160ca80b065205832802c18a01600d80b0698056c4c02a19401500d00a9e88052c4102961c014a5080a528205292c02932101498a80a468205232a0291948148ca00a46280520360290090148d300a00800500100287a2013b10809d88204ec380274a1013a50409d26c04e935027496013990809cc6c04e62a0271a08138cc409c65404e3290271940138c5009c08204e03602701a81380d009c04a04e012027008813802009ccb004c6400261ac0130d0009863804c05802602601300a0098cb004a6340251ac0128d000940b004a040025008012a56009128004865802432001218a00900680489580234a0011996008cc8004662802301a011c940089e9c044f4d0227a2011313808989a044c4202262081130e008929c04494202249b0111938088c9a04464c02231b01118d4088c680446290223100110d3808869804433602219a0110c7808863804404e02202101100d408803c04401d02200881100200892b004293402132c01098d0084c500420100214ac01025000812680400100204ac00fa50007d26803e01001f92800f3d38079e9a03cf4401e62700f313407988403cc4101e61c00f253807929a03c94201e4a080f24d807926a03c92c01e32700f18d4078c5403c62501e31000f0d3807866c03c32901e18f00f0c7407862803c04e01e01b00f00a407803c03c01d01e00900f004407802003c00801e4ac00ea500074cb003a64001d31400e8d6007469803a03401d4ac00e2500070cb003864001c31400e0d6007069803803401c92800dbd3806de9a036f4401b62700db13406d884036c4101b61c00da53806d28403693601b32700d993406cc9803663601b31a80d98d006cc5203662001b1a700d8d3006c66c03633401b18f00d8c7006c09c03604d01b02600d810806c08203604001b00f00d807406c02203600801b4ac00d1960068c5003433401a01a00d00400692b003294001949a00c99600640200329580184a000c24d0060cb003001001892800bbd3805de9a02ef4401762700bb13405d88402ec4101761c00ba53805d28402e93601732700b993405cc9802e64101731000b8d3805c66c02e31e01702700b80d805c03c02e0100174ac00b1960058c5002c33401602c00b01300592b002a65801531400a8cd00540b002a04c01592800a3d38051e9a028f4401462700a310805129c02894201432700a1934050c9802863501431480a188005069c02834c01418f00a0c7005009c02804901402100a00a405005002801e01400e80a00440500100289580134a0009996004cc800266280131ac0098d3004c0b002604c013008009a5600492800249340121ac00901600480200249580114a0008a4d00446b0022058011008008c940041e9c020f4d0107a2008313804189a020c4201062080830e004129c02094201049b0081938040c92020636010314808188004069c02034c01018f008013804009802001e01000800818a003c6b001e05800f02600798a00386b001c05800e0260074940035e9c01af4d00d7a2006b13803588401a94e00d4a10069938034c8401a62000d1a70068d0803463c01a31c00d027006813403409801a03500d00f006807403402201a00800d3140060d600300b001801000c32c005990002c6b001634c00b02c005813002c02001665800a3200050d6002869801405800a026005004002a4a0012f4e0097a6804bd1002589c012c4d009621004b10402587001294e0094a1004a4d8024c9c01264d00932600498d8024c6a0126340093100048d380246980123420091a00048c7802409c01204c009021004810002403c01201000962c00431300218800109580084a600425000212680106640083260040d900206b001006400802c004004002129800e64c0073140038d6001c0b000e04c0074a60031930018c5000c35800602c003013001a4a000af4e0057a6802bd1001589c00ac420054a7002a508014c8400a64100532000298d4014c5200a6200051a10028d0001463c00a31c005027002813401409800a03d00501a802807801403a00a011005004002a500010c800086280041ac002016001002000894c0034a0001a4d000cc8000634c003026001804000d29800494000249a001190000869800404c0020080014940005e9c002f4d0017a2000b13800589a002c42001620800b0e000529c00294200149b0009934004c7a00263600131a80098d0004c400023420011a00008c7800408400204000100f00080400047f80003e70001ef0000f740007b80003db0001eb8000f3c00078e0003be0001de8000ef00007760003b70001d78000e9c0006fc00037d0001be0000dec0006ee00036f0001b38000bf80005fa0002fc00017d8000bdc0005de0002e70000ff80007f80003fa0001fc0000fd80007dc0003de0001e7000 i
def s4Tags := dagTraceTags s4Mask 136 (dagTagBases s4StockWords 0xffffffffc0000000000000000000000000000000003fffe00000000000000000000000000000000000000ffff80003fffe00000000000000001ffff00007fffc0001ffffffff80000000000000000000000000000000007fffc0000000000000000000000000000000003ffffffff0000000000000000000000000000000000ffffffffc0000000000000000000000000000000003ffffffff 0x889244492224911248892444922249112400490024801240092004900248012400924404a2025101288094404a20251012880922201110088804440222011100888044401100088004400220011000880044002200f00078003c001e000f00078003c001e0000f00078003c001e000f00078003c001e0000e000700038001c000e000700038001c0001c000e000700038001c000e00070003800038001c000e000700038001c000e0007 136) 8 s4Data
def s4States := dagTrace s4Mask s4StockWords 8 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 25 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 3962 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 8 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 3962 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock64 : treeBlock 64 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock128 : treeBlock 128 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock192 : treeBlock 192 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock256 : treeBlock 256 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock320 : treeBlock 320 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock384 : treeBlock 384 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock448 : treeBlock 448 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock512 : treeBlock 512 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock576 : treeBlock 576 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock640 : treeBlock 640 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock704 : treeBlock 704 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock768 : treeBlock 768 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock832 : treeBlock 832 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock896 : treeBlock 896 64 s4RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock960 : treeBlock 960 64 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 3962 s4States s4Moves s4Links 0) s4StockWords 8 = true := (@treeBlock_merge 0 512 512 _ (@treeBlock_merge 0 256 256 _ (@treeBlock_merge 0 128 128 _ (@treeBlock_merge 0 64 64 _ s4RootBlock0 s4RootBlock64) (@treeBlock_merge 128 64 64 _ s4RootBlock128 s4RootBlock192)) (@treeBlock_merge 256 128 128 _ (@treeBlock_merge 256 64 64 _ s4RootBlock256 s4RootBlock320) (@treeBlock_merge 384 64 64 _ s4RootBlock384 s4RootBlock448))) (@treeBlock_merge 512 256 256 _ (@treeBlock_merge 512 128 128 _ (@treeBlock_merge 512 64 64 _ s4RootBlock512 s4RootBlock576) (@treeBlock_merge 640 64 64 _ s4RootBlock640 s4RootBlock704)) (@treeBlock_merge 768 128 128 _ (@treeBlock_merge 768 64 64 _ s4RootBlock768 s4RootBlock832) (@treeBlock_merge 896 64 64 _ s4RootBlock896 s4RootBlock960))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block16 : treeBlock 16 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block32 : treeBlock 32 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block48 : treeBlock 48 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block64 : treeBlock 64 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block80 : treeBlock 80 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block96 : treeBlock 96 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block112 : treeBlock 112 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block128 : treeBlock 128 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block144 : treeBlock 144 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block160 : treeBlock 160 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block176 : treeBlock 176 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block192 : treeBlock 192 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block208 : treeBlock 208 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block224 : treeBlock 224 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block240 : treeBlock 240 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block256 : treeBlock 256 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block272 : treeBlock 272 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block288 : treeBlock 288 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block304 : treeBlock 304 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block320 : treeBlock 320 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block336 : treeBlock 336 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block352 : treeBlock 352 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block368 : treeBlock 368 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block384 : treeBlock 384 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block400 : treeBlock 400 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block416 : treeBlock 416 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block432 : treeBlock 432 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block448 : treeBlock 448 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block464 : treeBlock 464 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block480 : treeBlock 480 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block496 : treeBlock 496 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block512 : treeBlock 512 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block528 : treeBlock 528 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block544 : treeBlock 544 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block560 : treeBlock 560 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block576 : treeBlock 576 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block592 : treeBlock 592 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block608 : treeBlock 608 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block624 : treeBlock 624 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block640 : treeBlock 640 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block656 : treeBlock 656 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block672 : treeBlock 672 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block688 : treeBlock 688 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block704 : treeBlock 704 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block720 : treeBlock 720 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block736 : treeBlock 736 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block752 : treeBlock 752 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block768 : treeBlock 768 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block784 : treeBlock 784 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block800 : treeBlock 800 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block816 : treeBlock 816 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block832 : treeBlock 832 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block848 : treeBlock 848 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block864 : treeBlock 864 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block880 : treeBlock 880 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block896 : treeBlock 896 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block912 : treeBlock 912 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block928 : treeBlock 928 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block944 : treeBlock 944 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block960 : treeBlock 960 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block976 : treeBlock 976 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block992 : treeBlock 992 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1008 : treeBlock 1008 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1024 : treeBlock 1024 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1040 : treeBlock 1040 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1056 : treeBlock 1056 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1072 : treeBlock 1072 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1088 : treeBlock 1088 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1104 : treeBlock 1104 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1120 : treeBlock 1120 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1136 : treeBlock 1136 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1152 : treeBlock 1152 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1168 : treeBlock 1168 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1184 : treeBlock 1184 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1200 : treeBlock 1200 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1216 : treeBlock 1216 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1232 : treeBlock 1232 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1248 : treeBlock 1248 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1264 : treeBlock 1264 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1280 : treeBlock 1280 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1296 : treeBlock 1296 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1312 : treeBlock 1312 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1328 : treeBlock 1328 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1344 : treeBlock 1344 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1360 : treeBlock 1360 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1376 : treeBlock 1376 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1392 : treeBlock 1392 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1408 : treeBlock 1408 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1424 : treeBlock 1424 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1440 : treeBlock 1440 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1456 : treeBlock 1456 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1472 : treeBlock 1472 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1488 : treeBlock 1488 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1504 : treeBlock 1504 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1520 : treeBlock 1520 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1536 : treeBlock 1536 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1552 : treeBlock 1552 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1568 : treeBlock 1568 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1584 : treeBlock 1584 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1600 : treeBlock 1600 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1616 : treeBlock 1616 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1632 : treeBlock 1632 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1648 : treeBlock 1648 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1664 : treeBlock 1664 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1680 : treeBlock 1680 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1696 : treeBlock 1696 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1712 : treeBlock 1712 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1728 : treeBlock 1728 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1744 : treeBlock 1744 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1760 : treeBlock 1760 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1776 : treeBlock 1776 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1792 : treeBlock 1792 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1808 : treeBlock 1808 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1824 : treeBlock 1824 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1840 : treeBlock 1840 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1856 : treeBlock 1856 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1872 : treeBlock 1872 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1888 : treeBlock 1888 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1904 : treeBlock 1904 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1920 : treeBlock 1920 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1936 : treeBlock 1936 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1952 : treeBlock 1952 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1968 : treeBlock 1968 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block1984 : treeBlock 1984 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2000 : treeBlock 2000 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2016 : treeBlock 2016 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2032 : treeBlock 2032 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2048 : treeBlock 2048 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2064 : treeBlock 2064 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2080 : treeBlock 2080 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2096 : treeBlock 2096 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2112 : treeBlock 2112 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2128 : treeBlock 2128 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2144 : treeBlock 2144 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2160 : treeBlock 2160 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2176 : treeBlock 2176 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2192 : treeBlock 2192 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2208 : treeBlock 2208 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2224 : treeBlock 2224 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2240 : treeBlock 2240 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2256 : treeBlock 2256 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2272 : treeBlock 2272 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2288 : treeBlock 2288 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2304 : treeBlock 2304 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2320 : treeBlock 2320 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2336 : treeBlock 2336 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2352 : treeBlock 2352 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2368 : treeBlock 2368 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2384 : treeBlock 2384 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2400 : treeBlock 2400 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2416 : treeBlock 2416 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2432 : treeBlock 2432 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2448 : treeBlock 2448 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2464 : treeBlock 2464 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2480 : treeBlock 2480 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2496 : treeBlock 2496 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2512 : treeBlock 2512 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2528 : treeBlock 2528 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2544 : treeBlock 2544 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2560 : treeBlock 2560 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2576 : treeBlock 2576 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2592 : treeBlock 2592 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2608 : treeBlock 2608 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2624 : treeBlock 2624 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2640 : treeBlock 2640 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2656 : treeBlock 2656 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2672 : treeBlock 2672 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2688 : treeBlock 2688 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2704 : treeBlock 2704 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2720 : treeBlock 2720 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2736 : treeBlock 2736 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2752 : treeBlock 2752 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2768 : treeBlock 2768 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2784 : treeBlock 2784 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2800 : treeBlock 2800 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2816 : treeBlock 2816 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2832 : treeBlock 2832 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2848 : treeBlock 2848 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2864 : treeBlock 2864 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2880 : treeBlock 2880 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2896 : treeBlock 2896 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2912 : treeBlock 2912 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2928 : treeBlock 2928 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2944 : treeBlock 2944 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2960 : treeBlock 2960 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2976 : treeBlock 2976 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block2992 : treeBlock 2992 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3008 : treeBlock 3008 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3024 : treeBlock 3024 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3040 : treeBlock 3040 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3056 : treeBlock 3056 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3072 : treeBlock 3072 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3088 : treeBlock 3088 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3104 : treeBlock 3104 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3120 : treeBlock 3120 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3136 : treeBlock 3136 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3152 : treeBlock 3152 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3168 : treeBlock 3168 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3184 : treeBlock 3184 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3200 : treeBlock 3200 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3216 : treeBlock 3216 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3232 : treeBlock 3232 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3248 : treeBlock 3248 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3264 : treeBlock 3264 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3280 : treeBlock 3280 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3296 : treeBlock 3296 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3312 : treeBlock 3312 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3328 : treeBlock 3328 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3344 : treeBlock 3344 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3360 : treeBlock 3360 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3376 : treeBlock 3376 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3392 : treeBlock 3392 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3408 : treeBlock 3408 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3424 : treeBlock 3424 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3440 : treeBlock 3440 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3456 : treeBlock 3456 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3472 : treeBlock 3472 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3488 : treeBlock 3488 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3504 : treeBlock 3504 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3520 : treeBlock 3520 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3536 : treeBlock 3536 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3552 : treeBlock 3552 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3568 : treeBlock 3568 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3584 : treeBlock 3584 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3600 : treeBlock 3600 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3616 : treeBlock 3616 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3632 : treeBlock 3632 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3648 : treeBlock 3648 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3664 : treeBlock 3664 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3680 : treeBlock 3680 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3696 : treeBlock 3696 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3712 : treeBlock 3712 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3728 : treeBlock 3728 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3744 : treeBlock 3744 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3760 : treeBlock 3760 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3776 : treeBlock 3776 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3792 : treeBlock 3792 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3808 : treeBlock 3808 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3824 : treeBlock 3824 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3840 : treeBlock 3840 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3856 : treeBlock 3856 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3872 : treeBlock 3872 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3888 : treeBlock 3888 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3904 : treeBlock 3904 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3920 : treeBlock 3920 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3936 : treeBlock 3936 16 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block3952 : treeBlock 3952 10 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 3962 s4Check = true := (@treeBlock_merge 0 1984 1978 _ (@treeBlock_merge 0 992 992 _ (@treeBlock_merge 0 496 496 _ (@treeBlock_merge 0 240 256 _ (@treeBlock_merge 0 112 128 _ (@treeBlock_merge 0 48 64 _ (@treeBlock_merge 0 16 32 _ s4Block0 (@treeBlock_merge 16 16 16 _ s4Block16 s4Block32)) (@treeBlock_merge 48 32 32 _ (@treeBlock_merge 48 16 16 _ s4Block48 s4Block64) (@treeBlock_merge 80 16 16 _ s4Block80 s4Block96))) (@treeBlock_merge 112 64 64 _ (@treeBlock_merge 112 32 32 _ (@treeBlock_merge 112 16 16 _ s4Block112 s4Block128) (@treeBlock_merge 144 16 16 _ s4Block144 s4Block160)) (@treeBlock_merge 176 32 32 _ (@treeBlock_merge 176 16 16 _ s4Block176 s4Block192) (@treeBlock_merge 208 16 16 _ s4Block208 s4Block224)))) (@treeBlock_merge 240 128 128 _ (@treeBlock_merge 240 64 64 _ (@treeBlock_merge 240 32 32 _ (@treeBlock_merge 240 16 16 _ s4Block240 s4Block256) (@treeBlock_merge 272 16 16 _ s4Block272 s4Block288)) (@treeBlock_merge 304 32 32 _ (@treeBlock_merge 304 16 16 _ s4Block304 s4Block320) (@treeBlock_merge 336 16 16 _ s4Block336 s4Block352))) (@treeBlock_merge 368 64 64 _ (@treeBlock_merge 368 32 32 _ (@treeBlock_merge 368 16 16 _ s4Block368 s4Block384) (@treeBlock_merge 400 16 16 _ s4Block400 s4Block416)) (@treeBlock_merge 432 32 32 _ (@treeBlock_merge 432 16 16 _ s4Block432 s4Block448) (@treeBlock_merge 464 16 16 _ s4Block464 s4Block480))))) (@treeBlock_merge 496 240 256 _ (@treeBlock_merge 496 112 128 _ (@treeBlock_merge 496 48 64 _ (@treeBlock_merge 496 16 32 _ s4Block496 (@treeBlock_merge 512 16 16 _ s4Block512 s4Block528)) (@treeBlock_merge 544 32 32 _ (@treeBlock_merge 544 16 16 _ s4Block544 s4Block560) (@treeBlock_merge 576 16 16 _ s4Block576 s4Block592))) (@treeBlock_merge 608 64 64 _ (@treeBlock_merge 608 32 32 _ (@treeBlock_merge 608 16 16 _ s4Block608 s4Block624) (@treeBlock_merge 640 16 16 _ s4Block640 s4Block656)) (@treeBlock_merge 672 32 32 _ (@treeBlock_merge 672 16 16 _ s4Block672 s4Block688) (@treeBlock_merge 704 16 16 _ s4Block704 s4Block720)))) (@treeBlock_merge 736 128 128 _ (@treeBlock_merge 736 64 64 _ (@treeBlock_merge 736 32 32 _ (@treeBlock_merge 736 16 16 _ s4Block736 s4Block752) (@treeBlock_merge 768 16 16 _ s4Block768 s4Block784)) (@treeBlock_merge 800 32 32 _ (@treeBlock_merge 800 16 16 _ s4Block800 s4Block816) (@treeBlock_merge 832 16 16 _ s4Block832 s4Block848))) (@treeBlock_merge 864 64 64 _ (@treeBlock_merge 864 32 32 _ (@treeBlock_merge 864 16 16 _ s4Block864 s4Block880) (@treeBlock_merge 896 16 16 _ s4Block896 s4Block912)) (@treeBlock_merge 928 32 32 _ (@treeBlock_merge 928 16 16 _ s4Block928 s4Block944) (@treeBlock_merge 960 16 16 _ s4Block960 s4Block976)))))) (@treeBlock_merge 992 496 496 _ (@treeBlock_merge 992 240 256 _ (@treeBlock_merge 992 112 128 _ (@treeBlock_merge 992 48 64 _ (@treeBlock_merge 992 16 32 _ s4Block992 (@treeBlock_merge 1008 16 16 _ s4Block1008 s4Block1024)) (@treeBlock_merge 1040 32 32 _ (@treeBlock_merge 1040 16 16 _ s4Block1040 s4Block1056) (@treeBlock_merge 1072 16 16 _ s4Block1072 s4Block1088))) (@treeBlock_merge 1104 64 64 _ (@treeBlock_merge 1104 32 32 _ (@treeBlock_merge 1104 16 16 _ s4Block1104 s4Block1120) (@treeBlock_merge 1136 16 16 _ s4Block1136 s4Block1152)) (@treeBlock_merge 1168 32 32 _ (@treeBlock_merge 1168 16 16 _ s4Block1168 s4Block1184) (@treeBlock_merge 1200 16 16 _ s4Block1200 s4Block1216)))) (@treeBlock_merge 1232 128 128 _ (@treeBlock_merge 1232 64 64 _ (@treeBlock_merge 1232 32 32 _ (@treeBlock_merge 1232 16 16 _ s4Block1232 s4Block1248) (@treeBlock_merge 1264 16 16 _ s4Block1264 s4Block1280)) (@treeBlock_merge 1296 32 32 _ (@treeBlock_merge 1296 16 16 _ s4Block1296 s4Block1312) (@treeBlock_merge 1328 16 16 _ s4Block1328 s4Block1344))) (@treeBlock_merge 1360 64 64 _ (@treeBlock_merge 1360 32 32 _ (@treeBlock_merge 1360 16 16 _ s4Block1360 s4Block1376) (@treeBlock_merge 1392 16 16 _ s4Block1392 s4Block1408)) (@treeBlock_merge 1424 32 32 _ (@treeBlock_merge 1424 16 16 _ s4Block1424 s4Block1440) (@treeBlock_merge 1456 16 16 _ s4Block1456 s4Block1472))))) (@treeBlock_merge 1488 240 256 _ (@treeBlock_merge 1488 112 128 _ (@treeBlock_merge 1488 48 64 _ (@treeBlock_merge 1488 16 32 _ s4Block1488 (@treeBlock_merge 1504 16 16 _ s4Block1504 s4Block1520)) (@treeBlock_merge 1536 32 32 _ (@treeBlock_merge 1536 16 16 _ s4Block1536 s4Block1552) (@treeBlock_merge 1568 16 16 _ s4Block1568 s4Block1584))) (@treeBlock_merge 1600 64 64 _ (@treeBlock_merge 1600 32 32 _ (@treeBlock_merge 1600 16 16 _ s4Block1600 s4Block1616) (@treeBlock_merge 1632 16 16 _ s4Block1632 s4Block1648)) (@treeBlock_merge 1664 32 32 _ (@treeBlock_merge 1664 16 16 _ s4Block1664 s4Block1680) (@treeBlock_merge 1696 16 16 _ s4Block1696 s4Block1712)))) (@treeBlock_merge 1728 128 128 _ (@treeBlock_merge 1728 64 64 _ (@treeBlock_merge 1728 32 32 _ (@treeBlock_merge 1728 16 16 _ s4Block1728 s4Block1744) (@treeBlock_merge 1760 16 16 _ s4Block1760 s4Block1776)) (@treeBlock_merge 1792 32 32 _ (@treeBlock_merge 1792 16 16 _ s4Block1792 s4Block1808) (@treeBlock_merge 1824 16 16 _ s4Block1824 s4Block1840))) (@treeBlock_merge 1856 64 64 _ (@treeBlock_merge 1856 32 32 _ (@treeBlock_merge 1856 16 16 _ s4Block1856 s4Block1872) (@treeBlock_merge 1888 16 16 _ s4Block1888 s4Block1904)) (@treeBlock_merge 1920 32 32 _ (@treeBlock_merge 1920 16 16 _ s4Block1920 s4Block1936) (@treeBlock_merge 1952 16 16 _ s4Block1952 s4Block1968))))))) (@treeBlock_merge 1984 992 986 _ (@treeBlock_merge 1984 496 496 _ (@treeBlock_merge 1984 240 256 _ (@treeBlock_merge 1984 112 128 _ (@treeBlock_merge 1984 48 64 _ (@treeBlock_merge 1984 16 32 _ s4Block1984 (@treeBlock_merge 2000 16 16 _ s4Block2000 s4Block2016)) (@treeBlock_merge 2032 32 32 _ (@treeBlock_merge 2032 16 16 _ s4Block2032 s4Block2048) (@treeBlock_merge 2064 16 16 _ s4Block2064 s4Block2080))) (@treeBlock_merge 2096 64 64 _ (@treeBlock_merge 2096 32 32 _ (@treeBlock_merge 2096 16 16 _ s4Block2096 s4Block2112) (@treeBlock_merge 2128 16 16 _ s4Block2128 s4Block2144)) (@treeBlock_merge 2160 32 32 _ (@treeBlock_merge 2160 16 16 _ s4Block2160 s4Block2176) (@treeBlock_merge 2192 16 16 _ s4Block2192 s4Block2208)))) (@treeBlock_merge 2224 128 128 _ (@treeBlock_merge 2224 64 64 _ (@treeBlock_merge 2224 32 32 _ (@treeBlock_merge 2224 16 16 _ s4Block2224 s4Block2240) (@treeBlock_merge 2256 16 16 _ s4Block2256 s4Block2272)) (@treeBlock_merge 2288 32 32 _ (@treeBlock_merge 2288 16 16 _ s4Block2288 s4Block2304) (@treeBlock_merge 2320 16 16 _ s4Block2320 s4Block2336))) (@treeBlock_merge 2352 64 64 _ (@treeBlock_merge 2352 32 32 _ (@treeBlock_merge 2352 16 16 _ s4Block2352 s4Block2368) (@treeBlock_merge 2384 16 16 _ s4Block2384 s4Block2400)) (@treeBlock_merge 2416 32 32 _ (@treeBlock_merge 2416 16 16 _ s4Block2416 s4Block2432) (@treeBlock_merge 2448 16 16 _ s4Block2448 s4Block2464))))) (@treeBlock_merge 2480 240 256 _ (@treeBlock_merge 2480 112 128 _ (@treeBlock_merge 2480 48 64 _ (@treeBlock_merge 2480 16 32 _ s4Block2480 (@treeBlock_merge 2496 16 16 _ s4Block2496 s4Block2512)) (@treeBlock_merge 2528 32 32 _ (@treeBlock_merge 2528 16 16 _ s4Block2528 s4Block2544) (@treeBlock_merge 2560 16 16 _ s4Block2560 s4Block2576))) (@treeBlock_merge 2592 64 64 _ (@treeBlock_merge 2592 32 32 _ (@treeBlock_merge 2592 16 16 _ s4Block2592 s4Block2608) (@treeBlock_merge 2624 16 16 _ s4Block2624 s4Block2640)) (@treeBlock_merge 2656 32 32 _ (@treeBlock_merge 2656 16 16 _ s4Block2656 s4Block2672) (@treeBlock_merge 2688 16 16 _ s4Block2688 s4Block2704)))) (@treeBlock_merge 2720 128 128 _ (@treeBlock_merge 2720 64 64 _ (@treeBlock_merge 2720 32 32 _ (@treeBlock_merge 2720 16 16 _ s4Block2720 s4Block2736) (@treeBlock_merge 2752 16 16 _ s4Block2752 s4Block2768)) (@treeBlock_merge 2784 32 32 _ (@treeBlock_merge 2784 16 16 _ s4Block2784 s4Block2800) (@treeBlock_merge 2816 16 16 _ s4Block2816 s4Block2832))) (@treeBlock_merge 2848 64 64 _ (@treeBlock_merge 2848 32 32 _ (@treeBlock_merge 2848 16 16 _ s4Block2848 s4Block2864) (@treeBlock_merge 2880 16 16 _ s4Block2880 s4Block2896)) (@treeBlock_merge 2912 32 32 _ (@treeBlock_merge 2912 16 16 _ s4Block2912 s4Block2928) (@treeBlock_merge 2944 16 16 _ s4Block2944 s4Block2960)))))) (@treeBlock_merge 2976 496 490 _ (@treeBlock_merge 2976 240 256 _ (@treeBlock_merge 2976 112 128 _ (@treeBlock_merge 2976 48 64 _ (@treeBlock_merge 2976 16 32 _ s4Block2976 (@treeBlock_merge 2992 16 16 _ s4Block2992 s4Block3008)) (@treeBlock_merge 3024 32 32 _ (@treeBlock_merge 3024 16 16 _ s4Block3024 s4Block3040) (@treeBlock_merge 3056 16 16 _ s4Block3056 s4Block3072))) (@treeBlock_merge 3088 64 64 _ (@treeBlock_merge 3088 32 32 _ (@treeBlock_merge 3088 16 16 _ s4Block3088 s4Block3104) (@treeBlock_merge 3120 16 16 _ s4Block3120 s4Block3136)) (@treeBlock_merge 3152 32 32 _ (@treeBlock_merge 3152 16 16 _ s4Block3152 s4Block3168) (@treeBlock_merge 3184 16 16 _ s4Block3184 s4Block3200)))) (@treeBlock_merge 3216 128 128 _ (@treeBlock_merge 3216 64 64 _ (@treeBlock_merge 3216 32 32 _ (@treeBlock_merge 3216 16 16 _ s4Block3216 s4Block3232) (@treeBlock_merge 3248 16 16 _ s4Block3248 s4Block3264)) (@treeBlock_merge 3280 32 32 _ (@treeBlock_merge 3280 16 16 _ s4Block3280 s4Block3296) (@treeBlock_merge 3312 16 16 _ s4Block3312 s4Block3328))) (@treeBlock_merge 3344 64 64 _ (@treeBlock_merge 3344 32 32 _ (@treeBlock_merge 3344 16 16 _ s4Block3344 s4Block3360) (@treeBlock_merge 3376 16 16 _ s4Block3376 s4Block3392)) (@treeBlock_merge 3408 32 32 _ (@treeBlock_merge 3408 16 16 _ s4Block3408 s4Block3424) (@treeBlock_merge 3440 16 16 _ s4Block3440 s4Block3456))))) (@treeBlock_merge 3472 240 250 _ (@treeBlock_merge 3472 112 128 _ (@treeBlock_merge 3472 48 64 _ (@treeBlock_merge 3472 16 32 _ s4Block3472 (@treeBlock_merge 3488 16 16 _ s4Block3488 s4Block3504)) (@treeBlock_merge 3520 32 32 _ (@treeBlock_merge 3520 16 16 _ s4Block3520 s4Block3536) (@treeBlock_merge 3552 16 16 _ s4Block3552 s4Block3568))) (@treeBlock_merge 3584 64 64 _ (@treeBlock_merge 3584 32 32 _ (@treeBlock_merge 3584 16 16 _ s4Block3584 s4Block3600) (@treeBlock_merge 3616 16 16 _ s4Block3616 s4Block3632)) (@treeBlock_merge 3648 32 32 _ (@treeBlock_merge 3648 16 16 _ s4Block3648 s4Block3664) (@treeBlock_merge 3680 16 16 _ s4Block3680 s4Block3696)))) (@treeBlock_merge 3712 128 122 _ (@treeBlock_merge 3712 64 64 _ (@treeBlock_merge 3712 32 32 _ (@treeBlock_merge 3712 16 16 _ s4Block3712 s4Block3728) (@treeBlock_merge 3744 16 16 _ s4Block3744 s4Block3760)) (@treeBlock_merge 3776 32 32 _ (@treeBlock_merge 3776 16 16 _ s4Block3776 s4Block3792) (@treeBlock_merge 3808 16 16 _ s4Block3808 s4Block3824))) (@treeBlock_merge 3840 64 58 _ (@treeBlock_merge 3840 32 32 _ (@treeBlock_merge 3840 16 16 _ s4Block3840 s4Block3856) (@treeBlock_merge 3872 16 16 _ s4Block3872 s4Block3888)) (@treeBlock_merge 3904 32 26 _ (@treeBlock_merge 3904 16 16 _ s4Block3904 s4Block3920) (@treeBlock_merge 3936 16 10 _ s4Block3936 s4Block3952))))))))
theorem s4Known : Known s4Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s1Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 9 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_109267

open PEqualNP.Outside.L_meta_109267 in
theorem PEqualNP.Outside.L_meta_109267 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 8655971 (5 * i.val + j.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0x841463
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  have checked : Lower (fullMask (5 * 5)) (stock) target.toNat 9 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s4Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  rintro ⟨C, hF, hReads, hsz, hrep⟩
  exact promiseLower raw target _ (by decide +kernel) (by decide +kernel) root (by decide +kernel) ⟨C, hF, hsz, hrep⟩
