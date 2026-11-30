import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108580__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {m y a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun m y s ((if neg then a ^^^ m else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {m y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {m y a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun m y s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) :
    next (m) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {m y t ws} (h : NatRun m y t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun m y s ys → f t ys = true) →
      next (m) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

theorem run_nil {α inv meet join y t} (h : @Run α inv meet join y t []) : False := by
  have key : ∀ t ws, @Run α inv meet join y t ws → ws ≠ [] := by
    intro t ws h
    induction h using Run.fold with
    | done => simp
    | perm hp _ ih => exact fun he => ih (List.Perm.eq_nil (he ▸ hp))
    | one => simp
    | two => simp
  exact key t [] h rfl

def isort (l : List ℕ) : List ℕ := l.insertionSort (· ≤ ·)

inductive BT where
  | lf : BT
  | nd : BT → List ℕ → BT → BT

def leqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && leqL s t
  | _, _ => false

theorem leqL_eq : ∀ a b : List ℕ, leqL a b = true → a = b
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
      simp only [leqL, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, leqL_eq s t h.2]
  | [], _ :: _, h => by simp [leqL] at h
  | _ :: _, [], h => by simp [leqL] at h

theorem leqL_self : ∀ a : List ℕ, leqL a a = true
  | [] => rfl
  | a :: s => by simp [leqL, leqL_self s]

def ltL : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: s, b :: t => Nat.blt a b || (Nat.beq a b && ltL s t)

def BT.mem : BT → List ℕ → Bool
  | .lf, _ => false
  | .nd l k r, x => leqL x k || (if ltL x k then l.mem x else r.mem x)

def BT.toList : BT → List (List ℕ)
  | .lf => []
  | .nd l k r => l.toList ++ k :: r.toList

theorem BT.mem_toList : ∀ (T : BT) (x : List ℕ), T.mem x = true → x ∈ T.toList
  | .lf, x, h => by simp [BT.mem] at h
  | .nd l k r, x, hm => by
      simp only [BT.mem, Bool.or_eq_true] at hm
      simp only [BT.toList, List.mem_append, List.mem_cons]
      rcases hm with he | hm
      · exact Or.inr (Or.inl (leqL_eq x k he))
      · split at hm
        · exact Or.inl (BT.mem_toList l x hm)
        · exact Or.inr (Or.inr (BT.mem_toList r x hm))

theorem all_app {α : Type} {p : α → Bool} {A B : List α} (ha : A.all p = true) (hb : B.all p = true) :
    (A ++ B).all p = true := by
  rw [List.all_append, ha, hb]; rfl

theorem cover {p : List ℕ → List (ℕ × ℕ) → Bool} (T : BT) (L : List (List ℕ × List (ℕ × ℕ)))
    (hK : T.toList = L.map Prod.fst) (hL : L.all (fun kh => p kh.1 kh.2) = true) :
    ∀ x, T.mem x = true → ∃ h, p x h = true := by
  intro x hx
  have h1 := BT.mem_toList T x hx
  rw [hK, List.mem_map] at h1
  obtain ⟨kh, hkh, rfl⟩ := h1
  exact ⟨kh.2, List.all_eq_true.1 hL kh hkh⟩

def accD (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => Nat.lor (Nat.xor w (Nat.shiftRight w d)) (accD d t)

def accM (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: t => bif Nat.testBit w q then accM q t else Nat.lor w (accM q t)

theorem accD_of (d i : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit i ≠ w.testBit (d + i) →
    (accD d ws).testBit i = true
  | [], w, hw, _ => by simp at hw
  | u :: t, w, hw, hne => by
      have e : accD d (u :: t) = (u ^^^ (u >>> d)) ||| accD d t := rfl
      rw [e, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_shiftRight, Bool.or_eq_true]
      rcases List.mem_cons.1 hw with rfl | hw'
      · left; cases h1 : w.testBit i <;> cases h2 : w.testBit (d + i) <;> simp_all
      · right; exact accD_of d i t w hw' hne

theorem accM_of (q p : ℕ) : ∀ (ws : List ℕ) (w : ℕ), w ∈ ws → w.testBit p = true →
    w.testBit q = false → (accM q ws).testBit p = true
  | [], w, hw, _, _ => by simp at hw
  | u :: t, w, hw, hp, hq => by
      rcases List.mem_cons.1 hw with rfl | hw'
      · have e : accM q (w :: t) = w ||| accM q t := by simp [accM, hq]
        rw [e, Nat.testBit_or, hp, Bool.true_or]
      · have ih := accM_of q p t w hw' hp hq
        cases hu : Nat.testBit u q
        · have e : accM q (u :: t) = u ||| accM q t := by simp [accM, hu]
          rw [e, Nat.testBit_or, ih, Bool.or_true]
        · have e : accM q (u :: t) = accM q t := by simp [accM, hu]
          rw [e, ih]

theorem land_sub {R X i : ℕ} (h : Nat.beq (Nat.land R X) R = true) (hi : R.testBit i = true) :
    X.testBit i = true := by
  have he : (R &&& X) = R := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and] at h2
  exact h2

theorem land_of {R X : ℕ} (h : ∀ i, R.testBit i = true → X.testBit i = true) :
    Nat.beq (Nat.land R X) R = true := by
  have he : (R &&& X) = R := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases hi : R.testBit i
    · rfl
    · rw [h i hi]; rfl
  exact Nat.beq_eq_true_eq _ _ ▸ he

def distOK (pD : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pD.all fun dr => Nat.beq (Nat.land dr.2 (accD dr.1 ws)) dr.2

def monoOK (pM : List (ℕ × ℕ)) (ws : List ℕ) : Bool :=
  pM.all fun qp => Nat.beq (Nat.land qp.2 (accM qp.1 ws)) qp.2

def via (y : ℕ) (pD pM : List (ℕ × ℕ)) (t : ℕ) (ws : List ℕ) : Bool :=
  Nat.ble ws.length (t + 1) && (t != 0 || leqL ws [y]) && distOK pD ws &&
    (ws.length != t + 1 || monoOK pM ws)

def prsOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) : Bool :=
  pD.all (fun dr => Nat.beq (Nat.land dr.2 (Nat.xor y (Nat.shiftRight y dr.1))) dr.2 &&
    Nat.beq (Nat.land dr.2 (Nat.xor m (Nat.shiftRight m dr.1))) 0) &&
  pM.all (fun qp => Nat.beq (Nat.land qp.2 y) qp.2 && !Nat.testBit y qp.1)

theorem land_zero {R X i : ℕ} (h : Nat.beq (Nat.land R X) 0 = true) (hi : R.testBit i = true) :
    X.testBit i = false := by
  have he : (R &&& X) = 0 := Nat.eq_of_beq_eq_true h
  have h2 := congrArg (fun z => Nat.testBit z i) he
  simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h2
  exact h2

theorem via_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} (hp : prsOK m y pD pM = true) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : via y pD pM t ws = true := by
  simp only [prsOK, Bool.and_eq_true, List.all_eq_true] at hp
  have hl := run_len h
  simp only [via, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨by rw [Nat.ble_eq]; exact hl, ?_⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · right; rw [zero_done h rfl]; exact leqL_self _
    · left; simp only [bne_iff_ne, ne_eq]; omega
  · simp only [distOK, List.all_eq_true]
    intro dr hdr
    apply land_of
    intro i hi
    have h12 := hp.1 dr hdr
    have hy : (y ^^^ (y >>> dr.1)).testBit i = true := land_sub h12.1 hi
    have hmx : (m ^^^ (m >>> dr.1)).testBit i = false := land_zero h12.2 hi
    simp only [Nat.testBit_xor, Nat.testBit_shiftRight] at hy hmx
    have hmm : m.testBit i = m.testBit (dr.1 + i) := by
      cases h1 : m.testBit i <;> cases h2 : m.testBit (dr.1 + i) <;> simp_all
    by_contra hc
    have hall : ∀ w ∈ ws, w.testBit i = w.testBit (dr.1 + i) := by
      intro w hw
      by_contra hne
      exact hc (accD_of dr.1 i ws w hw hne)
    have := run_bits h i (dr.1 + i) hmm hall
    rw [this] at hy; simp at hy
  · by_cases hlen : ws.length = t + 1
    · right
      simp only [monoOK, List.all_eq_true]
      intro qp hqp
      have h1 := hp.2 qp hqp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
      apply land_of
      intro p hpP
      have hyp : y.testBit p = true := land_sub h1.1 hpP
      by_contra hc
      have hle : ∀ w ∈ ws, w.testBit p ≤ w.testBit qp.1 := by
        intro w hw
        cases h2 : w.testBit p
        · exact Bool.false_le _
        · cases h3 : w.testBit qp.1
          · exact absurd (accM_of qp.1 p ws w hw h2 h3) hc
          · exact le_refl _
      have := bits_le h hlen p qp.1 hle
      rw [hyp, h1.2] at this
      exact absurd this (by decide)
    · left; simpa using hlen

def actL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, w => Nat.bit (w.testBit p) (actL ps w)

theorem actL_testBit : ∀ (pi : List ℕ) (w k : ℕ),
    (actL pi w).testBit k = (pi[k]?.map w.testBit).getD false
  | [], w, k => by simp [actL]
  | p :: ps, w, 0 => by simp [actL, Nat.testBit_bit_zero]
  | p :: ps, w, k + 1 => by simp [actL, Nat.testBit_bit_succ, actL_testBit ps w k]

theorem actL_and (pi : List ℕ) (a b : ℕ) : actL pi (a &&& b) = actL pi a &&& actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_and]

theorem actL_or (pi : List ℕ) (a b : ℕ) : actL pi (a ||| b) = actL pi a ||| actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_or]

theorem actL_xor (pi : List ℕ) (a b : ℕ) : actL pi (a ^^^ b) = actL pi a ^^^ actL pi b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, actL_testBit, actL_testBit, actL_testBit]
  cases pi[k]? <;> simp [Nat.testBit_xor]

theorem run_act {m y : ℕ} (pi : List ℕ) (hm : actL pi m = m) (hy : actL pi y = y) {t : ℕ}
    {ws : List ℕ} (h : NatRun m y t ws) : NatRun m y t (ws.map (actL pi)) := by
  have h2 := Run.map (actL pi) (inv' := (· ^^^ m)) (meet' := (· &&& ·)) (join' := (· ||| ·))
    (fun a => by simp only [actL_xor, hm]) (fun a b => actL_and pi a b) (fun a b => actL_or pi a b) h
  rwa [hy] at h2

def symOK (m y : ℕ) (G : List (List ℕ)) : Bool :=
  G.all fun pi => Nat.beq (actL pi m) m && Nat.beq (actL pi y) y

theorem symOK_mem {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) {pi : List ℕ}
    (hpi : pi ∈ G) : actL pi m = m ∧ actL pi y = y := by
  have := List.all_eq_true.1 hG pi hpi
  simp only [Bool.and_eq_true] at this
  exact ⟨Nat.eq_of_beq_eq_true this.1, Nat.eq_of_beq_eq_true this.2⟩

def hfind (G : List (List ℕ)) (T : BT) (t : ℕ) (h : List (ℕ × ℕ)) (tag : ℕ) (ys : List ℕ) : Bool :=
  match h.lookup tag with
  | some j =>
    match G[j]? with
    | some pi => T.mem (t :: isort (ys.map (actL pi)))
    | none => false
  | none => false

theorem hfind_false {m y : ℕ} {G : List (List ℕ)} (hG : symOK m y G = true) (T : BT) (t : ℕ)
    (ih : ∀ ws, NatRun m y t ws → T.mem (t :: isort ws) = false)
    (h : List (ℕ × ℕ)) (tag : ℕ) {ys : List ℕ} (hys : NatRun m y t ys) : hfind G T t h tag ys = false := by
  unfold hfind
  split
  · split
    · rename_i pi hpi
      have hmem : pi ∈ G := List.mem_of_getElem? hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hmem
      exact ih _ (run_act pi hm hy hys)
    · rfl
  · rfl

def stepOK (m y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) :
    List ℕ → List (ℕ × ℕ) → Bool
  | [], _ => false
  | 0 :: _, _ => false
  | (t + 1) :: es, h => !(next m (t + 2 - es.length) es
      (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys))

theorem closure_sound {m y : ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} (T : BT)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true) :
    ∀ t ws, NatRun m y t ws → T.mem (t :: isort ws) = false := by
  intro t
  induction t with
  | zero =>
    intro ws _
    cases hm : T.mem (0 :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp [stepOK] at hs
  | succ t ih =>
    intro ws hw
    cases hm : T.mem ((t + 1) :: isort ws)
    · rfl
    · obtain ⟨h, hs⟩ := hT _ hm
      simp only [stepOK, Bool.not_eq_true'] at hs
      have hperm : (isort ws).Perm ws := List.perm_insertionSort _ _
      have hr : NatRun m y (t + 1) (isort ws) := Run.perm hperm.symm hw
      have hn := next_complete hr t rfl (isort ws) (List.Perm.refl _)
        (fun tag ys => via y pD pM t ys && !T.mem (t :: isort ys) && !hfind G T t h tag ys)
        (fun tag ys hys => by simp [via_sound hp hys, ih ys hys, hfind_false hG T t ih h tag hys])
      rw [hn] at hs; cases hs

def rootOK (y : ℕ) (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap : ℕ) (zs : List ℕ) : Bool :=
  !via y pD pM cap zs || T.mem (cap :: isort zs) || G.any (fun pi => T.mem (cap :: isort (zs.map (actL pi))))

theorem cert_core {m y : ℕ} {xs : List ℕ} {pD pM : List (ℕ × ℕ)} {G : List (List ℕ)} {T : BT} {cap : ℕ}
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true)
    {s' : ℕ} (hs' : s' ≤ cap) {ws : List ℕ} (hsub : ws.Sublist xs) (hr : NatRun m y s' ws) : False := by
  have hmem := List.all_eq_true.1 hi _ (List.mem_sublists.2 hsub)
  revert hr hmem
  cases ws with
  | nil => intro hr _; exact run_nil hr
  | cons a r =>
    intro hr hmem
    have hcap : NatRun m y cap (a :: r) := extend_run hr hs'
    have hd := via_sound hp hcap
    have hc := closure_sound T hp hG hT cap (a :: r) hcap
    have hg : (G.any fun pi => T.mem (cap :: isort ((a :: r).map (actL pi)))) = false := by
      rw [List.any_eq_false]
      intro pi hpi
      obtain ⟨hm, hy⟩ := symOK_mem hG hpi
      rw [closure_sound T hp hG hT cap _ (run_act pi hm hy hcap)]
      simp
    unfold rootOK at hmem
    rw [hd, hc, hg] at hmem
    simp at hmem

theorem lb_cert {n : ℕ} (f : BFn n) (l : List ℕ) (m y : ℕ) (xs : List ℕ)
    (pD pM : List (ℕ × ℕ)) (G : List (List ℕ)) (T : BT) (cap lb : ℕ)
    (hlb : cap + 1 = lb)
    (hm : m = 2 ^ l.length - 1)
    (hy : encL f l = y)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map
      (fun a => encL a l) = xs)
    (hnc : ∃ a b : Fin n → Bool, f a ≠ f b)
    (hp : prsOK m y pD pM = true) (hG : symOK m y G = true)
    (hT : ∀ x, T.mem x = true → ∃ h, stepOK m y pD pM G T x h = true)
    (hi : xs.sublists.all (rootOK y pD pM G T cap) = true) :
    ∀ s, HasCircuitSize n f s → lb ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hr : NatRun m (encL f l) s' (ws.map fun a => encL a l) :=
    Run.map (fun a : BFn n => encL a l) (fun a => by rw [hm]; exact encL_inv a l)
      (fun a b => encL_and a b l) (fun a b => encL_or a b l) hrun
  rw [hy] at hr
  have hsub' : (ws.map fun a => encL a l).Sublist xs := by rw [← hxs]; exact hsub.map _
  exact cert_core hp hG hT hi (by omega) hsub' hr



def L_ : List ℕ := List.range 128

def M_ : ℕ := 0xffffffffffffffffffffffffffffffff

def Y_ : ℕ := 0xfffffffcfffffff0ffeeffecffa00000

def XS_ : List ℕ := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]

def PD_ : List (ℕ × ℕ) := [(8, 0x30300000f0f111113135fa000), (16, 0x30003000f001e0002004cffa0), (32, 0xc0011001c004effec), (4, 0x33000000ff0101012305a0000), (64, 4785143329849328), (2, 0x3c000000cc0154017c0480000), (1, 0x2800000088019801a80700000), (23, 0x30000060f00111e13225fd9ff), (24, 0x30000030f00110f13115fecff), (25, 0x30000018f0011079308dff67f), (27, 0x30000006f001101f3027ffd9f), (21, 0x30000180f00117813885f67fd), (22, 0x300000c0f00113c13445fb3fe), (26, 0x3000000cf001103d3041ffb3f), (37, 0xf18110013785f77ff), (38, 0xf0c1100133c5fbbff), (39, 0xf061100131e5fddff), (40, 0xf031100130f5feeff), (41, 0xf0191001307dff77f), (20, 0x30000300f0011f012105ecffa), (28, 0x30000003f001100e3014ffecf), (36, 0xf30110013f05eeffe), (42, 0xf00d10013039ffbbf), (43, 0xf0071001301bffddf), (18, 0x30000c00f0012c017405b3fe8), (29, 0x3000000170011006b00d7ff67), (35, 0xf60110012e05ddffd), (9, 0x30180000f0791089309dfd000), (11, 0x30060000f01f10233023ff400), (17, 0x30001800f0016801b80567fd0), (19, 0x30000600f0010e011205d9ff4), (10, 0x300c0000f03d10453049fe800), (34, 0xfc0110010c05bbffb), (7, 0x30600000f1e112213265f4000), (13, 0x30018000f0069009b00c7fd00), (15, 0x30006000f000f00310079ff40), (44, 0xf0021001300affeef), (46, 0xf001d00130063ffbb), (53, 0xf00111813005f87ff), (54, 0xf00110c13005fc3ff), (55, 0xf00110613005fe1ff), (56, 0xf00110313005ff0ff), (57, 0xf00110193005ff87f), (58, 0xf001100d3005ffc3f), (59, 0xf00110073005ffe1f), (68, 4785157020057599), (69, 4785156617404415), (70, 4785156416077823), (71, 4785156315414527), (72, 4785156265082879), (73, 4785156239917055), (6, 0x30c00000f3c1144134c5e8000), (12, 0x30030000f00e10103016ffa00), (14, 0x3000c000f002d00570013fe80), (30, 0x3000000030011002f001bffb3), (50, 0xf0011c013005c3ffb), (51, 0xf00116013005e1ffd), (52, 0xf00113013005f0ffe), (67, 4785157825363966), (5, 0x31800000f78118813985d0000), (31, 0x1000000090011000d007dffd9), (33, 0xe8011001480577ff6), (45, 0xf000900130027ff77), (47, 0xf001700130041ffdd), (60, 0xf00110023005fff0f), (62, 55345017428883013571), (66, 4785159435976700), (74, 4785156218945535), (75, 4785156212654079), (49, 0xf0010801300587ff7), (61, 0x70011000b005fff87), (76, 281556588429311), (48, 0xf001200130050ffee), (63, 18451529238514237409), (65, 4785154067267576), (77, 281556585807871), (78, 281556586594303), (79, 281556586987519), (80, 81610473471), (81, 81610571775), (82, 81610620927), (83, 81610645503), (84, 81610657791), (85, 81610663935), (86, 81610667007), (87, 81610668543), (88, 81610669311), (89, 81610669695), (90, 81610669887), (91, 81610669983), (92, 12891193295), (93, 12891193319), (94, 12891193331), (98, 6291455), (99, 6291455), (100, 6291455), (101, 6291455), (102, 6291455), (103, 6291455), (104, 6291455), (105, 6291455), (3, 0x36000000ee013201160540000), (95, 4301258745), (97, 6291454), (106, 2097151), (107, 2097151), (96, 6291452), (108, 1048575), (109, 524287), (110, 262143), (111, 131071), (112, 65535), (113, 32767), (114, 16383), (115, 8191), (116, 4095), (117, 2047), (118, 1023), (119, 511), (120, 255), (121, 127), (122, 63), (123, 31), (124, 15), (125, 7), (126, 3), (127, 1)]

def PM_ : List (ℕ × ℕ) := [(0, 0xfffffffcfffffff0ffeeffecffa00000), (1, 0xfffffffcfffffff0ffeeffecffa00000), (2, 0xfffffffcfffffff0ffeeffecffa00000), (3, 0xfffffffcfffffff0ffeeffecffa00000), (4, 0xfffffffcfffffff0ffeeffecffa00000), (5, 0xfffffffcfffffff0ffeeffecffa00000), (6, 0xfffffffcfffffff0ffeeffecffa00000), (7, 0xfffffffcfffffff0ffeeffecffa00000), (8, 0xfffffffcfffffff0ffeeffecffa00000), (9, 0xfffffffcfffffff0ffeeffecffa00000), (10, 0xfffffffcfffffff0ffeeffecffa00000), (11, 0xfffffffcfffffff0ffeeffecffa00000), (12, 0xfffffffcfffffff0ffeeffecffa00000), (13, 0xfffffffcfffffff0ffeeffecffa00000), (14, 0xfffffffcfffffff0ffeeffecffa00000), (15, 0xfffffffcfffffff0ffeeffecffa00000), (16, 0xfffffffcfffffff0ffeeffecffa00000), (17, 0xfffffffcfffffff0ffeeffecffa00000), (18, 0xfffffffcfffffff0ffeeffecffa00000), (19, 0xfffffffcfffffff0ffeeffecffa00000), (20, 0xfffffffcfffffff0ffeeffecffa00000), (22, 0xfffffffcfffffff0ffeeffecffa00000), (32, 0xfffffffcfffffff0ffeeffecffa00000), (33, 0xfffffffcfffffff0ffeeffecffa00000), (36, 0xfffffffcfffffff0ffeeffecffa00000), (48, 0xfffffffcfffffff0ffeeffecffa00000), (52, 0xfffffffcfffffff0ffeeffecffa00000), (64, 0xfffffffcfffffff0ffeeffecffa00000), (65, 0xfffffffcfffffff0ffeeffecffa00000), (66, 0xfffffffcfffffff0ffeeffecffa00000), (67, 0xfffffffcfffffff0ffeeffecffa00000), (96, 0xfffffffcfffffff0ffeeffecffa00000), (97, 0xfffffffcfffffff0ffeeffecffa00000)]

def w0 : ℕ := 0

def w1 : ℕ := 4294967295

def w2 : ℕ := 281470681808895

def w3 : ℕ := 47851476196393130

def w4 : ℕ := 71777214294589695

def w5 : ℕ := 1085102592571150095

def w6 : ℕ := 3689348814741910323

def w7 : ℕ := 6148914691236517205

def w8 : ℕ := 12297829382473034410

def w9 : ℕ := 14757395258967641292

def w10 : ℕ := 17361641481138401520

def w11 : ℕ := 18374966859414961920

def w12 : ℕ := 18422818335611355050

def w13 : ℕ := 18446462603027742720

def w14 : ℕ := 18446744069414584320

def w15 : ℕ := 18446744073709551615

def w16 : ℕ := 0xffff000000000000ffff

def w17 : ℕ := 0xff00ff0000000000ff00ff

def w18 : ℕ := 0xf0f0f0f000000000f0f0f0f

def w19 : ℕ := 0x333333330000000033333333

def w20 : ℕ := 0x555555550000000055555555

def w21 : ℕ := 0xaaaaaaaa00000000aaaaaaaa

def w22 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaa

def w23 : ℕ := 0xcccccccc00000000cccccccc

def w24 : ℕ := 0xf0f0f0f000000000f0f0f0f0

def w25 : ℕ := 0xff00ff0000000000ff00ff00

def w26 : ℕ := 0xffff000000000000ffff0000

def w27 : ℕ := 0xffffffff0000000000000000

def w28 : ℕ := 0xffffffff00000000ffffffff

def w29 : ℕ := 0xffffffffffffffffffffffff

def w30 : ℕ := 0xff000000ff000000ff000000ff

def w31 : ℕ := 0xf0f00000f0f00000f0f00000f0f

def w32 : ℕ := 0x3333000033330000333300003333

def w33 : ℕ := 0x5555000055550000555500005555

def w34 : ℕ := 0xaaaa0000aaaa0000aaaa0000aaaa

def w35 : ℕ := 0xaaaa0000aaaaaaaaaaaaaaaaaaaa

def w36 : ℕ := 0xcccc0000cccc0000cccc0000cccc

def w37 : ℕ := 0xcccc0000cccccccccccccccccccc

def w38 : ℕ := 0xf0f00000f0f00000f0f00000f0f0

def w39 : ℕ := 0xf0f00000f0f0f0f0f0f0f0f0f0f0

def w40 : ℕ := 0xf0f0f0f0f0f00000f0f0f0f0f0f0

def w41 : ℕ := 0xff000000ff000000ff000000ff00

def w42 : ℕ := 0xff000000ff00ff00ff00ff00ff00

def w43 : ℕ := 0xffff000000000000ffff00000000

def w44 : ℕ := 0xffff00000000ffffffff00000000

def w45 : ℕ := 0xffff0000ffff0000000000000000

def w46 : ℕ := 0xffff0000ffff0000ffff0000ffff

def w47 : ℕ := 0xffff0000ffffffffffffffffffff

def w48 : ℕ := 0xffffffffffff0000ffffffffffff

def w49 : ℕ := 0xf000f000f000f000f000f000f000f

def w50 : ℕ := 0x22002200aa00aa0022002200aa00aa

def w51 : ℕ := 0x30003000f000f00030003000f000f0

def w52 : ℕ := 0x330033003300330033003300330033

def w53 : ℕ := 0x33003300ff00ff0033003300ff00ff

def w54 : ℕ := 0x550055005500550055005500550055

def w55 : ℕ := 0xaa00aa00aa00aa00aa00aa00aa00aa

def w56 : ℕ := 0xaa00aa00aa00aaaaaaaaaaaaaaaaaa

def w57 : ℕ := 0xaa00aaaaaaaaaa00aa00aaaaaaaaaa

def w58 : ℕ := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa

def w59 : ℕ := 0xcc00cc0000000000cc00cc00000000

def w60 : ℕ := 0xcc00cc00cc00cc00cc00cc00cc00cc

def w61 : ℕ := 0xcc00cc00cc00cccccccccccccccccc

def w62 : ℕ := 0xcc00cccccccccc00cc00cccccccccc

def w63 : ℕ := 0xcccccc00cccccc00cccccc00cccccc

def w64 : ℕ := 0xf000f000f000f000f000f000f000f0

def w65 : ℕ := 0xf000f000f000f0f0f0f0f0f0f0f0f0

def w66 : ℕ := 0xf000f0f0f0f0f000f000f0f0f0f0f0

def w67 : ℕ := 0xf0f0f000f0f0f000f0f0f000f0f0f0

def w68 : ℕ := 0xff000000ff000000ff000000ff0000

def w69 : ℕ := 0xff000000ff0000ffff0000ffff0000

def w70 : ℕ := 0xff0000ffff000000ff0000ffff0000

def w71 : ℕ := 0xff00ff0000000000ff00ff00000000

def w72 : ℕ := 0xff00ff00000000ffffffff00000000

def w73 : ℕ := 0xff00ff00ff00ff0000000000000000

def w74 : ℕ := 0xff00ff00ff00ff00aa00aa00aa00aa

def w75 : ℕ := 0xff00ff00ff00ff00ff00ff00ff00ff

def w76 : ℕ := 0xff00ff00ff00ffffffffffffffffff

def w77 : ℕ := 0xff00ffffffffff0000000000000000

def w78 : ℕ := 0xff00ffffffffff00ff00ffffffffff

def w79 : ℕ := 0xffffff0000000000ffffff00000000

def w80 : ℕ := 0xffffff00ffffff0000000000000000

def w81 : ℕ := 0xffffff00ffffff00ffffff00ffffff

def w82 : ℕ := 0x3030303030303030303030303030303

def w83 : ℕ := 0x5050505050505050505050505050505

def w84 : ℕ := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a

def w85 : ℕ := 0xa0a0a0a0a0a0a0aaaaaaaaaaaaaaaaa

def w86 : ℕ := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa

def w87 : ℕ := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c

def w88 : ℕ := 0xc0c0c0c0c0c0c0ccccccccccccccccc

def w89 : ℕ := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc

def w90 : ℕ := 0xf000f000f000f000f000f000f000f00

def w91 : ℕ := 0xf000f000f000f00ff00ff00ff00ff00

def w92 : ℕ := 0xf0f00000f0f00000f0f00000f0f0000

def w93 : ℕ := 0xf0f00000f0f0000ffff0000ffff0000

def w94 : ℕ := 0xf0f0000ffff00000f0f0000ffff0000

def w95 : ℕ := 0xf0f0f0f000000000f0f0f0f00000000

def w96 : ℕ := 0xf0f0f0f00000000ffffffff00000000

def w97 : ℕ := 0xf0f0f0f0f0f0f0f0000000000000000

def w98 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f

def w99 : ℕ := 0xf0f0f0f0f0f0f0fffffffffffffffff

def w100 : ℕ := 0xf0f0f0fffffffff0f0f0f0fffffffff

def w101 : ℕ := 0xf0fffff0f0fffff0f0fffff0f0fffff

def w102 : ℕ := 0xfff0fff0fff0fff0fff0fff0fff0fff

def w103 : ℕ := 0x11111111111111111111111111111111

def w104 : ℕ := 0x22222222222222222222222222222222

def w105 : ℕ := 0x2222222222222222aaaaaaaaaaaaaaaa

def w106 : ℕ := 0x22222222aaaaaaaa22222222aaaaaaaa

def w107 : ℕ := 0x22aa22aa22aa22aa22aa22aa22aa22aa

def w108 : ℕ := 0x30303030303030303030303030303030

def w109 : ℕ := 0x30303030f0f0f0f030303030f0f0f0f0

def w110 : ℕ := 0x30f030f030f030f030f030f030f030f0

def w111 : ℕ := 0x33003300330033003300330033003300

def w112 : ℕ := 0x33003300ff00ff0033003300ff00ff00

def w113 : ℕ := 0x33330000333300003333000033330000

def w114 : ℕ := 0x33330000ffff000033330000ffff0000

def w115 : ℕ := 0x33333333000000003333333300000000

def w116 : ℕ := 0x33333333333333330000000000000000

def w117 : ℕ := 0x33333333333333333333333333333333

def w118 : ℕ := 0x3333333333333333ffffffffffffffff

def w119 : ℕ := 0x33333333ffffffff0000000000000000

def w120 : ℕ := 0x33333333ffffffff33333333ffffffff

def w121 : ℕ := 0x3333ffff3333ffff3333ffff3333ffff

def w122 : ℕ := 0x33ff33ff33ff33ff33ff33ff33ff33ff

def w123 : ℕ := 0x3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f

def w124 : ℕ := 0x44444444444444444444444444444444

def w125 : ℕ := 0x4444cccc4444cccc4444cccc4444cccc

def w126 : ℕ := 0x44cc44cc44cc44cc44cc44cc44cc44cc

def w127 : ℕ := 0x4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c

def w128 : ℕ := 0x50505050505050505050505050505050

def w129 : ℕ := 0x50f050f050f050f050f050f050f050f0

def w130 : ℕ := 0x55005500550055005500550055005500

def w131 : ℕ := 0x55550000555500005555000055550000

def w132 : ℕ := 0x55555555000000005555555500000000

def w133 : ℕ := 0x55555555555555550000000000000000

def w134 : ℕ := 0x55555555555555555555555555555555

def w135 : ℕ := 0x5555555555555555ffffffffffffffff

def w136 : ℕ := 0x55555555ffffffff0000000000000000

def w137 : ℕ := 0x55555555ffffffff55555555ffffffff

def w138 : ℕ := 0x5555ffff5555ffff5555ffff5555ffff

def w139 : ℕ := 0x55ff55ff55ff55ff55ff55ff55ff55ff

def w140 : ℕ := 0x5f005f005f005f005f005f005f005f00

def w141 : ℕ := 0x5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f

def w142 : ℕ := 0x77777777777777777777777777777777

def w143 : ℕ := 0x80808080808080808080808080808080

def w144 : ℕ := 0x88008800880088008800880088008800

def w145 : ℕ := 0x88880000888800008888000088880000

def w146 : ℕ := 0x88888888000000008888888800000000

def w147 : ℕ := 0x88888888888888880000000000000000

def w148 : ℕ := 0x88888888888888888888888888888888

def w149 : ℕ := 0x8888888888888888aaaaaaaaaaaaaaaa

def w150 : ℕ := 0x88aa88aa88aa88aa88aa88aa88aa88aa

def w151 : ℕ := 0x88cc88cc88cc88cc88cc88cc88cc88cc

def w152 : ℕ := 0xa000a000a000a000a000a000a000a000

def w153 : ℕ := 0xa0a00000a0a00000a0a00000a0a00000

def w154 : ℕ := 0xa0a0a0a000000000a0a0a0a000000000

def w155 : ℕ := 0xa0a0a0a0a0a0a0a00000000000000000

def w156 : ℕ := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0

def w157 : ℕ := 0xa0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaa

def w158 : ℕ := 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0

def w159 : ℕ := 0xa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa

def w160 : ℕ := 0xa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0

def w161 : ℕ := 0xa2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2

def w162 : ℕ := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8

def w163 : ℕ := 0xaa000000aa000000aa000000aa000000

def w164 : ℕ := 0xaa00aa0000000000aa00aa0000000000

def w165 : ℕ := 0xaa00aa00aa00aa000000000000000000

def w166 : ℕ := 0xaa00aa00aa00aa00aa00aa00aa00aa00

def w167 : ℕ := 0xaa00aa00aa00aa00aaaaaaaaaaaaaaaa

def w168 : ℕ := 0xaa88aa88aa00aa00aa88aa88aa00aa00

def w169 : ℕ := 0xaa88aa88aa88aa88aa88aa88aa88aa88

def w170 : ℕ := 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0

def w171 : ℕ := 0xaaaa000000000000aaaa000000000000

def w172 : ℕ := 0xaaaa0000aaaa00000000000000000000

def w173 : ℕ := 0xaaaa0000aaaa0000aaaa0000aaaa0000

def w174 : ℕ := 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaa

def w175 : ℕ := 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aa

def w176 : ℕ := 0xaaaa2222aaaa2222aaaa2222aaaa2222

def w177 : ℕ := 0xaaaa8888aaaa8888aaaa8888aaaa8888

def w178 : ℕ := 0xaaaaa0a0a0a0a0a0aaaaa0a0a0a0a0a0

def w179 : ℕ := 0xaaaaa0a0aaaa0000aaaaa0a0aaaa0000

def w180 : ℕ := 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0

def w181 : ℕ := 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8

def w182 : ℕ := 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00

def w183 : ℕ := 0xaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0

def w184 : ℕ := 0xaaaaaaaa000000000000000000000000

def w185 : ℕ := 0xaaaaaaaa00000000aaaaaaaa00000000

def w186 : ℕ := 0xaaaaaaaa00000000aaaaaaaaaaaaaaaa

def w187 : ℕ := 0xaaaaaaaa00aa00aaaaaaaaaa00aa00aa

def w188 : ℕ := 0xaaaaaaaa88888888aaaaaaaa88888888

def w189 : ℕ := 0xaaaaaaaaa0a00000aaaaaaaaa0a00000

def w190 : ℕ := 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0

def w191 : ℕ := 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8

def w192 : ℕ := 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00

def w193 : ℕ := 0xaaaaaaaaaaa0aaa0aaaaaaaaaaa0aaa0

def w194 : ℕ := 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000

def w195 : ℕ := 0xaaaaaaaaaaaa8888aaaaaaaaaaaa8888

def w196 : ℕ := 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0

def w197 : ℕ := 0xaaaaaaaaaaaaaa00aaaaaaaaaaaaaa00

def w198 : ℕ := 0xaaaaaaaaaaaaaaaa0000000000000000

def w199 : ℕ := 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aa

def w200 : ℕ := 0xaaaaaaaaaaaaaaaa8888888888888888

def w201 : ℕ := 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0

def w202 : ℕ := 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00

def w203 : ℕ := 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000

def w204 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0

def w205 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000

def w206 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0

def w207 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000

def w208 : ℕ := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa

def w209 : ℕ := 0xaaaaaaaaaaaaaaaaffaaffaaffaaffaa

def w210 : ℕ := 0xaaaaaaaaaaaaaaaaffffffffffffffff

def w211 : ℕ := 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffff

def w212 : ℕ := 0xaaaaaaaaafafafafaaaaaaaaafafafaf

def w213 : ℕ := 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa

def w214 : ℕ := 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaa

def w215 : ℕ := 0xaaaaaaaaffffffffaaaaaaaaffffffff

def w216 : ℕ := 0xaaaaafafaaaaafafaaaaafafaaaaafaf

def w217 : ℕ := 0xaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee

def w218 : ℕ := 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaa

def w219 : ℕ := 0xaaaaffffaaaaffffaaaaaaaaaaaaaaaa

def w220 : ℕ := 0xaaaaffffaaaaffffaaaaffffaaaaffff

def w221 : ℕ := 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaa

def w222 : ℕ := 0xaaffaaffaaffaaffaaffaaffaaffaaff

def w223 : ℕ := 0xaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae

def w224 : ℕ := 0xafaaafaaafaaafaaafaaafaaafaaafaa

def w225 : ℕ := 0xafafafafafafafafaaaaaaaaaaaaaaaa

def w226 : ℕ := 0xafafafafafafafafafafafafafafafaf

def w227 : ℕ := 0xbbaabbaabbaabbaabbaabbaabbaabbaa

def w228 : ℕ := 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa

def w229 : ℕ := 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb

def w230 : ℕ := 0xc000c000c000c000c000c000c000c000

def w231 : ℕ := 0xc0c00000c0c00000c0c00000c0c00000

def w232 : ℕ := 0xc0c0c0c000000000c0c0c0c000000000

def w233 : ℕ := 0xc0c0c0c0c0c0c0c00000000000000000

def w234 : ℕ := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0

def w235 : ℕ := 0xc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cc

def w236 : ℕ := 0xc0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0

def w237 : ℕ := 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8

def w238 : ℕ := 0xcc000000cc000000cc000000cc000000

def w239 : ℕ := 0xcc00cc0000000000cc00cc0000000000

def w240 : ℕ := 0xcc00cc00cc00cc000000000000000000

def w241 : ℕ := 0xcc00cc00cc00cc00cc00cc00cc00cc00

def w242 : ℕ := 0xcc88cc88cc88cc88cc88cc88cc88cc88

def w243 : ℕ := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0

def w244 : ℕ := 0xcccc000000000000cccc000000000000

def w245 : ℕ := 0xcccc0000cccc00000000000000000000

def w246 : ℕ := 0xcccc0000cccc0000cccc0000cccc0000

def w247 : ℕ := 0xcccc00cccccc00cccccc00cccccc00cc

def w248 : ℕ := 0xcccc8888cccc8888cccc8888cccc8888

def w249 : ℕ := 0xccccc0c0ccccc0c0ccccc0c0ccccc0c0

def w250 : ℕ := 0xcccccc00cccccc00cccccc00cccccc00

def w251 : ℕ := 0xcccccccc000000000000000000000000

def w252 : ℕ := 0xcccccccc00000000cccccccc00000000

def w253 : ℕ := 0xcccccccc00000000cccccccccccccccc

def w254 : ℕ := 0xcccccccc00000000ffffffff00000000

def w255 : ℕ := 0xcccccccc0000cccccccccccc0000cccc

def w256 : ℕ := 0xcccccccc00cc00cccccccccc00cc00cc

def w257 : ℕ := 0xcccccccc0c0c0c0ccccccccc0c0c0c0c

def w258 : ℕ := 0xcccccccc44444444cccccccc44444444

def w259 : ℕ := 0xcccccccc80808080cccccccc80808080

def w260 : ℕ := 0xcccccccc88008800cccccccc88008800

def w261 : ℕ := 0xcccccccc88880000cccccccc88880000

def w262 : ℕ := 0xcccccccc88888888cccccccc00000000

def w263 : ℕ := 0xcccccccc88888888cccccccc88888888

def w264 : ℕ := 0xccccccccc000c000ccccccccc000c000

def w265 : ℕ := 0xccccccccc0c00000ccccccccc0c00000

def w266 : ℕ := 0xccccccccc0c0c0c0cccccccc00000000

def w267 : ℕ := 0xccccccccc0c0c0c0ccccccccc0c0c0c0

def w268 : ℕ := 0xccccccccc8c8c8c8ccccccccc8c8c8c8

def w269 : ℕ := 0xcccccccccc000000cccccccccc000000

def w270 : ℕ := 0xcccccccccc00cc00cccccccc00000000

def w271 : ℕ := 0xcccccccccc00cc00cccccccccc00cc00

def w272 : ℕ := 0xcccccccccc88cc88cccccccccc88cc88

def w273 : ℕ := 0xccccccccccc0ccc0ccccccccccc0ccc0

def w274 : ℕ := 0xcccccccccccc0000cccccccc00000000

def w275 : ℕ := 0xcccccccccccc0000cccccccccccc0000

def w276 : ℕ := 0xcccccccccccc8888cccccccccccc8888

def w277 : ℕ := 0xccccccccccccc0c0ccccccccccccc0c0

def w278 : ℕ := 0xcccccccccccccc00cccccccccccccc00

def w279 : ℕ := 0xcccccccccccccccc0000000000000000

def w280 : ℕ := 0xcccccccccccccccc00cc00cc00cc00cc

def w281 : ℕ := 0xcccccccccccccccc8888888888888888

def w282 : ℕ := 0xccccccccccccccccc0c0c0c0c0c0c0c0

def w283 : ℕ := 0xcccccccccccccccccc00cc00cc00cc00

def w284 : ℕ := 0xcccccccccccccccccccc0000cccc0000

def w285 : ℕ := 0xcccccccccccccccccccccccc00000000

def w286 : ℕ := 0xcccccccccccccccccccccccc88888888

def w287 : ℕ := 0xccccccccccccccccccccccccc0c0c0c0

def w288 : ℕ := 0xcccccccccccccccccccccccccc00cc00

def w289 : ℕ := 0xcccccccccccccccccccccccccccc0000

def w290 : ℕ := 0xcccccccccccccccccccccccccccccccc

def w291 : ℕ := 0xccccccccccccccccccccccccffffffff

def w292 : ℕ := 0xccccccccccccccccffccffccffccffcc

def w293 : ℕ := 0xccccccccccccccccffffffffffffffff

def w294 : ℕ := 0xccccccccccccffffccccccccccccffff

def w295 : ℕ := 0xccccccccccffccffccccccccccffccff

def w296 : ℕ := 0xcccccccccfcfcfcfcccccccccfcfcfcf

def w297 : ℕ := 0xccccccccddddddddccccccccdddddddd

def w298 : ℕ := 0xcccccccceeeeeeeecccccccceeeeeeee

def w299 : ℕ := 0xccccccccfcfcfcfcccccccccfcfcfcfc

def w300 : ℕ := 0xccccccccffccffccccccccccffccffcc

def w301 : ℕ := 0xccccccccffffccccccccccccffffcccc

def w302 : ℕ := 0xccccccccffffffffcccccccccccccccc

def w303 : ℕ := 0xccccccccffffffffccccccccffffffff

def w304 : ℕ := 0xccccffccccccffccccccffccccccffcc

def w305 : ℕ := 0xccccffffccccffffccccffffccccffff

def w306 : ℕ := 0xccffccffccffccffccffccffccffccff

def w307 : ℕ := 0xcfcccfcccfcccfcccfcccfcccfcccfcc

def w308 : ℕ := 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf

def w309 : ℕ := 0xddccddccddccddccddccddccddccddcc

def w310 : ℕ := 0xdddddddddddddddddddddddddddddddd

def w311 : ℕ := 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0

def w312 : ℕ := 0xeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaa

def w313 : ℕ := 0xeaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaa

def w314 : ℕ := 0xeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaa

def w315 : ℕ := 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaea

def w316 : ℕ := 0xeccceccceccceccceccceccceccceccc

def w317 : ℕ := 0xececccccececccccececccccececcccc

def w318 : ℕ := 0xecececec00000000ecececec00000000

def w319 : ℕ := 0xececececa0a0a0a0ececececa0a0a0a0

def w320 : ℕ := 0xececececccccccccececececcccccccc

def w321 : ℕ := 0xececececececececcccccccccccccccc

def w322 : ℕ := 0xecececececececececececececececec

def w323 : ℕ := 0xee00ee00ee00ee00ee00ee00ee00ee00

def w324 : ℕ := 0xeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaa

def w325 : ℕ := 0xeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaa

def w326 : ℕ := 0xeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa

def w327 : ℕ := 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa

def w328 : ℕ := 0xeecccccceecccccceecccccceecccccc

def w329 : ℕ := 0xeecceecc00000000eecceecc00000000

def w330 : ℕ := 0xeecceeccaa00aa00eecceeccaa00aa00

def w331 : ℕ := 0xeecceecccccccccceecceecccccccccc

def w332 : ℕ := 0xeecceecceecceecccccccccccccccccc

def w333 : ℕ := 0xeecceecceecceecceecceecceecceecc

def w334 : ℕ := 0xeeeceeeceeeceeeceeeceeeceeeceeec

def w335 : ℕ := 0xeeee0000eeee0000eeee0000eeee0000

def w336 : ℕ := 0xeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaa

def w337 : ℕ := 0xeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa

def w338 : ℕ := 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa

def w339 : ℕ := 0xeeeecccc00000000eeeecccc00000000

def w340 : ℕ := 0xeeeeccccaaaa0000eeeeccccaaaa0000

def w341 : ℕ := 0xeeeecccccccccccceeeecccccccccccc

def w342 : ℕ := 0xeeeecccceeeecccccccccccccccccccc

def w343 : ℕ := 0xeeeecccceeeecccceeeecccceeeecccc

def w344 : ℕ := 0xeeeeececaaaaa0a0eeeeececaaaaa0a0

def w345 : ℕ := 0xeeeeececeeeeececeeeeececeeeeecec

def w346 : ℕ := 0xeeeeeecceeeeeecceeeeeecceeeeeecc

def w347 : ℕ := 0xeeeeeeee00000000eeeeeeee00000000

def w348 : ℕ := 0xeeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa

def w349 : ℕ := 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa

def w350 : ℕ := 0xeeeeeeeecccccccceeeeeeeecccccccc

def w351 : ℕ := 0xeeeeeeeeeeaaeeaaeeeeeeeeeeaaeeaa

def w352 : ℕ := 0xeeeeeeeeeeeeeeee0000000000000000

def w353 : ℕ := 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa

def w354 : ℕ := 0xeeeeeeeeeeeeeeeecccccccccccccccc

def w355 : ℕ := 0xeeeeeeeeeeeeeeeeeeaaeeaaeeaaeeaa

def w356 : ℕ := 0xeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaa

def w357 : ℕ := 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee

def w358 : ℕ := 0xf0000000f0000000f0000000f0000000

def w359 : ℕ := 0xf000f00000000000f000f00000000000

def w360 : ℕ := 0xf000f000f000f0000000000000000000

def w361 : ℕ := 0xf000f000f000f000f000f000f000f000

def w362 : ℕ := 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0

def w363 : ℕ := 0xf0c0f0c0f000f000f0c0f0c0f000f000

def w364 : ℕ := 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0

def w365 : ℕ := 0xf0f0000000000000f0f0000000000000

def w366 : ℕ := 0xf0f00000f0f000000000000000000000

def w367 : ℕ := 0xf0f00000f0f00000f0f00000f0f00000

def w368 : ℕ := 0xf0f000f0f0f000f0f0f000f0f0f000f0

def w369 : ℕ := 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0

def w370 : ℕ := 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0

def w371 : ℕ := 0xf0f0f000f0f0f000f0f0f000f0f0f000

def w372 : ℕ := 0xf0f0f0f0000000000000000000000000

def w373 : ℕ := 0xf0f0f0f000000000f0f0f0f000000000

def w374 : ℕ := 0xf0f0f0f000f000f0f0f0f0f000f000f0

def w375 : ℕ := 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0

def w376 : ℕ := 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0

def w377 : ℕ := 0xf0f0f0f0f000f000f0f0f0f0f000f000

def w378 : ℕ := 0xf0f0f0f0f0f00000f0f0f0f0f0f00000

def w379 : ℕ := 0xf0f0f0f0f0f0f0f00000000000000000

def w380 : ℕ := 0xf0f0f0f0f0f0f0f000f000f000f000f0

def w381 : ℕ := 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0

def w382 : ℕ := 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0

def w383 : ℕ := 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0

def w384 : ℕ := 0xf0f0f0f0f0f0f0f0f000f000f000f000

def w385 : ℕ := 0xf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0

def w386 : ℕ := 0xf0f0f0f0f0f0f0f0f0f00000f0f00000

def w387 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0

def w388 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f000000000

def w389 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0

def w390 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f00000

def w391 : ℕ := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0

def w392 : ℕ := 0xf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5

def w393 : ℕ := 0xf0f0f0f0f0f0f0f0fff0fff0fff0fff0

def w394 : ℕ := 0xf0f0f0f0f0f0f0f0ffffffffffffffff

def w395 : ℕ := 0xf0f0f0f0fff0fff0f0f0f0f0fff0fff0

def w396 : ℕ := 0xf0f0f0f0fffffffff0f0f0f0ffffffff

def w397 : ℕ := 0xf0f0fff0f0f0fff0f0f0fff0f0f0fff0

def w398 : ℕ := 0xf0f0fffff0f0fffff0f0fffff0f0ffff

def w399 : ℕ := 0xf0fff0fff0fff0fff0fff0fff0fff0ff

def w400 : ℕ := 0xf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0

def w401 : ℕ := 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3

def w402 : ℕ := 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0

def w403 : ℕ := 0xf5f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0

def w404 : ℕ := 0xf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5

def w405 : ℕ := 0xf8f0f8f0f8f0f8f0f8f0f8f0f8f0f8f0

def w406 : ℕ := 0xf8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0

def w407 : ℕ := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8

def w408 : ℕ := 0xfa00fa00fa00fa00fa00fa00fa00fa00

def w409 : ℕ := 0xfaaaaaaafaaaaaaafaaaaaaafaaaaaaa

def w410 : ℕ := 0xfaaafaaaaaaaaaaafaaafaaaaaaaaaaa

def w411 : ℕ := 0xfaaafaaafaaafaaaaaaaaaaaaaaaaaaa

def w412 : ℕ := 0xfaaafaaafaaafaaafaaafaaafaaafaaa

def w413 : ℕ := 0xfaeafaeafaaafaaafaeafaeafaaafaaa

def w414 : ℕ := 0xfaf0f0f0faf0f0f0faf0f0f0faf0f0f0

def w415 : ℕ := 0xfaf0faf0f0f0f0f0faf0faf0f0f0f0f0

def w416 : ℕ := 0xfaf0faf0faf0faf0f0f0f0f0f0f0f0f0

def w417 : ℕ := 0xfaf0faf0faf0faf0faf0faf0faf0faf0

def w418 : ℕ := 0xfaf8faf8faf0faf0faf8faf8faf0faf0

def w419 : ℕ := 0xfafa0000fafa0000fafa0000fafa0000

def w420 : ℕ := 0xfafaaaaafafaaaaaaaaaaaaaaaaaaaaa

def w421 : ℕ := 0xfafaaaaafafaaaaafafaaaaafafaaaaa

def w422 : ℕ := 0xfafaf0f0f0f0f0f0fafaf0f0f0f0f0f0

def w423 : ℕ := 0xfafaf0f0fafaf0f0f0f0f0f0f0f0f0f0

def w424 : ℕ := 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0

def w425 : ℕ := 0xfafafafa00000000fafafafa00000000

def w426 : ℕ := 0xfafafafaaaaaaaaaaaaaaaaaaaaaaaaa

def w427 : ℕ := 0xfafafafaaaaaaaaafafafafaaaaaaaaa

def w428 : ℕ := 0xfafafafaf0f0f0f0fafafafaf0f0f0f0

def w429 : ℕ := 0xfafafafafafafafa0000000000000000

def w430 : ℕ := 0xfafafafafafafafaaaaaaaaaaaaaaaaa

def w431 : ℕ := 0xfafafafafafafafaf0f0f0f0f0f0f0f0

def w432 : ℕ := 0xfafafafafafafafafaaafaaafaaafaaa

def w433 : ℕ := 0xfafafafafafafafafafafafafafafafa

def w434 : ℕ := 0xfc00fc00fc00fc00fc00fc00fc00fc00

def w435 : ℕ := 0xfcccccccfcccccccfcccccccfccccccc

def w436 : ℕ := 0xfcccfccc00000000fcccfccc00000000

def w437 : ℕ := 0xfcccfcccccccccccfcccfccccccccccc

def w438 : ℕ := 0xfcccfcccf000f000fcccfcccf000f000

def w439 : ℕ := 0xfcccfcccfcccfccccccccccccccccccc

def w440 : ℕ := 0xfcccfcccfcccfcccfcccfcccfcccfccc

def w441 : ℕ := 0xfcecfcecfcecfcecfcecfcecfcecfcec

def w442 : ℕ := 0xfcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0

def w443 : ℕ := 0xfcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0

def w444 : ℕ := 0xfcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0

def w445 : ℕ := 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0

def w446 : ℕ := 0xfcfc0000fcfc0000fcfc0000fcfc0000

def w447 : ℕ := 0xfcfcccccfcfccccccccccccccccccccc

def w448 : ℕ := 0xfcfcccccfcfcccccfcfcccccfcfccccc

def w449 : ℕ := 0xfcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0

def w450 : ℕ := 0xfcfcf0f0fcfcf0f0f0f0f0f0f0f0f0f0

def w451 : ℕ := 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0

def w452 : ℕ := 0xfcfcfcfc00000000cccccccc00000000

def w453 : ℕ := 0xfcfcfcfc00000000fcfcfcfc00000000

def w454 : ℕ := 0xfcfcfcfccccccccccccccccccccccccc

def w455 : ℕ := 0xfcfcfcfcccccccccfcfcfcfccccccccc

def w456 : ℕ := 0xfcfcfcfcf0f0f0f0cccccccc00000000

def w457 : ℕ := 0xfcfcfcfcf0f0f0f0ececececa0a0a0a0

def w458 : ℕ := 0xfcfcfcfcf0f0f0f0f0f0f0f0f0f0f0f0

def w459 : ℕ := 0xfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0

def w460 : ℕ := 0xfcfcfcfcfcf0fcf0fcfcfcfcfcf0fcf0

def w461 : ℕ := 0xfcfcfcfcfcfcfcfc0000000000000000

def w462 : ℕ := 0xfcfcfcfcfcfcfcfccccccccccccccccc

def w463 : ℕ := 0xfcfcfcfcfcfcfcfcecececececececec

def w464 : ℕ := 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0

def w465 : ℕ := 0xfcfcfcfcfcfcfcfcfcccfcccfcccfccc

def w466 : ℕ := 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc

def w467 : ℕ := 0xfeaafeaafeaafeaafeaafeaafeaafeaa

def w468 : ℕ := 0xfeccfeccfeccfeccfeccfeccfeccfecc

def w469 : ℕ := 0xfef0fef0fef0fef0fef0fef0fef0fef0

def w470 : ℕ := 0xfefefefefefefefeaaaaaaaaaaaaaaaa

def w471 : ℕ := 0xfefefefefefefefefefefefefefefefe

def w472 : ℕ := 0xff00000000000000ff00000000000000

def w473 : ℕ := 0xff000000ff0000000000000000000000

def w474 : ℕ := 0xff000000ff000000ff000000ff000000

def w475 : ℕ := 0xff00aa00ff00aa00ff00aa00ff00aa00

def w476 : ℕ := 0xff00cc00ff00cc00ff00cc00ff00cc00

def w477 : ℕ := 0xff00f000ff00f000ff00f000ff00f000

def w478 : ℕ := 0xff00ff00000000000000000000000000

def w479 : ℕ := 0xff00ff0000000000ff00ff0000000000

def w480 : ℕ := 0xff00ff00aa00aa00ff00ff00aa00aa00

def w481 : ℕ := 0xff00ff00cc00cc00ff00ff00cc00cc00

def w482 : ℕ := 0xff00ff00f000f000ff00ff00f000f000

def w483 : ℕ := 0xff00ff00ff000000ff00ff00ff000000

def w484 : ℕ := 0xff00ff00ff00ff000000000000000000

def w485 : ℕ := 0xff00ff00ff00ff00aa00aa00aa00aa00

def w486 : ℕ := 0xff00ff00ff00ff00cc00cc00cc00cc00

def w487 : ℕ := 0xff00ff00ff00ff00f000f000f000f000

def w488 : ℕ := 0xff00ff00ff00ff00ff000000ff000000

def w489 : ℕ := 0xff00ff00ff00ff00ff00ff0000000000

def w490 : ℕ := 0xff00ff00ff00ff00ff00ff00ff000000

def w491 : ℕ := 0xff00ff00ff00ff00ff00ff00ff00ff00

def w492 : ℕ := 0xff00ff00ff00ff00ffaaffaaffaaffaa

def w493 : ℕ := 0xff00ff00ff00ff00ffffffffffffffff

def w494 : ℕ := 0xff00ff00ffffffffff00ff00ffffffff

def w495 : ℕ := 0xff00ffffff00ffffff00ffffff00ffff

def w496 : ℕ := 0xff0fff0fff0fff0fff0fff0fff0fff0f

def w497 : ℕ := 0xff33ff33ff33ff33ff33ff33ff33ff33

def w498 : ℕ := 0xff55ff55ff55ff55ff55ff55ff55ff55

def w499 : ℕ := 0xff80ff80ff80ff80ff80ff80ff80ff80

def w500 : ℕ := 0xff88ff88ff00ff00ff88ff88ff00ff00

def w501 : ℕ := 0xff88ff88ff88ff88ff88ff88ff88ff88

def w502 : ℕ := 0xffa0ff00ffa0ff00ffa0ff00ffa0ff00

def w503 : ℕ := 0xffa0ffa0ff00ff00ffa0ffa0ff00ff00

def w504 : ℕ := 0xffa0ffa0ffa0ffa0ff00ff00ff00ff00

def w505 : ℕ := 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0

def w506 : ℕ := 0xffaa0000ffaa0000ffaa0000ffaa0000

def w507 : ℕ := 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa

def w508 : ℕ := 0xffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa

def w509 : ℕ := 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaa

def w510 : ℕ := 0xffaaeeaaffaaeeaaffaaeeaaffaaeeaa

def w511 : ℕ := 0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0

def w512 : ℕ := 0xffaafaaaffaafaaaffaafaaaffaafaaa

def w513 : ℕ := 0xffaaff00ff00ff00ffaaff00ff00ff00

def w514 : ℕ := 0xffaaff00ffaaff00ff00ff00ff00ff00

def w515 : ℕ := 0xffaaff00ffaaff00ffaaff00ffaaff00

def w516 : ℕ := 0xffaaffa0ffa0ffa0ffaaffa0ffa0ffa0

def w517 : ℕ := 0xffaaffa0ffaaffa0ffaaffa0ffaaffa0

def w518 : ℕ := 0xffaaffaa00000000ffaaffaa00000000

def w519 : ℕ := 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa

def w520 : ℕ := 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaa

def w521 : ℕ := 0xffaaffaaeeaaeeaaffaaffaaeeaaeeaa

def w522 : ℕ := 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0

def w523 : ℕ := 0xffaaffaafaaafaaaffaaffaafaaafaaa

def w524 : ℕ := 0xffaaffaaff00ff00ffaaffaaff00ff00

def w525 : ℕ := 0xffaaffaaffa0ffa0ffaaffaaffa0ffa0

def w526 : ℕ := 0xffaaffaaffaa0000ffaaffaaffaa0000

def w527 : ℕ := 0xffaaffaaffaaaaaaffaaffaaffaaaaaa

def w528 : ℕ := 0xffaaffaaffaaff00ffaaffaaffaaff00

def w529 : ℕ := 0xffaaffaaffaaffaa0000000000000000

def w530 : ℕ := 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa

def w531 : ℕ := 0xffaaffaaffaaffaaeeaaeeaaeeaaeeaa

def w532 : ℕ := 0xffaaffaaffaaffaafaaafaaafaaafaaa

def w533 : ℕ := 0xffaaffaaffaaffaaff00ff00ff00ff00

def w534 : ℕ := 0xffaaffaaffaaffaaffaaaaaaffaaaaaa

def w535 : ℕ := 0xffaaffaaffaaffaaffaaffaaaaaaaaaa

def w536 : ℕ := 0xffaaffaaffaaffaaffaaffaaffaaffaa

def w537 : ℕ := 0xffc0ffc0ff00ff00ffc0ffc0ff00ff00

def w538 : ℕ := 0xffc0ffc0ffc0ffc0ff00ff00ff00ff00

def w539 : ℕ := 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0

def w540 : ℕ := 0xffcc0000ff000000ffcc0000ff000000

def w541 : ℕ := 0xffcc0000ffcc0000ffcc0000ffcc0000

def w542 : ℕ := 0xffcccccc00000000ffcccccc00000000

def w543 : ℕ := 0xffccccccccccccccffcccccccccccccc

def w544 : ℕ := 0xffccccccff000000ffccccccff000000

def w545 : ℕ := 0xffccccccffcccccccccccccccccccccc

def w546 : ℕ := 0xffccccccffccccccffccccccffcccccc

def w547 : ℕ := 0xffcceeccffcceeccffcceeccffcceecc

def w548 : ℕ := 0xffccfcccffccfcccffccfcccffccfccc

def w549 : ℕ := 0xffccff00ff00ff00ffccff00ff00ff00

def w550 : ℕ := 0xffccff00ffccff00ff00ff00ff00ff00

def w551 : ℕ := 0xffccff00ffccff00ffccff00ffccff00

def w552 : ℕ := 0xffccffcc00000000cccccccc00000000

def w553 : ℕ := 0xffccffcc00000000ffccffcc00000000

def w554 : ℕ := 0xffccffccaa88aa88ffccffccaa88aa88

def w555 : ℕ := 0xffccffcccccccccccccccccccccccccc

def w556 : ℕ := 0xffccffccccccccccffccffcccccccccc

def w557 : ℕ := 0xffccffcceecceeccffccffcceecceecc

def w558 : ℕ := 0xffccffccf0c0f0c0ffccffccf0c0f0c0

def w559 : ℕ := 0xffccffccfcccfcccffccffccfcccfccc

def w560 : ℕ := 0xffccffccff00ff000000000000000000

def w561 : ℕ := 0xffccffccff00ff00cccccccc00000000

def w562 : ℕ := 0xffccffccff00ff00ff00ff00ff00ff00

def w563 : ℕ := 0xffccffccff00ff00ffccffccff00ff00

def w564 : ℕ := 0xffccffccff80ff80ffccffccff80ff80

def w565 : ℕ := 0xffccffccff88ff88ffccffccff88ff88

def w566 : ℕ := 0xffccffccffc0ffc0ffccffccff00ff00

def w567 : ℕ := 0xffccffccffc0ffc0ffccffccffc0ffc0

def w568 : ℕ := 0xffccffccffcc0000ffccffccffcc0000

def w569 : ℕ := 0xffccffccffccccccffccffccffcccccc

def w570 : ℕ := 0xffccffccffccff00ffccffccff00ff00

def w571 : ℕ := 0xffccffccffccff00ffccffccffccff00

def w572 : ℕ := 0xffccffccffccffcc0000000000000000

def w573 : ℕ := 0xffccffccffccffcccccccccccccccccc

def w574 : ℕ := 0xffccffccffccffcceecceecceecceecc

def w575 : ℕ := 0xffccffccffccffccfcccfcccfcccfccc

def w576 : ℕ := 0xffccffccffccffccff00ff00ff00ff00

def w577 : ℕ := 0xffccffccffccffccffccccccffcccccc

def w578 : ℕ := 0xffccffccffccffccffccffcc00000000

def w579 : ℕ := 0xffccffccffccffccffccffcccccccccc

def w580 : ℕ := 0xffccffccffccffccffccffccff00ff00

def w581 : ℕ := 0xffccffccffccffccffccffccffccffcc

def w582 : ℕ := 0xffccffccffffffffffccffccffffffff

def w583 : ℕ := 0xffecffecff00ff00ffecffecff00ff00

def w584 : ℕ := 0xffecffecffa0ffa0ffecffecffa0ffa0

def w585 : ℕ := 0xffecffecffecffecffecffecffecffec

def w586 : ℕ := 0xffeeaaaaffaaaaaaffeeaaaaffaaaaaa

def w587 : ℕ := 0xffeeccccffeeccccffeeccccffeecccc

def w588 : ℕ := 0xffeeffccff00ff00ffeeffccff00ff00

def w589 : ℕ := 0xffeeffccffeeffccffeeffccffeeffcc

def w590 : ℕ := 0xffeeffee00000000ffeeffee00000000

def w591 : ℕ := 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaa

def w592 : ℕ := 0xffeeffeeffaaffaaaaaaaaaaaaaaaaaa

def w593 : ℕ := 0xffeeffeeffaaffaaffeeffeeffaaffaa

def w594 : ℕ := 0xffeeffeeffeeffeeaaaaaaaaaaaaaaaa

def w595 : ℕ := 0xffeeffeeffeeffeeffaaffaaffaaffaa

def w596 : ℕ := 0xffeeffeeffeeffeeffeeffeeffeeffee

def w597 : ℕ := 0xfff00000fff00000fff00000fff00000

def w598 : ℕ := 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0

def w599 : ℕ := 0xfff0f0f0fff0f0f0f0f0f0f0f0f0f0f0

def w600 : ℕ := 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0

def w601 : ℕ := 0xfff0faf0fff0faf0fff0faf0fff0faf0

def w602 : ℕ := 0xfff0fcf0fff0fcf0fff0fcf0fff0fcf0

def w603 : ℕ := 0xfff0ff00fff0ff00ff00ff00ff00ff00

def w604 : ℕ := 0xfff0ff00fff0ff00fff0ff00fff0ff00

def w605 : ℕ := 0xfff0fff000000000fff0fff000000000

def w606 : ℕ := 0xfff0fff0f0f0f0f0f0f0f0f0f0f0f0f0

def w607 : ℕ := 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f0

def w608 : ℕ := 0xfff0fff0faf0faf0fff0fff0faf0faf0

def w609 : ℕ := 0xfff0fff0fcf0fcf0fff0fff0fcf0fcf0

def w610 : ℕ := 0xfff0fff0ff00ff00ff00ff00ff00ff00

def w611 : ℕ := 0xfff0fff0ff00ff00fff0fff0ff00ff00

def w612 : ℕ := 0xfff0fff0fff0f0f0fff0fff0fff0f0f0

def w613 : ℕ := 0xfff0fff0fff0fff00000000000000000

def w614 : ℕ := 0xfff0fff0fff0fff0aaa0aaa0aaa0aaa0

def w615 : ℕ := 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0

def w616 : ℕ := 0xfff0fff0fff0fff0faf0faf0faf0faf0

def w617 : ℕ := 0xfff0fff0fff0fff0fcf0fcf0fcf0fcf0

def w618 : ℕ := 0xfff0fff0fff0fff0ff00ff00ff00ff00

def w619 : ℕ := 0xfff0fff0fff0fff0ffa0ffa0ffa0ffa0

def w620 : ℕ := 0xfff0fff0fff0fff0fff0f0f0fff0f0f0

def w621 : ℕ := 0xfff0fff0fff0fff0fff0fff0f0f0f0f0

def w622 : ℕ := 0xfff0fff0fff0fff0fff0fff0fff0fff0

def w623 : ℕ := 0xfffafffafffafffaaaaaaaaaaaaaaaaa

def w624 : ℕ := 0xfffafffafffafffaffaaffaaffaaffaa

def w625 : ℕ := 0xfffafffafffafffafffafffafffafffa

def w626 : ℕ := 0xfffcf0f0fff0f0f0fffcf0f0fff0f0f0

def w627 : ℕ := 0xfffcfffcf0f0f0f0fffcfffcf0f0f0f0

def w628 : ℕ := 0xfffcfffcff00ff00ffccffccff00ff00

def w629 : ℕ := 0xfffcfffcfff0fff0f0f0f0f0f0f0f0f0

def w630 : ℕ := 0xfffcfffcfff0fff0ffccffccff00ff00

def w631 : ℕ := 0xfffcfffcfff0fff0ffecffecffa0ffa0

def w632 : ℕ := 0xfffcfffcfff0fff0fffcfffcfff0fff0

def w633 : ℕ := 0xfffcfffcfffcfffccccccccccccccccc

def w634 : ℕ := 0xfffcfffcfffcfffcffccffccffccffcc

def w635 : ℕ := 0xfffcfffcfffcfffcffecffecffecffec

def w636 : ℕ := 0xfffcfffcfffcfffcfffcfffcfffcfffc

def w637 : ℕ := 0xffff0000000000000000000000000000

def w638 : ℕ := 0xffff000000000000ffff000000000000

def w639 : ℕ := 0xffff0000aaaa0000ffff0000aaaa0000

def w640 : ℕ := 0xffff0000cccc0000ffff0000cccc0000

def w641 : ℕ := 0xffff0000f0f00000ffff0000f0f00000

def w642 : ℕ := 0xffff0000ff000000ffff0000ff000000

def w643 : ℕ := 0xffff0000ffff00000000000000000000

def w644 : ℕ := 0xffff0000ffff0000aaaa0000aaaa0000

def w645 : ℕ := 0xffff0000ffff0000cccc0000cccc0000

def w646 : ℕ := 0xffff0000ffff0000f0f00000f0f00000

def w647 : ℕ := 0xffff0000ffff0000ff000000ff000000

def w648 : ℕ := 0xffff0000ffff0000ffaa0000ffaa0000

def w649 : ℕ := 0xffff0000ffff0000ffff000000000000

def w650 : ℕ := 0xffff0000ffff0000ffff0000ffff0000

def w651 : ℕ := 0xffff0000ffff0000ffffffffffffffff

def w652 : ℕ := 0xffff0000ffffffffffff0000ffffffff

def w653 : ℕ := 0xffff00ffffff00ffffff00ffffff00ff

def w654 : ℕ := 0xffff0f0fffff0f0fffff0f0fffff0f0f

def w655 : ℕ := 0xffff3333ffff3333ffff3333ffff3333

def w656 : ℕ := 0xffff5555ffff5555ffff5555ffff5555

def w657 : ℕ := 0xffff8888ffff0000ffff8888ffff0000

def w658 : ℕ := 0xffff8888ffff8888ffff8888ffff8888

def w659 : ℕ := 0xffffa0a0ffff0000ffffa0a0ffff0000

def w660 : ℕ := 0xffffa0a0ffffa0a0ffff0000ffff0000

def w661 : ℕ := 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0

def w662 : ℕ := 0xffffaa00ffff0000ffffaa00ffff0000

def w663 : ℕ := 0xffffaa00ffffaa00ffff0000ffff0000

def w664 : ℕ := 0xffffaa00ffffaa00ffffaa00ffffaa00

def w665 : ℕ := 0xffffaaaa00000000ffffaaaa00000000

def w666 : ℕ := 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa

def w667 : ℕ := 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaa

def w668 : ℕ := 0xffffaaaaffff0000ffffaaaaffff0000

def w669 : ℕ := 0xffffaaaaffffaaaa0000000000000000

def w670 : ℕ := 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa

def w671 : ℕ := 0xffffaaaaffffaaaaffaaaaaaffaaaaaa

def w672 : ℕ := 0xffffaaaaffffaaaaffff0000ffff0000

def w673 : ℕ := 0xffffaaaaffffaaaaffffaaaaffffaaaa

def w674 : ℕ := 0xffffc0c0ffff0000ffffc0c0ffff0000

def w675 : ℕ := 0xffffc0c0ffffc0c0ffff0000ffff0000

def w676 : ℕ := 0xffffc0c0ffffc0c0ffffc0c0ffffc0c0

def w677 : ℕ := 0xffffcc00ffff0000ffffcc00ffff0000

def w678 : ℕ := 0xffffcc00ffffcc00ffff0000ffff0000

def w679 : ℕ := 0xffffcc00ffffcc00ffffcc00ffffcc00

def w680 : ℕ := 0xffffcccc00000000cccccccc00000000

def w681 : ℕ := 0xffffcccc00000000ffffcccc00000000

def w682 : ℕ := 0xffffcccccccccccccccccccccccccccc

def w683 : ℕ := 0xffffccccccccccccffffcccccccccccc

def w684 : ℕ := 0xffffccccffff0000cccccccc00000000

def w685 : ℕ := 0xffffccccffff0000ffff0000ffff0000

def w686 : ℕ := 0xffffccccffff0000ffffccccffff0000

def w687 : ℕ := 0xffffccccffffcccc0000000000000000

def w688 : ℕ := 0xffffccccffffcccccccccccccccccccc

def w689 : ℕ := 0xffffccccffffcccceeeecccceeeecccc

def w690 : ℕ := 0xffffccccffffccccffccccccffcccccc

def w691 : ℕ := 0xffffccccffffccccffff0000ffff0000

def w692 : ℕ := 0xffffccccffffccccffffccccffffcccc

def w693 : ℕ := 0xffffeeeeffffeeeeaaaaaaaaaaaaaaaa

def w694 : ℕ := 0xffffeeeeffffeeeeffffeeeeffffeeee

def w695 : ℕ := 0xfffff000ffff0000fffff000ffff0000

def w696 : ℕ := 0xfffff000fffff000ffff0000ffff0000

def w697 : ℕ := 0xfffff000fffff000fffff000fffff000

def w698 : ℕ := 0xfffff0f000000000fffff0f000000000

def w699 : ℕ := 0xfffff0f0f0f0f0f0aaaaa0a0a0a0a0a0

def w700 : ℕ := 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f0

def w701 : ℕ := 0xfffff0f0f0f0f0f0fffff0f0f0f0f0f0

def w702 : ℕ := 0xfffff0f0fff0f0f0fffff0f0fff0f0f0

def w703 : ℕ := 0xfffff0f0ffff0000ffff0000ffff0000

def w704 : ℕ := 0xfffff0f0ffff0000fffff0f0ffff0000

def w705 : ℕ := 0xfffff0f0fffff0f00000000000000000

def w706 : ℕ := 0xfffff0f0fffff0f0aaaaa0a0aaaaa0a0

def w707 : ℕ := 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0

def w708 : ℕ := 0xfffff0f0fffff0f0fff0f0f0fff0f0f0

def w709 : ℕ := 0xfffff0f0fffff0f0ffff0000ffff0000

def w710 : ℕ := 0xfffff0f0fffff0f0fffff0f0f0f0f0f0

def w711 : ℕ := 0xfffff0f0fffff0f0fffff0f0ffff0000

def w712 : ℕ := 0xfffff0f0fffff0f0fffff0f0fffff0f0

def w713 : ℕ := 0xfffffafafffffafaaaaaaaaaaaaaaaaa

def w714 : ℕ := 0xfffffafafffffafafffffafafffffafa

def w715 : ℕ := 0xfffffcfcf0f0f0f0fffffcfcf0f0f0f0

def w716 : ℕ := 0xfffffcfcffff0000fffffcfcffff0000

def w717 : ℕ := 0xfffffcfcfffffcfccccccccccccccccc

def w718 : ℕ := 0xfffffcfcfffffcfcfffffcfcfffffcfc

def w719 : ℕ := 0xffffff0000000000ffffff0000000000

def w720 : ℕ := 0xffffff00ff00ff00ff00ff00ff00ff00

def w721 : ℕ := 0xffffff00ff00ff00ffffff00ff00ff00

def w722 : ℕ := 0xffffff00ffff0000ffff0000ffff0000

def w723 : ℕ := 0xffffff00ffff0000ffffff00ffff0000

def w724 : ℕ := 0xffffff00ffffff000000000000000000

def w725 : ℕ := 0xffffff00ffffff00ff00ff00ff00ff00

def w726 : ℕ := 0xffffff00ffffff00ffff0000ffff0000

def w727 : ℕ := 0xffffff00ffffff00ffffff00ffff0000

def w728 : ℕ := 0xffffff00ffffff00ffffff00ffffff00

def w729 : ℕ := 0xffffffaaffffffaaaaaaaaaaaaaaaaaa

def w730 : ℕ := 0xffffffaaffffffaaffaaffaaffaaffaa

def w731 : ℕ := 0xffffffaaffffffaaffffffaaffffffaa

def w732 : ℕ := 0xffffffccff00ff00ffccffccff00ff00

def w733 : ℕ := 0xffffffccffff0000ffffffccffff0000

def w734 : ℕ := 0xffffffccffffff00ffccffccff00ff00

def w735 : ℕ := 0xffffffccffffff00ffff0000ffff0000

def w736 : ℕ := 0xffffffccffffff00ffffffccffffff00

def w737 : ℕ := 0xffffffccffffffcccccccccccccccccc

def w738 : ℕ := 0xffffffccffffffccffccffccffccffcc

def w739 : ℕ := 0xffffffccffffffccffffffccffffffcc

def w740 : ℕ := 0xfffffff0f0f0f0f0fffffff0f0f0f0f0

def w741 : ℕ := 0xfffffff0fff0fff0ffaaffa0ffa0ffa0

def w742 : ℕ := 0xfffffff0fff0fff0fffffff0fff0fff0

def w743 : ℕ := 0xfffffff0ffff0000fffffff0ffff0000

def w744 : ℕ := 0xfffffff0fffffff00000000000000000

def w745 : ℕ := 0xfffffff0fffffff0f0f0f0f0f0f0f0f0

def w746 : ℕ := 0xfffffff0fffffff0ff00ff00ff00ff00

def w747 : ℕ := 0xfffffff0fffffff0fff0fff0fff0fff0

def w748 : ℕ := 0xfffffff0fffffff0ffff0000ffff0000

def w749 : ℕ := 0xfffffff0fffffff0fffffff0fffffff0

def w750 : ℕ := 0xffffffff000000000000000000000000

def w751 : ℕ := 0xffffffff00000000aaaaaaaa00000000

def w752 : ℕ := 0xffffffff00000000cccccccc00000000

def w753 : ℕ := 0xffffffff00000000f0f0f0f000000000

def w754 : ℕ := 0xffffffff00000000ff00ff0000000000

def w755 : ℕ := 0xffffffff00000000ffff000000000000

def w756 : ℕ := 0xffffffff00000000ffffffff00000000

def w757 : ℕ := 0xffffffff00000000ffffffffffffffff

def w758 : ℕ := 0xffffffff0000ffffffffffff0000ffff

def w759 : ℕ := 0xffffffff00ff00ffffffffff00ff00ff

def w760 : ℕ := 0xffffffff0f0f0f0fffffffff0f0f0f0f

def w761 : ℕ := 0xffffffff33333333ffffffff00000000

def w762 : ℕ := 0xffffffff33333333ffffffff33333333

def w763 : ℕ := 0xffffffff55555555ffffffff55555555

def w764 : ℕ := 0xffffffff88888888ffffffff88888888

def w765 : ℕ := 0xffffffffa0a00000ffffffffa0a00000

def w766 : ℕ := 0xffffffffa0a0a0a0ffffffff00000000

def w767 : ℕ := 0xffffffffa0a0a0a0ffffffffa0a0a0a0

def w768 : ℕ := 0xffffffffaa000000ffffffffaa000000

def w769 : ℕ := 0xffffffffaa00aa00ffffffff00000000

def w770 : ℕ := 0xffffffffaa00aa00ffffffffaa00aa00

def w771 : ℕ := 0xffffffffaaaa0000ffffffff00000000

def w772 : ℕ := 0xffffffffaaaa0000ffffffffaaaa0000

def w773 : ℕ := 0xffffffffaaaaaaaa0000000000000000

def w774 : ℕ := 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaa

def w775 : ℕ := 0xffffffffaaaaaaaaeeeeeeeeaaaaaaaa

def w776 : ℕ := 0xffffffffaaaaaaaaffaaffaaaaaaaaaa

def w777 : ℕ := 0xffffffffaaaaaaaaffffffff00000000

def w778 : ℕ := 0xffffffffaaaaaaaaffffffffaaaaaaaa

def w779 : ℕ := 0xffffffffc0c0c0c0ffffffff00000000

def w780 : ℕ := 0xffffffffc0c0c0c0ffffffffc0c0c0c0

def w781 : ℕ := 0xffffffffcc000000ffffffffcc000000

def w782 : ℕ := 0xffffffffcc00cc00ffffffff00000000

def w783 : ℕ := 0xffffffffcc00cc00ffffffffcc00cc00

def w784 : ℕ := 0xffffffffcccc0000ffffffff00000000

def w785 : ℕ := 0xffffffffcccc0000ffffffffcccc0000

def w786 : ℕ := 0xffffffffcccccccc0000000000000000

def w787 : ℕ := 0xffffffffcccccccccccccccccccccccc

def w788 : ℕ := 0xffffffffccccccccffffffff00000000

def w789 : ℕ := 0xffffffffccccccccffffffffcccccccc

def w790 : ℕ := 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaa

def w791 : ℕ := 0xffffffffeeeeeeeeffffffffeeeeeeee

def w792 : ℕ := 0xfffffffff0000000fffffffff0000000

def w793 : ℕ := 0xfffffffff000f000ffffffff00000000

def w794 : ℕ := 0xfffffffff000f000fffffffff000f000

def w795 : ℕ := 0xfffffffff0f00000ffffffff00000000

def w796 : ℕ := 0xfffffffff0f00000fffffffff0f00000

def w797 : ℕ := 0xfffffffff0f0f0f00000000000000000

def w798 : ℕ := 0xfffffffff0f0f0f0aaaaaaaaa0a0a0a0

def w799 : ℕ := 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0

def w800 : ℕ := 0xfffffffff0f0f0f0ffffffff00000000

def w801 : ℕ := 0xfffffffff0f0f0f0fffffffff0f0f0f0

def w802 : ℕ := 0xfffffffffafafafaaaaaaaaaaaaaaaaa

def w803 : ℕ := 0xfffffffffafafafafffffffffafafafa

def w804 : ℕ := 0xfffffffffcfcfcfcfffffffffcfcfcfc

def w805 : ℕ := 0xffffffffff000000ffffffff00000000

def w806 : ℕ := 0xffffffffff000000ffffffffff000000

def w807 : ℕ := 0xffffffffff00ff000000000000000000

def w808 : ℕ := 0xffffffffff00ff00ff00ff00ff00ff00

def w809 : ℕ := 0xffffffffff00ff00ffffffff00000000

def w810 : ℕ := 0xffffffffff00ff00ffffffffff000000

def w811 : ℕ := 0xffffffffff00ff00ffffffffff00ff00

def w812 : ℕ := 0xffffffffffaaffaaaaaaaaaaaaaaaaaa

def w813 : ℕ := 0xffffffffffaaffaaffaaffaaffaaffaa

def w814 : ℕ := 0xffffffffffaaffaaffffffffffaaffaa

def w815 : ℕ := 0xffffffffffccffccffffffffffccffcc

def w816 : ℕ := 0xfffffffffff0fff0ffffffff00000000

def w817 : ℕ := 0xfffffffffff0fff0fffffffffff0fff0

def w818 : ℕ := 0xffffffffffff00000000000000000000

def w819 : ℕ := 0xffffffffffff0000aaaaaaaaaaaa0000

def w820 : ℕ := 0xffffffffffff0000ffff0000ffff0000

def w821 : ℕ := 0xffffffffffff0000ffffffff00000000

def w822 : ℕ := 0xffffffffffff0000ffffffffff000000

def w823 : ℕ := 0xffffffffffff0000ffffffffffff0000

def w824 : ℕ := 0xffffffffffffaaaaaaaaaaaaaaaaaaaa

def w825 : ℕ := 0xffffffffffffaaaaffffffffffffaaaa

def w826 : ℕ := 0xffffffffffffccccffffffffffffcccc

def w827 : ℕ := 0xfffffffffffff0f0ffffffff00000000

def w828 : ℕ := 0xfffffffffffff0f0fffffffffffff0f0

def w829 : ℕ := 0xffffffffffffff00ffffffff00000000

def w830 : ℕ := 0xffffffffffffff00ffffffffffffff00

def w831 : ℕ := 0xffffffffffffffff0000000000000000

def w832 : ℕ := 0xffffffffffffffff00000000ffffffff

def w833 : ℕ := 0xffffffffffffffff0000ffff0000ffff

def w834 : ℕ := 0xffffffffffffffff00aa00aa00aa00aa

def w835 : ℕ := 0xffffffffffffffff00ff00ff00ff00ff

def w836 : ℕ := 0xffffffffffffffff0f0f0f0f0f0f0f0f

def w837 : ℕ := 0xffffffffffffffff3333333333333333

def w838 : ℕ := 0xffffffffffffffff5555555555555555

def w839 : ℕ := 0xffffffffffffffff8888888800000000

def w840 : ℕ := 0xffffffffffffffff8888888888888888

def w841 : ℕ := 0xffffffffffffffffa0a00000a0a00000

def w842 : ℕ := 0xffffffffffffffffa0a0a0a000000000

def w843 : ℕ := 0xffffffffffffffffa0a0a0a0a0a0a0a0

def w844 : ℕ := 0xffffffffffffffffaa000000aa000000

def w845 : ℕ := 0xffffffffffffffffaa00aa0000000000

def w846 : ℕ := 0xffffffffffffffffaa00aa00aa00aa00

def w847 : ℕ := 0xffffffffffffffffaaaa000000000000

def w848 : ℕ := 0xffffffffffffffffaaaa0000aaaa0000

def w849 : ℕ := 0xffffffffffffffffaaaaa0a0aaaaa0a0

def w850 : ℕ := 0xffffffffffffffffaaaaaaaa00000000

def w851 : ℕ := 0xffffffffffffffffaaaaaaaaa0a00000

def w852 : ℕ := 0xffffffffffffffffaaaaaaaaa0a0a0a0

def w853 : ℕ := 0xffffffffffffffffaaaaaaaaaaaa0000

def w854 : ℕ := 0xffffffffffffffffaaaaaaaaaaaaaaaa

def w855 : ℕ := 0xffffffffffffffffc0c0c0c000000000

def w856 : ℕ := 0xffffffffffffffffc0c0c0c0c0c0c0c0

def w857 : ℕ := 0xffffffffffffffffcc000000cc000000

def w858 : ℕ := 0xffffffffffffffffcc00cc0000000000

def w859 : ℕ := 0xffffffffffffffffcc00cc00cc00cc00

def w860 : ℕ := 0xffffffffffffffffcccc000000000000

def w861 : ℕ := 0xffffffffffffffffcccc0000cccc0000

def w862 : ℕ := 0xffffffffffffffffcccccccc00000000

def w863 : ℕ := 0xffffffffffffffffcccccccccccccccc

def w864 : ℕ := 0xffffffffffffffffeeaaeeaaeeaaeeaa

def w865 : ℕ := 0xffffffffffffffffeeeeeeee00000000

def w866 : ℕ := 0xffffffffffffffffeeeeeeeeaaaaaaaa

def w867 : ℕ := 0xffffffffffffffffeeeeeeeeeeeeeeee

def w868 : ℕ := 0xfffffffffffffffff0000000f0000000

def w869 : ℕ := 0xfffffffffffffffff000f00000000000

def w870 : ℕ := 0xfffffffffffffffff000f000f000f000

def w871 : ℕ := 0xfffffffffffffffff0f00000f0f00000

def w872 : ℕ := 0xfffffffffffffffff0f0f0f000000000

def w873 : ℕ := 0xfffffffffffffffff0f0f0f0f0f0f0f0

def w874 : ℕ := 0xfffffffffffffffffaaafaaafaaafaaa

def w875 : ℕ := 0xfffffffffffffffffafafafafafafafa

def w876 : ℕ := 0xfffffffffffffffffcfcfcfcfcfcfcfc

def w877 : ℕ := 0xffffffffffffffffff00000000000000

def w878 : ℕ := 0xffffffffffffffffff000000ff000000

def w879 : ℕ := 0xffffffffffffffffff00ff0000000000

def w880 : ℕ := 0xffffffffffffffffff00ff00ff000000

def w881 : ℕ := 0xffffffffffffffffff00ff00ff00ff00

def w882 : ℕ := 0xffffffffffffffffffaaaaaaffaaaaaa

def w883 : ℕ := 0xffffffffffffffffffaaffaa00000000

def w884 : ℕ := 0xffffffffffffffffffaaffaaaaaaaaaa

def w885 : ℕ := 0xffffffffffffffffffaaffaaffaaffaa

def w886 : ℕ := 0xffffffffffffffffffcc0000ff000000

def w887 : ℕ := 0xffffffffffffffffffccffcc00000000

def w888 : ℕ := 0xffffffffffffffffffccffccff00ff00

def w889 : ℕ := 0xffffffffffffffffffccffccffccffcc

def w890 : ℕ := 0xffffffffffffffffffeeffee00000000

def w891 : ℕ := 0xffffffffffffffffffeeffeeffaaffaa

def w892 : ℕ := 0xfffffffffffffffffff0fff0fff0fff0

def w893 : ℕ := 0xffffffffffffffffffff000000000000

def w894 : ℕ := 0xffffffffffffffffffff0000ffff0000

def w895 : ℕ := 0xffffffffffffffffffffaaaaffffaaaa

def w896 : ℕ := 0xffffffffffffffffffffccccffffcccc

def w897 : ℕ := 0xfffffffffffffffffffff0f0fffff0f0

def w898 : ℕ := 0xffffffffffffffffffffff00ffffff00

def w899 : ℕ := 0xffffffffffffffffffffffff00000000

def w900 : ℕ := 0xffffffffffffffffffffffffaaaaaaaa

def w901 : ℕ := 0xffffffffffffffffffffffffcccccccc

def w902 : ℕ := 0xfffffffffffffffffffffffff0f0f0f0

def w903 : ℕ := 0xffffffffffffffffffffffffff00ff00

def w904 : ℕ := 0xffffffffffffffffffffffffffff0000

def w905 : ℕ := 0xffffffffffffffffffffffffffffffff

noncomputable def T_cert : BT := (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [3, w593, w632, w650, w890] BT.lf) [3, w631, w650, w854, w899] BT.lf) [3, w632, w650, w891, w899] (BT.nd (BT.nd BT.lf [4, w208, w391, w563, w650, w890] BT.lf) [4, w208, w631, w650, w756, w831] BT.lf)) [4, w208, w632, w650, w888, w899] (BT.nd (BT.nd (BT.nd BT.lf [4, w252, w536, w622, w650, w883] BT.lf) [4, w252, w619, w650, w854, w899] BT.lf) [4, w252, w622, w650, w885, w899] (BT.nd BT.lf [4, w290, w619, w648, w756, w831] BT.lf))) [4, w290, w619, w650, w756, w850] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4, w290, w650, w741, w756, w831] BT.lf) [4, w343, w619, w650, w756, w831] BT.lf) [4, w381, w563, w650, w854, w899] (BT.nd (BT.nd BT.lf [4, w391, w491, w686, w866, w899] BT.lf) [4, w391, w563, w593, w650, w890] BT.lf)) [4, w391, w563, w650, w854, w899] (BT.nd (BT.nd (BT.nd BT.lf [4, w391, w563, w650, w866, w899] BT.lf) [4, w391, w563, w650, w885, w899] BT.lf) [4, w391, w563, w650, w891, w899] (BT.nd BT.lf [4, w391, w563, w686, w854, w899] BT.lf)))) [4, w457, w491, w650, w854, w899] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4, w459, w491, w650, w866, w899] BT.lf) [4, w459, w563, w650, w854, w899] BT.lf) [4, w536, w622, w686, w756, w862] (BT.nd (BT.nd BT.lf [4, w536, w632, w650, w756, w862] BT.lf) [4, w563, w622, w650, w854, w899] BT.lf)) [4, w563, w632, w650, w854, w899] (BT.nd (BT.nd (BT.nd BT.lf [4, w590, w593, w632, w650, w831] BT.lf) [4, w593, w622, w686, w756, w831] BT.lf) [4, w593, w632, w650, w756, w831] (BT.nd BT.lf [4, w593, w632, w650, w756, w862] BT.lf))) [4, w593, w632, w650, w831, w899] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [4, w593, w632, w686, w756, w831] BT.lf) [4, w619, w650, w689, w756, w831] BT.lf) [4, w631, w650, w756, w831, w854] (BT.nd BT.lf [4, w632, w650, w756, w831, w891] BT.lf)) [5, w8, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w12, w290, w622, w650, w756, w831] BT.lf) [5, w14, w208, w391, w563, w650, w831] BT.lf) [5, w50, w391, w563, w650, w756, w831] (BT.nd BT.lf [5, w51, w208, w563, w650, w756, w831] BT.lf))))) [5, w55, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w60, w536, w622, w650, w756, w831] BT.lf) [5, w64, w208, w563, w650, w756, w831] BT.lf) [5, w106, w391, w563, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w109, w208, w563, w650, w756, w831] BT.lf) [5, w114, w208, w391, w563, w756, w831] BT.lf)) [5, w119, w208, w391, w563, w650, w756] (BT.nd (BT.nd (BT.nd BT.lf [5, w173, w290, w619, w650, w756, w831] BT.lf) [5, w180, w391, w563, w650, w756, w831] BT.lf) [5, w185, w290, w619, w650, w756, w831] (BT.nd BT.lf [5, w190, w391, w563, w650, w756, w831] BT.lf))) [5, w194, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w252, w391, w491, w650, w883] BT.lf) [5, w208, w252, w619, w650, w756, w831] BT.lf) [5, w208, w252, w622, w650, w881, w899] (BT.nd BT.lf [5, w208, w290, w505, w709, w756, w831] BT.lf)) [5, w208, w290, w619, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w290, w622, w650, w756, w880] BT.lf) [5, w208, w290, w622, w650, w816, w881] BT.lf) [5, w208, w290, w622, w748, w756, w881] (BT.nd BT.lf [5, w208, w381, w563, w650, w756, w831] BT.lf)))) [5, w208, w391, w491, w553, w650, w850] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w491, w686, w756, w862] BT.lf) [5, w208, w391, w491, w686, w862, w899] BT.lf) [5, w208, w391, w491, w686, w863, w899] (BT.nd (BT.nd BT.lf [5, w208, w391, w491, w733, w756, w887] BT.lf) [5, w208, w391, w563, w590, w650, w831] BT.lf)) [5, w208, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w650, w756, w839] BT.lf) [5, w208, w391, w563, w650, w756, w850] BT.lf) [5, w208, w391, w563, w650, w756, w855] (BT.nd BT.lf [5, w208, w391, w563, w650, w756, w858] BT.lf))) [5, w208, w391, w563, w650, w756, w860] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w650, w756, w862] BT.lf) [5, w208, w391, w563, w650, w756, w878] BT.lf) [5, w208, w391, w563, w650, w756, w879] (BT.nd BT.lf [5, w208, w391, w563, w650, w756, w886] BT.lf)) [5, w208, w391, w563, w650, w756, w887] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w650, w777, w831] BT.lf) [5, w208, w391, w563, w650, w788, w831] BT.lf) [5, w208, w391, w563, w650, w796, w831] (BT.nd BT.lf [5, w208, w391, w563, w650, w800, w831] BT.lf)))))) [5, w208, w391, w563, w650, w806, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w650, w809, w831] BT.lf) [5, w208, w391, w563, w650, w821, w831] BT.lf) [5, w208, w391, w563, w650, w831, w899] (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w650, w854, w899] BT.lf) [5, w208, w391, w563, w650, w862, w899] BT.lf)) [5, w208, w391, w563, w650, w863, w899] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w650, w881, w899] BT.lf) [5, w208, w391, w563, w650, w888, w899] BT.lf) [5, w208, w391, w563, w657, w756, w831] (BT.nd BT.lf [5, w208, w391, w563, w674, w756, w831] BT.lf))) [5, w208, w391, w563, w677, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w685, w756, w831] BT.lf) [5, w208, w391, w563, w686, w756, w831] BT.lf) [5, w208, w391, w563, w686, w756, w862] (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w686, w831, w899] BT.lf) [5, w208, w391, w563, w704, w756, w831] BT.lf)) [5, w208, w391, w563, w709, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w563, w723, w756, w831] BT.lf) [5, w208, w391, w563, w726, w756, w831] BT.lf) [5, w208, w391, w563, w733, w756, w831] (BT.nd BT.lf [5, w208, w391, w563, w735, w756, w831] BT.lf)))) [5, w208, w391, w564, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w566, w650, w756, w831] BT.lf) [5, w208, w391, w566, w650, w800, w831] BT.lf) [5, w208, w391, w570, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w208, w391, w570, w650, w821, w831] BT.lf) [5, w208, w391, w581, w650, w810, w831] BT.lf)) [5, w208, w391, w583, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w584, w650, w756, w831] BT.lf) [5, w208, w391, w588, w650, w756, w831] BT.lf) [5, w208, w391, w628, w650, w756, w831] (BT.nd BT.lf [5, w208, w391, w630, w650, w756, w831] BT.lf))) [5, w208, w391, w650, w732, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w391, w650, w734, w756, w831] BT.lf) [5, w208, w406, w563, w650, w756, w831] BT.lf) [5, w208, w417, w563, w650, w756, w831] (BT.nd BT.lf [5, w208, w418, w563, w650, w756, w831] BT.lf)) [5, w208, w443, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w445, w563, w650, w756, w831] BT.lf) [5, w208, w449, w563, w650, w756, w831] BT.lf) [5, w208, w457, w491, w650, w756, w831] (BT.nd BT.lf [5, w208, w458, w563, w650, w756, w831] BT.lf))))) [5, w208, w459, w491, w650, w756, w862] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w459, w491, w650, w862, w899] BT.lf) [5, w208, w459, w491, w650, w863, w899] BT.lf) [5, w208, w459, w491, w686, w756, w862] (BT.nd (BT.nd BT.lf [5, w208, w459, w563, w650, w756, w831] BT.lf) [5, w208, w459, w563, w650, w756, w862] BT.lf)) [5, w208, w459, w563, w650, w831, w899] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w459, w563, w686, w756, w831] BT.lf) [5, w208, w460, w563, w650, w756, w831] BT.lf) [5, w208, w463, w619, w650, w756, w831] (BT.nd BT.lf [5, w208, w491, w622, w686, w756, w862] BT.lf))) [5, w208, w491, w627, w650, w756, w887] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w491, w632, w650, w756, w862] BT.lf) [5, w208, w563, w600, w650, w756, w831] BT.lf) [5, w208, w563, w607, w650, w756, w831] (BT.nd BT.lf [5, w208, w563, w615, w650, w756, w831] BT.lf)) [5, w208, w563, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w563, w622, w650, w756, w862] BT.lf) [5, w208, w563, w622, w650, w831, w899] BT.lf) [5, w208, w563, w622, w686, w756, w831] (BT.nd BT.lf [5, w208, w563, w626, w650, w756, w831] BT.lf)))) [5, w208, w563, w627, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w563, w629, w650, w756, w831] BT.lf) [5, w208, w563, w632, w650, w756, w831] BT.lf) [5, w208, w563, w632, w650, w756, w862] (BT.nd (BT.nd BT.lf [5, w208, w563, w632, w650, w831, w899] BT.lf) [5, w208, w563, w632, w686, w756, w831] BT.lf)) [5, w208, w563, w650, w701, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w563, w650, w707, w756, w831] BT.lf) [5, w208, w565, w622, w650, w756, w831] BT.lf) [5, w208, w580, w622, w650, w756, w831] (BT.nd BT.lf [5, w208, w581, w619, w650, w756, w831] BT.lf))) [5, w208, w581, w622, w650, w756, w878] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w208, w581, w622, w650, w806, w831] BT.lf) [5, w208, w593, w632, w650, w756, w831] BT.lf) [5, w208, w619, w635, w650, w756, w831] (BT.nd BT.lf [5, w208, w632, w650, w756, w831, w888] BT.lf)) [5, w209, w290, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w252, w381, w491, w650, w854, w899] BT.lf) [5, w252, w391, w491, w536, w650, w883] BT.lf) [5, w252, w391, w491, w650, w854, w899] (BT.nd BT.lf [5, w252, w391, w491, w650, w866, w899] BT.lf))))))) [5, w252, w391, w491, w650, w885, w899] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w252, w391, w491, w686, w854, w899] BT.lf) [5, w252, w391, w563, w650, w854, w899] BT.lf) [5, w252, w459, w491, w650, w854, w899] (BT.nd (BT.nd BT.lf [5, w252, w491, w622, w650, w854, w899] BT.lf) [5, w252, w518, w536, w622, w650, w831] BT.lf)) [5, w252, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w252, w536, w622, w650, w756, w862] BT.lf) [5, w252, w536, w622, w650, w831, w899] BT.lf) [5, w252, w536, w622, w686, w756, w831] (BT.nd BT.lf [5, w252, w536, w632, w650, w756, w831] BT.lf))) [5, w252, w593, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w252, w593, w632, w650, w756, w831] BT.lf) [5, w252, w619, w650, w756, w831, w854] BT.lf) [5, w252, w622, w650, w756, w831, w885] (BT.nd (BT.nd BT.lf [5, w263, w536, w622, w650, w756, w831] BT.lf) [5, w267, w391, w491, w650, w854, w899] BT.lf)) [5, w267, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w271, w391, w491, w650, w854, w899] BT.lf) [5, w271, w536, w622, w650, w756, w831] BT.lf) [5, w272, w536, w622, w650, w756, w831] (BT.nd BT.lf [5, w273, w536, w622, w650, w756, w831] BT.lf)))) [5, w275, w391, w491, w650, w854, w899] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w275, w536, w622, w650, w756, w831] BT.lf) [5, w285, w536, w622, w650, w756, w831] BT.lf) [5, w290, w357, w619, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w290, w381, w491, w648, w756, w831] BT.lf) [5, w290, w381, w491, w650, w756, w850] BT.lf)) [5, w290, w385, w491, w648, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w391, w491, w650, w756, w851] BT.lf) [5, w290, w391, w491, w686, w854, w899] BT.lf) [5, w290, w391, w505, w650, w756, w850] (BT.nd BT.lf [5, w290, w391, w516, w650, w756, w831] BT.lf))) [5, w290, w391, w563, w650, w854, w899] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w430, w619, w650, w756, w831] BT.lf) [5, w290, w459, w491, w650, w854, w899] BT.lf) [5, w290, w491, w650, w699, w756, w831] (BT.nd BT.lf [5, w290, w492, w622, w650, w756, w831] BT.lf)) [5, w290, w516, w650, w701, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w517, w622, w650, w756, w831] BT.lf) [5, w290, w525, w622, w650, w756, w831] BT.lf) [5, w290, w526, w622, w650, w756, w831] (BT.nd BT.lf [5, w290, w527, w622, w650, w756, w831] BT.lf))))) [5, w290, w528, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w536, w590, w622, w650, w831] BT.lf) [5, w290, w536, w597, w749, w756, w831] BT.lf) [5, w290, w536, w619, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w290, w536, w622, w648, w756, w831] BT.lf) [5, w290, w536, w622, w650, w744, w756] BT.lf)) [5, w290, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w536, w622, w650, w756, w850] BT.lf) [5, w290, w536, w622, w650, w756, w862] BT.lf) [5, w290, w536, w622, w650, w756, w878] (BT.nd BT.lf [5, w290, w536, w622, w650, w756, w879] BT.lf))) [5, w290, w536, w622, w650, w756, w883] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w536, w622, w650, w800, w831] BT.lf) [5, w290, w536, w622, w650, w806, w831] BT.lf) [5, w290, w536, w622, w650, w809, w831] (BT.nd BT.lf [5, w290, w536, w622, w650, w816, w831] BT.lf)) [5, w290, w536, w622, w650, w821, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w536, w622, w686, w756, w831] BT.lf) [5, w290, w536, w622, w704, w756, w831] BT.lf) [5, w290, w536, w622, w709, w756, w831] (BT.nd BT.lf [5, w290, w536, w622, w723, w756, w831] BT.lf)))) [5, w290, w536, w622, w726, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w536, w622, w743, w756, w831] BT.lf) [5, w290, w536, w622, w748, w756, w831] BT.lf) [5, w290, w536, w632, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w290, w536, w650, w742, w756, w831] BT.lf) [5, w290, w536, w650, w747, w756, w831] BT.lf)) [5, w290, w593, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w593, w632, w650, w756, w831] BT.lf) [5, w290, w595, w622, w650, w756, w831] BT.lf) [5, w290, w619, w624, w650, w756, w831] (BT.nd BT.lf [5, w290, w619, w644, w650, w756, w831] BT.lf))) [5, w290, w619, w650, w751, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w619, w650, w756, w831, w854] BT.lf) [5, w290, w619, w650, w756, w831, w867] BT.lf) [5, w290, w619, w650, w756, w831, w885] (BT.nd BT.lf [5, w290, w619, w650, w756, w854, w899] BT.lf)) [5, w290, w622, w624, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w622, w648, w756, w831, w885] BT.lf) [5, w290, w622, w650, w730, w756, w831] BT.lf) [5, w290, w622, w650, w756, w813, w831] (BT.nd BT.lf [5, w290, w622, w650, w756, w831, w885] BT.lf)))))) [5, w290, w622, w650, w756, w885, w899] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w290, w650, w730, w747, w756, w831] BT.lf) [5, w303, w536, w622, w650, w756, w831] BT.lf) [5, w313, w391, w563, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w322, w536, w622, w650, w756, w831] BT.lf) [5, w325, w391, w563, w650, w756, w831] BT.lf)) [5, w327, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w333, w536, w622, w650, w756, w831] BT.lf) [5, w334, w536, w622, w650, w756, w831] BT.lf) [5, w336, w391, w563, w650, w756, w831] (BT.nd BT.lf [5, w343, w381, w491, w650, w756, w831] BT.lf))) [5, w343, w391, w505, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w343, w536, w622, w650, w756, w831] BT.lf) [5, w344, w391, w491, w650, w756, w831] BT.lf) [5, w348, w391, w563, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w349, w391, w491, w686, w756, w831] BT.lf) [5, w349, w391, w491, w686, w756, w862] BT.lf)) [5, w349, w391, w491, w686, w831, w899] (BT.nd (BT.nd (BT.nd BT.lf [5, w349, w391, w563, w650, w756, w831] BT.lf) [5, w349, w391, w563, w650, w756, w862] BT.lf) [5, w349, w391, w563, w650, w831, w899] (BT.nd BT.lf [5, w349, w391, w563, w686, w756, w831] BT.lf)))) [5, w349, w459, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w349, w459, w491, w650, w756, w862] BT.lf) [5, w349, w459, w491, w650, w831, w899] BT.lf) [5, w349, w459, w491, w686, w756, w831] (BT.nd (BT.nd BT.lf [5, w349, w459, w563, w650, w756, w831] BT.lf) [5, w349, w491, w622, w686, w756, w831] BT.lf)) [5, w349, w491, w632, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w349, w563, w622, w650, w756, w831] BT.lf) [5, w349, w563, w632, w650, w756, w831] BT.lf) [5, w351, w391, w563, w650, w756, w831] (BT.nd BT.lf [5, w351, w460, w491, w650, w756, w831] BT.lf))) [5, w353, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w381, w491, w650, w689, w756, w831] BT.lf) [5, w381, w563, w650, w756, w831, w854] BT.lf) [5, w391, w412, w563, w650, w756, w831] (BT.nd BT.lf [5, w391, w413, w563, w650, w756, w831] BT.lf)) [5, w391, w430, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w491, w536, w686, w756, w862] BT.lf) [5, w391, w491, w553, w650, w854, w899] BT.lf) [5, w391, w491, w563, w650, w854, w899] (BT.nd BT.lf [5, w391, w491, w591, w733, w756, w831] BT.lf))))) [5, w391, w491, w593, w686, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w491, w686, w756, w831, w866] BT.lf) [5, w391, w491, w686, w756, w854, w862] BT.lf) [5, w391, w491, w686, w756, w862, w866] (BT.nd (BT.nd BT.lf [5, w391, w509, w563, w650, w756, w831] BT.lf) [5, w391, w520, w563, w650, w756, w831] BT.lf)) [5, w391, w525, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w530, w563, w650, w756, w831] BT.lf) [5, w391, w536, w563, w650, w756, w831] BT.lf) [5, w391, w536, w563, w650, w756, w862] (BT.nd BT.lf [5, w391, w536, w563, w650, w831, w899] BT.lf))) [5, w391, w536, w563, w686, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w536, w567, w650, w756, w831] BT.lf) [5, w391, w563, w586, w650, w756, w831] BT.lf) [5, w391, w563, w590, w593, w650, w831] (BT.nd BT.lf [5, w391, w563, w591, w650, w756, w831] BT.lf)) [5, w391, w563, w592, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w563, w593, w650, w756, w831] BT.lf) [5, w391, w563, w593, w650, w756, w862] BT.lf) [5, w391, w563, w593, w650, w831, w899] (BT.nd BT.lf [5, w391, w563, w593, w686, w756, w831] BT.lf)))) [5, w391, w563, w650, w670, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w563, w650, w756, w774, w831] BT.lf) [5, w391, w563, w650, w756, w831, w854] BT.lf) [5, w391, w563, w650, w756, w831, w866] (BT.nd (BT.nd BT.lf [5, w391, w563, w650, w756, w831, w885] BT.lf) [5, w391, w563, w650, w756, w831, w891] BT.lf)) [5, w391, w563, w650, w756, w854, w862] (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w563, w650, w756, w854, w899] BT.lf) [5, w391, w563, w650, w756, w862, w866] BT.lf) [5, w391, w563, w650, w831, w854, w899] (BT.nd BT.lf [5, w391, w563, w650, w854, w899] BT.lf))) [5, w391, w563, w686, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w391, w581, w650, w811, w854, w899] BT.lf) [5, w391, w593, w632, w650, w756, w831] BT.lf) [5, w440, w536, w622, w650, w756, w831] (BT.nd BT.lf [5, w441, w536, w622, w650, w756, w831] BT.lf)) [5, w457, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [5, w459, w491, w536, w650, w756, w862] BT.lf) [5, w459, w491, w593, w650, w756, w831] BT.lf) [5, w459, w491, w650, w756, w831, w866] (BT.nd BT.lf [5, w459, w491, w650, w756, w854, w862] BT.lf)))))))) [5, w459, w491, w650, w756, w862, w866] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w459, w536, w563, w650, w756, w831] BT.lf) [5, w459, w563, w593, w650, w756, w831] BT.lf) [5, w459, w563, w650, w756, w831, w854] (BT.nd (BT.nd BT.lf [5, w462, w536, w622, w650, w756, w831] BT.lf) [5, w463, w619, w650, w756, w831, w854] BT.lf)) [5, w491, w591, w627, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w491, w593, w632, w650, w756, w831] BT.lf) [5, w509, w581, w622, w650, w756, w831] BT.lf) [5, w536, w546, w622, w650, w756, w831] (BT.nd BT.lf [5, w536, w553, w622, w650, w756, w831] BT.lf))) [5, w536, w556, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w536, w563, w622, w650, w756, w831] BT.lf) [5, w536, w563, w632, w650, w756, w831] BT.lf) [5, w536, w573, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [5, w536, w581, w622, w650, w756, w831] BT.lf) [5, w536, w585, w622, w650, w756, w831] BT.lf)) [5, w536, w587, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [5, w536, w622, w633, w650, w756, w831] BT.lf) [5, w536, w622, w650, w688, w756, w831] BT.lf) [5, w563, w593, w622, w650, w756, w831] (BT.nd BT.lf [5, w563, w593, w632, w650, w756, w831] BT.lf)))) [5, w563, w622, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [5, w563, w632, w650, w756, w831, w854] BT.lf) [5, w581, w619, w650, w756, w831, w854] BT.lf) [5, w581, w622, w650, w756, w831, w885] (BT.nd (BT.nd BT.lf [5, w593, w632, w650, w756, w831] BT.lf) [5, w619, w635, w650, w756, w831, w854] BT.lf)) [6, w3, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w8, w252, w391, w491, w650, w756, w831] BT.lf) [6, w8, w290, w391, w491, w650, w756, w831] BT.lf) [6, w8, w290, w491, w622, w650, w756, w831] (BT.nd BT.lf [6, w8, w391, w491, w581, w650, w756, w831] BT.lf))) [6, w11, w208, w290, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w12, w290, w391, w491, w650, w756, w831] BT.lf) [6, w14, w208, w252, w391, w491, w650, w831] BT.lf) [6, w15, w208, w391, w563, w650, w756] (BT.nd BT.lf [6, w15, w208, w391, w563, w650, w756, w831] BT.lf)) [6, w15, w290, w536, w622, w650, w756] (BT.nd (BT.nd (BT.nd BT.lf [6, w15, w290, w536, w622, w650, w756, w831] BT.lf) [6, w22, w290, w391, w491, w650, w756, w831] BT.lf) [6, w25, w208, w391, w581, w650, w756, w831] (BT.nd BT.lf [6, w27, w290, w391, w491, w650, w756, w854] BT.lf))))) [6, w28, w208, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w28, w208, w391, w563, w650, w831] BT.lf) [6, w28, w290, w536, w622, w650, w756, w831] BT.lf) [6, w28, w290, w536, w622, w650, w831] (BT.nd (BT.nd BT.lf [6, w35, w290, w391, w491, w650, w756, w831] BT.lf) [6, w37, w208, w391, w491, w650, w756, w831] BT.lf)) [6, w39, w208, w290, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w40, w208, w290, w491, w650, w756, w831] BT.lf) [6, w42, w208, w290, w391, w650, w756, w831] BT.lf) [6, w44, w208, w290, w391, w491, w650, w831] (BT.nd BT.lf [6, w46, w208, w391, w563, w650, w756, w831] BT.lf))) [6, w46, w208, w391, w563, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w46, w290, w536, w622, w650, w756, w831] BT.lf) [6, w46, w290, w536, w622, w756, w831] BT.lf) [6, w49, w290, w536, w622, w650, w756, w831] (BT.nd BT.lf [6, w49, w290, w536, w650, w756, w831] BT.lf)) [6, w53, w208, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w53, w208, w391, w650, w756, w831] BT.lf) [6, w54, w290, w536, w622, w650, w756, w831] BT.lf) [6, w54, w290, w622, w650, w756, w831] (BT.nd BT.lf [6, w55, w60, w391, w491, w650, w756, w831] BT.lf)))) [6, w55, w64, w290, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w55, w252, w391, w491, w650, w756, w831] BT.lf) [6, w55, w290, w391, w491, w650, w756, w831] BT.lf) [6, w55, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w55, w391, w491, w581, w650, w756, w831] BT.lf) [6, w56, w290, w391, w491, w650, w756, w831] BT.lf)) [6, w57, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w58, w290, w391, w491, w650, w756, w831] BT.lf) [6, w59, w208, w391, w491, w650, w756, w831] BT.lf) [6, w60, w64, w208, w491, w650, w756, w831] (BT.nd BT.lf [6, w60, w208, w391, w491, w650, w756, w831] BT.lf))) [6, w60, w208, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w60, w391, w491, w536, w650, w756, w831] BT.lf) [6, w60, w391, w491, w650, w756, w831, w854] BT.lf) [6, w61, w208, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w62, w208, w391, w491, w650, w756, w831] BT.lf)) [6, w63, w208, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w64, w208, w252, w491, w650, w756, w831] BT.lf) [6, w64, w208, w290, w491, w650, w756, w831] BT.lf) [6, w64, w208, w491, w581, w650, w756, w831] (BT.nd BT.lf [6, w64, w290, w491, w536, w650, w756, w831] BT.lf)))))) [6, w64, w290, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w65, w208, w290, w491, w650, w756, w831] BT.lf) [6, w66, w208, w290, w491, w650, w756, w831] BT.lf) [6, w67, w208, w290, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w69, w208, w290, w391, w491, w756, w831] BT.lf) [6, w70, w208, w290, w391, w491, w756, w831] BT.lf)) [6, w72, w208, w290, w391, w491, w650, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w74, w290, w391, w491, w650, w756, w831] BT.lf) [6, w75, w208, w391, w563, w650, w756, w831] BT.lf) [6, w75, w290, w536, w622, w650, w756, w831] (BT.nd BT.lf [6, w77, w208, w290, w391, w491, w650, w756] BT.lf))) [6, w79, w208, w290, w391, w491, w650, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w80, w208, w290, w391, w491, w650, w756] BT.lf) [6, w85, w290, w391, w491, w650, w756, w831] BT.lf) [6, w86, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w88, w208, w391, w491, w650, w756, w831] BT.lf) [6, w89, w208, w391, w491, w650, w756, w831] BT.lf)) [6, w90, w290, w391, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w91, w208, w290, w391, w650, w756, w831] BT.lf) [6, w93, w208, w290, w391, w491, w756, w831] BT.lf) [6, w94, w208, w290, w391, w491, w756, w831] (BT.nd BT.lf [6, w96, w208, w290, w391, w491, w650, w831] BT.lf)))) [6, w98, w208, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w98, w208, w563, w650, w756, w831] BT.lf) [6, w98, w290, w536, w622, w650, w756, w831] BT.lf) [6, w105, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w106, w252, w391, w491, w650, w756, w831] BT.lf) [6, w106, w290, w391, w491, w650, w756, w831] BT.lf)) [6, w107, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w109, w208, w252, w491, w650, w756, w831] BT.lf) [6, w109, w208, w290, w491, w650, w756, w831] BT.lf) [6, w110, w208, w290, w491, w650, w756, w831] (BT.nd BT.lf [6, w112, w208, w252, w391, w650, w756, w831] BT.lf))) [6, w112, w208, w290, w391, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w114, w208, w252, w391, w491, w756, w831] BT.lf) [6, w114, w208, w290, w391, w491, w756, w831] BT.lf) [6, w115, w208, w252, w391, w491, w650, w831] (BT.nd BT.lf [6, w117, w208, w391, w563, w650, w756, w831] BT.lf)) [6, w117, w290, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w117, w536, w622, w650, w756, w831] BT.lf) [6, w119, w208, w252, w391, w491, w650, w756] BT.lf) [6, w119, w208, w290, w391, w491, w650, w756] (BT.nd BT.lf [6, w120, w208, w391, w563, w650, w756, w831] BT.lf))))) [6, w125, w208, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w126, w208, w391, w491, w650, w756, w831] BT.lf) [6, w127, w208, w391, w491, w650, w756, w831] BT.lf) [6, w129, w208, w290, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w130, w208, w290, w622, w650, w756, w831] BT.lf) [6, w134, w208, w391, w563, w650, w756, w831] BT.lf)) [6, w134, w290, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w134, w391, w563, w650, w756, w831] BT.lf) [6, w136, w208, w290, w391, w491, w650, w756] BT.lf) [6, w140, w208, w290, w391, w650, w756, w831] (BT.nd BT.lf [6, w146, w208, w391, w563, w650, w756, w831] BT.lf))) [6, w148, w208, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w148, w290, w536, w622, w650, w756, w831] BT.lf) [6, w149, w290, w391, w491, w650, w756, w831] BT.lf) [6, w150, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w151, w208, w391, w491, w650, w756, w831] BT.lf)) [6, w156, w208, w290, w491, w709, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w156, w208, w290, w618, w650, w756, w831] BT.lf) [6, w156, w208, w391, w563, w650, w756, w831] BT.lf) [6, w156, w290, w391, w491, w650, w756, w850] (BT.nd BT.lf [6, w156, w290, w536, w622, w650, w756, w831] BT.lf)))) [6, w156, w343, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w157, w290, w391, w491, w650, w756, w831] BT.lf) [6, w158, w208, w290, w491, w650, w756, w831] BT.lf) [6, w159, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w160, w208, w290, w491, w650, w756, w831] BT.lf) [6, w161, w290, w391, w491, w650, w756, w831] BT.lf)) [6, w166, w208, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w166, w290, w536, w622, w650, w756, w831] BT.lf) [6, w167, w290, w391, w491, w650, w756, w831] BT.lf) [6, w168, w208, w391, w563, w650, w756, w831] (BT.nd BT.lf [6, w170, w290, w536, w622, w650, w756, w831] BT.lf))) [6, w173, w208, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w173, w290, w381, w491, w650, w756, w831] BT.lf) [6, w173, w290, w391, w491, w650, w756, w850] BT.lf) [6, w173, w290, w391, w505, w650, w756, w831] (BT.nd BT.lf [6, w173, w290, w536, w622, w650, w756, w831] BT.lf)) [6, w173, w322, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w174, w290, w391, w491, w650, w756, w831] BT.lf) [6, w175, w290, w391, w491, w650, w756, w831] BT.lf) [6, w176, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w178, w290, w391, w491, w650, w756, w831] BT.lf))))))) [6, w178, w290, w491, w650, w701, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w179, w290, w391, w491, w650, w756, w831] BT.lf) [6, w179, w290, w391, w491, w704, w756, w831] BT.lf) [6, w180, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w180, w290, w391, w491, w650, w756, w831] BT.lf) [6, w180, w290, w491, w622, w650, w756, w831] BT.lf)) [6, w180, w345, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w180, w391, w491, w581, w650, w756, w831] BT.lf) [6, w181, w290, w391, w491, w650, w756, w831] BT.lf) [6, w183, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w183, w290, w491, w622, w650, w756, w831] BT.lf))) [6, w185, w208, w391, w491, w553, w650, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w185, w208, w391, w563, w650, w756, w831] BT.lf) [6, w185, w290, w381, w491, w650, w756, w831] BT.lf) [6, w185, w290, w391, w505, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w185, w290, w536, w622, w650, w756, w831] BT.lf) [6, w186, w290, w391, w491, w650, w756, w831] BT.lf)) [6, w187, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w189, w290, w391, w491, w650, w756, w831] BT.lf) [6, w190, w252, w391, w491, w650, w756, w831] BT.lf) [6, w190, w267, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w190, w290, w391, w491, w650, w756, w831] BT.lf)))) [6, w190, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w190, w290, w491, w650, w712, w756, w831] BT.lf) [6, w190, w391, w491, w581, w650, w756, w831] BT.lf) [6, w191, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w193, w290, w391, w491, w650, w756, w831] BT.lf) [6, w193, w290, w491, w622, w650, w756, w831] BT.lf)) [6, w194, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w194, w275, w391, w491, w650, w756, w831] BT.lf) [6, w194, w290, w391, w491, w650, w756, w831] BT.lf) [6, w194, w290, w491, w622, w650, w756, w831] (BT.nd BT.lf [6, w194, w391, w491, w581, w650, w756, w831] BT.lf))) [6, w195, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w196, w290, w391, w491, w650, w756, w831] BT.lf) [6, w197, w290, w391, w491, w650, w756, w831] BT.lf) [6, w198, w208, w391, w563, w650, w756, w831] (BT.nd BT.lf [6, w198, w290, w536, w622, w650, w756, w831] BT.lf)) [6, w199, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w204, w290, w391, w491, w650, w756, w831] BT.lf) [6, w206, w290, w391, w491, w650, w756, w831] BT.lf) [6, w207, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w208, w391, w563, w650, w756, w831] BT.lf))))) [6, w208, w232, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w234, w391, w563, w650, w756, w831] BT.lf) [6, w208, w235, w391, w491, w650, w756, w831] BT.lf) [6, w208, w236, w290, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w239, w391, w563, w650, w756, w831] BT.lf) [6, w208, w241, w391, w563, w650, w756, w831] BT.lf)) [6, w208, w244, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w246, w391, w563, w650, w756, w831] BT.lf) [6, w208, w247, w391, w491, w650, w756, w831] BT.lf) [6, w208, w251, w391, w563, w650, w756, w831] (BT.nd BT.lf [6, w208, w252, w381, w491, w650, w756, w831] BT.lf))) [6, w208, w252, w391, w491, w518, w650, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w756, w831] BT.lf) [6, w208, w252, w391, w491, w650, w756, w839] BT.lf) [6, w208, w252, w391, w491, w650, w756, w850] (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w756, w855] BT.lf)) [6, w208, w252, w391, w491, w650, w756, w858] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w756, w860] BT.lf) [6, w208, w252, w391, w491, w650, w756, w862] BT.lf) [6, w208, w252, w391, w491, w650, w756, w878] (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w756, w879] BT.lf)))) [6, w208, w252, w391, w491, w650, w777, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w788, w831] BT.lf) [6, w208, w252, w391, w491, w650, w796, w831] BT.lf) [6, w208, w252, w391, w491, w650, w800, w831] (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w806, w831] BT.lf) [6, w208, w252, w391, w491, w650, w809, w831] BT.lf)) [6, w208, w252, w391, w491, w650, w821, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w831, w899] BT.lf) [6, w208, w252, w391, w491, w650, w854, w899] BT.lf) [6, w208, w252, w391, w491, w650, w862, w899] (BT.nd BT.lf [6, w208, w252, w391, w491, w650, w863, w899] BT.lf))) [6, w208, w252, w391, w491, w650, w881, w899] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w657, w756, w831] BT.lf) [6, w208, w252, w391, w491, w674, w756, w831] BT.lf) [6, w208, w252, w391, w491, w677, w756, w831] (BT.nd BT.lf [6, w208, w252, w391, w491, w685, w756, w831] BT.lf)) [6, w208, w252, w391, w491, w686, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w686, w756, w862] BT.lf) [6, w208, w252, w391, w491, w686, w831, w899] BT.lf) [6, w208, w252, w391, w491, w704, w756, w831] (BT.nd BT.lf [6, w208, w252, w391, w491, w709, w756, w831] BT.lf)))))) [6, w208, w252, w391, w491, w723, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w491, w726, w756, w831] BT.lf) [6, w208, w252, w391, w500, w650, w756, w831] BT.lf) [6, w208, w252, w391, w505, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w537, w650, w756, w831] BT.lf) [6, w208, w252, w391, w549, w650, w756, w831] BT.lf)) [6, w208, w252, w391, w562, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w563, w650, w756, w831] BT.lf) [6, w208, w252, w391, w563, w650, w756, w862] BT.lf) [6, w208, w252, w391, w563, w650, w831, w899] (BT.nd BT.lf [6, w208, w252, w391, w563, w686, w756, w831] BT.lf))) [6, w208, w252, w391, w618, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w391, w650, w725, w756, w831] BT.lf) [6, w208, w252, w406, w491, w650, w756, w831] BT.lf) [6, w208, w252, w417, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w252, w443, w491, w650, w756, w831] BT.lf)) [6, w208, w252, w445, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w449, w491, w650, w756, w831] BT.lf) [6, w208, w252, w458, w491, w650, w756, w831] BT.lf) [6, w208, w252, w459, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w252, w459, w491, w650, w756, w862] BT.lf)))) [6, w208, w252, w459, w491, w650, w831, w899] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w459, w491, w686, w756, w831] BT.lf) [6, w208, w252, w459, w563, w650, w756, w831] BT.lf) [6, w208, w252, w491, w600, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w252, w491, w607, w650, w756, w831] BT.lf) [6, w208, w252, w491, w615, w650, w756, w831] BT.lf)) [6, w208, w252, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w491, w622, w650, w756, w862] BT.lf) [6, w208, w252, w491, w622, w650, w831, w899] BT.lf) [6, w208, w252, w491, w622, w686, w756, w831] (BT.nd BT.lf [6, w208, w252, w491, w632, w650, w756, w831] BT.lf))) [6, w208, w252, w491, w650, w701, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w252, w491, w650, w707, w756, w831] BT.lf) [6, w208, w252, w536, w622, w650, w756, w831] BT.lf) [6, w208, w252, w563, w622, w650, w756, w831] (BT.nd BT.lf [6, w208, w252, w563, w632, w650, w756, w831] BT.lf)) [6, w208, w252, w622, w650, w756, w831, w881] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w253, w391, w491, w650, w756, w831] BT.lf) [6, w208, w254, w290, w391, w491, w650, w831] BT.lf) [6, w208, w255, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w256, w391, w491, w650, w756, w831] BT.lf))))) [6, w208, w257, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w258, w391, w491, w650, w756, w831] BT.lf) [6, w208, w259, w391, w491, w650, w756, w831] BT.lf) [6, w208, w260, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w261, w391, w491, w650, w756, w831] BT.lf) [6, w208, w262, w391, w491, w650, w756, w831] BT.lf)) [6, w208, w263, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w263, w491, w622, w650, w756, w831] BT.lf) [6, w208, w264, w391, w491, w650, w756, w831] BT.lf) [6, w208, w265, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w266, w391, w491, w650, w756, w831] BT.lf))) [6, w208, w266, w391, w491, w650, w800, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w267, w391, w491, w650, w756, w831] BT.lf) [6, w208, w267, w391, w491, w650, w831, w899] BT.lf) [6, w208, w267, w459, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w267, w491, w622, w650, w756, w831] BT.lf)) [6, w208, w268, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w269, w391, w491, w650, w756, w831] BT.lf) [6, w208, w269, w391, w491, w650, w806, w831] BT.lf) [6, w208, w270, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w270, w391, w491, w650, w809, w831] BT.lf)))) [6, w208, w271, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w271, w391, w491, w650, w831, w899] BT.lf) [6, w208, w271, w391, w563, w650, w756, w831] BT.lf) [6, w208, w271, w460, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w271, w491, w622, w650, w756, w831] BT.lf) [6, w208, w272, w391, w491, w650, w756, w831] BT.lf)) [6, w208, w273, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w273, w491, w622, w650, w756, w831] BT.lf) [6, w208, w274, w391, w491, w650, w756, w831] BT.lf) [6, w208, w274, w391, w491, w650, w821, w831] (BT.nd BT.lf [6, w208, w275, w391, w491, w650, w756, w831] BT.lf))) [6, w208, w275, w391, w491, w650, w831, w899] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w275, w391, w491, w686, w756, w831] BT.lf) [6, w208, w275, w491, w622, w650, w756, w831] BT.lf) [6, w208, w276, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w277, w391, w491, w650, w756, w831] BT.lf)) [6, w208, w278, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w279, w391, w563, w650, w756, w831] BT.lf) [6, w208, w280, w391, w491, w650, w756, w831] BT.lf) [6, w208, w285, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w285, w391, w491, w650, w756, w862] BT.lf))))))))) [6, w208, w285, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w286, w391, w491, w650, w756, w831] BT.lf) [6, w208, w287, w391, w491, w650, w756, w831] BT.lf) [6, w208, w288, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w289, w391, w491, w650, w756, w831] BT.lf) [6, w208, w290, w368, w491, w650, w756, w831] BT.lf)) [6, w208, w290, w374, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w379, w505, w650, w756, w831] BT.lf) [6, w208, w290, w380, w491, w650, w756, w831] BT.lf) [6, w208, w290, w381, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w381, w619, w650, w756, w831] BT.lf))) [6, w208, w290, w383, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w385, w491, w650, w756, w831] BT.lf) [6, w208, w290, w387, w491, w650, w756, w831] BT.lf) [6, w208, w290, w389, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w390, w491, w650, w756, w831] BT.lf) [6, w208, w290, w391, w490, w650, w756, w831] BT.lf)) [6, w208, w290, w391, w491, w590, w650, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w648, w756, w831] BT.lf) [6, w208, w290, w391, w491, w650, w744, w756] BT.lf) [6, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w839] BT.lf)))) [6, w208, w290, w391, w491, w650, w756, w841] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w842] BT.lf) [6, w208, w290, w391, w491, w650, w756, w844] BT.lf) [6, w208, w290, w391, w491, w650, w756, w845] (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w847] BT.lf) [6, w208, w290, w391, w491, w650, w756, w850] BT.lf)) [6, w208, w290, w391, w491, w650, w756, w855] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w857] BT.lf) [6, w208, w290, w391, w491, w650, w756, w858] BT.lf) [6, w208, w290, w391, w491, w650, w756, w860] (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w862] BT.lf))) [6, w208, w290, w391, w491, w650, w756, w865] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w868] BT.lf) [6, w208, w290, w391, w491, w650, w756, w869] BT.lf) [6, w208, w290, w391, w491, w650, w756, w877] (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w878] BT.lf)) [6, w208, w290, w391, w491, w650, w756, w879] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w756, w880] BT.lf) [6, w208, w290, w391, w491, w650, w756, w883] BT.lf) [6, w208, w290, w391, w491, w650, w756, w887] (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w761, w831] BT.lf))))) [6, w208, w290, w391, w491, w650, w765, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w766, w831] BT.lf) [6, w208, w290, w391, w491, w650, w768, w831] BT.lf) [6, w208, w290, w391, w491, w650, w769, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w771, w831] BT.lf) [6, w208, w290, w391, w491, w650, w779, w831] BT.lf)) [6, w208, w290, w391, w491, w650, w781, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w782, w831] BT.lf) [6, w208, w290, w391, w491, w650, w784, w831] BT.lf) [6, w208, w290, w391, w491, w650, w792, w831] (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w793, w831] BT.lf))) [6, w208, w290, w391, w491, w650, w795, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w800, w831] BT.lf) [6, w208, w290, w391, w491, w650, w805, w831] BT.lf) [6, w208, w290, w391, w491, w650, w806, w831] (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w806, w878] BT.lf)) [6, w208, w290, w391, w491, w650, w809, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w810, w831] BT.lf) [6, w208, w290, w391, w491, w650, w816, w831] BT.lf) [6, w208, w290, w391, w491, w650, w821, w831] (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w822, w831] BT.lf)))) [6, w208, w290, w391, w491, w650, w827, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w650, w829, w831] BT.lf) [6, w208, w290, w391, w491, w657, w756, w831] BT.lf) [6, w208, w290, w391, w491, w659, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w660, w756, w831] BT.lf) [6, w208, w290, w391, w491, w662, w756, w831] BT.lf)) [6, w208, w290, w391, w491, w663, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w674, w756, w831] BT.lf) [6, w208, w290, w391, w491, w675, w756, w831] BT.lf) [6, w208, w290, w391, w491, w677, w756, w831] (BT.nd BT.lf [6, w208, w290, w391, w491, w678, w756, w831] BT.lf))) [6, w208, w290, w391, w491, w685, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w686, w756, w831] BT.lf) [6, w208, w290, w391, w491, w686, w756, w862] BT.lf) [6, w208, w290, w391, w491, w686, w831, w899] (BT.nd BT.lf [6, w208, w290, w391, w491, w695, w756, w831] BT.lf)) [6, w208, w290, w391, w491, w696, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w703, w756, w831] BT.lf) [6, w208, w290, w391, w491, w704, w756, w831] BT.lf) [6, w208, w290, w391, w491, w709, w756, w831] (BT.nd BT.lf [6, w208, w290, w391, w491, w709, w800, w831] BT.lf)))))) [6, w208, w290, w391, w491, w711, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w716, w756, w831] BT.lf) [6, w208, w290, w391, w491, w722, w756, w831] BT.lf) [6, w208, w290, w391, w491, w723, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w723, w756, w879] BT.lf) [6, w208, w290, w391, w491, w726, w756, w831] BT.lf)) [6, w208, w290, w391, w491, w726, w809, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w491, w727, w756, w831] BT.lf) [6, w208, w290, w391, w491, w733, w756, w831] BT.lf) [6, w208, w290, w391, w491, w743, w756, w831] (BT.nd BT.lf [6, w208, w290, w391, w491, w748, w756, w831] BT.lf))) [6, w208, w290, w391, w499, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w500, w650, w756, w831] BT.lf) [6, w208, w290, w391, w502, w650, w756, w831] BT.lf) [6, w208, w290, w391, w503, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w504, w650, w756, w831] BT.lf) [6, w208, w290, w391, w505, w650, w756, w831] BT.lf)) [6, w208, w290, w391, w513, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w514, w650, w756, w831] BT.lf) [6, w208, w290, w391, w537, w650, w756, w831] BT.lf) [6, w208, w290, w391, w538, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w391, w549, w650, w756, w831] BT.lf)))) [6, w208, w290, w391, w550, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w562, w650, w756, w831] BT.lf) [6, w208, w290, w391, w563, w650, w756, w831] BT.lf) [6, w208, w290, w391, w563, w650, w756, w862] (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w563, w650, w831, w899] BT.lf) [6, w208, w290, w391, w563, w686, w756, w831] BT.lf)) [6, w208, w290, w391, w603, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w610, w650, w756, w831] BT.lf) [6, w208, w290, w391, w618, w650, w756, w831] BT.lf) [6, w208, w290, w391, w618, w650, w800, w831] (BT.nd BT.lf [6, w208, w290, w391, w618, w709, w756, w831] BT.lf))) [6, w208, w290, w391, w619, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w391, w650, w720, w756, w831] BT.lf) [6, w208, w290, w391, w650, w725, w756, w831] BT.lf) [6, w208, w290, w391, w650, w725, w821, w831] (BT.nd BT.lf [6, w208, w290, w391, w650, w746, w756, w831] BT.lf)) [6, w208, w290, w391, w728, w756, w881, w894] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w392, w491, w650, w756, w831] BT.lf) [6, w208, w290, w393, w491, w650, w756, w831] BT.lf) [6, w208, w290, w395, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w397, w491, w650, w756, w831] BT.lf))))) [6, w208, w290, w400, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w402, w491, w650, w756, w831] BT.lf) [6, w208, w290, w403, w491, w650, w756, w831] BT.lf) [6, w208, w290, w405, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w406, w491, w650, w756, w831] BT.lf) [6, w208, w290, w414, w491, w650, w756, w831] BT.lf)) [6, w208, w290, w415, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w416, w491, w650, w756, w831] BT.lf) [6, w208, w290, w417, w491, w650, w756, w831] BT.lf) [6, w208, w290, w422, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w423, w491, w650, w756, w831] BT.lf))) [6, w208, w290, w442, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w443, w491, w650, w756, w831] BT.lf) [6, w208, w290, w444, w491, w650, w756, w831] BT.lf) [6, w208, w290, w445, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w449, w491, w650, w756, w831] BT.lf)) [6, w208, w290, w450, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w458, w491, w650, w756, w831] BT.lf) [6, w208, w290, w459, w491, w650, w756, w831] BT.lf) [6, w208, w290, w459, w491, w650, w756, w862] (BT.nd BT.lf [6, w208, w290, w459, w491, w650, w831, w899] BT.lf)))) [6, w208, w290, w459, w491, w686, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w459, w563, w650, w756, w831] BT.lf) [6, w208, w290, w460, w491, w650, w756, w831] BT.lf) [6, w208, w290, w469, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w483, w622, w650, w756, w831] BT.lf) [6, w208, w290, w491, w597, w712, w756, w831] BT.lf)) [6, w208, w290, w491, w597, w749, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w598, w650, w756, w831] BT.lf) [6, w208, w290, w491, w599, w650, w756, w831] BT.lf) [6, w208, w290, w491, w600, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w491, w600, w650, w756, w878] BT.lf))) [6, w208, w290, w491, w600, w650, w806, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w601, w650, w756, w831] BT.lf) [6, w208, w290, w491, w602, w650, w756, w831] BT.lf) [6, w208, w290, w491, w606, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w491, w607, w650, w756, w831] BT.lf)) [6, w208, w290, w491, w607, w650, w756, w879] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w607, w723, w756, w831] BT.lf) [6, w208, w290, w491, w608, w650, w756, w831] BT.lf) [6, w208, w290, w491, w609, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w491, w612, w650, w756, w831] BT.lf))))))) [6, w208, w290, w491, w614, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w615, w650, w756, w831] BT.lf) [6, w208, w290, w491, w615, w650, w809, w831] BT.lf) [6, w208, w290, w491, w615, w726, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w616, w650, w756, w831] BT.lf) [6, w208, w290, w491, w617, w650, w756, w831] BT.lf)) [6, w208, w290, w491, w619, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w620, w650, w756, w831] BT.lf) [6, w208, w290, w491, w621, w650, w756, w831] BT.lf) [6, w208, w290, w491, w622, w650, w744, w756] (BT.nd BT.lf [6, w208, w290, w491, w622, w650, w756, w831] BT.lf))) [6, w208, w290, w491, w622, w650, w756, w850] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w622, w650, w756, w862] BT.lf) [6, w208, w290, w491, w622, w650, w756, w878] BT.lf) [6, w208, w290, w491, w622, w650, w756, w879] (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w622, w650, w800, w831] BT.lf) [6, w208, w290, w491, w622, w650, w806, w831] BT.lf)) [6, w208, w290, w491, w622, w650, w809, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w622, w650, w816, w831] BT.lf) [6, w208, w290, w491, w622, w650, w821, w831] BT.lf) [6, w208, w290, w491, w622, w686, w756, w831] (BT.nd BT.lf [6, w208, w290, w491, w622, w704, w756, w831] BT.lf)))) [6, w208, w290, w491, w622, w709, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w622, w723, w756, w831] BT.lf) [6, w208, w290, w491, w622, w726, w756, w831] BT.lf) [6, w208, w290, w491, w622, w743, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w622, w748, w756, w831] BT.lf) [6, w208, w290, w491, w627, w650, w756, w831] BT.lf)) [6, w208, w290, w491, w632, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w650, w700, w756, w831] BT.lf) [6, w208, w290, w491, w650, w701, w756, w831] BT.lf) [6, w208, w290, w491, w650, w702, w756, w831] (BT.nd BT.lf [6, w208, w290, w491, w650, w707, w756, w831] BT.lf))) [6, w208, w290, w491, w650, w707, w821, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w650, w708, w756, w831] BT.lf) [6, w208, w290, w491, w650, w710, w756, w831] BT.lf) [6, w208, w290, w491, w650, w715, w756, w831] (BT.nd BT.lf [6, w208, w290, w491, w650, w740, w756, w831] BT.lf)) [6, w208, w290, w491, w650, w742, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w491, w650, w745, w756, w831] BT.lf) [6, w208, w290, w491, w650, w747, w756, w831] BT.lf) [6, w208, w290, w496, w622, w650, w756, w831] (BT.nd BT.lf [6, w208, w290, w501, w622, w650, w756, w831] BT.lf))))) [6, w208, w290, w505, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w505, w650, w712, w756, w831] BT.lf) [6, w208, w290, w515, w622, w650, w756, w831] BT.lf) [6, w208, w290, w524, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w290, w533, w622, w650, w756, w831] BT.lf) [6, w208, w290, w536, w622, w650, w756, w831] BT.lf)) [6, w208, w290, w563, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w563, w632, w650, w756, w831] BT.lf) [6, w208, w290, w576, w622, w650, w756, w831] BT.lf) [6, w208, w290, w613, w622, w650, w756, w881] (BT.nd BT.lf [6, w208, w290, w618, w622, w650, w756, w831] BT.lf))) [6, w208, w290, w619, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w619, w650, w756, w831, w854] BT.lf) [6, w208, w290, w622, w650, w725, w756, w831] BT.lf) [6, w208, w290, w622, w650, w756, w808, w831] (BT.nd BT.lf [6, w208, w290, w622, w650, w756, w831, w881] BT.lf)) [6, w208, w290, w622, w650, w756, w831, w885] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w290, w622, w650, w756, w881, w894] BT.lf) [6, w208, w290, w622, w650, w756, w881, w899] BT.lf) [6, w208, w290, w650, w707, w725, w756, w831] (BT.nd BT.lf [6, w208, w290, w650, w725, w747, w756, w831] BT.lf)))) [6, w208, w291, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w292, w391, w491, w650, w756, w831] BT.lf) [6, w208, w294, w391, w491, w650, w756, w831] BT.lf) [6, w208, w295, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w296, w391, w491, w650, w756, w831] BT.lf) [6, w208, w297, w391, w491, w650, w756, w831] BT.lf)) [6, w208, w298, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w299, w391, w491, w650, w756, w831] BT.lf) [6, w208, w300, w391, w491, w650, w756, w831] BT.lf) [6, w208, w301, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w302, w391, w491, w650, w756, w831] BT.lf))) [6, w208, w303, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w303, w491, w622, w650, w756, w831] BT.lf) [6, w208, w304, w391, w491, w650, w756, w831] BT.lf) [6, w208, w307, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w309, w391, w491, w650, w756, w831] BT.lf)) [6, w208, w316, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w317, w391, w491, w650, w756, w831] BT.lf) [6, w208, w318, w391, w491, w650, w756, w831] BT.lf) [6, w208, w319, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w320, w391, w491, w650, w756, w831] BT.lf)))))) [6, w208, w321, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w322, w391, w491, w650, w756, w831] BT.lf) [6, w208, w322, w391, w505, w650, w756, w831] BT.lf) [6, w208, w322, w491, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w328, w391, w491, w650, w756, w831] BT.lf) [6, w208, w329, w391, w491, w650, w756, w831] BT.lf)) [6, w208, w330, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w331, w391, w491, w650, w756, w831] BT.lf) [6, w208, w332, w391, w491, w650, w756, w831] BT.lf) [6, w208, w333, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w333, w417, w491, w650, w756, w831] BT.lf))) [6, w208, w333, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w334, w391, w491, w650, w756, w831] BT.lf) [6, w208, w334, w491, w622, w650, w756, w831] BT.lf) [6, w208, w339, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w340, w391, w491, w650, w756, w831] BT.lf)) [6, w208, w341, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w342, w391, w491, w650, w756, w831] BT.lf) [6, w208, w343, w391, w491, w650, w756, w831] BT.lf) [6, w208, w343, w491, w622, w650, w756, w831] (BT.nd BT.lf [6, w208, w345, w391, w491, w650, w756, w831] BT.lf)))) [6, w208, w346, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w349, w391, w491, w686, w756, w831] BT.lf) [6, w208, w349, w391, w563, w650, w756, w831] BT.lf) [6, w208, w349, w459, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w357, w391, w491, w686, w756, w831] BT.lf) [6, w208, w357, w391, w563, w650, w756, w831] BT.lf)) [6, w208, w357, w459, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w361, w391, w563, w650, w756, w831] BT.lf) [6, w208, w363, w391, w563, w650, w756, w831] BT.lf) [6, w208, w367, w391, w563, w650, w756, w831] (BT.nd BT.lf [6, w208, w373, w391, w563, w650, w756, w831] BT.lf))) [6, w208, w379, w391, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w381, w463, w491, w650, w756, w831] BT.lf) [6, w208, w381, w491, w581, w650, w756, w831] BT.lf) [6, w208, w391, w391, w563, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w433, w563, w650, w756, w831] BT.lf)) [6, w208, w391, w435, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w436, w491, w650, w756, w831] BT.lf) [6, w208, w391, w437, w491, w650, w756, w831] BT.lf) [6, w208, w391, w438, w491, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w439, w491, w650, w756, w831] BT.lf))))) [6, w208, w391, w440, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w441, w491, w650, w756, w831] BT.lf) [6, w208, w391, w447, w491, w650, w756, w831] BT.lf) [6, w208, w391, w452, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w391, w454, w491, w650, w756, w831] BT.lf) [6, w208, w391, w456, w491, w650, w756, w831] BT.lf)) [6, w208, w391, w459, w491, w650, w756, w862] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w459, w563, w650, w756, w831] BT.lf) [6, w208, w391, w462, w491, w650, w756, w831] BT.lf) [6, w208, w391, w462, w491, w650, w800, w831] (BT.nd BT.lf [6, w208, w391, w462, w491, w709, w756, w831] BT.lf))) [6, w208, w391, w462, w618, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w463, w491, w650, w756, w831] BT.lf) [6, w208, w391, w465, w491, w650, w756, w831] BT.lf) [6, w208, w391, w466, w491, w650, w756, w862] (BT.nd BT.lf [6, w208, w391, w466, w563, w650, w756, w831] BT.lf)) [6, w208, w391, w468, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w474, w563, w650, w756, w831] BT.lf) [6, w208, w391, w479, w563, w650, w756, w831] BT.lf) [6, w208, w391, w484, w563, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w488, w581, w650, w756, w831] BT.lf)))) [6, w208, w391, w491, w542, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w543, w650, w756, w831] BT.lf) [6, w208, w391, w491, w544, w650, w756, w831] BT.lf) [6, w208, w391, w491, w545, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w546, w650, w756, w831] BT.lf) [6, w208, w391, w491, w546, w650, w756, w878] BT.lf)) [6, w208, w391, w491, w546, w650, w806, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w547, w650, w756, w831] BT.lf) [6, w208, w391, w491, w548, w650, w756, w831] BT.lf) [6, w208, w391, w491, w552, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w553, w650, w756, w831] BT.lf))) [6, w208, w391, w491, w553, w650, w756, w887] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w553, w650, w831, w899] BT.lf) [6, w208, w391, w491, w553, w733, w756, w831] BT.lf) [6, w208, w391, w491, w554, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w555, w650, w756, w831] BT.lf)) [6, w208, w391, w491, w556, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w556, w650, w756, w879] BT.lf) [6, w208, w391, w491, w556, w723, w756, w831] BT.lf) [6, w208, w391, w491, w557, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w558, w650, w756, w831] BT.lf)))))))) [6, w208, w391, w491, w559, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w561, w650, w756, w831] BT.lf) [6, w208, w391, w491, w563, w650, w756, w831] BT.lf) [6, w208, w391, w491, w563, w650, w756, w862] (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w563, w650, w831, w899] BT.lf) [6, w208, w391, w491, w563, w686, w756, w831] BT.lf)) [6, w208, w391, w491, w565, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w567, w650, w756, w831] BT.lf) [6, w208, w391, w491, w568, w650, w756, w831] BT.lf) [6, w208, w391, w491, w569, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w571, w650, w756, w831] BT.lf))) [6, w208, w391, w491, w573, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w573, w650, w809, w831] BT.lf) [6, w208, w391, w491, w573, w726, w756, w831] BT.lf) [6, w208, w391, w491, w574, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w575, w650, w756, w831] BT.lf) [6, w208, w391, w491, w577, w650, w756, w831] BT.lf)) [6, w208, w391, w491, w578, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w579, w650, w756, w831] BT.lf) [6, w208, w391, w491, w580, w650, w756, w831] BT.lf) [6, w208, w391, w491, w581, w590, w650, w831] (BT.nd BT.lf [6, w208, w391, w491, w581, w650, w756, w831] BT.lf)))) [6, w208, w391, w491, w581, w650, w756, w850] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w581, w650, w756, w862] BT.lf) [6, w208, w391, w491, w581, w650, w756, w878] BT.lf) [6, w208, w391, w491, w581, w650, w756, w879] (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w581, w650, w756, w887] BT.lf) [6, w208, w391, w491, w581, w650, w800, w831] BT.lf)) [6, w208, w391, w491, w581, w650, w806, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w581, w650, w809, w831] BT.lf) [6, w208, w391, w491, w581, w650, w821, w831] BT.lf) [6, w208, w391, w491, w581, w686, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w581, w704, w756, w831] BT.lf))) [6, w208, w391, w491, w581, w709, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w581, w723, w756, w831] BT.lf) [6, w208, w391, w491, w581, w726, w756, w831] BT.lf) [6, w208, w391, w491, w581, w733, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w582, w650, w756, w831] BT.lf)) [6, w208, w391, w491, w585, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w587, w650, w756, w831] BT.lf) [6, w208, w391, w491, w589, w650, w756, w831] BT.lf) [6, w208, w391, w491, w633, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w634, w650, w756, w831] BT.lf))))) [6, w208, w391, w491, w650, w680, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w650, w682, w756, w831] BT.lf) [6, w208, w391, w491, w650, w684, w756, w831] BT.lf) [6, w208, w391, w491, w650, w686, w756, w862] (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w650, w688, w756, w831] BT.lf) [6, w208, w391, w491, w650, w688, w821, w831] BT.lf)) [6, w208, w391, w491, w650, w689, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w650, w690, w756, w831] BT.lf) [6, w208, w391, w491, w650, w692, w756, w862] BT.lf) [6, w208, w391, w491, w650, w717, w756, w831] (BT.nd BT.lf [6, w208, w391, w491, w650, w737, w756, w831] BT.lf))) [6, w208, w391, w491, w650, w738, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w491, w686, w756, w831, w862] BT.lf) [6, w208, w391, w491, w686, w756, w831, w863] BT.lf) [6, w208, w391, w491, w686, w756, w862] (BT.nd BT.lf [6, w208, w391, w497, w581, w650, w756, w831] BT.lf)) [6, w208, w391, w505, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w505, w585, w650, w756, w831] BT.lf) [6, w208, w391, w524, w581, w650, w756, w831] BT.lf) [6, w208, w391, w536, w563, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w540, w563, w650, w756, w831] BT.lf)))) [6, w208, w391, w553, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w560, w563, w650, w756, w831] BT.lf) [6, w208, w391, w563, w563, w650, w756, w831] BT.lf) [6, w208, w391, w563, w581, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w593, w650, w756, w831] BT.lf) [6, w208, w391, w563, w622, w650, w756, w831] BT.lf)) [6, w208, w391, w563, w632, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w638, w650, w756, w831] BT.lf) [6, w208, w391, w563, w643, w650, w756, w831] BT.lf) [6, w208, w391, w563, w650, w650, w756, w831] (BT.nd BT.lf [6, w208, w391, w563, w650, w673, w756, w831] BT.lf))) [6, w208, w391, w563, w650, w686, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w650, w692, w756, w831] BT.lf) [6, w208, w391, w563, w650, w712, w756, w831] BT.lf) [6, w208, w391, w563, w650, w728, w756, w831] (BT.nd BT.lf [6, w208, w391, w563, w650, w736, w756, w831] BT.lf)) [6, w208, w391, w563, w650, w750, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w650, w756, w756, w831] BT.lf) [6, w208, w391, w563, w650, w756, w778, w831] BT.lf) [6, w208, w391, w563, w650, w756, w789, w831] (BT.nd BT.lf [6, w208, w391, w563, w650, w756, w801, w831] BT.lf)))))) [6, w208, w391, w563, w650, w756, w811, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w650, w756, w823, w831] BT.lf) [6, w208, w391, w563, w650, w756, w831] BT.lf) [6, w208, w391, w563, w650, w756, w831, w831] (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w650, w756, w831, w854] BT.lf) [6, w208, w391, w563, w650, w756, w831, w862] BT.lf)) [6, w208, w391, w563, w650, w756, w831, w863] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w650, w756, w831, w873] BT.lf) [6, w208, w391, w563, w650, w756, w831, w881] BT.lf) [6, w208, w391, w563, w650, w756, w831, w888] (BT.nd BT.lf [6, w208, w391, w563, w650, w756, w831, w894] BT.lf))) [6, w208, w391, w563, w650, w756, w831, w899] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w563, w650, w756, w862] BT.lf) [6, w208, w391, w563, w650, w831, w899] BT.lf) [6, w208, w391, w563, w686, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w391, w581, w611, w650, w756, w831] BT.lf) [6, w208, w391, w581, w618, w650, w756, w831] BT.lf)) [6, w208, w391, w581, w650, w721, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w581, w650, w725, w756, w831] BT.lf) [6, w208, w391, w581, w650, w756, w808, w831] BT.lf) [6, w208, w391, w581, w650, w756, w811, w831] (BT.nd BT.lf [6, w208, w391, w581, w650, w811, w823, w831] BT.lf)))) [6, w208, w391, w581, w650, w811, w831, w899] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w391, w618, w634, w650, w756, w831] BT.lf) [6, w208, w391, w650, w688, w725, w756, w831] BT.lf) [6, w208, w391, w650, w725, w738, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w417, w491, w581, w650, w756, w831] BT.lf) [6, w208, w440, w491, w622, w650, w756, w831] BT.lf)) [6, w208, w445, w491, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w459, w491, w563, w650, w756, w831] BT.lf) [6, w208, w459, w491, w581, w650, w756, w831] BT.lf) [6, w208, w459, w491, w650, w756, w831, w862] (BT.nd BT.lf [6, w208, w459, w491, w650, w756, w831, w863] BT.lf))) [6, w208, w459, w491, w650, w756, w862] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w459, w563, w650, w756, w831] BT.lf) [6, w208, w462, w491, w622, w650, w756, w831] BT.lf) [6, w208, w474, w581, w622, w650, w756, w831] (BT.nd BT.lf [6, w208, w491, w546, w600, w650, w756, w831] BT.lf)) [6, w208, w491, w546, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w491, w553, w622, w650, w756, w831] BT.lf) [6, w208, w491, w553, w627, w650, w756, w831] BT.lf) [6, w208, w491, w556, w607, w650, w756, w831] (BT.nd BT.lf [6, w208, w491, w556, w622, w650, w756, w831] BT.lf))))) [6, w208, w491, w563, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w491, w563, w632, w650, w756, w831] BT.lf) [6, w208, w491, w573, w615, w650, w756, w831] BT.lf) [6, w208, w491, w573, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w208, w491, w581, w600, w650, w756, w831] BT.lf) [6, w208, w491, w581, w607, w650, w756, w831] BT.lf)) [6, w208, w491, w581, w615, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w491, w581, w622, w650, w756, w831] BT.lf) [6, w208, w491, w581, w627, w650, w756, w831] BT.lf) [6, w208, w491, w581, w650, w701, w756, w831] (BT.nd BT.lf [6, w208, w491, w581, w650, w707, w756, w831] BT.lf))) [6, w208, w491, w622, w633, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w491, w622, w650, w688, w756, w831] BT.lf) [6, w208, w491, w650, w688, w707, w756, w831] BT.lf) [6, w208, w536, w581, w622, w650, w756, w831] (BT.nd BT.lf [6, w208, w563, w622, w650, w756, w831] BT.lf)) [6, w208, w563, w632, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w208, w581, w622, w650, w756, w811, w831] BT.lf) [6, w208, w581, w622, w650, w756, w831, w881] BT.lf) [6, w209, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w211, w290, w391, w491, w650, w756, w831] BT.lf)))) [6, w212, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w213, w290, w391, w491, w650, w756, w831] BT.lf) [6, w214, w290, w391, w491, w650, w756, w831] BT.lf) [6, w216, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w217, w290, w391, w491, w650, w756, w831] BT.lf) [6, w218, w290, w391, w491, w650, w756, w831] BT.lf)) [6, w219, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w221, w290, w391, w491, w650, w756, w831] BT.lf) [6, w223, w290, w391, w491, w650, w756, w831] BT.lf) [6, w224, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w225, w290, w391, w491, w650, w756, w831] BT.lf))) [6, w227, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w228, w290, w391, w491, w650, w756, w831] BT.lf) [6, w234, w290, w536, w622, w650, w756, w831] BT.lf) [6, w241, w290, w536, w622, w650, w756, w831] (BT.nd BT.lf [6, w242, w290, w536, w622, w650, w756, w831] BT.lf)) [6, w243, w290, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w246, w290, w536, w622, w650, w756, w831] BT.lf) [6, w252, w290, w391, w491, w650, w854, w899] BT.lf) [6, w252, w290, w536, w622, w650, w756, w831] (BT.nd BT.lf [6, w252, w313, w391, w491, w650, w756, w831] BT.lf))))))) [6, w252, w325, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w327, w391, w491, w650, w756, w831] BT.lf) [6, w252, w336, w391, w491, w650, w756, w831] BT.lf) [6, w252, w348, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w252, w349, w391, w491, w650, w756, w831] BT.lf) [6, w252, w349, w391, w491, w650, w756, w862] BT.lf)) [6, w252, w349, w391, w491, w650, w831, w899] (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w349, w391, w491, w686, w756, w831] BT.lf) [6, w252, w349, w391, w563, w650, w756, w831] BT.lf) [6, w252, w349, w459, w491, w650, w756, w831] (BT.nd BT.lf [6, w252, w349, w491, w622, w650, w756, w831] BT.lf))) [6, w252, w353, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w381, w491, w650, w756, w831, w854] BT.lf) [6, w252, w391, w412, w491, w650, w756, w831] BT.lf) [6, w252, w391, w430, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w252, w391, w491, w509, w650, w756, w831] BT.lf) [6, w252, w391, w491, w518, w536, w650, w831] BT.lf)) [6, w252, w391, w491, w520, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w391, w491, w530, w650, w756, w831] BT.lf) [6, w252, w391, w491, w536, w650, w756, w831] BT.lf) [6, w252, w391, w491, w536, w650, w756, w862] (BT.nd BT.lf [6, w252, w391, w491, w536, w650, w831, w899] BT.lf)))) [6, w252, w391, w491, w536, w686, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w391, w491, w593, w650, w756, w831] BT.lf) [6, w252, w391, w491, w650, w670, w756, w831] BT.lf) [6, w252, w391, w491, w650, w756, w774, w831] (BT.nd (BT.nd BT.lf [6, w252, w391, w491, w650, w756, w831, w854] BT.lf) [6, w252, w391, w491, w650, w756, w831, w866] BT.lf)) [6, w252, w391, w491, w650, w756, w831, w885] (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w391, w491, w650, w756, w854, w862] BT.lf) [6, w252, w391, w491, w650, w756, w854, w899] BT.lf) [6, w252, w391, w491, w650, w756, w862, w866] (BT.nd BT.lf [6, w252, w391, w491, w650, w831, w854, w899] BT.lf))) [6, w252, w391, w491, w650, w854, w899] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w391, w491, w686, w756, w831, w854] BT.lf) [6, w252, w391, w536, w563, w650, w756, w831] BT.lf) [6, w252, w391, w536, w622, w650, w756, w831] (BT.nd BT.lf [6, w252, w391, w563, w593, w650, w756, w831] BT.lf)) [6, w252, w391, w563, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w252, w459, w491, w536, w650, w756, w831] BT.lf) [6, w252, w459, w491, w650, w756, w831, w854] BT.lf) [6, w252, w491, w536, w622, w650, w756, w831] (BT.nd BT.lf [6, w252, w491, w622, w650, w756, w831, w854] BT.lf))))) [6, w252, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w263, w349, w391, w491, w650, w756, w831] BT.lf) [6, w263, w391, w491, w536, w650, w756, w831] BT.lf) [6, w263, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd BT.lf [6, w267, w391, w491, w536, w650, w756, w831] BT.lf) [6, w267, w391, w491, w650, w756, w831, w854] BT.lf)) [6, w271, w351, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w271, w391, w491, w536, w650, w756, w831] BT.lf) [6, w271, w391, w491, w650, w756, w831, w854] BT.lf) [6, w272, w391, w491, w536, w650, w756, w831] (BT.nd BT.lf [6, w275, w391, w491, w536, w650, w756, w831] BT.lf))) [6, w275, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w279, w290, w536, w622, w650, w756, w831] BT.lf) [6, w285, w356, w391, w491, w650, w756, w831] BT.lf) [6, w285, w391, w491, w536, w650, w756, w831] (BT.nd BT.lf [6, w285, w391, w491, w650, w756, w831, w854] BT.lf)) [6, w285, w391, w491, w650, w756, w854, w899] (BT.nd (BT.nd (BT.nd BT.lf [6, w286, w391, w491, w650, w756, w831, w854] BT.lf) [6, w290, w290, w536, w622, w650, w756, w831] BT.lf) [6, w290, w312, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w290, w313, w391, w491, w650, w756, w831] BT.lf)))) [6, w290, w314, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w324, w391, w491, w650, w756, w831] BT.lf) [6, w290, w325, w391, w491, w650, w756, w831] BT.lf) [6, w290, w326, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w327, w391, w491, w650, w756, w831] BT.lf) [6, w290, w327, w445, w491, w650, w756, w831] BT.lf)) [6, w290, w327, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w336, w391, w491, w650, w756, w831] BT.lf) [6, w290, w337, w391, w491, w650, w756, w831] BT.lf) [6, w290, w348, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w290, w349, w391, w491, w650, w756, w831] BT.lf))) [6, w290, w349, w391, w491, w650, w756, w862] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w349, w391, w491, w686, w756, w831] BT.lf) [6, w290, w349, w391, w563, w650, w756, w831] BT.lf) [6, w290, w349, w459, w491, w650, w756, w831] (BT.nd BT.lf [6, w290, w349, w491, w622, w650, w756, w831] BT.lf)) [6, w290, w351, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w353, w391, w491, w650, w756, w831] BT.lf) [6, w290, w353, w491, w622, w650, w756, w831] BT.lf) [6, w290, w355, w391, w491, w650, w756, w831] (BT.nd BT.lf [6, w290, w356, w391, w491, w650, w756, w831] BT.lf)))))) [6, w290, w357, w381, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w357, w391, w505, w650, w756, w831] BT.lf) [6, w290, w357, w536, w622, w650, w756, w831] BT.lf) [6, w290, w361, w536, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w362, w536, w622, w650, w756, w831] BT.lf) [6, w290, w367, w536, w622, w650, w756, w831] BT.lf)) [6, w290, w373, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w379, w536, w622, w650, w756, w831] BT.lf) [6, w290, w381, w430, w491, w650, w756, w831] BT.lf) [6, w290, w381, w491, w536, w650, w756, w831] (BT.nd BT.lf [6, w290, w381, w491, w644, w650, w756, w831] BT.lf))) [6, w290, w381, w491, w650, w751, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w381, w491, w650, w756, w831, w854] BT.lf) [6, w290, w381, w491, w650, w756, w831, w867] BT.lf) [6, w290, w381, w491, w650, w756, w831, w885] (BT.nd BT.lf [6, w290, w381, w491, w650, w756, w854, w899] BT.lf)) [6, w290, w381, w619, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w383, w491, w650, w756, w831, w854] BT.lf) [6, w290, w385, w491, w536, w650, w756, w831] BT.lf) [6, w290, w385, w491, w650, w756, w831, w854] (BT.nd BT.lf [6, w290, w385, w491, w650, w756, w831, w885] BT.lf)))) [6, w290, w387, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w389, w491, w650, w756, w831, w854] BT.lf) [6, w290, w391, w409, w491, w650, w756, w831] BT.lf) [6, w290, w391, w410, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w391, w411, w491, w650, w756, w831] BT.lf) [6, w290, w391, w412, w491, w650, w756, w831] BT.lf)) [6, w290, w391, w420, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w426, w491, w650, w756, w831] BT.lf) [6, w290, w391, w430, w491, w650, w756, w831] BT.lf) [6, w290, w391, w430, w491, w650, w800, w831] (BT.nd BT.lf [6, w290, w391, w430, w491, w709, w756, w831] BT.lf))) [6, w290, w391, w430, w618, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w432, w491, w650, w756, w831] BT.lf) [6, w290, w391, w467, w491, w650, w756, w831] BT.lf) [6, w290, w391, w470, w491, w650, w756, w831] (BT.nd BT.lf [6, w290, w391, w491, w492, w650, w756, w831] BT.lf)) [6, w290, w391, w491, w507, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w508, w650, w756, w831] BT.lf) [6, w290, w391, w491, w509, w650, w756, w831] BT.lf) [6, w290, w391, w491, w509, w650, w756, w878] (BT.nd BT.lf [6, w290, w391, w491, w509, w650, w806, w831] BT.lf))))) [6, w290, w391, w491, w510, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w511, w650, w756, w831] BT.lf) [6, w290, w391, w491, w512, w650, w756, w831] BT.lf) [6, w290, w391, w491, w517, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w519, w650, w756, w831] BT.lf) [6, w290, w391, w491, w520, w650, w756, w831] BT.lf)) [6, w290, w391, w491, w520, w650, w756, w879] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w520, w723, w756, w831] BT.lf) [6, w290, w391, w491, w521, w650, w756, w831] BT.lf) [6, w290, w391, w491, w522, w650, w756, w831] (BT.nd BT.lf [6, w290, w391, w491, w523, w650, w756, w831] BT.lf))) [6, w290, w391, w491, w525, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w526, w650, w756, w831] BT.lf) [6, w290, w391, w491, w527, w650, w756, w831] BT.lf) [6, w290, w391, w491, w528, w650, w756, w831] (BT.nd BT.lf [6, w290, w391, w491, w530, w650, w756, w831] BT.lf)) [6, w290, w391, w491, w530, w650, w809, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w530, w726, w756, w831] BT.lf) [6, w290, w391, w491, w531, w650, w756, w831] BT.lf) [6, w290, w391, w491, w532, w650, w756, w831] (BT.nd BT.lf [6, w290, w391, w491, w534, w650, w756, w831] BT.lf)))) [6, w290, w391, w491, w535, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w536, w590, w650, w831] BT.lf) [6, w290, w391, w491, w536, w648, w756, w831] BT.lf) [6, w290, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w536, w650, w756, w850] BT.lf) [6, w290, w391, w491, w536, w650, w756, w862] BT.lf)) [6, w290, w391, w491, w536, w650, w756, w878] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w536, w650, w756, w879] BT.lf) [6, w290, w391, w491, w536, w650, w756, w883] BT.lf) [6, w290, w391, w491, w536, w650, w800, w831] (BT.nd BT.lf [6, w290, w391, w491, w536, w650, w806, w831] BT.lf))) [6, w290, w391, w491, w536, w650, w809, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w536, w650, w821, w831] BT.lf) [6, w290, w391, w491, w536, w686, w756, w831] BT.lf) [6, w290, w391, w491, w536, w704, w756, w831] (BT.nd BT.lf [6, w290, w391, w491, w536, w709, w756, w831] BT.lf)) [6, w290, w391, w491, w536, w723, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w536, w726, w756, w831] BT.lf) [6, w290, w391, w491, w591, w650, w756, w831] BT.lf) [6, w290, w391, w491, w593, w650, w756, w831] (BT.nd BT.lf [6, w290, w391, w491, w594, w650, w756, w831] BT.lf)))))))))) [6, w290, w391, w491, w595, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w623, w650, w756, w831] BT.lf) [6, w290, w391, w491, w624, w650, w756, w831] BT.lf) [6, w290, w391, w491, w648, w756, w831, w854] (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w648, w756, w831, w885] BT.lf) [6, w290, w391, w491, w650, w666, w756, w831] BT.lf)) [6, w290, w391, w491, w650, w670, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w670, w821, w831] BT.lf) [6, w290, w391, w491, w650, w671, w756, w831] BT.lf) [6, w290, w391, w491, w650, w693, w756, w831] (BT.nd BT.lf [6, w290, w391, w491, w650, w706, w756, w831] BT.lf))) [6, w290, w391, w491, w650, w713, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w729, w756, w831] BT.lf) [6, w290, w391, w491, w650, w730, w756, w831] BT.lf) [6, w290, w391, w491, w650, w756, w774, w831] (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w775, w831] BT.lf) [6, w290, w391, w491, w650, w756, w776, w831] BT.lf)) [6, w290, w391, w491, w650, w756, w790, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w798, w831] BT.lf) [6, w290, w391, w491, w650, w756, w802, w831] BT.lf) [6, w290, w391, w491, w650, w756, w812, w831] (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w813, w831] BT.lf)))) [6, w290, w391, w491, w650, w756, w819, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w824, w831] BT.lf) [6, w290, w391, w491, w650, w756, w831, w834] BT.lf) [6, w290, w391, w491, w650, w756, w831, w849] (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w831, w852] BT.lf) [6, w290, w391, w491, w650, w756, w831, w853] BT.lf)) [6, w290, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w831, w864] BT.lf) [6, w290, w391, w491, w650, w756, w831, w866] BT.lf) [6, w290, w391, w491, w650, w756, w831, w874] (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w831, w882] BT.lf))) [6, w290, w391, w491, w650, w756, w831, w884] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w831, w885] BT.lf) [6, w290, w391, w491, w650, w756, w838, w854] BT.lf) [6, w290, w391, w491, w650, w756, w850, w854] (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w854, w862] BT.lf)) [6, w290, w391, w491, w650, w756, w854, w871] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w854, w872] BT.lf) [6, w290, w391, w491, w650, w756, w854, w878] BT.lf) [6, w290, w391, w491, w650, w756, w854, w879] (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w854, w893] BT.lf))))) [6, w290, w391, w491, w650, w756, w854, w899] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w862, w866] BT.lf) [6, w290, w391, w491, w650, w756, w878, w882] BT.lf) [6, w290, w391, w491, w650, w756, w879, w884] (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w756, w885, w899] BT.lf) [6, w290, w391, w491, w650, w800, w831, w854] BT.lf)) [6, w290, w391, w491, w650, w801, w854, w899] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w650, w806, w831, w854] BT.lf) [6, w290, w391, w491, w650, w809, w831, w854] BT.lf) [6, w290, w391, w491, w650, w811, w854, w899] (BT.nd BT.lf [6, w290, w391, w491, w650, w821, w831, w854] BT.lf))) [6, w290, w391, w491, w650, w823, w854, w899] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w491, w686, w756, w831, w854] BT.lf) [6, w290, w391, w491, w704, w756, w831, w854] BT.lf) [6, w290, w391, w491, w709, w756, w831, w854] (BT.nd BT.lf [6, w290, w391, w491, w723, w756, w831, w854] BT.lf)) [6, w290, w391, w491, w726, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w498, w536, w650, w756, w831] BT.lf) [6, w290, w391, w505, w536, w650, w756, w831] BT.lf) [6, w290, w391, w505, w650, w756, w831, w854] (BT.nd BT.lf [6, w290, w391, w536, w539, w650, w756, w831] BT.lf)))) [6, w290, w391, w536, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w536, w604, w650, w756, w831] BT.lf) [6, w290, w391, w536, w611, w650, w756, w831] BT.lf) [6, w290, w391, w536, w618, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w391, w536, w622, w650, w756, w831] BT.lf) [6, w290, w391, w536, w650, w721, w756, w831] BT.lf)) [6, w290, w391, w536, w650, w725, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w563, w593, w650, w756, w831] BT.lf) [6, w290, w391, w563, w650, w756, w831, w854] BT.lf) [6, w290, w391, w618, w624, w650, w756, w831] (BT.nd BT.lf [6, w290, w391, w618, w650, w756, w831, w854] BT.lf))) [6, w290, w391, w619, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w391, w622, w650, w756, w831, w885] BT.lf) [6, w290, w391, w650, w670, w725, w756, w831] BT.lf) [6, w290, w391, w650, w725, w730, w756, w831] (BT.nd BT.lf [6, w290, w391, w650, w725, w756, w831, w854] BT.lf)) [6, w290, w392, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w412, w491, w622, w650, w756, w831] BT.lf) [6, w290, w417, w491, w536, w650, w756, w831] BT.lf) [6, w290, w417, w491, w650, w756, w831, w854] (BT.nd BT.lf [6, w290, w430, w491, w622, w650, w756, w831] BT.lf)))))) [6, w290, w433, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w445, w491, w536, w650, w756, w831] BT.lf) [6, w290, w445, w491, w650, w756, w831, w854] BT.lf) [6, w290, w459, w491, w536, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w459, w491, w650, w756, w831, w854] BT.lf) [6, w290, w466, w536, w622, w650, w756, w831] BT.lf)) [6, w290, w474, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w479, w536, w622, w650, w756, w831] BT.lf) [6, w290, w484, w536, w622, w650, w756, w831] BT.lf) [6, w290, w491, w509, w600, w650, w756, w831] (BT.nd BT.lf [6, w290, w491, w509, w622, w650, w756, w831] BT.lf))) [6, w290, w491, w520, w607, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w491, w520, w622, w650, w756, w831] BT.lf) [6, w290, w491, w530, w615, w650, w756, w831] BT.lf) [6, w290, w491, w530, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w491, w536, w600, w650, w756, w831] BT.lf) [6, w290, w491, w536, w607, w650, w756, w831] BT.lf)) [6, w290, w491, w536, w615, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w491, w536, w622, w650, w756, w831] BT.lf) [6, w290, w491, w536, w650, w701, w756, w831] BT.lf) [6, w290, w491, w536, w650, w707, w756, w831] (BT.nd BT.lf [6, w290, w491, w600, w650, w756, w831, w854] BT.lf)))) [6, w290, w491, w607, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w491, w614, w650, w756, w831, w854] BT.lf) [6, w290, w491, w615, w650, w756, w831, w854] BT.lf) [6, w290, w491, w616, w650, w756, w831, w854] (BT.nd (BT.nd BT.lf [6, w290, w491, w619, w650, w756, w831, w854] BT.lf) [6, w290, w491, w622, w623, w650, w756, w831] BT.lf)) [6, w290, w491, w622, w650, w670, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w491, w622, w650, w756, w774, w831] BT.lf) [6, w290, w491, w622, w650, w756, w831, w854] BT.lf) [6, w290, w491, w622, w650, w756, w831, w885] (BT.nd BT.lf [6, w290, w491, w622, w650, w756, w854, w899] BT.lf))) [6, w290, w491, w650, w670, w707, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w491, w650, w701, w756, w831, w854] BT.lf) [6, w290, w491, w650, w707, w756, w831, w854] BT.lf) [6, w290, w505, w536, w622, w650, w756, w831] (BT.nd BT.lf [6, w290, w506, w536, w622, w650, w756, w831] BT.lf)) [6, w290, w518, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w529, w536, w622, w650, w756, w831] BT.lf) [6, w290, w536, w536, w622, w650, w756, w831] BT.lf) [6, w290, w536, w581, w622, w650, w756, w831] (BT.nd BT.lf [6, w290, w536, w596, w622, w650, w756, w831] BT.lf))))) [6, w290, w536, w597, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w536, w605, w622, w650, w756, w831] BT.lf) [6, w290, w536, w613, w622, w650, w756, w831] BT.lf) [6, w290, w536, w622, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w625, w650, w756, w831] BT.lf) [6, w290, w536, w622, w636, w650, w756, w831] BT.lf)) [6, w290, w536, w622, w638, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w643, w650, w756, w831] BT.lf) [6, w290, w536, w622, w650, w650, w756, w831] BT.lf) [6, w290, w536, w622, w650, w673, w756, w831] (BT.nd BT.lf [6, w290, w536, w622, w650, w692, w756, w831] BT.lf))) [6, w290, w536, w622, w650, w712, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w650, w728, w756, w831] BT.lf) [6, w290, w536, w622, w650, w731, w756, w831] BT.lf) [6, w290, w536, w622, w650, w749, w756, w831] (BT.nd BT.lf [6, w290, w536, w622, w650, w750, w756, w831] BT.lf)) [6, w290, w536, w622, w650, w756, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w650, w756, w778, w831] BT.lf) [6, w290, w536, w622, w650, w756, w789, w831] BT.lf) [6, w290, w536, w622, w650, w756, w801, w831] (BT.nd BT.lf [6, w290, w536, w622, w650, w756, w811, w831] BT.lf)))) [6, w290, w536, w622, w650, w756, w814, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w650, w756, w817, w831] BT.lf) [6, w290, w536, w622, w650, w756, w823, w831] BT.lf) [6, w290, w536, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w650, w756, w831, w831] BT.lf) [6, w290, w536, w622, w650, w756, w831, w854] BT.lf)) [6, w290, w536, w622, w650, w756, w831, w863] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w650, w756, w831, w873] BT.lf) [6, w290, w536, w622, w650, w756, w831, w881] BT.lf) [6, w290, w536, w622, w650, w756, w831, w885] (BT.nd BT.lf [6, w290, w536, w622, w650, w756, w831, w892] BT.lf))) [6, w290, w536, w622, w650, w756, w831, w894] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w536, w622, w650, w756, w831, w899] BT.lf) [6, w290, w619, w650, w756, w831, w854] BT.lf) [6, w290, w622, w650, w756, w831, w854, w881] (BT.nd BT.lf [6, w290, w622, w650, w756, w831, w854, w885] BT.lf)) [6, w290, w622, w650, w756, w831, w881, w885] (BT.nd (BT.nd (BT.nd BT.lf [6, w290, w622, w650, w756, w831, w885] BT.lf) [6, w303, w391, w491, w536, w650, w756, w831] BT.lf) [6, w303, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [6, w322, w391, w491, w536, w650, w756, w831] BT.lf))))))) [6, w322, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w327, w391, w491, w581, w650, w756, w831] BT.lf) [6, w333, w391, w491, w536, w650, w756, w831] BT.lf) [6, w333, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd BT.lf [6, w343, w391, w491, w536, w650, w756, w831] BT.lf) [6, w343, w391, w491, w650, w756, w831, w854] BT.lf)) [6, w349, w391, w459, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w349, w391, w466, w491, w650, w756, w831] BT.lf) [6, w349, w391, w491, w563, w650, w756, w831] BT.lf) [6, w349, w391, w491, w581, w650, w756, w831] (BT.nd BT.lf [6, w349, w391, w491, w650, w686, w756, w831] BT.lf))) [6, w349, w391, w491, w650, w692, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w349, w391, w491, w686, w756, w831] BT.lf) [6, w349, w391, w563, w650, w756, w831] BT.lf) [6, w349, w459, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w353, w391, w491, w581, w650, w756, w831] BT.lf) [6, w381, w463, w491, w650, w756, w831, w854] BT.lf)) [6, w381, w491, w581, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w412, w440, w491, w650, w756, w831] BT.lf) [6, w391, w412, w491, w581, w650, w756, w831] BT.lf) [6, w391, w430, w462, w491, w650, w756, w831] (BT.nd BT.lf [6, w391, w430, w491, w581, w650, w756, w831] BT.lf)))) [6, w391, w440, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w440, w491, w650, w756, w831, w854] BT.lf) [6, w391, w441, w491, w536, w650, w756, w831] BT.lf) [6, w391, w462, w491, w536, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w391, w462, w491, w650, w756, w831, w854] BT.lf) [6, w391, w463, w491, w650, w756, w831, w854] BT.lf)) [6, w391, w491, w509, w546, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w491, w509, w581, w650, w756, w831] BT.lf) [6, w391, w491, w520, w556, w650, w756, w831] BT.lf) [6, w391, w491, w520, w581, w650, w756, w831] (BT.nd BT.lf [6, w391, w491, w530, w573, w650, w756, w831] BT.lf))) [6, w391, w491, w530, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w491, w536, w546, w650, w756, w831] BT.lf) [6, w391, w491, w536, w553, w650, w756, w831] BT.lf) [6, w391, w491, w536, w556, w650, w756, w831] (BT.nd BT.lf [6, w391, w491, w536, w563, w650, w756, w831] BT.lf)) [6, w391, w491, w536, w573, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w491, w536, w581, w650, w756, w831] BT.lf) [6, w391, w491, w536, w587, w650, w756, w831] BT.lf) [6, w391, w491, w536, w650, w688, w756, w831] (BT.nd BT.lf [6, w391, w491, w546, w650, w756, w831, w854] BT.lf))))) [6, w391, w491, w553, w591, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w491, w553, w650, w756, w831, w854] BT.lf) [6, w391, w491, w556, w650, w756, w831, w854] BT.lf) [6, w391, w491, w563, w593, w650, w756, w831] (BT.nd (BT.nd BT.lf [6, w391, w491, w563, w650, w756, w831, w854] BT.lf) [6, w391, w491, w573, w650, w756, w831, w854] BT.lf)) [6, w391, w491, w574, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w491, w581, w591, w650, w756, w831] BT.lf) [6, w391, w491, w581, w594, w650, w756, w831] BT.lf) [6, w391, w491, w581, w650, w670, w756, w831] (BT.nd BT.lf [6, w391, w491, w581, w650, w756, w774, w831] BT.lf))) [6, w391, w491, w581, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w491, w581, w650, w756, w831, w885] BT.lf) [6, w391, w491, w581, w650, w756, w854, w899] BT.lf) [6, w391, w491, w650, w670, w688, w756, w831] (BT.nd BT.lf [6, w391, w491, w650, w688, w756, w831, w854] BT.lf)) [6, w391, w491, w650, w689, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w536, w563, w650, w756, w831] BT.lf) [6, w391, w536, w581, w622, w650, w756, w831] BT.lf) [6, w391, w536, w581, w650, w756, w811, w831] (BT.nd BT.lf [6, w391, w563, w593, w650, w756, w831] BT.lf)))) [6, w391, w563, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [6, w391, w581, w650, w756, w811, w831, w854] BT.lf) [6, w491, w536, w581, w622, w650, w756, w831] BT.lf) [6, w491, w581, w622, w650, w756, w831, w854] (BT.nd (BT.nd BT.lf [6, w536, w581, w622, w650, w756, w831] BT.lf) [7, w0, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w1, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w2, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w4, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w5, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w6, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w7, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w7, w290, w391, w491, w650, w756, w831] BT.lf) [7, w7, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w8, w15, w290, w391, w491, w650, w756] (BT.nd BT.lf [7, w8, w15, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w8, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w8, w290, w391, w491, w650, w756, w831] BT.lf) [7, w9, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w10, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w11, w208, w290, w391, w491, w650, w756, w831] BT.lf)))))) [7, w13, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w14, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w15, w28, w208, w290, w391, w491, w650] BT.lf) [7, w15, w46, w208, w290, w391, w491, w756] (BT.nd (BT.nd BT.lf [7, w15, w75, w208, w290, w391, w650, w756] BT.lf) [7, w15, w98, w208, w290, w491, w650, w756] BT.lf)) [7, w15, w117, w208, w391, w491, w650, w756] (BT.nd (BT.nd (BT.nd BT.lf [7, w15, w134, w290, w391, w491, w650, w756] BT.lf) [7, w15, w208, w252, w391, w491, w650, w756] BT.lf) [7, w15, w208, w252, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w15, w208, w290, w391, w491, w650, w756] BT.lf))) [7, w15, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w15, w208, w290, w491, w622, w650, w756] BT.lf) [7, w15, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w15, w208, w391, w491, w581, w650, w756] (BT.nd BT.lf [7, w15, w208, w391, w491, w581, w650, w756, w831] BT.lf)) [7, w15, w290, w391, w491, w536, w650, w756] (BT.nd (BT.nd (BT.nd BT.lf [7, w15, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w15, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w15, w290, w391, w491, w650, w756, w854] (BT.nd BT.lf [7, w16, w208, w290, w391, w491, w650, w756, w831] BT.lf)))) [7, w17, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w18, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w19, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w20, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w21, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w23, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w24, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w25, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w26, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w27, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w28, w46, w208, w290, w391, w491, w831] BT.lf))) [7, w28, w75, w208, w290, w391, w650, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w28, w98, w208, w290, w491, w650, w831] BT.lf) [7, w28, w117, w208, w391, w491, w650, w831] BT.lf) [7, w28, w134, w290, w391, w491, w650, w831] (BT.nd BT.lf [7, w28, w208, w252, w391, w491, w650, w756, w831] BT.lf)) [7, w28, w208, w252, w391, w491, w650, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w28, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w28, w208, w290, w391, w491, w650, w831] BT.lf) [7, w28, w208, w290, w491, w622, w650, w756, w831] (BT.nd BT.lf [7, w28, w208, w290, w491, w622, w650, w831] BT.lf))))) [7, w28, w208, w303, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w28, w208, w303, w391, w491, w650, w831] BT.lf) [7, w28, w208, w391, w491, w581, w650, w756, w831] BT.lf) [7, w28, w208, w391, w491, w581, w650, w831] (BT.nd (BT.nd BT.lf [7, w28, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w28, w290, w391, w491, w536, w650, w831] BT.lf)) [7, w28, w290, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [7, w28, w290, w391, w491, w650, w831, w854] BT.lf) [7, w29, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w30, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w31, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w32, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w33, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w34, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w36, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w38, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w41, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w43, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w45, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w46, w75, w208, w290, w391, w756, w831] (BT.nd BT.lf [7, w46, w98, w208, w290, w491, w756, w831] BT.lf)))) [7, w46, w117, w208, w391, w491, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w46, w134, w290, w391, w491, w756, w831] BT.lf) [7, w46, w208, w252, w391, w491, w650, w756, w831] BT.lf) [7, w46, w208, w252, w391, w491, w756, w831] (BT.nd (BT.nd BT.lf [7, w46, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w46, w208, w290, w391, w491, w756, w831] BT.lf)) [7, w46, w208, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w46, w208, w290, w491, w622, w756, w831] BT.lf) [7, w46, w208, w391, w491, w581, w650, w756, w831] BT.lf) [7, w46, w208, w391, w491, w581, w756, w831] (BT.nd BT.lf [7, w46, w290, w391, w491, w536, w650, w756, w831] BT.lf))) [7, w46, w290, w391, w491, w536, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w46, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w46, w290, w391, w491, w756, w831, w854] BT.lf) [7, w47, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w48, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w49, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w49, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w49, w208, w290, w491, w650, w756, w831] BT.lf) [7, w52, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w52, w208, w391, w491, w581, w650, w756, w831] BT.lf)))))))) [7, w52, w208, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w54, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w54, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w54, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w55, w75, w290, w391, w491, w650, w756, w831] BT.lf) [7, w55, w75, w290, w391, w650, w756, w831] BT.lf)) [7, w55, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w55, w290, w391, w491, w650, w756, w831] BT.lf) [7, w60, w75, w208, w391, w491, w650, w756, w831] BT.lf) [7, w60, w75, w208, w391, w650, w756, w831] (BT.nd BT.lf [7, w60, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w60, w208, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w64, w75, w208, w290, w491, w650, w756, w831] BT.lf) [7, w64, w75, w208, w290, w650, w756, w831] BT.lf) [7, w64, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w64, w208, w290, w491, w650, w756, w831] BT.lf) [7, w68, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w71, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w73, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w75, w98, w208, w290, w650, w756, w831] BT.lf) [7, w75, w117, w208, w391, w650, w756, w831] (BT.nd BT.lf [7, w75, w134, w290, w391, w650, w756, w831] BT.lf)))) [7, w75, w208, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w75, w208, w252, w391, w650, w756, w831] BT.lf) [7, w75, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w75, w208, w290, w391, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w75, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w75, w208, w290, w622, w650, w756, w831] BT.lf)) [7, w75, w208, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w75, w208, w391, w581, w650, w756, w831] BT.lf) [7, w75, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w75, w290, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [7, w75, w290, w391, w536, w650, w756, w831] BT.lf))) [7, w75, w290, w391, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w76, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w78, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w81, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w82, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w83, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w84, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w87, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w90, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w92, w208, w290, w391, w491, w650, w756, w831] BT.lf))))) [7, w95, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w97, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w98, w117, w208, w491, w650, w756, w831] BT.lf) [7, w98, w134, w290, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w98, w208, w252, w391, w491, w650, w756, w831] BT.lf) [7, w98, w208, w252, w491, w650, w756, w831] BT.lf)) [7, w98, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w98, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w98, w208, w290, w491, w650, w756, w831] BT.lf) [7, w98, w208, w391, w491, w581, w650, w756, w831] (BT.nd BT.lf [7, w98, w208, w491, w581, w650, w756, w831] BT.lf))) [7, w98, w290, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w98, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w98, w290, w491, w536, w650, w756, w831] BT.lf) [7, w98, w290, w491, w650, w756, w831, w854] (BT.nd BT.lf [7, w99, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w100, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w101, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w102, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w103, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w104, w208, w290, w391, w491, w650, w756, w831] BT.lf)))) [7, w108, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w111, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w113, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w115, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w115, w208, w391, w491, w650, w756, w831] BT.lf) [7, w116, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w117, w134, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w117, w208, w252, w391, w491, w650, w756, w831] BT.lf) [7, w117, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w117, w208, w290, w491, w622, w650, w756, w831] (BT.nd BT.lf [7, w117, w208, w391, w491, w581, w650, w756, w831] BT.lf))) [7, w117, w208, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w117, w208, w491, w622, w650, w756, w831] BT.lf) [7, w117, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w117, w290, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [7, w117, w391, w491, w536, w650, w756, w831] BT.lf)) [7, w117, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [7, w118, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w120, w208, w252, w391, w491, w650, w756, w831] BT.lf) [7, w120, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w120, w208, w391, w491, w650, w756, w831] BT.lf)))))) [7, w121, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w122, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w123, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w124, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w128, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w130, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w131, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w132, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w133, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w134, w208, w252, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w134, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w134, w208, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w134, w208, w391, w491, w581, w650, w756, w831] BT.lf) [7, w134, w252, w391, w491, w650, w756, w831] BT.lf) [7, w134, w290, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w134, w290, w391, w491, w650, w756, w831] BT.lf) [7, w134, w290, w391, w491, w650, w756, w831, w854] BT.lf)) [7, w134, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w134, w391, w491, w581, w650, w756, w831] BT.lf) [7, w135, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w137, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w138, w208, w290, w391, w491, w650, w756, w831] BT.lf)))) [7, w139, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w141, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w142, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w143, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w144, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w145, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w146, w208, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w146, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w147, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w148, w208, w252, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w148, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w148, w208, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w148, w208, w391, w491, w581, w650, w756, w831] BT.lf) [7, w148, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w148, w290, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [7, w152, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w153, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w154, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w155, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w156, w173, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w156, w185, w290, w391, w491, w650, w756, w831] BT.lf))))) [7, w156, w208, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w156, w208, w290, w379, w491, w650, w756, w831] BT.lf) [7, w156, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w156, w208, w290, w391, w505, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w156, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w156, w208, w290, w491, w650, w712, w756, w831] BT.lf)) [7, w156, w208, w322, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w156, w208, w391, w491, w581, w650, w756, w831] BT.lf) [7, w156, w290, w357, w391, w491, w650, w756, w831] BT.lf) [7, w156, w290, w391, w491, w536, w650, w756, w831] (BT.nd BT.lf [7, w156, w290, w391, w491, w650, w756, w831, w854] BT.lf))) [7, w162, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w163, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w164, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w165, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w166, w208, w252, w391, w491, w650, w756, w831] BT.lf)) [7, w166, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w166, w208, w290, w417, w491, w650, w756, w831] BT.lf) [7, w166, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w166, w208, w333, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w166, w208, w391, w491, w581, w650, w756, w831] BT.lf)))) [7, w166, w290, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w166, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w169, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w169, w208, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w170, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w170, w208, w290, w491, w622, w650, w756, w831] BT.lf)) [7, w171, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w172, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w173, w185, w290, w391, w491, w650, w756, w831] BT.lf) [7, w173, w208, w252, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w173, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w173, w208, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w173, w208, w343, w391, w491, w650, w756, w831] BT.lf) [7, w173, w208, w391, w491, w581, w650, w756, w831] BT.lf) [7, w173, w290, w357, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w173, w290, w391, w491, w536, w650, w756, w831] BT.lf)) [7, w173, w290, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [7, w177, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w180, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w180, w290, w391, w491, w650, w712, w756, w831] (BT.nd BT.lf [7, w180, w290, w391, w491, w650, w756, w831] BT.lf))))))) [7, w182, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w184, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w185, w208, w252, w391, w491, w650, w756, w831] BT.lf) [7, w185, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w185, w208, w290, w391, w491, w650, w756, w850] BT.lf) [7, w185, w208, w290, w491, w622, w650, w756, w831] BT.lf)) [7, w185, w208, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w185, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w185, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w188, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w190, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w190, w290, w391, w491, w650, w756, w801, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w190, w290, w391, w491, w650, w756, w831] BT.lf) [7, w192, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w194, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w194, w290, w391, w491, w650, w756, w823, w831] BT.lf) [7, w194, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w198, w208, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w198, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w198, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w198, w208, w391, w491, w581, w650, w756, w831] (BT.nd BT.lf [7, w198, w290, w391, w491, w536, w650, w756, w831] BT.lf)))) [7, w198, w290, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w200, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w201, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w202, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w203, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w205, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w208, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w208, w208, w391, w491, w581, w650, w756, w831] (BT.nd BT.lf [7, w208, w210, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w208, w215, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w220, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w222, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w226, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w229, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w230, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w231, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w232, w252, w391, w491, w650, w756, w831] BT.lf) [7, w208, w232, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w233, w290, w391, w491, w650, w756, w831] BT.lf))))) [7, w208, w234, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w234, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w234, w290, w491, w622, w650, w756, w831] BT.lf) [7, w208, w234, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w237, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w238, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w239, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w239, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w240, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w241, w252, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w241, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w208, w241, w290, w445, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w241, w290, w491, w622, w650, w756, w831] BT.lf) [7, w208, w241, w391, w491, w581, w650, w756, w831] BT.lf) [7, w208, w242, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w243, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w243, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w244, w252, w391, w491, w650, w756, w831] BT.lf) [7, w208, w244, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w245, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w246, w252, w391, w491, w650, w756, w831] BT.lf)))) [7, w208, w246, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w246, w290, w491, w622, w650, w756, w831] BT.lf) [7, w208, w246, w391, w491, w581, w650, w756, w831] BT.lf) [7, w208, w248, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w249, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w250, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w251, w252, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w251, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w252, w252, w391, w491, w650, w756, w831] BT.lf) [7, w208, w252, w279, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w252, w290, w391, w491, w650, w756, w831] BT.lf))) [7, w208, w252, w290, w391, w491, w650, w756, w862] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w290, w391, w491, w650, w831, w899] BT.lf) [7, w208, w252, w290, w391, w491, w686, w756, w831] BT.lf) [7, w208, w252, w290, w391, w563, w650, w756, w831] (BT.nd BT.lf [7, w208, w252, w290, w459, w491, w650, w756, w831] BT.lf)) [7, w208, w252, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w349, w391, w491, w650, w756, w831] BT.lf) [7, w208, w252, w357, w391, w491, w650, w756, w831] BT.lf) [7, w208, w252, w361, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w252, w367, w391, w491, w650, w756, w831] BT.lf)))))) [7, w208, w252, w373, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w379, w391, w491, w650, w756, w831] BT.lf) [7, w208, w252, w391, w391, w491, w650, w756, w831] BT.lf) [7, w208, w252, w391, w433, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w459, w491, w650, w756, w831] BT.lf) [7, w208, w252, w391, w466, w491, w650, w756, w831] BT.lf)) [7, w208, w252, w391, w474, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w479, w491, w650, w756, w831] BT.lf) [7, w208, w252, w391, w484, w491, w650, w756, w831] BT.lf) [7, w208, w252, w391, w491, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w252, w391, w491, w536, w650, w756, w831] BT.lf))) [7, w208, w252, w391, w491, w563, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w491, w581, w650, w756, w831] BT.lf) [7, w208, w252, w391, w491, w622, w650, w756, w831] BT.lf) [7, w208, w252, w391, w491, w638, w650, w756, w831] (BT.nd BT.lf [7, w208, w252, w391, w491, w643, w650, w756, w831] BT.lf)) [7, w208, w252, w391, w491, w650, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w673, w756, w831] BT.lf) [7, w208, w252, w391, w491, w650, w686, w756, w831] BT.lf) [7, w208, w252, w391, w491, w650, w692, w756, w831] (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w712, w756, w831] BT.lf)))) [7, w208, w252, w391, w491, w650, w728, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w750, w756, w831] BT.lf) [7, w208, w252, w391, w491, w650, w756, w756, w831] BT.lf) [7, w208, w252, w391, w491, w650, w756, w778, w831] (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w756, w789, w831] BT.lf) [7, w208, w252, w391, w491, w650, w756, w801, w831] BT.lf)) [7, w208, w252, w391, w491, w650, w756, w811, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w756, w823, w831] BT.lf) [7, w208, w252, w391, w491, w650, w756, w831] BT.lf) [7, w208, w252, w391, w491, w650, w756, w831, w831] (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w756, w831, w854] BT.lf))) [7, w208, w252, w391, w491, w650, w756, w831, w862] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w756, w831, w863] BT.lf) [7, w208, w252, w391, w491, w650, w756, w831, w873] BT.lf) [7, w208, w252, w391, w491, w650, w756, w831, w881] (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w756, w831, w894] BT.lf)) [7, w208, w252, w391, w491, w650, w756, w831, w899] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w391, w491, w650, w756, w862] BT.lf) [7, w208, w252, w391, w491, w650, w831, w899] BT.lf) [7, w208, w252, w391, w491, w686, w756, w831] (BT.nd BT.lf [7, w208, w252, w391, w563, w650, w756, w831] BT.lf))))) [7, w208, w252, w459, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w252, w491, w622, w650, w756, w831] BT.lf) [7, w208, w263, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w263, w391, w491, w650, w756, w778, w831] (BT.nd (BT.nd BT.lf [7, w208, w263, w391, w491, w650, w756, w831] BT.lf) [7, w208, w267, w290, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w267, w391, w491, w650, w756, w801, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w267, w391, w491, w650, w756, w831] BT.lf) [7, w208, w271, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w271, w391, w491, w650, w756, w811, w831] (BT.nd BT.lf [7, w208, w271, w391, w491, w650, w756, w831] BT.lf))) [7, w208, w275, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w275, w391, w491, w650, w756, w823, w831] BT.lf) [7, w208, w275, w391, w491, w650, w756, w831] BT.lf) [7, w208, w279, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w279, w290, w491, w622, w650, w756, w831] BT.lf)) [7, w208, w279, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w281, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w282, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w283, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w284, w290, w391, w491, w650, w756, w831] BT.lf)))) [7, w208, w285, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w285, w391, w491, w650, w756, w831] BT.lf) [7, w208, w285, w391, w491, w650, w756, w831, w899] BT.lf) [7, w208, w290, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w290, w491, w622, w650, w756, w831] BT.lf) [7, w208, w290, w293, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w303, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w305, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w306, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w308, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w310, w391, w491, w650, w756, w831] BT.lf))) [7, w208, w290, w311, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w315, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w322, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w323, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w327, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w333, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w335, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w338, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w343, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w347, w391, w491, w650, w756, w831] BT.lf))))))))) [7, w208, w290, w349, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w350, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w352, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w353, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w354, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w357, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w357, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w358, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w359, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w360, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w361, w391, w491, w650, w756, w831] BT.lf))) [7, w208, w290, w361, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w362, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w364, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w365, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w366, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w367, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w367, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w367, w491, w650, w712, w756, w831] BT.lf) [7, w208, w290, w369, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w370, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w371, w391, w491, w650, w756, w831] BT.lf)))) [7, w208, w290, w372, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w373, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w373, w391, w491, w704, w756, w831] BT.lf) [7, w208, w290, w373, w491, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w375, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w376, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w377, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w378, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w379, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w379, w391, w491, w650, w800, w831] (BT.nd BT.lf [7, w208, w290, w379, w391, w491, w709, w756, w831] BT.lf))) [7, w208, w290, w379, w391, w618, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w379, w491, w622, w650, w756, w831] BT.lf) [7, w208, w290, w381, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w381, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w381, w491, w650, w756, w831, w854] BT.lf)) [7, w208, w290, w382, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w384, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w386, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w388, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w391, w491, w650, w756, w831] BT.lf))))) [7, w208, w290, w391, w394, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w396, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w398, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w399, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w401, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w404, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w407, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w408, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w412, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w417, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w419, w491, w650, w756, w831] BT.lf))) [7, w208, w290, w391, w421, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w424, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w425, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w427, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w428, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w429, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w430, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w431, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w433, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w434, w491, w650, w756, w831] BT.lf)))) [7, w208, w290, w391, w440, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w445, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w446, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w448, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w451, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w453, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w455, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w459, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w461, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w462, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w464, w491, w650, w756, w831] BT.lf))) [7, w208, w290, w391, w466, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w471, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w472, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w473, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w474, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w474, w491, w650, w756, w878] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w474, w491, w650, w806, w831] BT.lf) [7, w208, w290, w391, w475, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w476, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w477, w491, w650, w756, w831] BT.lf)))))) [7, w208, w290, w391, w478, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w479, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w479, w491, w650, w756, w879] BT.lf) [7, w208, w290, w391, w479, w491, w723, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w480, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w481, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w482, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w483, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w484, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w484, w491, w650, w809, w831] (BT.nd BT.lf [7, w208, w290, w391, w484, w491, w726, w756, w831] BT.lf))) [7, w208, w290, w391, w485, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w486, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w487, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w488, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w489, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w491, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w493, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w494, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w495, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w496, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w497, w650, w756, w831] BT.lf)))) [7, w208, w290, w391, w491, w498, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w501, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w505, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w506, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w509, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w515, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w518, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w520, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w524, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w529, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w530, w650, w756, w831] BT.lf))) [7, w208, w290, w391, w491, w533, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w539, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w541, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w546, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w551, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w553, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w556, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w563, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w572, w650, w756, w831] BT.lf))))) [7, w208, w290, w391, w491, w573, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w576, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w581, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w596, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w597, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w600, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w604, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w605, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w607, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w611, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w613, w650, w756, w831] BT.lf))) [7, w208, w290, w391, w491, w615, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w618, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w622, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w625, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w636, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w637, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w638, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w639, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w640, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w641, w650, w756, w831] BT.lf)))) [7, w208, w290, w391, w491, w642, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w643, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w643, w650, w821, w831] BT.lf) [7, w208, w290, w391, w491, w644, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w645, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w646, w650, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w647, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w649, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w651, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w652, w756, w831] BT.lf))) [7, w208, w290, w391, w491, w650, w653, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w654, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w655, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w656, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w658, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w661, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w664, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w665, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w667, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w668, w756, w831] BT.lf))))))) [7, w208, w290, w391, w491, w650, w669, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w670, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w672, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w673, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w676, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w679, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w681, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w683, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w686, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w687, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w688, w756, w831] BT.lf))) [7, w208, w290, w391, w491, w650, w691, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w692, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w694, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w697, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w698, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w701, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w704, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w705, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w707, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w709, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w712, w756, w831] BT.lf)))) [7, w208, w290, w391, w491, w650, w714, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w718, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w719, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w721, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w723, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w724, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w725, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w726, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w728, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w731, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w739, w756, w831] BT.lf))) [7, w208, w290, w391, w491, w650, w749, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w750, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w751, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w752, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w753, w756, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w754, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w755, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w757, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w758, w831] BT.lf))))) [7, w208, w290, w391, w491, w650, w756, w759, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w760, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w762, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w763, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w764, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w767, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w770, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w772, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w773, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w774, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w777, w831] BT.lf))) [7, w208, w290, w391, w491, w650, w756, w778, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w780, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w783, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w785, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w786, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w787, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w788, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w789, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w791, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w794, w831] BT.lf)))) [7, w208, w290, w391, w491, w650, w756, w796, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w797, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w799, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w800, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w801, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w803, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w804, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w806, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w807, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w808, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w809, w831] BT.lf))) [7, w208, w290, w391, w491, w650, w756, w811, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w814, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w815, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w817, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w818, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w820, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w821, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w823, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w825, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w826, w831] BT.lf)))))) [7, w208, w290, w391, w491, w650, w756, w828, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w830, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w832] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w833] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w831, w835] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w836] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w837] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w838] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w840] BT.lf))) [7, w208, w290, w391, w491, w650, w756, w831, w843] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w846] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w848] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w850] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w854] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w831, w856] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w859] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w861] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w862] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w863] BT.lf)))) [7, w208, w290, w391, w491, w650, w756, w831, w867] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w870] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w871] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w872] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w873] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w875] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w831, w876] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w878] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w879] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w881] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w885] BT.lf))) [7, w208, w290, w391, w491, w650, w756, w831, w889] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w892] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w893] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w894] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w895] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w831, w896] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w897] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w898] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w899] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w900] BT.lf))))) [7, w208, w290, w391, w491, w650, w756, w831, w901] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w902] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w903] BT.lf) [7, w208, w290, w391, w491, w650, w756, w831, w904] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w831, w905] BT.lf) [7, w208, w290, w391, w491, w650, w756, w850] BT.lf)) [7, w208, w290, w391, w491, w650, w756, w854, w899] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w862] BT.lf) [7, w208, w290, w391, w491, w650, w756, w863, w899] BT.lf) [7, w208, w290, w391, w491, w650, w756, w878] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w879] BT.lf))) [7, w208, w290, w391, w491, w650, w756, w881, w894] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w756, w881, w899] BT.lf) [7, w208, w290, w391, w491, w650, w800, w831] BT.lf) [7, w208, w290, w391, w491, w650, w801, w831, w899] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w806, w831] BT.lf)) [7, w208, w290, w391, w491, w650, w809, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w811, w823, w831] BT.lf) [7, w208, w290, w391, w491, w650, w811, w831, w899] BT.lf) [7, w208, w290, w391, w491, w650, w821, w831] (BT.nd BT.lf [7, w208, w290, w391, w491, w650, w823, w831, w899] BT.lf)))) [7, w208, w290, w391, w491, w686, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w692, w756, w823, w831] BT.lf) [7, w208, w290, w391, w491, w704, w756, w831] BT.lf) [7, w208, w290, w391, w491, w709, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w712, w756, w823, w831] BT.lf) [7, w208, w290, w391, w491, w712, w756, w831, w894] BT.lf)) [7, w208, w290, w391, w491, w723, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w491, w726, w756, w831] BT.lf) [7, w208, w290, w391, w491, w728, w756, w823, w831] BT.lf) [7, w208, w290, w391, w491, w728, w756, w831, w894] (BT.nd BT.lf [7, w208, w290, w391, w505, w650, w756, w831] BT.lf))) [7, w208, w290, w391, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w563, w650, w756, w831] BT.lf) [7, w208, w290, w391, w581, w650, w756, w811, w831] BT.lf) [7, w208, w290, w391, w618, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w391, w622, w650, w756, w831, w881] BT.lf)) [7, w208, w290, w391, w643, w650, w725, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w391, w650, w725, w756, w831] BT.lf) [7, w208, w290, w391, w650, w728, w756, w831, w881] BT.lf) [7, w208, w290, w417, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w433, w491, w622, w650, w756, w831] BT.lf)))))))) [7, w208, w290, w445, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w459, w491, w650, w756, w831] BT.lf) [7, w208, w290, w466, w491, w622, w650, w756, w831] BT.lf) [7, w208, w290, w466, w491, w650, w756, w801, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w474, w491, w600, w650, w756, w831] BT.lf) [7, w208, w290, w474, w491, w622, w650, w756, w831] BT.lf)) [7, w208, w290, w479, w491, w607, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w479, w491, w622, w650, w756, w831] BT.lf) [7, w208, w290, w484, w491, w615, w650, w756, w831] BT.lf) [7, w208, w290, w484, w491, w622, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w491, w491, w622, w650, w756, w831] BT.lf))) [7, w208, w290, w491, w496, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w536, w622, w650, w756, w831] BT.lf) [7, w208, w290, w491, w581, w622, w650, w756, w831] BT.lf) [7, w208, w290, w491, w597, w622, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w600, w650, w756, w831] BT.lf) [7, w208, w290, w491, w605, w622, w650, w756, w831] BT.lf)) [7, w208, w290, w491, w607, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w613, w622, w650, w756, w831] BT.lf) [7, w208, w290, w491, w615, w650, w756, w831] BT.lf) [7, w208, w290, w491, w622, w622, w650, w756, w831] (BT.nd BT.lf [7, w208, w290, w491, w622, w625, w650, w756, w831] BT.lf)))) [7, w208, w290, w491, w622, w636, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w622, w638, w650, w756, w831] BT.lf) [7, w208, w290, w491, w622, w643, w650, w756, w831] BT.lf) [7, w208, w290, w491, w622, w650, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w673, w756, w831] BT.lf) [7, w208, w290, w491, w622, w650, w692, w756, w831] BT.lf)) [7, w208, w290, w491, w622, w650, w712, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w728, w756, w831] BT.lf) [7, w208, w290, w491, w622, w650, w749, w756, w831] BT.lf) [7, w208, w290, w491, w622, w650, w750, w756, w831] (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w756, w756, w831] BT.lf))) [7, w208, w290, w491, w622, w650, w756, w778, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w756, w789, w831] BT.lf) [7, w208, w290, w491, w622, w650, w756, w801, w831] BT.lf) [7, w208, w290, w491, w622, w650, w756, w811, w831] (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w756, w817, w831] BT.lf)) [7, w208, w290, w491, w622, w650, w756, w823, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w756, w831] BT.lf) [7, w208, w290, w491, w622, w650, w756, w831, w831] BT.lf) [7, w208, w290, w491, w622, w650, w756, w831, w854] (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w756, w831, w863] BT.lf))))) [7, w208, w290, w491, w622, w650, w756, w831, w873] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w756, w831, w881] BT.lf) [7, w208, w290, w491, w622, w650, w756, w831, w892] BT.lf) [7, w208, w290, w491, w622, w650, w756, w831, w894] (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w622, w650, w756, w831, w899] BT.lf) [7, w208, w290, w491, w638, w650, w701, w756, w831] BT.lf)) [7, w208, w290, w491, w643, w650, w707, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w491, w650, w701, w756, w831] BT.lf) [7, w208, w290, w491, w650, w707, w756, w831] BT.lf) [7, w208, w290, w491, w650, w712, w756, w801, w831] (BT.nd BT.lf [7, w208, w290, w491, w650, w712, w756, w831, w873] BT.lf))) [7, w208, w290, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w290, w622, w650, w756, w831, w881] BT.lf) [7, w208, w303, w391, w491, w650, w756, w831] BT.lf) [7, w208, w322, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w333, w391, w491, w650, w756, w831] BT.lf)) [7, w208, w343, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w357, w391, w466, w491, w650, w756, w831] BT.lf) [7, w208, w357, w391, w491, w581, w650, w756, w831] BT.lf) [7, w208, w357, w391, w491, w650, w692, w756, w831] (BT.nd BT.lf [7, w208, w361, w391, w440, w491, w650, w756, w831] BT.lf)))) [7, w208, w361, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w364, w391, w491, w581, w650, w756, w831] BT.lf) [7, w208, w367, w391, w491, w581, w650, w756, w831] BT.lf) [7, w208, w373, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w379, w391, w462, w491, w650, w756, w831] BT.lf) [7, w208, w379, w391, w491, w581, w650, w756, w831] BT.lf)) [7, w208, w391, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w433, w491, w581, w650, w756, w831] BT.lf) [7, w208, w391, w440, w491, w650, w756, w831] BT.lf) [7, w208, w391, w462, w491, w650, w756, w831] (BT.nd BT.lf [7, w208, w391, w466, w491, w581, w650, w756, w831] BT.lf))) [7, w208, w391, w466, w491, w650, w756, w831, w863] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w474, w491, w546, w650, w756, w831] BT.lf) [7, w208, w391, w474, w491, w581, w650, w756, w831] BT.lf) [7, w208, w391, w479, w491, w556, w650, w756, w831] (BT.nd BT.lf [7, w208, w391, w479, w491, w581, w650, w756, w831] BT.lf)) [7, w208, w391, w484, w491, w573, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w484, w491, w581, w650, w756, w831] BT.lf) [7, w208, w391, w491, w491, w581, w650, w756, w831] BT.lf) [7, w208, w391, w491, w497, w650, w756, w831] (BT.nd BT.lf [7, w208, w391, w491, w536, w581, w650, w756, w831] BT.lf)))))) [7, w208, w391, w491, w541, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w546, w650, w756, w831] BT.lf) [7, w208, w391, w491, w553, w581, w650, w756, w831] BT.lf) [7, w208, w391, w491, w553, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w556, w650, w756, w831] BT.lf) [7, w208, w391, w491, w563, w650, w756, w831] BT.lf)) [7, w208, w391, w491, w572, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w573, w650, w756, w831] BT.lf) [7, w208, w391, w491, w581, w581, w650, w756, w831] BT.lf) [7, w208, w391, w491, w581, w596, w650, w756, w831] (BT.nd BT.lf [7, w208, w391, w491, w581, w622, w650, w756, w831] BT.lf))) [7, w208, w391, w491, w581, w636, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w581, w638, w650, w756, w831] BT.lf) [7, w208, w391, w491, w581, w643, w650, w756, w831] BT.lf) [7, w208, w391, w491, w581, w650, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w673, w756, w831] BT.lf) [7, w208, w391, w491, w581, w650, w692, w756, w831] BT.lf)) [7, w208, w391, w491, w581, w650, w712, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w728, w756, w831] BT.lf) [7, w208, w391, w491, w581, w650, w739, w756, w831] BT.lf) [7, w208, w391, w491, w581, w650, w750, w756, w831] (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w756, w756, w831] BT.lf)))) [7, w208, w391, w491, w581, w650, w756, w778, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w756, w789, w831] BT.lf) [7, w208, w391, w491, w581, w650, w756, w801, w831] BT.lf) [7, w208, w391, w491, w581, w650, w756, w811, w831] (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w756, w815, w831] BT.lf) [7, w208, w391, w491, w581, w650, w756, w823, w831] BT.lf)) [7, w208, w391, w491, w581, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w756, w831, w831] BT.lf) [7, w208, w391, w491, w581, w650, w756, w831, w854] BT.lf) [7, w208, w391, w491, w581, w650, w756, w831, w863] (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w756, w831, w873] BT.lf))) [7, w208, w391, w491, w581, w650, w756, w831, w881] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w581, w650, w756, w831, w889] BT.lf) [7, w208, w391, w491, w581, w650, w756, w831, w894] BT.lf) [7, w208, w391, w491, w581, w650, w756, w831, w899] (BT.nd BT.lf [7, w208, w391, w491, w643, w650, w688, w756, w831] BT.lf)) [7, w208, w391, w491, w650, w688, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w208, w391, w491, w650, w692, w756, w831, w863] BT.lf) [7, w208, w391, w563, w650, w756, w831] BT.lf) [7, w208, w391, w581, w650, w756, w811, w831] (BT.nd BT.lf [7, w208, w491, w581, w622, w650, w756, w831] BT.lf))))) [7, w234, w290, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w234, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w241, w290, w327, w391, w491, w650, w756, w831] BT.lf) [7, w241, w290, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w241, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w242, w290, w391, w491, w536, w650, w756, w831] BT.lf)) [7, w246, w290, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w246, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w252, w290, w349, w391, w491, w650, w756, w831] BT.lf) [7, w252, w290, w391, w491, w536, w650, w756, w831] (BT.nd BT.lf [7, w252, w290, w391, w491, w650, w756, w831, w854] BT.lf))) [7, w252, w349, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w252, w391, w491, w536, w650, w756, w831] BT.lf) [7, w252, w391, w491, w650, w756, w831, w854] BT.lf) [7, w279, w290, w353, w391, w491, w650, w756, w831] (BT.nd BT.lf [7, w279, w290, w391, w491, w536, w650, w756, w831] BT.lf)) [7, w279, w290, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [7, w281, w290, w391, w491, w650, w756, w831, w854] BT.lf) [7, w290, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w290, w290, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [7, w290, w327, w391, w491, w650, w756, w831] BT.lf)))) [7, w290, w349, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w353, w391, w491, w650, w756, w831] BT.lf) [7, w290, w357, w391, w491, w536, w650, w756, w831] BT.lf) [7, w290, w357, w391, w491, w650, w756, w778, w831] (BT.nd (BT.nd BT.lf [7, w290, w357, w391, w491, w650, w756, w831, w854] BT.lf) [7, w290, w361, w391, w412, w491, w650, w756, w831] BT.lf)) [7, w290, w361, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w361, w391, w491, w650, w756, w831, w854] BT.lf) [7, w290, w362, w391, w491, w536, w650, w756, w831] BT.lf) [7, w290, w367, w391, w491, w536, w650, w756, w831] (BT.nd BT.lf [7, w290, w367, w391, w491, w650, w756, w831, w854] BT.lf))) [7, w290, w373, w391, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w373, w391, w491, w650, w756, w831, w854] BT.lf) [7, w290, w379, w391, w430, w491, w650, w756, w831] BT.lf) [7, w290, w379, w391, w491, w536, w650, w756, w831] (BT.nd BT.lf [7, w290, w379, w391, w491, w650, w756, w831, w854] BT.lf)) [7, w290, w381, w391, w491, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w381, w491, w650, w756, w831, w854] BT.lf) [7, w290, w391, w391, w491, w536, w650, w756, w831] BT.lf) [7, w290, w391, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [7, w290, w391, w412, w491, w650, w756, w831] BT.lf))))))) [7, w290, w391, w430, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w433, w491, w536, w650, w756, w831] BT.lf) [7, w290, w391, w433, w491, w650, w756, w831, w854] BT.lf) [7, w290, w391, w466, w491, w536, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w290, w391, w466, w491, w650, w756, w831, w854] BT.lf) [7, w290, w391, w474, w491, w509, w650, w756, w831] BT.lf)) [7, w290, w391, w474, w491, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w474, w491, w650, w756, w831, w854] BT.lf) [7, w290, w391, w479, w491, w520, w650, w756, w831] BT.lf) [7, w290, w391, w479, w491, w536, w650, w756, w831] (BT.nd BT.lf [7, w290, w391, w479, w491, w650, w756, w831, w854] BT.lf))) [7, w290, w391, w484, w491, w530, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w484, w491, w536, w650, w756, w831] BT.lf) [7, w290, w391, w484, w491, w650, w756, w831, w854] BT.lf) [7, w290, w391, w485, w491, w650, w756, w831, w854] (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w491, w536, w650, w756, w831] BT.lf) [7, w290, w391, w491, w491, w650, w756, w831, w854] BT.lf)) [7, w290, w391, w491, w498, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w506, w536, w650, w756, w831] BT.lf) [7, w290, w391, w491, w509, w650, w756, w831] BT.lf) [7, w290, w391, w491, w518, w536, w650, w756, w831] (BT.nd BT.lf [7, w290, w391, w491, w520, w650, w756, w831] BT.lf)))) [7, w290, w391, w491, w529, w536, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w530, w650, w756, w831] BT.lf) [7, w290, w391, w491, w536, w536, w650, w756, w831] BT.lf) [7, w290, w391, w491, w536, w581, w650, w756, w831] (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w536, w596, w650, w756, w831] BT.lf) [7, w290, w391, w491, w536, w622, w650, w756, w831] BT.lf)) [7, w290, w391, w491, w536, w625, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w536, w638, w650, w756, w831] BT.lf) [7, w290, w391, w491, w536, w643, w650, w756, w831] BT.lf) [7, w290, w391, w491, w536, w650, w650, w756, w831] (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w673, w756, w831] BT.lf))) [7, w290, w391, w491, w536, w650, w692, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w712, w756, w831] BT.lf) [7, w290, w391, w491, w536, w650, w728, w756, w831] BT.lf) [7, w290, w391, w491, w536, w650, w731, w756, w831] (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w750, w756, w831] BT.lf)) [7, w290, w391, w491, w536, w650, w756, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w756, w778, w831] BT.lf) [7, w290, w391, w491, w536, w650, w756, w789, w831] BT.lf) [7, w290, w391, w491, w536, w650, w756, w801, w831] (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w756, w811, w831] BT.lf))))) [7, w290, w391, w491, w536, w650, w756, w814, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w756, w823, w831] BT.lf) [7, w290, w391, w491, w536, w650, w756, w831] BT.lf) [7, w290, w391, w491, w536, w650, w756, w831, w831] (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w756, w831, w854] BT.lf) [7, w290, w391, w491, w536, w650, w756, w831, w863] BT.lf)) [7, w290, w391, w491, w536, w650, w756, w831, w873] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w756, w831, w881] BT.lf) [7, w290, w391, w491, w536, w650, w756, w831, w885] BT.lf) [7, w290, w391, w491, w536, w650, w756, w831, w894] (BT.nd BT.lf [7, w290, w391, w491, w536, w650, w756, w831, w899] BT.lf))) [7, w290, w391, w491, w581, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w622, w650, w756, w831, w854] BT.lf) [7, w290, w391, w491, w638, w650, w756, w831, w854] BT.lf) [7, w290, w391, w491, w643, w650, w670, w756, w831] (BT.nd BT.lf [7, w290, w391, w491, w643, w650, w756, w831, w854] BT.lf)) [7, w290, w391, w491, w644, w650, w756, w831, w854] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w650, w756, w831, w854] BT.lf) [7, w290, w391, w491, w650, w670, w756, w831] BT.lf) [7, w290, w391, w491, w650, w673, w756, w831, w854] (BT.nd BT.lf [7, w290, w391, w491, w650, w692, w756, w831, w854] BT.lf)))) [7, w290, w391, w491, w650, w712, w756, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w728, w756, w831, w854] BT.lf) [7, w290, w391, w491, w650, w750, w756, w774, w831] BT.lf) [7, w290, w391, w491, w650, w750, w756, w831, w854] (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w751, w756, w831, w854] BT.lf) [7, w290, w391, w491, w650, w756, w756, w831, w854] BT.lf)) [7, w290, w391, w491, w650, w756, w774, w831] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w778, w831, w854] BT.lf) [7, w290, w391, w491, w650, w756, w789, w831, w854] BT.lf) [7, w290, w391, w491, w650, w756, w801, w831, w854] (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w811, w831, w854] BT.lf))) [7, w290, w391, w491, w650, w756, w823, w831, w854] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w831, w831, w854] BT.lf) [7, w290, w391, w491, w650, w756, w831, w838] BT.lf) [7, w290, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w831, w854, w854] BT.lf)) [7, w290, w391, w491, w650, w756, w831, w854, w863] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w831, w854, w867] BT.lf) [7, w290, w391, w491, w650, w756, w831, w854, w873] BT.lf) [7, w290, w391, w491, w650, w756, w831, w854, w875] (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w831, w854, w881] BT.lf)))))) [7, w290, w391, w491, w650, w756, w831, w854, w885] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w831, w854, w894] BT.lf) [7, w290, w391, w491, w650, w756, w831, w854, w895] BT.lf) [7, w290, w391, w491, w650, w756, w831, w854, w899] (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w831, w854, w900] BT.lf) [7, w290, w391, w491, w650, w756, w831, w881, w885] BT.lf)) [7, w290, w391, w491, w650, w756, w831, w885] (BT.nd (BT.nd (BT.nd BT.lf [7, w290, w391, w491, w650, w756, w854, w899] BT.lf) [7, w290, w391, w536, w622, w650, w756, w831] BT.lf) [7, w290, w491, w536, w622, w650, w756, w831] (BT.nd BT.lf [7, w290, w491, w622, w650, w756, w831, w854] BT.lf))) [7, w290, w536, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [7, w391, w491, w536, w581, w650, w756, w831] BT.lf) [7, w391, w491, w581, w650, w756, w831, w854] BT.lf) [8, w15, w208, w290, w391, w491, w650, w756] (BT.nd BT.lf [8, w15, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [8, w28, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [8, w28, w208, w290, w391, w491, w650, w831] BT.lf) [8, w46, w208, w290, w391, w491, w650, w756, w831] BT.lf) [8, w46, w208, w290, w391, w491, w756, w831] (BT.nd BT.lf [8, w75, w208, w290, w391, w491, w650, w756, w831] BT.lf)))) [8, w75, w208, w290, w391, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w98, w208, w290, w391, w491, w650, w756, w831] BT.lf) [8, w98, w208, w290, w491, w650, w756, w831] BT.lf) [8, w117, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [8, w117, w208, w391, w491, w650, w756, w831] BT.lf) [8, w134, w208, w290, w391, w491, w650, w756, w831] BT.lf)) [8, w134, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [8, w148, w208, w290, w391, w491, w650, w756, w831] BT.lf) [8, w156, w208, w290, w391, w491, w650, w756, w831] BT.lf) [8, w166, w208, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [8, w173, w208, w290, w391, w491, w650, w756, w831] BT.lf))) [8, w185, w208, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w198, w208, w290, w391, w491, w650, w756, w831] BT.lf) [8, w208, w208, w290, w391, w491, w650, w756, w831] BT.lf) [8, w208, w234, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [8, w208, w241, w290, w391, w491, w650, w756, w831] BT.lf)) [8, w208, w246, w290, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w252, w290, w391, w491, w650, w756, w831] BT.lf) [8, w208, w252, w391, w491, w650, w756, w831] BT.lf) [8, w208, w279, w290, w391, w491, w650, w756, w831] (BT.nd BT.lf [8, w208, w290, w290, w391, w491, w650, w756, w831] BT.lf))))) [8, w208, w290, w357, w391, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w290, w361, w391, w491, w650, w756, w831] BT.lf) [8, w208, w290, w367, w391, w491, w650, w756, w831] BT.lf) [8, w208, w290, w373, w391, w491, w650, w756, w831] (BT.nd (BT.nd BT.lf [8, w208, w290, w379, w391, w491, w650, w756, w831] BT.lf) [8, w208, w290, w391, w391, w491, w650, w756, w831] BT.lf)) [8, w208, w290, w391, w433, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w290, w391, w466, w491, w650, w756, w831] BT.lf) [8, w208, w290, w391, w474, w491, w650, w756, w831] BT.lf) [8, w208, w290, w391, w479, w491, w650, w756, w831] (BT.nd BT.lf [8, w208, w290, w391, w484, w491, w650, w756, w831] BT.lf))) [8, w208, w290, w391, w491, w491, w650, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w290, w391, w491, w536, w650, w756, w831] BT.lf) [8, w208, w290, w391, w491, w581, w650, w756, w831] BT.lf) [8, w208, w290, w391, w491, w622, w650, w756, w831] (BT.nd BT.lf [8, w208, w290, w391, w491, w638, w650, w756, w831] BT.lf)) [8, w208, w290, w391, w491, w643, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w650, w756, w831] BT.lf) [8, w208, w290, w391, w491, w650, w673, w756, w831] BT.lf) [8, w208, w290, w391, w491, w650, w692, w756, w831] (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w712, w756, w831] BT.lf)))) [8, w208, w290, w391, w491, w650, w728, w756, w831] (BT.nd (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w750, w756, w831] BT.lf) [8, w208, w290, w391, w491, w650, w756, w756, w831] BT.lf) [8, w208, w290, w391, w491, w650, w756, w778, w831] (BT.nd (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w756, w789, w831] BT.lf) [8, w208, w290, w391, w491, w650, w756, w801, w831] BT.lf)) [8, w208, w290, w391, w491, w650, w756, w811, w831] (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w756, w823, w831] BT.lf) [8, w208, w290, w391, w491, w650, w756, w831] BT.lf) [8, w208, w290, w391, w491, w650, w756, w831, w831] (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w756, w831, w854] BT.lf))) [8, w208, w290, w391, w491, w650, w756, w831, w863] (BT.nd (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w756, w831, w873] BT.lf) [8, w208, w290, w391, w491, w650, w756, w831, w881] BT.lf) [8, w208, w290, w391, w491, w650, w756, w831, w894] (BT.nd BT.lf [8, w208, w290, w391, w491, w650, w756, w831, w899] BT.lf)) [8, w208, w290, w491, w622, w650, w756, w831] (BT.nd (BT.nd (BT.nd BT.lf [8, w208, w391, w491, w581, w650, w756, w831] BT.lf) [8, w290, w391, w491, w536, w650, w756, w831] BT.lf) [8, w290, w391, w491, w650, w756, w831, w854] (BT.nd BT.lf [9, w208, w290, w391, w491, w650, w756, w831] BT.lf)))))))))))

noncomputable def K_0 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 0).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_0 : K_0.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_1 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 8).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_1 : K_1.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_2 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 16).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_2 : K_2.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_3 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 24).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_3 : K_3.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_4 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 32).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_4 : K_4.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_5 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 40).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_5 : K_5.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_6 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 48).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_6 : K_6.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_7 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 56).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_7 : K_7.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_8 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 64).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_8 : K_8.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_9 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 72).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_9 : K_9.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_10 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 80).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_10 : K_10.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_11 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 88).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_11 : K_11.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_12 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 96).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_12 : K_12.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_13 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 104).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_13 : K_13.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_14 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 112).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_14 : K_14.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_15 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 120).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_15 : K_15.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_16 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 128).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_16 : K_16.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_17 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 136).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_17 : K_17.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_18 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 144).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_18 : K_18.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_19 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 152).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_19 : K_19.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_20 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 160).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_20 : K_20.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_21 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 168).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_21 : K_21.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_22 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 176).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_22 : K_22.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_23 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 184).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_23 : K_23.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_24 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 192).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_24 : K_24.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_25 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 200).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_25 : K_25.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_26 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 208).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_26 : K_26.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_27 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 216).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_27 : K_27.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_28 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 224).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_28 : K_28.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_29 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 232).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_29 : K_29.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_30 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 240).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_30 : K_30.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_31 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 248).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_31 : K_31.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_32 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 256).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_32 : K_32.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_33 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 264).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_33 : K_33.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_34 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 272).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_34 : K_34.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_35 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 280).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_35 : K_35.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_36 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 288).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_36 : K_36.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_37 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 296).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_37 : K_37.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_38 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 304).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_38 : K_38.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_39 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 312).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_39 : K_39.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_40 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 320).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_40 : K_40.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_41 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 328).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_41 : K_41.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_42 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 336).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_42 : K_42.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_43 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 344).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_43 : K_43.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_44 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 352).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_44 : K_44.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_45 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 360).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_45 : K_45.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_46 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 368).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_46 : K_46.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_47 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 376).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_47 : K_47.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_48 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 384).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_48 : K_48.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_49 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 392).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_49 : K_49.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_50 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 400).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_50 : K_50.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_51 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 408).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_51 : K_51.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_52 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 416).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_52 : K_52.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_53 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 424).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_53 : K_53.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_54 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 432).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_54 : K_54.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_55 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 440).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_55 : K_55.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_56 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 448).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_56 : K_56.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_57 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 456).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_57 : K_57.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_58 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 464).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_58 : K_58.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_59 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 472).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_59 : K_59.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_60 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 480).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_60 : K_60.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_61 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 488).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_61 : K_61.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_62 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 496).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_62 : K_62.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_63 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 504).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_63 : K_63.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_64 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 512).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_64 : K_64.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_65 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 520).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_65 : K_65.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_66 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 528).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_66 : K_66.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_67 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 536).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_67 : K_67.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_68 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 544).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_68 : K_68.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_69 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 552).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_69 : K_69.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_70 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 560).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_70 : K_70.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_71 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 568).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_71 : K_71.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_72 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 576).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_72 : K_72.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_73 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 584).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_73 : K_73.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_74 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 592).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_74 : K_74.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_75 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 600).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_75 : K_75.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_76 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 608).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_76 : K_76.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_77 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 616).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_77 : K_77.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_78 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 624).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_78 : K_78.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_79 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 632).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_79 : K_79.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_80 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 640).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_80 : K_80.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_81 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 648).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_81 : K_81.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_82 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 656).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_82 : K_82.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_83 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 664).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_83 : K_83.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_84 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 672).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_84 : K_84.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_85 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 680).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_85 : K_85.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_86 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 688).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_86 : K_86.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_87 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 696).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_87 : K_87.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_88 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 704).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_88 : K_88.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_89 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 712).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_89 : K_89.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_90 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 720).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_90 : K_90.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_91 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 728).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_91 : K_91.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_92 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 736).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_92 : K_92.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_93 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 744).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_93 : K_93.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_94 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 752).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_94 : K_94.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_95 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 760).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_95 : K_95.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_96 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 768).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_96 : K_96.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_97 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 776).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_97 : K_97.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_98 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 784).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_98 : K_98.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_99 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 792).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_99 : K_99.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_100 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 800).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_100 : K_100.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_101 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 808).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_101 : K_101.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_102 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 816).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_102 : K_102.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_103 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 824).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_103 : K_103.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_104 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 832).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_104 : K_104.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_105 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 840).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_105 : K_105.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_106 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 848).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_106 : K_106.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_107 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 856).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_107 : K_107.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_108 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 864).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_108 : K_108.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_109 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 872).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_109 : K_109.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_110 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 880).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_110 : K_110.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_111 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 888).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_111 : K_111.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_112 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 896).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_112 : K_112.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_113 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 904).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_113 : K_113.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_114 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 912).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_114 : K_114.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_115 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 920).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_115 : K_115.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_116 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 928).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_116 : K_116.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_117 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 936).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_117 : K_117.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_118 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 944).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_118 : K_118.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_119 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 952).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_119 : K_119.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_120 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 960).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_120 : K_120.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_121 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 968).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_121 : K_121.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_122 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 976).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_122 : K_122.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_123 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 984).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_123 : K_123.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_124 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 992).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_124 : K_124.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_125 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1000).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_125 : K_125.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_126 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1008).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_126 : K_126.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_127 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1016).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_127 : K_127.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_128 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1024).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_128 : K_128.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_129 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1032).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_129 : K_129.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_130 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1040).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_130 : K_130.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_131 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1048).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_131 : K_131.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_132 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1056).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_132 : K_132.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_133 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1064).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_133 : K_133.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_134 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1072).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_134 : K_134.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_135 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1080).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_135 : K_135.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_136 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1088).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_136 : K_136.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_137 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1096).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_137 : K_137.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_138 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1104).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_138 : K_138.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_139 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1112).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_139 : K_139.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_140 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1120).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_140 : K_140.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_141 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1128).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_141 : K_141.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_142 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1136).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_142 : K_142.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_143 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1144).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_143 : K_143.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_144 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1152).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_144 : K_144.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_145 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1160).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_145 : K_145.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_146 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1168).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_146 : K_146.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_147 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1176).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_147 : K_147.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_148 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1184).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_148 : K_148.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_149 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1192).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_149 : K_149.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_150 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1200).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_150 : K_150.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_151 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1208).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_151 : K_151.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_152 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1216).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_152 : K_152.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_153 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1224).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_153 : K_153.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_154 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1232).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_154 : K_154.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_155 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1240).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_155 : K_155.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_156 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1248).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_156 : K_156.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_157 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1256).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_157 : K_157.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_158 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1264).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_158 : K_158.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_159 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1272).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_159 : K_159.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_160 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1280).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_160 : K_160.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_161 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1288).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_161 : K_161.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_162 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1296).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_162 : K_162.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_163 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1304).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_163 : K_163.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_164 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1312).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_164 : K_164.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_165 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1320).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_165 : K_165.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_166 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1328).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_166 : K_166.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_167 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1336).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_167 : K_167.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_168 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1344).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_168 : K_168.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_169 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1352).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_169 : K_169.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_170 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1360).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_170 : K_170.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_171 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1368).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_171 : K_171.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_172 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1376).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_172 : K_172.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_173 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1384).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_173 : K_173.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_174 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1392).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_174 : K_174.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_175 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1400).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_175 : K_175.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_176 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1408).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_176 : K_176.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_177 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1416).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_177 : K_177.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_178 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1424).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_178 : K_178.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_179 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1432).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_179 : K_179.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_180 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1440).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_180 : K_180.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_181 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1448).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_181 : K_181.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_182 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1456).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_182 : K_182.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_183 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1464).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_183 : K_183.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_184 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1472).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_184 : K_184.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_185 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1480).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_185 : K_185.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_186 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1488).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_186 : K_186.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_187 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1496).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_187 : K_187.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_188 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1504).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_188 : K_188.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_189 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1512).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_189 : K_189.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_190 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1520).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_190 : K_190.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_191 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1528).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_191 : K_191.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_192 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1536).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_192 : K_192.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_193 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1544).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_193 : K_193.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_194 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1552).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_194 : K_194.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_195 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1560).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_195 : K_195.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_196 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1568).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_196 : K_196.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_197 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1576).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_197 : K_197.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_198 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1584).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_198 : K_198.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_199 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1592).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_199 : K_199.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_200 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1600).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_200 : K_200.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_201 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1608).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_201 : K_201.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_202 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1616).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_202 : K_202.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_203 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1624).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_203 : K_203.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_204 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1632).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_204 : K_204.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_205 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1640).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_205 : K_205.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_206 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1648).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_206 : K_206.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_207 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1656).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_207 : K_207.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_208 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1664).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_208 : K_208.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_209 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1672).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_209 : K_209.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_210 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1680).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_210 : K_210.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_211 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1688).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_211 : K_211.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_212 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1696).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_212 : K_212.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_213 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1704).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_213 : K_213.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_214 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1712).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_214 : K_214.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_215 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1720).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_215 : K_215.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_216 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1728).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_216 : K_216.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_217 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1736).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_217 : K_217.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_218 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1744).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_218 : K_218.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_219 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1752).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_219 : K_219.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_220 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1760).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_220 : K_220.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_221 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1768).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_221 : K_221.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_222 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1776).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_222 : K_222.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_223 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1784).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_223 : K_223.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_224 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1792).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_224 : K_224.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_225 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1800).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_225 : K_225.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_226 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1808).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_226 : K_226.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_227 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1816).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_227 : K_227.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_228 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1824).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_228 : K_228.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_229 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1832).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_229 : K_229.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_230 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1840).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_230 : K_230.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_231 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1848).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_231 : K_231.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_232 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1856).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_232 : K_232.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_233 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1864).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_233 : K_233.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_234 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1872).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_234 : K_234.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_235 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1880).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_235 : K_235.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_236 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1888).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_236 : K_236.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_237 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1896).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_237 : K_237.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_238 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1904).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_238 : K_238.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_239 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1912).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_239 : K_239.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_240 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1920).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_240 : K_240.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_241 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1928).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_241 : K_241.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_242 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1936).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_242 : K_242.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_243 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1944).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_243 : K_243.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_244 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1952).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_244 : K_244.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_245 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1960).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_245 : K_245.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_246 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1968).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_246 : K_246.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_247 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1976).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_247 : K_247.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_248 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1984).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_248 : K_248.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_249 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 1992).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_249 : K_249.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_250 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2000).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_250 : K_250.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_251 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2008).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_251 : K_251.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_252 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2016).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_252 : K_252.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_253 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2024).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_253 : K_253.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_254 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2032).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_254 : K_254.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_255 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2040).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_255 : K_255.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_256 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2048).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_256 : K_256.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_257 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2056).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_257 : K_257.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_258 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2064).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_258 : K_258.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_259 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2072).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_259 : K_259.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_260 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2080).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_260 : K_260.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_261 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2088).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_261 : K_261.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_262 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2096).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_262 : K_262.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_263 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2104).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_263 : K_263.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_264 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2112).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_264 : K_264.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_265 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2120).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_265 : K_265.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_266 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2128).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_266 : K_266.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_267 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2136).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_267 : K_267.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_268 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2144).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_268 : K_268.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_269 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2152).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_269 : K_269.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_270 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2160).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_270 : K_270.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_271 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2168).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_271 : K_271.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_272 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2176).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_272 : K_272.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_273 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2184).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_273 : K_273.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_274 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2192).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_274 : K_274.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_275 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2200).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_275 : K_275.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_276 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2208).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_276 : K_276.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_277 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2216).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_277 : K_277.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_278 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2224).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_278 : K_278.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_279 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2232).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_279 : K_279.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_280 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2240).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_280 : K_280.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_281 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2248).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_281 : K_281.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_282 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2256).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_282 : K_282.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_283 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2264).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_283 : K_283.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_284 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2272).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_284 : K_284.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_285 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2280).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_285 : K_285.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_286 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2288).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_286 : K_286.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_287 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2296).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_287 : K_287.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_288 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2304).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_288 : K_288.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_289 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2312).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_289 : K_289.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_290 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2320).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_290 : K_290.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_291 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2328).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_291 : K_291.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_292 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2336).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_292 : K_292.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_293 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2344).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_293 : K_293.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_294 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2352).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_294 : K_294.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_295 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2360).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_295 : K_295.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_296 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2368).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_296 : K_296.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_297 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2376).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_297 : K_297.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_298 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2384).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_298 : K_298.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_299 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2392).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_299 : K_299.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_300 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2400).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_300 : K_300.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_301 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2408).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_301 : K_301.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_302 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2416).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_302 : K_302.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_303 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2424).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_303 : K_303.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_304 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2432).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_304 : K_304.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_305 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2440).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_305 : K_305.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_306 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2448).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_306 : K_306.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_307 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2456).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_307 : K_307.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_308 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2464).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_308 : K_308.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_309 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2472).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_309 : K_309.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_310 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2480).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_310 : K_310.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_311 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2488).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_311 : K_311.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_312 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2496).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_312 : K_312.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_313 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2504).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_313 : K_313.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_314 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2512).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_314 : K_314.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_315 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2520).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_315 : K_315.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_316 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2528).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_316 : K_316.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_317 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2536).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_317 : K_317.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_318 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2544).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_318 : K_318.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_319 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2552).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_319 : K_319.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_320 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2560).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_320 : K_320.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_321 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2568).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_321 : K_321.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_322 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2576).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_322 : K_322.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_323 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2584).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_323 : K_323.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_324 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2592).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_324 : K_324.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_325 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2600).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_325 : K_325.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_326 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2608).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_326 : K_326.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_327 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2616).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_327 : K_327.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_328 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2624).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_328 : K_328.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_329 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2632).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_329 : K_329.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_330 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2640).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_330 : K_330.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_331 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2648).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_331 : K_331.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_332 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2656).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_332 : K_332.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_333 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2664).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_333 : K_333.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_334 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2672).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_334 : K_334.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_335 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2680).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_335 : K_335.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_336 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2688).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_336 : K_336.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_337 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2696).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_337 : K_337.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

noncomputable def K_338 : List (List ℕ × List (ℕ × ℕ)) := ((T_cert.toList.drop 2704).take 8).map (fun k => (k, []))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem c_338 : K_338.all (fun kh => stepOK M_ Y_ PD_ PM_ [] T_cert kh.1 kh.2) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hK_cert : T_cert.toList = ((((((((K_0 ++ K_1) ++ (K_2 ++ (K_3 ++ K_4))) ++ ((K_5 ++ K_6) ++ (K_7 ++ (K_8 ++ K_9)))) ++ (((K_10 ++ K_11) ++ (K_12 ++ (K_13 ++ K_14))) ++ ((K_15 ++ (K_16 ++ K_17)) ++ (K_18 ++ (K_19 ++ K_20))))) ++ ((((K_21 ++ K_22) ++ (K_23 ++ (K_24 ++ K_25))) ++ ((K_26 ++ K_27) ++ (K_28 ++ (K_29 ++ K_30)))) ++ (((K_31 ++ K_32) ++ (K_33 ++ (K_34 ++ K_35))) ++ ((K_36 ++ (K_37 ++ K_38)) ++ (K_39 ++ (K_40 ++ K_41)))))) ++ (((((K_42 ++ K_43) ++ (K_44 ++ (K_45 ++ K_46))) ++ ((K_47 ++ K_48) ++ (K_49 ++ (K_50 ++ K_51)))) ++ (((K_52 ++ K_53) ++ (K_54 ++ (K_55 ++ K_56))) ++ ((K_57 ++ (K_58 ++ K_59)) ++ (K_60 ++ (K_61 ++ K_62))))) ++ ((((K_63 ++ K_64) ++ (K_65 ++ (K_66 ++ K_67))) ++ ((K_68 ++ K_69) ++ (K_70 ++ (K_71 ++ K_72)))) ++ (((K_73 ++ K_74) ++ (K_75 ++ (K_76 ++ K_77))) ++ ((K_78 ++ (K_79 ++ K_80)) ++ (K_81 ++ (K_82 ++ K_83))))))) ++ ((((((K_84 ++ K_85) ++ (K_86 ++ (K_87 ++ K_88))) ++ ((K_89 ++ K_90) ++ (K_91 ++ (K_92 ++ K_93)))) ++ (((K_94 ++ K_95) ++ (K_96 ++ (K_97 ++ K_98))) ++ ((K_99 ++ (K_100 ++ K_101)) ++ (K_102 ++ (K_103 ++ K_104))))) ++ ((((K_105 ++ K_106) ++ (K_107 ++ (K_108 ++ K_109))) ++ ((K_110 ++ K_111) ++ (K_112 ++ (K_113 ++ K_114)))) ++ (((K_115 ++ K_116) ++ (K_117 ++ (K_118 ++ K_119))) ++ ((K_120 ++ (K_121 ++ K_122)) ++ (K_123 ++ (K_124 ++ K_125)))))) ++ (((((K_126 ++ K_127) ++ (K_128 ++ (K_129 ++ K_130))) ++ ((K_131 ++ K_132) ++ (K_133 ++ (K_134 ++ K_135)))) ++ (((K_136 ++ K_137) ++ (K_138 ++ (K_139 ++ K_140))) ++ ((K_141 ++ (K_142 ++ K_143)) ++ (K_144 ++ (K_145 ++ K_146))))) ++ ((((K_147 ++ K_148) ++ (K_149 ++ (K_150 ++ K_151))) ++ ((K_152 ++ (K_153 ++ K_154)) ++ (K_155 ++ (K_156 ++ K_157)))) ++ (((K_158 ++ K_159) ++ (K_160 ++ (K_161 ++ K_162))) ++ ((K_163 ++ (K_164 ++ K_165)) ++ (K_166 ++ (K_167 ++ K_168)))))))) ++ (((((((K_169 ++ K_170) ++ (K_171 ++ (K_172 ++ K_173))) ++ ((K_174 ++ K_175) ++ (K_176 ++ (K_177 ++ K_178)))) ++ (((K_179 ++ K_180) ++ (K_181 ++ (K_182 ++ K_183))) ++ ((K_184 ++ (K_185 ++ K_186)) ++ (K_187 ++ (K_188 ++ K_189))))) ++ ((((K_190 ++ K_191) ++ (K_192 ++ (K_193 ++ K_194))) ++ ((K_195 ++ K_196) ++ (K_197 ++ (K_198 ++ K_199)))) ++ (((K_200 ++ K_201) ++ (K_202 ++ (K_203 ++ K_204))) ++ ((K_205 ++ (K_206 ++ K_207)) ++ (K_208 ++ (K_209 ++ K_210)))))) ++ (((((K_211 ++ K_212) ++ (K_213 ++ (K_214 ++ K_215))) ++ ((K_216 ++ K_217) ++ (K_218 ++ (K_219 ++ K_220)))) ++ (((K_221 ++ K_222) ++ (K_223 ++ (K_224 ++ K_225))) ++ ((K_226 ++ (K_227 ++ K_228)) ++ (K_229 ++ (K_230 ++ K_231))))) ++ ((((K_232 ++ K_233) ++ (K_234 ++ (K_235 ++ K_236))) ++ ((K_237 ++ (K_238 ++ K_239)) ++ (K_240 ++ (K_241 ++ K_242)))) ++ (((K_243 ++ K_244) ++ (K_245 ++ (K_246 ++ K_247))) ++ ((K_248 ++ (K_249 ++ K_250)) ++ (K_251 ++ (K_252 ++ K_253))))))) ++ ((((((K_254 ++ K_255) ++ (K_256 ++ (K_257 ++ K_258))) ++ ((K_259 ++ K_260) ++ (K_261 ++ (K_262 ++ K_263)))) ++ (((K_264 ++ K_265) ++ (K_266 ++ (K_267 ++ K_268))) ++ ((K_269 ++ (K_270 ++ K_271)) ++ (K_272 ++ (K_273 ++ K_274))))) ++ ((((K_275 ++ K_276) ++ (K_277 ++ (K_278 ++ K_279))) ++ ((K_280 ++ K_281) ++ (K_282 ++ (K_283 ++ K_284)))) ++ (((K_285 ++ K_286) ++ (K_287 ++ (K_288 ++ K_289))) ++ ((K_290 ++ (K_291 ++ K_292)) ++ (K_293 ++ (K_294 ++ K_295)))))) ++ (((((K_296 ++ K_297) ++ (K_298 ++ (K_299 ++ K_300))) ++ ((K_301 ++ K_302) ++ (K_303 ++ (K_304 ++ K_305)))) ++ (((K_306 ++ K_307) ++ (K_308 ++ (K_309 ++ K_310))) ++ ((K_311 ++ (K_312 ++ K_313)) ++ (K_314 ++ (K_315 ++ K_316))))) ++ ((((K_317 ++ K_318) ++ (K_319 ++ (K_320 ++ K_321))) ++ ((K_322 ++ (K_323 ++ K_324)) ++ (K_325 ++ (K_326 ++ K_327)))) ++ (((K_328 ++ K_329) ++ (K_330 ++ (K_331 ++ K_332))) ++ ((K_333 ++ (K_334 ++ K_335)) ++ (K_336 ++ (K_337 ++ K_338))))))))).map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem hT_cert : ∀ x, T_cert.mem x = true → ∃ h, (stepOK M_ Y_ PD_ PM_ [] T_cert) x h = true :=
    cover (p := stepOK M_ Y_ PD_ PM_ [] T_cert) T_cert _ hK_cert (all_app (all_app (all_app (all_app (all_app (all_app (all_app (all_app c_0 c_1) (all_app c_2 (all_app c_3 c_4))) (all_app (all_app c_5 c_6) (all_app c_7 (all_app c_8 c_9)))) (all_app (all_app (all_app c_10 c_11) (all_app c_12 (all_app c_13 c_14))) (all_app (all_app c_15 (all_app c_16 c_17)) (all_app c_18 (all_app c_19 c_20))))) (all_app (all_app (all_app (all_app c_21 c_22) (all_app c_23 (all_app c_24 c_25))) (all_app (all_app c_26 c_27) (all_app c_28 (all_app c_29 c_30)))) (all_app (all_app (all_app c_31 c_32) (all_app c_33 (all_app c_34 c_35))) (all_app (all_app c_36 (all_app c_37 c_38)) (all_app c_39 (all_app c_40 c_41)))))) (all_app (all_app (all_app (all_app (all_app c_42 c_43) (all_app c_44 (all_app c_45 c_46))) (all_app (all_app c_47 c_48) (all_app c_49 (all_app c_50 c_51)))) (all_app (all_app (all_app c_52 c_53) (all_app c_54 (all_app c_55 c_56))) (all_app (all_app c_57 (all_app c_58 c_59)) (all_app c_60 (all_app c_61 c_62))))) (all_app (all_app (all_app (all_app c_63 c_64) (all_app c_65 (all_app c_66 c_67))) (all_app (all_app c_68 c_69) (all_app c_70 (all_app c_71 c_72)))) (all_app (all_app (all_app c_73 c_74) (all_app c_75 (all_app c_76 c_77))) (all_app (all_app c_78 (all_app c_79 c_80)) (all_app c_81 (all_app c_82 c_83))))))) (all_app (all_app (all_app (all_app (all_app (all_app c_84 c_85) (all_app c_86 (all_app c_87 c_88))) (all_app (all_app c_89 c_90) (all_app c_91 (all_app c_92 c_93)))) (all_app (all_app (all_app c_94 c_95) (all_app c_96 (all_app c_97 c_98))) (all_app (all_app c_99 (all_app c_100 c_101)) (all_app c_102 (all_app c_103 c_104))))) (all_app (all_app (all_app (all_app c_105 c_106) (all_app c_107 (all_app c_108 c_109))) (all_app (all_app c_110 c_111) (all_app c_112 (all_app c_113 c_114)))) (all_app (all_app (all_app c_115 c_116) (all_app c_117 (all_app c_118 c_119))) (all_app (all_app c_120 (all_app c_121 c_122)) (all_app c_123 (all_app c_124 c_125)))))) (all_app (all_app (all_app (all_app (all_app c_126 c_127) (all_app c_128 (all_app c_129 c_130))) (all_app (all_app c_131 c_132) (all_app c_133 (all_app c_134 c_135)))) (all_app (all_app (all_app c_136 c_137) (all_app c_138 (all_app c_139 c_140))) (all_app (all_app c_141 (all_app c_142 c_143)) (all_app c_144 (all_app c_145 c_146))))) (all_app (all_app (all_app (all_app c_147 c_148) (all_app c_149 (all_app c_150 c_151))) (all_app (all_app c_152 (all_app c_153 c_154)) (all_app c_155 (all_app c_156 c_157)))) (all_app (all_app (all_app c_158 c_159) (all_app c_160 (all_app c_161 c_162))) (all_app (all_app c_163 (all_app c_164 c_165)) (all_app c_166 (all_app c_167 c_168)))))))) (all_app (all_app (all_app (all_app (all_app (all_app (all_app c_169 c_170) (all_app c_171 (all_app c_172 c_173))) (all_app (all_app c_174 c_175) (all_app c_176 (all_app c_177 c_178)))) (all_app (all_app (all_app c_179 c_180) (all_app c_181 (all_app c_182 c_183))) (all_app (all_app c_184 (all_app c_185 c_186)) (all_app c_187 (all_app c_188 c_189))))) (all_app (all_app (all_app (all_app c_190 c_191) (all_app c_192 (all_app c_193 c_194))) (all_app (all_app c_195 c_196) (all_app c_197 (all_app c_198 c_199)))) (all_app (all_app (all_app c_200 c_201) (all_app c_202 (all_app c_203 c_204))) (all_app (all_app c_205 (all_app c_206 c_207)) (all_app c_208 (all_app c_209 c_210)))))) (all_app (all_app (all_app (all_app (all_app c_211 c_212) (all_app c_213 (all_app c_214 c_215))) (all_app (all_app c_216 c_217) (all_app c_218 (all_app c_219 c_220)))) (all_app (all_app (all_app c_221 c_222) (all_app c_223 (all_app c_224 c_225))) (all_app (all_app c_226 (all_app c_227 c_228)) (all_app c_229 (all_app c_230 c_231))))) (all_app (all_app (all_app (all_app c_232 c_233) (all_app c_234 (all_app c_235 c_236))) (all_app (all_app c_237 (all_app c_238 c_239)) (all_app c_240 (all_app c_241 c_242)))) (all_app (all_app (all_app c_243 c_244) (all_app c_245 (all_app c_246 c_247))) (all_app (all_app c_248 (all_app c_249 c_250)) (all_app c_251 (all_app c_252 c_253))))))) (all_app (all_app (all_app (all_app (all_app (all_app c_254 c_255) (all_app c_256 (all_app c_257 c_258))) (all_app (all_app c_259 c_260) (all_app c_261 (all_app c_262 c_263)))) (all_app (all_app (all_app c_264 c_265) (all_app c_266 (all_app c_267 c_268))) (all_app (all_app c_269 (all_app c_270 c_271)) (all_app c_272 (all_app c_273 c_274))))) (all_app (all_app (all_app (all_app c_275 c_276) (all_app c_277 (all_app c_278 c_279))) (all_app (all_app c_280 c_281) (all_app c_282 (all_app c_283 c_284)))) (all_app (all_app (all_app c_285 c_286) (all_app c_287 (all_app c_288 c_289))) (all_app (all_app c_290 (all_app c_291 c_292)) (all_app c_293 (all_app c_294 c_295)))))) (all_app (all_app (all_app (all_app (all_app c_296 c_297) (all_app c_298 (all_app c_299 c_300))) (all_app (all_app c_301 c_302) (all_app c_303 (all_app c_304 c_305)))) (all_app (all_app (all_app c_306 c_307) (all_app c_308 (all_app c_309 c_310))) (all_app (all_app c_311 (all_app c_312 c_313)) (all_app c_314 (all_app c_315 c_316))))) (all_app (all_app (all_app (all_app c_317 c_318) (all_app c_319 (all_app c_320 c_321))) (all_app (all_app c_322 (all_app c_323 c_324)) (all_app c_325 (all_app c_326 c_327)))) (all_app (all_app (all_app c_328 c_329) (all_app c_330 (all_app c_331 c_332))) (all_app (all_app c_333 (all_app c_334 c_335)) (all_app c_336 (all_app c_337 c_338)))))))))

def f : BFn 7 := fun x => Y_.testBit (PEqualNP.MetaComplexity.tableIndex x)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem upper : HasCircuitSize 7 f 10 :=
  ⟨⟨[⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.and, [7, 11]⟩, ⟨GateOp.or, [12, 6]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [8, 15]⟩], 16⟩, by simp [FanInTwo], by decide, by decide +kernel⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem lower : ∀ t, HasCircuitSize 7 f t → 10 ≤ t :=
  lb_cert f L_ M_ Y_ XS_ PD_ PM_ [] T_cert 9 10 rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ⟨pt 7 0, pt 7 127, by decide +kernel⟩ (by decide +kernel) (by decide +kernel) hT_cert (by decide +kernel)

end PEqualNP.Outside.V_meta_108580__k10_aux

theorem PEqualNP.Outside.V_meta_108580__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (0xfffffffcfffffff0ffeeffecffa00000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (0xfffffffcfffffff0ffeeffecffa00000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_108580__k10_aux.upper, PEqualNP.Outside.V_meta_108580__k10_aux.lower⟩
