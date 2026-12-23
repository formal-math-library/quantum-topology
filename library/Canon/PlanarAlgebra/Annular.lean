/-
Annular tangles and their action on tangles, after V. F. R. Jones, Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.Tangle
import Mathlib.Logic.Relation
import Mathlib.Tactic.CasesM

/-!
# Annular tangles

An annular tangle is a tangle with one hole: a box without a label, into which a tangle of the
right size can be put.  Isotopies of annular tangles keep the hole fixed, so the hole may
exchange heights with distant slices but makes no turn.

## Main definitions

* `PlanarAlgebraB.AnnularTangle`: lists of slices with exactly one hole, up to isotopy.
* `PlanarAlgebraB.AnnularTangle.act`: the tangle obtained by filling the hole.
-/

universe u

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-- Labels with one more label on each size of box, `none`, which marks a hole. -/
abbrev Holed (L : ℕ → Type u) (k : ℕ) : Type u :=
  Option (L k)

/-- A slice moved `j` strings to the right. -/
def Slice.shift (j : ℕ) : Slice L → Slice L
  | (i, t) => (j + i, t)

/-- The size of a slice that is a hole. -/
def Slice.hole : Slice (Holed L) → List ℕ
  | (_, Sum.inr ⟨k, none⟩) => [k]
  | (_, Sum.inr ⟨_, some _⟩) => []
  | (_, Sum.inl _) => []

/-- The sizes of the holes of a list of slices, from top to bottom. -/
def holes (w : List (Slice (Holed L))) : List ℕ :=
  w.flatMap Slice.hole

/-- A slice with the hole replaced by the slices `t`, moved to the place of the hole. -/
def Slice.fill (t : List (Slice L)) : Slice (Holed L) → List (Slice L)
  | (i, Sum.inr ⟨_, none⟩) => t.map (Slice.shift i)
  | (i, Sum.inr ⟨k, some x⟩) => [(i, Sum.inr ⟨k, x⟩)]
  | (i, Sum.inl c) => [(i, Sum.inl c)]

/-- A list of slices with every hole replaced by the slices `t`. -/
def fill (t : List (Slice L)) (w : List (Slice (Holed L))) : List (Slice L) :=
  w.flatMap (Slice.fill t)

theorem shade_add (s : Bool) (i j : ℕ) : shade s (i + j) = shade (shade s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (fun b => !b) ih

theorem Slice.top_shift (j : ℕ) (g : Slice L) : (g.shift j).top = g.top := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

theorem Slice.bot_shift (j : ℕ) (g : Slice L) : (g.shift j).bot = g.bot := by
  rcases g with ⟨i, (_ | _) | x⟩ <;> rfl

theorem Slice.pos_shift (j : ℕ) (g : Slice L) : (g.shift j).pos = j + g.pos := by
  rcases g with ⟨i, t⟩; rfl

theorem Slice.Fits.pos_add_top_le {s : Bool} {c : ℕ} {g : Slice L} (h : g.Fits s c) :
    g.pos + g.top ≤ c := by
  rcases g with ⟨i, (_ | _) | x⟩
  · exact h
  · exact h
  · exact h.1

theorem Slice.Fits.shift {s : Bool} {i c c' : ℕ} {g : Slice L} (h : g.Fits (shade s i) c)
    (hc : i + c ≤ c') : (g.shift i).Fits s c' := by
  rcases g with ⟨p, (_ | _) | x⟩
  · have h' : p + 2 ≤ c := h
    show i + p + 2 ≤ c'
    omega
  · have h' : p ≤ c := h
    show i + p ≤ c'
    omega
  · have h' : p + x.1 ≤ c ∧ shade (shade s i) p = false := h
    show i + p + x.1 ≤ c' ∧ shade s (i + p) = false
    exact ⟨by omega, (shade_add s i p).trans h'.2⟩

theorem Valid.shift {s : Bool} {i a b : ℕ} {w : List (Slice L)} (h : Valid (shade s i) a w b)
    (r : ℕ) : Valid s (i + a + r) (w.map (Slice.shift i)) (i + b + r) := by
  induction w generalizing a with
  | nil =>
    have h' : a = b := h
    subst h'
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    refine ⟨hg.shift (by omega), ?_⟩
    have := ih hw
    have htop := hg.pos_add_top_le
    rw [Slice.top_shift, Slice.bot_shift]
    have e : i + a + r - g.top + g.bot = i + (a - g.top + g.bot) + r := by omega
    rw [e]
    exact this

theorem Slice.shift_cap (i x : ℕ) : (Slice.cap x : Slice L).shift i = Slice.cap (i + x) := rfl
theorem Slice.shift_cup (i x : ℕ) : (Slice.cup x : Slice L).shift i = Slice.cup (i + x) := rfl
theorem Slice.shift_box (i x : ℕ) {k : ℕ} (y : L k) :
    (Slice.box x y).shift i = Slice.box (i + x) y := rfl

theorem Step.map_shift {p : Sigma L → Prop} {w w' : List (Slice L)} (h : Step p w w') (i : ℕ) :
    Step p (w.map (Slice.shift i)) (w'.map (Slice.shift i)) := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  refine ⟨u.map (Slice.shift i), v.map (Slice.shift i), l.map (Slice.shift i),
    l'.map (Slice.shift i), by simp, by simp, ?_⟩
  rcases h with ⟨⟨x, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨x, k, y, hp, rfl, rfl | rfl⟩
  · exact Or.inl ⟨⟨i + x, Or.inl rfl⟩, rfl⟩
  · exact Or.inl ⟨⟨i + x, Or.inr rfl⟩, rfl⟩
  · refine Or.inr (Or.inl ⟨g.shift i, t, d, ?_, ?_⟩)
    · rw [Slice.pos_shift, Slice.bot_shift]
      show [g.shift i, (i + (g.pos + g.bot + d), t)] = _
      simp [Nat.add_assoc]
    · rw [Slice.pos_shift, Slice.top_shift]
      show [(i + (g.pos + g.top + d), t), g.shift i] = _
      simp [Nat.add_assoc]
  · refine Or.inr (Or.inr ⟨i + x, k, y, hp, rfl, Or.inl ?_⟩)
    simp [Slice.shift_cap, Slice.shift_cup, Slice.shift_box, Nat.add_assoc, Function.comp_def]
  · refine Or.inr (Or.inr ⟨i + x, k, y, hp, rfl, Or.inr ?_⟩)
    simp [Slice.shift_cap, Slice.shift_cup, Slice.shift_box, Nat.add_assoc, Function.comp_def]

theorem holes_cons (g : Slice (Holed L)) (w : List (Slice (Holed L))) :
    holes (g :: w) = g.hole ++ holes w := by
  simp [holes]

theorem holes_append (w w' : List (Slice (Holed L))) : holes (w ++ w') = holes w ++ holes w' := by
  simp [holes]

theorem fill_cons (t : List (Slice L)) (g : Slice (Holed L)) (w : List (Slice (Holed L))) :
    fill t (g :: w) = g.fill t ++ fill t w := by
  simp [fill]

theorem fill_append (t : List (Slice L)) (w w' : List (Slice (Holed L))) :
    fill t (w ++ w') = fill t w ++ fill t w' := by
  simp [fill]

theorem Valid.fill {s : Bool} {a b j : ℕ} {t : List (Slice L)} {w : List (Slice (Holed L))}
    (ht : Valid false j t j) (hw : Valid s a w b) (hj : ∀ n ∈ holes w, n = j) :
    Valid s a (fill t w) b := by
  induction w generalizing a with
  | nil => exact hw
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [fill_cons]
    rw [holes_cons] at hj
    have hj' : ∀ n ∈ holes w, n = j := fun n hn => hj n (List.mem_append_right _ hn)
    rcases g with ⟨i, (_ | _) | ⟨k, _ | x⟩⟩
    · exact ⟨hg, ih hw hj'⟩
    · exact ⟨hg, ih hw hj'⟩
    · have hk : k = j := hj k (List.mem_append_left _ (List.mem_singleton_self k))
      subst hk
      have hg' : i + k ≤ a ∧ shade s i = false := hg
      have hw' : Valid s (a - k + k) w b := hw
      have e : a - k + k = a := by omega
      rw [e] at hw'
      have hs : Valid (shade s i) k t k := by rw [hg'.2]; exact ht
      have := hs.shift (a - (i + k))
      have e' : i + k + (a - (i + k)) = a := by omega
      rw [e'] at this
      exact this.append (ih hw' hj')
    · exact ⟨hg, ih hw hj'⟩

theorem fill_pair (t : List (Slice L)) (g g' : Slice (Holed L)) :
    fill t [g, g'] = g.fill t ++ g'.fill t := by
  simp [fill]

theorem fill_map_cap (t : List (Slice L)) (f : ℕ → ℕ) (l : List ℕ) :
    fill t (l.map fun n => Slice.cap (f n)) = l.map fun n => Slice.cap (f n) := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [List.map_cons, fill_cons, ih]; rfl

theorem fill_map_cup (t : List (Slice L)) (f : ℕ → ℕ) (l : List ℕ) :
    fill t (l.map fun n => Slice.cup (f n)) = l.map fun n => Slice.cup (f n) := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [List.map_cons, fill_cons, ih]; rfl

theorem shade_add_two (s : Bool) (n : ℕ) : shade s (n + 2) = shade s n := by
  show (!(!shade s n)) = shade s n
  simp

theorem shade_add_two_add (s : Bool) (p d : ℕ) : shade s (p + 2 + d) = shade s (p + d) := by
  rw [Nat.add_right_comm, shade_add_two]

theorem Exchange.valid {s : Bool} {c c' : ℕ} {l l' : List (Slice L)} (h : Exchange l l')
    (hl : Valid s c l c') : Valid s c l' c' := by
  obtain ⟨g, t, d, rfl, rfl⟩ := h
  rcases g with ⟨p, (_ | _) | x⟩ <;> rcases t with (_ | _) | y <;>
    simp only [Valid, Slice.Fits, Slice.top, Slice.bot, Slice.pos, shade_add_two_add,
      Nat.add_zero] at hl ⊢
  all_goals
    refine ?_
    repeat' constructor
    all_goals first | omega | simp_all

/-- Valid lists of slices that are joined by a chain of isotopy moves through valid lists. -/
def IsotopicB (s : Bool) (a b : ℕ) : List (Slice L) → List (Slice L) → Prop :=
  Relation.EqvGen fun w w' => Valid s a w b ∧ Valid s a w' b ∧ Step (fun _ => True) w w'

theorem IsotopicB.valid_iff {s : Bool} {a b : ℕ} {w w' : List (Slice L)}
    (h : IsotopicB s a b w w') : Valid s a w b ↔ Valid s a w' b := by
  induction h with
  | rel x y h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem IsotopicB.ofWord_eq {s : Bool} {a b : ℕ} {w w' : List (Slice L)}
    (h : IsotopicB s a b w w') (hw : Valid s a w b) (hw' : Valid s a w' b) :
    TangleB.ofWord w hw = TangleB.ofWord w' hw' := by
  induction h with
  | rel x y h => exact Quot.sound h.2.2
  | refl x => rfl
  | symm x y _ ih => exact (ih hw' hw).symm
  | trans x y z h₁ _ ih₁ ih₂ =>
    have hy := (IsotopicB.valid_iff h₁).1 hw
    exact (ih₁ hw hy).trans (ih₂ hy hw')

theorem IsotopicB.of_exchange {s : Bool} {a b : ℕ} {u v l l' : List (Slice L)}
    (h : Exchange l l') (hw : Valid s a (u ++ l ++ v) b) :
    IsotopicB s a b (u ++ l ++ v) (u ++ l' ++ v) :=
  Relation.EqvGen.rel _ _ ⟨hw, hw.context fun _ _ => h.valid,
    u, v, l, l', rfl, rfl, Or.inr (Or.inl h)⟩

/-- A slice on the right of a block of slices may be moved from below the block to above it. -/
theorem IsotopicB.block_up {s s' : Bool} {a b : ℕ} (t : List (Slice L)) (i d : ℕ)
    (κ : Bool ⊕ Sigma L) {a' b' : ℕ} (ht : Valid s' a' t b') (u v : List (Slice L))
    (hw : Valid s a (u ++ (t.map (Slice.shift i) ++ [(i + b' + d, κ)]) ++ v) b) :
    IsotopicB s a b (u ++ (t.map (Slice.shift i) ++ [(i + b' + d, κ)]) ++ v)
      (u ++ ((i + a' + d, κ) :: t.map (Slice.shift i)) ++ v) := by
  induction t generalizing u a' with
  | nil =>
    have e : a' = b' := ht
    subst e
    exact Relation.EqvGen.refl _
  | cons τ t ih =>
    obtain ⟨hτ, ht⟩ := ht
    have hle := hτ.pos_add_top_le
    have e₁ : u ++ ((τ :: t).map (Slice.shift i) ++ [(i + b' + d, κ)]) ++ v
        = (u ++ [τ.shift i]) ++ (t.map (Slice.shift i) ++ [(i + b' + d, κ)]) ++ v := by simp
    rw [e₁] at hw ⊢
    have h₁ := ih ht (u ++ [τ.shift i]) hw
    have hw₁ := (IsotopicB.valid_iff h₁).1 hw
    have e₂ : (u ++ [τ.shift i]) ++ ((i + (a' - τ.top + τ.bot) + d, κ) :: t.map (Slice.shift i)) ++ v
        = u ++ [τ.shift i, (i + (a' - τ.top + τ.bot) + d, κ)] ++ (t.map (Slice.shift i) ++ v) := by
      simp
    rw [e₂] at h₁ hw₁
    have hex : Exchange [τ.shift i, (i + (a' - τ.top + τ.bot) + d, κ)]
        [(i + a' + d, κ), τ.shift i] := by
      refine ⟨τ.shift i, κ, a' - τ.top - τ.pos + d, ?_, ?_⟩
      · rw [Slice.pos_shift, Slice.bot_shift]
        have : i + (a' - τ.top + τ.bot) + d = i + τ.pos + τ.bot + (a' - τ.top - τ.pos + d) := by omega
        rw [this]
      · rw [Slice.pos_shift, Slice.top_shift]
        have : i + a' + d = i + τ.pos + τ.top + (a' - τ.top - τ.pos + d) := by omega
        rw [this]
    have h₂ := IsotopicB.of_exchange hex hw₁
    have e₃ : u ++ [(i + a' + d, κ), τ.shift i] ++ (t.map (Slice.shift i) ++ v)
        = u ++ ((i + a' + d, κ) :: (τ :: t).map (Slice.shift i)) ++ v := by simp
    rw [e₃] at h₂
    exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- A slice on the left of a block of slices may be moved from above the block to below it. -/
theorem IsotopicB.block_down {s : Bool} {a b : ℕ} (t : List (Slice L)) (g : Slice L) (d : ℕ)
    (u v : List (Slice L))
    (hw : Valid s a (u ++ (g :: t.map (Slice.shift (g.pos + g.bot + d))) ++ v) b) :
    IsotopicB s a b (u ++ (g :: t.map (Slice.shift (g.pos + g.bot + d))) ++ v)
      (u ++ (t.map (Slice.shift (g.pos + g.top + d)) ++ [g]) ++ v) := by
  induction t generalizing u with
  | nil => exact Relation.EqvGen.refl _
  | cons τ t ih =>
    have e₁ : u ++ (g :: (τ :: t).map (Slice.shift (g.pos + g.bot + d))) ++ v
        = u ++ [g, τ.shift (g.pos + g.bot + d)] ++ (t.map (Slice.shift (g.pos + g.bot + d)) ++ v) := by
      simp
    rw [e₁] at hw ⊢
    have hex : Exchange [g, τ.shift (g.pos + g.bot + d)] [τ.shift (g.pos + g.top + d), g] := by
      rcases τ with ⟨q, κ⟩
      refine ⟨g, κ, d + q, ?_, ?_⟩
      · show [g, (g.pos + g.bot + d + q, κ)] = [g, (g.pos + g.bot + (d + q), κ)]
        rw [Nat.add_assoc (g.pos + g.bot)]
      · show [(g.pos + g.top + d + q, κ), g] = [(g.pos + g.top + (d + q), κ), g]
        rw [Nat.add_assoc (g.pos + g.top)]
    have h₁ := IsotopicB.of_exchange hex hw
    have hw₁ := (IsotopicB.valid_iff h₁).1 hw
    have e₂ : u ++ [τ.shift (g.pos + g.top + d), g] ++ (t.map (Slice.shift (g.pos + g.bot + d)) ++ v)
        = (u ++ [τ.shift (g.pos + g.top + d)]) ++ (g :: t.map (Slice.shift (g.pos + g.bot + d))) ++ v := by
      simp
    rw [e₂] at h₁ hw₁
    have h₂ := ih (u ++ [τ.shift (g.pos + g.top + d)]) hw₁
    have e₃ : (u ++ [τ.shift (g.pos + g.top + d)]) ++ (t.map (Slice.shift (g.pos + g.top + d)) ++ [g]) ++ v
        = u ++ ((τ :: t).map (Slice.shift (g.pos + g.top + d)) ++ [g]) ++ v := by simp
    rw [e₃] at h₂
    exact Relation.EqvGen.trans _ _ _ h₁ h₂

/-- Filling the hole is compatible with a height exchange in which at most one of the two
slices is the hole. -/
theorem IsotopicB.fill_exchange {t : List (Slice L)} {j : ℕ} (ht : Valid false j t j)
    {l l' : List (Slice (Holed L))} (h : Exchange l l') (hj : ∀ n ∈ holes l, n = j)
    (hone : (holes l).length ≤ 1) {s : Bool} {a b : ℕ} (u v : List (Slice L))
    (hw : Valid s a (u ++ fill t l ++ v) b) :
    IsotopicB s a b (u ++ fill t l ++ v) (u ++ fill t l' ++ v) := by
  obtain ⟨g, κ, d, rfl, rfl⟩ := h
  simp only [fill_pair] at hw ⊢
  rcases g with ⟨p, (_ | _) | ⟨n, _ | x⟩⟩ <;> rcases κ with c' | ⟨m, _ | y⟩
  · exact IsotopicB.of_exchange ⟨(p, Sum.inl false), Sum.inl c', d, rfl, rfl⟩ hw
  · have hm : m = j := hj m (by simp [holes, Slice.hole])
    subst hm
    exact IsotopicB.block_down t (p, Sum.inl false) d u v hw
  · exact IsotopicB.of_exchange ⟨(p, Sum.inl false), Sum.inr ⟨m, y⟩, d, rfl, rfl⟩ hw
  · exact IsotopicB.of_exchange ⟨(p, Sum.inl true), Sum.inl c', d, rfl, rfl⟩ hw
  · have hm : m = j := hj m (by simp [holes, Slice.hole])
    subst hm
    exact IsotopicB.block_down t (p, Sum.inl true) d u v hw
  · exact IsotopicB.of_exchange ⟨(p, Sum.inl true), Sum.inr ⟨m, y⟩, d, rfl, rfl⟩ hw
  · have hn : n = j := hj n (by simp [holes, Slice.hole])
    subst hn
    exact IsotopicB.block_up t p d (Sum.inl c') ht u v hw
  · simp [holes, Slice.hole] at hone
  · have hn : n = j := hj n (by simp [holes, Slice.hole])
    subst hn
    exact IsotopicB.block_up t p d (Sum.inr ⟨m, y⟩) ht u v hw
  · exact IsotopicB.of_exchange ⟨(p, Sum.inr ⟨n, x⟩), Sum.inl c', d, rfl, rfl⟩ hw
  · have hm : m = j := hj m (by simp [holes, Slice.hole])
    subst hm
    exact IsotopicB.block_down t (p, Sum.inr ⟨n, x⟩) d u v hw
  · exact IsotopicB.of_exchange ⟨(p, Sum.inr ⟨n, x⟩), Sum.inr ⟨m, y⟩, d, rfl, rfl⟩ hw

theorem fill_eq_of_holes_eq_nil {w : List (Slice (Holed L))} (h : holes w = [])
    (t t' : List (Slice L)) : fill t w = fill t' w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [holes_cons] at h
    obtain ⟨hg, hw⟩ := List.append_eq_nil_iff.1 h
    rw [fill_cons, fill_cons, ih hw]
    rcases g with ⟨i, (_ | _) | ⟨k, _ | x⟩⟩
    · rfl
    · rfl
    · cases hg
    · rfl

/-- A list of slices with one hole is filled by putting the given slices, moved to the place of
the hole, between two fixed lists. -/
theorem exists_fill_eq {w : List (Slice (Holed L))} {j : ℕ} (h : holes w = [j]) :
    ∃ (u v : List (Slice L)) (i : ℕ), ∀ t, fill t w = u ++ t.map (Slice.shift i) ++ v := by
  induction w with
  | nil => cases h
  | cons g w ih =>
    rw [holes_cons] at h
    rcases g with ⟨i, (_ | _) | ⟨k, _ | x⟩⟩
    · obtain ⟨u, v, n, hn⟩ := ih h
      exact ⟨(i, Sum.inl false) :: u, v, n, fun t => by rw [fill_cons, hn]; rfl⟩
    · obtain ⟨u, v, n, hn⟩ := ih h
      exact ⟨(i, Sum.inl true) :: u, v, n, fun t => by rw [fill_cons, hn]; rfl⟩
    · have hw : holes w = [] := (List.cons.inj h).2
      exact ⟨[], fill [] w, i, fun t => by rw [fill_cons, fill_eq_of_holes_eq_nil hw t []]; rfl⟩
    · obtain ⟨u, v, n, hn⟩ := ih h
      exact ⟨(i, Sum.inr ⟨k, x⟩) :: u, v, n, fun t => by rw [fill_cons, hn]; rfl⟩


/-- Filling the hole is compatible with the isotopy moves of lists with one hole. -/
theorem IsotopicB.fill_step {t : List (Slice L)} {j : ℕ} (ht : Valid false j t j) {s : Bool} {a b : ℕ}
    {w w' : List (Slice (Holed L))} (hw : Valid s a w b) (hw' : Valid s a w' b)
    (hj : holes w = [j]) (hj' : holes w' = [j]) (h : Step (fun x => x.2.isSome) w w') :
    IsotopicB s a b (fill t w) (fill t w') := by
  have hv : Valid s a (fill t w) b := Valid.fill ht hw (by simp [hj])
  have hv' : Valid s a (fill t w') b := Valid.fill ht hw' (by simp [hj'])
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  simp only [fill_append] at hv hv' ⊢
  rcases h with ⟨⟨i, rfl | rfl⟩, rfl⟩ | h | ⟨i, n, x, hp, rfl, rfl | rfl⟩
  · exact Relation.EqvGen.rel _ _ ⟨hv, hv', fill t u, fill t v, _, _, rfl, rfl,
      Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩⟩
  · exact Relation.EqvGen.rel _ _ ⟨hv, hv', fill t u, fill t v, _, _, rfl, rfl,
      Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩⟩
  · have hl : holes l <+: holes l ++ holes v := List.prefix_append _ _
    have hsub : (holes l ++ holes v) <:+ [j] := by
      rw [← hj, holes_append, holes_append, List.append_assoc]
      exact List.suffix_append _ _
    have hl' : (holes l).Sublist [j] := hl.sublist.trans hsub.sublist
    exact IsotopicB.fill_exchange ht h (fun n hn => List.mem_singleton.1 (hl'.subset hn))
      hl'.length_le (fill t u) (fill t v) hv
  · cases x with
    | none => cases hp
    | some y =>
      refine Relation.EqvGen.rel _ _ ⟨hv, hv', fill t u, fill t v, _, _, rfl, rfl,
        Or.inr (Or.inr ⟨i, n, y, trivial, rfl, Or.inl ?_⟩)⟩
      rw [fill_append, fill_cons, fill_map_cap, fill_map_cup]
      rfl
  · cases x with
    | none => cases hp
    | some y =>
      refine Relation.EqvGen.rel _ _ ⟨hv, hv', fill t u, fill t v, _, _, rfl, rfl,
        Or.inr (Or.inr ⟨i, n, y, trivial, rfl, Or.inr ?_⟩)⟩
      rw [fill_append, fill_cons, fill_map_cap, fill_map_cup]
      rfl

variable (L) in
/-- Labelled annular tangles up to isotopy: the annulus lies between an inner rectangle with
`j` end points on its top and bottom edges, the hole, and an outer rectangle with `k`.  An
annular tangle is given by the slices of the outer rectangle read from top to bottom, one of
them being the hole; isotopies fix both boundaries, so the hole exchanges heights with distant
slices and makes no turn. -/
def AnnularTangle (j k : ℕ) : Type u :=
  Quot fun w w' : { w : List (Slice (Holed L)) // Valid false k w k ∧ holes w = [j] } =>
    Step (fun x => x.2.isSome) w.1 w'.1

namespace AnnularTangle

variable {j k : ℕ}

/-- The class of a valid list of slices with one hole. -/
def ofWord (w : List (Slice (Holed L))) (h : Valid false k w k ∧ holes w = [j]) :
    AnnularTangle L j k :=
  Quot.mk _ ⟨w, h⟩

/-- The tangle obtained by surrounding a tangle with an annular tangle, that is, by putting it
into the hole. -/
def act : AnnularTangle L j k → TangleB L false j j → TangleB L false k k :=
  Quot.lift₂
    (fun w t => TangleB.ofWord (fill t.1 w.1)
      (Valid.fill t.2 w.2.1 fun n hn => List.mem_singleton.1 (w.2.2 ▸ hn)))
    (fun w t t' h => by
      obtain ⟨u, v, i, hi⟩ := exists_fill_eq w.2.2
      refine Quot.sound ?_
      show Step _ (fill t.1 w.1) (fill t'.1 w.1)
      rw [hi, hi]
      exact ((h.map_shift i).append_left u).append_right v)
    (fun w w' t h => (IsotopicB.fill_step t.2 w.2.1 w'.2.1 w.2.2 w'.2.2 h).ofWord_eq _ _)

theorem act_ofWord (w : List (Slice (Holed L))) (h : Valid false k w k ∧ holes w = [j])
    (t : List (Slice L)) (ht : Valid false j t j) :
    (ofWord w h).act (TangleB.ofWord t ht) =
      TangleB.ofWord (fill t w) (Valid.fill ht h.1 fun _ hn => List.mem_singleton.1 (h.2 ▸ hn)) :=
  rfl

end AnnularTangle

end PlanarAlgebraB
