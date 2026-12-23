import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.PathNatural
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.WallsOut

/-!
# The numbers of walls out

For straight members and start intervals chosen naturally for data there are natural smooth
numbers: a radius along the axis above the ends of the intervals and a given function, and a
number of the other walls far enough for the straight moves over the window of this radius, above
the ends and another function.  With them the window and the walls cover the start intervals.

## Main definitions

* `TangleGeneral.Higher.boxReach J`: a bound of the ends of intervals.
* `TangleGeneral.Higher.reachWindow J M`: the window of a radius.
* `TangleGeneral.Higher.StraightStarts`: natural straight members and start intervals.
* `TangleGeneral.Higher.StraightStarts.radius`, `number`: **the numbers.**

## Main results

* `TangleGeneral.Higher.StraightStarts.number_spec`: **they are far and cover the intervals.**
-/

open CategoryTheory Opposite Matrix Set HigherBord
open scoped ContDiff unitInterval

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Reach

variable {k n l m : ℕ} {kk : Fin (k + (n + 1)) → ℕ} (J : ∀ i, IntSimplex (kk i) l)

/-- A bound of the ends of the intervals, at least one. -/
def boxReach : C(ExtSimplex l, ℝ) :=
  ⟨fun s ↦ 1 + ∑ i, (|(J i).a 0 s| + |(J i).b (Fin.last _) s|), by
    have ha := fun i ↦ (J i).continuous_a 0
    have hb := fun i ↦ (J i).continuous_b (Fin.last _)
    fun_prop⟩

/-- It bounds them. -/
theorem boxReach_spec (i : Fin (k + (n + 1))) (s : ExtSimplex l) :
    1 ≤ boxReach J s ∧ -boxReach J s ≤ (J i).a 0 s ∧ (J i).b (Fin.last _) s ≤ boxReach J s := by
  have h := Finset.single_le_sum (f := fun i ↦ |(J i).a 0 s| + |(J i).b (Fin.last _) s|)
    (fun i _ ↦ by positivity) (Finset.mem_univ i)
  have := Finset.sum_nonneg (s := Finset.univ)
    (f := fun i ↦ |(J i).a 0 s| + |(J i).b (Fin.last _) s|) fun i _ ↦ by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [boxReach, ContinuousMap.coe_mk] <;>
    linarith [neg_abs_le ((J i).a 0 s), le_abs_self ((J i).b (Fin.last _) s),
      abs_nonneg ((J i).a 0 s), abs_nonneg ((J i).b (Fin.last _) s)]

/-- It pulls back. -/
theorem boxReach_spatial (f : Fin (m + 1) → Fin (l + 1)) :
    boxReach (fun i ↦ (J i).spatial f) =
      (boxReach J).comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ :=
  rfl

/-- The window of a radius of the walls along the axis. -/
def reachWindow (M : C(ExtSimplex l, ℝ)) : AxisWindow (ExtSimplex l) where
  left := ⟨fun s ↦ -(M s + 1), by fun_prop⟩
  right := ⟨fun s ↦ M s + 1, by fun_prop⟩
  low := ⟨fun s ↦ (J (Fin.last (k + n))).a 0 s, (J (Fin.last (k + n))).continuous_a 0⟩
  high := ⟨fun s ↦ (J (Fin.last (k + n))).b (Fin.last _) s,
    (J (Fin.last (k + n))).continuous_b _⟩

/-- It pulls back. -/
theorem reachWindow_spatial (M : C(ExtSimplex l, ℝ)) (f : Fin (m + 1) → Fin (l + 1)) :
    reachWindow (fun i ↦ (J i).spatial f) (M.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) =
      (reachWindow J M).comap ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ :=
  rfl

variable {J}

/-- **Numbers above the bound cover the intervals.** -/
theorem coversBox_reachWindow {p : Fin (n + 1)} {N : ExtSimplex l → ℝ} {M : C(ExtSimplex l, ℝ)}
    (hN : ∀ s, boxReach J s ≤ N s) (hM : ∀ s, boxReach J s ≤ M s) :
    CoversBox p J (reachWindow J M) N M := by
  have key : ∀ i s, boxReach J s ≤ outRadius p N M i s := fun i s ↦ by
    have h₁ := (boxReach_spec J i s).1
    unfold outRadius
    split_ifs
    exacts [(hN s).trans (le_mul_of_one_le_left (by linarith [hN s]) (h₁.trans (hN s))), hN s,
      hM s]
  exact
    { left := fun s ↦ le_rfl
      right := fun s ↦ le_rfl
      low := fun s ↦ le_rfl
      high := fun s ↦ le_rfl
      below := fun i _ s ↦ (neg_le_neg (key i s)).trans (boxReach_spec J i s).2.1
      above := fun i _ s ↦ (boxReach_spec J i s).2.2.trans (key i s) }

end Reach

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {ι : Type} [Fintype ι]

/-- **Straight members and start intervals chosen naturally for data**, with slopes which read the
horizontal coordinates with a time at the axis `ax`. -/
structure StraightStarts (S : SimplexData X) (d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ)
    (a₀ : ι) (R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
      Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) where
  /-- The frames. -/
  frame : ∀ {L}, S.Data L → StraightFrame k n i L.unop.len
  /-- The start intervals. -/
  intervals : ∀ {L}, S.Data L → ∀ a, IntSimplex (d.unop a).len L.unop.len
  /-- The hypotheses of straight moves. -/
  isStraightFrame : ∀ {L} (D : S.Data L), IsStraightFrame (R D) (frame D)
  /-- The slope reads the horizontal coordinates with a time. -/
  reads : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)),
    i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R D t.1 a₀ *ᵥ x) a = (frame D).lift t.1 x r
  /-- It varies continuously. -/
  continuous : ∀ {L} (D : S.Data L) a b,
    Continuous fun t : ExtSimplex L.unop.len ↦ R D t.1 a₀ a b
  /-- All depend on the simplices alone. -/
  congr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    intervals D = intervals D' ∧ ∀ s : ExtSimplex L.unop.len,
      (frame D).fixed s.1 = (frame D').fixed s.1 ∧ R D s.1 a₀ = R D' s.1 a₀
  /-- They commute with maps of vertices. -/
  natural : ∀ {L L'} (f : L ⟶ L') (D : S.Data L),
    intervals (S.comap f D) = (fun a ↦ (intervals D a).spatial f.unop.toOrderHom) ∧
      ∀ s : ExtSimplex L'.unop.len,
        (frame (S.comap f D)).fixed s.1 =
            (frame D).fixed (ExtSimplex.map f.unop.toOrderHom s).1 ∧
          R (S.comap f D) s.1 a₀ = R D (ExtSimplex.map f.unop.toOrderHom s).1 a₀

namespace StraightStarts

variable {S : SimplexData X} {a₀ : ι} {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R) (g : NaturalFunction X)

/-- The bound of the ends, natural. -/
def reach : NaturalFunction X :=
  NaturalFunction.ofData S (fun D ↦ boxReach (T.intervals D))
    (fun h ↦ by rw [(T.congr h).1]) fun f D ↦ by
      rw [(T.natural f D).1, boxReach_spatial]
      rfl

/-- The bound at data. -/
theorem reach_value {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    T.reach.value (S.toSimplex D) = boxReach (T.intervals D) := by
  show boxReach (T.intervals (S.choose (S.toSimplex D))) = _
  rw [(T.congr (S.toSimplex_choose (S.toSimplex D))).1]

/-- **The radius of the walls along the axis**, above the ends and the function. -/
def radius : NaturalFunction X :=
  .choice (aboveMargins (NaturalFunction.map₂ max continuous_max T.reach g))

/-- **It is above both** and smooth. -/
theorem radius_spec {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    ExtSimplex.IsSmooth ((T.radius g).value (S.toSimplex D)) ∧ ∀ s,
      boxReach (T.intervals D) s ≤ (T.radius g).value (S.toSimplex D) s ∧
        g.value (S.toSimplex D) s < (T.radius g).value (S.toSimplex D) s := by
  refine ⟨(aboveMargins _).isSmooth_choice _, fun s ↦ ?_⟩
  have h : max (T.reach.value (S.toSimplex D) s) (g.value (S.toSimplex D) s) <
      (T.radius g).value (S.toSimplex D) s :=
    (aboveMargins (NaturalFunction.map₂ max continuous_max T.reach g)).allows_choice
      (S.toSimplex D) s
  rw [max_lt_iff, reach_value] at h
  exact ⟨h.1.le, h.2⟩

variable {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {p : Fin (n + 1)}
  (hp : (p : ℕ) = i)

/-- The straight moves over the windows of the radius, natural. -/
def path : NaturalPath p (straightRestSign n i) k I X :=
  NaturalPath.ofData S
    (fun D ↦ (T.isStraightFrame D).saddlePath hax hn (T.reads D) (T.continuous D))
    (fun D ↦ reachWindow (T.intervals D) ((T.radius g).value (S.toSimplex D)))
    (fun {_ D D'} h ↦ ⟨((T.isStraightFrame D').saddlePath_comap (T.isStraightFrame D) hax hn
        (T.reads D') (T.reads D) (T.continuous D') (T.continuous D) (ContinuousMap.id _)
        (fun s ↦ ((T.congr h).2 s).1) fun s ↦ ((T.congr h).2 s).2),
      by rw [(T.congr h).1, h]⟩)
    (fun f D ↦ ⟨(T.isStraightFrame D).saddlePath_comap (T.isStraightFrame _) hax hn
        (T.reads D) (T.reads _) (T.continuous D) (T.continuous _) (simplexParameter f)
        (fun s ↦ ((T.natural f D).2 s).1) fun s ↦ ((T.natural f D).2 s).2, by
      have e : (T.radius g).value (S.toSimplex (S.comap f D)) =
          ((T.radius g).value (S.toSimplex D)).comp (simplexParameter f) :=
        ContinuousMap.ext fun s ↦ by
          rw [S.toSimplex_comap, (T.radius g).value_map]
          rfl
      rw [(T.natural f D).1, e]
      exact reachWindow_spatial _ _ _⟩)
    fun D ↦ (T.isStraightFrame D).isSaddle_saddlePath hax hn (T.reads D) hp (T.continuous D)

/-- **The number of the other walls**: far enough, above the ends and the function. -/
def number (f : NaturalFunction X) : NaturalFunction X :=
  (T.path g hax hn hp).farAbove (NaturalFunction.map₂ max continuous_max T.reach f)

/-- **With the radius they are far and cover the start intervals.** -/
theorem number_spec (f : NaturalFunction X) {L : SimplexCategoryᵒᵖ} (D : S.Data L) :
    let N := (T.number g hax hn hp f).value (S.toSimplex D)
    let M := (T.radius g).value (S.toSimplex D)
    let W := reachWindow (T.intervals D) M
    ExtSimplex.IsSmooth N ∧ CoversBox p (T.intervals D) W N M ∧ ∀ s,
      IsFar p (straightRestSign n i)
        ((T.isStraightFrame D).saddlePath hax hn (T.reads D) (T.continuous D)) W s (N s) ∧
      0 ≤ N s ∧ 0 ≤ M s ∧ f.value (S.toSimplex D) s < N s := by
  intro N M W
  obtain ⟨hN, hs⟩ := (T.path g hax hn hp).farAbove_spec
    (NaturalFunction.map₂ max continuous_max T.reach f) (S.toSimplex D)
  have hpath : (T.path g hax hn hp).path (S.toSimplex D) =
        (T.isStraightFrame D).saddlePath hax hn (T.reads D) (T.continuous D) ∧
      (T.path g hax hn hp).window (S.toSimplex D) = W :=
    ⟨((T.isStraightFrame D).saddlePath_comap (T.isStraightFrame _) hax hn (T.reads D) (T.reads _)
        (T.continuous D) (T.continuous _) (ContinuousMap.id _)
        (fun s ↦ ((T.congr (S.toSimplex_choose (S.toSimplex D))).2 s).1)
        fun s ↦ ((T.congr (S.toSimplex_choose (S.toSimplex D))).2 s).2),
      show reachWindow (T.intervals (S.choose _)) _ = _ by
        rw [(T.congr (S.toSimplex_choose (S.toSimplex D))).1, S.toSimplex_choose]⟩
  have hb : ∀ s, boxReach (T.intervals D) s ≤ N s ∧ f.value (S.toSimplex D) s < N s := fun s ↦ by
    have h : max (T.reach.value (S.toSimplex D) s) (f.value (S.toSimplex D) s) < N s := (hs s).2
    rw [max_lt_iff, reach_value] at h
    exact ⟨h.1.le, h.2⟩
  have hM := fun s ↦ ((T.radius_spec g D).2 s).1
  refine ⟨hN, coversBox_reachWindow (fun s ↦ (hb s).1) hM, fun s ↦ ⟨?_, ?_, ?_, (hb s).2⟩⟩
  · have h := (hs s).1
    rwa [hpath.1, hpath.2] at h
  all_goals
    have h₁ := (boxReach_spec (T.intervals D) (Fin.last (k + n)) s).1
    linarith [(hb s).1, hM s]

end StraightStarts

end TangleGeneral.Higher
