/-
Tests for movies of plane diagrams.
-/
import Canon.Published.LinkMovie.PlaneMovie
import Canon.Lemmas.Diagram.BigonSigns
import Canon.Lemmas.Diagram.KinkSmoothing
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneMoveRelations
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.Links.LinkMovie.BirthStep
import Canon.Lemmas.Links.LinkMovie.SaddleCount
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Tests for `Published.LinkMovie.PlaneMovie`

* Births: a circle is born beside disjoint circles, and any simple closed curve in the empty plane;
  a birth adds one curve and no crossing.  No diagram arises from itself by a birth, a circle around
  the diagram and a figure-eight curve are not born, and the old curves keep their directions.  The
  birth of a circle in a link cobordism gives one in the plane diagrams.
* Saddles: a curve with a waist is cut into two loops.  Saddles are symmetric and change the number
  of curves by one, and the directions of the curves are respected.
* Movies: the steps can be undone, the Euler characteristic is births plus deaths minus saddles, and
  there are movies of a sphere and of a torus, with Euler characteristics `2` and `0`.
-/

noncomputable section

namespace Published.LinkMovie

namespace PlaneMovieSanity

open scoped ContDiff

open Set Diagram Diagram.PlaneDiagram Diagram.KinkSmoothing

variable {n m : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {D : PlaneDiagram n}
  {D' : PlaneDiagram m} {X Y Z : Σ n, PlaneDiagram n} {k : Knot.MoveKind}

/-! ### Diagrams that are the same picture outside a disc -/

/-- Two branches of a diagram through one point in the same direction are the same branch. -/
theorem sameParam_of_sameRay {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hr : SameRay ℝ (deriv (D i) s) (deriv (D j) t)) : SameParam i j s t := by
  by_contra hne
  obtain ⟨a, b, ha, -, hab⟩ := hr.exists_pos (D.deriv_ne_zero i s) (D.deriv_ne_zero j t)
  exact ha.ne' (LinearIndependent.pair_iff.1 (D.transversal h hne) a (-b)
    (by rw [hab, neg_smul, add_neg_cancel])).1

/-- The relation between two pictures is symmetric. -/
theorem agreeOutside_symm (h : AgreeOutside c r D D') : AgreeOutside c r D' D :=
  ⟨h.2, h.1⟩

/-- A crossing outside the disc is a crossing of every diagram along which the diagram runs. -/
theorem mem_crossings_of_runsAlongOutside (h : RunsAlongOutside c r D D')
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ Metric.ball c r) (hD : p ∈ D.crossings) :
    p ∈ D'.crossings := by
  obtain ⟨i, j, s, t, rfl, h2, hne⟩ := hD
  obtain ⟨i', s', h3, h4, -⟩ := h i s hp
  obtain ⟨j', t', h5, h6, -⟩ := h j t (h2 ▸ hp)
  refine ⟨i', j', s', t', h3, h5.trans h2, fun hs => hne (sameParam_of_sameRay h2.symm ?_)⟩
  rw [deriv_eq_of_sameParam D' hs] at h4
  exact h4.symm.trans h6 fun h0 => absurd h0 (D'.deriv_ne_zero _ _)

/-- Property. Outside the disc the two pictures have the same crossings. -/
theorem crossings_diff_ball_eq (h : AgreeOutside c r D D') :
    D.crossings \ Metric.ball c r = D'.crossings \ Metric.ball c r :=
  Set.ext fun _ => ⟨fun hp => ⟨mem_crossings_of_runsAlongOutside h.1 hp.2 hp.1, hp.2⟩,
    fun hp => ⟨mem_crossings_of_runsAlongOutside h.2 hp.2 hp.1, hp.2⟩⟩

/-- A curve of `D` that stays outside the open disc runs along a single curve of `D'`. -/
theorem exists_runsAlong (h : RunsAlongOutside c r D D') (i : Fin n)
    (hi : ∀ t, D i t ∉ Metric.ball c r) :
    ∃ j, ∀ t, ∃ u, D' j u = D i t ∧ SameRay ℝ (deriv (D' j) u) (deriv (D i) t) := by
  set A : Fin m → Set ℝ := fun j => {t | ∃ u, D' j u = D i t ∧
    SameRay ℝ (deriv (D' j) u) (deriv (D i) t)} with hA
  have hcov : ∀ t, ∃ j, t ∈ A j := fun t =>
    let ⟨j, u, h1, h2, _⟩ := h i t (hi t); ⟨j, u, h1, h2⟩
  have hdisj : ∀ j j' t, t ∈ A j → t ∈ A j' → j = j' := by
    rintro j j' t ⟨u, h1, h2⟩ ⟨u', h1', h2'⟩
    exact (sameParam_of_sameRay (h1.trans h1'.symm)
      (h2.trans h2'.symm fun h0 => absurd h0 (D.deriv_ne_zero _ _))).1
  have hclosed : ∀ j, IsClosed (A j) := by
    intro j
    have hK : IsClosed {x : ℝ × Icc (0 : ℝ) (2 * Real.pi) | D' j x.2 = D i x.1 ∧
        ‖deriv (D' j) x.2‖ • deriv (D i) x.1 = ‖deriv (D i) x.1‖ • deriv (D' j) x.2} := by
      have c1 := (D'.contDiff j).continuous
      have c2 := (D.contDiff i).continuous
      have c3 := (D'.contDiff j).continuous_deriv (by simp)
      have c4 := (D.contDiff i).continuous_deriv (by simp)
      exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
    convert isClosedMap_fst_of_compactSpace _ hK using 1
    ext t
    constructor
    · rintro ⟨u, h1, h2⟩
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos u 0
      rw [zsmul_eq_mul, zero_add] at hk
      have hs : SameParam j j (u + k * (2 * Real.pi)) u := ⟨rfl, k, by ring⟩
      refine ⟨(t, ⟨_, hk.1, hk.2.le⟩), ⟨?_, ?_⟩, rfl⟩
      · exact (apply_eq_of_sameParam D' hs).trans h1
      · rw [deriv_eq_of_sameParam D' hs]
        exact sameRay_iff_norm_smul_eq.1 h2
    · rintro ⟨⟨t', u⟩, ⟨h1, h2⟩, rfl⟩
      exact ⟨u, h1, sameRay_iff_norm_smul_eq.2 h2⟩
  obtain ⟨j, hj⟩ := hcov 0
  refine ⟨j, fun t => ?_⟩
  have hclopen : IsClopen (A j) := by
    refine ⟨hclosed j, ?_⟩
    have : (A j)ᶜ = ⋃ j' ∈ {j' | j' ≠ j}, A j' := by
      ext t
      simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro ht
        obtain ⟨j', hj'⟩ := hcov t
        exact ⟨j', fun e => ht (e ▸ hj'), hj'⟩
      · rintro ⟨j', hne, hj'⟩ ht
        exact hne (hdisj j' j t hj' ht)
    rw [← isClosed_compl_iff, this]
    exact (Set.toFinite _).isClosed_biUnion fun j' _ => hclosed j'
  have := hclopen.eq_univ ⟨0, hj⟩
  exact (this ▸ mem_univ t : t ∈ A j)

/-! ### Births -/

/-- Property. A birth neither makes nor removes a crossing. -/
theorem crossings_eq_of_isBirthIn (h : IsBirthIn c r D D') : D'.crossings = D.crossings := by
  obtain ⟨h1, ⟨k, h2, h3⟩, h4⟩ := h
  have e1 : D.crossings \ Metric.ball c r = D.crossings := by
    refine sdiff_eq_left.2 (Set.disjoint_left.2 ?_)
    rintro _ ⟨i, -, s, -, rfl, -⟩ hp
    exact h1 i s (Metric.ball_subset_closedBall hp)
  have e2 : D'.crossings \ Metric.ball c r = D'.crossings := by
    refine sdiff_eq_left.2 (Set.disjoint_left.2 ?_)
    rintro _ ⟨i, j, s, t, rfl, hj, hne⟩ hp
    obtain rfl := (h2 i s).1 hp
    exact h3 s ⟨i, j, s, t, rfl, hj, hne⟩
  rw [← e1, ← e2, crossings_diff_ball_eq h4]

/-- Property. A birth adds one curve to the diagram. -/
theorem eq_add_one_of_isBirthIn (h : IsBirthIn c r D D') : m = n + 1 := by
  obtain ⟨h1, ⟨k, h2, -⟩, h4⟩ := h
  have hD : ∀ i t, D i t ∉ Metric.ball c r := fun i t ht =>
    h1 i t (Metric.ball_subset_closedBall ht)
  have hD' : ∀ j : {j // j ≠ k}, ∀ t, D' j t ∉ Metric.ball c r := fun j t ht =>
    j.2 ((h2 j t).1 ht)
  choose f hf using fun i => exists_runsAlong h4.1 i (hD i)
  choose g hg using fun j : {j // j ≠ k} => exists_runsAlong h4.2 j.1 (hD' j)
  have hfk : ∀ i, f i ≠ k := by
    rintro i hi
    obtain ⟨u, hu, -⟩ := hf i 0
    have hb := (h2 (f i) u).2 hi
    rw [hu] at hb
    exact hD i 0 hb
  have hgf : ∀ i, g ⟨f i, hfk i⟩ = i := by
    intro i
    obtain ⟨u, h5, h6⟩ := hf i 0
    obtain ⟨v, h7, h8⟩ := hg ⟨f i, hfk i⟩ u
    exact (sameParam_of_sameRay (h7.trans h5)
      (h8.trans h6 fun h0 => absurd h0 (D'.deriv_ne_zero _ _))).1
  have hfg : ∀ j, f (g j) = j := by
    intro j
    obtain ⟨u, h5, h6⟩ := hg j 0
    obtain ⟨v, h7, h8⟩ := hf (g j) u
    exact (sameParam_of_sameRay (h7.trans h5)
      (h8.trans h6 fun h0 => absurd h0 (D.deriv_ne_zero _ _))).1
  have e : Fin n ≃ {j // j ≠ k} :=
    { toFun := fun i => ⟨f i, hfk i⟩
      invFun := g
      left_inv := hgf
      right_inv := fun j => Subtype.ext (hfg j) }
  have hc : Fintype.card (Option (Fin n)) = Fintype.card (Fin m) :=
    Fintype.card_congr (e.optionCongr.trans (Equiv.optionSubtypeNe k))
  simpa using hc.symm

/-- Example. One more circle is born beside `n` disjoint circles. -/
theorem isBirthIn_splitCircles (n : ℕ) : IsBirthIn !₂[3 * (n : ℝ), 0] (3 / 2)
    (PlaneExample.splitCircles n) (PlaneExample.splitCircles (n + 1)) := by
  have hnorm : ∀ (k : ℕ) (i : Fin k) (t : ℝ),
      ‖PlaneExample.splitCircles k i t - !₂[3 * (n : ℝ), 0]‖ ^ 2 =
        1 + 9 * ((n : ℝ) - i) ^ 2 - 6 * ((n : ℝ) - i) * Real.cos t := by
    intro k i t
    rw [plane_norm_sq, PlaneExample.splitCircles_apply]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hfar : ∀ (k : ℕ) (i : Fin k) (t : ℝ), (i : ℕ) < n →
      PlaneExample.splitCircles k i t ∉ Metric.closedBall !₂[3 * (n : ℝ), 0] (3 / 2) := by
    intro k i t hi h
    rw [mem_closedBall_iff_norm] at h
    have h1 := hnorm k i t
    have h2 : (1 : ℝ) ≤ (n : ℝ) - i := by
      have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hi
      linarith
    have h3 := Real.cos_le_one t
    have h4 := norm_nonneg (PlaneExample.splitCircles k i t - !₂[3 * (n : ℝ), 0])
    nlinarith
  have hnear : ∀ t, PlaneExample.splitCircles (n + 1) (Fin.last n) t ∈
      Metric.ball !₂[3 * (n : ℝ), 0] (3 / 2) := by
    intro t
    rw [mem_ball_iff_norm]
    have h1 := hnorm (n + 1) (Fin.last n) t
    simp only [Fin.val_last, sub_self] at h1
    nlinarith [norm_nonneg (PlaneExample.splitCircles (n + 1) (Fin.last n) t -
      !₂[3 * (n : ℝ), 0])]
  have hcast : ∀ (i : Fin n), PlaneExample.splitCircles (n + 1) i.castSucc =
      PlaneExample.splitCircles n i := fun i => funext fun t => by
    rw [PlaneExample.splitCircles_apply, PlaneExample.splitCircles_apply, Fin.val_castSucc]
  have hover : ∀ (k : ℕ) (i : Fin k) (t : ℝ), ¬ (PlaneExample.splitCircles k).IsOver i t := by
    intro k i t h
    obtain ⟨j, u, h1, h2⟩ := isOver_crossing _ h
    have : PlaneExample.splitCircles k i t ∈ (PlaneExample.splitCircles k).crossings :=
      ⟨i, j, t, u, rfl, h1.symm, h2⟩
    simp [PlaneExample.crossings_splitCircles] at this
  refine ⟨fun i t => hfar n i t i.2, ⟨Fin.last n, fun j u => ⟨fun h => ?_, ?_⟩, fun u => ?_⟩,
    fun i t _ => ⟨i.castSucc, t, ?_, ?_, ?_⟩, fun j u hj => ?_⟩
  · by_contra hne
    exact hfar (n + 1) j u (Fin.val_lt_last hne) (Metric.ball_subset_closedBall h)
  · rintro rfl
    exact hnear u
  · simp [PlaneExample.crossings_splitCircles]
  · rw [hcast]
  · rw [hcast]
  · exact iff_of_false (hover _ _ _) (hover _ _ _)
  · induction j using Fin.lastCases with
    | last => exact absurd (hnear u) hj
    | cast i =>
      exact ⟨i, u, by rw [hcast], by rw [hcast], iff_of_false (hover _ _ _) (hover _ _ _)⟩

/-- Example. Any simple closed curve is born from the empty diagram, in any disc around it. -/
theorem isBirthIn_of_empty (D : PlaneDiagram 0) {D' : PlaneDiagram 1} (h : D'.crossings = ∅)
    (hr : ∀ u, D' 0 u ∈ Metric.ball c r) : IsBirthIn c r D D' := by
  have h0 : ∀ j u, D' j u ∈ Metric.ball c r := fun j u => Subsingleton.elim 0 j ▸ hr u
  exact ⟨fun i => i.elim0, ⟨0, fun j u => iff_of_true (h0 j u) (Subsingleton.elim j 0),
    fun u => h ▸ Set.notMem_empty _⟩, fun i => i.elim0, fun j u hj => absurd (h0 j u) hj⟩

/-- Non-example. No diagram arises from itself by a birth. -/
theorem not_isBirthIn_self : ¬ IsBirthIn c r D D := by
  rintro ⟨h1, ⟨k, h2, -⟩, -⟩
  exact h1 k 0 (Metric.ball_subset_closedBall ((h2 k 0).2 rfl))

/-- Non-example. A circle around the diagram is not born in a disc: the disc would meet the
diagram. -/
theorem not_isBirthIn_nestedPlane : ¬ IsBirthIn c r Example.roundPlane Example.nestedPlane := by
  rintro ⟨h1, ⟨k, h2, -⟩, -⟩
  have hk : ∀ t, nestedCurve k t ∈ Metric.ball c r := fun t => (h2 k t).2 rfl
  refine h1 0 0 (Metric.ball_subset_closedBall ?_)
  have e0 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rw [Example.roundPlane_apply]
  rcases e0 k with rfl | rfl
  · simpa [nestedCurve] using hk 0
  · have h3 := (convex_ball c r) (hk 0) (hk Real.pi) (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
    convert h3 using 1
    ext i
    fin_cases i
    · simp [nestedCurve, roundCurve]
      norm_num
    · simp [nestedCurve, roundCurve]

/-- Non-example. A figure-eight curve is not born as a circle: the new curve has no crossing. -/
theorem not_isBirthIn_kinkPlane {D : PlaneDiagram 0} : ¬ IsBirthIn c r D Example.kinkPlane := by
  intro h
  have h1 := crossings_eq_of_isBirthIn h
  have h2 : D.crossings = ∅ := by
    ext p
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨i, -⟩
    exact i.elim0
  rw [Example.kinkPlane_crossings, h2] at h1
  exact (Set.singleton_ne_empty _) h1

/-- Non-example. When a circle is born, the circle already there keeps its direction. -/
theorem not_isBirthIn_reorient : ¬ IsBirthIn !₂[3, 0] (3 / 2) (PlaneExample.splitCircles 1)
    ((PlaneExample.splitCircles 2).reorient ![true, false]) := by
  set E := PlaneExample.splitCircles 2 with hE
  rintro ⟨-, -, h, -⟩
  have h0 : PlaneExample.splitCircles 1 0 = E 0 := funext fun t => by
    rw [hE, PlaneExample.splitCircles_apply, PlaneExample.splitCircles_apply]
    rfl
  obtain ⟨j, u, h1, h2, -⟩ := h 0 0 (by
    rw [mem_ball_iff_norm, not_lt, ← abs_of_nonneg (norm_nonneg _), ← sq_le_sq₀ (by norm_num)
      (abs_nonneg _), sq_abs, plane_norm_sq, PlaneExample.splitCircles_apply]
    norm_num)
  rw [h0] at h1 h2
  have hone : ∀ {i j s t}, E i s = E j t → SameParam i j s t := fun h => by
    by_contra hne
    have : E _ _ ∈ E.crossings := ⟨_, _, _, _, h, rfl, hne⟩
    simp [hE, PlaneExample.crossings_splitCircles] at this
  have h3 := hone h1
  obtain rfl : j = 0 := h3.1
  have h4 : deriv ((E.reorient ![true, false]) 0) u = -deriv (E 0) (-u) := deriv_comp_neg (E 0) u
  rw [h4, deriv_eq_of_sameParam E (s := -u) h3] at h2
  exact E.deriv_ne_zero 0 0 (eq_zero_of_sameRay_self_neg h2.symm)

/-- Property. The birth of a circle in a link cobordism between two frames of a movie is a birth in
their plane diagrams. -/
theorem exists_isBirthIn_of_isBirthStep {P Q : Σ P : PD, P.Orientation} {F : Knot.Frame P}
    {G : Knot.Frame Q} {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep P Q}
    (h : Knot.IsBirthStep F G E s) : ∃ c r, IsBirthIn c r F.diagram G.diagram :=
  Published.Links.LinkMovie.isBirthIn_of_isBirthStep h

/-! ### Saddles -/

/-- Property. A saddle read backwards is a saddle. -/
theorem isSaddleIn_symm (h : IsSaddleIn c r D D') : IsSaddleIn c r D' D := by
  obtain ⟨h1, ⟨i₁, i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂, h2, h3, h4, h5, h6, h7⟩, h8⟩ := h
  exact ⟨union_comm D.crossings _ ▸ h1, ⟨j₁, j₂, s₁, t₁, s₂, t₂, i₁, i₂, a₁, b₁, a₂, b₂, h3, h2,
    h4.symm, h7.symm, h6.symm, h5.symm⟩, h8.2, h8.1⟩

/-- Non-example. No diagram differs from itself by a saddle: the arcs are joined the other way. -/
theorem not_isSaddleIn_self : ¬ IsSaddleIn c r D D := by
  rintro ⟨h1, ⟨i₁, i₂, a₁, b₁, a₂, b₂, j₁, j₂, s₁, t₁, s₂, t₂, h2, h3, h4, h5, -, -⟩, -⟩
  obtain ⟨hab₁, -, hab₂, -, hdisj, hmeet, -⟩ := h2
  obtain ⟨hst, -, -, -, -, hmeet', -⟩ := h3
  -- the two families of arcs are the same part of the diagram
  have hin : ∀ u ∈ Icc s₁ t₁, OnArc i₁ a₁ b₁ j₁ u ∨ OnArc i₂ a₂ b₂ j₁ u := fun u hu =>
    (hmeet j₁ u).1 ((hmeet' j₁ u).2 (Or.inl ⟨rfl, 0, by simpa using hu⟩))
  -- points of the disc are passed only once
  have hone : ∀ {i j : Fin n} {s t : ℝ}, D i s = D j t → D j t ∈ Metric.closedBall c r →
      SameParam i j s t := fun h hb => by
    by_contra hne
    exact disjoint_left.1 h1 (Or.inl ⟨_, _, _, _, h, rfl, hne⟩) hb
  have harc : ∀ {i j : Fin n} {a b s t : ℝ}, SameParam i j s t → t ∈ Icc a b →
      OnArc j a b i s := by
    rintro i j a b s t ⟨rfl, k, hk⟩ ht
    exact ⟨rfl, -k, by push_cast; rwa [show s + -(k : ℝ) * (2 * Real.pi) = t by linarith]⟩
  have hs : OnArc i₁ a₁ b₁ j₁ s₁ :=
    harc (hone h4 ((hmeet _ _).2 (Or.inl ⟨rfl, 0, by simpa using hab₁.le⟩))) ⟨le_rfl, hab₁.le⟩
  have ht : OnArc i₂ a₂ b₂ j₁ t₁ :=
    harc (hone h5 ((hmeet _ _).2 (Or.inr ⟨rfl, 0, by simpa using hab₂.le⟩))) ⟨hab₂.le, le_rfl⟩
  -- the arc would pass from one of two disjoint closed sets to the other
  have hclosed : ∀ (i : Fin n) (a b : ℝ), IsClosed {u | OnArc i a b j₁ u} := fun i a b => by
    by_cases h : j₁ = i
    · simpa [OnArc, h] using isClosed_setOf_exists_add_mem_Icc a b
    · simp [OnArc, h]
  obtain ⟨u, -, hu1, hu2⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := s₁) (b := t₁))
    _ _ (hclosed i₁ a₁ b₁) (hclosed i₂ a₂ b₂) hin ⟨s₁, ⟨le_rfl, hst.le⟩, hs⟩
    ⟨t₁, ⟨hst.le, le_rfl⟩, ht⟩
  exact hdisj j₁ u hu1 hu2

/-- Property. A saddle joins two curves or cuts one curve into two. -/
theorem card_of_isSaddleIn (h : IsSaddleIn c r D D') : n = m + 1 ∨ m = n + 1 :=
  eq_add_one_or_eq_add_one_of_isSaddleIn h

/-- A closed curve with a waist: its upper and its lower arc come near each other in the
middle. -/
def waistCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sin t, √(loopSq (2 * t)) * Real.cos t]

theorem waistCurve_apply_zero (t : ℝ) : waistCurve t 0 = Real.sin t := rfl

theorem waistCurve_apply_one (t : ℝ) : waistCurve t 1 = √(loopSq (2 * t)) * Real.cos t := rfl

theorem halfSq_two_mul (t : ℝ) : halfSq (2 * t) = Real.sin t ^ 2 := by
  rw [halfSq, Real.cos_two_mul, Real.cos_sq']
  ring

/-- The curve with a waist is a diagram without crossings. -/
def waistPlane : PlaneDiagram 1 :=
  ofDisjoint (fun _ => waistCurve)
    (fun _ => by
      rw [contDiff_euclidean]
      intro c
      fin_cases c
      · exact Real.contDiff_sin
      · exact ((contDiff_loopSq.sqrt fun u => (loopSq_pos u).ne').comp
          (contDiff_const.mul contDiff_id)).mul Real.contDiff_cos)
    (fun _ t => by
      have h : loopSq (2 * (t + 2 * Real.pi)) = loopSq (2 * t) := by
        simp only [loopSq, halfSq_two_mul, Real.sin_add_two_pi]
      simp only [waistCurve, h, Real.sin_add_two_pi, Real.cos_add_two_pi])
    (fun _ t => by
      intro h0
      have hc : ContDiff ℝ ∞ fun t => √(loopSq (2 * t)) :=
        (contDiff_loopSq.sqrt fun u => (loopSq_pos u).ne').comp (contDiff_const.mul contDiff_id)
      have hd := (hc.differentiable (by simp) t).hasDerivAt
      have hw : HasDerivAt waistCurve !₂[Real.cos t,
          deriv (fun t => √(loopSq (2 * t))) t * Real.cos t + √(loopSq (2 * t)) * -Real.sin t] t := by
        rw [Knot.hasDerivAt_euclidean_iff]
        intro c
        fin_cases c
        · exact Real.hasDerivAt_sin t
        · exact hd.mul (Real.hasDerivAt_cos t)
      rw [hw.deriv] at h0
      have h1 : Real.cos t = 0 := congrFun (congrArg WithLp.ofLp h0) 0
      have h2 : deriv (fun t => √(loopSq (2 * t))) t * Real.cos t + √(loopSq (2 * t)) *
        -Real.sin t = 0 := congrFun (congrArg WithLp.ofLp h0) 1
      have h3 := (Real.sqrt_pos.2 (loopSq_pos (2 * t))).ne'
      have h4 := Real.sin_sq_add_cos_sq t
      rw [h1, mul_zero, zero_add, mul_neg, neg_eq_zero, mul_eq_zero, or_iff_right h3] at h2
      rw [h1, h2] at h4
      norm_num at h4)
    (fun i j s t h => by
      have h1 : Real.sin s = Real.sin t := congrFun (congrArg WithLp.ofLp h) 0
      have h2 : √(loopSq (2 * s)) * Real.cos s = √(loopSq (2 * t)) * Real.cos t :=
        congrFun (congrArg WithLp.ofLp h) 1
      have h3 : loopSq (2 * s) = loopSq (2 * t) := by
        simp only [loopSq, halfSq_two_mul, h1]
      rw [h3, mul_right_inj' (Real.sqrt_pos.2 (loopSq_pos (2 * t))).ne'] at h2
      exact ⟨Subsingleton.elim i j, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h2 h1⟩)

theorem waistPlane_apply (i : Fin 1) (t : ℝ) : waistPlane i t = waistCurve t := rfl

theorem crossings_waistPlane : waistPlane.crossings = ∅ := crossings_ofDisjoint _ _ _ _ _

/-- The two loops on the left and on the right of the waist, both run through clockwise. -/
def cutPlane : PlaneDiagram 2 := twoLoops.reorient ![false, true]

theorem crossings_cutPlane : cutPlane.crossings = ∅ :=
  (crossings_reorient _ _).trans (crossings_ofDisjoint _ _ _ _ _)

theorem cutPlane_apply (j : Fin 2) (u : ℝ) :
    cutPlane j u = !₂[loopSide j * √(loopSq u), loopSide j * (Real.sin u / 2)] := by
  have h : loopSq (-u) = loopSq u := by simp only [loopSq, halfSq, Real.cos_neg]
  fin_cases j
  · show loopCurve 0 u = _
    simp [loopCurve, loopSide]
  · show loopCurve 1 (-u) = _
    simp [loopCurve, loopSide, h, neg_div]

/-- The squared distance of a point of the curve with a waist from the middle of the waist. -/
theorem norm_sq_waistCurve (t : ℝ) :
    ‖waistCurve t‖ ^ 2 = Real.sin t ^ 2 + loopSq (2 * t) * (1 - Real.sin t ^ 2) := by
  rw [plane_norm_sq, waistCurve_apply_zero, waistCurve_apply_one, mul_pow,
    Real.sq_sqrt (loopSq_pos _).le, Real.cos_sq']

/-- A point of the curve with a waist is in the disc exactly if the point of the figure-eight curve
with the same parameter is. -/
theorem norm_sq_waistCurve_iff (t : ℝ) :
    (‖waistCurve t‖ ^ 2 ≤ 3 / 4 ↔ ‖kinkCurve t‖ ^ 2 ≤ 3 / 4) ∧
      (‖waistCurve t‖ ^ 2 < 3 / 4 ↔ ‖kinkCurve t‖ ^ 2 < 3 / 4) := by
  rw [norm_sq_waistCurve, norm_sq_kinkCurve]
  have h2 := Real.sin_sq_le_one t
  have h3 := sq_nonneg (Real.sin t)
  rcases le_total (1 / 4) (Real.sin t ^ 2) with h4 | h4
  · rw [loopSq_of_le (by rwa [halfSq_two_mul]), halfSq_two_mul]
    have h5 : Real.sin t ^ 2 + Real.sin t ^ 2 * (1 - Real.sin t ^ 2) =
        Real.sin t ^ 2 * (2 - Real.sin t ^ 2) := by ring
    rw [h5]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h5 := loopSq_le (2 * t)
    have h6 := loopSq_pos (2 * t)
    rw [halfSq_two_mul] at h5
    exact ⟨iff_of_true (by nlinarith) (by nlinarith), iff_of_true (by nlinarith) (by nlinarith)⟩

/-- Away from the waist the two curves coincide. -/
theorem waistCurve_eventuallyEq {j : Fin 2} {t : ℝ} (h1 : 0 < loopSide j * Real.sin t)
    (h2 : 1 / 4 < Real.sin t ^ 2) : waistCurve =ᶠ[nhds t] fun x => cutPlane j (2 * x) := by
  have c1 : Continuous fun x => loopSide j * Real.sin x := by fun_prop
  have c2 : Continuous fun x => Real.sin x ^ 2 := by fun_prop
  filter_upwards [c1.continuousAt.eventually_mem (Ioi_mem_nhds h1),
    c2.continuousAt.eventually_mem (Ioi_mem_nhds h2)] with x hx hx2
  have hroot : √(loopSq (2 * x)) = loopSide j * Real.sin x := by
    rw [loopSq_of_le (by rw [halfSq_two_mul]; exact le_of_lt hx2), halfSq_two_mul,
      Real.sqrt_eq_iff_eq_sq (sq_nonneg _) (le_of_lt hx), mul_pow, loopSide_sq, one_mul]
  rw [cutPlane_apply, waistCurve, hroot, ← mul_assoc, ← sq, loopSide_sq, one_mul,
    Real.sin_two_mul]
  congr 2
  ring_nf

/-- Away from the waist the two curves run in the same direction. -/
theorem waistCurve_sameRay {j : Fin 2} {t : ℝ} (h1 : 0 < loopSide j * Real.sin t)
    (h2 : 1 / 4 < Real.sin t ^ 2) : cutPlane j (2 * t) = waistCurve t ∧
      deriv waistCurve t = (2 : ℝ) • deriv (cutPlane j) (2 * t) := by
  have h := waistCurve_eventuallyEq h1 h2
  refine ⟨h.eq_of_nhds.symm, ?_⟩
  rw [h.deriv_eq]
  exact (((cutPlane.contDiff j).differentiable (by simp) (2 * t)).hasDerivAt.scomp t
    (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))).deriv

/-- The disc at the waist contains one arc of each loop. -/
theorem cutPlane_mem_iff (j : Fin 2) (u : ℝ) :
    (cutPlane j u ∈ Metric.closedBall 0 (discRadius 0) ↔
      twoLoops j u ∈ Metric.closedBall 0 (discRadius 0)) ∧
    (cutPlane j u ∈ Metric.ball 0 (discRadius 0) ↔
      twoLoops j u ∈ Metric.ball 0 (discRadius 0)) := by
  have h : ‖cutPlane j u‖ ^ 2 = ‖twoLoops j u‖ ^ 2 := by
    rw [twoLoops_apply, norm_sq_loopCurve, cutPlane_apply, plane_norm_sq]
    show (loopSide j * √(loopSq u)) ^ 2 + (loopSide j * (Real.sin u / 2)) ^ 2 = _
    rw [mul_pow, mul_pow, loopSide_sq, Real.sq_sqrt (loopSq_pos u).le, div_pow, Real.sin_sq]
    unfold halfSq
    ring
  rw [(mem_closedBall_iff _ _ rfl).1, (mem_closedBall_iff _ _ rfl).2,
    (mem_closedBall_iff _ _ rfl).1, (mem_closedBall_iff _ _ rfl).2, h]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- Example. The curve with a waist is cut at the waist into two loops. -/
theorem isSaddleIn_waistPlane : IsSaddleIn 0 (discRadius 0) waistPlane cutPlane := by
  have hpi := Real.pi_pos
  have hw : ∀ t, (waistPlane 0 t ∈ Metric.closedBall 0 (discRadius 0) ↔
      Example.kinkPlane 0 t ∈ Metric.closedBall 0 (discRadius 0)) ∧
      (waistPlane 0 t ∈ Metric.ball 0 (discRadius 0) ↔
        Example.kinkPlane 0 t ∈ Metric.ball 0 (discRadius 0)) := fun t => by
    rw [(mem_closedBall_iff _ _ rfl).1, (mem_closedBall_iff _ _ rfl).2,
      (mem_closedBall_iff _ _ rfl).1, (mem_closedBall_iff _ _ rfl).2]
    exact norm_sq_waistCurve_iff t
  have hroot : ∀ u, Real.cos u = 0 → √(loopSq u) = √2 / 2 := fun u hu => by
    have h : halfSq u = 1 / 2 := by rw [halfSq, hu]; norm_num
    rw [loopSq_of_le (by rw [h]; norm_num), h, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity),
      div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hend : ∀ t, Real.cos (2 * t) = 0 → waistPlane 0 t = !₂[Real.sin t, √2 / 2 * Real.cos t] :=
    fun t ht => by rw [waistPlane_apply, waistCurve, hroot _ ht]
  have hend' : ∀ j u, Real.cos u = 0 →
      cutPlane j u = !₂[loopSide j * (√2 / 2), loopSide j * (Real.sin u / 2)] := fun j u hu => by
    rw [cutPlane_apply, hroot _ hu]
  have hsq : √2 / 2 * (√2 / 2) = 1 / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have e1 : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have e2 : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have e3 : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
  refine ⟨?_, ⟨0, 0, -(Real.pi / 4), Real.pi / 4, 3 * Real.pi / 4, 5 * Real.pi / 4, 1, 0,
    -(Real.pi / 2), Real.pi / 2, -(Real.pi / 2), Real.pi / 2,
    ⟨by linarith, by linarith, by linarith, by linarith,
      kinkPlane_arcs_disjoint_meetsDisc.1, ?_, ?_⟩,
    ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [crossings_waistPlane, crossings_cutPlane, union_empty]
    exact empty_disjoint _
  · intro l u
    rw [Subsingleton.elim l 0, (hw u).1]
    exact kinkPlane_arcs_disjoint_meetsDisc.2.1 0 u
  · intro l u
    rw [Subsingleton.elim l 0, (hw u).2]
    exact kinkPlane_arcs_disjoint_meetsDisc.2.2 0 u
  · rintro l u ⟨rfl, -⟩ ⟨h, -⟩
    exact absurd h (by decide)
  · intro l u
    exact ((cutPlane_mem_iff l u).1.trans (twoLoops_meetsDisc.1 l u)).trans or_comm
  · intro l u
    exact ((cutPlane_mem_iff l u).2.trans (twoLoops_meetsDisc.2 l u)).trans or_comm
  · rw [hend _ (by rw [mul_neg, Real.cos_neg, e1]), hend' _ _ (by simp)]
    simp [loopSide, hsq, neg_div]
  · rw [e3, hend _ (by rw [mul_add, Real.cos_add_two_pi, e1]), hend' _ _ (by simp)]
    simp [loopSide, hsq, Real.sin_add_pi, Real.cos_add_pi]
  · rw [e2, hend _ (by rw [mul_sub, Real.cos_two_pi_sub, e1]), hend' _ _ (by simp)]
    simp [loopSide, hsq, neg_div]
  · rw [hend _ e1, hend' _ _ (by simp)]
    simp [loopSide, hsq]
  · intro i t ht
    rw [Subsingleton.elim i 0, (hw t).2, (mem_closedBall_iff _ _ rfl).2, Example.kinkPlane_apply,
      norm_sq_kinkCurve] at ht
    have h1 : 1 / 4 < Real.sin t ^ 2 := by nlinarith [Real.sin_sq_le_one t]
    obtain ⟨j, hj⟩ : ∃ j, 0 < loopSide j * Real.sin t := by
      rcases lt_trichotomy (Real.sin t) 0 with h | h | h
      · exact ⟨1, by simpa [loopSide] using h⟩
      · norm_num [h] at h1
      · exact ⟨0, by simpa [loopSide] using h⟩
    obtain ⟨h2, h3⟩ := waistCurve_sameRay hj h1
    refine ⟨j, 2 * t, h2, ?_, Iff.rfl⟩
    show SameRay ℝ _ (deriv waistCurve t)
    rw [h3]
    exact SameRay.sameRay_pos_smul_right _ two_pos
  · intro j u hu
    rw [(cutPlane_mem_iff j u).2, (mem_closedBall_iff _ _ rfl).2, twoLoops_apply,
      (norm_sq_loopCurve_le_iff j u).2, not_lt] at hu
    have h0 : Real.sin (u / 2) ^ 2 = halfSq u := by
      rw [← halfSq_two_mul, mul_div_cancel₀ _ two_ne_zero]
    obtain ⟨t, ⟨k, hk⟩, h1, h2⟩ : ∃ t, (∃ k : ℤ, 2 * t - u = k * (2 * Real.pi)) ∧
        0 < loopSide j * Real.sin t ∧ Real.sin t ^ 2 = halfSq u := by
      have hne : loopSide j * Real.sin (u / 2) ≠ 0 := by
        intro h
        have := congrArg (· ^ 2) h
        simp only [mul_pow, loopSide_sq, one_mul, h0] at this
        norm_num at this
        linarith
      rcases hne.lt_or_gt with h | h
      · exact ⟨u / 2 + Real.pi, ⟨1, by push_cast; ring⟩, by rw [Real.sin_add_pi]; linarith,
          by rw [Real.sin_add_pi, neg_sq, h0]⟩
      · exact ⟨u / 2, ⟨0, by push_cast; ring⟩, h, h0⟩
    obtain ⟨h3, h4⟩ := waistCurve_sameRay h1 (by rw [h2]; linarith)
    have h5 : SameParam j j (2 * t) u := ⟨rfl, k, hk⟩
    rw [apply_eq_of_sameParam cutPlane h5] at h3
    rw [deriv_eq_of_sameParam cutPlane h5] at h4
    refine ⟨0, t, h3.symm, ?_, Iff.rfl⟩
    show SameRay ℝ (deriv waistCurve t) _
    rw [h4]
    exact SameRay.sameRay_pos_smul_left _ two_pos

/-- Non-example. With one of the two loops run through the other way there is no saddle: the
directions of the curves are respected. -/
theorem not_isSaddleIn_twoLoops : ¬ IsSaddleIn 0 (discRadius 0) waistPlane twoLoops := by
  rintro ⟨-, -, h, -⟩
  have h1 : (0 : ℝ) < loopSide 1 * Real.sin (-(Real.pi / 2)) := by simp [loopSide]
  have h2 : (1 / 4 : ℝ) < Real.sin (-(Real.pi / 2)) ^ 2 := by norm_num
  obtain ⟨h3, h4⟩ := waistCurve_sameRay h1 h2
  obtain ⟨j, u, h5, h6, -⟩ := h 0 (-(Real.pi / 2)) (by
    rw [(mem_closedBall_iff _ _ rfl).2, waistPlane_apply, plane_norm_sq, waistCurve_apply_zero]
    norm_num [waistCurve_apply_one])
  have h7 : twoLoops j u = twoLoops 1 (-(2 * -(Real.pi / 2))) := h5.trans h3.symm
  have h8 := deriv_eq_of_sameParam twoLoops (sameParam_of_loopCurve_eq h7)
  have h9 : deriv (cutPlane 1) (2 * -(Real.pi / 2)) =
      -deriv (twoLoops 1) (-(2 * -(Real.pi / 2))) := deriv_comp_neg (twoLoops 1) _
  change SameRay ℝ _ (deriv waistCurve _) at h6
  rw [h4, h9, h8, smul_neg, ← neg_smul] at h6
  exact twoLoops.deriv_ne_zero 1 _ (eq_zero_of_sameRay_neg_smul_right (by norm_num) h6)

/-! ### Movies -/

/-- Property. Every elementary step can be undone by one of the reversed kind. -/
theorem isElementaryStep_reverse (h : IsElementaryStep k X Y) :
    IsElementaryStep k.reverse Y X := by
  cases h with
  | isotopy h => exact .isotopy h.symm
  | reidemeister h => exact .reidemeister h.reverse
  | birth h => exact .death h
  | death h => exact .birth h
  | saddle h => exact .saddle (isSaddleIn_symm h)

/-- Non-example. Nothing can die in the empty diagram. -/
theorem not_isElementaryStep_death {D : PlaneDiagram 0} : ¬ IsElementaryStep .death ⟨0, D⟩ Y := by
  rintro (_ | _ | _ | h)
  exact absurd (eq_add_one_of_isBirthIn h) (Nat.succ_ne_zero _).symm

/-- Property. An arrow of the quiver of movies that is a birth leads to a diagram with one more
curve. -/
theorem eq_add_one_of_hom (s : planeMovieQuiver.Hom X Y) (h : s.1 = .birth) : Y.1 = X.1 + 1 := by
  obtain ⟨k, s⟩ := s
  subst h
  cases s with
  | birth h => exact eq_add_one_of_isBirthIn h

/-- Property. A step that leads away from the empty diagram gives at most one curve. -/
theorem le_one_of_hom {D : PlaneDiagram 0} (s : planeMovieQuiver.Hom ⟨0, D⟩ Y) : Y.1 ≤ 1 := by
  obtain ⟨k, s⟩ := s
  cases s with
  | isotopy h => exact zero_le_one
  | reidemeister h => exact zero_le_one
  | birth h => exact (eq_add_one_of_isBirthIn h).le
  | death h => exact absurd (eq_add_one_of_isBirthIn h) (Nat.succ_ne_zero _).symm
  | saddle h => exact h.2.1.choose.elim0

/-- Example. The movie of a single birth sweeps out a disc. -/
theorem euler_birth (h : IsBirthIn c r D D') : PlaneMovie.euler (X := ⟨n, D⟩) (Y := ⟨m, D'⟩)
    (@Quiver.Path.cons _ planeMovieQuiver _ _ _ (@Quiver.Path.nil _ planeMovieQuiver _)
      ⟨.birth, .birth h⟩) = 1 := rfl

/-- The movie `p` followed by one more step. -/
def snoc (p : PlaneMovie X Y) (h : IsElementaryStep k Y Z) : PlaneMovie X Z :=
  @Quiver.Path.cons _ planeMovieQuiver _ _ _ p ⟨k, h⟩

/-- The movie with a single diagram. -/
def single (X : Σ n, PlaneDiagram n) : PlaneMovie X X := @Quiver.Path.nil _ planeMovieQuiver X

/-- The movie `p` followed by the movie `q`. -/
def comp (p : PlaneMovie X Y) (q : PlaneMovie Y Z) : PlaneMovie X Z :=
  @Quiver.Path.comp _ planeMovieQuiver _ _ _ p q

/-- The kinds of the steps of a movie, in their order. -/
def kinds : ∀ {Y}, PlaneMovie X Y → List Knot.MoveKind
  | _, @Quiver.Path.nil _ planeMovieQuiver _ => []
  | _, @Quiver.Path.cons _ planeMovieQuiver _ _ _ p s => s.1 :: kinds p

/-- Property. The Euler characteristic is the number of births plus the number of deaths minus the
number of saddles. -/
theorem euler_eq_count (p : PlaneMovie X Y) :
    p.euler = (kinds p).count .birth + (kinds p).count .death - (kinds p).count .saddle := by
  induction p with
  | nil => simp [PlaneMovie.euler, kinds]
  | cons p s ih =>
    obtain ⟨k, h⟩ := s
    rw [PlaneMovie.euler, ih, kinds]
    cases k <;> simp [moveEuler] <;> ring

/-- Property. The Euler characteristics of consecutive movies add up. -/
theorem euler_comp (p : PlaneMovie X Y) (q : PlaneMovie Y Z) :
    (comp p q).euler = p.euler + q.euler := by
  induction q with
  | nil => exact (add_zero _).symm
  | cons q s ih => exact (congrArg (· + moveEuler s.1) ih).trans (add_assoc _ _ _)

/-- Property. A movie can be run backwards, and sweeps out a surface of the same Euler
characteristic. -/
theorem exists_reverse (p : PlaneMovie X Y) : ∃ q : PlaneMovie Y X, q.euler = p.euler := by
  induction p with
  | nil => exact ⟨single X, rfl⟩
  | cons p s ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨k, h⟩ := s
    refine ⟨comp (snoc (single _) (isElementaryStep_reverse h)) q, ?_⟩
    rw [euler_comp, hq, add_comm]
    refine congrArg (PlaneMovie.euler p + ·) ?_
    cases k <;> rfl

/-- Example. A circle is born in the empty plane and dies: the movie of a sphere. -/
theorem euler_sphere : ∃ p : PlaneMovie ⟨0, PlaneExample.splitCircles 0⟩
    ⟨0, PlaneExample.splitCircles 0⟩, kinds p = [.death, .birth] ∧ p.euler = 2 := by
  have h : IsBirthIn 0 2 (PlaneExample.splitCircles 0) Example.roundPlane :=
    isBirthIn_of_empty _ Example.roundPlane_crossings fun u => by
      rw [mem_ball_zero_iff, Example.roundPlane_apply, norm_roundCurve]
      norm_num
  exact ⟨snoc (snoc (single _) (.birth h)) (.death h), rfl, rfl⟩

/-- Example. A circle is born, it is cut into two, these are joined again, and the circle dies: the
movie of a torus. -/
theorem euler_torus : ∃ p : PlaneMovie ⟨0, PlaneExample.splitCircles 0⟩
    ⟨0, PlaneExample.splitCircles 0⟩, kinds p = [.death, .saddle, .saddle, .birth] ∧
      p.euler = 0 := by
  have h : IsBirthIn 0 2 (PlaneExample.splitCircles 0) waistPlane :=
    isBirthIn_of_empty _ crossings_waistPlane fun u => by
      have h1 := norm_sq_waistCurve u
      have h2 := loopSq_le (2 * u)
      have h3 := loopSq_pos (2 * u)
      rw [halfSq_two_mul] at h2
      rw [mem_ball_zero_iff, waistPlane_apply]
      nlinarith [norm_nonneg (waistCurve u), Real.sin_sq_le_one u, sq_nonneg (Real.sin u)]
  have h' := isSaddleIn_waistPlane
  exact ⟨snoc (snoc (snoc (snoc (single _) (.birth h)) (.saddle h')) (.saddle (isSaddleIn_symm h')))
    (.death h), rfl, rfl⟩

end PlaneMovieSanity

end Published.LinkMovie

end
