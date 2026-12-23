/-
Tests for Ricci flows with surgery.
-/
import Canon.Lemmas.Links3.RicciFlow.RoundSolution
import Canon.Lemmas.Links3.RicciFlow.ScalarEvolution
import Canon.Lemmas.Links3.RicciFlow.SphereTimesCircle
import Canon.Lemmas.Links3.RicciFlow.Surgery
import Canon.Lemmas.Links3.Riemannian.ConstantScalarCurvature
import Canon.Lemmas.Links3.Riemannian.FlatTorusCurvature
import Canon.Lemmas.Links3.Riemannian.SectionalCurvatureIn
import Canon.Lemmas.Links3.Riemannian.SelfCloseness
import Canon.Lemmas.Riemannian.ConstantCurvatureRicci
import Canon.Lemmas.Riemannian.Global.BallVolume
import Canon.Lemmas.Riemannian.Global.Scaling
import Canon.Lemmas.Riemannian.RoundSphere
import Canon.Published3.RicciFlow.WithSurgery

/-!
# Tests for Ricci flows with surgery

* A stage lasts for some time, and its metrics move: those that stand still are Ricci flat. The
  shrinking round sphere is a stage.
* A surgery may take out the complement of an open subset and put it back. Then the points of the
  subset are unscathed, and the others are new at the time of the surgery. If nothing is taken out,
  then the surgery does not matter for the other notions.
* A surgery may remove the whole sphere. It cannot keep a part of the sphere and make it larger,
  since it leaves the scalar curvature of the surviving part as it is.
* In every flow with surgery a point is unscathed back to a time if and only if it is not new later,
  and if and only if it has a position at this time.
* The shrinking sphere is noncollapsed with a small constant and not with a large one. This does not
  change if it becomes extinct afterwards. The flat torus is noncollapsed as a short flow, but its
  metric is not.
* The shrinking sphere has canonical neighbourhoods, since it is round. The product of a circle and
  a shrinking sphere has them after some time, when its necks have become strong.
-/

namespace Published3.WithSurgerySanity

open scoped Manifold ContDiff
open Bundle Set
open RicciFlow WithSurgery
open Published3.Riemannian (pullbackMetric)
open _root_.Riemannian (IsRicciFlowOn ball curvatureNorm hasConstantCurvature_sphereRoundMetric
  homotheticFlow isRicciFlowOn_homotheticFlow ricciTensor scaleMetric sphereRoundMetric
  volumeMeasure)

set_option maxSynthPendingDepth 3

universe u

/-! ### Stages -/

/-- A stage lasts for some time. -/
theorem start_lt_finish (P : Stage.{u}) : P.start < P.finish := by
  obtain ⟨a, ha, b, hb, hab⟩ := P.isRicciFlowOn.nontrivial.exists_lt
  exact ha.1.trans_lt (hab.trans_le hb.2)

/-- A stage on which the metric stands still is Ricci flat. -/
theorem ricciTensor_eq_zero (P : Stage.{u})
    (h : ∀ t ∈ Icc P.start P.finish, P.metric t = P.metric P.start) (x : P.carrier)
    (v w : TangentSpace (𝓡 3) x) : ricciTensor (P.metric P.start) x v w = 0 := by
  have hs := left_mem_Icc.2 (start_lt_finish P).le
  have h1 : derivWithin (fun s => (P.metric s).inner x v w) (Icc P.start P.finish) P.start = 0 :=
    (derivWithin_congr (f := fun _ : ℝ => ((P.metric P.start).inner x v w : ℝ))
      (fun t ht => by rw [h t ht]) rfl).trans (by simp)
  rw [P.isRicciFlowOn.derivWithin_inner P.start hs x v w] at h1
  simpa using h1

/-- The part of a stage between two times. -/
abbrev restrict (P : Stage.{u}) {a b : ℝ} (ha : P.start ≤ a) (hab : a < b) (hb : b ≤ P.finish) :
    Stage.{u} where
  carrier := P.carrier
  start := a
  finish := b
  metric := P.metric
  isRicciFlowOn := P.isRicciFlowOn.mono (Icc_subset_Icc ha hb) ordConnected_Icc
    ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩

/-- The factor by which the round three-sphere shrinks is positive until the time `1/8`. -/
theorem factor_pos {t : ℝ} (ht : t ∈ Icc 0 (1 / 8 : ℝ)) :
    0 < 1 - 2 * (((3 : ℕ) : ℝ) - 1) * 1 * t := by
  have := ht.2
  push_cast
  linarith

/-- The round three-sphere, which shrinks by the factor `1 - 4 t`, from the time `0` to the time
`1/8`. -/
noncomputable abbrev sphere : Stage.{0} where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1
  start := 0
  finish := 1 / 8
  metric := homotheticFlow (sphereRoundMetric 3) 1
  isRicciFlowOn := isRicciFlowOn_homotheticFlow (hasConstantCurvature_sphereRoundMetric 3)
    ordConnected_Icc ⟨0, ⟨le_rfl, by norm_num⟩, 1 / 8, ⟨by norm_num, le_rfl⟩, by norm_num⟩
    fun _ => factor_pos

/-- The unit sphere, which begins to shrink at the time `1/8`. -/
noncomputable abbrev unitSphere : Stage.{0} where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1
  start := 1 / 8
  finish := 1 / 4
  metric t := sphere.metric (t - 1 / 8)
  isRicciFlowOn := (sphere.isRicciFlowOn.comp_sub (1 / 8)).mono
    (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) ordConnected_Icc
    ⟨1 / 8, ⟨le_rfl, by norm_num⟩, 1 / 4, ⟨by norm_num, le_rfl⟩, by norm_num⟩

/-- The empty manifold, as a stage between two times. -/
noncomputable def nothing (a b : ℝ) (hab : a < b) : Stage.{0} :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Empty := ChartedSpace.empty _ _
  haveI : IsManifold (𝓡 3) ∞ Empty := { compatible := fun h => h.elim }
  { carrier := Empty
    start := a
    finish := b
    metric := fun _ => ⟨fun x => x.elim, fun x => x.elim, fun x => x.elim, fun x => x.elim,
      fun x => x.elim⟩
    isRicciFlowOn := ⟨ordConnected_Icc,
      ⟨a, left_mem_Icc.2 hab.le, b, right_mem_Icc.2 hab.le, hab.ne⟩, fun _ he => he.elim,
      fun _ _ x => x.elim⟩ }

/-! ### Surgeries that cut out a part and put it back -/

section Cut

variable (P : Stage.{u}) {t : ℝ} (h1 : P.start < t) (h2 : t < P.finish)

/-- The surgery at the time `t` that takes out the complement of an open subset `U` and puts it
back. -/
noncomputable def cut (U : TopologicalSpace.Opens P.carrier) :
    Surgery (restrict P le_rfl h1 h2.le) (restrict P h1.le h2 le_rfl) where
  finish_eq_start := rfl
  kept := U
  embed := Subtype.val
  isOpenEmbedding_embed := U.isOpen.isOpenEmbedding_subtypeVal
  contMDiff_embed := contMDiff_subtype_val
  inner_embed _ _ _ := rfl

variable {P} {U : TopologicalSpace.Opens P.carrier} {s : ℝ} {x : P.carrier}

/-- The points of `U` can be followed back to the beginning, the others only to the surgery. -/
theorem isUnscathed_cut_iff :
    (surgery (smooth _) (cut P h1 h2 U)).IsUnscathed s x ↔ t ≤ s ∨ x ∈ U ∧ P.start ≤ s := by
  refine or_congr Iff.rfl ⟨?_, fun ⟨hx, hs⟩ => ⟨⟨x, hx⟩, rfl, hs⟩⟩
  rintro ⟨y, rfl, hs⟩
  exact ⟨y.2, hs⟩

/-- The points outside `U` are new at the time of the surgery, and no others. -/
theorem isNewAt_cut_iff :
    (surgery (smooth _) (cut P h1 h2 U)).IsNewAt s x ↔ t = s ∧ x ∉ U := by
  refine (or_iff_left fun ⟨_, _, h⟩ => h).trans (and_congr Iff.rfl (not_congr ?_))
  exact Set.ext_iff.1 Subtype.range_coe x

end Cut

/-! ### Extinction -/

/-- The surgery at the end of a stage that removes the whole manifold. -/
noncomputable def extinction (P : Stage.{0}) :
    Surgery P (nothing P.finish (P.finish + 1) (lt_add_one _)) where
  finish_eq_start := rfl
  kept := ⊥
  embed x := x.2.elim
  isOpenEmbedding_embed :=
    haveI : IsEmpty (⊥ : TopologicalSpace.Opens P.carrier) := ⟨fun x => x.2⟩
    .of_isEmpty _
  contMDiff_embed x := x.2.elim
  inner_embed x := x.2.elim

/-- The sphere becomes extinct in a Ricci flow with surgery whose last manifold is empty. -/
theorem exists_extinct : ∃ (P : Stage.{0}) (F : WithSurgery P), IsEmpty P.carrier ∧
    ∃ G ∈ F.parts, Nonempty G.1.carrier :=
  ⟨_, surgery (smooth sphere) (extinction sphere), inferInstanceAs (IsEmpty Empty),
    ⟨sphere, smooth sphere⟩, by simp [parts], ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩⟩

/-- A surgery leaves the scalar curvature of the surviving part as it is. -/
theorem scalarCurvatureAt_embed {P Q : Stage.{u}} (S : Surgery P Q) (y : S.kept) :
    Riemannian.scalarCurvatureAt (Q.metric Q.start) (S.embed y) =
      Riemannian.scalarCurvatureAt (P.metric P.finish) y :=
  S.scalarCurvatureAt_embed y

/-- No part of the sphere survives a surgery that makes it larger again: at the time `1/8` its
scalar curvature is `12`, that of the unit sphere is `6`. -/
theorem kept_eq_bot (S : Surgery sphere unitSphere) : S.kept = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have h := S.scalarCurvatureAt_embed ⟨x, hx⟩
  have h6 : unitSphere.metric unitSphere.start = sphereRoundMetric 3 := by
    simp [homotheticFlow, scaleMetric]
  have hc : _root_.Riemannian.HasConstantCurvature (sphere.metric sphere.finish) _ :=
    (hasConstantCurvature_sphereRoundMetric 3).scaleMetric
      (c := 1 - 2 * (((3 : ℕ) : ℝ) - 1) * 1 * (1 / 8)) (by norm_num)
  rw [h6, Riemannian.scalarCurvatureAt_of_hasConstantCurvature
    (hasConstantCurvature_sphereRoundMetric 3),
    Riemannian.scalarCurvatureAt_of_hasConstantCurvature hc] at h
  norm_num at h

/-! ### All flows with surgery -/

section General

variable {P : Stage.{u}}

/-- Every stage is the last stage of some flow with surgery. -/
theorem nonempty_withSurgery (P : Stage.{u}) : Nonempty (WithSurgery P) :=
  ⟨smooth P⟩

/-- A flow with surgery is a continuation of itself. -/
theorem mem_parts (F : WithSurgery P) : ⟨P, F⟩ ∈ F.parts := by
  cases F <;> simp [parts]

/-- The stages follow one another: no stage begins after the last one. -/
theorem start_le_of_mem (F : WithSurgery P) : ∀ G ∈ F.parts, G.1.start ≤ P.start := by
  induction F with
  | smooth P => simp [parts]
  | surgery F S ih =>
    intro G hG
    obtain rfl | hG := List.mem_cons.1 hG
    · exact le_rfl
    · exact (ih G hG).trans ((start_lt_finish _).le.trans S.finish_eq_start.le)

/-- No point is new at a time after the last surgery. -/
theorem IsNewAt.le (F : WithSurgery P) {s : ℝ} {x : P.carrier} (h : F.IsNewAt s x) :
    s ≤ P.start := by
  induction F with
  | smooth P => exact h.elim
  | surgery F S ih =>
    obtain ⟨rfl, -⟩ | ⟨y, -, hy⟩ := h
    · exact le_rfl
    · exact (ih hy).trans ((start_lt_finish _).le.trans S.finish_eq_start.le)

/-- A point can be followed back to the time `s`, at which the flow has begun, if and only if it is
not new at a later time. -/
theorem isUnscathed_iff (F : WithSurgery P) {s : ℝ} {x : P.carrier} :
    F.IsUnscathed s x ↔ (∃ G ∈ F.parts, G.1.start ≤ s) ∧ ∀ s' > s, ¬ F.IsNewAt s' x := by
  induction F with
  | smooth P => simp [parts, IsUnscathed, IsNewAt]
  | @surgery P Q F S ih =>
    have hPQ : P.start < Q.start := (start_lt_finish P).trans_eq S.finish_eq_start
    constructor
    · rintro (h | ⟨y, rfl, h⟩)
      · refine ⟨⟨_, mem_parts (surgery F S), h⟩, fun s' hs' hn => ?_⟩
        exact (IsNewAt.le _ hn).not_gt (h.trans_lt hs')
      · obtain ⟨⟨R, hR, hs⟩, hn⟩ := ih.1 h
        refine ⟨⟨R, List.mem_cons_of_mem _ hR, hs⟩, fun s' hs' => ?_⟩
        rintro (⟨-, h⟩ | ⟨z, hz, h⟩)
        · exact h ⟨y, rfl⟩
        · exact hn s' hs' (S.isOpenEmbedding_embed.injective hz ▸ h)
    · rintro ⟨⟨R, hR, hs⟩, hn⟩
      refine or_iff_not_imp_left.2 fun hQ => ?_
      obtain ⟨y, rfl⟩ : x ∈ range S.embed := by
        by_contra hx
        exact hn _ (not_le.1 hQ) (Or.inl ⟨rfl, hx⟩)
      refine ⟨y, rfl, ih.2 ⟨⟨R, ?_, hs⟩, fun s' hs' h => hn s' hs' (Or.inr ⟨y, rfl, h⟩)⟩⟩
      exact (List.mem_cons.1 hR).resolve_left fun h =>
        hQ ((congrArg (fun G => G.1.start) h).ge.trans hs)

end General

/-! ### The positions of a point -/

section Position

variable {P Q : Stage.{u}} {s : ℝ}

/-- In a flow without surgery a point stays where it is. -/
theorem isPositionAt_smooth_iff {x : P.carrier} {y : Q.carrier} :
    (smooth P).IsPositionAt s x y ↔
      s ∈ Icc P.start P.finish ∧ (⟨P, x⟩ : Σ P : Stage.{u}, P.carrier) = ⟨Q, y⟩ := by
  constructor
  · rintro (⟨hs⟩ | _)
    exact ⟨hs, rfl⟩
  · rintro ⟨hs, h⟩
    cases h
    exact .last hs

/-- A point has a position before the last surgery if and only if it survives this surgery. -/
theorem isPositionAt_surgery_iff {R : Stage.{u}} {F : WithSurgery P} {S : Surgery P Q}
    {x : Q.carrier} {z : R.carrier} : (surgery F S).IsPositionAt s x z ↔
      (s ∈ Icc Q.start Q.finish ∧ (⟨Q, x⟩ : Σ P : Stage.{u}, P.carrier) = ⟨R, z⟩) ∨
        ∃ y : S.kept, S.embed y = x ∧ F.IsPositionAt s (y : P.carrier) z := by
  constructor
  · rintro (⟨hs⟩ | ⟨h⟩)
    · exact Or.inl ⟨hs, rfl⟩
    · exact Or.inr ⟨_, rfl, h⟩
  · rintro (⟨hs, h⟩ | ⟨y, rfl, h⟩)
    · cases h
      exact .last hs
    · exact .earlier h

/-- A point has a position at the time `s` if and only if it is unscathed back to this time. -/
theorem exists_isPositionAt_iff (F : WithSurgery P) {x : P.carrier} (hs : s ≤ P.finish) :
    (∃ (Q : Stage.{u}) (y : Q.carrier), F.IsPositionAt s x y) ↔ F.IsUnscathed s x := by
  induction F with
  | smooth P =>
    simp only [isPositionAt_smooth_iff]
    exact ⟨fun ⟨_, _, h, _⟩ => h.1, fun h => ⟨P, x, ⟨h, hs⟩, rfl⟩⟩
  | @surgery P Q F S ih =>
    simp only [isPositionAt_surgery_iff]
    constructor
    · rintro ⟨R, z, ⟨h, -⟩ | ⟨y, rfl, h⟩⟩
      · exact Or.inl h.1
      · obtain h' | h' := le_total Q.start s
        · exact Or.inl h'
        · exact Or.inr ⟨y, rfl, (ih (h'.trans S.finish_eq_start.ge)).1 ⟨R, z, h⟩⟩
    · intro h
      obtain h' | h' := le_or_gt Q.start s
      · exact ⟨Q, x, Or.inl ⟨⟨h', hs⟩, rfl⟩⟩
      · obtain ⟨y, rfl, hy⟩ := h.resolve_left h'.not_ge
        obtain ⟨R, z, hz⟩ := (ih (h'.le.trans S.finish_eq_start.ge)).2 hy
        exact ⟨R, z, Or.inr ⟨y, rfl, hz⟩⟩

/-- At the end of the last stage a point stays where it is. -/
theorem eq_of_finish_le {F : WithSurgery P} {x : P.carrier} {y : Q.carrier}
    (h : F.IsPositionAt s x y) (hs : P.finish ≤ s) :
    s = P.finish ∧ (⟨P, x⟩ : Σ P : Stage.{u}, P.carrier) = ⟨Q, y⟩ := by
  obtain h' | @⟨_, _, _, _, S, _, _, h'⟩ := h
  · exact ⟨le_antisymm h'.2 hs, rfl⟩
  · exact absurd ((h'.le_finish.trans S.finish_eq_start.le).trans_lt (start_lt_finish _)) hs.not_gt

/-- Except at the times of surgeries a point has only one position. -/
theorem isPositionAt_unique {P Q R : Stage.{u}} (F : WithSurgery P) {s : ℝ} {x : P.carrier}
    {y : Q.carrier} {z : R.carrier} (hs : ∀ G ∈ F.parts, G.1.start ≠ s)
    (hy : F.IsPositionAt s x y) (hz : F.IsPositionAt s x z) :
    (⟨Q, y⟩ : Σ P : Stage.{u}, P.carrier) = ⟨R, z⟩ := by
  induction F with
  | smooth P => exact (isPositionAt_smooth_iff.1 hy).2.symm.trans (isPositionAt_smooth_iff.1 hz).2
  | @surgery P P' F S ih =>
    have h0 {Q : Stage.{u}} {a : P.carrier} {b : Q.carrier} (h : F.IsPositionAt s a b) :
        ¬ P'.start ≤ s := fun h' =>
      hs ⟨P', surgery F S⟩ (mem_parts _) (h'.antisymm (h.le_finish.trans_eq S.finish_eq_start))
    obtain ⟨h1, h2⟩ | ⟨a, rfl, h1⟩ := isPositionAt_surgery_iff.1 hy <;>
      obtain ⟨h3, h4⟩ | ⟨b, hb, h3⟩ := isPositionAt_surgery_iff.1 hz
    · exact h2.symm.trans h4
    · exact absurd h1.1 (h0 h3)
    · exact absurd h3.1 (h0 h1)
    · obtain rfl := S.isOpenEmbedding_embed.injective hb
      exact ih (fun G hG => hs G (List.mem_cons_of_mem _ hG)) h1 h3

end Position

/-! ### Noncollapsing -/

/-- The ball of a flow without surgery has the parabolic bound if and only if the flow has begun
early enough and the bound holds at all these times. -/
theorem parabolic_smooth_iff {P : Stage.{u}} {t r b : ℝ} (ht : t ∈ Icc P.start P.finish)
    (hr : 0 < r) {x : P.carrier} :
    (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ ball (P.metric t) x r, ∃ (Q : Stage.{u}) (z : Q.carrier),
      (smooth P).IsPositionAt s y z ∧ curvatureNorm (Q.metric s) z ≤ b) ↔
    P.start ≤ t - r ^ 2 ∧ ∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ ball (P.metric t) x r,
      curvatureNorm (P.metric s) y ≤ b := by
  have hx : x ∈ ball (P.metric t) x r := by
    simpa [ball, Manifold.riemannianEDist_self] using hr
  have h0 : t - r ^ 2 ≤ t := sub_le_self _ (sq_nonneg r)
  simp only [isPositionAt_smooth_iff]
  refine ⟨fun h => ⟨?_, fun s hs y hy => ?_⟩, fun h s hs y hy =>
    ⟨P, y, ⟨⟨h.1.trans hs.1, hs.2.trans ht.2⟩, rfl⟩, h.2 s hs y hy⟩⟩
  · obtain ⟨Q, z, ⟨h1, -⟩, -⟩ := h _ (left_mem_Icc.2 h0) x hx
    exact h1.1
  · obtain ⟨Q, z, ⟨-, h1⟩, h2⟩ := h s hs y hy
    cases h1
    exact h2

/-- **A flow without surgery** is `κ`-noncollapsed on the scale `ρ` if a ball of radius `r ≤ ρ` at a
time `t` has volume at least `κ r³` whenever the flow has begun at the time `t - r²`, and since then
the points of the ball have had `|Rm| ≤ r⁻²`. -/
theorem isNoncollapsed_smooth_iff (P : Stage.{u}) [MeasurableSpace P.carrier]
    [BorelSpace P.carrier] (κ ρ : ℝ) : (smooth P).IsNoncollapsed κ ρ ↔
      ∀ t ∈ Icc P.start P.finish, ∀ (x : P.carrier) (r : ℝ), 0 < r → r ≤ ρ → P.start ≤ t - r ^ 2 →
        (∀ s ∈ Icc (t - r ^ 2) t, ∀ y ∈ ball (P.metric t) x r,
          curvatureNorm (P.metric s) y ≤ (r ^ 2)⁻¹) →
        ENNReal.ofReal (κ * r ^ 3) ≤ volumeMeasure (P.metric t) (ball (P.metric t) x r) := by
  have hm : ‹MeasurableSpace P.carrier› = borel _ := BorelSpace.measurable_eq
  subst hm
  simp only [WithSurgery.IsNoncollapsed, parts, List.mem_singleton, forall_eq]
  refine forall₂_congr fun t ht => forall₂_congr fun x r => forall₂_congr fun hr _ => ?_
  rw [← and_imp, ← parabolic_smooth_iff ht hr]

/-- If at every time the metric is `κ`-noncollapsed on the scale `ρ`, then so is the flow. -/
theorem isNoncollapsed_of_metric {P : Stage.{u}} {F : WithSurgery P} {κ ρ : ℝ}
    (h : ∀ G ∈ F.parts, ∀ t ∈ Icc G.1.start G.1.finish,
      RicciFlow.IsNoncollapsed (G.1.metric t) κ ρ) : F.IsNoncollapsed κ ρ :=
  fun G hG t ht x r hr hρ hB => h G hG t ht x r hr hρ fun y hy => by
    obtain ⟨Q, z, hz, hb⟩ := hB t ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩ y hy
    rwa [← hz.curvatureNorm_eq ht.1]

/-- The flat torus `ℝ³ / ℤ³`, which stands still from the time `0` to the time `1`. -/
noncomputable abbrev torus : Stage.{0} where
  carrier := Manifold.FlatTorus 3
  start := 0
  finish := 1
  metric _ := Manifold.FlatTorus.metric 3
  isRicciFlowOn := FlatTorus.isRicciFlowOn_const ordConnected_Icc
    ⟨0, left_mem_Icc.2 zero_le_one, 1, right_mem_Icc.2 zero_le_one, zero_ne_one⟩

/-- The converse does not hold. The standing flat torus is noncollapsed on all scales, since no
parabolic neighbourhood is longer than the flow. But its metric is not: large balls are flat, and
their volume is bounded. -/
theorem exists_isNoncollapsed_forall_not : ∃ P : Stage.{0},
    (∃ κ > 0, ∀ ρ, (smooth P).IsNoncollapsed κ ρ) ∧
      ∀ κ > 0, ∃ ρ, ∀ t ∈ Icc P.start P.finish, ¬ RicciFlow.IsNoncollapsed (P.metric t) κ ρ := by
  refine ⟨torus, ?_, fun κ hκ => ?_⟩
  · obtain ⟨κ, hκ, h⟩ := exists_isNoncollapsed (Manifold.FlatTorus.metric 3) 1
    refine ⟨κ, hκ, fun ρ => ?_⟩
    let _ : MeasurableSpace torus.carrier := borel _
    have : BorelSpace torus.carrier := ⟨rfl⟩
    refine (isNoncollapsed_smooth_iff torus κ ρ).2 fun t ht x r hr _ h0 hb =>
      h x r hr ?_ fun y hy => hb t ⟨sub_le_self _ (sq_nonneg r), le_rfl⟩ y hy
    have h1 : t ≤ 1 := ht.2
    have h2 : (0 : ℝ) ≤ t - r ^ 2 := h0
    exact (sq_le_one_iff₀ hr.le).1 (by linarith)
  · let _ : MeasurableSpace (Manifold.FlatTorus 3) := borel _
    have : BorelSpace (Manifold.FlatTorus 3) := ⟨rfl⟩
    let V := volumeMeasure (Manifold.FlatTorus.metric 3) univ
    have hV : V < ⊤ := _root_.Riemannian.volumeMeasure_compact_lt_top _ isCompact_univ
    let r := 1 + (V.toReal + 1) / κ
    refine ⟨r, fun t _ h => ?_⟩
    have hr : 0 < r := by positivity
    have h1 := (h (0 : Manifold.FlatTorus 3) r hr le_rfl fun y _ => by
      rw [FlatTorus.curvatureNorm_eq_zero]
      positivity).trans (MeasureTheory.measure_mono (subset_univ _))
    have h2 : κ * r ^ 3 ≤ V.toReal := (ENNReal.ofReal_le_iff_le_toReal hV.ne).1 h1
    have h3 : r ≤ r ^ 3 := le_self_pow₀ (le_add_of_nonneg_right (by positivity)) three_ne_zero
    have h4 : κ * r = κ + (V.toReal + 1) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hκ.ne']
    linarith [mul_le_mul_of_nonneg_left h3 hκ.le]

/-- **Parabolic rescaling** does not change the constant: the flow with the metrics `g(c t) / c` is
noncollapsed on the scale `ρ / √c` if and only if the flow `g` is on the scale `ρ`. -/
theorem isNoncollapsed_rescale_iff (P : Stage.{u}) {c : ℝ} (hc : 0 < c)
    (h : IsRicciFlowOn (fun t => scaleMetric (P.metric (c * t)) c⁻¹)
      (Icc (P.start / c) (P.finish / c))) (κ ρ : ℝ) :
    (smooth { P with
      start := P.start / c
      finish := P.finish / c
      metric := fun t => scaleMetric (P.metric (c * t)) c⁻¹
      isRicciFlowOn := h }).IsNoncollapsed κ (ρ / √c) ↔ (smooth P).IsNoncollapsed κ ρ := by
  let _ : MeasurableSpace P.carrier := borel _
  have : BorelSpace P.carrier := ⟨rfl⟩
  let Q : Stage.{u} := { P with
      start := P.start / c
      finish := P.finish / c
      metric := fun t => scaleMetric (P.metric (c * t)) c⁻¹
      isRicciFlowOn := h }
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have hsc : √c⁻¹ = (√c)⁻¹ := Real.sqrt_inv c
  have hsq (r : ℝ) : (r / √c) ^ 2 = r ^ 2 / c := by rw [div_pow, Real.sq_sqrt hc.le]
  have hb (t r : ℝ) (x : P.carrier) :
      ball (Q.metric t) x (r / √c) = ball (P.metric (c * t)) x r := by
    rw [div_eq_inv_mul, ← hsc]
    exact _root_.Riemannian.ball_scaleMetric hc' x r
  have hn (t r : ℝ) (x : P.carrier) : curvatureNorm (Q.metric t) x ≤ ((r / √c) ^ 2)⁻¹ ↔
      curvatureNorm (P.metric (c * t)) x ≤ (r ^ 2)⁻¹ := by
    have h1 : curvatureNorm (Q.metric t) x = c * curvatureNorm (P.metric (c * t)) x :=
      (_root_.Riemannian.curvatureNorm_scaleMetric hc' x).trans (by rw [inv_inv])
    rw [h1, hsq, inv_div, div_eq_mul_inv]
    exact mul_le_mul_iff_right₀ hc
  have hv (t r : ℝ) (s : Set P.carrier) :
      ENNReal.ofReal (κ * (r / √c) ^ 3) ≤ volumeMeasure (Q.metric t) s ↔
        ENNReal.ofReal (κ * r ^ 3) ≤ volumeMeasure (P.metric (c * t)) s := by
    have h1 : volumeMeasure (Q.metric t) s =
        ENNReal.ofReal (√c⁻¹ ^ 3) * volumeMeasure (P.metric (c * t)) s :=
      congrArg (fun μ : MeasureTheory.Measure P.carrier => μ s)
        (_root_.Riemannian.volumeMeasure_scaleMetric hc')
    rw [h1, hsc, div_eq_inv_mul, mul_pow, mul_left_comm, ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top
  rw [isNoncollapsed_smooth_iff P]
  refine (isNoncollapsed_smooth_iff Q _ _).trans ⟨fun hQ t ht x r hr hρ h0 hB => ?_,
    fun hP t ht x r hr hρ h0 hB => ?_⟩
  · have htc : c * (t / c) = t := mul_div_cancel₀ t hc.ne'
    have h1 := hQ (t / c) ⟨(div_le_div_iff_of_pos_right hc).2 ht.1,
      (div_le_div_iff_of_pos_right hc).2 ht.2⟩ x (r / √c) (div_pos hr hs)
      ((div_le_div_iff_of_pos_right hs).2 hρ) (by
        rw [hsq, ← sub_div]
        exact (div_le_div_iff_of_pos_right hc).2 h0) fun s hs' y hy => ?_
    · rwa [hv, hb, htc] at h1
    · rw [hb, htc] at hy
      rw [hsq, ← sub_div, mem_Icc, div_le_iff₀' hc, le_div_iff₀' hc] at hs'
      exact (hn s r y).2 (hB (c * s) hs' y hy)
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' / √c := ⟨√c * r, (mul_div_cancel_left₀ r hs.ne').symm⟩
    have h1 := hP (c * t) ⟨(div_le_iff₀' hc).1 ht.1, (le_div_iff₀' hc).1 ht.2⟩ x r
      ((div_pos_iff_of_pos_right hs).1 hr) ((div_le_div_iff_of_pos_right hs).1 hρ) (by
        have h2 : P.start / c ≤ t - (r / √c) ^ 2 := h0
        rw [hsq, div_le_iff₀' hc, mul_sub, mul_div_cancel₀ _ hc.ne'] at h2
        exact h2) fun s hs' y hy => ?_
    · rwa [hv, hb]
    · have hsc : c * (s / c) = s := mul_div_cancel₀ s hc.ne'
      have h2 := (hn (s / c) r y).1 (hB (s / c) ?_ y (by rwa [hb]))
      · rwa [hsc] at h2
      · rw [hsq, mem_Icc, le_div_iff₀' hc, div_le_iff₀' hc, mul_sub, mul_div_cancel₀ _ hc.ne']
        exact hs'

/-- **The shrinking sphere**, which becomes extinct at the time `1/4`, is noncollapsed on all
scales, with the same constant until its extinction. -/
theorem exists_isNoncollapsed_sphere : ∃ κ > 0, ∀ (a b : ℝ)
    (h : IsRicciFlowOn (homotheticFlow (sphereRoundMetric 3) 1) (Icc a b)), b < 1 / 4 → ∀ ρ,
      (smooth { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1
                start := a
                finish := b
                metric := homotheticFlow (sphereRoundMetric 3) 1
                isRicciFlowOn := h }).IsNoncollapsed κ ρ := by
  obtain ⟨κ, hκ, h⟩ := exists_isNoncollapsed_of_constant (by norm_num)
    (hasConstantCurvature_sphereRoundMetric 3) one_pos
  refine ⟨κ, hκ, fun a b _ hb ρ => isNoncollapsed_of_metric fun G hG t ht => ?_⟩
  obtain rfl := List.mem_singleton.1 hG
  refine IsNoncollapsed.scaleMetric h ?_ ρ
  have := ht.2
  push_cast
  linarith

/-- With a large constant the shrinking sphere is not noncollapsed. -/
theorem exists_not_isNoncollapsed_sphere : ∃ κ, ¬ (smooth sphere).IsNoncollapsed κ 1 := by
  let _ : MeasurableSpace sphere.carrier := borel _
  have : BorelSpace sphere.carrier := ⟨rfl⟩
  let x : sphere.carrier := ⟨EuclideanSpace.single 0 1, by simp⟩
  let V := volumeMeasure (sphere.metric (1 / 8)) (ball (sphere.metric (1 / 8)) x (1 / 4))
  have hV : V < ⊤ := (MeasureTheory.measure_mono (subset_univ _)).trans_lt
    (_root_.Riemannian.volumeMeasure_compact_lt_top _ isCompact_univ)
  refine ⟨64 * (V.toReal + 1), fun h => ?_⟩
  have h1 := (isNoncollapsed_smooth_iff sphere _ _).1 h (1 / 8) ⟨by norm_num, le_rfl⟩ x (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) fun s hs y _ => by
      have hs' := factor_pos ⟨by linarith [hs.1], hs.2⟩
      have hc : _root_.Riemannian.HasConstantCurvature (sphere.metric s) _ :=
        (hasConstantCurvature_sphereRoundMetric 3).scaleMetric hs'
      rw [hc.curvatureNorm_eq, abs_of_pos (one_div_pos.2 hs')]
      have h1 : √(2 * ((3 : ℕ) : ℝ) * ((3 : ℕ) - 1)) ≤ 4 :=
        (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
      have h2 : 1 / (1 - 2 * (((3 : ℕ) : ℝ) - 1) * 1 * s) ≤ 2 := by
        rw [div_le_iff₀ hs']
        have := hs.2
        push_cast
        linarith
      calc _ ≤ (4 : ℝ) * 2 := mul_le_mul h1 h2 (one_div_pos.2 hs').le (by norm_num)
        _ ≤ _ := by norm_num
  have h2 := (ENNReal.ofReal_le_iff_le_toReal hV.ne).1 h1
  linarith

/-- Not every flow with surgery is noncollapsed with every constant. -/
theorem exists_not_isNoncollapsed :
    ∃ (P : Stage.{0}) (F : WithSurgery P) (κ : ℝ), ¬ F.IsNoncollapsed κ 1 :=
  ⟨sphere, smooth sphere, exists_not_isNoncollapsed_sphere⟩

/-- The earlier stages count: the constant stays too large when the sphere becomes extinct and the
last manifold is empty. -/
theorem exists_not_isNoncollapsed_extinct :
    ∃ (P : Stage.{0}) (F : WithSurgery P), IsEmpty P.carrier ∧ ∃ κ, ¬ F.IsNoncollapsed κ 1 := by
  obtain ⟨κ, h⟩ := exists_not_isNoncollapsed_sphere
  exact ⟨_, surgery (smooth sphere) (extinction sphere), inferInstanceAs (IsEmpty Empty), κ,
    fun hF => h fun G hG => hF G (List.mem_cons_of_mem _ hG)⟩

/-- If nothing survives a surgery, then no parabolic neighbourhood reaches across it: the flow is
noncollapsed if and only if the flow before the surgery and the stage after it are. -/
theorem isNoncollapsed_surgery_iff {P Q : Stage.{u}} (F : WithSurgery P) (S : Surgery P Q)
    (hS : S.kept = ⊥) (κ ρ : ℝ) : (surgery F S).IsNoncollapsed κ ρ ↔
      F.IsNoncollapsed κ ρ ∧ (smooth Q).IsNoncollapsed κ ρ := by
  have h {R : Stage.{u}} {s : ℝ} {x : Q.carrier} {z : R.carrier} :
      (surgery F S).IsPositionAt s x z ↔ (smooth Q).IsPositionAt s x z := by
    rw [isPositionAt_surgery_iff, isPositionAt_smooth_iff]
    exact or_iff_left fun ⟨y, _⟩ => hS.le y.2
  constructor
  · refine fun hF => ⟨fun G hG => hF G (List.mem_cons_of_mem _ hG), fun G hG => ?_⟩
    obtain rfl := List.mem_singleton.1 hG
    exact fun t ht x r hr hρ hB => hF ⟨Q, surgery F S⟩ (mem_parts _) t ht x r hr hρ fun s hs y hy =>
      let ⟨R, z, hz, hb⟩ := hB s hs y hy
      ⟨R, z, h.2 hz, hb⟩
  · rintro ⟨hF, hQ⟩ G hG
    obtain rfl | hG := List.mem_cons.1 hG
    · exact fun t ht x r hr hρ hB => hQ ⟨Q, smooth Q⟩ (mem_parts _) t ht x r hr hρ fun s hs y hy =>
        let ⟨R, z, hz, hb⟩ := hB s hs y hy
        ⟨R, z, h.1 hz, hb⟩
    · exact hF G hG

/-- A surgery that takes out nothing does not matter. -/
theorem isNoncollapsed_cut_iff {P : Stage.{u}} {t : ℝ} (h1 : P.start < t) (h2 : t < P.finish)
    (κ ρ : ℝ) : (surgery (smooth _) (cut P h1 h2 ⊤)).IsNoncollapsed κ ρ ↔
      (smooth P).IsNoncollapsed κ ρ := by
  have hP {R : Stage.{u}} {s b : ℝ} {y : R.carrier} :
      (∃ (Q : Stage.{u}) (z : Q.carrier), (smooth R).IsPositionAt s y z ∧
        curvatureNorm (Q.metric s) z ≤ b) ↔
      s ∈ Icc R.start R.finish ∧ curvatureNorm (R.metric s) y ≤ b := by
    simp only [isPositionAt_smooth_iff]
    refine ⟨?_, fun h => ⟨R, y, ⟨h.1, rfl⟩, h.2⟩⟩
    rintro ⟨Q, z, ⟨hs, h⟩, hb⟩
    cases h
    exact ⟨hs, hb⟩
  have hc {s b : ℝ} {y : P.carrier} :
      (∃ (Q : Stage.{u}) (z : Q.carrier),
        (surgery (smooth _) (cut P h1 h2 ⊤)).IsPositionAt s y z ∧
          curvatureNorm (Q.metric s) z ≤ b) ↔
      s ∈ Icc P.start P.finish ∧ curvatureNorm (P.metric s) y ≤ b := by
    constructor
    · rintro ⟨Q, z, hz, hb⟩
      obtain ⟨hs, h⟩ | ⟨y, rfl, h⟩ := isPositionAt_surgery_iff.1 hz
      · cases h
        exact ⟨⟨h1.le.trans hs.1, hs.2⟩, hb⟩
      · have := hP.1 ⟨Q, z, h, hb⟩
        exact ⟨⟨this.1.1, this.1.2.trans h2.le⟩, this.2⟩
    · rintro ⟨hs, hb⟩
      obtain h | h := le_total t s
      · exact ⟨restrict P h1.le h2 le_rfl, y, .last ⟨h, hs.2⟩, hb⟩
      · exact ⟨restrict P le_rfl h1 h2.le, y,
          .earlier (S := cut P h1 h2 ⊤) (x := ⟨y, trivial⟩) (.last ⟨hs.1, h⟩), hb⟩
  constructor
  · intro hF G hG s hs x r hr hρ hB
    obtain rfl := List.mem_singleton.1 hG
    obtain h | h := le_total t s
    · exact hF ⟨restrict P h1.le h2 le_rfl, _⟩ List.mem_cons_self s ⟨h, hs.2⟩ x r hr hρ
        fun s' hs' y hy => hc.2 (hP.1 (hB s' hs' y hy))
    · refine hF ⟨restrict P le_rfl h1 h2.le, _⟩ (List.mem_cons_of_mem _ List.mem_cons_self) s
        ⟨hs.1, h⟩ x r hr hρ fun s' hs' y hy => ?_
      have := hP.1 (hB s' hs' y hy)
      exact hP.2 ⟨⟨this.1.1, hs'.2.trans h⟩, this.2⟩
  · intro hF G hG s hs x r hr hρ hB
    obtain rfl | hG := List.mem_cons.1 hG
    · exact hF ⟨P, _⟩ List.mem_cons_self s ⟨h1.le.trans hs.1, hs.2⟩ x r hr hρ
        fun s' hs' y hy => hP.2 (hc.1 (hB s' hs' y hy))
    · obtain rfl := List.mem_singleton.1 hG
      refine hF ⟨P, _⟩ List.mem_cons_self s ⟨hs.1, hs.2.trans h2.le⟩ x r hr hρ fun s' hs' y hy => ?_
      have := hP.1 (hB s' hs' y hy)
      exact hP.2 ⟨⟨this.1.1, this.1.2.trans h2.le⟩, this.2⟩

/-! ### Strong necks -/

section StrongNeck

variable {P : Stage.{u}} {t ε K : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → P.carrier}

/-- A strong neck is unscathed back to the time `t - 1/K`. -/
theorem isUnscathed_of_isStrongNeck {P : Stage.{u}} {F : WithSurgery P} {t ε K : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → P.carrier} (h : F.IsStrongNeck t ε K φ) :
    ∀ y ∈ standardNeck ε, F.IsUnscathed (t - 1 / K) (φ y) := fun y hy => by
  obtain ⟨Q, ψ, hψ, -⟩ := h.close_past (-1) ⟨le_rfl, by norm_num⟩
  have h1 := hψ y hy
  rw [neg_div, ← sub_eq_add_neg] at h1
  exact (exists_isPositionAt_iff F h1.le_finish).1 ⟨Q, ψ y, h1⟩

/-- Two stages have strong necks at the same time only if this is the time of the surgery between
them. -/
theorem eq_start_of_isStrongNeck {P Q : Stage.{u}} {F : WithSurgery P} {S : Surgery P Q}
    {t ε K ε' K' : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → P.carrier}
    {ψ : EuclideanSpace ℝ (Fin 3) → Q.carrier} (hφ : F.IsStrongNeck t ε K φ)
    (hψ : (surgery F S).IsStrongNeck t ε' K' ψ) : t = Q.start :=
  (hφ.mem_Icc.2.trans S.finish_eq_start.le).antisymm hψ.mem_Icc.1

/-- The closeness to the shrinking cylinder depends only on the map on the neck. -/
theorem close_congr {Q : Stage.{u}} {s s' : ℝ} {φ ψ : EuclideanSpace ℝ (Fin 3) → Q.carrier}
    (h : EqOn φ ψ (standardNeck ε))
    (hφ : ∀ y ∈ standardNeck ε, ∀ k : ℕ, k ≤ 1 / ε → ‖y‖ ^ (k + 2) * ‖iteratedFDeriv ℝ k
      (fun z => K • pullbackMetric (Q.metric s) φ z - shrinkingCylinder s' z) y‖ ≤ ε) :
    ∀ y ∈ standardNeck ε, ∀ k : ℕ, k ≤ 1 / ε → ‖y‖ ^ (k + 2) * ‖iteratedFDeriv ℝ k
      (fun z => K • pullbackMetric (Q.metric s) ψ z - shrinkingCylinder s' z) y‖ ≤ ε := by
  intro y hy k hk
  have h1 : (fun z => K • pullbackMetric (Q.metric s) φ z - shrinkingCylinder s' z) =ᶠ[nhds y]
      fun z => K • pullbackMetric (Q.metric s) ψ z - shrinkingCylinder s' z := by
    filter_upwards [(isOpen_standardNeck ε).mem_nhds hy] with z hz
    have h2 : φ =ᶠ[nhds z] ψ :=
      Filter.eventually_of_mem ((isOpen_standardNeck ε).mem_nhds hz) fun w hw => h hw
    have h3 : pullbackMetric (F := EuclideanSpace ℝ (Fin 3)) (Q.metric s) φ z =
        pullbackMetric (Q.metric s) ψ z := by
      rw [pullbackMetric, pullbackMetric, h2.mfderiv_eq, h hz]
    rw [h3]
  rw [← (h1.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hφ y hy k hk

/-- **In a flow without surgery** a strong neck is a neck that has existed over the time `1/K`, and
over which the rescaled metric has been close to the shrinking cylinder. -/
theorem isStrongNeck_smooth_iff : (smooth P).IsStrongNeck t ε K φ ↔
    IsNeck (P.metric t) ε K φ ∧ P.start ≤ t - 1 / K ∧ t ≤ P.finish ∧
      ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ standardNeck ε, ∀ k : ℕ, k ≤ 1 / ε → ‖y‖ ^ (k + 2) *
        ‖iteratedFDeriv ℝ k (fun z => K • pullbackMetric (P.metric (t + s / K)) φ z -
          shrinkingCylinder s z) y‖ ≤ ε := by
  constructor
  · refine fun h => ⟨h.toIsNeck, ?_, h.mem_Icc.2, fun s hs => ?_⟩
    · obtain ⟨Q, ψ, hψ, -⟩ := h.close_past (-1) ⟨le_rfl, by norm_num⟩
      have h1 := (isPositionAt_smooth_iff.1 (hψ (EuclideanSpace.single 0 1)
        (mem_standardNeck_of_norm_eq_one h.quality_pos (by simp)))).1.1
      rwa [neg_div, ← sub_eq_add_neg] at h1
    · obtain ⟨Q, ψ, hψ, hc⟩ := h.close_past s hs
      obtain rfl : P = Q := congrArg Sigma.fst (isPositionAt_smooth_iff.1
        (hψ (EuclideanSpace.single 0 1)
          (mem_standardNeck_of_norm_eq_one h.quality_pos (by simp)))).2
      exact close_congr (fun y hy => (eq_of_heq (Sigma.mk.inj
        (isPositionAt_smooth_iff.1 (hψ y hy)).2).2).symm) hc
  · rintro ⟨h, h1, h2, hc⟩
    have hK := h.scale_pos
    refine ⟨h, ⟨h1.trans (sub_le_self _ (one_div_pos.2 hK).le), h2⟩, fun s hs =>
      ⟨P, φ, fun y _ => .last ⟨h1.trans ?_, ?_⟩, hc s hs⟩⟩
    · rw [sub_eq_add_neg, ← neg_div]
      gcongr
      exact hs.1
    · exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hK.le)).trans h2

/-- Strong necks reach across surgeries: one that takes out nothing does not matter. -/
theorem isStrongNeck_cut_iff {t₀ : ℝ} (h1 : P.start < t₀) (h2 : t₀ < P.finish) :
    (surgery (smooth _) (cut P h1 h2 ⊤)).IsStrongNeck t ε K φ ↔
      t₀ ≤ t ∧ (smooth P).IsStrongNeck t ε K φ := by
  rw [isStrongNeck_smooth_iff]
  constructor
  · refine fun h => ⟨h.mem_Icc.1, h.toIsNeck, ?_, h.mem_Icc.2, fun s hs => ?_⟩
    · have h3 := isUnscathed_of_isStrongNeck h (EuclideanSpace.single 0 1)
        (mem_standardNeck_of_norm_eq_one h.quality_pos (by simp))
      obtain h3 | ⟨-, h3⟩ := (isUnscathed_cut_iff h1 h2).1 h3
      · exact h1.le.trans h3
      · exact h3
    · obtain ⟨Q, ψ, hψ, hc⟩ := h.close_past s hs
      have key (y) (hy : y ∈ standardNeck ε) :
          (⟨restrict P h1.le h2 le_rfl, φ y⟩ : Σ P : Stage.{u}, P.carrier) = ⟨Q, ψ y⟩ ∨
            (⟨restrict P le_rfl h1 h2.le, φ y⟩ : Σ P : Stage.{u}, P.carrier) = ⟨Q, ψ y⟩ := by
        obtain ⟨-, h⟩ | ⟨z, hz, h⟩ := isPositionAt_surgery_iff.1 (hψ y hy)
        · exact Or.inl h
        · rw [← hz]
          exact Or.inr (isPositionAt_smooth_iff.1 h).2
      obtain h3 | h3 := key (EuclideanSpace.single 0 1)
        (mem_standardNeck_of_norm_eq_one h.quality_pos (by simp))
      · obtain rfl := congrArg Sigma.fst h3
        refine close_congr (Q := restrict P h1.le h2 le_rfl) (fun y hy => ?_) hc
        obtain h4 | h4 := key y hy
        · exact (eq_of_heq (Sigma.mk.inj h4).2).symm
        · exact absurd (congrArg (fun p => p.1.start) h4) h1.ne
      · obtain rfl := congrArg Sigma.fst h3
        refine close_congr (Q := restrict P le_rfl h1 h2.le) (fun y hy => ?_) hc
        obtain h4 | h4 := key y hy
        · exact absurd (congrArg (fun p => p.1.start) h4) h1.ne'
        · exact (eq_of_heq (Sigma.mk.inj h4).2).symm
  · rintro ⟨ht, h, h3, h4, hc⟩
    have hK := h.scale_pos
    refine ⟨h, ⟨ht, h4⟩, fun s hs => ?_⟩
    obtain h5 | h5 := le_total t₀ (t + s / K)
    · refine ⟨restrict P h1.le h2 le_rfl, φ, fun y _ => .last ⟨h5, ?_⟩, hc s hs⟩
      exact (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hs.2 hK.le)).trans h4
    · refine ⟨restrict P le_rfl h1 h2.le, φ, fun y _ =>
        .earlier (S := cut P h1 h2 ⊤) (x := ⟨φ y, trivial⟩) (.last ⟨h3.trans ?_, h5⟩), hc s hs⟩
      rw [sub_eq_add_neg, ← neg_div]
      gcongr
      exact hs.1

/-- A region on which the metrics of a flow without surgery, multiplied by `K`, have been those of
the shrinking cylinder over the time `1/K` is a strong neck. -/
theorem isStrongNeck_of_shrinkingCylinder (hε : 0 < ε) (hK : 0 < K) (h1 : P.start ≤ t - 1 / K)
    (h2 : t ≤ P.finish) (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (standardNeck ε))
    (hi : InjOn φ (standardNeck ε)) (hg : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ standardNeck ε,
      K • pullbackMetric (P.metric (t + s / K)) φ y = shrinkingCylinder s y) :
    (smooth P).IsStrongNeck t ε K φ := by
  have key : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ standardNeck ε, ∀ k : ℕ, k ≤ 1 / ε → ‖y‖ ^ (k + 2) *
      ‖iteratedFDeriv ℝ k (fun z => K • pullbackMetric (P.metric (t + s / K)) φ z -
        shrinkingCylinder s z) y‖ ≤ ε := fun s hs y hy k _ => by
    have h3 : (fun z => K • pullbackMetric (P.metric (t + s / K)) φ z - shrinkingCylinder s z)
        =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [(isOpen_standardNeck ε).mem_nhds hy] with z hz
      rw [hg s hs z hz, sub_self]
    rw [(h3.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    simpa using hε.le
  refine isStrongNeck_smooth_iff.2 ⟨⟨hε, hK, hφ, hi, fun y hy k hk => ?_⟩, h1, h2, key⟩
  simpa only [zero_div, add_zero, shrinkingCylinder_zero] using
    key 0 ⟨by norm_num, le_rfl⟩ y hy k hk

end StrongNeck

/-! ### Canonical neighbourhoods -/

/-- The rate at which the scalar curvature of a stage changes: `∂R/∂t = ΔR + 2 |Ric|²`. -/
theorem derivWithin_scalarCurvatureAt {P : Stage.{u}} {t : ℝ} (ht : t ∈ Icc P.start P.finish)
    (x : P.carrier) : derivWithin (fun s => Riemannian.scalarCurvatureAt (P.metric s) x)
      (Icc P.start P.finish) t =
    Riemannian.laplaceBeltrami (P.metric t) (Riemannian.scalarCurvatureAt (P.metric t)) x +
      2 * Riemannian.ricciNormSqAt (P.metric t) x :=
  RicciFlow.derivWithin_scalarCurvatureAt P.isRicciFlowOn ht x

/-- The gradient of a constant scalar curvature vanishes. -/
theorem gradientNormSqAt_eq_zero {P : Stage.{u}} {t c : ℝ}
    (h : ∀ x, Riemannian.scalarCurvatureAt (P.metric t) x = c) (x : P.carrier) :
    Riemannian.gradientNormSqAt (P.metric t) (Riemannian.scalarCurvatureAt (P.metric t)) x = 0 := by
  rw [funext h, Riemannian.gradientNormSqAt]
  simp [Function.comp_def]

/-- The scalar curvature of the shrinking sphere. -/
theorem scalarCurvatureAt_sphere {t : ℝ} (ht : t ∈ Icc 0 (1 / 8 : ℝ)) (x : sphere.carrier) :
    Riemannian.scalarCurvatureAt (sphere.metric t) x = 6 / (1 - 4 * t) := by
  have hc : _root_.Riemannian.HasConstantCurvature (sphere.metric t) _ :=
    (hasConstantCurvature_sphereRoundMetric 3).scaleMetric (factor_pos ht)
  rw [Riemannian.scalarCurvatureAt_of_hasConstantCurvature hc]
  push_cast
  ring

/-- The shrinking sphere is round, and its scalar curvature satisfies `∂R/∂t = (2/3) R²`. So it has
canonical neighbourhoods of every quality if the constant is at least `2/3`. -/
theorem hasCanonicalNeighbourhoods_sphere {ε C : ℝ} (hε : 0 < ε) (hC : 2 / 3 ≤ C) (r b : ℝ) :
    (smooth sphere).HasCanonicalNeighbourhoods ε C r b := fun G hG t ht _ x _ => by
  obtain rfl := List.mem_singleton.1 hG
  have ht0 := factor_pos ht
  have hg : scaleMetric (sphere.metric t) (1 - 2 * (((3 : ℕ) : ℝ) - 1) * 1 * t)⁻¹ =
      sphereRoundMetric 3 := _root_.Riemannian.Global.scaleMetric_inv _ ht0
  have ht1 : 0 < 1 - 4 * t := by linarith [show t ≤ 1 / 8 from ht.2]
  refine ⟨Or.inr (Or.inr (Or.inr ⟨isClosed_connectedComponent.isCompact, _, sphereRoundMetric 3,
    inv_pos.2 ht0, Riemannian.sectionalCurvatureIn_of_constant
      (hasConstantCurvature_sphereRoundMetric 3) rfl, ?_⟩)), ?_, ?_⟩
  · rw [hg]
    exact Riemannian.isMetricWithin_self _ _ _ hε
  · rw [gradientNormSqAt_eq_zero (P := sphere) (scalarCurvatureAt_sphere ht),
      scalarCurvatureAt_sphere ht]
    positivity
  · have hd : HasDerivAt (fun s : ℝ => 6 / (1 - 4 * s)) (2 / 3 * (6 / (1 - 4 * t)) ^ 2) t := by
      refine ((((hasDerivAt_id t).const_mul 4).const_sub 1).fun_inv ht1.ne').const_mul 6
        |>.congr_deriv ?_
      simp
      field_simp
      ring
    rw [derivWithin_congr (fun s hs => scalarCurvatureAt_sphere hs x)
        (scalarCurvatureAt_sphere ht x),
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht),
      scalarCurvatureAt_sphere ht, abs_of_pos (by positivity)]
    gcongr

/-- **The constant cannot be small.** If at some time all points of the last manifold have a large
scalar curvature, then canonical neighbourhoods need a constant of at least `2/3`, since the minimum
of the scalar curvature grows at least at the rate `(2/3) R²`. -/
theorem two_thirds_le_of_hasCanonicalNeighbourhoods {P : Stage.{u}} {F : WithSurgery P}
    {ε C r b t : ℝ} (h : F.HasCanonicalNeighbourhoods ε C r b) (hr : r ≠ 0)
    (ht : t ∈ Icc P.start P.finish) (hb : t < b) [Nonempty P.carrier]
    (hR : ∀ x : P.carrier, (r ^ 2)⁻¹ ≤ Riemannian.scalarCurvatureAt (P.metric t) x) :
    2 / 3 ≤ C := by
  obtain ⟨x, -, hx⟩ := exists_le_derivWithin_scalarCurvatureAt three_pos P.isRicciFlowOn ht
  have h1 := (le_abs_self _).trans (h ⟨P, F⟩ (mem_parts F) t ht hb x (hR x)).2.2
  have h0 : 0 < Riemannian.scalarCurvatureAt (P.metric t) x :=
    (inv_pos.2 (by positivity)).trans_le (hR x)
  exact le_of_mul_le_mul_right (hx.trans h1) (by positivity)

/-- The product of a circle and a two-sphere that shrinks, from the time `-1` to the time `1/2`. The
length of the circle is `√2 log c`. -/
noncomputable abbrev handle (c : ℝ) [Fact (1 < c)] : Stage.{0} where
  carrier := SphereTimesCircle c
  start := -1
  finish := 1 / 2
  metric := SphereTimesCircle.metric c
  isRicciFlowOn := SphereTimesCircle.isRicciFlowOn_metric c

/-- If the circle is long, then after the time `0` every point is the centre of a strong neck. -/
theorem isStrongNeck_handle {t ε c : ℝ} [Fact (1 < c)] (hε : 0 < ε) (hc : √2 / ε ≤ Real.log c)
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (x : SphereTimesCircle c) :
    ∃ φ, (smooth (handle c)).IsStrongNeck t ε (1 / (1 - t)) φ ∧ ∃ y, ‖y‖ = 1 ∧ φ y = x := by
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  obtain ⟨φ, h1, h2, h3, h4⟩ := SphereTimesCircle.exists_neck hc ht x
  refine ⟨φ, isStrongNeck_of_shrinkingCylinder hε (one_div_pos.2 ht1) ?_ ht.2 h1 h2
    fun s hs y hy => ?_, h3⟩
  · rw [one_div_one_div]
    linarith [ht.1]
  · rw [div_div_eq_mul_div, div_one, h4 s hs y hy.1, one_div, inv_smul_smul₀ ht1.ne']

/-- Of a neck of quality `2` no derivatives are compared, and its scale is not determined: the exact
cylinder, of scalar curvature `1`, is also a strong neck at the scale `2`. -/
theorem exists_isStrongNeck_two : ∃ (P : Stage.{0}) (φ : EuclideanSpace ℝ (Fin 3) → P.carrier),
    (∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ standardNeck 2,
      pullbackMetric (P.metric s) φ y = shrinkingCylinder s y) ∧
    (smooth P).IsStrongNeck 0 2 2 φ := by
  have : Fact (1 < Real.exp √2) := ⟨Real.one_lt_exp_iff.2 (by positivity)⟩
  obtain ⟨x⟩ : Nonempty (SphereTimesCircle (Real.exp √2)) := inferInstance
  obtain ⟨φ, h1, h2, -, h3⟩ := SphereTimesCircle.exists_neck (ε := 2) (t := 0)
    (c := Real.exp √2) (by simp) (by norm_num) x
  have h4 : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ standardNeck 2,
      pullbackMetric ((handle (Real.exp √2)).metric s) φ y = shrinkingCylinder s y :=
    fun s hs y hy => by simpa using h3 s hs y hy.1
  have key : ∀ s ∈ Icc (-1 : ℝ) 0, ∀ y ∈ standardNeck 2, ∀ k : ℕ, k ≤ 1 / (2 : ℝ) →
      ‖y‖ ^ (k + 2) * ‖iteratedFDeriv ℝ k (fun z => (2 : ℝ) • pullbackMetric
        ((handle (Real.exp √2)).metric (0 + s / 2)) φ z - shrinkingCylinder s z) y‖ ≤ 2 :=
      fun s hs y hy k hk => by
    obtain rfl : k = 0 := by
      by_contra hk0
      have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
      linarith
    have h5 : (2 : ℝ) • shrinkingCylinder (s / 2) y - shrinkingCylinder s y = roundCylinder y := by
      rw [shrinkingCylinder, shrinkingCylinder]
      module
    have h6 : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    rw [norm_iteratedFDeriv_zero, zero_add (s / 2), h4 (s / 2) ⟨by linarith [hs.1],
      by linarith [hs.2]⟩ y hy, h5, roundCylinder, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), zero_add, ← mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy.1))]
    linarith
  refine ⟨handle (Real.exp √2), φ, h4, isStrongNeck_smooth_iff.2
    ⟨⟨two_pos, two_pos, h1, h2, fun y hy k hk => ?_⟩, by norm_num, by norm_num, key⟩⟩
  simpa only [zero_div, add_zero, shrinkingCylinder_zero] using
    key 0 ⟨by norm_num, le_rfl⟩ y hy k hk

/-- The scalar curvature `R` of the shrinking product does not depend on the point, and it satisfies
`∂R/∂t = R²`. -/
theorem derivWithin_handle {t c : ℝ} [Fact (1 < c)]
    (ht : t ∈ Icc (handle c).start (handle c).finish) (x : SphereTimesCircle c) :
    Riemannian.gradientNormSqAt ((handle c).metric t)
      (Riemannian.scalarCurvatureAt ((handle c).metric t)) x = 0 ∧
    derivWithin (fun s => Riemannian.scalarCurvatureAt ((handle c).metric s) x)
      (Icc (handle c).start (handle c).finish) t =
        Riemannian.scalarCurvatureAt ((handle c).metric t) x ^ 2 := by
  have ht1 : 0 < 1 - t := by linarith [show t ≤ 1 / 2 from ht.2]
  have hd : HasDerivAt (fun s : ℝ => 1 / (1 - s)) ((1 / (1 - t)) ^ 2) t := by
    refine ((hasDerivAt_id t).const_sub 1).fun_inv ht1.ne' |>.const_mul 1 |>.congr_deriv ?_
    simp
  refine ⟨gradientNormSqAt_eq_zero (P := handle c)
    (SphereTimesCircle.scalarCurvatureAt_metric ht) x, ?_⟩
  rw [derivWithin_congr (fun s hs => SphereTimesCircle.scalarCurvatureAt_metric hs x)
    (SphereTimesCircle.scalarCurvatureAt_metric ht x),
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht),
    SphereTimesCircle.scalarCurvatureAt_metric ht]

/-- So the flow has canonical neighbourhoods on the scale `1`: when its scalar curvature reaches the
value `1`, its necks have become strong. -/
theorem hasCanonicalNeighbourhoods_handle {ε c C : ℝ} [Fact (1 < c)] (hε : 0 < ε)
    (hc : √2 / ε ≤ Real.log c) (hC : 1 ≤ C) (b : ℝ) :
    (smooth (handle c)).HasCanonicalNeighbourhoods ε C 1 b := fun G hG t ht _ x hx => by
  obtain rfl := List.mem_singleton.1 hG
  have hx' : (1 ^ 2 : ℝ)⁻¹ ≤ 1 / (1 - t) :=
    hx.trans_eq (SphereTimesCircle.scalarCurvatureAt_metric ht x)
  have ht1 : 0 < 1 - t := by linarith [show t ≤ 1 / 2 from ht.2]
  rw [one_pow, inv_one, le_div_iff₀ ht1] at hx'
  refine ⟨Or.inl ⟨_, isStrongNeck_handle hε hc ⟨by linarith, ht.2⟩ x⟩, ?_, ?_⟩
  · rw [(derivWithin_handle ht x).1]
    exact mul_nonneg (sq_nonneg C) (pow_nonneg ((by norm_num : (0 : ℝ) ≤ (1 ^ 2)⁻¹).trans hx) 3)
  · rw [(derivWithin_handle ht x).2, abs_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) hC

section NoCaps

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)} {ε C : ℝ} {x : M}

/-- The constant of a cap is greater than `1`. -/
theorem one_lt_of_isCapPoint (h : IsCapPoint g ε C x) : 1 < C := by
  obtain ⟨U, φ, hU, hx⟩ := h
  have hxU : x ∈ U := (interior_subset hx).1
  obtain ⟨c, hc, hR⟩ := hU.curvature_le
  exact ((le_mul_iff_one_le_left (hU.curvature_pos x hxU)).1 (hR x hxU x hxU)).trans_lt hc

/-- There are no `C`-components with the constant `1`. -/
theorem not_isPositiveComponentPoint : ¬ IsPositiveComponentPoint g 1 x := fun h => by
  have h1 := h.lt_diameter.trans h.diameter_lt
  rw [inv_one] at h1
  have hx : x ∈ component x := mem_connectedComponent
  exact h1.not_ge ((iInf₂_le x hx).trans
    (le_iSup₂ (f := fun y (_ : y ∈ component x) => ENNReal.ofReal (1 / √_)) x hx))

end NoCaps

/-- With the parameters `ε = 0` and `C = 1` no point has a canonical neighbourhood. So the
assumption says that before the time `b` all scalar curvatures are less than `r⁻²`. -/
theorem hasCanonicalNeighbourhoods_zero_iff {P : Stage.{u}} (F : WithSurgery P) (r b : ℝ) :
    F.HasCanonicalNeighbourhoods 0 1 r b ↔ ∀ G ∈ F.parts, ∀ t ∈ Icc G.1.start G.1.finish, t < b →
      ∀ x : G.1.carrier, Riemannian.scalarCurvatureAt (G.1.metric t) x < (r ^ 2)⁻¹ := by
  refine forall₂_congr fun G _ => forall₂_congr fun t _ => forall₂_congr fun _ x =>
    ⟨fun h => lt_of_not_ge fun hx => ?_, fun h hx => absurd hx h.not_ge⟩
  obtain ⟨K, φ, h1, -⟩ | h1 | h1 | ⟨-, c, g, -, -, δ, hδ, -⟩ := (h hx).1
  · exact h1.quality_pos.false
  · exact (one_lt_of_isCapPoint h1).false
  · exact not_isPositiveComponentPoint h1
  · exact (hδ.1.trans_lt hδ.2).false

/-- The rate at which the scalar curvature changes is the same in a part of a stage. -/
theorem derivWithin_restrict {P : Stage.{u}} {a b t : ℝ} (ha : P.start ≤ a) (hab : a < b)
    (hb : b ≤ P.finish) (ht : t ∈ Icc a b) (x : P.carrier) :
    derivWithin (fun s => Riemannian.scalarCurvatureAt (P.metric s) x) (Icc a b) t =
      derivWithin (fun s => Riemannian.scalarCurvatureAt (P.metric s) x) (Icc P.start P.finish) t :=
  (derivWithin_scalarCurvatureAt (P := restrict P ha hab hb) ht x).trans
    (derivWithin_scalarCurvatureAt ⟨ha.trans ht.1, ht.2.trans hb⟩ x).symm

/-- **Strong necks take time.** There are flows in which every point is at all times the centre of a
neck, so that the single metrics have canonical neighbourhoods on all scales, and in which the
scalar curvature has bounded derivatives. But with the constant `1` the flow does not have canonical
neighbourhoods at its beginning, since no neck is strong there. -/
theorem exists_hasCanonicalNeighbourhoods_iff {ε : ℝ} (hε : 0 < ε) : ∃ P : Stage.{0},
    (∀ t ∈ Icc P.start P.finish, ∀ C r,
      RicciFlow.HasCanonicalNeighbourhoods (P.metric t) ε C r) ∧
    (∀ t ∈ Icc P.start P.finish, ∀ x, Riemannian.gradientNormSqAt (P.metric t)
      (Riemannian.scalarCurvatureAt (P.metric t)) x = 0 ∧
        derivWithin (fun s => Riemannian.scalarCurvatureAt (P.metric s) x)
          (Icc P.start P.finish) t = Riemannian.scalarCurvatureAt (P.metric t) x ^ 2) ∧
    ∀ b, (smooth P).HasCanonicalNeighbourhoods ε 1 1 b ↔ b ≤ P.start := by
  have : Fact (1 < Real.exp (√2 / ε)) := ⟨Real.one_lt_exp_iff.2 (by positivity)⟩
  have hc : √2 / ε ≤ Real.log (Real.exp (√2 / ε)) := (Real.log_exp _).ge
  have h0 : (handle (Real.exp (√2 / ε))).start ≤ 0 := by norm_num
  refine ⟨restrict (handle (Real.exp (√2 / ε))) h0 one_half_pos le_rfl,
    fun t ht C r x _ => Or.inl (SphereTimesCircle.isNeckCentre_metric hε hc ht x), fun t ht x => ?_,
    fun b => ⟨fun h => le_of_not_gt fun hb => ?_, fun hb G hG t ht htb => ?_⟩⟩
  · have h := derivWithin_handle (c := Real.exp (√2 / ε)) ⟨h0.trans ht.1, ht.2⟩ x
    exact ⟨h.1, (derivWithin_restrict h0 one_half_pos le_rfl ht x).trans h.2⟩
  · obtain ⟨x⟩ : Nonempty (SphereTimesCircle (Real.exp (√2 / ε))) := inferInstance
    obtain ⟨K, φ, h1, -⟩ | h1 | h1 | ⟨-, -, g, -, h1, -⟩ :=
      (h ⟨_, smooth _⟩ (mem_parts _) 0 ⟨le_rfl, one_half_pos.le⟩ hb x (by
        rw [SphereTimesCircle.scalarCurvatureAt_metric (by norm_num)]
        norm_num)).1
    · have h2 := isUnscathed_of_isStrongNeck h1 (EuclideanSpace.single 0 1)
        (mem_standardNeck_of_norm_eq_one hε (by simp))
      have h3 : (0 : ℝ) ≤ 0 - 1 / K := h2
      linarith [one_div_pos.2 h1.scale_pos]
    · exact (one_lt_of_isCapPoint h1).false
    · exact not_isPositiveComponentPoint h1
    · refine SphereTimesCircle.not_sectionalCurvatureIn one_pos g fun y _ => h1 y ?_
      change y ∈ connectedComponent x
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ y
  · obtain rfl := List.mem_singleton.1 hG
    exact absurd (hb.trans ht.1) htb.not_ge

/-- The earlier stages count: the flow does not get canonical neighbourhoods by becoming extinct. -/
theorem exists_not_hasCanonicalNeighbourhoods_extinct {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Stage.{0}) (F : WithSurgery P), IsEmpty P.carrier ∧
      ∃ b, ¬ F.HasCanonicalNeighbourhoods ε 1 1 b := by
  obtain ⟨P, -, -, h⟩ := exists_hasCanonicalNeighbourhoods_iff hε
  exact ⟨_, surgery (smooth P) (extinction P), inferInstanceAs (IsEmpty Empty), P.start + 1,
    fun hF => (lt_add_one P.start).not_ge
      ((h _).1 fun G hG => hF G (List.mem_cons_of_mem _ hG))⟩

/-- A surgery that takes out nothing does not matter for the canonical neighbourhoods. -/
theorem hasCanonicalNeighbourhoods_cut_iff {P : Stage.{u}} {t₀ : ℝ} (h1 : P.start < t₀)
    (h2 : t₀ < P.finish) (ε C r b : ℝ) :
    (surgery (smooth _) (cut P h1 h2 ⊤)).HasCanonicalNeighbourhoods ε C r b ↔
      (smooth P).HasCanonicalNeighbourhoods ε C r b := by
  have key {t K : ℝ} {φ : EuclideanSpace ℝ (Fin 3) → P.carrier} :
      (smooth (restrict P le_rfl h1 h2.le)).IsStrongNeck t ε K φ ↔
        t ≤ t₀ ∧ (smooth P).IsStrongNeck t ε K φ := by
    simp only [isStrongNeck_smooth_iff]
    exact ⟨fun ⟨h3, h4, h5, h6⟩ => ⟨h5, h3, h4, h5.trans h2.le, h6⟩,
      fun ⟨h5, h3, h4, _, h6⟩ => ⟨h3, h4, h5, h6⟩⟩
  constructor
  · intro hF G hG t ht hb x hx
    obtain rfl := List.mem_singleton.1 hG
    obtain h | h := le_total t₀ t
    · have h5 := hF ⟨restrict P h1.le h2 le_rfl, _⟩ List.mem_cons_self t ⟨h, ht.2⟩ hb x hx
      rw [derivWithin_restrict h1.le h2 le_rfl ⟨h, ht.2⟩] at h5
      exact h5.imp_left fun h5 => h5.imp_left fun ⟨K, φ, h3, h4⟩ =>
        ⟨K, φ, ((isStrongNeck_cut_iff h1 h2).1 h3).2, h4⟩
    · have h5 := hF ⟨restrict P le_rfl h1 h2.le, _⟩ (List.mem_cons_of_mem _ List.mem_cons_self) t
        ⟨ht.1, h⟩ hb x hx
      rw [derivWithin_restrict le_rfl h1 h2.le ⟨ht.1, h⟩] at h5
      exact h5.imp_left fun h5 => h5.imp_left fun ⟨K, φ, h3, h4⟩ => ⟨K, φ, (key.1 h3).2, h4⟩
  · intro hF G hG t ht hb x hx
    obtain rfl | hG := List.mem_cons.1 hG
    · have h5 := hF ⟨P, _⟩ List.mem_cons_self t ⟨h1.le.trans ht.1, ht.2⟩ hb x hx
      rw [← derivWithin_restrict h1.le h2 le_rfl ht] at h5
      exact h5.imp_left fun h5 => h5.imp_left fun ⟨K, φ, h3, h4⟩ =>
        ⟨K, φ, (isStrongNeck_cut_iff h1 h2).2 ⟨ht.1, h3⟩, h4⟩
    · obtain rfl := List.mem_singleton.1 hG
      have h5 := hF ⟨P, _⟩ List.mem_cons_self t ⟨ht.1, ht.2.trans h2.le⟩ hb x hx
      rw [← derivWithin_restrict le_rfl h1 h2.le ht] at h5
      exact h5.imp_left fun h5 => h5.imp_left fun ⟨K, φ, h3, h4⟩ => ⟨K, φ, key.2 ⟨ht.2, h3⟩, h4⟩

end Published3.WithSurgerySanity
