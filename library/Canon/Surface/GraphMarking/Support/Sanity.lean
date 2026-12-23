/-
Tests for markings which agree outside a subsurface.
-/
import Canon.Surface.GraphMarking.Support
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.PantsEmbedding
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Images
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.BordismPresentation.Markings.Transport
import Canon.Lemmas.BordismPresentation.Markings.TwoPants
import Canon.Lemmas.FurtherTheory.GraphMarking.Arrows
import Canon.Surface.LegoGraph.Witnesses.SMove
import Canon.Surface.MarkingComplex
import Canon.Surface.MarkingComplex.Witnesses.AdjacentPants

/-!
# Tests for markings which agree outside a subsurface

* Agreement outside a subsurface is symmetric and transitive and passes to larger subsurfaces, and
  any two markings agree outside the interior of a connected surface.  Without distinguished edges
  it is the agreement of pants decompositions with seams.
* On the one-holed torus with one curve the adapted subsurfaces are the pair of pants off the curve
  and the whole interior.  A turn along the curve moves its marked point, so the markings do not
  agree off the curve.
* For two pairs of pants side by side, markings agree outside the left one when their triangles on
  the right are the same and have the same distinguished edges.
* When two pairs of pants share a curve, markings agree outside one of them when their edges in the
  other one are the same, also those which end on the curve.
-/

namespace FurtherTheory.AgreeOutsideSanity

open scoped Manifold ContDiff
open Set Surface BordismPresentation

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {𝒢 : GraphFamily} {U V : Set S}
  {M M' M'' : FurtherTheory.Marking X 𝒢}

/-- Property. A marking agrees with itself outside the subsurfaces made of its pieces. -/
theorem agreeOutside_self_iff : M.AgreeOutside U M ↔ M.IsAdapted U :=
  ⟨fun h => h.1, fun h => ⟨h, h, rfl, rfl, rfl, rfl⟩⟩

/-- Property. Agreement outside is symmetric. -/
theorem agreeOutside_symm (h : M.AgreeOutside U M') : M'.AgreeOutside U M :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

/-- Property. Agreement outside is transitive. -/
theorem agreeOutside_trans (h : M.AgreeOutside U M') (h' : M'.AgreeOutside U M'') :
    M.AgreeOutside U M'' :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.1.trans h'.2.2.2.2.1, h.2.2.2.2.2.trans h'.2.2.2.2.2⟩

/-- Property. Markings which agree outside a subsurface agree outside every larger one made of
pieces of both. -/
theorem agreeOutside_mono (h : M.AgreeOutside U M') (hUV : U ⊆ V) (hM : M.IsAdapted V)
    (hM' : M'.IsAdapted V) : M.AgreeOutside V M' := by
  have key : ∀ {A B : Set (Set S)}, A \ seamsIn A U = B \ seamsIn B U →
      A \ seamsIn A V ⊆ B \ seamsIn B V := fun e s hs =>
    have hs' : ¬ (s ∩ V).Nonempty := fun h => hs.2 ⟨hs.1, h⟩
    ⟨(e.subset ⟨hs.1, fun h => hs' (h.2.mono (inter_subset_inter_right _ hUV))⟩).1,
      fun h => hs' h.2⟩
  obtain ⟨-, -, hc, hp, he, hd⟩ := h
  refine ⟨hM, hM', ?_, ?_, (key he).antisymm (key he.symm), (key hd).antisymm (key hd.symm)⟩
  · ext c
    exact ⟨fun h => ⟨(hc.subset ⟨h.1, fun h' => h.2 (h'.trans hUV)⟩).1, h.2⟩,
      fun h => ⟨(hc.superset ⟨h.1, fun h' => h.2 (h'.trans hUV)⟩).1, h.2⟩⟩
  · ext x
    exact ⟨fun h => ⟨(hp.subset ⟨h.1, fun h' => h.2 (hUV h')⟩).1, h.2⟩,
      fun h => ⟨(hp.superset ⟨h.1, fun h' => h.2 (hUV h')⟩).1, h.2⟩⟩

/-- Property. Any two markings agree outside the interior of the surface, if it is connected. -/
theorem agreeOutside_interior (h : IsConnected (I.interior S)) :
    M.AgreeOutside (I.interior S) M' := by
  have hin : ∀ N : FurtherTheory.Marking X 𝒢, N.IsAdapted (I.interior S) ∧
      {c ∈ N.curves | ¬ c ⊆ I.interior S} = ∅ ∧ N.points \ I.interior S = ∅ ∧
      N.edges \ seamsIn N.edges (I.interior S) = ∅ ∧
      N.distinguished \ seamsIn N.distinguished (I.interior S) = ∅ := by
    intro N
    have hc : ∀ c ∈ N.curves, c ⊆ I.interior S := fun c hc =>
      ModelWithCorners.compl_boundary (I := I) (M := S) ▸
        (N.disjoint_boundary c hc).subset_compl_right
    have he : ∀ A ∈ N.edges, (A ∩ I.interior S).Nonempty := fun A hA => by
      obtain ⟨x, hxA, hx⟩ := N.edge_meets A hA
      exact ⟨x, hxA, ModelWithCorners.compl_boundary (I := I) (M := S) ▸ fun h => hx (.inl h)⟩
    exact ⟨⟨∅, empty_subset _, isCutComponent_interior h⟩,
      eq_empty_of_forall_notMem fun c h => h.2 (hc c h.1),
      sdiff_eq_empty.2 (N.points_subset.trans (sUnion_subset hc)),
      sdiff_eq_empty.2 fun A hA => ⟨hA, he A hA⟩,
      sdiff_eq_empty.2 fun A hA => ⟨hA, he A (N.distinguished_subset hA)⟩⟩
  obtain ⟨a₀, a₁, a₂, a₃, a₄⟩ := hin M
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := hin M'
  exact ⟨a₀, b₀, a₁.trans b₁.symm, a₂.trans b₂.symm, a₃.trans b₃.symm, a₄.trans b₄.symm⟩

/-- Without distinguished edges this is the agreement of pants decompositions with seams. -/
theorem agreeOutside_seams_iff {M M' : Surface.Marking X} :
    (withArrows M ∅ (empty_subset _)).AgreeOutside U (withArrows M' ∅ (empty_subset _)) ↔
      M.AgreeOutside U M' :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_iff_left rfl

end General

section Torus

open OneHoledTorus

/-- The interior of the one-holed torus is connected. -/
theorem isConnected_interior_torus : IsConnected ((𝓡∂ 2).interior Body) := by
  have e : ((𝓡∂ 2).boundary Body ∪ ⋃₀ {curve})ᶜ ⊆ (𝓡∂ 2).interior Body := by
    rw [← ModelWithCorners.compl_boundary]
    exact compl_subset_compl.2 subset_union_left
  obtain ⟨x, hx, -⟩ := isCutComponent_chart
  refine ⟨⟨x, e hx⟩, isPreconnected_image_chart_open.subset_closure (image_chart_open ▸ e)
    fun y hy => ?_⟩
  by_cases hyc : y ∈ curve
  · rw [← image_chart_hole 1 (by simp [Planar.pantsHoles])] at hyc
    refine (continuousOn_chart.mono GenusZero.closure_pants.le).image_closure ?_
    rw [GenusZero.closure_pants]
    exact image_mono (by simpa using hole_subset (.inl rfl)) hyc
  · refine subset_closure (image_chart_open ▸ ?_)
    rw [← ModelWithCorners.compl_boundary] at hy
    rw [sUnion_singleton, compl_union]
    exact ⟨hy, hyc⟩

/-- Value. The one-holed torus is marked by one curve.  The subsurfaces adapted to this marking are
the pair of pants off the curve and the whole interior. -/
theorem isAdapted_torus_iff {D : Set (Set Body)} {hD : D ⊆ marking.seams} {U : Set Body} :
    (withArrows marking D hD).IsAdapted U ↔
      U = ((𝓡∂ 2).boundary Body ∪ curve)ᶜ ∨ U = (𝓡∂ 2).interior Body := by
  have key : ∀ {D : Set (Set Body)}, IsPreconnected ((𝓡∂ 2).boundary Body ∪ ⋃₀ D)ᶜ →
      IsCutComponent (𝓡∂ 2) D U → U = ((𝓡∂ 2).boundary Body ∪ ⋃₀ D)ᶜ := by
    rintro D hD ⟨x, hx, rfl⟩
    exact hD.connectedComponentIn hx
  constructor
  · rintro ⟨D, hD, hU⟩
    rcases subset_singleton_iff_eq.1 hD with rfl | rfl
    · rw [← ModelWithCorners.compl_boundary]
      refine .inr ((key ?_ hU).trans (by simp))
      simpa [ModelWithCorners.compl_boundary] using isConnected_interior_torus.isPreconnected
    · refine .inl ((key ?_ hU).trans (by simp))
      exact image_chart_open ▸ isPreconnected_image_chart_open
  · rintro (rfl | rfl)
    · exact ⟨{curve}, subset_rfl, by simpa [image_chart_open] using isCutComponent_chart⟩
    · exact ⟨∅, empty_subset _, isCutComponent_interior isConnected_interior_torus⟩

/-- Example. Two markings of the one-holed torus with different curves agree outside its
interior. -/
theorem exists_agreeOutside_curves_ne : ∃ M M' : FurtherTheory.Marking eSurface anyArrows,
    M.AgreeOutside ((𝓡∂ 2).interior Body) M' ∧ M.curves ≠ M'.curves := by
  obtain ⟨M', h, -, hM', -, hc⟩ := SMoveWitness.exists_isSMove
  refine ⟨withArrows marking ∅ (empty_subset _), withArrows M' ∅ (empty_subset _),
    agreeOutside_interior isConnected_interior_torus, fun e => ?_⟩
  have e : {curve} = M'.curves := e
  rw [hM'.1, show marking.curves = {curve} from rfl, image_singleton, singleton_eq_singleton_iff]
    at e
  have h0 : ContinuousMap.fst.comp (inclusion.comp (((h : Body ≃ₜ Body) : C(Body, Body)).comp
      ⟨curveLoop, isEmbedding_curveLoop.continuous⟩)) = ContinuousMap.const Circle negOne := by
    ext z
    exact congrArg id (e.superset (mem_image_of_mem _ (range_curveLoop ▸ mem_range_self z)))
  have h1 := congrFun hc 0
  unfold torusClass Torus.loopClass at h1
  rw [h0, Circle.degree_const] at h1
  simp at h1

/-- How far the circle over `u` is turned: half a turn on the curve, nothing near the hole. -/
noncomputable def curveAngle (θ : ℝ) (p : Circle × Circle) : ℝ := θ * max 0 (-(p.1 : ℂ).re)

/-- The one-holed torus is turned along its curve. -/
noncomputable def curveTurn (θ : ℝ) (x : Body) : Body :=
  ofTorus ((toTorus x).1, (toTorus x).2 * Circle.exp (curveAngle θ (toTorus x)))

theorem toTorus_curveTurn (θ : ℝ) (x : Body) : toTorus (curveTurn θ x) =
    ((toTorus x).1, (toTorus x).2 * Circle.exp (curveAngle θ (toTorus x))) := by
  refine toTorus_ofTorus ?_
  rcases le_total 0 ((toTorus x).1 : ℂ).re with h | h
  · rw [curveAngle, max_eq_left (neg_nonpos.2 h), mul_zero, Circle.exp_zero, mul_one]
    exact x.2.2
  · have h2 := (Complex.abs_re_le_norm
      (((toTorus x).2 * Circle.exp (curveAngle θ (toTorus x)) : Circle) : ℂ)).trans_eq
        (Circle.norm_coe _)
    have h3 := (abs_le.1 h2).2
    simp only [level, coords]
    linarith

/-- The turn along the curve is a homeomorphism. -/
noncomputable def curveTurnHomeo (θ : ℝ) : Body ≃ₜ Body :=
  have hinv (θ : ℝ) (x : Body) : curveTurn (-θ) (curveTurn θ x) = x := injective_toTorus <| by
    rw [toTorus_curveTurn, toTorus_curveTurn]
    refine Prod.ext rfl ?_
    show (_ * Circle.exp (θ * _)) * Circle.exp (-θ * _) = _
    rw [mul_assoc, ← Circle.exp_add, neg_mul, add_neg_cancel, Circle.exp_zero, mul_one]
  have hc (θ : ℝ) : Continuous (curveTurn θ) := by
    refine isEmbedding_toTorus.continuous_iff.2 ?_
    rw [show toTorus ∘ curveTurn θ = _ from funext (toTorus_curveTurn θ)]
    have := isEmbedding_toTorus.continuous
    unfold curveAngle
    fun_prop
  { toFun := curveTurn θ
    invFun := curveTurn (-θ)
    left_inv := hinv θ
    right_inv := fun x => by simpa using hinv (-θ) x
    continuous_toFun := hc θ
    continuous_invFun := hc (-θ) }

theorem curveTurnHomeo_mem_fixing (θ : ℝ) :
    curveTurnHomeo θ ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Body) := by
  intro x hx
  refine injective_toTorus ((toTorus_curveTurn θ x).trans ?_)
  have h : 0 ≤ ((toTorus x).1 : ℂ).re := by
    have h := boundary_eq.subset hx
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm ((toTorus x).2 : ℂ)).trans_eq
      (Circle.norm_coe _))).2
    have h : 39 - 13 * ((toTorus x).1 : ℂ).re - 38 * ((toTorus x).2 : ℂ).re = 0 := h
    linarith
  rw [curveAngle, max_eq_left (neg_nonpos.2 h), mul_zero, Circle.exp_zero, mul_one]

theorem isotopicThrough_curveTurnHomeo (θ : ℝ) :
    Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary Body)) (curveTurnHomeo θ) 1 := by
  refine Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => curveTurnHomeo ((1 - q.1) * θ) q.2, ?_⟩, fun p => ?_, fun p => ?_,
      fun t => ⟨curveTurnHomeo ((1 - t) * θ), curveTurnHomeo_mem_fixing _, fun p => rfl⟩⟩
  · refine isEmbedding_toTorus.continuous_iff.2 ?_
    rw [show toTorus ∘ (fun q : unitInterval × Body => curveTurnHomeo ((1 - q.1) * θ) q.2) = _ from
      funext fun q => toTorus_curveTurn _ q.2]
    have := isEmbedding_toTorus.continuous
    unfold curveAngle
    fun_prop
  · simp
  · refine injective_toTorus ((toTorus_curveTurn _ p).trans ?_)
    simp [curveAngle]

/-- The marking after half a turn along its curve. -/
noncomputable def turnedMarking : Surface.Marking eSurface :=
  imageMarking ⟨_, Markings.mem_homeoGroup_of_isotopic (isotopicThrough_curveTurnHomeo Real.pi)⟩
    marking

theorem toTorus_curveTurn_pi {x : Body} (hx : x ∈ curve) :
    toTorus (curveTurnHomeo Real.pi x) = (negOne, (toTorus x).2 * negOne) := by
  have h : ((toTorus x).1 : ℂ) = -1 := hx
  refine (toTorus_curveTurn Real.pi x).trans (Prod.ext (Circle.ext h) ?_)
  refine congrArg ((toTorus x).2 * ·) (Circle.ext ?_)
  rw [curveAngle, h]
  simp [negOne]

/-- The turn keeps the curve. -/
theorem curves_turnedMarking : turnedMarking.curves = {curve} :=
  (image_singleton ..).trans <| congrArg _ <| Subset.antisymm
    (image_subset_iff.2 fun x hx => (congrArg (fun p : Circle × Circle => (p.1 : ℂ))
      (toTorus_curveTurn Real.pi x)).trans hx)
    fun x hx => ⟨(curveTurnHomeo Real.pi).symm x, (congrArg (fun p : Circle × Circle => (p.1 : ℂ))
      (toTorus_curveTurn (-Real.pi) x)).trans hx, (curveTurnHomeo Real.pi).apply_symm_apply x⟩

/-- Non-example. Turning the one-holed torus along its curve keeps the curve and moves its marked
point, so the markings do not agree outside the pair of pants off the curve. -/
theorem exists_curves_eq_not_agreeOutside :
    ∃ M M' : FurtherTheory.Marking eSurface anyArrows, M.curves = {curve} ∧ M'.curves = {curve} ∧
      M.distinguished = ∅ ∧ M'.distinguished = ∅ ∧
        ¬ M.AgreeOutside ((𝓡∂ 2).boundary Body ∪ curve)ᶜ M' := by
  refine ⟨withArrows marking ∅ (empty_subset _), withArrows turnedMarking ∅ (empty_subset _), rfl,
    curves_turnedMarking, rfl, rfl, fun h => ?_⟩
  obtain ⟨x, rfl, hx⟩ : basePoint ∈ turnedMarking.points :=
    (h.2.2.2.1.subset ⟨rfl, fun h => h (.inr rfl)⟩).1
  have h2 := congrArg (fun p : Circle × Circle => (p.2 : ℂ))
    ((toTorus_curveTurn_pi rfl).symm.trans (congrArg toTorus hx))
  exact Complex.I_ne_zero (self_eq_neg.1 (h2.symm.trans (mul_neg_one _)))

end Torus

section TwoPants

open TwoPants

/-- The triangle on the right consists of the seams which do not meet the left pair of pants. -/
theorem sdiff_seamsIn_left (t u : Bool) :
    (marking t u).seams \ seamsIn (marking t u).seams (piece false) = seamsAt true u := by
  have off : ∀ A ∈ seamsAt true u, ¬ (A ∩ piece false).Nonempty := by
    rintro A hA ⟨x, hx, p, -, rfl⟩
    obtain ⟨q, hq⟩ := subset_range_of_mem_seamsAt hA hx
    exact Bool.noConfusion (side_eq_side_iff.1 hq).1
  ext A
  constructor
  · rintro ⟨hA | hA, h⟩
    exacts [(h ⟨.inl hA, seam_meets_piece hA⟩).elim, hA]
  · exact fun hA => ⟨.inr hA, fun h => off A hA h.2⟩

/-- Value. Two pairs of pants lie side by side, each with one of two triangles.  Two such markings
agree outside the left one exactly when their triangles on the right are the same. -/
theorem agreeOutside_left_iff {t u t' u' : Bool} :
    (withArrows (marking t u) ∅ (empty_subset _)).AgreeOutside (piece false)
      (withArrows (marking t' u') ∅ (empty_subset _)) ↔ u = u' := by
  have hp := isCutComponent_piece false
  constructor
  · rintro ⟨-, -, -, -, h, -⟩
    replace h := (sdiff_seamsIn_left t u).symm.trans (h.trans (sdiff_seamsIn_left t' u'))
    have key : seamsAt true false ≠ seamsAt true true := fun e =>
      image_seamsAt_ne 1 true (((image_congr fun A _ => image_id A).trans (image_id _)).trans e)
    cases u <;> cases u'
    exacts [rfl, (key h).elim, (key h.symm).elim, rfl]
  · rintro rfl
    exact ⟨⟨∅, subset_rfl, hp⟩, ⟨∅, subset_rfl, hp⟩, rfl, rfl,
      (sdiff_seamsIn_left t u).trans (sdiff_seamsIn_left t' u).symm, rfl⟩

/-- Non-example. Markings with the same edges differ outside the left pair of pants when only one of
them has distinguished edges on the right; outside the right one they agree. -/
theorem agreeOutside_arrows {t u : Bool} :
    let M := marking t u
    let D := seamsIn M.seams (piece true)
    (withArrows M ∅ (empty_subset _)).AgreeOutside (piece true) (withArrows M D fun _ h => h.1) ∧
      ¬ (withArrows M ∅ (empty_subset _)).AgreeOutside (piece false)
        (withArrows M D fun _ h => h.1) := by
  intro M D
  have hp := isCutComponent_piece true
  have hD : D ⊆ seamsIn D (piece true) := fun A hA => ⟨hA, hA.2⟩
  refine ⟨⟨⟨∅, subset_rfl, hp⟩, ⟨∅, subset_rfl, hp⟩, rfl, rfl, rfl,
    (empty_sdiff _).trans (sdiff_eq_empty.2 hD).symm⟩, fun h => ?_⟩
  have h := h.2.2.2.2.2
  change ∅ \ _ = D \ _ at h
  obtain ⟨A, B, C, -, -, -, -, -, -, e⟩ := isPantsSeams_seamsOf u
  have hA : chart true '' A ∈ seamsAt true u := ⟨A, e ▸ .inl rfl, rfl⟩
  have hA' := (sdiff_seamsIn_left t u).superset hA
  rw [empty_sdiff] at h
  exact h.superset ⟨⟨hA'.1, seam_meets_piece hA⟩, fun h' => hA'.2 ⟨hA'.1, h'.2⟩⟩

end TwoPants

section AdjacentPants

open AdjacentPants

/-- Value. A curve cuts the four-holed sphere into two pairs of pants, each with one of two systems
of edges.  Two such markings agree outside one pair of pants exactly when they have the same edges
in the other one, although some of these edges end on the curve. -/
theorem agreeOutside_piece_iff {t u t' u' : Bool} :
    ((withArrows (marking t u) ∅ (empty_subset _)).AgreeOutside (piece false)
        (withArrows (marking t' u') ∅ (empty_subset _)) ↔ u = u') ∧
      ((withArrows (marking t u) ∅ (empty_subset _)).AgreeOutside (piece true)
        (withArrows (marking t' u') ∅ (empty_subset _)) ↔ t = t') := by
  have key : ∀ {t u t' u' : Bool} {P : Set _}, seamsIn (marking t u).seams P =
      seamsIn (marking t' u').seams P → Markings.IsStandardPants (marking t u) P →
        Markings.IsStandardPants (marking t' u') P := by
    rintro t u t' u' _ e ⟨φ, ⟨h, h'⟩, rfl⟩
    exact ⟨φ, ⟨h, e.symm.trans h'⟩, rfl⟩
  rw [agreeOutside_seams_iff, agreeOutside_seams_iff]
  refine ⟨⟨fun h => ?_, fun h => h ▸ agreeOutside_inner t t' u⟩,
    ⟨fun h => ?_, fun h => h ▸ agreeOutside_outer t u u'⟩⟩
  · have e := (seams_eq t u).1.symm.trans (h.2.2.2.2.trans (seams_eq t' u').1)
    have h := (isStandardPants_piece_iff t u).2.symm.trans
      (Iff.trans ⟨key e, key e.symm⟩ (isStandardPants_piece_iff t' u').2)
    cases u <;> cases u' <;> simp_all
  · have e := (seams_eq t u).2.symm.trans (h.2.2.2.2.trans (seams_eq t' u').2)
    have h := (isStandardPants_piece_iff t u).1.symm.trans
      (Iff.trans ⟨key e, key e.symm⟩ (isStandardPants_piece_iff t' u').1)
    cases t <;> cases t' <;> simp_all

/-- Non-example. Two markings with the same curves and points can differ outside a pair of pants in
one edge which ends on the boundary of the pair of pants.  They do not agree outside it. -/
theorem exists_not_agreeOutside : ∃ (S : Type) (_ : TopologicalSpace S)
    (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S) (X : ESurface (𝓡∂ 2) S)
    (M M' : FurtherTheory.Marking X anyArrows) (U : Set S), M.IsAdapted U ∧ M'.IsAdapted U ∧
      M.curves = M'.curves ∧ M.points = M'.points ∧ M.distinguished = M'.distinguished ∧
      {A ∈ M.edges | Disjoint A (closure U)} = {A ∈ M'.edges | Disjoint A (closure U)} ∧
      ¬ M.AgreeOutside U M' := by
  have hO : FusionWitness.lift (FusionWitness.innerChart Planar.outerPoint) ∈
      closure (piece true) := by
    have e : FusionWitness.innerChart Planar.outerPoint = Planar.fusionPoint := by
      simp [FusionWitness.innerChart, Planar.fusionPoint, Planar.outerPoint]
      ring
    exact e ▸ lift_fusionPoint_mem_closure true
  have hA : ∀ {t : Bool}, ∀ A ∈ template t, Planar.outerPoint ∉ A →
      A = segment ℝ Planar.leftPoint Planar.rightPoint := by
    rintro (_ | _) A (rfl | rfl | rfl) hA
    exacts [rfl, (hA (right_mem_segment ..)).elim, (hA (right_mem_segment ..)).elim, rfl,
      (hA (right_mem_segment ..)).elim, (hA Planar.outerPoint_mem_encirclingArc).elim]
  have key : ∀ {t t' : Bool}, {A ∈ (marking t false).seams | Disjoint A (closure (piece true))} ⊆
      {A ∈ (marking t' false).seams | Disjoint A (closure (piece true))} := by
    rintro t t' _ ⟨⟨_, ⟨A, hAt, rfl⟩ | hs, rfl⟩, hn⟩
    · obtain rfl := hA A hAt fun h => disjoint_left.1 hn ⟨_, ⟨_, h, rfl⟩, rfl⟩ hO
      exact ⟨⟨_, .inl ⟨_, by cases t' <;> exact .inl rfl, rfl⟩, rfl⟩, hn⟩
    · exact ⟨⟨_, .inr hs, rfl⟩, hn⟩
  exact ⟨_, _, _, _, _, withArrows (marking false false) ∅ (empty_subset _),
    withArrows (marking true false) ∅ (empty_subset _), piece true,
    (agreeOutside_outer false false false).1, (agreeOutside_outer true false false).1, rfl, rfl,
    rfl, key.antisymm key, fun h => Bool.false_ne_true (agreeOutside_piece_iff.2.1 h)⟩

end AdjacentPants

end FurtherTheory.AgreeOutsideSanity
