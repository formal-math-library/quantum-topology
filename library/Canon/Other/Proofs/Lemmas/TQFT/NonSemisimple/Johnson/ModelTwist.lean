import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxMeridian
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Transfer
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelAxes
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelDiscs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelSite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.SliceParam
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.TwistModel

/-!
# The twist model from the model graph

A triple split at the union of a decorated surface and a grading sphere, read in space through
surgery on the circle of the box round the last legs of the model graph, is a twist model: the
bands are those round the two edges of the pair, and a meridian of the circle crosses the level
once at the sphere and once at the surface, at points that depend only on the placement.

## Main definitions

* `Canon.JohnsonModel.ModelPlacement.HandleSplit`: the triples the handle of the sphere gives.
* `Canon.JohnsonModel.twistScalar`

## Main results

* `Canon.JohnsonModel.ModelPlacement.exists_crossingPoints`
-/

noncomputable section

open Set Function Metric Real
open scoped Manifold ContDiff

namespace Canon

namespace JohnsonModel

open HandlebodyProfile (Surface)
open RegularFunction (incl)
open DecoratedSurface (gradingSlots gradingCoordinate gradingSphere)
open SphereHandle (slice slotSet boxKnot boxTube levelParam)
open StandardSurface (Space holeAbscissa)

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {r : ℕ} [r.AtLeastTwo]

/-- The bands across a hole lie beyond the abscissa one. -/
lemma one_le_incl_discBand {g k : ℕ} (hk : k < g) (s : Bool) (q : ℝ × ℝ) :
    1 ≤ incl (discBand g k s q) 0 := by
  have h : incl (discBand g k s q) 0 = StandardSurface.arcAbscissa k
    (-StandardSurface.sign s * q.2) :=
    (StandardSurface.arcBand_coord hk s (-q.1, -StandardSurface.sign s * q.2)).1
  rw [h]
  have h' := abs_lt.1 (StandardSurface.abs_arcAbscissa (k := k) (-StandardSurface.sign s * q.2))
  have := Layout.three_le_holeAbscissa k
  linarith [h'.1]

variable (r) in
/-- The twist scalar on the right edge of the pair, and on the left. -/
def twistScalar (a : ℂ) (s : ℤ) (σ : Bool) : ℂ :=
  qPow r (((if σ then a + 2 * s else a) ^ 2 - (r - 1 : ℂ) ^ 2) / 2)

namespace ModelPlacement

variable {S : DecoratedSurface r} {l : Layout} {k : ℤ} (M : ModelPlacement S l k)

/-- The circle of the box. -/
def knot : SpatialFramedLink :=
  boxKnot (boxMap_chart (mid := boxMid l k) M.onTopSheet.width_pos).1
    (injective_boxMap M.onTopSheet.width_pos)

/-- A point off the disc is left where it was by the new parametrisation. -/
lemma levelParam_of_notMem {N : Type*} (σ : Fin 1 → ℝ × ℂ → N) (ψ : SphereThree → N)
    {y : S.surface.carrier} (hy : y ∉ range M.disc) :
    levelParam σ ψ (toSphereThree ∘ boxMap (boxMid l k) (boxStep l k))
      (param l.genus ∘ M.toModel) M.disc (Sum.inl y) = ψ (param l.genus (M.toModel y)) := by
  rw [levelParam, Sum.elim_inl, SphereHandle.surfaceParam,
    if_neg fun e => hy ⟨0, e.symm⟩, SphereHandle.surfacePush_of_notMem hy]
  rfl

/-- A point beyond the abscissa one is off the disc. -/
lemma notMem_range_disc {y : S.surface.carrier} (hy : 1 ≤ incl (M.toModel y) 0) :
    y ∉ range M.disc := by
  rintro ⟨x, rfl⟩
  rw [M.toModel_disc] at hy
  have e := congrArg (fun q : Space => q 1) (turn_incl_boxDisc M.onTopSheet x)
  simp [turn_apply] at e
  have h := (boxMap_mem (mid := boxMid l k) (boxStep_pos l k) (slice x)).2.2
  linarith

/-- A triple split at the union with the sphere, read in space through surgery on the circle of
the box, as the handle of the sphere gives it. -/
structure HandleSplit (M : ModelPlacement S l k) (G : SpaceRibbonGraph r) where
  /-- The triple. -/
  triple : ColouredTriple r
  connectedSpace : ConnectedSpace triple.manifold.carrier
  /-- The solid torus glued in. -/
  core : Fin 1 → ℝ × ℂ → triple.manifold.carrier
  /-- The map of the exterior. -/
  glue : SphereThree → triple.manifold.carrier
  /-- The function of which the surface is the zero level. -/
  height : triple.manifold.carrier → ℝ
  isSurgeryGluing : M.knot.toLink.IsSurgeryGluing triple.manifold.orientation
    (boxTube (boxMap (boxMid l k) (boxStep l k))) glue core
  isReadBy : triple.IsReadBy M.knot glue G fun _ => QuotientAddGroup.mk (1 / 2 : ℂ)
  isSplit : triple.IsSplit (S.disjointUnion (gradingSphere r k)) height
    (levelParam core glue (toSphereThree ∘ boxMap (boxMid l k) (boxStep l k))
      (param l.genus ∘ M.toModel) M.disc)
  sign_height : ∀ q, q ∉ toSphereThree '' M.knot.toLink.image →
    SignType.sign (height (glue q)) = SignType.sign (level l.genus q)

variable {M} {a : ℂ} {s : ℤ} {j : Fin l.genus → ℂ}
  {pts : Fin l.points → TangleEnd (UnrolledWeightModule r)}
  {circle : Fin l.genus → UnrolledWeightModule r}
  {B : Boxes (networkColouring l a s j pts circle) (CouponColour (UnrolledWeightModule r))}
  {ea eb : ℝ × ℝ → S.surface.carrier} {τ : Bool}

/-- The circle of the box misses the charts round legs. -/
lemma disjoint_knot_discChart (σ : Bool) :
    Disjoint M.knot.toLink.image (range (discChart l.genus l.pair σ)) := by
  refine disjoint_left.2 fun x hx => ?_
  obtain ⟨i, t, rfl⟩ : ∃ i t, M.knot.toLink.curve i t = x := by simpa [Link.image] using hx
  refine disjoint_left.1 (disjoint_range_boxMap_discChart (mid := boxMid l k)
    (boxStep_pos l k) l.genus l.pair σ) ?_
  exact ⟨_, ((SphereHandle.isTubeSystem_boxTube
    (boxMap_chart (mid := boxMid l k) M.onTopSheet.width_pos).1
    (injective_boxMap M.onTopSheet.width_pos)).isOpenTubeFamily).core i t⟩

lemma disjoint_knot_graph {κC : Colouring l (UnrolledWeightModule r)}
    (B : Boxes κC (CouponColour (UnrolledWeightModule r))) :
    Disjoint M.knot.toLink.image (graph κC B).1.image :=
  boxKnot_notMem_graph κC B M.onTopSheet.width_pos fun i _ => exists_int_boxMid M.points_eq i

/-- The sign of the height over the chart of space. -/
lemma HandleSplit.height_iff {G : SpaceRibbonGraph r} (X : M.HandleSplit G) {x : Space}
    (hx : x ∉ M.knot.toLink.image) :
    (X.height (X.glue (toSphereThree x)) ≤ 0 ↔ spaceLevel l.genus x ≤ 0) ∧
      (X.height (X.glue (toSphereThree x)) = 0 ↔ spaceLevel l.genus x = 0) ∧
      (0 ≤ spaceLevel l.genus x → 0 ≤ X.height (X.glue (toSphereThree x))) := by
  have h := X.sign_height _ fun ⟨y, hy, e⟩ =>
    hx ((toSphereThree_injective e : y = x) ▸ hy)
  rcases lt_trichotomy (spaceLevel l.genus x) 0 with h0 | h0 | h0
  · have h' : X.height (X.glue (toSphereThree x)) < 0 := by
      rw [sign_neg ((level_toSphereThree_neg_iff _).2 h0), sign_eq_neg_one_iff] at h
      exact h
    exact ⟨iff_of_true h'.le h0.le, iff_of_false h'.ne h0.ne, fun h1 => absurd h1 h0.not_ge⟩
  · have h' : X.height (X.glue (toSphereThree x)) = 0 := by
      rw [(level_toSphereThree_eq_zero_iff _).2 h0, _root_.sign_zero] at h
      exact _root_.sign_eq_zero_iff.1 h
    exact ⟨iff_of_true h'.le h0.le, iff_of_true h' h0, fun _ => h'.ge⟩
  · have h' : 0 < X.height (X.glue (toSphereThree x)) := by
      rw [sign_pos ((level_toSphereThree_pos_iff _).2 h0), sign_eq_one_iff] at h
      exact h
    exact ⟨iff_of_false h'.not_ge h0.not_ge, iff_of_false h'.ne' h0.ne', fun _ => h'.le⟩

/-- A band of the placement gives a twist disc in the split triple. -/
lemma HandleSplit.isTwistDisc (X : M.HandleSplit (graph (networkColouring l a s j pts circle) B))
    {e : ℝ × ℝ → S.surface.carrier} {σ : Bool} (he : IsAnnularBand (𝓡 2) e)
    (hband : ∀ x, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      M.toModel (e (x, t)) = discBand l.genus l.pair σ (x, t)) :
    X.triple.IsTwistDisc (S := S.disjointUnion (gradingSphere r k)) X.height
      (levelParam X.core X.glue (toSphereThree ∘ boxMap (boxMid l k) (boxStep l k))
        (param l.genus ∘ M.toModel) M.disc)
      (Sum.inl ∘ e) (X.glue ∘ toSphereThree ∘ discChart l.genus l.pair σ) (1 / 2) := by
  refine isTwistDisc_discChart (S := S.disjointUnion (gradingSphere r k))
    (T := graph (networkColouring l a s j pts circle) B) X.isSurgeryGluing l.pair_lt
    (disjoint_knot_discChart σ)
    (fun x hx => ⟨(X.height_iff hx).1, (X.height_iff hx).2.1⟩) X.isSplit.range_param.subset
    (EmbeddedRibbonGraph.IsCarriedBy.image_eq X.isReadBy.carried).symm X.isReadBy.disjoint
    (fun p hp => (discChart_mem_graph_iff _ B
      (⟨l.pair_lt, fun _ => rfl⟩ : IsLegChart l l.pair σ) p).1 hp)
    he.comp_inl fun x t ht => ?_
  have hnot : e (x, t) ∉ range M.disc :=
    M.notMem_range_disc (hband x t ht ▸ one_le_incl_discBand l.pair_lt σ _)
  refine (M.levelParam_of_notMem _ _ hnot).trans (congrArg X.glue ?_)
  rw [hband x t ht, param, turn_incl_discBand l.pair_lt σ x t]

variable (M) in
/-- Two points of the union, one at the sphere and one at the surface, off the bands, at which the
meridian of the circle of the box crosses the level of any handle split. -/
theorem exists_crossingPoints
    (hbands : ∀ x, ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      M.toModel (ea (x, t)) = discBand l.genus l.pair (!τ) (x, t) ∧
        M.toModel (eb (x, t)) = discBand l.genus l.pair τ (x, t))
    (hea : IsAnnularBand (𝓡 2) ea) (heb : IsAnnularBand (𝓡 2) eb) :
    ∃ x₀ x₁ : (S.disjointUnion (gradingSphere r k)).Punctured,
      x₀.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      x₁.1 ∉ Sum.inl '' (ea '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∪
        eb '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) ∧
      ∀ {a : ℂ}, (∀ t : ℚ, a ≠ t) → ∀ {s : ℤ} {j : Fin l.genus → ℂ}
        {pts : Fin l.points → TangleEnd (UnrolledWeightModule r)}
        {circle : Fin l.genus → UnrolledWeightModule r}
        {B : Boxes (networkColouring l a s j pts circle) (CouponColour (UnrolledWeightModule r))}
        (_ : M.HandleSplit (graph (networkColouring l a s j pts circle) B))
        (phase : ℂ → ℂ) (weight : ℂ), weight ≠ 0 →
        (∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
          SpaceRibbonGraph.valueWithLoops (graph (networkColouring l a s j pts circle) B)
            M.knot.toFramedLink (fun _ => UnrolledWeightModule.kirbyColour r α) =
              phase α * weight) →
        Nonempty (TwistModel (S.disjointUnion (gradingSphere r k)) (Sum.inl ∘ ea) (Sum.inl ∘ eb)
          x₀ x₁ (twistScalar r a s (!τ)) (twistScalar r a s τ) phase) := by
  have hw := M.onTopSheet.width_pos
  have hs : (√2 : ℝ) / 4 ∈ Ioo (1 / 4 : ℝ) (2 / 4) := by
    constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  set u : E2 := !₂[1 - √2 / 4, 0] with hu
  set v : E2 := !₂[1 + √2 / 4, 0] with hv
  have hun : ‖u‖ = 1 - √2 / 4 := by
    rw [hu, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq (show 0 ≤ 1 - √2 / 4 by linarith [hs.2])]
  have hvn : ‖v‖ = 1 + √2 / 4 := by
    rw [hv, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.sqrt_sq (show 0 ≤ 1 + √2 / 4 by linarith [hs.1])]
  obtain ⟨w, -, hwv⟩ :=
    SphereHandle.exists_levelParam_inl (d := M.disc) (x := v)
      (M.toModel.symm.injective.comp (injective_boxDisc M.onTopSheet)) (by
        rw [hvn]; linarith [hs.1])
  have hx₀ : (Sum.inr (SpherePlane.point u) : S.surface.carrier ⊕ UnitSphere 2) ∉
      (S.disjointUnion (gradingSphere r k)).points := fun h => by
    obtain ⟨i, hi⟩ : SpherePlane.point u ∈ (gradingSphere r k).points :=
      (S.mem_range_sumPoint (gradingSphere r k)).1 h
    have h' : gradingCoordinate ((gradingSlots k).get i) = u := by
      have := congrArg (fun q : UnitSphere 2 => SpherePlane.projection
        (q : EuclideanSpace ℝ (Fin 3))) hi
      simp only [gradingSphere, DecoratedSurface.gradingPoint, SpherePlane.point] at this
      exact (SpherePlane.projection_embedding _).symm.trans
        (this.trans (SpherePlane.projection_embedding _))
    have h0 := congrArg (fun q : E2 => q 0) h'
    generalize (gradingSlots k).get i = m at h0
    fin_cases m <;> simp [gradingCoordinate, hu] at h0 <;> linarith [hs.1, hs.2]
  have hx₁ : (Sum.inl (M.disc w) : S.surface.carrier ⊕ UnitSphere 2) ∉
      (S.disjointUnion (gradingSphere r k)).points := fun h =>
    M.disc_notMem_points w ((S.mem_range_sumPoint (gradingSphere r k)).1 h)
  refine ⟨⟨_, hx₀⟩, ⟨_, hx₁⟩, fun ⟨_, _, e⟩ => Sum.inl_ne_inr e, ?_, ?_⟩
  · rintro ⟨y, hy, e⟩
    obtain rfl : y = M.disc w := Sum.inl_injective e
    rcases hy with ⟨q, ⟨-, hq⟩, hqe⟩ | ⟨q, ⟨-, hq⟩, hqe⟩
    · exact M.notMem_range_disc ((hbands q.1 q.2 hq).1 ▸ one_le_incl_discBand l.pair_lt _ _)
        ⟨w, hqe.symm⟩
    · exact M.notMem_range_disc ((hbands q.1 q.2 hq).2 ▸ one_le_incl_discBand l.pair_lt _ _)
        ⟨w, hqe.symm⟩
  intro a ha s j pts circle B X phase weight hweight hvalue
  have haxis : ∀ σ : Bool, SpaceRibbonGraph.IsTwistAxis
      (graph (networkColouring l a s j pts circle) B) (discChart l.genus l.pair σ)
      (twistScalar r a s σ) := fun σ => by
    cases σ
    · exact isTwistAxis_right B ha
    · exact isTwistAxis_left B ha
  refine ⟨{
    triple := X.triple
    connectedSpace := X.connectedSpace
    level := X.height
    param := _
    isSplit := X.isSplit
    link := M.knot
    numComponents_eq := rfl
    tube := boxTube (boxMap (boxMid l k) (boxStep l k))
    glue := X.glue
    core := X.core
    graph := graph (networkColouring l a s j pts circle) B
    hasTubeFramings := SphereHandle.hasTubeFramings_boxKnot _ _
    isSurgeryGluing := X.isSurgeryGluing
    isReadBy := X.isReadBy
    chartA := discChart l.genus l.pair (!τ)
    chartB := discChart l.genus l.pair τ
    radiusA := 1 / 2
    radiusB := 1 / 2
    isTwistAxisA := haxis _
    isTwistAxisB := haxis _
    disjointA := disjoint_knot_discChart _
    disjointB := disjoint_knot_discChart _
    isTwistDiscA := X.isTwistDisc hea fun x t ht => (hbands x t ht).1
    isTwistDiscB := X.isTwistDisc heb fun x t ht => (hbands x t ht).2
    exists_meridian := fun i => ?_
    weight := weight
    weight_ne_zero := hweight
    valueWithLoops_eq := hvalue }⟩
  obtain ⟨γ, hγ, hup, hlow, hoff, he₀, he₁⟩ :=
    exists_boxMeridian (networkColouring l a s j pts circle) B (l := l) hw M.onTopSheet.left_le
      M.onTopSheet.le_right (fun i _ => exists_int_boxMid M.points_eq i) i
  have hK : ∀ z, (γ z : Space) ∉ M.knot.toLink.image := fun z h => (γ z).2 (.inl h)
  have hg : ∀ z, X.glue (toSphereThree (γ z)) ∉ X.triple.graph.image := fun z h => by
    obtain ⟨y, hy, e⟩ := (EmbeddedRibbonGraph.IsCarriedBy.image_eq X.isReadBy.carried).symm.subset h
    exact (γ z).2 (.inr (X.isSurgeryGluing.injOn_comp_toSphereThree
      (fun h' => disjoint_left.1 X.isReadBy.disjoint h' hy) (hK z) e ▸ hy))
  refine ⟨γ, ⟨fun z => ⟨_, hg z⟩, Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z =>
      (X.isSurgeryGluing.isLocalDiffeomorphAt_comp_toSphereThree
        (hK z)).contMDiffAt.continuousAt.comp
          (f := fun z => (γ z : Space)) (by fun_prop)) _⟩, hγ, fun _ => rfl,
    fun z hz => (X.height_iff (hK z)).2.2 (hup z hz), fun z hz =>
      ⟨(X.height_iff (hK z)).1.2 (hlow z hz), ?_⟩,
    ?_, ?_⟩
  · rintro (⟨p, -, e⟩ | ⟨p, -, e⟩) <;>
      exact hoff z l.genus l.pair _ ⟨p, X.isSurgeryGluing.injOn_comp_toSphereThree
        (fun h => disjoint_left.1 (disjoint_knot_discChart (M := M) _) h ⟨p, rfl⟩) (hK z) e⟩
  · show X.glue (toSphereThree (γ 1)) = _
    rw [he₀, SphereHandle.levelParam_inr_point _ _ _ _ _ (by rw [hun]; linarith [hs.1])]
    simp [SphereHandle.slice_apply, hu]
  · show X.glue (toSphereThree (γ (Circle.exp π))) = _
    rw [he₁, hwv _ _ (toSphereThree ∘ boxMap (boxMid l k) (boxStep l k))
      (param l.genus ∘ M.toModel) M.param_disc]
    simp [SphereHandle.slice_apply, hv]

end ModelPlacement

end JohnsonModel

end Canon

end
