import Canon.Lemmas.Analysis.InnerProductSpace.RangeProjection
import Canon.TangleGeneral.Higher.Proofs.Cap.Squeeze
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.Lift

/-!
# The projections onto the planes at moving centres

Near a parameter the vertical spaces of a family at its centres are the ranges of the differentials
of a graph, so the orthogonal projections onto them move smoothly.  They commute with pulling
back and do not change when the family is cut down around the centres.

## Main results

* `TangleGeneral.Higher.isSmooth_centreProj_of_mem`, `IsBowlFamily.isSmooth_centreProj`: the
  projections move smoothly.
* `TangleGeneral.Higher.centreProj_spatial`: they commute with pulling back.
* `TangleGeneral.Higher.centreProj_squeeze`: squeezing keeps them.
-/

open Set Filter Metric HigherBord
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {n d l m : ℕ} {K : Fin (d + 1) → ℕ} {σ : PBordSimplex 0 n (d + 1) K l}
  {c : ExtSimplex l → Fin (d + 1) → ℝ}

/-- Every point has a chart over a projection to a Euclidean space. -/
theorem exists_euclideanChart {n d l : ℕ} {K : Fin d → ℕ} (σ : PBordSimplex 0 n d K l)
    {x : Total 0 d l} (hx : x ∈ σ.M) :
    ∃ (q : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) (δ ε : ℝ)
      (g : EuclideanSpace ℝ (Fin n) × (Fin (l + 1) → ℝ) → (Fin 0 → ℝ) × (Fin d → ℝ)),
      IsSheetChart σ.M x q g δ ε := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (verticalSpace σ.M x).subtype
    (verticalSpace σ.M x).ker_subtype
  have e : verticalSpace σ.M x ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq ((σ.finrank_verticalSpace hx).trans
      finrank_euclideanSpace_fin.symm)
  refine ⟨(e : _ →L[ℝ] _).comp P.toContinuousLinearMap, exists_isSheetChart σ hx _ ?_⟩
  convert e.bijective using 1
  funext v
  exact congrArg e (DFunLike.congr_fun hP v)

/-- **The projections at smoothly moving points of a family move smoothly.** -/
theorem isSmooth_centreProj_of_mem (hsmooth : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
    (hmem : ∀ s, ((0 : Fin 0 → ℝ), c s, s) ∈ σ.M) :
    ExtSimplex.IsSmooth (centreProj σ c) := by
  refine ⟨fun y ↦ centreProj σ c (toSimplex y), contDiff_iff_contDiffAt.2 fun y₀ ↦ ?_,
    fun s ↦ congrArg (centreProj σ c) (toSimplex_val s)⟩
  set s₀ := toSimplex y₀
  obtain ⟨q, δ, ε, g, hg⟩ := exists_euclideanChart σ (hmem s₀)
  have hc : ContDiff ℝ ∞ fun y : Fin (l + 1) → ℝ ↦ ((0 : Fin 0 → ℝ), c (toSimplex y)) :=
    contDiff_const.prodMk (contDiff_pi.2 fun i ↦ (contDiff_toSimplex_of_isSmooth (hsmooth i)))
  let b : (Fin (l + 1) → ℝ) → EuclideanSpace ℝ (Fin n) × (Fin (l + 1) → ℝ) :=
    fun y ↦ (q (0, c (toSimplex y)), (toSimplex y).1)
  have hb : ContDiff ℝ ∞ b := (q.contDiff.comp hc).prodMk contDiff_toSimplex
  let A : (Fin (l + 1) → ℝ) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (d + 1)) := fun y ↦
    ((euclidVectorL (d + 1)).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin (d + 1) → ℝ))).comp
      (chartVelocity g (b y))
  have hA : ContDiffAt ℝ ∞ A y₀ := contDiffAt_const.clm_comp
    ((((hg.contDiffOn.fderiv_of_isOpen isOpen_ball (m := ∞) le_rfl).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self hg.pos))).comp y₀ hb.contDiffAt).clm_comp
        contDiffAt_const)
  have hinj : ∀ y, b y ∈ ball (b y₀) ε → Function.Injective (A y) := fun y hy v w hvw ↦ by
    have : chartVelocity g (b y) v = chartVelocity g (b y) w :=
      Prod.ext (Subsingleton.elim _ _) (euclidVectorL_injective _ hvw)
    rw [← hg.proj_velocity hy v, this, hg.proj_velocity hy w]
  have hev : ∀ᶠ y in 𝓝 y₀, b y ∈ ball (b y₀) ε ∧
      centreProj σ c (toSimplex y) = (boxCoords (d + 1)).comp
        ((RangeProjection.proj (A y)).comp (euclidVectorL (d + 1))) := by
    have hd : Continuous fun y ↦ dist ((0 : Fin 0 → ℝ), c (toSimplex y)) ((0 : Fin 0 → ℝ), c s₀) :=
      hc.continuous.dist continuous_const
    filter_upwards [hb.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hg.pos),
      hd.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show dist ((0 : Fin 0 → ℝ), c s₀)
        ((0 : Fin 0 → ℝ), c s₀) < δ by simpa using hg.pos.trans_le hg.le))] with y hy hyd
    have he : ((0 : Fin 0 → ℝ), c (toSimplex y)) = g (b y) :=
      (hg.mem_iff ((0 : Fin 0 → ℝ), c (toSimplex y), toSimplex y) hy hyd).1 (hmem _)
    have hv := hg.verticalSpace_eq_range finrank_euclideanSpace_fin (s := toSimplex y) hy
    rw [← he] at hv
    have hplane : centrePlane σ c (toSimplex y) = (A y).range := by
      rw [centrePlane, hv, ← LinearMap.range_comp]
      rfl
    refine ⟨hy, ?_⟩
    simp only [centreProj, RangeProjection.proj_eq_starProjection (hinj y hy), hplane]
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun _ hy ↦ hy.2)
  exact contDiffAt_const.clm_comp ((hA.clm_comp
    ((RangeProjection.contDiffAt_leftInv (hinj y₀ hev.self_of_nhds.1)).comp y₀ hA)).clm_comp
      contDiffAt_const)

/-- **The projections move smoothly.** -/
theorem IsBowlFamily.isSmooth_centreProj (h : IsBowlFamily σ c) :
    ExtSimplex.IsSmooth (centreProj σ c) :=
  isSmooth_centreProj_of_mem h.smooth h.mem

/-- The projections move continuously. -/
theorem IsBowlFamily.continuous_centreProj (h : IsBowlFamily σ c) :
    Continuous (centreProj σ c) :=
  ExtSimplex.IsSmooth.continuous h.isSmooth_centreProj

/-- The projections only see the vertical spaces at the centres. -/
theorem centreProj_congr {l' : ℕ} {K' : Fin (d + 1) → ℕ} {σ' : PBordSimplex 0 n (d + 1) K' l'}
    {c' : ExtSimplex l' → Fin (d + 1) → ℝ} {s : ExtSimplex l} {s' : ExtSimplex l'}
    (hv : verticalSpace σ'.M ((0 : Fin 0 → ℝ), c' s', s') =
      verticalSpace σ.M ((0 : Fin 0 → ℝ), c s, s)) :
    centreProj σ' c' s' = centreProj σ c s := by
  simp only [centreProj, centrePlane, hv]

/-- **The projections commute with pulling back.** -/
theorem centreProj_spatial (h : IsBowlFamily σ c) (f : Fin (m + 1) → Fin (l + 1))
    (s : ExtSimplex m) :
    centreProj (σ.spatial f) (fun t ↦ c (ExtSimplex.map f t)) s =
      centreProj σ c (ExtSimplex.map f s) :=
  centreProj_congr (σ.verticalSpace_spatial f _ (h.mem (ExtSimplex.map f s)))

section Squeeze

variable {k n : ℕ} {P : Type} [TopologicalSpace P]
  {a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
  {K : Fin (k + (n + 1)) → ℕ}
  (σ : Labels.LabelledSimplex (r := 0) (e := k) (n := n + 1) a K l)
  {c : ExtSimplex l → Fin (k + (n + 1)) → ℝ}
  (h : IsBowlFamily (d := k + n) σ.toPBordSimplex c)
  (R : ExtSimplex l → ℝ) (hR : ExtSimplex.IsSmooth R) (hR' : ∀ s, R s ∈ Ioc (0 : ℝ) 1)

/-- The vertical spaces of the squeezed family are those of the family. -/
theorem verticalSpace_squeeze {x : Total 0 (k + (n + 1)) l} (hx : x ∈ (squeeze σ h R hR hR').M) :
    verticalSpace (squeeze σ h R hR hR').M x = verticalSpace σ.M x :=
  verticalSpace_inter_box σ.M _ hx.2

/-- **Squeezing keeps the projections.** -/
theorem centreProj_squeeze (s : ExtSimplex l) :
    centreProj (d := k + n) (squeeze σ h R hR hR').toPBordSimplex c s =
      centreProj (d := k + n) σ.toPBordSimplex c s := by
  have hv := verticalSpace_squeeze σ h R hR hR' ((isBowlFamily_squeeze σ h R hR hR').mem s)
  exact centreProj_congr (d := k + n) hv

end Squeeze

end TangleGeneral.Higher
