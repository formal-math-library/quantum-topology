import Canon.Other.Proofs.Lemmas.Skein.Bigon.Charts
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framed points of the bigon in coordinates

A framed point over the punctured bigon is the same as a point of `[0,1] × ℝ × ℝ`, given by strip
coordinates and height, with a vector of `ℝ × ℝ × ℝ`. Both directions of this identification are
smooth, and carry velocities to derivatives.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open SmoothDisc

/-- A point given by the position across the strip, the position along it, and the height. -/
abbrev Spot : Type := ℝ × ℝ × ℝ

/-- The points whose first coordinate is between `0` and `1`. -/
def slab : Set Spot := Prod.fst ⁻¹' Icc (0 : ℝ) 1

lemma mem_slab {p : Spot} : p ∈ slab ↔ p.1 ∈ Icc (0 : ℝ) 1 := Iff.rfl

lemma uniqueMDiffOn_slab : UniqueMDiffOn 𝓘(ℝ, Spot) slab := by
  rw [uniqueMDiffOn_iff_uniqueDiffOn,
    show slab = Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ)) by ext p; simp [slab]]
  exact (uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ

/-- The point of the thickened bigon with given coordinates. -/
def spotPoint (p : Spot) : bigon.punctured × ℝ := (stripPoint p.1 p.2.1, p.2.2)

/-- The coordinates of a point of the thickened bigon. -/
def spotOf (q : bigon.punctured × ℝ) : Spot := ((stripInv q.1).1, (stripInv q.1).2, q.2)

lemma spotOf_mem_slab (q : bigon.punctured × ℝ) : spotOf q ∈ slab := stripInv_mem q.1

lemma spotOf_spotPoint {p : Spot} (hp : p ∈ slab) : spotOf (spotPoint p) = p := by
  simp [spotOf, spotPoint, stripInv_stripPoint hp]

lemma spotPoint_spotOf (q : bigon.punctured × ℝ) : spotPoint (spotOf q) = q :=
  Prod.ext (stripPoint_stripInv q.1) rfl

lemma spotPoint_injOn : InjOn spotPoint slab := fun p hp q hq h => by
  rw [← spotOf_spotPoint hp, h, spotOf_spotPoint hq]

lemma spotOf_injective : Function.Injective spotOf := fun p q h => by
  rw [← spotPoint_spotOf p, h, spotPoint_spotOf]

lemma contMDiffOn_spotPoint :
    ContMDiffOn 𝓘(ℝ, Spot) thickeningModel ∞ spotPoint slab :=
  (contMDiffOn_stripPoint (x := fun p : Spot => p.1) (y := fun p : Spot => p.2.1) contDiff_fst
    (contDiff_fst.comp contDiff_snd) fun _ hp => hp).prodMk
    (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn

/-- The inclusion of the disc in the plane is smooth. -/
lemma contMDiff_discVal :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ SmoothDisc.val := by
  intro z
  refine contMDiffAt_iff_source.2 ?_
  have hz := mem_chartDomain_chartIndex z
  have h₀ : 0 ≤ chartFun (chartIndex z) z.val 0 := chartFun_nonneg hz
  have hw := chartFun_mem hz
  rw [coe_extChartAt hz]
  have hc : ContDiffWithinAt ℝ ∞ (chartInv (chartIndex z)) (range (𝓡∂ 2))
      (chartFun (chartIndex z) z.val) := (contDiffAt_chartInv hw).contDiffWithinAt
  refine contMDiffWithinAt_iff_contDiffWithinAt.2 (hc.congr_of_eventuallyEq ?_ ?_)
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_chartImage _).mem_nhds hw),
      self_mem_nhdsWithin] with u hu hu₀
    rw [range_modelWithCornersEuclideanHalfSpace] at hu₀
    exact chart_symm_val hu hu₀
  · exact chart_symm_val hw h₀

lemma contMDiff_stripInv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ stripInv := by
  intro p
  have hs : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) =>
      ((v 0 / √(1 - v 1 ^ 2) + 1) / 2, v 1 / √(1 - v 1 ^ 2))) (SmoothDisc.val p.1) := by
    have h : ∀ i, ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) => v i) (SmoothDisc.val p.1) :=
      fun i => (contDiff_piLp_apply 2 (i := i)).contDiffAt
    have hpos := sub_pos.2 (sq_val_one_lt p)
    have hr := (contDiffAt_const.sub ((h 1).pow 2)).sqrt hpos.ne'
    have hne : √(1 - SmoothDisc.val p.1 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    exact ((((h 0).div hr hne).add contDiffAt_const).div_const 2).prodMk ((h 1).div hr hne)
  exact hs.contMDiffAt.comp p (contMDiff_discVal.comp contMDiff_subtype_val).contMDiffAt

lemma contMDiff_spotOf : ContMDiff thickeningModel 𝓘(ℝ, Spot) ∞ spotOf := by
  have h₁ : ContMDiff thickeningModel 𝓘(ℝ, ℝ × ℝ) ∞
      (fun q : bigon.punctured × ℝ => stripInv q.1) := contMDiff_stripInv.comp contMDiff_fst
  exact (contDiff_fst.contMDiff.comp h₁).prodMk_space
    ((contDiff_snd.contMDiff.comp h₁).prodMk_space contMDiff_snd)

/-- The differential of the coordinates. -/
def spotDeriv (q : bigon.punctured × ℝ) : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] Spot :=
  mfderiv thickeningModel 𝓘(ℝ, Spot) spotOf q

/-- The differential of the point with given coordinates. -/
def pointDeriv (p : Spot) : Spot →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
  mfderivWithin 𝓘(ℝ, Spot) thickeningModel spotPoint slab p

lemma hasMFDerivWithinAt_spotPoint {p : Spot} (hp : p ∈ slab) :
    HasMFDerivWithinAt 𝓘(ℝ, Spot) thickeningModel spotPoint slab p (pointDeriv p) :=
  ((contMDiffOn_spotPoint p hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt

lemma hasMFDerivAt_spotOf (q : bigon.punctured × ℝ) :
    HasMFDerivAt thickeningModel 𝓘(ℝ, Spot) spotOf q (spotDeriv q) :=
  ((contMDiff_spotOf q).mdifferentiableAt (by simp)).hasMFDerivAt

lemma spotDeriv_pointDeriv {p : Spot} (hp : p ∈ slab) (v : Spot) :
    spotDeriv (spotPoint p) (pointDeriv p v) = v := by
  have h := (hasMFDerivAt_spotOf (spotPoint p)).comp_hasMFDerivWithinAt p
    (hasMFDerivWithinAt_spotPoint hp)
  have h' : HasMFDerivWithinAt 𝓘(ℝ, Spot) 𝓘(ℝ, Spot) id slab p
      (ContinuousLinearMap.id ℝ Spot) := hasMFDerivWithinAt_id slab p
  have e := (uniqueMDiffOn_slab p hp).eq
    (h.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun a ha => (spotOf_spotPoint ha).symm) (spotOf_spotPoint hp).symm) h'
  exact DFunLike.congr_fun e v

lemma spotDeriv_bijective (q : bigon.punctured × ℝ) : Function.Bijective (spotDeriv q) := by
  have hsurj : Function.Surjective (spotDeriv q) := fun v => ⟨pointDeriv (spotOf q) v, by
    have h := spotDeriv_pointDeriv (spotOf_mem_slab q) v
    rwa [spotPoint_spotOf] at h⟩
  refine ⟨?_, hsurj⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (spotDeriv q : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] Spot)) (by simp)).2 hsurj

lemma pointDeriv_spotDeriv (q : bigon.punctured × ℝ) (w : EuclideanSpace ℝ (Fin 2) × ℝ) :
    pointDeriv (spotOf q) (spotDeriv q w) = w := by
  refine (spotDeriv_bijective q).injective ?_
  have h := spotDeriv_pointDeriv (spotOf_mem_slab q) (spotDeriv q w)
  rwa [spotPoint_spotOf] at h

lemma pointDeriv_injective {p : Spot} (hp : p ∈ slab) : Function.Injective (pointDeriv p) :=
  Function.LeftInverse.injective (spotDeriv_pointDeriv hp)

/-- The coordinates of a framed point. -/
def frameCoord (f : FramedPoint bigon.punctured) : Spot × Spot :=
  (spotOf f.proj, spotDeriv f.proj f.2)

/-- The framed point with given coordinates. -/
def frameOf (c : Spot × Spot) : FramedPoint bigon.punctured :=
  ⟨spotPoint c.1, pointDeriv c.1 c.2⟩

lemma frameCoord_mem_slab (f : FramedPoint bigon.punctured) : (frameCoord f).1 ∈ slab :=
  spotOf_mem_slab _

lemma frameCoord_frameOf {c : Spot × Spot} (hc : c.1 ∈ slab) : frameCoord (frameOf c) = c :=
  Prod.ext (spotOf_spotPoint hc) (spotDeriv_pointDeriv hc c.2)

lemma frameOf_frameCoord (f : FramedPoint bigon.punctured) : frameOf (frameCoord f) = f :=
  framedPoint_ext (spotPoint_spotOf f.proj) (pointDeriv_spotDeriv f.proj f.2)

lemma frameCoord_injective : Function.Injective frameCoord := fun f g h => by
  rw [← frameOf_frameCoord f, h, frameOf_frameCoord]

lemma contMDiff_frameCoord :
    ContMDiff thickeningModel.tangent 𝓘(ℝ, Spot × Spot) ∞ frameCoord := by
  have h := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, Spot)) (n := ∞)).comp
    (contMDiff_spotOf.contMDiff_tangentMap (m := ∞) (by simp))
  rw [modelWithCornersSelf_prod]
  exact h

lemma contMDiffOn_frameOf :
    ContMDiffOn 𝓘(ℝ, Spot × Spot) thickeningModel.tangent ∞ frameOf
      {c : Spot × Spot | c.1 ∈ slab} := by
  have h := contMDiffOn_spotPoint.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    uniqueMDiffOn_slab
  have hs := contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, Spot)) (n := ∞)
  rw [modelWithCornersSelf_prod]
  exact (h.comp hs.contMDiffOn fun c hc => hc).congr fun c _ => rfl

/-- A smooth curve of coordinates gives a smooth curve of framed points. -/
lemma contMDiffOn_frameOf_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → Spot × Spot} {s : Set E} (hc : ContDiffOn ℝ ∞ c s)
    (h01 : ∀ t ∈ s, (c t).1 ∈ slab) :
    ContMDiffOn 𝓘(ℝ, E) thickeningModel.tangent ∞ (fun t => frameOf (c t)) s :=
  contMDiffOn_frameOf.comp hc.contMDiffOn h01

/-- A smooth curve of framed points has smooth coordinates. -/
lemma contDiffOn_frameCoord_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : E → FramedPoint bigon.punctured} {s : Set E}
    (hc : ContMDiffOn 𝓘(ℝ, E) thickeningModel.tangent ∞ c s) :
    ContDiffOn ℝ ∞ (fun t => frameCoord (c t)) s :=
  (contMDiff_frameCoord.comp_contMDiffOn hc).contDiffOn

/-- The velocity of a curve given in coordinates. -/
lemma arcVelocity_spotPoint {c : ℝ → Spot} {t : ℝ} {v : Spot} (ht : t ∈ Icc (0 : ℝ) 1)
    (h01 : MapsTo c (Icc 0 1) slab) (hc : HasDerivWithinAt c v (Icc 0 1) t) :
    arcVelocity (fun u => spotPoint (c u)) t = pointDeriv (c t) v := by
  have h := (hasMFDerivWithinAt_spotPoint (h01 ht)).comp t
    hc.hasFDerivWithinAt.hasMFDerivWithinAt h01
  have hu := (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt (E := ℝ)
  show mfderivWithin 𝓘(ℝ) thickeningModel (spotPoint ∘ c) (Icc 0 1) t (1 : ℝ) = _
  rw [h.mfderivWithin hu]
  exact congrArg (pointDeriv (c t)) (one_smul ℝ v)

/-- The coordinates of a velocity. -/
lemma hasDerivWithinAt_spotOf {γ : ℝ → bigon.punctured × ℝ} {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel γ (Icc 0 1) t) :
    HasDerivWithinAt (fun u => spotOf (γ u)) (spotDeriv (γ t) (arcVelocity γ t)) (Icc 0 1) t := by
  have h := (hasMFDerivAt_spotOf (γ t)).comp_hasMFDerivWithinAt t hγ.hasMFDerivWithinAt
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.2 ((hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    h).congr_fderiv
    (ContinuousLinearMap.ext_ring (by
      erw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]; rfl)))

end Canon.Skein.Bigon

end
