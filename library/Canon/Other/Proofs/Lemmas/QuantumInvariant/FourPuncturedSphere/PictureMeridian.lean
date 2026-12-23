import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.CircleMeridian
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.PictureValues
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Reduction
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction
import Canon.Other.Proofs.Lemmas.Skein.Peripheral.PunctureClass
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush
import Canon.Other.Proofs.TQFT.BHMV.PairingRadical

/-!
# The picture functional kills what the coloured sphere kills

Read through a plane chart of a closed surface with four marked points, the picture functional
vanishes on null skeins, and a loop round any marked point acts in it as the meridian eigenvalue of
colour one: the loops round one marked point differ by framings only, which are trivial as the
functional is generic in the parameter, and one of them is a circle round one puncture, or, at the
point at infinity, round all three. So it vanishes on the meridian ideal of colour one.

## Main results

* `Canon.FourPuncturedSphere.map_eq_zero_pictureFunctional`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.FourPuncturedSphere

open QuantumRep Skein Skein.PlanePicture
open Skein.Closure (sn cn)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {ψ : ℂ → M} {P : Finset M}

namespace IsPlaneChart

variable (hψ : IsPlaneChart ψ P)
include hψ

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- An unmarked point is in the chart. -/
theorem mem_range_of_notMem {x : M} (hx : x ∉ P) : x ∈ range ψ := by
  obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
  rw [hr]
  rintro rfl
  exact hx (Finset.mem_coe.1 (hP ▸ mem_insert _ _))

/-- The inverse of the chart between the punctured surfaces. -/
def puncturedInverse (x : puncturedOpens P) : puncturedOpens points :=
  ⟨Function.invFun ψ x, fun h => x.2 (by
    obtain ⟨p, -, hP⟩ := hψ.exists_infinity
    rw [hP]
    exact mem_insert_of_mem _ ⟨_, h, Function.invFun_eq (hψ.mem_range_of_notMem x.2)⟩)⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- The inverse chart is smooth. -/
theorem contMDiff_puncturedInverse : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ hψ.puncturedInverse :=
  (ContMDiff.subtypeVal_comp_iff (puncturedOpens points) _).1 fun x =>
    (hψ.contMDiffAt_invFun (hψ.mem_range_of_notMem x.2)).comp x (contMDiff_subtype_val x)

omit [IsManifold (𝓡 2) ∞ M] in
/-- The inverse chart is a left inverse. -/
theorem puncturedInverse_puncturedChart (z : puncturedOpens points) :
    hψ.puncturedInverse (hψ.puncturedChart z) = z :=
  Subtype.ext (Function.leftInverse_invFun hψ.isOpenEmbedding.injective (z : ℂ))

omit [IsManifold (𝓡 2) ∞ M] in
/-- The inverse chart is a right inverse. -/
theorem puncturedChart_puncturedInverse (x : puncturedOpens P) :
    hψ.puncturedChart (hψ.puncturedInverse x) = x :=
  Subtype.ext (Function.invFun_eq (hψ.mem_range_of_notMem x.2))

variable {o : ManifoldOrientation (𝓡 2) M}
  (hor : IsOrientationPreserving Manifold.planeOrientation o ψ)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- The chart as an isomorphism of skein algebras. -/
def chartEquiv : SkeinAlgebra (Manifold.planeOrientation.restrict (puncturedOpens points)) R A ≃ₐ[R]
    SkeinAlgebra (o.restrict (puncturedOpens P)) R A :=
  SkeinAlgebra.mapEquiv R A hψ.contMDiff_puncturedChart hψ.contMDiff_puncturedInverse
    (hψ.isOrientationPreserving_puncturedChart hor) hψ.puncturedInverse_puncturedChart
    hψ.puncturedChart_puncturedInverse

/-- The picture functional read on the surface. -/
def pictureReading :
    SkeinAlgebra (o.restrict (puncturedOpens P)) R A →ₗ[R] Matrix (Fin 2) (Fin 2) R :=
  (pictureFunctional A).comp (hψ.chartEquiv hor A).symm.toLinearMap

/-- The reading of the image of a skein is its value. -/
theorem pictureReading_chartMap
    (x : SkeinAlgebra (Manifold.planeOrientation.restrict (puncturedOpens points)) R A) :
    hψ.pictureReading hor A (hψ.chartMap hor A x) = pictureFunctional A x :=
  congrArg (pictureFunctional A) ((hψ.chartEquiv hor A).symm_apply_apply x)

/-- The reading kills null skeins. -/
theorem pictureReading_eq_zero {y : SkeinAlgebra (o.restrict (puncturedOpens P)) R A}
    (hy : y ∈ nullSkeinIdeal (o.restrict (puncturedOpens P)) R A) :
    hψ.pictureReading hor A y = 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  ext i j
  show pictureFunctional A ((hψ.chartEquiv hor A).symm y) i j = 0
  rw [pictureFunctional_apply]
  refine (congrArg _ ?_).trans (map_zero _)
  refine Eq.trans (SkeinModule.unionMap_map (R := R) (A := A) contMDiff_collarPlane
    injective_collarPlane
    isOrientationPreserving_collarPlane (Skein.contMDiff_thicken hψ.contMDiff_puncturedInverse)
    ((Function.LeftInverse.injective hψ.puncturedChart_puncturedInverse).prodMap
      Function.injective_id)
    (Skein.isOrientationPreserving_thicken hψ.contMDiff_puncturedInverse
      ((hψ.isOrientationPreserving_puncturedChart hor).of_inverse hψ.contMDiff_puncturedChart
        hψ.contMDiff_puncturedInverse hψ.puncturedChart_puncturedInverse))
    (closureLink i j) (disjoint_closureLink i j) y) ?_
  exact unionMap_collarPlane_eq_zero hψ.contMDiff_puncturedInverse
    (Function.LeftInverse.injective hψ.puncturedChart_puncturedInverse)
    ((hψ.isOrientationPreserving_puncturedChart hor).of_inverse hψ.contMDiff_puncturedChart
      hψ.contMDiff_puncturedInverse hψ.puncturedChart_puncturedInverse) hy (closureLink i j)
    (closureLink_image_subset i j)

/-- The circle in the surface. -/
def surfaceCircle (γ : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points)) :
    SimpleClosedCurve (𝓡 2) (puncturedOpens P) :=
  γ.map hψ.contMDiff_puncturedChart hψ.injective_puncturedChart
    (hψ.isOrientationPreserving_puncturedChart hor).injective_mfderiv

/-- The class of a circle in the surface is the image of its class. -/
theorem chartMap_mk_flatLift (γ : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points)) :
    hψ.chartMap hor A (SkeinAlgebra.mk _ R A γ.flatLift) =
      SkeinAlgebra.mk _ R A (hψ.surfaceCircle hor γ).flatLift :=
  SkeinAlgebra.map_mk_flatLift R A hψ.contMDiff_puncturedChart hψ.injective_puncturedChart
    (hψ.isOrientationPreserving_puncturedChart hor) γ _ fun _ => rfl

/-- A circle round one or three punctures acts on the surface as a scalar. -/
theorem pictureReading_mul_circle_mul {c ρ : ℝ}
    {γ : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points)}
    (hγ : ∀ t, pushOff (γ t : ℂ) = ⟨c + ρ * cn t, ρ * sn t⟩)
    (hcase : (c ∈ strandAbscissae ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (c = 0 ∧ ρ = 3 / 2))
    (a b : SkeinAlgebra (o.restrict (puncturedOpens P)) R A) :
    hψ.pictureReading hor A
        (a * SkeinAlgebra.mk _ R A (hψ.surfaceCircle hor γ).flatLift * b) =
      meridianEigenvalue A 1 • hψ.pictureReading hor A (a * b) := by
  rw [← hψ.chartMap_mk_flatLift hor A γ]
  show pictureFunctional A ((hψ.chartEquiv hor A).symm
    (a * hψ.chartEquiv hor A (SkeinAlgebra.mk _ R A γ.flatLift) * b)) =
      meridianEigenvalue A 1 • pictureFunctional A ((hψ.chartEquiv hor A).symm (a * b))
  rw [map_mul (hψ.chartEquiv hor A).symm, map_mul (hψ.chartEquiv hor A).symm,
    map_mul (hψ.chartEquiv hor A).symm, AlgEquiv.symm_apply_apply]
  exact pictureFunctional_mul_circle_mul hγ hcase _ _

end IsPlaneChart

omit [IsManifold (𝓡 2) ∞ M] in
/-- A loop which bounds the disc of a plane map with one marked point, at its centre. -/
theorem isPeripheralAt_of_disc_map {F : ℂ → M} (hF : Continuous F) (hFinj : Function.Injective F)
    {v : M} (hv : v ∈ P) (h0 : F 0 = v) (hone : ∀ z, ‖z‖ ≤ 1 → F z ∈ P → z = 0)
    {δ : SimpleClosedCurve (𝓡 2) (puncturedOpens P)}
    (hδ : ∀ t, (δ t : M) = F (SimpleClosedCurve.unitCircle t)) : δ.IsPeripheralAt v := by
  refine ⟨fun z => F z, ((hF.comp continuous_subtype_val).isClosedEmbedding
    (hFinj.comp Subtype.val_injective)).isEmbedding, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨z, _⟩, hz : ‖z‖ = 1, rfl⟩
      refine ⟨δ (Complex.arg z / (2 * Real.pi)), mem_range_self _, ?_⟩
      rw [hδ]
      refine congrArg F ?_
      show Complex.exp (2 * Real.pi * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = z
      rw [show (2 * Real.pi * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        (Complex.arg z : ℂ) * Complex.I by push_cast; field_simp]
      simpa [hz] using Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨⟨SimpleClosedCurve.unitCircle t, ?_⟩, SimpleClosedCurve.norm_unitCircle t,
        (hδ t).symm⟩
      simp [Metric.mem_closedBall, SimpleClosedCurve.norm_unitCircle]
  · ext y
    constructor
    · rintro ⟨⟨⟨z, hz⟩, rfl⟩, hy⟩
      have hz0 := hone z (by simpa using hz) (Finset.mem_coe.1 (not_not.1 hy))
      show F z = v
      rw [hz0, h0]
    · rintro rfl
      exact ⟨⟨⟨0, by simp⟩, h0⟩, fun h => h (Finset.mem_coe.2 hv)⟩

variable (hψ : IsPlaneChart ψ P)
include hψ

omit [T2Space M] [IsManifold (𝓡 2) ∞ M] in
/-- Towards infinity the chart tends to the point it misses. -/
theorem tendsto_cocompact_of_range_eq [CompactSpace M] {p : M} (hp : range ψ = {p}ᶜ) :
    Tendsto ψ (cocompact ℂ) (𝓝 p) := by
  refine (nhds_basis_opens p).tendsto_right_iff.2 fun V hV => ?_
  have hK : IsCompact (ψ ⁻¹' Vᶜ) := by
    rw [hψ.isOpenEmbedding.isEmbedding.isInducing.isCompact_iff, image_preimage_eq_inter_range, hp,
      inter_eq_left.2 (compl_subset_compl.2 (singleton_subset_iff.2 hV.1))]
    exact hV.2.isClosed_compl.isCompact
  exact mem_of_superset hK.compl_mem_cocompact fun z hz => not_not.1 hz

variable {o : ManifoldOrientation (𝓡 2) M}
  (hor : IsOrientationPreserving Manifold.planeOrientation o ψ)
include hor

/-- Every marked point has a round circle as a loop round it. -/
theorem exists_circle_isPeripheralAt [CompactSpace M] {v : M} (hv : v ∈ P) :
    ∃ (c ρ : ℝ) (γ : SimpleClosedCurve 𝓘(ℝ, ℂ) (puncturedOpens points)),
      (∀ t, pushOff (γ t : ℂ) = ⟨c + ρ * cn t, ρ * sn t⟩) ∧
      ((c ∈ strandAbscissae ∧ ρ ∈ Ioo (0 : ℝ) 1) ∨ (c = 0 ∧ ρ = 3 / 2)) ∧
      (hψ.surfaceCircle hor γ).IsPeripheralAt v := by
  obtain ⟨p, hr, hP⟩ := hψ.exists_infinity
  have hne : ∀ z, ψ z ≠ p := fun z => by
    have h : ψ z ∈ ({p}ᶜ : Set M) := hr ▸ mem_range_self z
    exact h
  have hnormC : ∀ t, ‖SimpleClosedCurve.unitCircle t‖ = 1 := SimpleClosedCurve.norm_unitCircle
  rcases (Set.ext_iff.1 hP v).1 (Finset.mem_coe.2 hv) with rfl | ⟨q, hq, rfl⟩
  · have hbound : ∀ t, ‖SimpleClosedCurve.roundCircle ((0 : ℝ) : ℂ) (3 / 2) (by norm_num) t‖ =
        3 / 2 := fun t => by
      simp [SimpleClosedCurve.roundCircle, hnormC]
    have hfar : ∀ t, ∀ q ∈ points,
        1 / 5 ≤ ‖SimpleClosedCurve.roundCircle ((0 : ℝ) : ℂ) (3 / 2) (by norm_num) t - q‖ :=
      fun t q hq => by
        linarith [norm_sub_norm_le
          (SimpleClosedCurve.roundCircle ((0 : ℝ) : ℂ) (3 / 2) (by norm_num) t) q,
          (points_spacing hq).1, hbound t]
    refine ⟨0, 3 / 2, puncturedCircle ((0 : ℝ) : ℂ) (ρ := 3 / 2) (by norm_num) fun t h => by
      linarith [hfar t _ (Finset.mem_coe.1 h), norm_zero (E := ℂ), congrArg norm (sub_self
        (SimpleClosedCurve.roundCircle ((0 : ℝ) : ℂ) (3 / 2) (by norm_num) t))],
      fun t => ?_, .inr ⟨rfl, rfl⟩, ?_⟩
    · exact (pushOff_eq_self ((hbound t).le.trans (by norm_num)) (hfar t)).trans
        (roundCircle_apply 0 _ t)
    let g : ℂ → ℂ := fun z => ((3 / 2 : ℝ) : ℂ) / starRingEnd ℂ z
    have hg : Tendsto g (𝓝[≠] (0 : ℂ)) (cocompact ℂ) := by
      have h1 : Tendsto (fun z : ℂ => starRingEnd ℂ z / ((3 / 2 : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(((Complex.continuous_conj.div_const _).tendsto' 0 0
          (by simp)).mono_left nhdsWithin_le_nhds), eventually_nhdsWithin_of_forall fun z hz => by
            simpa using hz⟩
      rw [← Metric.cobounded_eq_cocompact]
      exact (Filter.tendsto_inv₀_nhdsNE_zero.comp h1).congr fun z => by simp [g]
    have hcont : Continuous (Function.update (ψ ∘ g) 0 v) := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      rcases eq_or_ne z 0 with rfl | hz
      · exact continuousAt_update_same.2 ((tendsto_cocompact_of_range_eq hψ hr).comp hg)
      · rw [continuousAt_update_of_ne hz]
        exact hψ.isOpenEmbedding.continuous.continuousAt.comp
          (continuousAt_const.div Complex.continuous_conj.continuousAt (by simpa using hz))
    refine isPeripheralAt_of_disc_map hcont (fun x y e => ?_) hv (update_self ..)
      (fun z hz hzP => ?_) fun t => ?_
    · rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy
      · rfl
      · rw [update_self, update_of_ne hy] at e
        exact absurd e.symm (hne _)
      · rw [update_self, update_of_ne hx] at e
        exact absurd e (hne _)
      · rw [update_of_ne hx, update_of_ne hy] at e
        have e' := hψ.isOpenEmbedding.injective e
        simp only [g] at e'
        rw [div_eq_div_iff (by simpa using hx) (by simpa using hy)] at e'
        exact ((starRingEnd ℂ).injective (mul_left_cancel₀ (by norm_num) e')).symm
    · by_contra hz0
      rw [update_of_ne hz0] at hzP
      have hmem : g z ∈ points := by
        rcases (Set.ext_iff.1 hP _).1 (Finset.mem_coe.2 hzP) with h | ⟨q, hq, h⟩
        · exact absurd h (hne _)
        · exact (hψ.isOpenEmbedding.injective h) ▸ hq
      have h1 := (points_spacing hmem).1
      simp only [g, norm_div, Complex.norm_real, Complex.norm_conj] at h1
      rw [div_le_iff₀ (norm_pos_iff.2 hz0)] at h1
      norm_num at h1
      linarith
    · have hu : SimpleClosedCurve.unitCircle t ≠ 0 := norm_ne_zero_iff.1 (by simp [hnormC])
      rw [update_of_ne hu]
      refine congrArg ψ ?_
      show ((0 : ℝ) : ℂ) + ((3 / 2 : ℝ) : ℂ) * SimpleClosedCurve.unitCircle t =
        ((3 / 2 : ℝ) : ℂ) / starRingEnd ℂ (SimpleClosedCurve.unitCircle t)
      rw [← Complex.inv_eq_conj (hnormC t), div_inv_eq_mul]
      simp
  · obtain ⟨c, hc, rfl⟩ : ∃ c : ℝ, c ∈ strandAbscissae ∧ q = (c : ℂ) := by
      simp only [points, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      exacts [⟨-1, by simp [strandAbscissae]⟩, ⟨0, by simp [strandAbscissae]⟩,
        ⟨1, by simp [strandAbscissae]⟩]
    have hq' : (c : ℂ) ∈ points := Finset.mem_coe.1 hq
    have hsep : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ q ∈ points, (c : ℂ) + ((1 / 4 : ℝ) : ℂ) * z = q → z = 0 := by
      intro z hz q hqm e
      rcases eq_or_ne q (c : ℂ) with rfl | hne'
      · simpa using e
      · have h1 := (points_spacing hq').2 q hqm hne'
        rw [← e, add_sub_cancel_left, norm_mul, Complex.norm_real] at h1
        norm_num at h1
        linarith
    have hbound : ∀ t, ‖SimpleClosedCurve.roundCircle (c : ℂ) (1 / 4) (by norm_num) t‖ ≤ 31 / 20 ∧
        ∀ q ∈ points,
          1 / 5 ≤ ‖SimpleClosedCurve.roundCircle (c : ℂ) (1 / 4) (by norm_num) t - q‖ := by
      intro t
      have hR : ‖((1 / 4 : ℝ) : ℂ) * SimpleClosedCurve.unitCircle t‖ = 1 / 4 := by
        simp [hnormC]
      refine ⟨?_, fun q hqm => ?_⟩
      · refine (norm_add_le _ _).trans ?_
        linarith [(points_spacing hq').1]
      · show 1 / 5 ≤ ‖(c : ℂ) + _ - q‖
        rcases eq_or_ne q (c : ℂ) with rfl | hne'
        · rw [add_sub_cancel_left, hR]; norm_num
        · have h1 := (points_spacing hq').2 q hqm hne'
          have h2 := norm_sub_norm_le ((c : ℂ) - q)
            (-(((1 / 4 : ℝ) : ℂ) * SimpleClosedCurve.unitCircle t))
          rw [norm_neg, hR, sub_neg_eq_add, norm_sub_rev] at h2
          rw [show (c : ℂ) + ((1 / 4 : ℝ) : ℂ) * SimpleClosedCurve.unitCircle t - q =
            (c : ℂ) - q + ((1 / 4 : ℝ) : ℂ) * SimpleClosedCurve.unitCircle t by ring]
          linarith
    refine ⟨c, 1 / 4, puncturedCircle (c : ℂ) (ρ := 1 / 4) (by norm_num) fun t h => ?_,
      fun t => ?_, .inl ⟨hc, by norm_num, by norm_num⟩, ?_⟩
    · have := (hbound t).2 _ (Finset.mem_coe.1 h)
      rw [sub_self, norm_zero] at this
      norm_num at this
    · exact (pushOff_eq_self (hbound t).1 (hbound t).2).trans (roundCircle_apply c _ t)
    refine isPeripheralAt_of_disc_map (F := fun z => ψ ((c : ℂ) + ((1 / 4 : ℝ) : ℂ) * z))
      (hψ.isOpenEmbedding.continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id)))
      (fun x y e => mul_left_cancel₀ (by norm_num)
        (add_left_cancel (hψ.isOpenEmbedding.injective e)))
      hv (by simp) (fun z hz hzP => ?_) fun t => rfl
    rcases (Set.ext_iff.1 hP _).1 (Finset.mem_coe.2 hzP) with h | ⟨q, hqm, h⟩
    · exact absurd h (hne _)
    · exact hsep z hz q (Finset.mem_coe.1 hqm) (hψ.isOpenEmbedding.injective h).symm

/-- A loop round a marked point acts in the reading as the meridian eigenvalue of colour one. -/
theorem pictureReading_mul_peripheral_mul [CompactSpace M] (A : ℂˣ) {v : M} (hv : v ∈ P)
    {γ : SimpleClosedCurve (𝓡 2) (puncturedOpens P)} (hγ : γ.IsPeripheralAt v)
    (a b : SkeinAlgebra (o.restrict (puncturedOpens P)) ℂ A) :
    hψ.pictureReading hor A (a * SkeinAlgebra.mk _ ℂ A γ.flatLift * b) =
      meridianEigenvalue A 1 • hψ.pictureReading hor A (a * b) := by
  obtain ⟨c, ρ, γ₀, hf, hcase, hper⟩ := exists_circle_isPeripheralAt hψ hor hv
  set δ := hψ.surfaceCircle hor γ₀
  have hk' := isFramingMultiple_mk_flatLift_of_isPeripheralAt finrank_euclideanSpace_fin
    (o.restrict (puncturedOpens P)) ℤ[T;T⁻¹] (LaurentPolynomial.isUnit_T 1).unit hγ hper
  obtain ⟨k, hk⟩ := hk'
  suffices hk0 : k = 0 by
    have h := (mk_flatLift_eq_zpow_smul finrank_euclideanSpace_fin _ γ δ hk ℂ A).1
    rw [hk0, zpow_zero, Units.val_one, one_smul] at h
    rw [show SkeinAlgebra.mk _ ℂ A γ.flatLift = SkeinAlgebra.mk _ ℂ A δ.flatLift from h]
    exact hψ.pictureReading_mul_circle_mul hor A hf hcase a b
  set B : ℂˣ := Units.mk0 2 two_ne_zero with hBdef
  obtain ⟨h1, h2⟩ := mk_flatLift_eq_zpow_smul finrank_euclideanSpace_fin _ γ δ hk ℂ B
  set x : SkeinAlgebra (o.restrict (puncturedOpens P)) ℂ B :=
    SkeinAlgebra.mk _ ℂ B δ.flatLift with hx
  have h : (((-(B ^ 3)) ^ k : ℂˣ) : ℂ) • x = (((-(B⁻¹ ^ 3)) ^ k : ℂˣ) : ℂ) • x :=
    h1.symm.trans h2
  have hval : hψ.pictureReading hor B x 0 0 = meridianEigenvalue B 1 *
      (-((B : ℂ) ^ 2 + (↑B⁻¹ : ℂ) ^ 2)) ^ 2 := by
    have e := hψ.pictureReading_mul_circle_mul hor B hf hcase 1 1
    rw [one_mul, mul_one, one_mul] at e
    rw [hx, e, Matrix.smul_apply, smul_eq_mul]
    congr 1
    rw [← map_one (hψ.chartMap hor B), hψ.pictureReading_chartMap]
    exact pictureFunctional_one_diag B 0
  have h' := congrArg (fun z => hψ.pictureReading hor B z 0 0) h
  simp only [map_smul, Matrix.smul_apply, smul_eq_mul, hval] at h'
  have h'' := mul_right_cancel₀ (b := meridianEigenvalue B 1 * _) (by
    simp [meridianEigenvalue, hBdef]; norm_num) h'
  simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, hBdef, Units.val_mk0] at h''
  norm_num at h''
  have h8 : (8 : ℝ) ^ k = (1 / 8 : ℝ) ^ k := by
    simpa using congrArg (‖·‖) h''
  have h8' : (8 : ℝ) ^ k = (8 : ℝ) ^ (-k) := by
    rw [h8, zpow_neg, ← inv_zpow, one_div]
  have := zpow_right_injective₀ (by norm_num) (by norm_num) h8'
  omega

/-- **The picture functional vanishes on what the coloured sphere kills in colour one.** -/
theorem map_eq_zero_pictureFunctional [CompactSpace M] (A : ℂˣ)
    (x : SkeinAlgebra (Manifold.planeOrientation.restrict (puncturedOpens points)) ℂ A)
    (hx : Ideal.Quotient.mk (nullSkeinIdeal (o.restrict (puncturedOpens P)) ℂ A)
      (hψ.chartMap hor A x) ∈ meridianIdeal o ℂ A (fun _ : ↥(P : Set M) => 1)) :
    pictureFunctional A x = 0 := by
  set N := nullSkeinIdeal (o.restrict (puncturedOpens P)) ℂ A
  let J₀ : Set (SkeinAlgebra (o.restrict (puncturedOpens P)) ℂ A) :=
    {y | ∀ a b, hψ.pictureReading hor A (a * y * b) = 0}
  have hN : ∀ y ∈ N, y ∈ J₀ := fun y hy a b =>
    hψ.pictureReading_eq_zero hor A (N.mul_mem_right b (N.mul_mem_left a hy))
  let J : TwoSidedIdeal (OperatorAlgebra (o.restrict (puncturedOpens P)) ℂ A) :=
    TwoSidedIdeal.mk' (Ideal.Quotient.mk N '' J₀) ⟨0, hN 0 N.zero_mem, map_zero _⟩
      (by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨y + z, fun a b => by rw [mul_add, add_mul, map_add, hy, hz, add_zero],
          map_add _ _ _⟩)
      (by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨-y, fun a b => by rw [mul_neg, neg_mul, map_neg, hy, neg_zero], map_neg _ _⟩)
      (by
        rintro w _ ⟨y, hy, rfl⟩
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨w * y, fun a b => by rw [← mul_assoc]; exact hy (a * w) b, map_mul _ _ _⟩)
      (by
        rintro _ w ⟨y, hy, rfl⟩
        obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
        exact ⟨y * w, fun a b => by
          rw [show a * (y * w) * b = a * y * (w * b) by simp only [mul_assoc]]; exact hy _ _,
          map_mul _ _ _⟩)
  have hJ : Ideal.Quotient.mk N (hψ.chartMap hor A x) ∈ J := by
    refine mem_of_mem_meridianIdeal (fun p γ hγ => ?_) hx
    simp only [J]
    refine ⟨SkeinAlgebra.mk _ ℂ A γ.flatLift - algebraMap ℂ _ (meridianEigenvalue A 1),
      fun a b => ?_, by rw [map_sub, Ideal.Quotient.mk_algebraMap, sub_zero]⟩
    rw [mul_sub, sub_mul, map_sub,
      pictureReading_mul_peripheral_mul hψ hor A (Finset.mem_coe.1 p.2) hγ,
      ← Algebra.commutes, ← Algebra.smul_def, smul_mul_assoc, map_smul, sub_self]
  simp only [J] at hJ
  obtain ⟨y, hy, e⟩ := hJ
  rw [sub_zero] at e
  have hd := hN _ (Ideal.Quotient.eq.1 e)
  have h1 : hψ.pictureReading hor A y = 0 := by simpa using hy 1 1
  have h2 : hψ.pictureReading hor A (y - hψ.chartMap hor A x) = 0 := by simpa using hd 1 1
  rwa [map_sub, h1, zero_sub, neg_eq_zero, hψ.pictureReading_chartMap] at h2

end Canon.FourPuncturedSphere

end
