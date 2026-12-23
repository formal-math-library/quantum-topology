import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Components
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The state space of a handlebody as a quotient of the skein algebra of a planar region

The skeins of the thickened planar region that represent the zero vector of the state space of a
handlebody form a two-sided ideal: a product is squeezed into the lower and the upper half of the
handlebody, and such a squeeze extends to a diffeomorphism of space. So the state space is a
quotient algebra of the skein algebra of the region.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein (thickeningOrientation raise lower)
open Skein.Torus (planeManifoldOrientation)

/-- The change `z ↦ c + d z` of the height in space. -/
def heightAffine (c d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, c + d * p 2]

@[simp] lemma heightAffine_zero (c d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    heightAffine c d p 0 = p 0 := rfl

@[simp] lemma heightAffine_one (c d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    heightAffine c d p 1 = p 1 := rfl

@[simp] lemma heightAffine_two (c d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    heightAffine c d p 2 = c + d * p 2 := rfl

lemma contMDiff_heightAffine (c d : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (heightAffine c d) := by
  refine ((contDiff_piLp' 2) fun k => ?_).contMDiff
  fin_cases k <;> simp [heightAffine] <;> fun_prop

lemma heightAffine_leftInverse {c d : ℝ} (hd : d ≠ 0) :
    Function.LeftInverse (heightAffine (-c / d) d⁻¹) (heightAffine c d) := fun p => by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [heightAffine]
  field_simp
  ring

lemma heightAffine_rightInverse {c d : ℝ} (hd : d ≠ 0) :
    Function.RightInverse (heightAffine (-c / d) d⁻¹) (heightAffine c d) := fun p => by
  refine PiLp.ext fun k => ?_
  fin_cases k <;> simp [heightAffine]
  field_simp
  ring

/-- The linear part of a change of height. -/
def heightScale (d : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ + (EuclideanSpace.proj (2 : Fin 3)).smulRight
    ((d - 1) • EuclideanSpace.single (2 : Fin 3) 1)

lemma hasFDerivAt_heightAffine (c d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (heightAffine c d) (heightScale d) p := by
  have he : heightAffine c d =
      fun q => heightScale d q + c • EuclideanSpace.single (2 : Fin 3) 1 := by
    funext q
    refine PiLp.ext fun k => ?_
    fin_cases k <;> simp [heightAffine, heightScale]
    ring
  rw [he]
  exact (heightScale d).hasFDerivAt.add_const _

lemma isOrientationPreserving_heightAffine (c : ℝ) {d : ℝ} (hd : 0 < d) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (heightAffine c d) :=
  fun p => by
  rw [Skein.Closure.differential_eq_fderiv, (hasFDerivAt_heightAffine c d p).fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, heightScale, hd]

variable (g : ℕ)

lemma heightAffine_mem {c d : ℝ} (h0 : 0 ≤ c) (hd : 0 < d) (h1 : c + d ≤ 1)
    (x : standardHandlebodyUnion [g]) : heightAffine c d x ∈ standardHandlebodyUnion [g] := by
  obtain ⟨hp, hz⟩ := mem_union_singleton.1 x.2
  refine mem_union_singleton.2 ⟨by simpa using hp, ?_, ?_⟩
  · have := mul_pos hd hz.1
    simp only [heightAffine_two]
    linarith
  · have := mul_lt_mul_of_pos_left hz.2 hd
    simp only [heightAffine_two]
    linarith

/-- The handlebody squeezed into its upper half. -/
def upperSqueeze (x : standardHandlebodyUnion [g]) : standardHandlebodyUnion [g] :=
  ⟨heightAffine (1 / 2) (1 / 2) x,
    heightAffine_mem g (by norm_num) (by norm_num) (by norm_num) x⟩

/-- The handlebody squeezed into its lower half. -/
def lowerSqueeze (x : standardHandlebodyUnion [g]) : standardHandlebodyUnion [g] :=
  ⟨heightAffine 0 (1 / 2) x, heightAffine_mem g le_rfl (by norm_num) (by norm_num) x⟩

lemma contMDiff_upperSqueeze : ContMDiff (𝓡 3) (𝓡 3) ∞ (upperSqueeze g) := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ (upperSqueeze g) univ x).1
    (((contMDiff_heightAffine _ _).comp contMDiff_subtype_val) x)

lemma contMDiff_lowerSqueeze : ContMDiff (𝓡 3) (𝓡 3) ∞ (lowerSqueeze g) := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ (lowerSqueeze g) univ x).1
    (((contMDiff_heightAffine _ _).comp contMDiff_subtype_val) x)

lemma upperSqueeze_injective : Function.Injective (upperSqueeze g) := fun x y h =>
  Subtype.ext ((heightAffine_leftInverse (by norm_num : (1 / 2 : ℝ) ≠ 0)).injective
    (congrArg Subtype.val h :))

lemma lowerSqueeze_injective : Function.Injective (lowerSqueeze g) := fun x y h =>
  Subtype.ext ((heightAffine_leftInverse (by norm_num : (1 / 2 : ℝ) ≠ 0)).injective
    (congrArg Subtype.val h :))

lemma isOrientationPreserving_upperSqueeze :
    IsOrientationPreserving (standardHandlebodyOrientation [g])
      (standardHandlebodyOrientation [g]) (upperSqueeze g) := fun x =>
  PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation _ _)
    (((isOrientationPreserving_heightAffine _ (by norm_num)).comp
      (isOrientationPreserving_standardHandlebodyOrientation [g])
      ((contMDiff_heightAffine _ _).mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_upperSqueeze g).mdifferentiableAt (by simp))

lemma isOrientationPreserving_lowerSqueeze :
    IsOrientationPreserving (standardHandlebodyOrientation [g])
      (standardHandlebodyOrientation [g]) (lowerSqueeze g) := fun x =>
  PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
    (isOrientationPreserving_standardHandlebodyOrientation _ _)
    (((isOrientationPreserving_heightAffine _ (by norm_num)).comp
      (isOrientationPreserving_standardHandlebodyOrientation [g])
      ((contMDiff_heightAffine _ _).mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) x)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_lowerSqueeze g).mdifferentiableAt (by simp))

lemma disjoint_range_upperSqueeze_lowerSqueeze :
    Disjoint (range (upperSqueeze g)) (range (lowerSqueeze g)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have h := congrArg (fun v : standardHandlebodyUnion [g] => v.1 2) hy
  simp [upperSqueeze, lowerSqueeze] at h
  linarith [(mem_union_singleton.1 x.2).2.1, (mem_union_singleton.1 y.2).2.2]

lemma thickenedRegionMap_comp_raise :
    thickenedRegionMap g ∘ raise = upperSqueeze g ∘ thickenedRegionMap g := by
  funext p
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;>
    simp [thickenedRegionMap, upperSqueeze, heightAffine, raise, Skein.PlaneSpin.domainSpaceMap,
      Skein.PlaneSpin.spaceMap, Skein.PlaneSpin.domainMap]
  ring

lemma thickenedRegionMap_comp_lower :
    thickenedRegionMap g ∘ lower = lowerSqueeze g ∘ thickenedRegionMap g := by
  funext p
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k <;>
    simp [thickenedRegionMap, lowerSqueeze, heightAffine, lower, Skein.PlaneSpin.domainSpaceMap,
      Skein.PlaneSpin.spaceMap, Skein.PlaneSpin.domainMap]
  ring

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein of the handlebody given by a skein of the thickened region. -/
def regionSkein :
    SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A →ₗ[R]
      SkeinModule (standardHandlebodyOrientation [g]) R A :=
  SkeinModule.map R A (contMDiff_thickenedRegionMap g)
    (leftInverse_thickenedRegionInv g).injective (isOrientationPreserving_thickenedRegionMap g)

lemma regionSkein_mk
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval)) :
    regionSkein g R A (SkeinAlgebra.mk _ R A L) =
      SkeinModule.mk _ R A (L.map (contMDiff_thickenedRegionMap g)
        (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv) :=
  SkeinModule.map_mk _ _ _ L

/-- The image of a stack is the union of the squeezed images. -/
lemma map_stack
    (L K : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (planarRegion g × openUnitInterval))
    (h : Disjoint
      ((L.map (contMDiff_thickenedRegionMap g) (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv).map
          (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
          (isOrientationPreserving_upperSqueeze g).injective_mfderiv).image
      ((K.map (contMDiff_thickenedRegionMap g) (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv).map
          (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
          (isOrientationPreserving_lowerSqueeze g).injective_mfderiv).image) :
    (L.stack K).map (contMDiff_thickenedRegionMap g) (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv =
      ((L.map (contMDiff_thickenedRegionMap g) (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv).map
          (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
          (isOrientationPreserving_upperSqueeze g).injective_mfderiv).union
      ((K.map (contMDiff_thickenedRegionMap g) (leftInverse_thickenedRegionInv g).injective
        (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv).map
          (contMDiff_lowerSqueeze g) (lowerSqueeze_injective g)
          (isOrientationPreserving_lowerSqueeze g).injective_mfderiv) h := by
  have hf := contMDiff_thickenedRegionMap g
  have hinj := (leftInverse_thickenedRegionInv g).injective
  have himm := (isOrientationPreserving_thickenedRegionMap g).injective_mfderiv
  rw [FramedLink.stack]
  refine (FramedLink.map_union_eq _ _ _ hf hinj himm ?_).trans
    (FramedLink.union_congr ?_ ?_ _ _)
  · rw [FramedLink.image_map, FramedLink.image_map, FramedLink.image_map, FramedLink.image_map,
      Set.disjoint_image_iff hinj]
    exact Skein.disjoint_range_raise_lower.mono (image_subset_range _ _) (image_subset_range _ _)
  · rw [FramedLink.map_map (hgf := hf.comp Skein.contMDiff_raise)
      (hgfinj := hinj.comp Skein.raise_injective)
      (hgfimm := injective_mfderiv_comp hf Skein.contMDiff_raise himm
        Skein.injective_mfderiv_raise),
      FramedLink.map_map (hgf := (contMDiff_upperSqueeze g).comp hf)
      (hgfinj := (upperSqueeze_injective g).comp hinj)
      (hgfimm := injective_mfderiv_comp (contMDiff_upperSqueeze g) hf
        (isOrientationPreserving_upperSqueeze g).injective_mfderiv himm)]
    exact FramedLink.map_congr L (thickenedRegionMap_comp_raise g)
  · rw [FramedLink.map_map (hgf := hf.comp Skein.contMDiff_lower)
      (hgfinj := hinj.comp Skein.lower_injective)
      (hgfimm := injective_mfderiv_comp hf Skein.contMDiff_lower himm
        Skein.injective_mfderiv_lower),
      FramedLink.map_map (hgf := (contMDiff_lowerSqueeze g).comp hf)
      (hgfinj := (lowerSqueeze_injective g).comp hinj)
      (hgfimm := injective_mfderiv_comp (contMDiff_lowerSqueeze g) hf
        (isOrientationPreserving_lowerSqueeze g).injective_mfderiv himm)]
    exact FramedLink.map_congr K (thickenedRegionMap_comp_lower g)

/-- A product of skeins of the region goes to the union of the squeezed skeins. -/
lemma regionSkein_mul
    (a b : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A) :
    regionSkein g R A (a * b) =
      SkeinModule.union₂ R A (contMDiff_upperSqueeze g) (upperSqueeze_injective g)
        (isOrientationPreserving_upperSqueeze g) (contMDiff_lowerSqueeze g)
        (lowerSqueeze_injective g) (isOrientationPreserving_lowerSqueeze g)
        (disjoint_range_upperSqueeze_lowerSqueeze g) (regionSkein g R A a)
        (regionSkein g R A b) := by
  induction a using SkeinAlgebra.induction_on with
  | h0 => rw [zero_mul, map_zero, map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => rw [add_mul, map_add, map_add, map_add, LinearMap.add_apply, hx, hy]
  | hmk r L =>
  induction b using SkeinAlgebra.induction_on with
  | h0 => rw [mul_zero, map_zero, map_zero]
  | hadd x y hx hy => rw [mul_add, map_add, map_add, map_add, hx, hy]
  | hmk s K =>
  simp only [map_smul, LinearMap.smul_apply, smul_mul_smul_comm, smul_smul,
    SkeinAlgebra.mk_mul_mk, regionSkein_mk, SkeinModule.union₂_mk]
  rw [mul_comm s r]
  exact congrArg _ (congrArg (SkeinModule.mk _ R A) (map_stack g L K _))

/-- The state vector, as a map of the skein algebra of the region. -/
def regionState :
    SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A →ₗ[R]
      bhmvStateSpace R A [g] :=
  (Submodule.mkQ _).comp (regionSkein g R A)

lemma regionState_surjective : Function.Surjective (regionState g R A) :=
  regionVector_surjective g R A

/-- A skein that gives the zero vector does so after multiplication on either side. -/
theorem regionState_mul_eq_zero
    {a b : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A}
    (h : regionState g R A a = 0 ∨ regionState g R A b = 0) :
    regionState g R A (a * b) = 0 := by
  have hz : ∀ x, regionState g R A x = 0 ↔ regionSkein g R A x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) :=
    fun x => Submodule.Quotient.mk_eq_zero _
  rw [hz, regionSkein_mul]
  rcases h with h | h
  · exact union₂_mem_rad R A _ _ _ _ _ _ _ (contMDiff_heightAffine _ _)
      (contMDiff_heightAffine _ _)
      (isOrientationPreserving_heightAffine _ (by norm_num))
      (isOrientationPreserving_heightAffine _ (by norm_num))
      (heightAffine_leftInverse (c := 1 / 2) (d := 1 / 2) (by norm_num))
      (heightAffine_rightInverse (by norm_num)) rfl ((hz a).1 h) _
  · rw [union₂_swap]
    exact union₂_mem_rad R A _ _ _ _ _ _ _ (contMDiff_heightAffine _ _)
      (contMDiff_heightAffine _ _)
      (isOrientationPreserving_heightAffine _ (by norm_num))
      (isOrientationPreserving_heightAffine _ (by norm_num))
      (heightAffine_leftInverse (c := 0) (d := 1 / 2) (by norm_num))
      (heightAffine_rightInverse (by norm_num)) rfl ((hz b).1 h) _

/-- The skeins of the region with vector zero, as a left ideal, which is two-sided. -/
def regionIdeal :
    Ideal (SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A) where
  carrier := {a | regionState g R A a = 0}
  zero_mem' := map_zero _
  add_mem' {x y} hx hy := show regionState g R A (x + y) = 0 by
    rw [map_add, show regionState g R A x = 0 from hx, show regionState g R A y = 0 from hy,
      add_zero]
  smul_mem' _ _ hx := regionState_mul_eq_zero g R A (.inr hx)

lemma mem_regionIdeal
    {a : SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A} :
    a ∈ regionIdeal g R A ↔ regionState g R A a = 0 := Iff.rfl

instance : (regionIdeal g R A).IsTwoSided :=
  ⟨fun {_} _ ha => regionState_mul_eq_zero g R A (.inl ha)⟩

/-- If the quotient algebra of the skein algebra of the region is a finite module, so is the state
space of the handlebody. -/
theorem finite_bhmvStateSpace_singleton_of_quotient
    (h : Module.Finite R
      (SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion g)) R A ⧸
        regionIdeal g R A)) :
    Module.Finite R (bhmvStateSpace R A [g]) := by
  let f := (Submodule.liftQ ((regionIdeal g R A).restrictScalars R) (regionState g R A)
    fun _ ha => ha) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R (regionIdeal g R A)).symm.toLinearMap
  refine Module.Finite.of_surjective f fun v => ?_
  obtain ⟨a, rfl⟩ := regionState_surjective g R A v
  exact ⟨Submodule.Quotient.mk a, rfl⟩

end Canon.BHMVPlanar
