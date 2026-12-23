/-
Tests for the maps of graded skein modules given by a solid torus around a fibre.
-/
import Canon.Skein.SolidTorusInclusion
import Canon.Lemmas.CGP.PlaneChart
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Tests for `Skein.solidTorusInclusion`

* The fibre winds once around the circle and is trivial in the surface, so the degrees `(0, 0)`
  and `(0, 1)` differ.
* The map sends the class of a link to that of its image, the empty link to the empty link, and
  it is the only linear map with these values; for the plane and the identity it is the identity.
* It depends on the embedded disc only up to isotopy.
* An example: a disc in the two-sphere.  Over `ℤ/3` at `A = -1` some knot of degree one has an
  image that is not zero and lies outside degree zero.
-/

namespace Skein.SolidTorusInclusionSanity

open scoped Manifold ContDiff

noncomputable section

/-- The fibre runs once around the circle. -/
theorem fibreLoop_snd (X : Type*) [TopologicalSpace X] (p : X) :
    Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.map ContinuousMap.snd (p, 1) (fibreLoop X p)) =
      Multiplicative.ofAdd 1 := by
  have h : FundamentalGroup.RepresentsLoop (fibreLoop X p)
      (⟨fun θ : Circle => (p, θ), by fun_prop⟩ : C(Circle, X × Circle)) :=
    FundamentalGroup.representsLoop_fromPath _ _ fun _ => rfl
  exact ((Circle.representsLoop_iff _ _).1 (h.map (ContinuousMap.snd : C(X × Circle, Circle)))).trans
    (congrArg Multiplicative.ofAdd Circle.degree_id)

/-- The fibre is trivial in the surface. -/
theorem fibreLoop_fst (X : Type*) [TopologicalSpace X] (p : X) :
    FundamentalGroup.map ContinuousMap.fst (p, (1 : Circle)) (fibreLoop X p) = 1 := by
  have hmap : (Path.refl p) = ((FundamentalGroup.circleLoop
      ⟨fun θ : Circle => (p, θ), by fun_prop⟩).map
        (ContinuousMap.fst : C(X × Circle, X)).continuous) := rfl
  exact congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) hmap.symm

/-- The degree `(0, 1)` is not the degree `(0, 0)`. -/
theorem degree_one_ne_zero (X : Type*) [TopologicalSpace X] (p : X) :
    ModTwoClass.of (fibreLoop X p) ^ (1 : ZMod 2).val ≠
      ModTwoClass.of (fibreLoop X p) ^ (0 : ZMod 2).val := by
  intro h
  rw [ZMod.val_zero, ZMod.val_one, pow_one, pow_zero] at h
  have h1 := congrArg
    (fun v : ModTwoClass (X × Circle) (p, 1) =>
      (v : (_ →* ℤˣ) → ℤˣ) ((zpowersHom ℤˣ (-1)).comp
        ((Circle.fundamentalGroupEquiv 1).toMonoidHom.comp
          (FundamentalGroup.map ContinuousMap.snd (p, 1))))) h
  have h2 : zpowersHom ℤˣ (-1 : ℤˣ) (Multiplicative.ofAdd 1) = 1 := by
    rw [← fibreLoop_snd X p]
    exact h1
  exact absurd h2 (by decide)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [ConnectedSpace F] (oF : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
  (φ : EuclideanSpace ℝ (Fin 2) → F) (hφ : ContMDiff (𝓡 2) I ∞ φ)
  (hinj : Function.Injective φ) (hor : (Manifold.Orientation.euclidean 2).Preserves oF φ)

/-- The orientation of the solid torus, disc first. -/
abbrev solidTorus :
    Manifold.Orientation ((𝓡 2).prod (𝓡 1)) (EuclideanSpace ℝ (Fin 2) × Circle) :=
  (Manifold.Orientation.euclidean 2).prod Surface.circleOrientation

/-- The class of a link goes to the class of its image under `φ × id`. -/
theorem coe_apply_mk (y : ZMod 2)
    (L : FramedLink ((𝓡 2).prod (𝓡 1)) (EuclideanSpace ℝ (Fin 2) × Circle))
    (hL : SkeinModule.mk solidTorus R A L ∈ SkeinModule.gradedPart solidTorus R A (0, 1)
      (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ y.val))
    (L' : FramedLink (I.prod (𝓡 1)) (F × Circle))
    (hL' : (L' : Set (F × Circle)) = Prod.map φ id '' (L : Set _)) :
    (solidTorusInclusion oF R A φ hφ hinj hor y ⟨_, hL⟩ :
        SkeinModule (oF.prod Surface.circleOrientation) R A) =
      SkeinModule.mk _ R A L' :=
  SkeinModule.map_mk_of_coe_eq (hφ.prodMap contMDiff_id) (hinj.prodMap Function.injective_id)
    (hor.prodMap (Manifold.Orientation.Preserves.id _) (hφ.mdifferentiable (by simp))
      mdifferentiable_id) hL'

/-- `i₀` takes the empty link to the empty link. -/
theorem coe_apply_empty
    (h : SkeinModule.mk solidTorus R A ∅ ∈ SkeinModule.gradedPart solidTorus R A (0, 1)
      (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ (0 : ZMod 2).val)) :
    (solidTorusInclusion oF R A φ hφ hinj hor 0 ⟨_, h⟩ :
        SkeinModule (oF.prod Surface.circleOrientation) R A) = SkeinModule.mk _ R A ∅ :=
  coe_apply_mk oF R A φ hφ hinj hor 0 ∅ h ∅ (by simp)

/-- A linear map with these values on links is the inclusion. -/
theorem eq_of_forall_link (y : ZMod 2)
    (f : SkeinModule.gradedPart solidTorus R A (0, 1)
        (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ y.val) →ₗ[R]
      SkeinModule.gradedPart (oF.prod Surface.circleOrientation) R A (φ 0, 1)
        (ModTwoClass.of (fibreLoop F (φ 0)) ^ y.val))
    (hf : ∀ L hL, (f ⟨SkeinModule.mk solidTorus R A L, hL⟩ :
        SkeinModule (oF.prod Surface.circleOrientation) R A) =
      SkeinModule.mk _ R A (L.map (Prod.map φ id))) :
    f = solidTorusInclusion oF R A φ hφ hinj hor y := by
  refine LinearMap.ext fun a => Subtype.ext ?_
  obtain ⟨a, ha⟩ := a
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨L, hL, rfl⟩ := hb
    refine (hf L (Submodule.subset_span ⟨L, hL, rfl⟩)).trans ?_
    exact (SkeinModule.map_mk (hφ.prodMap contMDiff_id) (hinj.prodMap Function.injective_id)
      (hor.prodMap (Manifold.Orientation.Preserves.id _) (hφ.mdifferentiable (by simp))
        mdifferentiable_id) L).symm
  | zero => exact (congrArg Subtype.val f.map_zero).trans (congrArg Subtype.val
      (solidTorusInclusion oF R A φ hφ hinj hor y).map_zero).symm
  | add b c hb hc ihb ihc =>
    exact (congrArg Subtype.val (f.map_add ⟨b, hb⟩ ⟨c, hc⟩)).trans
      ((congrArg₂ (· + ·) ihb ihc).trans (congrArg Subtype.val
        ((solidTorusInclusion oF R A φ hφ hinj hor y).map_add ⟨b, hb⟩ ⟨c, hc⟩)).symm)
  | smul r b hb ih =>
    exact (congrArg Subtype.val (f.map_smul r ⟨b, hb⟩)).trans
      ((congrArg (r • ·) ih).trans (congrArg Subtype.val
        ((solidTorusInclusion oF R A φ hφ hinj hor y).map_smul r ⟨b, hb⟩)).symm)

/-- For the plane and the identity embedding the inclusion is the identity. -/
theorem id_plane [ConnectedSpace (EuclideanSpace ℝ (Fin 2))] (y : ZMod 2)
    (a : SkeinModule.gradedPart solidTorus R A (0, 1)
      (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ y.val)) :
    (solidTorusInclusion (Manifold.Orientation.euclidean 2) R A id contMDiff_id
        Function.injective_id (Manifold.Orientation.Preserves.id _) y a :
      SkeinModule solidTorus R A) = a := by
  show SkeinModule.map solidTorus solidTorus R A (Prod.map id id) a = a
  rw [Prod.map_id, SkeinModule.map_id]
  rfl

/-- Discs joined by a smooth family of orientation-preserving embeddings give one map. -/
theorem eq_of_isotopy (Φ : ℝ → EuclideanSpace ℝ (Fin 2) → F)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) I ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Φ p.1 p.2)
    (hi : ∀ u, Function.Injective (Φ u))
    (ho : ∀ u, (Manifold.Orientation.euclidean 2).Preserves oF (Φ u)) (y : ZMod 2)
    (a : SkeinModule.gradedPart solidTorus R A (0, 1)
      (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ y.val)) :
    (solidTorusInclusion oF R A (Φ 0) (hΦ.comp (contMDiff_const.prodMk contMDiff_id)) (hi 0)
        (ho 0) y a : SkeinModule (oF.prod Surface.circleOrientation) R A) =
      solidTorusInclusion oF R A (Φ 1) (hΦ.comp (contMDiff_const.prodMk contMDiff_id)) (hi 1)
        (ho 1) y a := by
  have hu : ∀ u, ContMDiff (𝓡 2) I ∞ (Φ u) := fun u =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))) (I.prod (𝓡 1)) ∞
      fun p : ℝ × (EuclideanSpace ℝ (Fin 2) × Circle) => Prod.map (Φ p.1) id p.2 :=
    (hΦ.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  exact LinearMap.congr_fun (SkeinModule.map_eq_of_family hG
    (fun u _ => (hi u).prodMap Function.injective_id)
    fun u _ => (ho u).prodMap (Manifold.Orientation.Preserves.id _)
      ((hu u).mdifferentiable (by simp)) mdifferentiable_id) a.1

/-! ### A disc in the two-sphere -/

/-- Space has dimension `2 + 1`, the form the manifold structure of the sphere asks for. -/
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The two-sphere is connected. -/
instance : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)

/-- The stereographic disc is embedded in the sphere. -/
theorem injective_planeChart : Function.Injective (CGP.planeChart 1) := by
  intro v w h
  obtain ⟨h0, h1⟩ := CGP.stereoVector_inj.1 (congrArg Subtype.val h)
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- The inclusion for the sphere. -/
abbrev sphereInclusion (y : ZMod 2) :=
  solidTorusInclusion (Manifold.sphereOrientation 2) (ZMod 3) (-1) (CGP.planeChart 1)
    (CGP.contMDiff_planeChart 1) injective_planeChart (CGP.preserves_planeChart one_ne_zero) y

/-- Some knot of the solid torus has degree one. -/
theorem exists_link_degree_one :
    ∃ L : FramedLink ((𝓡 2).prod (𝓡 1)) (EuclideanSpace ℝ (Fin 2) × Circle),
      L.modTwoClass (0, 1) =
        ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ (1 : ZMod 2).val := by
  have h := FramedLink.exists_band_modTwoClass_eq (I := (𝓡 2).prod (𝓡 1))
    (by simp) ((0 : EuclideanSpace ℝ (Fin 2)), (1 : Circle))
    (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ (1 : ZMod 2).val)
  obtain ⟨b, hb, hv⟩ := h
  exact ⟨⟨bandSet b, 1, b, hb, rfl⟩, hv _ rfl⟩

/-- In the sphere times the circle some knot of degree one has a non-zero image, which is outside
degree zero. -/
theorem exists_sphere_image :
    ∃ a, sphereInclusion 1 a ≠ 0 ∧
      (sphereInclusion 1 a :
          SkeinModule ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) (ZMod 3)
            (-1)) ∉
        SkeinModule.gradedPart _ _ _ (CGP.planeChart 1 0, 1)
          (ModTwoClass.of (fibreLoop _ (CGP.planeChart 1 0)) ^ (0 : ZMod 2).val) := by
  refine Exists.elim exists_link_degree_one fun L hv => ?_
  have hmem : SkeinModule.mk solidTorus (ZMod 3) (-1) L ∈ SkeinModule.gradedPart solidTorus _ _
      (0, 1) (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ (1 : ZMod 2).val) :=
    hv ▸ SkeinModule.mk_mem_gradedPart solidTorus (ZMod 3) (-1) _ L
  let oS := (Manifold.sphereOrientation 2).prod Surface.circleOrientation
  let j := Prod.map (CGP.planeChart 1) (id : Circle → Circle)
  let L' : FramedLink ((𝓡 2).prod (𝓡 1))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := L.map j
  let a₀ : SkeinModule.gradedPart solidTorus (ZMod 3) (-1) (0, 1)
      (ModTwoClass.of (fibreLoop (EuclideanSpace ℝ (Fin 2)) 0) ^ (1 : ZMod 2).val) := ⟨_, hmem⟩
  have hval : ((sphereInclusion 1 a₀ : _) : SkeinModule oS (ZMod 3) (-1)) =
      SkeinModule.mk oS (ZMod 3) (-1) L' :=
    SkeinModule.map_mk ((CGP.contMDiff_planeChart 1).prodMap contMDiff_id)
      (injective_planeChart.prodMap Function.injective_id)
      ((CGP.preserves_planeChart one_ne_zero).prodMap (Manifold.Orientation.Preserves.id _)
        ((CGP.contMDiff_planeChart 1).mdifferentiable (by simp)) mdifferentiable_id) L
  have hne : ((sphereInclusion 1 a₀ : _) : SkeinModule oS (ZMod 3) (-1)) ≠ 0 := by
    rw [hval]
    obtain ⟨T, hT⟩ := FramedLink.exists_linearMap_characterValue
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)
      (CGP.planeChart 1 0, (1 : Circle)) 1
    intro h
    have h0 := hT L'
    rw [h, map_zero] at h0
    rcases Int.units_eq_one_or (L'.characterValue (CGP.planeChart 1 0, (1 : Circle)) 1) with e | e <;>
      rw [e] at h0 <;> exact absurd h0 (by decide)
  refine ⟨a₀, fun h => hne (congrArg Subtype.val h), fun h => hne ?_⟩
  exact Submodule.disjoint_def.1 ((SkeinModule.iSupIndep_gradedPart _ _ _ _).pairwiseDisjoint
    (degree_one_ne_zero _ _)) _ (sphereInclusion 1 a₀).2 h

end

end Skein.SolidTorusInclusionSanity
