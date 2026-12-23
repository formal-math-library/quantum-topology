import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.Shell
import Canon.Other.Proofs.Lemmas.Skein.LensSpanning.TubeLinks
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceOrientation
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The product of the circle and the twice-punctured disc

The product is the open part of the solid torus over the disc. A pair of integers gives a shear
of it along the circle, turning with the angles about the two punctures, and the thickened disc
is carried into it with the height going along the circle.

## Main definitions

* `Canon.Skein.PantsCircle.space`, `Canon.Skein.PantsCircle.orientation`
* `Canon.Skein.PantsCircle.shearMap`, `Canon.Skein.PantsCircle.fibreMap`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module TopologicalSpace

namespace Canon.Skein.PantsCircle

open Skein.TwicePuncturedDisc SolidTorus LensGluing

/-- The points of the solid torus over the twice-punctured disc. -/
def space : Opens (Circle × ℂ) :=
  ⟨{x | Complex.equivRealProdCLM x.2 ∈ twicePuncturedDisc}, twicePuncturedDisc.isOpen.preimage
    (Complex.equivRealProdCLM.continuous.comp continuous_snd)⟩

/-- Membership in the product. -/
lemma mem_space {x : Circle × ℂ} :
    x ∈ space ↔ Complex.equivRealProdCLM x.2 ∈ twicePuncturedDisc :=
  Iff.rfl

/-- The product has no point over a puncture. -/
lemma ne_zero_of_mem {x : Circle × ℂ} (hx : x ∈ space) : x.2 + 2 ≠ 0 ∧ x.2 - 2 ≠ 0 := by
  refine ⟨fun h => hx.2 ?_, fun h => hx.2 ?_⟩
  · simp [eq_neg_of_add_eq_zero_left h, Complex.equivRealProdCLM_apply]
  · simp [sub_eq_zero.mp h, Complex.equivRealProdCLM_apply]

/-- The product is oriented as part of the solid torus. -/
def orientation : ManifoldOrientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) space :=
  SolidTorus.orientation.restrict space

/-- The turn along the circle given by two numbers of turns about the punctures. -/
def twist (e : ℤ × ℤ) (z : ℂ) : Circle := phase (z + 2) ^ e.1 * phase (z - 2) ^ e.2

/-- No turns about either puncture give no turn. -/
lemma twist_zero (z : ℂ) : twist 0 z = 1 := by simp [twist]

/-- Turns add up. -/
lemma twist_add (e f : ℤ × ℤ) (z : ℂ) : twist (e + f) z = twist e z * twist f z := by
  simp only [twist, Prod.fst_add, Prod.snd_add, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- The shear of the solid torus along the circle by a turn. -/
def shear (e : ℤ × ℤ) (x : Circle × ℂ) : Circle × ℂ := (x.1 * twist e x.2, x.2)

/-- Near a nonzero number the direction has a smooth angle. -/
lemma exists_lift_phase {z₀ : ℂ} (hz : z₀ ≠ 0) :
    ∃ L : ℂ → ℝ, ContDiffAt ℝ ∞ L z₀ ∧ ∀ᶠ z in 𝓝 z₀, Circle.exp (L z) = phase z := by
  refine ⟨fun w => Complex.arg ((((phase z₀)⁻¹ : Circle) : ℂ) * w) + Complex.arg z₀, ?_, ?_⟩
  · have hd : (((phase z₀)⁻¹ : Circle) : ℂ) * z₀ = (‖z₀‖ : ℂ) := by
      conv_lhs => arg 2; rw [← phase_mul_norm z₀]
      rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
    have hm : (((phase z₀)⁻¹ : Circle) : ℂ) * z₀ ∈ Complex.slitPlane := by
      rw [hd, Complex.mem_slitPlane_iff]
      exact .inl (by simpa using norm_pos_iff.2 hz)
    have h := Complex.imCLM.contDiff.contDiffAt.comp z₀
      (((Complex.contDiffAt_log hm).restrict_scalars ℝ (n := ∞)).comp z₀
        (contDiffAt_const.mul contDiffAt_id))
    exact ContDiffAt.add (by simpa [Function.comp_def, Complex.log_im] using h) contDiffAt_const
  · filter_upwards [isOpen_ne.mem_nhds hz] with w (hw : w ≠ 0)
    rw [Circle.exp_add]
    show phase _ * phase z₀ = _
    rw [phase_mul _ hw, mul_right_comm, inv_mul_cancel, one_mul]

/-- Near a point off the punctures a turn has a smooth angle. -/
lemma exists_lift_twist (e : ℤ × ℤ) {z₀ : ℂ} (h₁ : z₀ + 2 ≠ 0) (h₂ : z₀ - 2 ≠ 0) :
    ∃ L : ℂ → ℝ, ContDiffAt ℝ ∞ L z₀ ∧ ∀ᶠ z in 𝓝 z₀, Circle.exp (L z) = twist e z := by
  obtain ⟨L₁, hL₁, he₁⟩ := exists_lift_phase h₁
  obtain ⟨L₂, hL₂, he₂⟩ := exists_lift_phase h₂
  have hc₁ : ContDiffAt ℝ ∞ (fun z : ℂ => z + 2) z₀ := contDiffAt_id.add contDiffAt_const
  have hc₂ : ContDiffAt ℝ ∞ (fun z : ℂ => z - 2) z₀ := contDiffAt_id.sub contDiffAt_const
  refine ⟨fun z => (e.1 : ℝ) * L₁ (z + 2) + (e.2 : ℝ) * L₂ (z - 2),
    (contDiffAt_const.mul (hL₁.comp z₀ hc₁)).add (contDiffAt_const.mul (hL₂.comp z₀ hc₂)), ?_⟩
  filter_upwards [hc₁.continuousAt.eventually he₁, hc₂.continuousAt.eventually he₂] with z k₁ k₂
  rw [Circle.exp_add, ← zsmul_eq_mul, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_zsmul, k₁, k₂,
    twist]

/-- In the cover the shear adds a smooth angle near each point over the disc. -/
lemma exists_lift_shear (e : ℤ × ℤ) {x : ℝ × ℂ} (hx : cover x ∈ space) :
    ∃ L : ℂ → ℝ, ContDiffAt ℝ ∞ L x.2 ∧
      shear e ∘ cover =ᶠ[𝓝 x] cover ∘ fun y => (y.1 + L y.2, y.2) := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_mem hx
  obtain ⟨L, hL, he⟩ := exists_lift_twist e h₁ h₂
  refine ⟨L, hL, ?_⟩
  filter_upwards [continuous_snd.continuousAt.eventually he] with y hy
  exact Prod.ext (by simp [shear, cover, Circle.exp_add, hy]) rfl

/-- The shear is smooth over the disc. -/
lemma contMDiffAt_shear (e : ℤ × ℤ) {x : Circle × ℂ} (hx : x ∈ space) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (shear e) x := by
  obtain ⟨h₁, h₂⟩ := ne_zero_of_mem hx
  have hp₁ := ((contMDiff_zpow e.1).contMDiffAt.comp x.2 ((contMDiffAt_phase h₁).comp x.2
    (contDiffAt_id.add contDiffAt_const).contMDiffAt))
  have hp₂ := ((contMDiff_zpow e.2).contMDiffAt.comp x.2 ((contMDiffAt_phase h₂).comp x.2
    (contDiffAt_id.sub contDiffAt_const).contMDiffAt))
  exact (contMDiffAt_fst.mul ((hp₁.mul hp₂).comp x contMDiffAt_snd)).prodMk contMDiffAt_snd

/-- The shear of the product. -/
def shearMap (e : ℤ × ℤ) (x : space) : space := ⟨shear e x, x.2⟩

/-- The shear of the product is smooth. -/
lemma contMDiff_shearMap (e : ℤ × ℤ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (shearMap e) := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
    (((contMDiffAt_shear e x.2).comp x (contMDiff_subtype_val x)).contMDiffWithinAt)

/-- Shears add up. -/
lemma shearMap_shearMap (e f : ℤ × ℤ) (x : space) :
    shearMap e (shearMap f x) = shearMap (e + f) x :=
  Subtype.ext (Prod.ext (by simp [shearMap, shear, twist_add, mul_comm, mul_left_comm]) rfl)

/-- The shear without turns is the identity. -/
lemma shearMap_zero (x : space) : shearMap 0 x = x :=
  Subtype.ext (Prod.ext (by simp [shearMap, shear, twist_zero]) rfl)

/-- The shear is injective. -/
lemma shearMap_injective (e : ℤ × ℤ) : Function.Injective (shearMap e) :=
  Function.LeftInverse.injective (g := shearMap (-e)) fun x => by
    rw [shearMap_shearMap, neg_add_cancel, shearMap_zero]

/-- The shear preserves the orientation of the solid torus over the disc. -/
lemma preservesOrientationAt_shear (e : ℤ × ℤ) {x : Circle × ℂ} (hx : x ∈ space) :
    PreservesOrientationAt SolidTorus.orientation SolidTorus.orientation (shear e) x := by
  obtain ⟨y, rfl⟩ := surjective_cover x
  obtain ⟨L, hL, he⟩ := exists_lift_shear e hx
  set ℓ : ℝ × ℂ → ℝ × ℂ := fun w => (w.1 + L w.2, w.2)
  have hd : HasFDerivAt ℓ ((ContinuousLinearMap.fst ℝ ℝ ℂ + (fderiv ℝ L y.2).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) y :=
    (hasFDerivAt_fst.add ((hL.differentiableAt (by simp)).hasFDerivAt.comp y
      hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  refine PreservesOrientationAt.of_comp_right (f := cover) (x := y) (o := coverManifoldOrientation)
    (preserves_orientation_cover y) ?_ ((contMDiffAt_shear e hx).mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp))
  refine (PreservesOrientationAt.comp (g := cover) (f := ℓ) (o' := coverManifoldOrientation)
    (preserves_orientation_cover _) ?_ (contMDiff_cover.mdifferentiableAt (by simp))
    hd.hasMFDerivAt.mdifferentiableAt).congr he
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ℓ y).toLinearMap
    coverOrientation coverOrientation
  rw [differential, hd.hasMFDerivAt.mfderiv]
  refine (preservesOrientation_self_iff_det_pos _ coverOrientation).2 ?_
  rw [← LinearMap.det_toMatrix coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, coverBasis]
  rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, map_zero, add_zero]
  exact one_pos

/-- The shear preserves the orientation of the product. -/
lemma isOrientationPreserving_shearMap (e : ℤ × ℤ) :
    IsOrientationPreserving orientation orientation (shearMap e) := fun x => by
  have hv := ManifoldOrientation.isOrientationPreserving_restrict SolidTorus.orientation space
  have hsub := (contMDiff_subtype_val (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) (U := space)
    (n := ∞)).mdifferentiable (by simp)
  exact PreservesOrientationAt.of_comp_left (g := Subtype.val) (hv (shearMap e x))
    ((preservesOrientationAt_shear e x.2).comp (hv x)
      ((contMDiffAt_shear e x.2).mdifferentiableAt (by simp)) (hsub x))
    (hsub _) ((contMDiff_shearMap e).mdifferentiableAt (by simp))

/-- The linear coordinates on the cover of a point of space over the disc. -/
def fibreCoord : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℂ :=
  ((2 * π) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
    ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))

/-- The coordinates on the cover. -/
lemma fibreCoord_apply (p : (ℝ × ℝ) × ℝ) :
    fibreCoord p = (2 * π * p.2, Complex.equivRealProdCLM.symm p.1) := rfl

/-- The thickened disc in the product, the height going once along the circle. -/
def fibreMap (x : twicePuncturedDisc × openUnitInterval) : space :=
  ⟨cover (fibreCoord (discToSpace x)), by
    rw [mem_space, show (cover (fibreCoord (discToSpace x))).2 =
      Complex.equivRealProdCLM.symm (x.1 : ℝ × ℝ) from rfl, ContinuousLinearEquiv.apply_symm_apply]
    exact x.1.2⟩

/-- The thickened disc goes smoothly into the product. -/
lemma contMDiff_fibreMap : ContMDiff discModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fibreMap := fun x =>
  (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
    (((contMDiff_cover.comp fibreCoord.contDiff.contMDiff).comp contMDiff_discToSpace
      x).contMDiffWithinAt)

/-- The thickened disc goes injectively into the product. -/
lemma fibreMap_injective : Function.Injective fibreMap := fun x y h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h₁
  refine Prod.ext (Subtype.ext (Complex.equivRealProdCLM.symm.injective h₂)) (Subtype.ext ?_)
  simp only [fibreCoord_apply, discToSpace] at hm
  have h := mul_left_cancel₀ (mul_ne_zero two_ne_zero pi_ne_zero)
    (show 2 * π * (x.2 : ℝ) = 2 * π * (y.2 + m) by linarith)
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h' | h' | h'
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
      linarith [x.2.2.1, y.2.2.2]
    · exact h'
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h'
      linarith [x.2.2.2, y.2.2.1]
  simpa [hm0] using h

/-- The thickened disc goes into the product preserving the orientation. -/
lemma isOrientationPreserving_fibreMap :
    IsOrientationPreserving (thickeningOrientation TwicePuncturedDisc.orientation) orientation
      fibreMap := fun x => by
  have hd := contMDiff_discToSpace.mdifferentiableAt (by simp) (x := x)
  refine PreservesOrientationAt.of_comp_left (g := Subtype.val)
    (o'' := SolidTorus.orientation)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) ?_
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_fibreMap.mdifferentiableAt (by simp))
  refine PreservesOrientationAt.comp (g := cover) (f := fibreCoord ∘ discToSpace)
    (o' := coverManifoldOrientation) (preserves_orientation_cover _) ?_
    (contMDiff_cover.mdifferentiableAt (by simp))
    (fibreCoord.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp x hd)
  show PreservesOrientation (differential discModel 𝓘(ℝ, ℝ × ℂ) (fibreCoord ∘ discToSpace)
    x).toLinearMap ((thickeningOrientation TwicePuncturedDisc.orientation).orient x)
      coverOrientation
  rw [differential_comp fibreCoord.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hd,
    differential_discToSpace, discOrientation_orient, spaceOrientation, differential,
    fibreCoord.hasFDerivAt.hasMFDerivAt.mfderiv]
  refine preservesOrientation_cover_of_det _ ?_
  simp [fibreCoord, Matrix.det_fin_three, pi_pos]

/-- A vertical vector of the thickened disc points along the circle. -/
lemma tangentMap_fibreMap (x : twicePuncturedDisc × openUnitInterval) (c : ℝ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val
        (tangentMap discModel ((𝓡 1).prod 𝓘(ℝ, ℂ)) fibreMap ⟨x, ((0, c) : (ℝ × ℝ) × ℝ)⟩) =
      coverPoint (fibreCoord (discToSpace x)) (2 * π * c, 0) := by
  have hd : MDifferentiable discModel spaceModel discToSpace :=
    contMDiff_discToSpace.mdifferentiable (by simp)
  have hf := fibreCoord.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp)
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (contMDiff_fibreMap.mdifferentiableAt (by simp)),
    show Subtype.val ∘ fibreMap = cover ∘ (fibreCoord ∘ discToSpace) from rfl,
    tangentMap_comp (contMDiff_cover.mdifferentiable (by simp)) (hf.comp hd)]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover)
    (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
  show differential discModel 𝓘(ℝ, ℝ × ℂ) (fibreCoord ∘ discToSpace) x _ = _
  rw [differential_comp (hf _) (hd x), differential_discToSpace, differential,
    fibreCoord.hasFDerivAt.hasMFDerivAt.mfderiv]
  exact (fibreCoord_apply _).trans (by simp)

/-- The shear moves a vector along the circle by the angle of the turn. -/
lemma tangentMap_shear (e : ℤ × ℤ) {y : ℝ × ℂ} (hy : cover y ∈ space) {a : ℝ}
    (ha : Circle.exp a = twist e y.2) (v : ℝ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (shear e) (coverPoint y (v, 0)) =
      coverPoint (y.1 + a, y.2) (v, 0) := by
  obtain ⟨L, hL, he⟩ := exists_lift_shear e hy
  set ℓ : ℝ × ℂ → ℝ × ℂ := fun w => (w.1 + L w.2, w.2)
  have hd : HasFDerivAt ℓ ((ContinuousLinearMap.fst ℝ ℝ ℂ + (fderiv ℝ L y.2).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) y :=
    (hasFDerivAt_fst.add ((hL.differentiableAt (by simp)).hasFDerivAt.comp y
      hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  have hcong : tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (shear e ∘ cover)
      (⟨y, ((v, 0) : ℝ × ℂ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (cover ∘ ℓ) ⟨y, ((v, 0) : ℝ × ℂ)⟩ :=
    Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq (by
      simp only [tangentMap, he.mfderiv_eq]; rfl))
  rw [coverPoint, ← tangentMap_comp_at _ ((contMDiffAt_shear e hy).mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp)), hcong,
    tangentMap_comp_at _ (contMDiff_cover.mdifferentiableAt (by simp))
      hd.hasMFDerivAt.mdifferentiableAt]
  have hℓ : tangentMap 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ℓ ⟨y, ((v, 0) : ℝ × ℂ)⟩ =
      ⟨ℓ y, ((v, 0) : ℝ × ℂ)⟩ := Bundle.TotalSpace.ext rfl (heq_of_eq (by
    show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ℓ y ((v, 0) : ℝ × ℂ) = _
    rw [hd.hasMFDerivAt.mfderiv]
    refine Prod.ext ?_ rfl
    show v + fderiv ℝ L y.2 0 = v
    rw [map_zero, add_zero]))
  rw [hℓ]
  refine coverPoint_congr (x := ℓ y) (y := (y.1 + a, y.2)) (Prod.ext ?_ rfl) (v, 0)
  have := congrArg Prod.fst he.self_of_nhds
  simp [shear, cover, Circle.exp_add, ℓ] at this ⊢
  rw [← this, ha]

/-- A framed point with a vector along the circle, moved by the shear of the product. -/
lemma tangentMap_shearMap (e : ℤ × ℤ) {v : TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ)) space} {y : ℝ × ℂ}
    {r a : ℝ} (hy : cover y ∈ space) (ha : Circle.exp a = twist e y.2)
    (h : tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val v =
      coverPoint y (r, 0)) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val
        (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (shearMap e) v) =
      coverPoint (y.1 + a, y.2) (r, 0) := by
  have hsub : MDifferentiable ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Subtype.val : space → Circle × ℂ) :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)
  rw [← tangentMap_comp_at v (hsub _) ((contMDiff_shearMap e).mdifferentiableAt (by simp)),
    show Subtype.val ∘ shearMap e = shear e ∘ Subtype.val from rfl,
    tangentMap_comp_at v ((contMDiffAt_shear e v.proj.2).mdifferentiableAt (by simp)) (hsub _), h]
  exact tangentMap_shear e hy ha r

end Canon.Skein.PantsCircle

end
