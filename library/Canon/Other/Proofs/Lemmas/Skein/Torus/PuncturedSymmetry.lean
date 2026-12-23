import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.LinearAutomorphism
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing

/-!
# Symmetries of the punctured torus and the commutator relations

Affine automorphisms of the torus fixing the puncture act on the skein algebra of the punctured
torus. One of order three permutes `x₁`, `x₂`, `x₃` cyclically and a quarter turn exchanges `x₁`
with `x₂` and `x₃` with the other curve of the resolution of `x₁ x₂`. They carry the resolution of
`x₁ x₂` to that of `x₂ x₁` and to the three deformed commutator relations.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set

namespace Canon

namespace SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [T2Space F'] [ChartedSpace H' F'] [IsManifold J ∞ F']
  {o : ManifoldOrientation I F} {o' : ManifoldOrientation J F'} {f : F → F'}
  {R : Type*} [CommRing R] (A : Rˣ)

/-- An embedding of surfaces sends the class of a curve to the class of any curve with the image
points. -/
theorem map_mk_flatLift_of_range_eq (hf : ContMDiff I J ∞ f) (hinj : Function.Injective f)
    (ho : IsOrientationPreserving o o' f) (γ : SimpleClosedCurve I F)
    (δ : SimpleClosedCurve J F') (h : f '' γ.range = δ.range) :
    inducedMap R A hf hinj ho (mk o R A γ.flatLift) = mk o' R A δ.flatLift := by
  rw [inducedMap_mk]
  refine mk_eq_of_isIsotopic o' R A (FramedLink.isIsotopic_of_support_eq ?_)
  rw [FramedLink.support_map]
  show tangentMap _ _ (Prod.map f id : F × openUnitInterval → F' × openUnitInterval) ''
    (⋃ _ : Fin 1, range γ.flatBand) = ⋃ _ : Fin 1, range δ.flatBand
  rw [iUnion_const, iUnion_const, γ.range_flatBand, δ.range_flatBand, ← h, image_image,
    image_image]
  refine image_congr fun x _ => ?_
  simp only [tangentMap, equivTangentBundleProd]
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  rw [mfderiv_prodMap (hf.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
  show (mfderiv I J f x 0, (1 : ℝ)) = ((0 : E'), (1 : ℝ))
  exact Prod.ext (map_zero _) rfl

end SkeinAlgebra

namespace Skein.Torus

variable {a b c d : ℤ}

/-- The affine map of the torus with linear part `!![a, b; c, d]` sending `1` to `z₀`. -/
def affineMap (z₀ : Torus) (a b c d : ℤ) (z : Torus) : Torus := z₀ * linearMap a b c d z

lemma contMDiff_affineMap (z₀ : Torus) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (affineMap z₀ a b c d) :=
  (contMDiff_const.mul (contMDiff_fst.comp contMDiff_linearMap)).prodMk
    (contMDiff_const.mul (contMDiff_snd.comp contMDiff_linearMap))

lemma affineMap_injective (z₀ : Torus) (h : a * d - b * c = 1) :
    Function.Injective (affineMap z₀ a b c d) :=
  (mul_right_injective z₀).comp (linearMap_injective h)

lemma isOrientationPreserving_affineMap (z₀ : Torus) (h : a * d - b * c = 1) :
    IsOrientationPreserving orientation orientation (affineMap z₀ a b c d) := by
  intro z
  obtain ⟨y, rfl⟩ : ∃ y, angleMap 1 y = z := ⟨(Complex.arg z.1, Complex.arg z.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  obtain ⟨w, rfl⟩ : ∃ w, angleMap 1 w = z₀ := ⟨(Complex.arg z₀.1, Complex.arg z₀.2),
    Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg])⟩
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleMap 1) := contMDiff_angleMap 1
  have hL : IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation
      (fun v => w + angleLinear a b c d v) := fun x => by
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ x).toLinearMap
      planeOrientation planeOrientation
    rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun v => w + angleLinear a b c d v) x =
      angleLinear a b c d from (mfderiv_eq_fderiv (𝕜 := ℝ)).trans
        ((fderiv_const_add w).trans (angleLinear a b c d).fderiv)]
    exact (preservesOrientation_self_iff_det_pos _ _).2 (det_angleLinear h ▸ one_pos)
  have hd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun v => w + angleLinear a b c d v :=
    (contDiff_const.add (angleLinear a b c d).contDiff).contMDiff
  have hcomp := isOrientationPreserving_angleMap.comp hL (hA.mdifferentiable (by simp))
    (hd.mdifferentiable (by simp))
  exact PreservesOrientationAt.of_comp_right (f := angleMap 1) (o := planeManifoldOrientation)
    (isOrientationPreserving_angleMap y)
    (by
      rw [show affineMap (angleMap 1 w) a b c d ∘ angleMap 1 =
          angleMap 1 ∘ fun v => w + angleLinear a b c d v from funext fun v => by
        show angleMap 1 w * linearMap a b c d (angleMap 1 v) = angleMap 1 (w + _)
        rw [linearMap_angleMap]
        simp [angleMap, Circle.exp_add]]
      exact hcomp y)
    ((contMDiff_affineMap _).mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))

variable {z₀ : Torus} (h : a * d - b * c = 1) (hfix : affineMap z₀ a b c d puncture = puncture)

/-- An affine automorphism fixing the puncture, as a map of the punctured torus. -/
def puncturedAffine (z : punctured) : punctured :=
  ⟨affineMap z₀ a b c d z, fun e => z.2 (affineMap_injective z₀ h (e.trans hfix.symm))⟩

lemma contMDiff_puncturedAffine :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (puncturedAffine h hfix) :=
  (ContMDiff.subtypeVal_comp_iff punctured _).1
    ((contMDiff_affineMap z₀).comp contMDiff_subtype_val)

lemma puncturedAffine_injective : Function.Injective (puncturedAffine h hfix) := fun _ _ e =>
  Subtype.ext (affineMap_injective z₀ h (congrArg Subtype.val e))

lemma isOrientationPreserving_puncturedAffine :
    IsOrientationPreserving puncturedOrientation puncturedOrientation (puncturedAffine h hfix) :=
  fun z => by
  have hv : ∀ w : punctured, PreservesOrientationAt puncturedOrientation orientation
      (Subtype.val : punctured → Torus) w :=
    fun w => orientation.isOrientationPreserving_comap _ _ _ w
  refine (hv _).of_comp_left ?_ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_puncturedAffine h hfix).mdifferentiableAt (by simp))
  show PreservesOrientationAt puncturedOrientation orientation
    (affineMap z₀ a b c d ∘ Subtype.val) z
  exact PreservesOrientationAt.comp (isOrientationPreserving_affineMap z₀ h (z : Torus)) (hv z)
    ((contMDiff_affineMap z₀).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The endomorphism of the skein algebra of the punctured torus induced by an affine automorphism
fixing the puncture. -/
def puncturedSymmetry :
    SkeinAlgebra puncturedOrientation R A →ₐ[R] SkeinAlgebra puncturedOrientation R A :=
  SkeinAlgebra.inducedMap R A (contMDiff_puncturedAffine h hfix) (puncturedAffine_injective h hfix)
    (isOrientationPreserving_puncturedAffine h hfix)

lemma puncturedSymmetry_mk (γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) (g : ℝ ≃ ℝ)
    (hg : ∀ t, affineMap z₀ a b c d (γ t) = (δ (g t) : Torus)) :
    puncturedSymmetry h hfix A (SkeinAlgebra.mk puncturedOrientation R A γ.flatLift) =
      SkeinAlgebra.mk puncturedOrientation R A δ.flatLift := by
  refine SkeinAlgebra.map_mk_flatLift_of_range_eq A _ _ _ γ δ ?_
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp,
    ← g.surjective.range_comp δ.toFun]
  exact congrArg range (funext fun t => Subtype.ext (hg t))

/-- The curve `z` of slope `(1, -1)` through the base point of `x₃`. -/
def otherResolution : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured :=
  restrictToPunctured (curve (1, Circle.exp π) 1 (-1) isCoprime_one_left)
    (diagonalCurve_ne_puncture (by simp))

lemma coe_otherResolution (t : ℝ) :
    (otherResolution t : Torus) = angleMap 1 (2 * π * t, π - 2 * π * t) := by
  show line (1, Circle.exp π) 1 (-1) t = _
  simp [line, angleMap, sub_eq_add_neg, Circle.exp_add]

lemma coe_x₁ (t : ℝ) : (x₁ t : Torus) = angleMap 1 (2 * π * t, 0) := by
  show line 1 1 0 t = _
  simp [line, angleMap]

lemma coe_x₂ (t : ℝ) : (x₂ t : Torus) = angleMap 1 (0, 2 * π * t) := by
  show line 1 0 1 t = _
  simp [line, angleMap]

lemma coe_x₃ (t : ℝ) : (x₃ t : Torus) = angleMap 1 (2 * π * t, π + 2 * π * t) := by
  show line (1, Circle.exp π) 1 1 t = _
  simp [line, angleMap, Circle.exp_add]

lemma affineMap_angleMap (w v : ℝ × ℝ) : affineMap (angleMap 1 w) a b c d (angleMap 1 v) =
    angleMap 1 (w.1 + (a * v.1 + b * v.2), w.2 + (c * v.1 + d * v.2)) := by
  rw [affineMap, linearMap_angleMap]
  simp [angleMap, angleLinear, Circle.exp_add]

lemma puncture_eq_angleMap : puncture = angleMap 1 ((π, π) : ℝ × ℝ) := by
  simp [puncture, angleMap]

lemma cycle_fixes_puncture :
    affineMap (angleMap 1 ((0, π) : ℝ × ℝ)) 0 (-1) 1 (-1) puncture = puncture := by
  rw [puncture_eq_angleMap, affineMap_angleMap]
  exact angleMap_one_eq_iff.2 ⟨⟨-1, by push_cast; ring⟩, 0, by push_cast; ring⟩

lemma quarterTurn_fixes_puncture :
    affineMap (angleMap 1 (0 : ℝ × ℝ)) 0 (-1) 1 0 puncture = puncture := by
  rw [puncture_eq_angleMap, affineMap_angleMap]
  exact angleMap_one_eq_iff.2 ⟨⟨-1, by push_cast; simp; ring⟩, 0, by push_cast; simp⟩

/-- The symmetry permuting `x₁`, `x₂`, `x₃` cyclically. -/
def cycleSymmetry :
    SkeinAlgebra puncturedOrientation R A →ₐ[R] SkeinAlgebra puncturedOrientation R A :=
  puncturedSymmetry (by norm_num) cycle_fixes_puncture A

/-- The quarter turn exchanging `x₁` and `x₂`. -/
def quarterTurnSymmetry :
    SkeinAlgebra puncturedOrientation R A →ₐ[R] SkeinAlgebra puncturedOrientation R A :=
  puncturedSymmetry (by norm_num) quarterTurn_fixes_puncture A

/-- The skein class of a curve of the punctured torus. -/
abbrev puncturedClass (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    SkeinAlgebra puncturedOrientation R A :=
  SkeinAlgebra.mk puncturedOrientation R A γ.flatLift

lemma cycleSymmetry_x₁ : cycleSymmetry A (puncturedClass A x₁) = puncturedClass A x₂ :=
  puncturedSymmetry_mk _ _ A _ _ (Equiv.addRight (1 / 2)) fun t => by
    rw [coe_x₁, affineMap_angleMap, coe_x₂]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp; ring⟩

lemma cycleSymmetry_x₂ : cycleSymmetry A (puncturedClass A x₂) = puncturedClass A x₃ :=
  puncturedSymmetry_mk _ _ A _ _ (Equiv.neg ℝ) fun t => by
    rw [coe_x₂, affineMap_angleMap, coe_x₃]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩

lemma cycleSymmetry_x₃ : cycleSymmetry A (puncturedClass A x₃) = puncturedClass A x₁ :=
  puncturedSymmetry_mk _ _ A _ _ ((Equiv.neg ℝ).trans (Equiv.addRight (-1 / 2))) fun t => by
    rw [coe_x₃, affineMap_angleMap, coe_x₁]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp; ring⟩, 0, by simp⟩

lemma quarterTurnSymmetry_x₁ : quarterTurnSymmetry A (puncturedClass A x₁) = puncturedClass A x₂ :=
  puncturedSymmetry_mk _ _ A _ _ (Equiv.refl ℝ) fun t => by
    rw [coe_x₁, affineMap_angleMap, coe_x₂]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩

lemma quarterTurnSymmetry_x₂ : quarterTurnSymmetry A (puncturedClass A x₂) = puncturedClass A x₁ :=
  puncturedSymmetry_mk _ _ A _ _ (Equiv.neg ℝ) fun t => by
    rw [coe_x₂, affineMap_angleMap, coe_x₁]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩

lemma quarterTurnSymmetry_x₃ : quarterTurnSymmetry A (puncturedClass A x₃) =
    puncturedClass A otherResolution :=
  puncturedSymmetry_mk _ _ A _ _ ((Equiv.neg ℝ).trans (Equiv.addRight (-1 / 2))) fun t => by
    rw [coe_x₃, affineMap_angleMap, coe_otherResolution]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp; ring⟩, -1, by simp; ring⟩

lemma quarterTurnSymmetry_otherResolution :
    quarterTurnSymmetry A (puncturedClass A otherResolution) = puncturedClass A x₃ :=
  puncturedSymmetry_mk _ _ A _ _ (Equiv.addRight (-1 / 2)) fun t => by
    rw [coe_otherResolution, affineMap_angleMap, coe_x₃]
    exact angleMap_one_eq_iff.2 ⟨⟨0, by simp; ring⟩, 0, by simp; ring⟩

/-- The meridian above the longitude: the smoothings exchange their coefficients. -/
theorem x₂_mul_x₁ :
    puncturedClass A x₂ * puncturedClass A x₁ = (A : R) • puncturedClass A otherResolution +
        (↑A⁻¹ : R) • puncturedClass A x₃ := by
  have h := congrArg (quarterTurnSymmetry A) (x₁_mul_x₂ (R := R) A)
  simp only [map_mul, map_add, map_smul] at h
  rw [quarterTurnSymmetry_x₁, quarterTurnSymmetry_x₂, quarterTurnSymmetry_x₃] at h
  rw [← otherResolution, quarterTurnSymmetry_otherResolution] at h
  exact h

/-- The three deformed commutator relations between the standard curves of the punctured torus. -/
theorem commutator_relations :
    (A : R) • (puncturedClass A x₁ * puncturedClass A x₂) -
        (↑A⁻¹ : R) • (puncturedClass A x₂ * puncturedClass A x₁) =
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • puncturedClass A x₃ ∧
      (A : R) • (puncturedClass A x₂ * puncturedClass A x₃) -
          (↑A⁻¹ : R) • (puncturedClass A x₃ * puncturedClass A x₂) =
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • puncturedClass A x₁ ∧
      (A : R) • (puncturedClass A x₃ * puncturedClass A x₁) -
          (↑A⁻¹ : R) • (puncturedClass A x₁ * puncturedClass A x₃) =
        ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • puncturedClass A x₂ := by
  have h₁ : (A : R) • (puncturedClass A x₁ * puncturedClass A x₂) -
      (↑A⁻¹ : R) • (puncturedClass A x₂ * puncturedClass A x₁) =
      ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2) • puncturedClass A x₃ := by
    rw [x₁_mul_x₂, x₂_mul_x₁, ← otherResolution]
    simp only [smul_add, smul_smul, Units.mul_inv, Units.inv_mul, ← sq, sub_smul]
    abel
  have h₂ := congrArg (cycleSymmetry A) h₁
  simp only [map_mul, map_sub, map_smul, cycleSymmetry_x₁, cycleSymmetry_x₂,
    cycleSymmetry_x₃] at h₂
  have h₃ := congrArg (cycleSymmetry A) h₂
  simp only [map_mul, map_sub, map_smul, cycleSymmetry_x₁, cycleSymmetry_x₂,
    cycleSymmetry_x₃] at h₃
  exact ⟨h₁, h₂, h₃⟩

end Skein.Torus

end Canon
