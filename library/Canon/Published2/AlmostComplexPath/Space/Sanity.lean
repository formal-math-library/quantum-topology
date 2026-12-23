/-
Tests for the space of paths of almost complex structures.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Structures
import Canon.Published2.AlmostComplexPath.Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the space of paths of almost complex structures

* Every almost complex structure is a constant path, and the nearly symmetric paths are paths.
* The complex structures `x + i y ↦ -e^{-s} y + i e^s x` of the plane form a path.
* The real line has no such path.
* On the plane, a path that jumps from multiplication by `i` to multiplication by `-i` is not
  smooth, so it is not in the space, although all its members are almost complex structures.
-/

namespace Published2.AlmostComplexPath.SpaceTests

open HeegaardFloer Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Example: the constant path at an almost complex structure. -/
theorem const_mem_pathSpace {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {A : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hA : IsAlmostComplexStructure A) : (fun _ => A) ∈ pathSpace 𝓘(ℝ, E) X :=
  Symplectic.GromovCompactness.isAlmostComplexPath_const hA

/-- The complex structures `x + i y ↦ -e^{-s} y + i e^s x` of the plane. -/
noncomputable def stretch : EndomorphismPath 𝓘(ℝ, ℂ) ℂ := fun s _ =>
  -(Real.exp (-s) • Complex.ofRealCLM.comp Complex.imCLM) +
    Real.exp s • (Complex.I • Complex.ofRealCLM).comp Complex.reCLM

/-- Example: the plane is stretched in one direction and squeezed in the other one. -/
theorem stretch_mem_pathSpace : stretch ∈ pathSpace 𝓘(ℝ, ℂ) ℂ := by
  have h (s : ℝ) (x v : ℂ) :
      (stretch s x v : ℂ) = -(Real.exp (-s) • (v.im : ℂ)) + Real.exp s • (Complex.I • (v.re : ℂ)) :=
    rfl
  refine ⟨fun s _ x (v : ℂ) => ?_, ContMDiff.contMDiffOn fun p => ?_⟩
  · refine ((h s x _).trans ?_ : _ = (-v : ℂ))
    rw [h]
    apply Complex.ext <;> simp [← mul_assoc, ← Real.exp_add, -Complex.ofReal_exp]
  · have hx : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ) ∞
        fun a : ℝ × TangentBundle 𝓘(ℝ, ℂ) ℂ => a.2.1 := (Bundle.contMDiff_proj _).comp contMDiff_snd
    have hv : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ).tangent) 𝓘(ℝ, ℂ) ∞
        fun a : ℝ × TangentBundle 𝓘(ℝ, ℂ) ℂ => (a.2.2 : ℂ) :=
      (contMDiff_snd_tangentBundle_modelSpace ℂ 𝓘(ℝ, ℂ)).comp contMDiff_snd
    have key : ContDiff ℝ ∞ fun a : ℝ × ℂ => -(Real.exp (-a.1) • (a.2.im : ℂ)) +
        Real.exp a.1 • (Complex.I • (a.2.re : ℂ)) :=
      ((Real.contDiff_exp.comp contDiff_fst.neg).smul
        ((Complex.ofRealCLM.comp Complex.imCLM).contDiff.comp contDiff_snd)).neg.add
      ((Real.contDiff_exp.comp contDiff_fst).smul
        ((Complex.ofRealCLM.comp Complex.reCLM).contDiff.comp contDiff_snd |>.const_smul Complex.I))
    refine Bundle.contMDiffAt_totalSpace.2 ⟨hx p, ?_⟩
    convert! (key.contMDiff.comp (contMDiff_fst.prodMk_space hv)) p with y
    refine Eq.trans ?_ (h y.1 y.2.1 y.2.2)
    simp
    rfl

/-- Property: the members of a path are almost complex structures, those with `0 ≤ s ≤ 1`. -/
theorem comp_self {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {J : EndomorphismPath I X}
    (hJ : J ∈ pathSpace I X) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : X) :
    (J s x).comp (J s x) = -ContinuousLinearMap.id ℝ (TangentSpace I x) :=
  ContinuousLinearMap.ext (hJ.1 s hs x)

/-- Property: the values of a path on a vector space depend continuously on `0 ≤ s ≤ 1`. -/
theorem continuousOn_apply {J : EndomorphismPath 𝓘(ℝ, E) E} (hJ : J ∈ pathSpace 𝓘(ℝ, E) E)
    (x v : E) : ContinuousOn (fun s => (J s x v : E)) (Icc (0 : ℝ) 1) := by
  let v' : TangentBundle 𝓘(ℝ, E) E := ⟨x, v⟩
  have h := hJ.2.continuousOn.comp (f := fun s : ℝ => (s, v')) (s := Icc 0 1)
    (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, mem_univ _⟩
  exact (contMDiff_snd_tangentBundle_modelSpace (n := 0) E 𝓘(ℝ, E)).continuous.comp_continuousOn h

/-- Non-example: the real line has no path of almost complex structures, since no real number has the
square `-1`. -/
theorem pathSpace_real : pathSpace 𝓘(ℝ, ℝ) ℝ = ∅ := by
  refine eq_empty_of_forall_notMem fun J hJ => ?_
  let A : ℝ →L[ℝ] ℝ := J 0 (0 : ℝ)
  have h : A (A 1) = -1 := hJ.1 0 (left_mem_Icc.2 zero_le_one) (0 : ℝ) (1 : ℝ)
  have h' : A (A 1) = A 1 * A 1 := by
    conv_lhs => rw [← mul_one (A 1), ← smul_eq_mul, A.map_smul, smul_eq_mul]
  nlinarith [mul_self_nonneg (A 1)]

/-- The path of the plane that jumps at the time `1 / 2` from the multiplication by `i` to the
multiplication by `-i`. -/
noncomputable def jump : EndomorphismPath 𝓘(ℝ, ℂ) ℂ := fun s _ =>
  ((if s ≤ 1 / 2 then Complex.I else -Complex.I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

/-- Non-example: the members of the jumping path are almost complex structures, but it is not a path
of almost complex structures, since it is not smooth. -/
theorem jump_notMem_pathSpace :
    (∀ s x, (jump s x).comp (jump s x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x)) ∧
      jump ∉ pathSpace 𝓘(ℝ, ℂ) ℂ := by
  have happly : ∀ s (v : ℂ),
      (jump s (0 : ℂ) v : ℂ) = (if s ≤ 1 / 2 then Complex.I else -Complex.I) * v := fun _ _ => rfl
  refine ⟨fun s x => ContinuousLinearMap.ext fun v : ℂ => ?_, fun h => ?_⟩
  · change (_ : ℂ) * (_ * v) = -v
    rw [← mul_assoc]
    split_ifs <;> simp
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' zero_le_one
      (Complex.continuous_im.comp_continuousOn (continuousOn_apply h 0 1))
      (show (0 : ℝ) ∈ Icc _ _ by simp only [Function.comp_apply, happly]; norm_num)
    simp only [Function.comp_apply, happly] at hs
    split_ifs at hs <;> simp at hs

/-- Property: the paths of nearly symmetric almost complex structures on a symmetric product are
among the paths of almost complex structures. -/
theorem nearlySymmetricPaths_subset {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {d : ℕ} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (V : Set X)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) X)) :
    nearlySymmetricPaths q V g U ⊆ pathSpace 𝓘(ℝ, Fin d → ℂ) X :=
  fun _ hJ => hJ.1.1

end Published2.AlmostComplexPath.SpaceTests
