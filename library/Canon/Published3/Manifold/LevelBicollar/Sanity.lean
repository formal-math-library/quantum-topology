import Canon.Bordism.Empty
import Canon.Export.Invariant.SplittingSurfaceCollar
import Canon.Lemmas.Bordism.StableInvariance.Radial
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Published3.Manifold.LevelBicollar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests of the bicollars of level sets

* The unit sphere is a level of the distance from the centre with the radial bicollar.
* The minimum of a function is not a level with a bicollar, and the whole level has to be covered.
* The bicollar parametrises the level, and for a surface it is a collar of the splitting into the
  halves `g ≤ 0` and `0 ≤ g`.
-/

namespace Published3

namespace LevelBicollarSanity

open Function Metric Set
open scoped Manifold ContDiff

/-- Example. The unit sphere, with its standard orientation, is the level `0` of the function
`‖x‖ - 1`, and its bicollar consists of the spheres about the centre. -/
theorem isLevelBicollar_sphere {n : ℕ} (hn : 0 < n) :
    IsLevelBicollar (Manifold.sphereOrientation n) (.euclidean (n + 1)) (fun x => ‖x‖ - 1) 1
      fun q => (1 + q.1) • (q.2 : EuclideanSpace ℝ (Fin (n + 1))) := by
  have hg {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} (hq : q ∈ Ioo (-1) 1 ×ˢ univ) :
      ‖Manifold.radial q‖ - 1 = q.1 := by
    rw [Manifold.norm_radial hq.1.1, add_sub_cancel_left]
  refine ⟨one_pos, ⟨fun q hq => ?_, fun p hp q hq e => ?_, fun x hx => ?_⟩, fun q hq =>
    ⟨Manifold.isLocalDiffeomorphAt_radial hq.1.1, Manifold.preservesAt_radial hn hq.1.1, hg hq⟩⟩
  · show ‖Manifold.radial q‖ - 1 ∈ Ioo (-1) 1
    rw [hg hq]
    exact hq.1
  · have h1 : p.1 = q.1 := (hg hp).symm.trans ((congrArg (‖·‖ - 1) e).trans (hg hq))
    have h2 : 1 + p.1 ≠ 0 := by linarith [hp.1.1]
    exact Prod.ext h1 (Subtype.ext (smul_right_injective _ h2 (e.trans (by rw [h1]))))
  · have h1 : x ≠ 0 := by
      rintro rfl
      simp at hx
    exact ⟨_, mk_mem_prod hx (mem_univ _), Manifold.radial_sub_one_retraction h1⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : Type*}
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S]
  [ChartedSpace G S]

section

variable [IsManifold J 1 S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I 1 X] {oS : Manifold.Orientation J S}
  {o : Manifold.Orientation I X} {g : X → ℝ} {ε : ℝ} {C : ℝ × S → X}

/-- Property. The bicollar parametrises the level at the height `0`. -/
theorem bijOn_zero (h : IsLevelBicollar oS o g ε C) :
    BijOn (fun p => C (0, p)) univ (g ⁻¹' {0}) := by
  obtain ⟨hε, hC, h⟩ := h
  have h0 (p : S) : ((0 : ℝ), p) ∈ Ioo (-ε) ε ×ˢ univ :=
    mk_mem_prod ⟨neg_lt_zero.2 hε, hε⟩ (mem_univ p)
  refine ⟨fun p _ => (h _ (h0 p)).2.2, fun p _ q _ e => ?_, fun x hx => ?_⟩
  · exact congrArg Prod.snd (hC.injOn (h0 p) (h0 q) e)
  · obtain ⟨q, hq, rfl⟩ := hC.surjOn (show g x ∈ Ioo (-ε) ε by
      rw [show g x = 0 from hx]
      exact ⟨neg_lt_zero.2 hε, hε⟩)
    have h1 : q.1 = 0 := (h q hq).2.2.symm.trans hx
    exact ⟨q.2, mem_univ _, congrArg C (Prod.ext h1.symm rfl)⟩

/-- Non-example. A level at which the function takes its minimum has no bicollar. -/
theorem not_isLevelBicollar_of_nonneg (hg : ∀ x, 0 ≤ g x) (h0 : ∃ x, g x = 0) :
    ¬ IsLevelBicollar oS o g ε C := by
  intro h
  obtain ⟨x, hx⟩ := h0
  obtain ⟨p, -, -⟩ := (bijOn_zero h).surjOn hx
  obtain ⟨hε, -, h⟩ := h
  have h1 := (h (-(ε / 2), p) (mk_mem_prod ⟨by linarith, by linarith⟩ (mem_univ p))).2.2
  linarith [hg (C (-(ε / 2), p))]

end

/-- Non-example. The whole level has to be covered: the empty manifold does not parametrise the unit
sphere. -/
theorem not_isLevelBicollar_empty {C} :
    ¬ IsLevelBicollar (BordismB.ClosedOrientedManifold.empty 2).orientation (.euclidean 3)
      (fun x => ‖x‖ - 1) 1 C := by
  intro h
  obtain ⟨p, -⟩ := (bijOn_zero h).surjOn
    (show ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ - 1 = 0 by simp)
  exact isEmptyElim p

/-- An increasing parametrisation of the interval `(-ε, ε)` by the line. -/
theorem exists_height {ε : ℝ} (hε : 0 < ε) : ∃ φ : ℝ → ℝ, StrictMono φ ∧ φ 0 = 0 ∧
    (∀ t, φ t ∈ Ioo (-ε) ε) ∧ ∀ t, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ t ∧
      Manifold3.realLineOrientation.PreservesAt Manifold3.realLineOrientation φ t := by
  have hc : 0 < 2 * ε / Real.pi := by positivity
  have hc' : 2 * ε / Real.pi * (Real.pi / 2) = ε := by field_simp
  have hd (t : ℝ) : HasDerivAt (fun t => 2 * ε / Real.pi * Real.arctan t)
      (2 * ε / Real.pi * (1 / (1 + t ^ 2))) t := (Real.hasDerivAt_arctan t).const_mul _
  have hd0 (t : ℝ) : 0 < 2 * ε / Real.pi * (1 / (1 + t ^ 2)) := by positivity
  refine ⟨fun t => 2 * ε / Real.pi * Real.arctan t, Real.arctan_strictMono.const_mul hc, by simp,
    fun t => ⟨?_, (mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two t) hc).trans_eq hc'⟩,
    fun t => ⟨?_, ?_⟩⟩
  · have h1 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan t) hc
    rwa [mul_neg, hc'] at h1
  · refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (.of_forall fun y => (contDiff_const.mul Real.contDiff_arctan).contDiffAt) (hd t).hasFDerivAt
      ⟨fun a b e => ?_, fun b => ⟨b / (2 * ε / Real.pi * (1 / (1 + t ^ 2))), ?_⟩⟩
    · exact mul_right_cancel₀ (hd0 t).ne' e
    · exact div_mul_cancel₀ b (hd0 t).ne'
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(hd t).hasFDerivAt.fderiv]
    simp [ContinuousLinearMap.det, LinearMap.det_ring]
    positivity

/-- Property. For a closed surface, or any manifold `S` of even dimension, the bicollar becomes a
collar of the splitting into the parts `g ≤ 0` and `0 ≤ g`. -/
theorem exists_isSplittingSurfaceCollar [IsManifold J ∞ S] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] {oS : Manifold.Orientation J S}
    {o : Manifold.Orientation I X} {g : X → ℝ} {ε : ℝ} {C : ℝ × S → X}
    (hS : Even (Module.finrank ℝ F)) (h : IsLevelBicollar oS o g ε C) :
    ∃ C', Export.IsSplittingSurfaceCollar oS o {x | g x ≤ 0} {x | 0 ≤ g x} C' ∧
      ∀ p, C' (p, 0) = C (0, p) := by
  have hz := bijOn_zero h
  obtain ⟨hε, hC, h⟩ := h
  obtain ⟨φ, hφm, hφ0, hφ, hφd⟩ := exists_height hε
  let f : S × ℝ → ℝ × S := Prod.map φ id ∘ Prod.swap
  have hs (q : S × ℝ) : f q ∈ Ioo (-ε) ε ×ˢ univ := mk_mem_prod (hφ _) (mem_univ _)
  have hf (q : S × ℝ) : IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod J) ∞ f q :=
    IsLocalDiffeomorphAt.comp _ _ ((Diffeomorph.prodComm J 𝓘(ℝ, ℝ) S ℝ ∞).isLocalDiffeomorph q)
      (IsLocalDiffeomorphAt.prodMap (hφd q.2).1
        ((Diffeomorph.refl J S ∞).isLocalDiffeomorph q.1))
  have hfo (q : S × ℝ) : (oS.prod Manifold3.realLineOrientation).PreservesAt
      (Manifold3.realLineOrientation.prod oS) f q := by
    have hd := (hφd q.2).1.mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (f := Prod.swap) (g := Prod.map φ id)
      ((hφd q.2).2.prodMap (oS.preservesAt_id q.1) hd mdifferentiableAt_id)
      (Manifold.Orientation.preserves_prod_swap_of_even oS _ (by simpa using hS) q)
      (hd.prodMap mdifferentiableAt_id)
      ((Diffeomorph.prodComm J 𝓘(ℝ, ℝ) S ℝ ∞).mdifferentiable (by simp) q)
  have hf0 : (fun p => (C ∘ f) (p, 0)) = fun p => C (0, p) :=
    funext fun p => congrArg (fun t => C (t, p)) hφ0
  have hg (p : S) (t : ℝ) : g ((C ∘ f) (p, t)) = φ t := (h _ (hs (p, t))).2.2
  refine ⟨C ∘ f, ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (hf q) (h _ (hs q)).1, fun p q e => ?_,
    fun q => Manifold.Orientation.PreservesAt.comp (f := f) (h _ (hs q)).2.1 (hfo q)
      ((h _ (hs q)).1.mdifferentiableAt (by simp)) ((hf q).mdifferentiableAt (by simp)),
    fun p t => ?_, fun p t => ?_, ?_⟩, congrFun hf0⟩
  · have h1 := hC.injOn (hs p) (hs q) e
    exact Prod.ext (congrArg Prod.snd h1) (hφm.injective (congrArg Prod.fst h1))
  · have h1 := hφm.le_iff_le (a := t) (b := 0)
    rw [hφ0, ← hg p t] at h1
    exact h1
  · have h1 := hφm.le_iff_le (a := 0) (b := t)
    rw [hφ0, ← hg p t] at h1
    exact h1
  · rw [hf0, ← image_univ, hz.image_eq]
    ext x
    exact le_antisymm_iff

end LevelBicollarSanity

end Published3
