import Canon.KZ.ConnectionEquation
import Canon.KZ.Holonomy
import Canon.Lemmas.KashiwaraVergne.AssCoeffFamily
import Canon.Lemmas.Links3.Analysis.FormalConnection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for horizontal sections of connections with values in a completed graded algebra

The solutions of the library's equation `dF = ω · F` are the horizontal sections. On the line they
are the solutions of an ordinary differential equation, Chen's series of iterated integrals is one,
and the constant series `1` is none. A horizontal section times a constant is one.
-/

namespace Published3.FormalConnectionSanity

open GradedCompletion (IsClosedOneForm IsConnectionSolution component ofHomogeneous)

open KV.Ass

open scoped ContDiff Manifold

section Complex

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- Link. For closed forms `η j` and elements `c j` of degree one the horizontal sections of
`∑ η j c_j` on the whole manifold are the solutions of the library's equation of connection type. -/
theorem isConnectionSolution_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {p : ℕ} {η : Fin p → {η : (x : M) → TangentSpace I x →L[ℝ] ℂ //
      IsClosedOneForm I η}} {c : Fin p → 𝒜 1} {F : M → GradedCompletion 𝒜} :
    IsConnectionSolution I 𝒜 η c F ↔ IsFormalHorizontalOn I (fun x => ∑ j,
      LinearMap.smulRight ((η j).1 x : TangentSpace I x →ₗ[ℝ] ℂ) (ofHomogeneous 𝒜 1 (c j))) F
        Set.univ := by
  have key (φ : A →ₗ[ℂ] ℂ) (d : ℕ) (x : M) (v : TangentSpace I x) :
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • (η j).1 x) v =
        φ (component 𝒜 d ((∑ j, LinearMap.smulRight ((η j).1 x : TangentSpace I x →ₗ[ℝ] ℂ)
          (ofHomogeneous 𝒜 1 (c j))) v * F x)) := by
    simp [Finset.sum_mul, mul_comm]
  constructor
  · intro h x _ φ d
    exact ⟨_, ((h φ d).1 x).hasMFDerivAt.hasMFDerivWithinAt, fun v => (h φ d).2 x ▸ key φ d x v⟩
  · intro h φ d
    have h (x : M) := h x (Set.mem_univ x) φ d
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> obtain ⟨D, hD, hv⟩ := h x
    · exact (hasMFDerivWithinAt_univ.mp hD).mdifferentiableAt
    · exact (hasMFDerivWithinAt_univ.mp hD).mfderiv.trans
        (ContinuousLinearMap.ext fun v => (hv v).trans (key φ d x v).symm)

/-- Property. On the line the equation is the ordinary differential equation `g' = θ · g`. -/
theorem isFormalHorizontalOn_line_iff (θ g : ℝ → GradedCompletion 𝒜) :
    IsFormalHorizontalOn 𝓘(ℝ, ℝ) (fun t => LinearMap.toSpanSingleton ℝ _ (θ t)) g Set.univ ↔
      ∀ t (φ : A →ₗ[ℂ] ℂ) d, HasDerivAt (fun u => φ (component 𝒜 d (g u)))
        (φ (component 𝒜 d (θ t * g t))) t := by
  have key (φ : A →ₗ[ℂ] ℂ) (d : ℕ) (t v : ℝ) :
      φ (component 𝒜 d (v • θ t * g t)) = v • φ (component 𝒜 d (θ t * g t)) := by
    rw [smul_mul_assoc, ← algebraMap_smul ℂ v, map_smul, map_smul, algebraMap_smul]
  constructor
  · intro h t φ d
    obtain ⟨D, hD, h'⟩ := h t (Set.mem_univ t) φ d
    have hD' : HasFDerivAt (fun u => φ (component 𝒜 d (g u))) (show ℝ →L[ℝ] ℂ from D) t :=
      hasMFDerivAt_iff_hasFDerivAt.mp (hasMFDerivWithinAt_univ.mp hD)
    have h1 : (show ℝ →L[ℝ] ℂ from D) 1 = φ (component 𝒜 d (θ t * g t)) :=
      (h' (1 : ℝ)).trans ((key φ d t 1).trans (one_smul ℝ _))
    exact h1 ▸ hD'.hasDerivAt
  · intro h t _ φ d
    exact ⟨ContinuousLinearMap.toSpanSingleton ℝ (φ (component 𝒜 d (θ t * g t))),
      hasMFDerivWithinAt_univ.mpr (hasMFDerivAt_iff_hasFDerivAt.mpr (h t φ d).hasFDerivAt),
      fun v => (key φ d t v).symm⟩

end Complex

/-- Property. A horizontal section times a constant, the constant on the right, is a horizontal
section. -/
theorem isFormalHorizontalOn_mul_const {𝕜 K E H M A : Type*} [NontriviallyNormedField 𝕜]
    [NormedField K] [NormedAlgebra 𝕜 K] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    [Ring A] [Algebra K A] [Module 𝕜 A] [IsScalarTower 𝕜 K A] {𝒜 : ℕ → Submodule K A}
    [SetLike.GradedMonoid 𝒜] {θ : (x : M) → TangentSpace I x →ₗ[𝕜] GradedCompletion 𝒜}
    {g : M → GradedCompletion 𝒜} {s : Set M} (h : IsFormalHorizontalOn I θ g s)
    (c : GradedCompletion 𝒜) : IsFormalHorizontalOn I θ (fun x => g x * c) s := by
  intro x hx φ d
  choose D hD hD' using fun p : ℕ × ℕ =>
    h x hx (φ.comp (LinearMap.mulRight K (component 𝒜 p.2 c))) p.1
  have key (f : GradedCompletion 𝒜) : φ (component 𝒜 d (f * c)) =
      ∑ p ∈ Finset.antidiagonal d,
        φ.comp (LinearMap.mulRight K (component 𝒜 p.2 c)) (component 𝒜 p.1 f) := by
    rw [GradedCompletion.component_mul, map_sum]
    rfl
  refine ⟨∑ p ∈ Finset.antidiagonal d, D p, ?_, fun v => ?_⟩
  · have h1 : (fun y => φ (component 𝒜 d (g y * c))) = ∑ p ∈ Finset.antidiagonal d, fun y =>
        φ.comp (LinearMap.mulRight K (component 𝒜 p.2 c)) (component 𝒜 p.1 (g y)) :=
      funext fun y => by rw [key, Finset.sum_apply]
    exact h1 ▸ HasMFDerivWithinAt.sum fun p _ => hD p
  · rw [← mul_assoc, key]
    exact (sum_apply _ _ v).trans (Finset.sum_congr rfl fun p _ => hD' p v)

variable {X : Type*} [Fintype X]

/-- Property. In finitely many letters the equation on the line is read word by word. -/
theorem isFormalHorizontalOn_line_iff_coeff (θ g : ℝ → KV.Ass ℂ X) :
    IsFormalHorizontalOn 𝓘(ℝ, ℝ) (fun t => LinearMap.toSpanSingleton ℝ (KV.Ass ℂ X) (θ t)) g
        Set.univ ↔
      ∀ t w, HasDerivAt (fun u => coeff w (g u)) (coeff w (θ t * g t)) t := by
  have key (t : ℝ) (w : List X) (v : ℝ) : coeff w (v • θ t * g t) = v • coeff w (θ t * g t) := by
    rw [smul_mul_assoc, ← algebraMap_smul ℂ v, map_smul, algebraMap_smul]
  refine isFormalHorizontalOn_iff_coeff.trans ⟨fun h t w => ?_, fun h t _ w => ?_⟩
  · obtain ⟨D, hD, h'⟩ := h t (Set.mem_univ t) w
    have hD' : HasFDerivAt (fun u => coeff w (g u)) (show ℝ →L[ℝ] ℂ from D) t :=
      hasMFDerivAt_iff_hasFDerivAt.mp (hasMFDerivWithinAt_univ.mp hD)
    have h1 : (show ℝ →L[ℝ] ℂ from D) 1 = coeff w (θ t * g t) :=
      (h' (1 : ℝ)).trans ((key t w 1).trans (one_smul ℝ _))
    exact h1 ▸ hD'.hasDerivAt
  · exact ⟨ContinuousLinearMap.toSpanSingleton ℝ (coeff w (θ t * g t)),
      hasMFDerivWithinAt_univ.mpr (hasMFDerivAt_iff_hasFDerivAt.mpr (h t w).hasFDerivAt),
      fun v => (key t w v).symm⟩

/-- Non-example. The constant series `1` is not a horizontal section of the connection `x dt` on the
line, as its coefficient at the letter `x` would have the derivative `1`. -/
theorem not_isFormalHorizontalOn_one (x : X) :
    ¬ IsFormalHorizontalOn 𝓘(ℝ, ℝ) (fun _ => LinearMap.toSpanSingleton ℝ (KV.Ass ℂ X) (gen x))
      (fun _ => 1) (Set.univ : Set ℝ) := by
  classical
  intro h
  have h1 := ((isFormalHorizontalOn_line_iff_coeff (fun _ => gen x) fun _ => 1).mp h 0 [x]).unique
    (hasDerivAt_const _ _)
  rw [mul_one, coeff_gen, if_pos rfl] at h1
  exact one_ne_zero h1

omit [Fintype X]

/-- The iterated integral of a word with one letter more at its end. -/
theorem iteratedIntegral_concat (f : X → ℝ → ℂ) (a t : ℝ) (l : List X) (y : X) :
    KZ.iteratedIntegral (l ++ [y]).length (fun i => f ((l ++ [y]).get i)) a t =
      ∫ s in a..t, KZ.iteratedIntegral l.length (fun i => f (l.get i)) a s * f y s := by
  have cast : ∀ {n m : ℕ} (h : n = m) (F : Fin m → ℝ → ℂ),
      KZ.iteratedIntegral m F a t = KZ.iteratedIntegral n (fun i => F (Fin.cast h i)) a t := by
    rintro n _ rfl F
    rfl
  rw [cast (List.length_append (as := l) (bs := [y])).symm]
  refine intervalIntegral.integral_congr fun s _ => ?_
  congr 2
  · funext i
    simp [Fin.init, List.getElem_append_left]
  · simp [Fin.last]

theorem continuous_iteratedIntegral {f : X → ℝ → ℂ} (hf : ∀ x, Continuous (f x)) (a : ℝ)
    (w : List X) : Continuous fun t => KZ.iteratedIntegral w.length (fun i => f (w.get i)) a t := by
  induction w using List.reverseRecOn with
  | nil => exact continuous_const
  | append_singleton l y ih =>
    simp only [iteratedIntegral_concat]
    exact intervalIntegral.continuous_primitive
      (fun b c => (ih.mul (hf y)).intervalIntegrable b c) a

/-- Example. Chen's series. On the line, with a continuous function `f x` for each letter `x`, the
series whose coefficient at the word `xₖ ⋯ x₁` is the iterated integral of `f x₁`, …, `f xₖ` from
`a` to `t`, `f x₁` at the earliest time, is a horizontal section of the connection `∑ f x (t) x dt`
with the value `1` at `a`. -/
theorem exists_isFormalHorizontalOn [Fintype X] {f : X → ℝ → ℂ} (hf : ∀ x, Continuous (f x))
    (a : ℝ) : ∃ g : ℝ → KV.Ass ℂ X, g a = 1 ∧
      (∀ t (w : List X), coeff w.reverse (g t) =
        KZ.iteratedIntegral w.length (fun i => f (w.get i)) a t) ∧
        IsFormalHorizontalOn 𝓘(ℝ, ℝ) (fun t => LinearMap.toSpanSingleton ℝ (KV.Ass ℂ X)
          (∑ x, f x t • gen x)) g Set.univ := by
  classical
  choose g hg' using fun t : ℝ => exists_coeff_eq (K := ℂ) fun w : List X =>
    KZ.iteratedIntegral w.reverse.length (fun i => f (w.reverse.get i)) a t
  have hg (t : ℝ) (w : List X) :
      coeff w.reverse (g t) = KZ.iteratedIntegral w.length (fun i => f (w.get i)) a t := by
    rw [hg', List.reverse_reverse]
  refine ⟨g, KV.Ass.ext fun w => ?_, hg,
    (isFormalHorizontalOn_line_iff_coeff _ g).mpr fun t w => ?_⟩ <;>
    obtain ⟨w, rfl⟩ := List.reverse_surjective w
  · rw [hg, coeff_one]
    rcases List.eq_nil_or_concat w with rfl | ⟨l, y, rfl⟩
    · rfl
    · rw [List.concat_eq_append, iteratedIntegral_concat, intervalIntegral.integral_same,
        if_neg (by simp)]
  · simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, coeff_gen_mul]
    rcases List.eq_nil_or_concat w with rfl | ⟨l, y, rfl⟩
    · simp only [List.reverse_nil, List.head?_nil, reduceCtorEq, if_false, smul_zero,
        Finset.sum_const_zero]
      exact (funext fun u => hg u []) ▸ hasDerivAt_const t (1 : ℂ)
    · have h : (∑ x, f x t • if (l ++ [y]).reverse.head? = some x then
          coeff (l ++ [y]).reverse.tail (g t) else 0) =
            KZ.iteratedIntegral l.length (fun i => f (l.get i)) a t * f y t := by
        rw [List.reverse_concat, List.tail_cons, hg]
        simp [mul_comm]
      rw [List.concat_eq_append, h]
      simp only [hg, iteratedIntegral_concat]
      exact (((continuous_iteratedIntegral hf a l).mul (hf y)).integral_hasStrictDerivAt a t
        ).hasDerivAt

end Published3.FormalConnectionSanity
