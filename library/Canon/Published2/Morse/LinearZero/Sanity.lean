import Canon.Published2.Morse.GradientLike.Sanity
import Canon.Published2.Morse.LinearZero

/-!
# Tests for linear zeros

The standard linear field of index `k` has a linear zero of index `k` at the origin, and the index
of a linear zero is unique. The linear zeros of a gradient-like field are the critical points of its
function, with the Morse index. A field with a zero of rate two has no linear zero there.
-/

namespace Published2.LinearZeroSanity

open Published2.Morse Published2.Morse.GradientLikeSanity Set Manifold
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {f : M → ℝ} {ξ : ∀ x : M, TangentSpace I x} {p : M}

/-- The identity of Euclidean space is a linear chart for the standard linear field. -/
theorem isLinearChart_refl {n k : ℕ} (hk : k ≤ n) :
    IsLinearChart (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => (standardField k v :)) 0 k
      (OpenPartialHomeomorph.refl _) :=
  ⟨⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩, hk, fun x _ =>
    DFunLike.congr_fun (mfderiv_id (I := 𝓡 n) (x := x)) _⟩

/-- The standard linear field of index `k` has a linear zero of index `k` at the origin. -/
theorem isLinearZero_standardField {n k : ℕ} (hk : k ≤ n) :
    IsLinearZero (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => (standardField k v :)) 0 k :=
  ⟨n, _, isLinearChart_refl hk⟩

/-- Between two linear charts at the same zero a standard linear field becomes another one. -/
theorem isLinearChart_trans {n k k' : ℕ} {φ φ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (h : IsLinearChart I ξ p k φ) (h' : IsLinearChart I ξ p k' φ') :
    IsLinearChart (𝓡 n) (fun v : EuclideanSpace ℝ (Fin n) => (standardField k v :)) 0 k'
      (φ.symm.trans φ') := by
  have h0 : φ.symm 0 = p := by rw [← h.apply_eq_zero, φ.left_inv h.mem_source]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, h'.index_le, fun x hx => ?_⟩
  · exact h'.contMDiffOn.comp (h.contMDiffOn_symm.mono fun x hx => hx.1) fun x hx => hx.2
  · exact h.contMDiffOn.comp (h'.contMDiffOn_symm.mono fun x hx => hx.1) fun x hx => hx.2
  · refine ⟨?_, ?_⟩
    · rw [← h.apply_eq_zero]
      exact φ.map_source h.mem_source
    · show φ.symm 0 ∈ φ'.source
      rw [h0]
      exact h'.mem_source
  · show φ' (φ.symm 0) = 0
    rw [h0, h'.apply_eq_zero]
  · have hy : φ.symm x ∈ φ.source := φ.map_target hx.1
    have hd : φ.MDifferentiable I (𝓡 n) :=
      ⟨h.contMDiffOn.mdifferentiableOn (by simp), h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    have hd' : φ'.MDifferentiable I (𝓡 n) :=
      ⟨h'.contMDiffOn.mdifferentiableOn (by simp), h'.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
    have h₁ := h.mfderiv_apply _ hy
    rw [φ.right_inv hx.1] at h₁
    have h₂ : mfderiv (𝓡 n) I φ.symm x (standardField k x :) = ξ (φ.symm x) := by
      have := DFunLike.congr_fun (hd.symm_comp_deriv hy) (ξ (φ.symm x))
      rw [φ.right_inv hx.1] at this
      rw [← h₁]
      exact this
    have h₃ := mfderiv_comp (I := 𝓡 n) (I' := I) (I'' := 𝓡 n) x (hd'.mdifferentiableAt hx.2)
      (hd.symm.mdifferentiableAt hx.1)
    refine (DFunLike.congr_fun h₃ _).trans ?_
    show mfderiv I (𝓡 n) φ' (φ.symm x) (mfderiv (𝓡 n) I φ.symm x (standardField k x :)) = _
    rw [h₂]
    exact h'.mfderiv_apply _ hx.2

/-- The index of a linear zero is unique. -/
theorem index_unique {k k' : ℕ} (h : IsLinearZero I ξ p k) (h' : IsLinearZero I ξ p k') :
    k = k' := by
  obtain ⟨n, φ, hφ⟩ := h
  obtain ⟨n', φ', hφ'⟩ := h'
  obtain rfl : n = n' := (finrank_eq hφ.toIsCentredChart).symm.trans (finrank_eq hφ'.toIsCentredChart)
  have hd : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin n) => standardField k v) 0 := by
    refine differentiableAt_euclidean.2 fun i => ?_
    have hi : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin n) => v i) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
    by_cases h : (i : ℕ) < k
    · simpa [standardField, h] using hi.neg
    · simpa [standardField, h] using hi
  have h₁ := (linearisation_of_isLinearChart hd.hasFDerivAt (isLinearChart_refl hφ.index_le)).2
  have h₂ := (linearisation_of_isLinearChart hd.hasFDerivAt (isLinearChart_trans hφ hφ')).2
  have h₃ := h₁.symm.trans h₂
  have h₄ : (k : ℝ) = k' := by linarith
  exact_mod_cast h₄

/-- The linear zeros of a gradient-like field are the critical points of its function, and the index
is the Morse index. -/
theorem isLinearZero_iff (h : IsGradientLike I f ξ) {k : ℕ} :
    IsLinearZero I ξ p k ↔ IsCriticalPoint I f p ∧ morseIndexB I f p = k := by
  constructor
  · intro hp
    obtain ⟨n, φ, hφ⟩ := hp
    have hc : IsCriticalPoint I f p :=
      (eq_zero_iff h p).1 ((eq_zero_iff_of_isLinearChart hφ hφ.mem_source).2 rfl)
    obtain ⟨m, k', φ', h₁, h₂⟩ := h.exists_chart p hc
    exact ⟨hc, (morseIndexB_eq h₁).trans (index_unique ⟨m, φ', h₂⟩ ⟨n, φ, hφ⟩)⟩
  · rintro ⟨hc, rfl⟩
    obtain ⟨m, k', φ', h₁, h₂⟩ := h.exists_chart p hc
    exact ⟨m, φ', (morseIndexB_eq h₁).symm ▸ h₂⟩

/-- A smooth field is gradient-like for a smooth function that increases along it off the critical
points if both are in standard form at the critical points. -/
theorem isGradientLike_iff : IsGradientLike I f ξ ↔ ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
    ContMDiff I I.tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle I M)) ∧
    (∀ x, ¬ IsCriticalPoint I f x → (0 : ℝ) < mfderiv I 𝓘(ℝ, ℝ) f x (ξ x)) ∧
    ∀ p, IsCriticalPoint I f p → IsStandardAt I f ξ p :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- The field `2 x` on the line has no linear zero at the origin. -/
theorem not_isLinearZero_double (k : ℕ) :
    ¬ IsLinearZero 𝓘(ℝ, ℝ) (fun x : ℝ => (2 * x : ℝ)) (0 : ℝ) k := fun ⟨_, φ, hφ⟩ =>
  not_isLinearChart_double k φ hφ

/-- The function `-x²` and the field `x` on the line are not in standard form together: the function
has index one at the origin, the field index zero. -/
theorem not_isStandardAt_line : ¬ IsStandardAt (𝓡 1) (fun v => -v 0 ^ 2)
    (fun v : EuclideanSpace ℝ (Fin 1) => (standardField 0 v :)) 0 := by
  rintro ⟨n, k, φ, h₁, h₂⟩
  have h₃ : IsMorseChart (𝓡 1) (fun v : EuclideanSpace ℝ (Fin 1) => -v 0 ^ 2) 0 1
      (OpenPartialHomeomorph.refl _) :=
    ⟨⟨contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl⟩, le_rfl, fun x _ => by simp⟩
  have h₄ := index_unique ⟨n, φ, h₂⟩ (isLinearZero_standardField (n := 1) zero_le_one)
  rw [h₄] at h₁
  exact one_ne_zero ((morseIndexB_eq h₃).symm.trans (morseIndexB_eq h₁))

end Published2.LinearZeroSanity
