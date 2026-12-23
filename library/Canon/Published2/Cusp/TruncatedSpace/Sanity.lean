/-
Tests for the lift of a truncated hyperbolic 3-manifold.
-/
import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.CuspidalLifts
import Canon.Published2.Bianchi
import Canon.Published2.Cusp.TruncatedSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Tests for the truncated hyperbolic space

* It is the preimage of the truncation of a complete hyperbolic manifold at its cusps.
* The group preserves it.
* For the Picard group and the horoball of the points of height more than `c`, the point `(0, s)` is
  in the truncated space if and only if `s` and `1 / s` are at most `c`.
-/

noncomputable section

namespace Published2.CuspTruncatedSpaceSanity

open Published2.Cusp Hyperbolic Set

/-- The truncated space is the preimage of the truncated manifold. -/
theorem preimage_truncation {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
    {B : S.CuspBasis k} {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}
    (hg : B.IsHoroballSystem g) :
    S.proj ⁻¹' S.truncation hg = truncatedSpace S.Γ fun i => horoball (g i) := by
  ext p
  have h : ∀ i, S.proj p ∈ S.proj '' horoball (g i) ↔ ∃ γ ∈ S.Γ, p ∈ γ '' horoball (g i) := fun i =>
    ⟨fun ⟨q, hq, hp⟩ => (S.proj_eq_iff_exists_apply_eq.1 hp.symm).imp fun γ h => ⟨h.1, q, hq, h.2⟩,
      fun ⟨γ, hγ, q, hq, hp⟩ => ⟨q, hq, (S.proj_eq_iff_exists_apply_eq.2 ⟨γ, hγ, hp⟩).symm⟩⟩
  change S.proj p ∉ ⋃ i, S.proj '' horoball (g i) ↔ _
  simp only [mem_iUnion, h, not_exists, not_and]
  exact forall_comm.trans (forall_congr' fun _ => forall_comm)

/-- The elements of the group preserve the truncated space. -/
theorem apply_mem_iff {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {ι : Type*}
    {B : ι → Set UpperHalfSpace} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ Γ)
    (p : UpperHalfSpace) : γ p ∈ truncatedSpace Γ B ↔ p ∈ truncatedSpace Γ B := by
  refine ⟨fun h δ hδ i ⟨q, hq, hp⟩ => h (γ * δ) (mul_mem hγ hδ) i ⟨q, hq, congrArg γ hp⟩,
    fun h δ hδ i ⟨q, hq, hp⟩ => h (γ⁻¹ * δ) (mul_mem (inv_mem hγ) hδ) i ⟨q, hq, ?_⟩⟩
  exact γ.symm_apply_eq.2 hp

/-- The square of the absolute value of a Gaussian integer other than zero is at least one. -/
theorem one_le_normSq {x : GaussianInt} (hx : x ≠ 0) : 1 ≤ Complex.normSq (GaussianInt.toComplex x) := by
  rw [← GaussianInt.intCast_real_norm]
  exact_mod_cast GaussianInt.norm_pos.2 hx

/-- The height of the image of a point on the vertical line over the origin. -/
theorem smul_mk_t (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {s : ℝ} (hs : 0 < s) :
    (g • UpperHalfSpace.mk 0 s hs).t =
      s / (Complex.normSq (g 1 1) + Complex.normSq (g 1 0) * s ^ 2) := by
  change s / (Complex.normSq (g 1 0 * 0 + g 1 1) + Complex.normSq (g 1 0) * s ^ 2) = _
  rw [mul_zero, zero_add]

/-- For the Picard group, the points on the vertical line over the origin that stay below the height
`c` in every cusp. -/
theorem mem_picard_iff {c s : ℝ} (hs : 0 < s) : UpperHalfSpace.mk 0 s hs ∈
    truncatedSpace (Bianchi.isometryGroup GaussianInt.toComplex ⊤)
      (fun _ : Unit => {p | c < p.t}) ↔ s ≤ c ∧ s⁻¹ ≤ c := by
  have key : UpperHalfSpace.mk 0 s hs ∈ truncatedSpace (Bianchi.isometryGroup GaussianInt.toComplex ⊤)
      (fun _ : Unit => {p | c < p.t}) ↔ ∀ A : Matrix.SpecialLinearGroup (Fin 2) GaussianInt,
        (Matrix.SpecialLinearGroup.map GaussianInt.toComplex A • UpperHalfSpace.mk 0 s hs).t ≤ c := by
    constructor
    · intro h A
      refine not_lt.1 fun h1 => h _ ⟨A⁻¹, trivial, rfl⟩ () ⟨_, h1, ?_⟩
      change Matrix.SpecialLinearGroup.map GaussianInt.toComplex A⁻¹ •
        Matrix.SpecialLinearGroup.map GaussianInt.toComplex A • UpperHalfSpace.mk 0 s hs = _
      rw [map_inv, inv_smul_smul]
    · rintro h _ ⟨A, -, rfl⟩ - ⟨q, hq : c < q.t, hp⟩
      refine hq.not_ge (le_of_eq_of_le ?_ (h A⁻¹))
      rw [← hp, map_inv]
      exact congrArg UpperHalfSpace.t (inv_smul_smul _ q).symm
  simp only [key, smul_mk_t, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
    simp at h1 h2
    refine ⟨h1, le_of_eq_of_le ?_ h2⟩
    field_simp
  · rintro ⟨h1, h2⟩ A
    by_cases h3 : A 1 1 = 0
    · have h4 : A 1 0 ≠ 0 := by
        intro h4
        have := Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) GaussianInt)
        simp [h3, h4] at this
      have h5 := one_le_normSq h4
      rw [h3, map_zero, map_zero, zero_add]
      refine le_trans ?_ h2
      rw [div_le_iff₀ (by positivity)]
      field_simp
      exact h5
    · have h5 := one_le_normSq h3
      refine (div_le_self hs.le ?_).trans h1
      exact h5.trans (le_add_of_nonneg_right (mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)))

end Published2.CuspTruncatedSpaceSanity

end
