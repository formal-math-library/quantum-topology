import Canon.Lemmas.Links2.UnitDisc.Rotation
import Canon.Published2.DiscAutomorphism
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CanonicalDecomposition

/-!
# Tests for the Möbius automorphisms of the unit disc

The map `φ_a` sends `a` to the centre, its inverse is `φ_{-a}`, and up to a rotation it is the only
holomorphic automorphism of the disc that sends `a` to the centre. It is holomorphic on the closed
disc, where it restricts to the homeomorphism of the circle.
-/

namespace Published2.DiscAutomorphismTests

open Complex DiscAutomorphism Metric Set
open scoped ComplexConjugate UnitDisc

/-- The automorphism sends its parameter to the centre. -/
theorem onDisc_self (a : 𝔻) : onDisc a a = 0 := by
  refine UnitDisc.coe_injective ?_
  simp [onDisc]

/-- The automorphism sends the centre to the opposite of its parameter. -/
theorem onDisc_zero (a : 𝔻) : onDisc a 0 = -a := by
  refine UnitDisc.coe_injective ?_
  simp [onDisc]

/-- The inverse of `φ_a` is `φ_{-a}`. -/
theorem onDisc_symm (a : 𝔻) : (onDisc a).symm = onDisc (-a) := by
  ext z
  simp [onDisc]

/-- The same holds on the circle. -/
theorem onCircle_symm (a : 𝔻) : (onCircle a).symm = onCircle (-a) := by
  ext z
  change ((z : ℂ) + a) / (1 + conj (a : ℂ) * z) =
    ((z : ℂ) - (-a : 𝔻)) / (1 - conj ((-a : 𝔻) : ℂ) * z)
  simp

/-- The parameter `0` gives the identity. -/
theorem onDisc_param_zero : onDisc 0 = Homeomorph.refl 𝔻 := by
  ext z
  simp [onDisc]

/-- The parameter `0` gives the identity of the circle. -/
theorem onCircle_param_zero : onCircle 0 = Homeomorph.refl Circle := by
  ext z
  change ((z : ℂ) - (0 : 𝔻)) / (1 - conj ((0 : 𝔻) : ℂ) * z) = z
  simp

/-- The values are the inverses of those of Mathlib's canonical factor of radius one, which has its
pole at `a`. -/
theorem coe_onDisc_eq_inv_canonicalFactor (a z : 𝔻) :
    (onDisc a z : ℂ) = (canonicalFactor 1 a z)⁻¹ := by
  simp [onDisc, canonicalFactor_apply]

/-- One function, holomorphic near the closed disc, gives both homeomorphisms. Its derivative is
`1 - |a|²` at the centre and the inverse of this at `a`. -/
theorem exists_differentiableOn (a : 𝔻) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall 0 1) ∧ (∀ z : 𝔻, f z = onDisc a z) ∧
      (∀ z : Circle, f z = onCircle a z) ∧ deriv f 0 = 1 - ‖(a : ℂ)‖ ^ 2 ∧
      deriv f a = (1 - ‖(a : ℂ)‖ ^ 2 : ℂ)⁻¹ := by
  have hne : ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - conj (a : ℂ) * z ≠ 0 := fun z hz h => by
    have h₁ : ‖conj (a : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h₁
    nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ), norm_nonneg z]
  have hd : ∀ z : ℂ, ‖z‖ ≤ 1 → HasDerivAt (fun z : ℂ => (z - a) / (1 - conj (a : ℂ) * z))
      ((1 - ‖(a : ℂ)‖ ^ 2) / (1 - conj (a : ℂ) * z) ^ 2) z := fun z hz => by
    have h₁ : HasDerivAt (fun z : ℂ => 1 - conj (a : ℂ) * z) (-conj (a : ℂ)) z := by
      simpa using ((hasDerivAt_id z).const_mul (conj (a : ℂ))).const_sub 1
    refine (((hasDerivAt_id z).sub_const (a : ℂ)).div h₁ (hne z hz)).congr_deriv ?_
    rw [← conj_mul']
    simp only [id]
    ring
  refine ⟨fun z => (z - a) / (1 - conj (a : ℂ) * z), fun z hz =>
    (hd z (by simpa using hz)).differentiableAt.differentiableWithinAt, fun z => rfl,
    fun z => rfl, ?_, ?_⟩
  · simp [(hd 0 (by simp)).deriv]
  · rw [(hd a a.norm_lt_one.le).deriv, ← conj_mul', pow_two, div_mul_cancel_left₀]
    exact hne a a.norm_lt_one.le

/-- **The automorphisms of the disc.** A holomorphic bijection of the disc with holomorphic inverse
that sends `a` to the centre is `φ_a` followed by a rotation. -/
theorem exists_circle_smul {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (F : 𝔻 ≃ 𝔻) (hF : ∀ z : 𝔻, (F z : ℂ) = f z)
    (hG : ∀ z : 𝔻, (F.symm z : ℂ) = g z) (a : 𝔻) (ha : F a = 0) :
    ∃ c : Circle, ∀ z, F z = c • onDisc a z := by
  obtain ⟨p, hp, hpa, -⟩ := exists_differentiableOn a
  obtain ⟨q, hq, hqa, -⟩ := exists_differentiableOn (-a)
  have mem : ∀ z : 𝔻, (z : ℂ) ∈ ball (0 : ℂ) 1 := fun z => by simpa using z.norm_lt_one
  have lift : ∀ z ∈ ball (0 : ℂ) 1, ∃ w : 𝔻, (w : ℂ) = z := fun z hz =>
    ⟨.mk z (by simpa using hz), rfl⟩
  have maps : ∀ {u : ℂ → ℂ} {U : 𝔻 → 𝔻}, (∀ z : 𝔻, u z = U z) →
      MapsTo u (ball 0 1) (ball 0 1) := fun {u U} h z hz => by
    obtain ⟨w, rfl⟩ := lift z hz
    exact h w ▸ mem _
  have hq' : ∀ z : 𝔻, q z = (onDisc a).symm z := fun z => by rw [hqa, onDisc_symm]
  have hfm := maps fun z => (hF z).symm
  have hgm := maps fun z => (hG z).symm
  have hpm := maps hpa
  have hqm := maps hq'
  obtain ⟨c, hc, h⟩ := UnitDisc.exists_eqOn_mul (f := f ∘ q) (g := p ∘ g)
    (hf.comp (hq.mono ball_subset_closedBall) hqm)
    ((hp.mono ball_subset_closedBall).comp hg hgm) (hfm.comp hqm) (hpm.comp hgm)
    (fun z hz => by
      obtain ⟨w, rfl⟩ := lift z hz
      simp [hq', ← hF, ← hG, hpa])
    (by
      have h0 : (0 : ℂ) = ((onDisc a a : 𝔻) : ℂ) := by rw [onDisc_self, UnitDisc.coe_zero]
      rw [Function.comp_apply, h0, hq', Homeomorph.symm_apply_apply, ← hF, ha, onDisc_self])
  refine ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩, fun z => UnitDisc.coe_injective ?_⟩
  have := h (mem (onDisc a z))
  rwa [Function.comp_apply, hq', Homeomorph.symm_apply_apply, ← hF] at this

/-- A value in the disc: for `a = 1/2` the point `-1/2` goes to `-4/5`. -/
theorem onDisc_half :
    (onDisc (.mk (1 / 2) (by norm_num)) (.mk (-1 / 2) (by norm_num)) : ℂ) = -4 / 5 := by
  simp [onDisc, map_ofNat]
  norm_num

/-- A value on the circle: for `a = 1/2` the point `i` goes to `(-4 + 3 i) / 5`. -/
theorem onCircle_half :
    (onCircle (.mk (1 / 2) (by norm_num)) ⟨I, by simp [Submonoid.unitSphere]⟩ : ℂ) =
      (-4 + 3 * I) / 5 := by
  have h : (1 - conj (1 / 2 : ℂ) * I) ≠ 0 := fun h => by simpa using congrArg re h
  change (I - 1 / 2) / (1 - conj (1 / 2 : ℂ) * I) = _
  rw [div_eq_iff h]
  apply Complex.ext <;> simp <;> norm_num

end Published2.DiscAutomorphismTests
