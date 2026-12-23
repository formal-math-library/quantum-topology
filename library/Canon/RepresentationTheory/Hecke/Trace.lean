import Canon.RepresentationTheory.Hecke.Basic
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Soergel's antiinvolution `i` of the Hecke algebra: it fixes the parameter, `i(v) = v`, and
sends `T̃_x ↦ T̃_{x⁻¹}` (equivalently `h_x ↦ h_{x⁻¹}`). It is realised as the transpose in the basis
`δ_w` of `A[W]`, as an `A`-algebra isomorphism `H ≃ Hᵐᵒᵖ`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial rings*,
§5, unnumbered (proof of Theorem 5.15), p. 18.
Catalogue: rt-not-antiinvolution-i-hecke-algebra-inverting-index. -/
def heckeIndexInversion : cs.heckeAlgebra ≃ₐ[ℤ[T;T⁻¹]] cs.heckeAlgebraᵐᵒᵖ :=
  let m : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]) → W → W → ℤ[T;T⁻¹] :=
    fun φ x y ↦ φ (Finsupp.single y 1) x
  have expand : ∀ (φ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (u : W →₀ ℤ[T;T⁻¹]) (x : W),
      φ u x = u.sum fun z c ↦ c * m φ x z := by
    intro φ u x
    conv_lhs => rw [← u.sum_single]
    rw [map_finsuppSum, Finsupp.sum_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change φ (Finsupp.single z (u z)) x = u z * m φ x z
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hmul : ∀ φ ψ g₁ g₂ : Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹]),
      (∀ x y, m g₁ x y = m φ y x) → (∀ x y, m g₂ x y = m ψ y x) →
      ∀ x y, m (g₂ * g₁) x y = m (φ * ψ) y x := by
    intro φ ψ g₁ g₂ h₁ h₂ x y
    let c : W → ℤ[T;T⁻¹] := fun z ↦ m φ y z * m ψ z x
    have s₁ : Function.support c ⊆ ↑(g₁ (Finsupp.single y 1)).support := fun z hz ↦
      Finsupp.mem_support_iff.mpr fun h ↦ hz (by
        change m φ y z * m ψ z x = 0
        rw [← h₁ z y]
        change g₁ (Finsupp.single y 1) z * _ = 0
        rw [h, zero_mul])
    have s₂ : Function.support c ⊆ ↑(ψ (Finsupp.single x 1)).support := fun z hz ↦
      Finsupp.mem_support_iff.mpr fun h ↦ hz (by
        change m φ y z * ψ (Finsupp.single x 1) z = 0
        rw [h, mul_zero])
    have e₁ : m (g₂ * g₁) x y = ∑ z ∈ (g₁ (Finsupp.single y 1)).support, c z := by
      change g₂ (g₁ (Finsupp.single y 1)) x = _
      rw [expand g₂, Finsupp.sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change m g₁ z y * m g₂ x z = _
      rw [h₁, h₂]
    have e₂ : m (φ * ψ) y x = ∑ z ∈ (ψ (Finsupp.single x 1)).support, c z := by
      change φ (ψ (Finsupp.single x 1)) y = _
      rw [expand φ, Finsupp.sum]
      exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    rw [e₁, e₂, ← finsum_eq_sum_of_support_subset c s₁, ← finsum_eq_sum_of_support_subset c s₂]
  have malg : ∀ r x y, m (algebraMap ℤ[T;T⁻¹] _ r) x y = m (algebraMap ℤ[T;T⁻¹] _ r) y x := by
    classical
    intro r x y
    by_cases hxy : x = y
    · rw [hxy]
    · simp [m, hxy, Ne.symm hxy]
  have key : ∀ h : cs.heckeAlgebra, ∃ g : cs.heckeAlgebra, ∀ x y, m g x y = m h y x := by
    classical
    rintro ⟨φ, hφ⟩
    induction hφ using Algebra.adjoin_induction with
    | mem φ hφ =>
      obtain ⟨i, rfl⟩ := hφ
      refine ⟨cs.heckeGenerator i, fun x y ↦ ?_⟩
      change cs.heckeOperator i (Finsupp.single y 1) x = cs.heckeOperator i (Finsupp.single x 1) y
      by_cases hxy : x = y
      · rw [hxy]
      · have hs : cs.simple i * y = x ↔ cs.simple i * x = y :=
          ⟨fun h ↦ by rw [← h, simple_mul_simple_cancel_left],
            fun h ↦ by rw [← h, simple_mul_simple_cancel_left]⟩
        simp only [heckeOperator, Finsupp.linearCombination_single, one_smul]
        split_ifs <;> simp [Finsupp.single_apply, hxy, Ne.symm hxy, hs]
    | algebraMap r =>
      exact ⟨algebraMap _ _ r, fun x y ↦ by rw [Subalgebra.coe_algebraMap]; exact malg r x y⟩
    | add φ ψ _ _ h₁ h₂ =>
      obtain ⟨g₁, h₁⟩ := h₁
      obtain ⟨g₂, h₂⟩ := h₂
      refine ⟨g₁ + g₂, fun x y ↦ ?_⟩
      simp only [m] at h₁ h₂ ⊢
      simp [h₁, h₂]
    | mul φ ψ _ _ h₁ h₂ =>
      obtain ⟨g₁, h₁⟩ := h₁
      obtain ⟨g₂, h₂⟩ := h₂
      exact ⟨g₂ * g₁, hmul φ ψ g₁ g₂ h₁ h₂⟩
  have uniq : ∀ g g' : cs.heckeAlgebra, (∀ x y, m g x y = m g' x y) → g = g' := fun g g' h ↦
    Subtype.ext <| Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring <| Finsupp.ext fun x ↦ h x y
  let f : cs.heckeAlgebra → cs.heckeAlgebra := fun h ↦ (key h).choose
  have hf : ∀ h x y, m (f h) x y = m h y x := fun h ↦ (key h).choose_spec
  have finv : ∀ h, f (f h) = h := fun h ↦ uniq _ _ fun x y ↦ by rw [hf, hf]
  { toFun := fun h ↦ MulOpposite.op (f h)
    invFun := fun h ↦ f h.unop
    left_inv := finv
    right_inv := fun h ↦ MulOpposite.unop_injective (finv h.unop)
    map_mul' := fun a b ↦ MulOpposite.unop_injective <| uniq _ _ fun x y ↦ by
      change m (f (a * b)) x y = m (↑(f b) * ↑(f a)) x y
      rw [hf]
      exact (hmul a b (f a) (f b) (hf a) (hf b) x y).symm
    map_add' := fun a b ↦ MulOpposite.unop_injective <| uniq _ _ fun x y ↦ by
      change m (f (a + b)) x y = m (↑(f a) + ↑(f b)) x y
      rw [hf]
      have ha := hf a x y
      have hb := hf b x y
      simp only [m] at ha hb ⊢
      simp [ha, hb]
    commutes' := fun r ↦ MulOpposite.unop_injective <| uniq _ _ fun x y ↦ by
      change m (f (algebraMap _ _ r)) x y = m (algebraMap ℤ[T;T⁻¹] _ r) x y
      rw [hf, Subalgebra.coe_algebraMap]
      exact malg r y x }

/-- Elias–Khovanov's trace `τ = ε ∘ ω : H → ℤ[v, v⁻¹]`, where `ω` is the standard antiinvolution
(`v`-antilinear, anti-multiplicative, `ω(b_s) = b_s`, `ω(v) = v⁻¹`) and `ε` the standard trace.
`ω` is an argument, constrained by the laws `ω(b_s) = b_s` and `ω(a) = ā` for `a ∈ ℤ[v, v⁻¹]`,
which determine it. `τ` decategorifies `HH_0`, as `ε` decategorifies `HH^0`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, p. 12, prose (unnumbered).
Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
def heckeTraceTau (ω : cs.heckeAlgebra →+* cs.heckeAlgebraᵐᵒᵖ)
    (_hb : ∀ i, ω (cs.klGenerator i) = MulOpposite.op (cs.klGenerator i))
    (_hv : ∀ a, ω (algebraMap ℤ[T;T⁻¹] _ a) =
      MulOpposite.op (algebraMap ℤ[T;T⁻¹] _ (invert a))) :
    cs.heckeAlgebra →+ ℤ[T;T⁻¹] :=
  cs.heckeTrace.toAddMonoidHom.comp <|
    MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp ω.toAddMonoidHom

/-- The trace `ε_P : H → ℤ[v, v⁻¹]`, `h ↦ (h, 1)`, of a pairing `P = (−,−)` on the Hecke algebra
that is linear in the first slot and `σ`-semilinear in the second. For Elias–Williamson's pairing
`(−,−)_D` (with `σ` the bar involution) this is `ε_D`; when every `H_s` is self-biadjoint for the
pairing, `ε_P` determines it.
See more: Elias–Williamson, *Soergel calculus*, §6.7, unnumbered, p. 69.
Catalogue: rt-def-trace-d. -/
def heckePairingTrace {σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹]}
    (P : cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] cs.heckeAlgebra →ₛₗ[σ] ℤ[T;T⁻¹]) :
    cs.heckeAlgebra →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
  P.flip 1

end CoxeterSystem
