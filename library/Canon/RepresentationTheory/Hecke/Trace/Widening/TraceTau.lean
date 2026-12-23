import Canon.RepresentationTheory.Hecke.Trace

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem.HeckeTraceWidening.TraceTau

/-- The Coxeter system of type `B₂ = I₂(4)`: two generators `s₀, s₁` with `(s₀ s₁)⁴ = 1`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, p. 12, prose (unnumbered).

Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
abbrev systemB₂ : CoxeterSystem (CoxeterMatrix.I 2) (CoxeterMatrix.I 2).Group :=
  (CoxeterMatrix.I 2).toCoxeterSystem

/-- `ε(a · 1) = a`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered, p. 6.

Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem heckeTrace_algebraMap {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (a : ℤ[T;T⁻¹]) : cs.heckeTrace (algebraMap ℤ[T;T⁻¹] _ a) = a := by
  have h1 : cs.heckeTrace 1 = 1 := by
    change (Finsupp.single (1 : W) (1 : ℤ[T;T⁻¹])) 1 = 1
    simp
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]

/-- `ε(h_s) = 0`: `h_s δ_e = δ_s` and `s ≠ e`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.1, unnumbered, p. 6.

Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem heckeTrace_heckeGenerator {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) : cs.heckeTrace (cs.heckeGenerator i) = 0 := by
  classical
  have hne : cs.simple i ≠ 1 := fun h ↦ by simpa [h] using cs.length_simple i
  change cs.heckeOperator i (Finsupp.single 1 1) 1 = 0
  simp only [heckeOperator, Finsupp.linearCombination_single, one_smul,
    cs.not_isLeftDescent_one i, ↓reduceIte, mul_one]
  rw [Finsupp.single_apply, if_neg hne]

/-- Fact (1): on the Hecke algebra of type `B₂`, for every ring homomorphism `ω : H →+* Hᵐᵒᵖ` with
`ω(b_s) = b_s` and
`ω(a) = ā`, the trace `τ = ε ∘ ω` takes the value `τ(h_s) = v − v⁻¹` (whereas `ε(h_s) = 0`).
Conditional on such an `ω`, as the declaration is; none is constructed here.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, p. 12, prose (unnumbered).
Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem heckeTraceTau_systemB₂ (ω : systemB₂.heckeAlgebra →+* systemB₂.heckeAlgebraᵐᵒᵖ)
    (hb : ∀ i, ω (systemB₂.klGenerator i) = MulOpposite.op (systemB₂.klGenerator i))
    (hv : ∀ a, ω (algebraMap ℤ[T;T⁻¹] systemB₂.heckeAlgebra a) =
      MulOpposite.op (algebraMap ℤ[T;T⁻¹] systemB₂.heckeAlgebra (invert a))) (i : Fin 2) :
    systemB₂.heckeTraceTau ω hb hv (systemB₂.heckeGenerator i) = T 1 - T (-1) := by
  have hk : systemB₂.heckeTraceTau ω hb hv (systemB₂.klGenerator i) = T 1 := by
    change systemB₂.heckeTrace (ω (systemB₂.klGenerator i)).unop = _
    rw [hb, MulOpposite.unop_op, klGenerator, map_add, heckeTrace_heckeGenerator,
      heckeTrace_algebraMap, zero_add]
  have ha : systemB₂.heckeTraceTau ω hb hv (algebraMap ℤ[T;T⁻¹] _ (T 1)) = T (-1) := by
    change systemB₂.heckeTrace (ω (algebraMap ℤ[T;T⁻¹] _ (T 1))).unop = _
    rw [hv, MulOpposite.unop_op, heckeTrace_algebraMap, invert_T]
  rw [klGenerator, map_add, ha] at hk
  exact eq_sub_of_add_eq hk

/-- Fact (2): at the same instance the standing assumption ⸢type A⸣ fails: no relabelling of the
two generators makes the Coxeter matrix of `B₂` equal to a Coxeter matrix of type `Aₙ`
(its off-diagonal entry is `4`; every entry of a type-`A` matrix is `1`, `2` or `3`).
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, p. 12, prose (unnumbered).
Catalogue: rt-def-trace-map-tau-hecke-algebra. -/
theorem not_typeA_systemB₂ :
    ¬ ∃ (n : ℕ) (e : Fin 2 ≃ Fin n),
      ∀ i j, CoxeterMatrix.I 2 i j = CoxeterMatrix.A n (e i) (e j) := by
  rintro ⟨n, e, h⟩
  have h01 := h 0 1
  simp only [CoxeterMatrix.I, CoxeterMatrix.A, Matrix.of_apply] at h01
  split_ifs at h01 <;> simp_all

end CoxeterSystem.HeckeTraceWidening.TraceTau
