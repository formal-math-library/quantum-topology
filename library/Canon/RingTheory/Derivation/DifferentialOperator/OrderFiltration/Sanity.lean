import Canon.RingTheory.Derivation.DifferentialOperator.OrderFiltration
import Canon.AlgebraicGeometry.DModule.GoodFiltration
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section

open CategoryTheory Opposite Polynomial

namespace AlgebraicGeometry

namespace IndAffine

section General

variable {k R ι M : Type*} [CommRing k] [CommRing R] [Algebra k R] (J : ι → Ideal R)
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

/-- Characterisation `D_0(M) ⊆ M`: an operator of order `≤ 0` is `x ↦ x • P(1)`.
Catches: an index shifted up (`D_0(M)` = order `≤ 1`, containing `f ↦ f'(0)`); order `< 0` read
as every operator (`D_0(M)` = all supported operators).
Catalogue: rt-def-filtration-order-differential-operators. -/
theorem eq_smul_of_mem_diffOpOrderFiltration_zero {P : R →ₗ[k] M}
    (hP : P ∈ diffOpOrderFiltration k J M 0) (x : R) : P x = x • P 1 := by
  have h : ∀ a : R, P ∘ₗ LinearMap.mulLeft k a - a • P ∈ Algebra.moduleDiffOpOrderLT k R M 0 :=
    (Submodule.mem_inf.1 hP).1
  have hx := h x
  rw [show Algebra.moduleDiffOpOrderLT k R M 0 = ⊥ from rfl, Submodule.mem_bot] at hx
  have := LinearMap.congr_fun hx 1
  simpa only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply, mul_one, LinearMap.smul_apply, LinearMap.zero_apply,
    sub_eq_zero] using this

/-- Degenerate case `M ⊆ D_0(M)`: for `m ∈ M(Y_j)` (killed by `J_j`), `x ↦ x • m` has order `≤ 0`.
Catches: `D_i` = order `< i` (`D_0(M) = 0`); the commutator's `− a • P` dropped
(`D_0(M) = 0`).
Catalogue: rt-def-filtration-order-differential-operators. -/
theorem toSpanSingleton_mem_diffOpOrderFiltration_zero (m : M) (j : ι)
    (hm : ∀ a ∈ J j, a • m = 0) :
    (LinearMap.toSpanSingleton R M m).restrictScalars k ∈ diffOpOrderFiltration k J M 0 := by
  refine Submodule.mem_inf.2 ⟨fun a => ?_,
    Submodule.mem_iSup_of_mem j fun a ha => ⟨?_, fun x => ?_⟩⟩
  · rw [show Algebra.moduleDiffOpOrderLT k R M 0 = ⊥ from rfl, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
      LinearMap.toSpanSingleton_apply, mul_smul, sub_self, LinearMap.zero_apply]
  · simpa only [LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply] using hm a ha
  · rw [LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply, smul_comm, hm a ha,
      smul_zero]

end General

/-- The residue field `ℚ[X]/(X)` of `𝔸¹_ℚ` at `0`, as a `ℚ[X]`-module. -/
abbrev Residue : Type := ℚ[X] ⧸ Ideal.span {(X : ℚ[X])}

/-- The derivative at `0`, `f ↦ f'(0) : ℚ[X] → ℚ[X]/(X)`. -/
def derivAtZero : ℚ[X] →ₗ[ℚ] Residue :=
  (Ideal.Quotient.mkₐ ℚ (Ideal.span {(X : ℚ[X])})).toLinearMap ∘ₗ derivative

/-- The formal disc `lim→ Spec ℚ[X]/(X^(n+1))` at `0 ∈ 𝔸¹_ℚ`. -/
def formalDisc (n : ℕ) : Ideal ℚ[X] := Ideal.span {X ^ (n + 1)}

/-- The reduced point `0 = Spec ℚ[X]/(X)`, an ind-affine with one index. -/
def reducedPoint (_ : Unit) : Ideal ℚ[X] := Ideal.span {X}

/-- `a • m = [a] m` in `ℚ[X]/(X)`. -/
theorem smul_eq_mk_mul (a : ℚ[X]) (m : Residue) :
    a • m = Ideal.Quotient.mk (Ideal.span {(X : ℚ[X])}) a * m := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
  exact (Submodule.Quotient.mk_smul (Ideal.span {(X : ℚ[X])}) a y).symm.trans
    (map_mul (Ideal.Quotient.mk _) a y)

/-- `Der(O_X, M) ⊆ D_1(M)` on the formal disc: `f ↦ f'(0)` kills `X²` and has order `≤ 1`.
Catches: `D_i` = order `< i` (`D_1(M) = D_0(M)`), M2.
Catalogue: rt-def-filtration-order-differential-operators. -/
theorem derivAtZero_mem_diffOpOrderFiltration_one :
    derivAtZero ∈ diffOpOrderFiltration ℚ formalDisc Residue 1 := by
  refine Submodule.mem_inf.2 ⟨fun a b => ?_,
    Submodule.mem_iSup_of_mem 1 fun a ha => ⟨?_, fun x => ?_⟩⟩
  · rw [show Algebra.moduleDiffOpOrderLT ℚ ℚ[X] Residue 0 = ⊥ from rfl, Submodule.mem_bot]
    refine LinearMap.ext fun x => ?_
    simp only [derivAtZero, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, derivative_mul, smul_eq_mk_mul, map_add, map_mul,
      LinearMap.zero_apply]
    ring
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [derivAtZero, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff, coeff_derivative,
      coeff_mul_X_pow']
    simp only [Nat.reduceAdd, zero_add, Nat.not_ofNat_le_one, ↓reduceIte, CharP.cast_eq_zero,
      mul_one]
  · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [derivAtZero, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, smul_eq_mk_mul, ← map_mul]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self X (by norm_num)) c) _

/-- Non-instance: on the reduced point `Spec ℚ[X]/(X)` the derivative at `0` is a differential
operator of no order (it does not kill `X`), although it is one on the formal disc.
Catches: the support condition dropped (`D_i(M)` = all operators `R → M` of order `≤ i`);
only its kernel half dropped (values killed by `J_j` suffice).
Catalogue: rt-def-filtration-order-differential-operators. -/
theorem derivAtZero_notMem_diffOpOrderFiltration (n : ℕ) :
    derivAtZero ∉ diffOpOrderFiltration ℚ reducedPoint Residue n := by
  intro hP
  have h := (Submodule.mem_inf.1 hP).2
  rw [iSup_unique] at h
  have h1 := (h X (Ideal.mem_span_singleton_self X)).1
  simp only [derivAtZero, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    Ideal.Quotient.mkₐ_eq_mk, derivative_X] at h1
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff] at h1
  simp only [coeff_one_zero, one_ne_zero] at h1

end IndAffine

namespace Scheme

universe u

variable {k : Type u} [CommRing k] (X : Scheme.{u}) (ι : k →+* Γ(X, ⊤))

/-- Characterisation `F_0 D_X ⊆ O_X`: a section of order `≤ 0` is `O_X`-linear on every affine
`W ⊆ U`, `T_W(a f) = a T_W(f)`.
Catches: an index shifted up (`F_0` = order `≤ 1`, containing vector fields).
Catalogue: rt-def-filtration-order-sheaf-differential-operators. -/
theorem map_mul_of_mem_diffOpFamiliesOrderLE_zero {U : X.Opens} {P : diffOpFamilies X ι U}
    (hP : P ∈ X.diffOpFamiliesOrderLE ι U 0) (W : {W : X.affineOpens // W.1 ≤ U})
    (a f : Γ(X, W.1.1)) : P.1 W (a * f) = a * P.1 W f := by
  let := sectionsAlgebra X ι W.1.1
  obtain ⟨Q, hQ, eQ⟩ := hP W
  have h0 := (Algebra.mem_diffOpOrderLT_succ _ _ _).1 hQ a
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot] at h0
  have h1 := LinearMap.congr_fun h0 f
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply,
    sub_eq_zero] at h1
  rw [← eQ, ← eQ, h1]

/-- `F_0 D_X(U) = D_0(U)`, surjectivity: `O_X(U) ⊆ F_0 D_X(U)`, the multiplication family
of `s ∈ Γ(X, U)` has order `≤ 0` on every affine `W ⊆ U`.
Catches: `F_p` = order `< p` (`F_0 D_X(U) = 0`); the commutator's `− a • P` dropped.
Catalogue: rt-def-filtration-order-sheaf-differential-operators. -/
theorem toDiffOpPresheaf_app_mem_diffOpFamiliesOrderLE_zero (U : X.Opens) (s : Γ(X, U)) :
    ((toDiffOpPresheaf X ι).app (op U)).hom s ∈ X.diffOpFamiliesOrderLE ι U 0 := by
  intro W
  let := sectionsAlgebra X ι W.1.1
  refine ⟨LinearMap.mulLeft k ((X.presheaf.map (homOfLE W.2).op).hom s), ?_, fun _ => rfl⟩
  refine (Algebra.mem_diffOpOrderLT_succ _ _ _).2 fun b => ?_
  rw [Algebra.diffOpOrderLT_zero, Submodule.mem_bot]
  refine LinearMap.ext fun x => ?_
  simp only [Algebra.diffOpCommutator, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq, LinearMap.zero_apply]
  ring

/-- Consequence (not a test of the filtration): a section of order `≤ 0` over an affine `U`
vanishing on `U` vanishes on every affine `W ⊆ U`, the injectivity half at `p = 0`.
Catalogue: rt-def-filtration-order-sheaf-differential-operators. -/
theorem eq_zero_of_mem_diffOpFamiliesOrderLE_zero {U : X.Opens} (hU : U ∈ X.affineOpens)
    {P : diffOpFamilies X ι U} (hP : P ∈ X.diffOpFamiliesOrderLE ι U 0)
    (h0 : P.1 ⟨⟨U, hU⟩, le_rfl⟩ = 0) (W : {W : X.affineOpens // W.1 ≤ U}) : P.1 W = 0 := by
  have h1 : P.1 W 1 = 0 := by
    have h := P.2.2 ⟨⟨U, hU⟩, le_rfl⟩ W W.2 1
    rw [h0, AddMonoid.End.zero_apply, map_zero, map_one] at h
    exact h.symm
  refine AddMonoidHom.ext fun f => ?_
  show P.1 W f = 0
  rw [← mul_one f, map_mul_of_mem_diffOpFamiliesOrderLE_zero X ι hP W f 1, h1, mul_zero]

end Scheme

end AlgebraicGeometry
