/-
Coordinates on the dual Poisson group.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.Exp
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Coordinates on the dual Poisson group

Let `C` be a Cartan datum of finite type and let `ρ₊`, `ρ₋` be Lie algebras of derivations of
polynomial rings over the two nilradicals as in `DerivationPairing`.  Then a point of `G*` is
`(T c * exp (ad X), T c⁻¹ * exp (ad Y))` for exactly one `(Y, c, X)`, and the regular functions
are exactly the Laurent polynomials in the coordinates of `Y`, `c` and `X`.

## Main results

* `QuantumGroup.CartanDatum.exists_coefficientPolynomial`: the polynomial of a matrix
  coefficient of a nilradical.
* `QuantumGroup.CartanDatum.bijective_dualGroupPoint`: the parametrisation.
* `QuantumGroup.CartanDatum.functionsEquiv`: the isomorphism with the Laurent polynomials, with
  `QuantumGroup.CartanDatum.functionsEquiv_coefficient_zero`,
  `QuantumGroup.CartanDatum.functionsEquiv_coefficient_one` for its values.
-/

noncomputable section

open MvPolynomial DerivationPairing

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumGroup.CartanDatum

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The adjoint representation of a subalgebra. -/
def adIncl (n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :
    n →ₗ⁅ℂ⁆ Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
  (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan)).comp n.incl

variable [Fintype I] (hC : C.IsFiniteType)

section OneSide

variable {w : (I →₀ ℤ) →+ ℤ} {n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
  (hn : n.toSubmodule ≤ C.degreeFiltration w 1)
  {σ : Type*} [Fintype σ] {h : σ → ℕ} {b : Module.Basis σ ℂ n}

include hC hn

/-- The words of large weight in a basis act by zero. -/
theorem exists_words_adIncl_eq_zero : ∃ M : ℕ, ∀ l : List σ, M < (l.map h).sum →
    (l.map fun i => C.adIncl n (b i)).prod = 0 := by
  obtain ⟨N, hN⟩ := C.exists_list_prod_ad_eq_zero hC hn
  refine ⟨Finset.univ.sup h * N, fun l hl => ?_⟩
  have hlen : N ≤ l.length := by
    by_contra! hlt
    have h1 : (l.map h).sum ≤ (l.map h).length * Finset.univ.sup h :=
      List.sum_le_card_nsmul _ _ fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact Finset.le_sup (Finset.mem_univ i)
    rw [List.length_map] at h1
    have h2 : l.length * Finset.univ.sup h ≤ N * Finset.univ.sup h :=
      Nat.mul_le_mul_right _ hlt.le
    rw [mul_comm N] at h2
    omega
  have := hN (l.map fun i => (b i : Matrix.ToLieAlgebra ℂ C.cartan))
    (fun x hx => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx; exact (b i).2) (by simpa using hlen)
  rw [List.map_map] at this
  exact this

variable [DecidableEq σ] (hpos : ∀ i, 0 < h i)
  {ρ : n →ₗ⁅ℂ⁆ Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)}
  (hdeg : ∀ i j, ∀ a ∈ (ρ (b i) (X j)).support, Finsupp.weight h a + h i ≤ h j)
  (hδ : ∀ i j, constantCoeff (ρ (b i) (X j)) = if i = j then 1 else 0)

include hdeg hδ hpos

/-- A coefficient of `exp (ad X)` is a polynomial in `X`, pairing with the enveloping algebra by
the coefficients of `ad`. -/
theorem exists_coefficientPolynomial (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    ∃ f, (∀ X : n, expEval ρ h X f = φ (expAd (X : Matrix.ToLieAlgebra ℂ C.cartan) x)) ∧
      ∀ u, DerivationPairing.pairing ρ f u = φ (UniversalEnvelopingAlgebra.lift ℂ (C.adIncl n) u x)
          := by
  obtain ⟨M, hM⟩ := C.exists_words_adIncl_eq_zero hC hn (h := h) (b := b)
  obtain ⟨f, hf, hf'⟩ :=
    exists_expEval_eq_coefficient hdeg hpos (C.adIncl n) hM hδ φ x
  refine ⟨f, fun X => (hf X).trans ?_, hf'⟩
  have hp : LieAlgebra.ad ℂ _ (X : Matrix.ToLieAlgebra ℂ C.cartan) ^ (M + 1) = 0 :=
    pow_eq_zero_of_words hpos (C.adIncl n) hM (Nat.lt_succ_self M) X
  rw [expAd_apply hp]
  rfl

/-- The polynomials of the coefficients generate. -/
theorem adjoin_coefficientPolynomial_eq_top {G : Set (MvPolynomial σ ℂ)}
    (hG : ∀ (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (x : Matrix.ToLieAlgebra ℂ
        C.cartan),
      ∀ f : MvPolynomial σ ℂ,
      (∀ X : n, expEval ρ h X f = φ (expAd (X : Matrix.ToLieAlgebra ℂ C.cartan) x)) → f ∈ G) :
    Algebra.adjoin ℂ G = ⊤ := by
  have := C.finiteDimensional_lieAlgebra hC
  obtain ⟨M, hM⟩ := C.exists_words_adIncl_eq_zero hC hn (h := h) (b := b)
  refine adjoin_coefficient_eq_top hdeg hpos hδ (C.adIncl n)
    ((C.ad_injective hC).comp Subtype.coe_injective) hM fun φ x => ?_
  obtain ⟨f, hf, -⟩ := C.exists_coefficientPolynomial hC hn hpos hdeg hδ φ x
  refine ⟨f, hG φ x f hf, fun X => (hf X).trans ?_⟩
  have hp : LieAlgebra.ad ℂ _ (X : Matrix.ToLieAlgebra ℂ C.cartan) ^ (M + 1) = 0 :=
    pow_eq_zero_of_words hpos (C.adIncl n) hM (Nat.lt_succ_self M) X
  rw [expAd_apply hp]
  rfl

end OneSide

/-! ### Weight functionals -/

omit [Fintype I] in
/-- A torus element multiplies a functional supported on one root space by a character. -/
theorem apply_torusAut_of_support {ν : I →₀ ℤ}
    {φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hφ : ∀ γ, γ ≠ ν → ∀ z ∈ C.rootSpace γ, φ z = 0) (c : I → ℂˣ)
    (z : Matrix.ToLieAlgebra ℂ C.cartan) :
    φ (C.torusAut c z) = (torusCharacter c ν : ℂ) * φ z := by
  refine LinearMap.congr_fun (C.linearMap_ext_rootSpace (f := φ ∘ₗ C.torusAut c)
    (g := (torusCharacter c ν : ℂ) • φ) fun γ y hy => ?_) z
  rw [LinearMap.comp_apply, C.torusAut_of_mem c hy, map_smul, LinearMap.smul_apply]
  rcases eq_or_ne γ ν with rfl | hne
  · rfl
  · rw [hφ γ hne y hy, smul_zero, smul_zero]

include hC in
/-- Every functional is a sum of functionals supported on one root space. -/
theorem dual_induction {p : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) → Prop}
    (mem : ∀ ν φ, (∀ γ, γ ≠ ν → ∀ z ∈ C.rootSpace γ, φ z = 0) → p φ) (zero : p 0)
    (add : ∀ φ ψ, p φ → p ψ → p (φ + ψ))
    (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) : p φ := by
  have := C.finiteDimensional_lieAlgebra hC
  obtain ⟨z, rfl⟩ : ∃ z, C.invariantForm hC z = φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1
      (fun x y e => C.ext_invariantForm hC fun t => LinearMap.congr_fun e t) φ
  refine C.rootSpace_induction (p := fun z => p (C.invariantForm hC z)) z (fun γ y hy => ?_)
    (by rwa [map_zero]) fun a a' ha ha' => by rw [map_add]; exact add _ _ ha ha'
  refine mem (-γ) _ fun δ hδ t ht => C.invariantForm_eq_zero hC hy ht fun e => hδ ?_
  exact eq_neg_of_add_eq_zero_right e

/-! ### The points -/

/-- The height. -/
abbrev posWeight (I : Type*) : (I →₀ ℤ) →+ ℤ :=
  Finsupp.degree

/-- The negative of the height. -/
abbrev negWeight (I : Type*) : (I →₀ ℤ) →+ ℤ :=
  -Finsupp.degree

include hC in
/-- `𝔫₊` has positive height. -/
theorem posNilradical_le_degreeFiltration :
    (CartanMatrix.posNilradical C.cartan).toSubmodule ≤ C.degreeFiltration (posWeight I) 1 :=
  (C.posNilradical_le_iSup hC).trans
    (iSup₂_le fun _ hγ => C.rootSpace_le_degreeFiltration (degree_pos hγ))

include hC in
/-- `𝔫₋` has negative height. -/
theorem negNilradical_le_degreeFiltration :
    (CartanMatrix.negNilradical C.cartan).toSubmodule ≤ C.degreeFiltration (negWeight I) 1 :=
  (C.negNilradical_le_iSup hC).trans (iSup₂_le fun γ hγ => C.rootSpace_le_degreeFiltration (by
    have := degree_pos (neg_pos.2 hγ)
    rw [map_neg] at this
    exact this))

/-- The point of `G*` with the parameters `(Y, c, X)`. -/
def dualGroupPoint
    (p : CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan) :
    CartanMatrix.dualGroup C.cartan :=
  ⟨(C.torusAut p.2.1 * expAd (p.2.2 : Matrix.ToLieAlgebra ℂ C.cartan),
    C.torusAut p.2.1⁻¹ * expAd (p.1 : Matrix.ToLieAlgebra ℂ C.cartan)), by
    obtain ⟨Y, c, X⟩ := p
    have hn := C.posNilradical_le_degreeFiltration hC
    have hm := C.negNilradical_le_degreeFiltration hC
    refine ⟨c, expAd (C.torusAut c X), C.torusAut c, expAd (C.torusAut c⁻¹ Y), C.torusAut c⁻¹,
      (C.isUnipotentElement_iff_exists hC hn).2 ⟨_, C.torusAut_mem_pos hC c X.2, rfl⟩,
      C.isTorusElement_torusAut c,
      (C.isUnipotentElement_iff_exists hC hm).2 ⟨_, C.torusAut_mem_neg hC c⁻¹ Y.2, rfl⟩,
      C.isTorusElement_torusAut c⁻¹, ?_⟩
    rw [C.torusAut_mul_expAd hC hn c X.2 (C.torusAut_mem_pos hC c X.2),
      C.torusAut_mul_expAd hC hm c⁻¹ Y.2 (C.torusAut_mem_neg hC c⁻¹ Y.2)]⟩

include hC in
/-- A unipotent element fixes `E i` up to terms invisible to a functional supported at the simple
root. -/
theorem apply_expAd_serreE {v : (I →₀ ℤ) →+ ℤ}
    {n : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hn : n.toSubmodule ≤ C.degreeFiltration v 1) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ n) (i : I) {φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hφ : ∀ γ, γ ≠ Finsupp.single i 1 → ∀ z ∈ C.rootSpace γ, φ z = 0) :
    φ (expAd x (CartanMatrix.serreE C.cartan i)) = φ (CartanMatrix.serreE C.cartan i) := by
  rw [← sub_eq_zero, ← map_sub]
  have h := C.expAd_sub_mem hC hn hx (C.rootSpace_le_degreeFiltration
    (le_refl (v (Finsupp.single i 1))) (C.serreE_mem_rootSpace i))
  refine LinearMap.mem_ker.1
    ((iSup₂_le fun γ hγ => ?_ : C.degreeFiltration v _ ≤ LinearMap.ker φ) h)
  refine fun z hz => LinearMap.mem_ker.2 (hφ γ (fun e => ?_) z hz)
  subst e
  omega

include hC in
/-- A functional supported at a simple root with the value one at `E i`. -/
theorem exists_dual_serreE (i : I) : ∃ φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
    (∀ γ, γ ≠ Finsupp.single i 1 → ∀ z ∈ C.rootSpace γ, φ z = 0) ∧
      φ (CartanMatrix.serreE C.cartan i) = 1 := by
  refine ⟨(C.d i : ℂ) • C.invariantForm hC (CartanMatrix.serreF C.cartan i),
    fun γ hγ z hz => ?_, ?_⟩
  · rw [LinearMap.smul_apply, C.invariantForm_eq_zero hC (C.serreF_mem_rootSpace i) hz
      (fun e => hγ ((neg_add_eq_zero.1 e).symm)), smul_zero]
  · rw [LinearMap.smul_apply, C.invariantForm_comm hC, C.invariantForm_E_F hC, if_pos rfl,
      smul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (C.d_pos i).ne')]

/-- **The parametrisation of `G*` is bijective.** -/
theorem bijective_dualGroupPoint : Function.Bijective (C.dualGroupPoint hC) := by
  have hn := C.posNilradical_le_degreeFiltration hC
  have hm := C.negNilradical_le_degreeFiltration hC
  constructor
  · rintro ⟨Y, c, X⟩ ⟨Y', c', X'⟩ hpq
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ congrArg Subtype.val hpq
    dsimp only at h1 h2
    have hc : c = c' := funext fun i => Units.ext <| by
      obtain ⟨φ, hφ, hφ1⟩ := C.exists_dual_serreE hC i
      have h := congrArg (fun g : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) =>
        φ (g (CartanMatrix.serreE C.cartan i))) h1
      simpa only [Module.End.mul_apply, C.apply_torusAut_of_support hφ,
        C.apply_expAd_serreE hC hn X.2 i hφ, C.apply_expAd_serreE hC hn X'.2 i hφ, hφ1,
        torusCharacter_single, mul_one] using h
    subst hc
    have hX : X = X' := Subtype.ext <| C.expAd_injective hC hn X.2 X'.2 <| by
      simpa only [← mul_assoc, (C.torusAut_mul_inv c).2, one_mul] using
        congrArg (fun g => C.torusAut c⁻¹ * g) h1
    have hY : Y = Y' := Subtype.ext <| C.expAd_injective hC hm Y.2 Y'.2 <| by
      simpa only [← mul_assoc, (C.torusAut_mul_inv c).1, one_mul] using
        congrArg (fun g => C.torusAut c * g) h2
    rw [hX, hY]
  · rintro ⟨p, c, u, t, v, t', hu, ht, hv, ht', rfl⟩
    obtain ⟨x, hx, rfl⟩ := (C.isUnipotentElement_iff_exists hC hn).1 hu
    obtain ⟨y, hy, rfl⟩ := (C.isUnipotentElement_iff_exists hC hm).1 hv
    have hx' := C.torusAut_mem_pos hC c⁻¹ hx
    have hy' := C.torusAut_mem_neg hC c hy
    have ex : C.torusAut c (C.torusAut c⁻¹ x) = x :=
      LinearMap.congr_fun (C.torusAut_mul_inv c).1 x
    have ey : C.torusAut c⁻¹ (C.torusAut c y) = y :=
      LinearMap.congr_fun (C.torusAut_mul_inv c).2 y
    refine ⟨(⟨_, hy'⟩, c, ⟨_, hx'⟩), Subtype.ext (Prod.ext ?_ ?_)⟩
    · change C.torusAut c * expAd (C.torusAut c⁻¹ x) = expAd x * t
      rw [C.eq_torusAut ht, C.torusAut_mul_expAd hC hn c hx' (ex.symm ▸ hx), ex]
    · change C.torusAut c⁻¹ * expAd (C.torusAut c y) = expAd y * t'
      rw [show t' = C.torusAut c⁻¹ from C.eq_torusAut ht',
        C.torusAut_mul_expAd hC hm c⁻¹ hy' (ey.symm ▸ hy), ey]

section Functions

/-! ### Evaluation of Laurent polynomials -/

variable {τ σ : Type*} [Fintype τ] [Fintype σ] {k : τ → ℕ} {h : σ → ℕ}
  {bm : Module.Basis τ ℂ (CartanMatrix.negNilradical C.cartan)}
  {bp : Module.Basis σ ℂ (CartanMatrix.posNilradical C.cartan)}
  (ρm : CartanMatrix.negNilradical C.cartan →ₗ⁅ℂ⁆
    Derivation ℂ (MvPolynomial τ ℂ) (MvPolynomial τ ℂ))
  (ρp : CartanMatrix.posNilradical C.cartan →ₗ⁅ℂ⁆
    Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))

variable (k h) in
/-- The value of a monomial at the parameters `(Y, c, X)`. -/
def monomialValue : Multiplicative ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) →*
    (CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan → ℂ)
    where
  toFun s p := (∏ j, expEval ρm k p.1 (X j) ^ s.toAdd.1 j) *
    ((torusCharacter p.2.1 s.toAdd.2.1 : ℂˣ) : ℂ) *
      ∏ j, expEval ρp h p.2.2 (X j) ^ s.toAdd.2.2 j
  map_one' := by funext p; simp [torusCharacter_zero]
  map_mul' s t := by
    funext p
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.mul_apply, pow_add,
      Finset.prod_mul_distrib, torusCharacter_add, Units.val_mul]
    ring

variable (k h) in
/-- Evaluation of a Laurent polynomial at the parameters. -/
def laurentEval : AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) →ₐ[ℂ]
    (CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan → ℂ) :=
  AddMonoidAlgebra.lift ℂ _ _ (C.monomialValue k h ρm ρp)

omit [Fintype I] in
/-- The value of a monomial. -/
theorem laurentEval_single (s : (τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) (r : ℂ)
    (p : CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan) :
    C.laurentEval k h ρm ρp (AddMonoidAlgebra.single s r) p =
      r * ((∏ j, expEval ρm k p.1 (X j) ^ s.1 j) * ((torusCharacter p.2.1 s.2.1 : ℂˣ) : ℂ) *
        ∏ j, expEval ρp h p.2.2 (X j) ^ s.2.2 j) := by
  rw [laurentEval, AddMonoidAlgebra.lift_single]
  rfl

variable [DecidableEq τ] [DecidableEq σ]

variable (τ σ I) in
/-- The polynomials in the coordinates of `X`, as Laurent polynomials. -/
def inclPos : MvPolynomial σ ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) :=
  aeval fun j => AddMonoidAlgebra.single (0, 0, Pi.single j 1) 1

variable (τ σ I) in
/-- The polynomials in the coordinates of `Y`, as Laurent polynomials. -/
def inclNeg : MvPolynomial τ ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) :=
  aeval fun j => AddMonoidAlgebra.single (Pi.single j 1, 0, 0) 1

omit [Fintype I] [DecidableEq τ] in
/-- The value of a polynomial in `X`. -/
theorem laurentEval_inclPos (f : MvPolynomial σ ℂ)
    (p : CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan) :
    C.laurentEval k h ρm ρp (inclPos I τ σ f) p = expEval ρp h p.2.2 f := by
  have he : ((Pi.evalAlgHom ℂ _ p).comp (C.laurentEval k h ρm ρp)).comp (inclPos I τ σ) =
      expEval ρp h p.2.2 := algHom_ext fun j => by
    simp [inclPos, laurentEval_single, torusCharacter_zero, Pi.single_apply, pow_ite,
      Finset.prod_ite_eq']
  exact DFunLike.congr_fun he f

omit [Fintype I] [DecidableEq σ] in
/-- The value of a polynomial in `Y`. -/
theorem laurentEval_inclNeg (f : MvPolynomial τ ℂ)
    (p : CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan) :
    C.laurentEval k h ρm ρp (inclNeg I τ σ f) p = expEval ρm k p.1 f := by
  have he : ((Pi.evalAlgHom ℂ _ p).comp (C.laurentEval k h ρm ρp)).comp (inclNeg I τ σ) =
      expEval ρm k p.1 := algHom_ext fun j => by
    simp [inclNeg, laurentEval_single, torusCharacter_zero, Pi.single_apply, pow_ite,
      Finset.prod_ite_eq']
  exact DFunLike.congr_fun he f

omit [DecidableEq I] [Fintype I] in
/-- The monomials are the products of the monomials of the three kinds. -/
theorem single_mem_of_generators
    {T : Subalgebra ℂ (AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)))}
    (hc : ∀ μ, AddMonoidAlgebra.single (0, μ, 0) 1 ∈ T)
    (hy : ∀ f, inclNeg I τ σ f ∈ T) (hx : ∀ f, inclPos I τ σ f ∈ T) : T = ⊤ := by
  refine eq_top_iff.2 fun f hf => ?_
  clear hf
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact zero_mem T
  | add a a' ha ha' => exact add_mem ha ha'
  | single s r =>
    obtain ⟨a, μ, a'⟩ := s
    have hy' : inclNeg I τ σ (∏ j, X j ^ a j) = AddMonoidAlgebra.single (a, 0, 0) 1 := by
      simp only [inclNeg, map_prod, map_pow, aeval_X, AddMonoidAlgebra.single_pow, one_pow]
      rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
      congr 1
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have hx' : inclPos I τ σ (∏ j, X j ^ a' j) = AddMonoidAlgebra.single (0, 0, a') 1 := by
      simp only [inclPos, map_prod, map_pow, aeval_X, AddMonoidAlgebra.single_pow, one_pow]
      rw [AddMonoidAlgebra.prod_single, Finset.prod_const_one]
      congr 1
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have hs : (AddMonoidAlgebra.single (a, μ, a') r :
        AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ))) =
        r • (AddMonoidAlgebra.single (a, 0, 0) 1 * AddMonoidAlgebra.single (0, μ, 0) 1 *
          AddMonoidAlgebra.single (0, 0, a') 1) := by
      simp [AddMonoidAlgebra.single_mul_single]
    rw [hs, ← hy', ← hx']
    exact T.smul_mem (mul_mem (mul_mem (hy _) (hc μ)) (hx _)) r

variable (hkdeg : ∀ i j, ∀ a ∈ (ρm (bm i) (X j)).support, Finsupp.weight k a + k i ≤ k j)
  (hkpos : ∀ i, 0 < k i)
  (hkδ : ∀ i j, constantCoeff (ρm (bm i) (X j)) = if i = j then 1 else 0)
  (hdeg : ∀ i j, ∀ a ∈ (ρp (bp i) (X j)).support, Finsupp.weight h a + h i ≤ h j)
  (hpos : ∀ i, 0 < h i)
  (hδ : ∀ i j, constantCoeff (ρp (bp i) (X j)) = if i = j then 1 else 0)

include hkdeg hkpos hkδ hdeg hpos hδ

omit [Fintype I] in
/-- A Laurent polynomial is determined by its values. -/
theorem injective_laurentEval : Function.Injective (C.laurentEval k h ρm ρp) := by
  classical
  have hYX : ∀ (v : τ → ℂ) (c : I → ℂˣ) (u : σ → ℂ), ∃ p :
      CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan,
      (∀ j, expEval ρm k p.1 (X j) = v j) ∧ p.2.1 = c ∧
        ∀ j, expEval ρp h p.2.2 (X j) = u j := fun v c u => by
    obtain ⟨Y, hY⟩ := (bijective_expEval hkdeg hkpos hkδ).2 (aeval v)
    obtain ⟨X', hX⟩ := (bijective_expEval hdeg hpos hδ).2 (aeval u)
    exact ⟨(Y, c, X'), fun j => by rw [hY, aeval_X], rfl, fun j => by rw [hX, aeval_X]⟩
  let χ : (τ → ℕ) × (I →₀ ℤ) × (σ → ℕ) → ((τ → ℂ) × (I → ℂˣ) × (σ → ℂ)) →* ℂ := fun s =>
    { toFun := fun q => (∏ j, q.1 j ^ s.1 j) * ((torusCharacter q.2.1 s.2.1 : ℂˣ) : ℂ) *
        ∏ j, q.2.2 j ^ s.2.2 j
      map_one' := by simp [torusCharacter]
      map_mul' := fun q q' => by
        simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, mul_pow, Finset.prod_mul_distrib,
          torusCharacter, mul_zpow, Finsupp.prod_mul, Units.val_mul]
        ring }
  have hχ : Function.Injective χ := fun s s' e => by
    have htwo : ∀ m m' : ℕ, (2 : ℂ) ^ m = 2 ^ m' → m = m' := fun m m' e' => by
      have : ((2 ^ m : ℕ) : ℂ) = ((2 ^ m' : ℕ) : ℂ) := by push_cast; exact e'
      exact Nat.pow_right_injective le_rfl (Nat.cast_injective this)
    refine Prod.ext (funext fun j => ?_) (Prod.ext (Finsupp.ext fun i => ?_) (funext fun j => ?_))
    · exact htwo _ _ (by simpa [χ, Pi.single_apply, Function.update_apply, torusCharacter,
        ite_pow, Finset.prod_ite_eq'] using
        DFunLike.congr_fun e (Function.update (1 : τ → ℂ) j 2, 1, 1))
    · have h2 := DFunLike.congr_fun e
        ((1, Function.update 1 i (Units.mk0 2 two_ne_zero), 1) :
          (τ → ℂ) × (I → ℂˣ) × (σ → ℂ))
      have hu : ∀ μ : I →₀ ℤ, torusCharacter (Function.update (1 : I → ℂˣ) i
          (Units.mk0 2 two_ne_zero)) μ = Units.mk0 2 two_ne_zero ^ μ i := fun μ => by
        rw [torusCharacter, Finsupp.prod, Finset.prod_eq_single i]
        · simp
        · intro b _ hb
          simp [Function.update_of_ne hb]
        · intro hi
          simp [Finsupp.notMem_support_iff.1 hi]
      simp [χ, hu] at h2
      exact (zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num))
        (Complex.ofReal_injective (by push_cast; exact h2))
    · exact htwo _ _ (by simpa [χ, Pi.single_apply, Function.update_apply, torusCharacter,
        ite_pow, Finset.prod_ite_eq'] using
        DFunLike.congr_fun e (1, 1, Function.update (1 : σ → ℂ) j 2))
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have hli := (linearIndependent_monoidHom ((τ → ℂ) × (I → ℂˣ) × (σ → ℂ)) ℂ).comp χ hχ
  have hsum : Finsupp.linearCombination ℂ
      (fun s => (χ s : ((τ → ℂ) × (I → ℂˣ) × (σ → ℂ)) → ℂ))
      (AddMonoidAlgebra.coeffLinearEquiv ℂ f) = 0 := by
    funext q
    obtain ⟨p, hp1, hp2, hp3⟩ := hYX q.1 q.2.1 q.2.2
    have := congrFun hf p
    rw [Pi.zero_apply] at this ⊢
    rw [← this]
    clear hf this
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [map_add, Pi.add_apply, ha, ha']
    | single s r =>
      rw [laurentEval_single C ρm ρp]
      simp [χ, hp1, hp2, hp3]
  have := linearIndependent_iff.1 hli _ hsum
  simpa using this

/-! ### The regular functions -/

/-- The Laurent polynomials as functions on `G*`. -/
def laurentFunctions :
    AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) →ₐ[ℂ]
      (CartanMatrix.dualGroup C.cartan → ℂ) :=
  (AlgHom.ofLinearMap
    (LinearMap.funLeft ℂ ℂ (Equiv.ofBijective _ (C.bijective_dualGroupPoint hC)).symm) rfl
      fun _ _ => rfl).comp (C.laurentEval k h ρm ρp)

omit hkdeg hkpos hkδ hdeg hpos hδ [DecidableEq τ] [DecidableEq σ] in
/-- The value at a point of given parameters. -/
theorem laurentFunctions_apply_point (f : AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)))
    (p : CartanMatrix.negNilradical C.cartan × (I → ℂˣ) × CartanMatrix.posNilradical C.cartan) :
    C.laurentFunctions hC (k := k) (h := h) ρm ρp f (C.dualGroupPoint hC p) =
      C.laurentEval k h ρm ρp f p :=
  congrArg (C.laurentEval k h ρm ρp f)
    ((Equiv.ofBijective _ (C.bijective_dualGroupPoint hC)).symm_apply_apply p)

omit hkdeg hkpos hkδ hdeg hpos hδ [DecidableEq τ] in
/-- A coefficient of the first factor, supported at `ν`, is `c ^ ν` times a polynomial in `X`. -/
theorem laurentFunctions_pos {ν : I →₀ ℤ}
    {φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hφ : ∀ γ, γ ≠ ν → ∀ z ∈ C.rootSpace γ, φ z = 0) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    {f : MvPolynomial σ ℂ} (hf : ∀ X : CartanMatrix.posNilradical C.cartan,
      expEval ρp h X f = φ (expAd (X : Matrix.ToLieAlgebra ℂ C.cartan) x)) :
    C.laurentFunctions hC (k := k) (h := h) ρm ρp
        (AddMonoidAlgebra.single (0, ν, 0) 1 * inclPos I τ σ f) =
      CartanMatrix.dualGroupCoefficient C.cartan 0 φ x := by
  funext q
  obtain ⟨p, rfl⟩ := (C.bijective_dualGroupPoint hC).2 q
  rw [C.laurentFunctions_apply_point hC ρm ρp, map_mul, Pi.mul_apply,
    laurentEval_single C ρm ρp, laurentEval_inclPos C ρm ρp, hf]
  simp only [CartanMatrix.dualGroupCoefficient, CartanMatrix.dualGroupComponent, if_true,
    dualGroupPoint, Module.End.mul_apply, C.apply_torusAut_of_support hφ, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, one_mul, mul_one]

omit hkdeg hkpos hkδ hdeg hpos hδ [DecidableEq σ] in
/-- A coefficient of the second factor, supported at `ν`, is `c ^ (-ν)` times a polynomial in
`Y`. -/
theorem laurentFunctions_neg {ν : I →₀ ℤ}
    {φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hφ : ∀ γ, γ ≠ ν → ∀ z ∈ C.rootSpace γ, φ z = 0) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    {f : MvPolynomial τ ℂ} (hf : ∀ Y : CartanMatrix.negNilradical C.cartan,
      expEval ρm k Y f = φ (expAd (Y : Matrix.ToLieAlgebra ℂ C.cartan) x)) :
    C.laurentFunctions hC (k := k) (h := h) ρm ρp
        (AddMonoidAlgebra.single (0, -ν, 0) 1 * inclNeg I τ σ f) =
      CartanMatrix.dualGroupCoefficient C.cartan 1 φ x := by
  funext q
  obtain ⟨p, rfl⟩ := (C.bijective_dualGroupPoint hC).2 q
  have hinv : torusCharacter p.2.1⁻¹ ν = torusCharacter p.2.1 (-ν) := by
    rw [torusCharacter_neg]
    simp [torusCharacter, Finsupp.prod]
  rw [C.laurentFunctions_apply_point hC ρm ρp, map_mul, Pi.mul_apply,
    laurentEval_single C ρm ρp, laurentEval_inclNeg C ρm ρp, hf]
  simp only [CartanMatrix.dualGroupCoefficient, CartanMatrix.dualGroupComponent, one_ne_zero,
    if_false, dualGroupPoint, Module.End.mul_apply, C.apply_torusAut_of_support hφ, hinv,
    Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul, mul_one]

/-- The regular functions are the Laurent polynomials. -/
theorem range_laurentFunctions :
    (C.laurentFunctions hC (k := k) (h := h) ρm ρp).range =
      CartanMatrix.dualGroupFunctions C.cartan := by
  have hn := C.posNilradical_le_degreeFiltration hC
  have hm := C.negNilradical_le_degreeFiltration hC
  apply le_antisymm
  · set T := (CartanMatrix.dualGroupFunctions C.cartan).comap
      (C.laurentFunctions hC (k := k) (h := h) ρm ρp) with hT
    suffices htop : T = ⊤ by
      rintro _ ⟨f, rfl⟩
      have : f ∈ T := htop ▸ Algebra.mem_top
      exact this
    have hone : ∀ i, AddMonoidAlgebra.single (0, Finsupp.single i (1 : ℤ), 0) (1 : ℂ) ∈ T ∧
        AddMonoidAlgebra.single (0, -Finsupp.single i (1 : ℤ), 0) (1 : ℂ) ∈ T := fun i => by
      obtain ⟨φ, hφ, hφ1⟩ := C.exists_dual_serreE hC i
      have e0 := C.laurentFunctions_pos hC (k := k) (h := h) ρm ρp hφ (f := 1)
        (x := CartanMatrix.serreE C.cartan i) fun X => by
          rw [map_one, C.apply_expAd_serreE hC hn X.2 i hφ, hφ1]
      have e1 := C.laurentFunctions_neg hC (k := k) (h := h) ρm ρp hφ (f := 1)
        (x := CartanMatrix.serreE C.cartan i) fun Y => by
          rw [map_one, C.apply_expAd_serreE hC hm Y.2 i hφ, hφ1]
      rw [map_one, mul_one] at e0 e1
      constructor <;> rw [hT, Subalgebra.mem_comap]
      · rw [e0]
        exact CartanMatrix.dualGroupCoefficient_mem _ _ _ _
      · rw [e1]
        exact CartanMatrix.dualGroupCoefficient_mem _ _ _ _
    have hμ : ∀ μ : I →₀ ℤ, AddMonoidAlgebra.single (0, μ, 0) (1 : ℂ) ∈ T := fun μ => by
      induction μ using Finsupp.induction with
      | zero => exact T.one_mem
      | single_add i m μ _ _ ih =>
        have : AddMonoidAlgebra.single (0, Finsupp.single i m + μ, 0) (1 : ℂ) =
            AddMonoidAlgebra.single ((0 : τ → ℕ), Finsupp.single i m, (0 : σ → ℕ)) (1 : ℂ) *
              AddMonoidAlgebra.single (0, μ, 0) 1 := by
          simp [AddMonoidAlgebra.single_mul_single]
        rw [this]
        refine mul_mem ?_ ih
        rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
        · have : AddMonoidAlgebra.single ((0 : τ → ℕ), Finsupp.single i (j : ℤ), (0 : σ → ℕ))
              (1 : ℂ) = AddMonoidAlgebra.single (0, Finsupp.single i (1 : ℤ), 0) 1 ^ j := by
            simp [AddMonoidAlgebra.single_pow, Finsupp.smul_single]
          rw [this]
          exact pow_mem (hone i).1 j
        · have : AddMonoidAlgebra.single ((0 : τ → ℕ), Finsupp.single i (-(j : ℤ)), (0 : σ → ℕ))
              (1 : ℂ) = AddMonoidAlgebra.single (0, -Finsupp.single i (1 : ℤ), 0) 1 ^ j := by
            simp [AddMonoidAlgebra.single_pow, Finsupp.smul_single]
          rw [this]
          exact pow_mem (hone i).2 j
    have hinv : ∀ ν : I →₀ ℤ, (AddMonoidAlgebra.single ((0 : τ → ℕ), ν, (0 : σ → ℕ)) (1 : ℂ)) *
        AddMonoidAlgebra.single (0, -ν, 0) 1 = 1 := fun ν => by
      simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
      rfl
    refine single_mem_of_generators hμ (fun f => ?_) fun f => ?_
    · refine (?_ : (T.comap (inclNeg I τ σ)) = ⊤).ge Algebra.mem_top
      rw [← Algebra.adjoin_eq (T.comap (inclNeg I τ σ))]
      refine C.adjoin_coefficientPolynomial_eq_top hC hm hkpos hkdeg hkδ fun φ x => ?_
      refine C.dual_induction hC (p := fun φ => ∀ f, (∀ Y : CartanMatrix.negNilradical C.cartan,
        expEval ρm k Y f = φ (expAd (Y : Matrix.ToLieAlgebra ℂ C.cartan) x)) →
          inclNeg I τ σ f ∈ T) ?_ ?_ ?_ φ
      · intro ν φ hφ f hf
        rw [← one_mul (inclNeg I τ σ f), ← hinv ν, mul_assoc]
        refine mul_mem (hμ ν) ?_
        rw [hT, Subalgebra.mem_comap, C.laurentFunctions_neg hC ρm ρp hφ hf]
        exact CartanMatrix.dualGroupCoefficient_mem _ _ _ _
      · intro f hf
        rw [injective_evalHom hkdeg hkpos hkδ (a₁ := f) (a₂ := 0)
          (funext fun Y => (hf Y).trans (by simp)), map_zero]
        exact zero_mem T
      · intro φ ψ ihφ ihψ f hf
        obtain ⟨g, hg, -⟩ := C.exists_coefficientPolynomial hC hm hkpos hkdeg hkδ φ x
        rw [← add_sub_cancel g f, map_add]
        refine add_mem (ihφ g hg) (ihψ _ fun Y => ?_)
        rw [map_sub, hf, hg, LinearMap.add_apply, add_sub_cancel_left]
    · refine (?_ : (T.comap (inclPos I τ σ)) = ⊤).ge Algebra.mem_top
      rw [← Algebra.adjoin_eq (T.comap (inclPos I τ σ))]
      refine C.adjoin_coefficientPolynomial_eq_top hC hn hpos hdeg hδ fun φ x => ?_
      refine C.dual_induction hC (p := fun φ => ∀ f, (∀ X : CartanMatrix.posNilradical C.cartan,
        expEval ρp h X f = φ (expAd (X : Matrix.ToLieAlgebra ℂ C.cartan) x)) →
          inclPos I τ σ f ∈ T) ?_ ?_ ?_ φ
      · intro ν φ hφ f hf
        rw [← one_mul (inclPos I τ σ f), ← hinv ν,
          mul_comm (AddMonoidAlgebra.single ((0 : τ → ℕ), ν, (0 : σ → ℕ)) (1 : ℂ)), mul_assoc]
        refine mul_mem (hμ (-ν)) ?_
        rw [hT, Subalgebra.mem_comap, C.laurentFunctions_pos hC ρm ρp hφ hf]
        exact CartanMatrix.dualGroupCoefficient_mem _ _ _ _
      · intro f hf
        rw [injective_evalHom hdeg hpos hδ (a₁ := f) (a₂ := 0)
          (funext fun X => (hf X).trans (by simp)), map_zero]
        exact zero_mem T
      · intro φ ψ ihφ ihψ f hf
        obtain ⟨g, hg, -⟩ := C.exists_coefficientPolynomial hC hn hpos hdeg hδ φ x
        rw [← add_sub_cancel g f, map_add]
        refine add_mem (ihφ g hg) (ihψ _ fun Y => ?_)
        rw [map_sub, hf, hg, LinearMap.add_apply, add_sub_cancel_left]
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨s, φ, x, rfl⟩
    refine C.dual_induction hC (p := fun φ => CartanMatrix.dualGroupCoefficient C.cartan s φ x ∈
      (C.laurentFunctions hC (k := k) (h := h) ρm ρp).range) ?_ ?_ ?_ φ
    · intro ν φ hφ
      fin_cases s
      · obtain ⟨f, hf, -⟩ := C.exists_coefficientPolynomial hC hn hpos hdeg hδ φ x
        exact ⟨_, C.laurentFunctions_pos hC ρm ρp hφ hf⟩
      · obtain ⟨f, hf, -⟩ := C.exists_coefficientPolynomial hC hm hkpos hkdeg hkδ φ x
        exact ⟨_, C.laurentFunctions_neg hC ρm ρp hφ hf⟩
    · exact zero_mem _
    · exact fun φ ψ hφ hψ => add_mem hφ hψ

/-- **The regular functions on `G*` are the Laurent polynomials in its coordinates.** -/
def functionsEquiv : CartanMatrix.dualGroupFunctions C.cartan ≃ₐ[ℂ]
    AddMonoidAlgebra ℂ ((τ → ℕ) × (I →₀ ℤ) × (σ → ℕ)) :=
  ((AlgEquiv.ofInjective (C.laurentFunctions hC (k := k) (h := h) ρm ρp)
    ((LinearMap.funLeft_injective_of_surjective ℂ ℂ _ (Equiv.surjective _)).comp
      (C.injective_laurentEval ρm ρp hkdeg hkpos hkδ hdeg hpos hδ))).trans
    (Subalgebra.equivOfEq _ _
      (C.range_laurentFunctions hC ρm ρp hkdeg hkpos hkδ hdeg hpos hδ))).symm

/-- The Laurent polynomial of a coefficient of the first factor. -/
theorem functionsEquiv_coefficient_zero {ν : I →₀ ℤ}
    {φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hφ : ∀ γ, γ ≠ ν → ∀ z ∈ C.rootSpace γ, φ z = 0) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    {f : MvPolynomial σ ℂ} (hf : ∀ X : CartanMatrix.posNilradical C.cartan,
      expEval ρp h X f = φ (expAd (X : Matrix.ToLieAlgebra ℂ C.cartan) x)) :
    C.functionsEquiv hC ρm ρp hkdeg hkpos hkδ hdeg hpos hδ
        ⟨_, CartanMatrix.dualGroupCoefficient_mem C.cartan 0 φ x⟩ =
      AddMonoidAlgebra.single (0, ν, 0) 1 * inclPos I τ σ f := by
  rw [← AlgEquiv.eq_symm_apply]
  exact Subtype.ext (C.laurentFunctions_pos hC ρm ρp hφ hf).symm

/-- The Laurent polynomial of a coefficient of the second factor. -/
theorem functionsEquiv_coefficient_one {ν : I →₀ ℤ}
    {φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hφ : ∀ γ, γ ≠ ν → ∀ z ∈ C.rootSpace γ, φ z = 0) {x : Matrix.ToLieAlgebra ℂ C.cartan}
    {f : MvPolynomial τ ℂ} (hf : ∀ Y : CartanMatrix.negNilradical C.cartan,
      expEval ρm k Y f = φ (expAd (Y : Matrix.ToLieAlgebra ℂ C.cartan) x)) :
    C.functionsEquiv hC ρm ρp hkdeg hkpos hkδ hdeg hpos hδ
        ⟨_, CartanMatrix.dualGroupCoefficient_mem C.cartan 1 φ x⟩ =
      AddMonoidAlgebra.single (0, -ν, 0) 1 * inclNeg I τ σ f := by
  rw [← AlgEquiv.eq_symm_apply]
  exact Subtype.ext (C.laurentFunctions_neg hC ρm ρp hφ hf).symm

end Functions

end QuantumGroup.CartanDatum

end
