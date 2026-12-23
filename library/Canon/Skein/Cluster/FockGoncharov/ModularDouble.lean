import Canon.Skein.Cluster.FockGoncharov.QuantumTorus
import Canon.Skein.Cluster.QuantumEnsemble.Schwartz
import Mathlib.LinearAlgebra.TensorProduct.Opposite

noncomputable section
open MeasureTheory LinearMap.BilinForm.QuantumTorus
open scoped TensorProduct

/-- The elements `x` and `y` of an algebra `A` over `R` are **`q`-commuting**, for the unit `u`
of `R`, when `x * y = u ^ n • (y * x)` for some integer `n`.  In the source `R` is the ring
`ℤ[q^{±1/8}]` of Laurent polynomials in a formal variable `q^{1/8}` and `u` is `q^{1/8}`, so
that the relation reads `x y = q^C y x` for the rational number `C = n / 8`, a *commutation
coefficient* of the pair.  The coefficient need not be unique: when `x y = y x = 0`, every
integer `n` serves.

See more: le-quantum-teichmuller-trace-map p.4
Convention: `R` may be any commutative semiring and `u` any unit of it, the exponent being the integer `n = 8 C`; the source has `R = ℤ[q^{±1/8}]` and `u = q^{1/8}` -/
def QCommute {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (u : Rˣ) (x y : A) :
    Prop :=
  ∃ n : ℤ, x * y = (↑(u ^ n) : R) • (y * x)

namespace LinearMap.BilinForm.QuantumTorus
variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E]

/-- The elements of the quantum torus with the weight `ξ`: those that the generator at any vector `e`
multiplies by `ω ^ (2 * ξ e)` when it passes them. -/
def weightSpace (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (ξ : Module.Dual ℤ E) :
    Submodule R (QuantumTorus R ω B) where
  carrier := {z | ∀ e, monomial R ω B e * z = (↑(ω ^ (2 * ξ e)) : R) • (z * monomial R ω B e)}
  add_mem' {a b} ha hb e := by rw [mul_add, add_mul, smul_add, ha e, hb e]
  zero_mem' e := by rw [mul_zero, zero_mul, smul_zero]
  smul_mem' c z hz e := by rw [mul_smul_comm, hz e, smul_mul_assoc, smul_comm]

@[simp] theorem mem_weightSpace {ω : Rˣ} {B : LinearMap.BilinForm ℤ E} {ξ : Module.Dual ℤ E}
    {z : QuantumTorus R ω B} : z ∈ weightSpace ω B ξ ↔
      ∀ e, monomial R ω B e * z = (↑(ω ^ (2 * ξ e)) : R) • (z * monomial R ω B e) := Iff.rfl
end LinearMap.BilinForm.QuantumTorus

namespace LinearMap.BilinForm
open ClusterAlgebra
variable {E : Type*} [AddCommGroup E]

/-- The vectors of the lattice `E` against which the form `B / N` is integral.  They are all of `E`
when the form has integral values. -/
abbrev dualLattice (N : ℕ+) (B : LinearMap.BilinForm ℤ E) : Submodule ℤ E :=
  AddSubgroup.toIntSubmodule (B.leftKernelMod N)

/-- The **modular double** of the lattice `E` with the form `B / N`: the tensor product of its
quantum torus at `q = exp(π i ħ)` with the quantum torus at `q∨ = exp(π i / ħ)` of the vectors
against which the form is integral.  The source takes the whole lattice in both factors; the two
agree when the form is integral, and for another form the operators by which the source lets the
two factors act do not commute. -/
abbrev ModularDouble (ħ : ℂ) (N : ℕ+) (B : LinearMap.BilinForm ℤ E) : Type _ :=
  QuantumTorus ℂ (modularParameter ħ (N : ℕ)) B ⊗[ℂ]
    QuantumTorus ℂ (modularParameter ħ⁻¹ (N : ℕ)) (B.restrict (dualLattice N B))

namespace ModularDouble
variable (ħ : ℂ) (N : ℕ+) (B : LinearMap.BilinForm ℤ E)

/-- The generator of the first factor at the vector `v`. -/
def X (v : E) : ModularDouble ħ N B := monomial ℂ _ B v ⊗ₜ 1

/-- The generator of the second factor at the vector `w`. -/
def dualX (w : dualLattice N B) : ModularDouble ħ N B :=
  1 ⊗ₜ monomial ℂ _ (B.restrict (dualLattice N B)) w

/-- The bar involution of a quantum torus over `ℂ` is conjugate-linear. -/
theorem bar_smul {F : Type*} [AddCommGroup F] {C : LinearMap.BilinForm ℤ F} {ω : ℂˣ}
    (hω : starRingEnd ℂ ω = ↑ω⁻¹) (hC : ∀ a b, C b a = -C a b) (c : ℂ)
    (z : QuantumTorus ℂ ω C) :
    bar (starRingEnd ℂ) hω hC (c • z) = starRingEnd ℂ c • bar (starRingEnd ℂ) hω hC z := by
  have ha : bar (starRingEnd ℂ) hω hC (algebraMap ℂ _ c) =
      MulOpposite.op (algebraMap ℂ _ (starRingEnd ℂ c)) := by
    let _ : Algebra ℂ (QuantumTorus ℂ ω C)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
    have h : algebraMap ℂ (QuantumTorus ℂ ω C) c =
        RingQuot.mkRingHom _ (algebraMap ℂ (FreeAlgebra ℂ F) c) := by
      rw [← RingQuot.mkAlgHom_coe ℂ]; exact (AlgHom.commutes _ c).symm
    conv_lhs => rw [h, bar, RingQuot.lift_mkRingHom_apply]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
    rfl
  rw [Algebra.smul_def, map_mul, ha]
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul, MulOpposite.unop_smul, MulOpposite.unop_op, Algebra.smul_def,
    Algebra.commutes]

/-- For real `ħ`, the conjugate-linear anti-automorphism of the modular double that fixes the
generators of both factors. -/
def star (ħ : ℝ) (N : ℕ+) (B : LinearMap.BilinForm ℤ E) (hB : ∀ a b, B b a = -B a b) :
    ModularDouble (ħ : ℂ) N B →+* (ModularDouble (ħ : ℂ) N B)ᵐᵒᵖ :=
  have hconj : ∀ (t : ℝ) (D : ℤ),
      starRingEnd ℂ (modularParameter t D) = ↑(modularParameter t D)⁻¹ := fun t D => by
    simp only [modularParameter, Units.val_inv_eq_inv_val, Units.val_mk0, ← Complex.exp_conj,
      ← Complex.exp_neg, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring_nf
  have h₂ : starRingEnd ℂ (modularParameter (ħ : ℂ)⁻¹ (N : ℕ)) =
      ↑(modularParameter (ħ : ℂ)⁻¹ (N : ℕ))⁻¹ := by
    rw [← Complex.ofReal_inv]; exact hconj ħ⁻¹ (N : ℕ)
  have hB' : ∀ a b, B.restrict (dualLattice N B) b a = -B.restrict (dualLattice N B) a b :=
    fun a b => hB a b
  let σ₁ := bar (starRingEnd ℂ) (hconj ħ (N : ℕ)) hB
  let σ₂ := bar (starRingEnd ℂ) h₂ hB'
  let F := TensorProduct.map (R := ℂ) (R₂ := ℂ) (σ₁₂ := starRingEnd ℂ)
    { toFun := σ₁, map_add' := map_add σ₁, map_smul' := bar_smul (hconj ħ (N : ℕ)) hB }
    { toFun := σ₂, map_add' := map_add σ₂, map_smul' := bar_smul h₂ hB' }
  let G : ModularDouble (ħ : ℂ) N B →+* (QuantumTorus ℂ (modularParameter ħ (N : ℕ)) B)ᵐᵒᵖ ⊗[ℂ]
      (QuantumTorus ℂ (modularParameter (ħ : ℂ)⁻¹ (N : ℕ)) (B.restrict (dualLattice N B)))ᵐᵒᵖ :=
    { toFun := F
      map_zero' := map_zero F
      map_add' := map_add F
      map_one' := by
        change σ₁ 1 ⊗ₜ[ℂ] σ₂ 1 = 1 ⊗ₜ 1
        rw [map_one, map_one]
      map_mul' := fun x y => by
        induction x using TensorProduct.induction_on with
        | zero => rw [zero_mul, map_zero, zero_mul]
        | tmul a b =>
          induction y using TensorProduct.induction_on with
          | zero => rw [mul_zero, map_zero, mul_zero]
          | tmul c d =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change σ₁ (a * c) ⊗ₜ[ℂ] σ₂ (b * d) = (σ₁ a ⊗ₜ[ℂ] σ₂ b) * (σ₁ c ⊗ₜ[ℂ] σ₂ d)
            rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul]
          | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
        | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul] }
  ((Algebra.TensorProduct.opAlgEquiv ℂ ℂ (QuantumTorus ℂ (modularParameter ħ (N : ℕ)) B)
    (QuantumTorus ℂ (modularParameter (ħ : ℂ)⁻¹ (N : ℕ)) (B.restrict (dualLattice N B))) :
      _ ≃ₐ[ℂ] (ModularDouble (ħ : ℂ) N B)ᵐᵒᵖ).toRingHom).comp G

variable {ι : Type} [Fintype ι]

/-- A polynomial `P` times a Gaussian, as a function of complex variables. -/
def gaussianEntire (α : ℝ) (b : ι → ℂ) (P : MvPolynomial ι ℂ) (z : ι → ℂ) : ℂ :=
  MvPolynomial.eval z P * Complex.exp (-((α : ℂ) * ∑ k, (z k ^ 2 / 2 + b k * z k)))

/-- The **canonical representation** of the modular double of a lattice `E` with the form `B / N`.
It is given in coordinates: `pCoord v` and `qCoord v` are the components of `v` in two subspaces
`P` and `Q` of the rational space of `E` on which the form vanishes and which it pairs with each
other.  The kernel of the form belongs to `P`: it is given by the indices `k` for which `qCoord v k`
is zero for every `v`.

The modular double acts on the functions on the real space of `P` that are sums of polynomials
times Gaussians.  A generator shifts the argument by an imaginary multiple of `pCoord v` and
multiplies by the exponential of the linear function `qCoord v`.  The source writes the generators
of `P` and of `Q` apart; a general one is their product, normalised so that `X v * X (-v) = 1`.

See more: standard textbooks
See more: fock-goncharov-quantum-dilogarithm p.45
Convention: `pCoord` and `qCoord` are the source's coordinates with the opposite signs.  The second factor of the modular double has only the vectors against which the form is integral; taken on all vectors, no representation exists unless the form is integral. -/
structure CanonicalRepresentation (ħ : ℝ) (N : ℕ+) {E : Type} [AddCommGroup E]
    (B : LinearMap.BilinForm ℤ E) (ι : Type) [Fintype ι] where
  /-- The component of a vector in `P`. -/
  pCoord : E →+ (ι → ℚ)
  /-- The component of a vector in `Q`. -/
  qCoord : E →+ (ι → ℚ)
  form_eq : ∀ v w, (B v w : ℚ) = (N : ℕ) * ∑ k, (pCoord v k * qCoord w k - qCoord v k * pCoord w k)
  coord_injective : Function.Injective fun v => (pCoord v, qCoord v)
  /-- Every pair of components is a rational multiple of that of a vector of `E`. -/
  coord_span : ∀ x : (ι → ℚ) × (ι → ℚ), (∀ k, (∀ v, qCoord v k = 0) → x.2 k = 0) →
    ∃ (n : ℕ) (v : E), n ≠ 0 ∧ (pCoord v, qCoord v) = (n : ℚ) • x
  /-- The action of the modular double. -/
  act : ModularDouble (ħ : ℂ) N B →ₐ[ℂ] Module.End ℂ (gaussianTestFunctions ι)
  act_X : ∀ v (g : gaussianTestFunctions ι) α b P,
    ((g : logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[volume] (fun x => gaussianEntire α b P fun k => x k) →
    ((act (X (ħ : ℂ) N B v) g : logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[volume] fun x =>
      Complex.exp (∑ k, (qCoord v k : ℂ) * (x k + Real.pi * Complex.I * ħ * pCoord v k)) *
        gaussianEntire α b P fun k => x k + 2 * Real.pi * Complex.I * ħ * pCoord v k
  act_dualX : ∀ w (g : gaussianTestFunctions ι) α b P,
    ((g : logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[volume] (fun x => gaussianEntire α b P fun k => x k) →
    ((act (dualX (ħ : ℂ) N B w) g : logFeedL2 ι) : (ι → ℝ) → ℂ) =ᵐ[volume] fun x =>
      Complex.exp (∑ k, (qCoord w k : ℂ) * (x k + Real.pi * Complex.I * pCoord w k) / ħ) *
        gaussianEntire α b P fun k => x k + 2 * Real.pi * Complex.I * pCoord w k

/-- The **Schrödinger representation** of the modular double of a lattice `E` with a nondegenerate
form `B / N`: the canonical representation in which `P` and `Q` are Lagrangian subspaces, so that
`P` contains no kernel of the form.

See more: standard textbooks
See more: fock-goncharov-quantum-dilogarithm p.45 -/
structure SchrodingerRepresentation (ħ : ℝ) (N : ℕ+) {E : Type} [AddCommGroup E]
    (B : LinearMap.BilinForm ℤ E) (ι : Type) [Fintype ι] extends
    CanonicalRepresentation ħ N B ι where
  exists_qCoord_ne_zero : ∀ k, ∃ v, qCoord v k ≠ 0

/-- The Schwartz space of the canonical representation: the largest subspace of the square
integrable functions on which the modular double acts. -/
abbrev CanonicalRepresentation.schwartzSpace {ħ : ℝ} {N : ℕ+} {E : Type} [AddCommGroup E]
    {B : LinearMap.BilinForm ℤ E} (π : CanonicalRepresentation ħ N B ι) :
    Submodule ℂ (logFeedL2 ι) :=
  (gaussianTestFunctions ι).schwartzDomain π.act
end ModularDouble
end LinearMap.BilinForm
