import Canon.Lemmas.FoundationalLemmas.Hochschild.BaseChangeInt
import Canon.Lemmas.FoundationalLemmas.Hochschild.DegreeZero
import Canon.Lemmas.FoundationalLemmas.Hochschild.GroundRing
import Canon.Lemmas.FoundationalLemmas.Hochschild.InducedVanishing
import Canon.Lemmas.FoundationalLemmas.Hochschild.NegativeGenerator
import Canon.Lemmas.FoundationalLemmas.Hochschild.OddGroundRing
import Canon.Lemmas.FoundationalLemmas.Hochschild.OddPolynomial
import Canon.Lemmas.FoundationalLemmas.Hochschild.OddScalars
import Canon.Lemmas.FoundationalLemmas.Hochschild.TwoOddGenerators
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.RingTheory.Hochschild.Graded
import Canon.RingTheory.Hochschild.Graded
import Canon.RingTheory.Hochschild.Homology
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Tests for the Hochschild homology of a graded algebra

The signed boundary has the expected values in degrees one and two, squares to zero and keeps
the internal degree.  In degree zero the homology is the quotient of the bimodule by the graded
commutators; for a graded-commutative algebra `HH_{0,q}(A)` is the part of degree `q` of `A`.
Over `ℤ` there are no scalar relations, and without odd degrees there is no sign, so the groups
are then those of the standard complex of an algebra without signs; the same comparison holds
over every commutative ground ring without odd degrees.  The boundary respects the scalar
relations, the homology of a graded-commutative ring over itself and that with coefficients in a
free bimodule vanish in positive degrees, and on exterior algebras the signs show: the classes
of `e₁ e₂` in `HH_{0,2}` and of `ε ⊗ ε` in `HH_{1,2}` have infinite order.

The examples are the polynomial ring `ℤ[x]` with `x` of degree two, where `dx` is a non-zero
element of `HH_{1,2}` and `HH_{1,0}` is zero; the integers; and the matrices of size two, where
the class of `E₁₂` in `HH_{0,0}` is zero and that of `E₁₁` is not.  The ring `ℤ[x]` with `x` of
degree one is no graded-commutative ground ring.

For an algebra without grading the boundaries of degrees one and two without signs are the maps
`Algebra.hochschildBoundaryOne` and `Algebra.hochschildBoundaryTwo` of the standard complex, and
the boundaries of degree zero are the commutators `Algebra.hochschildCommutators`.
-/

namespace Algebra.GradedHochschildHomologySanity

universe u v

open scoped _root_.TensorProduct

open GradedHochschildHomology GradedModule FoundationalLemmas.HochschildKoszul

/-! ### Gradings of the examples -/

section Gradings

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- A graded ring is a graded bimodule over itself: the right multiplication by an element of
degree `i` raises the degree by `i`. -/
theorem gradedSMul_opGrading_self {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A]
    (𝒜 : ℤ → σA) [SetLike.GradedMul 𝒜] : SetLike.GradedSMul (opGrading 𝒜) 𝒜 where
  smul_mem := by
    intro i j a m ha hm
    have h : m * a.unop ∈ 𝒜 (j + i) := SetLike.GradedMul.mul_mem hm ha
    rw [add_comm] at h
    exact h

/-- A grading of an algebra by submodules over the ground ring is a graded module over the
ground ring with its trivial grading. -/
theorem gradedSMul_trivialGrading (𝒜 : ℤ → Submodule R A) :
    SetLike.GradedSMul (trivialGrading R) 𝒜 where
  smul_mem := by
    intro i j r a hr ha
    by_cases hi : i = 0
    · subst hi
      rw [vadd_eq_add, zero_add]
      exact (𝒜 j).smul_mem r ha
    · rw [(mem_trivialGrading_of_ne hi).1 hr, zero_smul]
      exact zero_mem _

end Gradings

/-- Trivial gradings have only zero in the odd degrees. -/
instance fact_odd_trivialGrading {K L : Type*} [Ring K] [Ring L] :
    Fact (∀ i : ℤ, Odd i →
      (∀ r ∈ trivialGrading K i, r = 0) ∧ ∀ a ∈ trivialGrading L i, a = 0) :=
  ⟨fun i hi =>
    have h0 : i ≠ 0 := by rintro rfl; simp at hi
    ⟨fun _ hr => (mem_trivialGrading_of_ne h0).1 hr,
      fun _ ha => (mem_trivialGrading_of_ne h0).1 ha⟩⟩

/-! ### The standard complex -/

section Complex

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The boundary of a chain `m ⊗ a` of degree one is the commutator `m a - a m`. -/
theorem boundary_zero_apply (m : M) (a : A) :
    boundary R A M 0 (tmul R A M 0 m a) = MulOpposite.op a • m - a • m :=
  boundary_zero_tmul m a

/-- The boundary of a chain `m ⊗ a ⊗ b` of degree two is `m a ⊗ b - m ⊗ a b + b m ⊗ a`. -/
theorem boundary_one_apply (m : M) (a b : A) :
    boundary R A M 1 (tmul R A M 1 (tmul R A M 0 m a) b) =
      tmul R A M 0 (MulOpposite.op a • m) b - tmul R A M 0 m (a * b) +
        tmul R A M 0 (b • m) a :=
  boundary_one_tmul m a b

/-- The standard complex is a complex: the boundary of a boundary is zero. -/
theorem boundary_comp_boundary [SMulCommClass A Aᵐᵒᵖ M] (p : ℕ) :
    boundary R A M p ∘ₗ boundary R A M (p + 1) = 0 :=
  LinearMap.ext fun z => boundary_boundary p z

variable {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M]
  [AddSubgroupClass σM M] (𝒜 : ℤ → σA) (ℳ : ℤ → σM)

omit [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [AddSubgroupClass σA A] in
/-- The tensor of homogeneous elements `m ⊗ a₁ ⊗ a₂` has the sum of their degrees as internal
degree. -/
theorem tmul_tmul_mem_degree {i j k : ℤ} {m : M} (hm : m ∈ ℳ i) {a b : A} (ha : a ∈ 𝒜 j)
    (hb : b ∈ 𝒜 k) :
    tmul R A M 1 (tmul R A M 0 m a) b ∈ degree R 𝒜 ℳ 2 (i + j + k) :=
  tmul_mem_degree (tmul_mem_degree (p := 0) hm ha) hb

/-- The boundary keeps the internal degree. -/
theorem boundary_apply_mem_degree [SetLike.GradedMul 𝒜] [SetLike.GradedSMul 𝒜 ℳ]
    [SetLike.GradedSMul (opGrading 𝒜) ℳ] (p : ℕ) (q : ℤ) {y : chains R A M (p + 1)}
    (hy : y ∈ degree R 𝒜 ℳ (p + 1) q) : boundary R A M p y ∈ degree R 𝒜 ℳ p q :=
  boundary_mem_degree p hy

/-- Every boundary is a cycle, so that the homology groups are subquotients of the chains. -/
theorem boundaries_le_cycles_of_graded [SetLike.GradedMul 𝒜] [SetLike.GradedSMul 𝒜 ℳ]
    [SetLike.GradedSMul (opGrading 𝒜) ℳ] [SMulCommClass A Aᵐᵒᵖ M] (p : ℕ) (q : ℤ) :
    boundaries R 𝒜 ℳ p q ≤ cycles R 𝒜 ℳ p q :=
  boundaries_le_cycles p q

end Complex

/-! ### Homology in degree zero, and over the ground ring -/

section Values

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [Module.Flat R A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ] [SMulCommClass A Aᵐᵒᵖ M]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
  [Fact (∀ i, Odd i → (∀ r ∈ 𝓡 i, r = 0) ∧ ∀ a ∈ 𝒜 i, a = 0)]

/-- Every class is the class of a cycle. -/
theorem mk_surjective' (p : ℕ) (q : ℤ) :
    Function.Surjective (GradedHochschildHomology.mk 𝓡 𝒜 ℳ p q) :=
  mk_surjective 𝓡 𝒜 ℳ p q

/-- Without signs the homology of degree zero is the quotient of `ℳ q` by the commutators: the
class of an element `m` of `ℳ q` is zero exactly when `m` is a sum of commutators `m' a - a m'` of
homogeneous elements whose degrees add up to `q`. -/
theorem mk_zero_eq_zero_iff (q : ℤ) (m : M) (hm : m ∈ cycles R 𝒜 ℳ 0 q) :
    GradedHochschildHomology.mk 𝓡 𝒜 ℳ 0 q ⟨m, hm⟩ = 0 ↔
      m ∈ AddSubgroup.closure {z : M | ∃ i j : ℤ, i + j = q ∧ ∃ m' ∈ ℳ i, ∃ a ∈ 𝒜 j,
        MulOpposite.op a • m' - a • m' = z} := by
  rw [mk_eq_zero_iff, boundaries_zero]
  exact Iff.rfl

end Values

section Commutative

variable {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
  {σR σA : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [Module.Flat R A] [SetLike.GradedSMul (opGrading 𝒜) 𝒜]
  [Fact (∀ i, Odd i → (∀ r ∈ 𝓡 i, r = 0) ∧ ∀ a ∈ 𝒜 i, a = 0)]

/-- For a commutative algebra `A` without odd degrees the homology of degree zero of the complex
without signs is `𝒜 q`: elements of `𝒜 q` with the same class are equal. -/
theorem mk_zero_injective (q : ℤ) :
    Function.Injective (GradedHochschildHomology.mk 𝓡 𝒜 𝒜 0 q) := by
  have hb : ∀ z : chains R A A 1, boundary R A A 0 z = 0 := by
    intro z
    induction z using chains_induction with
    | zero => simp
    | tmul m a =>
      revert m
      intro (m : A)
      rw [boundary_zero_tmul]
      show MulOpposite.op a • m - a • m = 0
      rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, mul_comm, sub_self]
    | add z w hz hw => rw [map_add, hz, hw, add_zero]
  intro c c' h
  have h0 : GradedHochschildHomology.mk 𝓡 𝒜 𝒜 0 q (c - c') = 0 := by
    rw [map_sub, h, sub_self]
  rw [mk_eq_zero_iff] at h0
  obtain ⟨w, -, hw⟩ := h0
  have h1 : boundary R A A 0 w = ((c - c' : cycles R 𝒜 𝒜 0 q) : chains R A A 0) := hw
  rw [hb] at h1
  exact sub_eq_zero.1 (Subtype.ext h1.symm)

end Commutative

/-! ### The polynomial ring in one variable of degree two -/

section Polynomial

/-- The grading of the polynomial ring `ℤ[x]` with `x` of degree `2`: the polynomials `c xⁿ` in
degree `2 n ≥ 0`, and only zero in the other degrees. -/
def polyGrading : ℤ → Submodule ℤ (MvPolynomial Unit ℤ) :=
  MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Unit => (2 : ℤ))

/-- The grading of `ℤ[x]` by the degree is a grading of the ring. -/
noncomputable instance polyGrading.instGradedRing : GradedRing polyGrading :=
  MvPolynomial.weightedGradedAlgebra ℤ (fun _ : Unit => (2 : ℤ))

/-- The ring `ℤ[x]` is a graded algebra over `ℤ`, which has the trivial grading. -/
instance polyGrading.instGradedSMul : SetLike.GradedSMul (trivialGrading ℤ) polyGrading :=
  gradedSMul_trivialGrading polyGrading

/-- In `ℤ[x]` with `x` of degree two only zero has an odd degree. -/
instance polyGrading.instFact : Fact (∀ i : ℤ, Odd i →
    (∀ r ∈ trivialGrading ℤ i, r = 0) ∧ ∀ f ∈ polyGrading i, f = 0) :=
  ⟨fun i hi => ⟨((fact_odd_trivialGrading (K := ℤ) (L := ℤ)).out i hi).1, fun f hf => by
    ext d
    by_contra h
    have h1 : Finsupp.weight (fun _ : Unit => (2 : ℤ)) d = i := hf h
    simp [Finsupp.weight_apply, Finsupp.sum_fintype] at h1
    obtain ⟨k, rfl⟩ := hi
    omega⟩⟩

/-- The ring `ℤ[x]` is a graded bimodule over itself. -/
instance polyGrading.instGradedSMulOp : SetLike.GradedSMul (opGrading polyGrading) polyGrading :=
  gradedSMul_opGrading_self polyGrading

/-- The weight of a monomial `xⁿ` is `2 n`. -/
theorem weight_unit (d : Unit →₀ ℕ) : Finsupp.weight (fun _ : Unit => (2 : ℤ)) d =
    2 * (d () : ℤ) := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm]

/-- The variable `x` has degree `2`. -/
theorem X_mem_polyGrading : (MvPolynomial.X () : MvPolynomial Unit ℤ) ∈ polyGrading 2 :=
  MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (2 : ℤ)) ()

/-- The unit has degree `0`. -/
theorem one_mem_polyGrading : (1 : MvPolynomial Unit ℤ) ∈ polyGrading 0 :=
  SetLike.GradedOne.one_mem (A := polyGrading)

/-- Only zero has a negative degree in `ℤ[x]`. -/
theorem eq_zero_of_mem_polyGrading_neg {n : ℤ} (hn : n < 0) {f : MvPolynomial Unit ℤ}
    (hf : f ∈ polyGrading n) : f = 0 := by
  ext d
  by_contra h
  have h1 := hf h
  rw [weight_unit] at h1
  omega

/-- The polynomials of degree `0` in `ℤ[x]` are the constants. -/
theorem eq_C_of_mem_polyGrading_zero {f : MvPolynomial Unit ℤ} (hf : f ∈ polyGrading 0) :
    f = MvPolynomial.C (MvPolynomial.coeff 0 f) := by
  ext d
  rw [MvPolynomial.coeff_C]
  by_cases hd : 0 = d
  · rw [if_pos hd, hd]
  · rw [if_neg hd]
    by_contra h
    have h1 := hf h
    rw [weight_unit] at h1
    refine hd (Finsupp.ext fun i => ?_)
    cases i
    show 0 = d ()
    omega

/-- The map `m ⊗ a ↦ m a'` on the chains of degree one of `ℤ[x]`, where `a'` is the derivative
of `a`. -/
noncomputable def derivPairing :
    chains ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1 →ₗ[ℤ] MvPolynomial Unit ℤ :=
  _root_.TensorProduct.lift ((LinearMap.mul ℤ (MvPolynomial Unit ℤ)).compl₂
    (MvPolynomial.pderiv () :
      Derivation ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ)).toLinearMap)

/-- The derivative pairing of `m ⊗ a` is `m` times the derivative of `a`. -/
theorem derivPairing_tmul (m a : MvPolynomial Unit ℤ) :
    derivPairing (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m a) =
      m * MvPolynomial.pderiv () a :=
  rfl

/-- The pairing with the derivative vanishes on the boundaries: the Leibniz rule. -/
theorem derivPairing_boundary (z : chains ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 2) :
    derivPairing (boundary ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1 z) = 0 := by
  induction z using chains_induction with
  | zero => simp
  | tmul y b =>
    induction y using chains_induction with
    | zero => simp
    | tmul m a =>
      revert m
      intro (m : MvPolynomial Unit ℤ)
      rw [boundary_one_tmul, map_add, map_sub, derivPairing_tmul, derivPairing_tmul,
        derivPairing_tmul, Derivation.leibniz]
      simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      ring
    | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, add_zero]
  | add z w hz hw => simp only [map_add, hz, hw, add_zero]

/-- A chain `m ⊗ c` of `ℤ[x]` with a constant `c` is the boundary of `m ⊗ c ⊗ 1`. -/
theorem boundary_tmul_C (m : MvPolynomial Unit ℤ) (d : ℤ) :
    boundary ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1
      (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1
        (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m (MvPolynomial.C d)) 1) =
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m (MvPolynomial.C d) := by
  have e1 : (MvPolynomial.C d : MvPolynomial Unit ℤ) = d • (1 : MvPolynomial Unit ℤ) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_one]
  have e2 : m * MvPolynomial.C d = d • m := by
    rw [MvPolynomial.smul_eq_C_mul, mul_comm]
  have e3 : tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
      (m * MvPolynomial.C d : MvPolynomial Unit ℤ) (1 : MvPolynomial Unit ℤ) =
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m (MvPolynomial.C d) :=
    calc tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
          (m * MvPolynomial.C d : MvPolynomial Unit ℤ) (1 : MvPolynomial Unit ℤ)
        = tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
          (d • m : MvPolynomial Unit ℤ) (1 : MvPolynomial Unit ℤ) := by rw [e2]
      _ = d • tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m
          (1 : MvPolynomial Unit ℤ) :=
        congrArg (fun f => f (1 : MvPolynomial Unit ℤ))
          (map_smul (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0) d m)
      _ = tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m
          (d • (1 : MvPolynomial Unit ℤ)) :=
        (map_smul (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m) d 1).symm
      _ = tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m (MvPolynomial.C d) := by
        rw [e1]
  rw [boundary_one_tmul, mul_one, one_smul, sub_add_cancel]
  exact e3

/-- The chain `1 ⊗ x` of `ℤ[x]` is a cycle of degree one and internal degree two, and its class
in `HH_{1,2}(ℤ[x])` is not zero: it is the class of the differential `dx`. -/
theorem mk_one_tmul_X_ne_zero :
    ∃ h : tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (1 : MvPolynomial Unit ℤ) (MvPolynomial.X ()) ∈ cycles ℤ polyGrading polyGrading 1 2,
      GradedHochschildHomology.mk (trivialGrading ℤ) polyGrading polyGrading 1 2 ⟨_, h⟩ ≠ 0 := by
  have hdeg : tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
      (1 : MvPolynomial Unit ℤ) (MvPolynomial.X ()) ∈ degree ℤ polyGrading polyGrading 1 2 :=
    tmul_mem_degree_of_eq (R := ℤ) (𝒜 := polyGrading) (ℳ := polyGrading) (p := 0)
      (zero_add 2) one_mem_polyGrading X_mem_polyGrading
  have hker : boundary ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
      (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (1 : MvPolynomial Unit ℤ) (MvPolynomial.X ())) = 0 := by
    rw [boundary_zero_tmul]
    show MulOpposite.op (MvPolynomial.X ()) • (1 : MvPolynomial Unit ℤ) -
      (MvPolynomial.X () : MvPolynomial Unit ℤ) • (1 : MvPolynomial Unit ℤ) = 0
    simp
  refine ⟨⟨hdeg, hker⟩, fun h0 => ?_⟩
  rw [mk_eq_zero_iff] at h0
  obtain ⟨w, -, hw⟩ := h0
  have h1 := derivPairing_boundary w
  have h2 : boundary ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1 w =
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (1 : MvPolynomial Unit ℤ) (MvPolynomial.X ()) := hw
  rw [h2, derivPairing_tmul, MvPolynomial.pderiv_X_self, mul_one] at h1
  exact one_ne_zero h1

/-- The variable `x` does not have degree `0`. -/
theorem X_not_mem_polyGrading_zero : (MvPolynomial.X () : MvPolynomial Unit ℤ) ∉ polyGrading 0 := by
  intro h
  have h1 := h (d := Finsupp.single () 1) (by simp)
  rw [weight_unit] at h1
  simp at h1

/-- The cycle `1 ⊗ x` of `ℤ[x]` has internal degree two and not zero: it is not a cycle of
internal degree `0`. -/
theorem one_tmul_X_not_mem_cycles :
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
      (1 : MvPolynomial Unit ℤ) (MvPolynomial.X ()) ∉ cycles ℤ polyGrading polyGrading 1 0 := by
  intro h
  have h1 : rightMul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
      (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (1 : MvPolynomial Unit ℤ) (MvPolynomial.X ())) ∈
      degree ℤ polyGrading polyGrading 0 0 := rightMul_mem_degree 0 h.1
  have h2 : MulOpposite.op (MvPolynomial.X () : MvPolynomial Unit ℤ) •
      (1 : MvPolynomial Unit ℤ) ∈ polyGrading 0 := h1
  rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at h2
  exact X_not_mem_polyGrading_zero h2

end Polynomial

/-! ### The ring of integers -/

section Integers

/-- The ring `ℤ` with the trivial grading is a graded bimodule over itself. -/
instance intGradedSMulOp :
    SetLike.GradedSMul (opGrading (trivialGrading ℤ)) (trivialGrading ℤ) :=
  gradedSMul_opGrading_self _

/-- The group `HH_{0,0}(ℤ)` is `ℤ`: the class of `2` is not zero. -/
theorem mk_int_two_ne_zero :
    ∃ h : (2 : ℤ) ∈ cycles ℤ (trivialGrading ℤ) (trivialGrading ℤ) 0 0,
      GradedHochschildHomology.mk (trivialGrading ℤ) (trivialGrading ℤ) (trivialGrading ℤ) 0 0
        ⟨_, h⟩ ≠ 0 := by
  refine ⟨mem_trivialGrading_zero (K := ℤ) _, fun h0 => ?_⟩
  have h1 := mk_zero_injective (trivialGrading ℤ) (trivialGrading ℤ) 0 (h0.trans (map_zero _).symm)
  have h2 : (2 : ℤ) = 0 := congrArg Subtype.val h1
  exact two_ne_zero h2

end Integers

/-! ### Matrices: an algebra that is not commutative -/

section Matrices

/-- An algebra with the trivial grading is a graded algebra over the ground ring with the
trivial grading. -/
theorem gradedSMul_trivialGrading_trivialGrading (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] : SetLike.GradedSMul (trivialGrading R) (trivialGrading A) where
  smul_mem := by
    intro i j r a hr ha
    exact smul_mem_concentratedAt 0 hr ha

/-- The ring of square matrices of size two over `ℤ`, with the trivial grading, is a graded
algebra over `ℤ`. -/
instance matrixGradedSMul :
    SetLike.GradedSMul (trivialGrading ℤ) (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) :=
  gradedSMul_trivialGrading_trivialGrading ℤ (Matrix (Fin 2) (Fin 2) ℤ)

/-- The ring of matrices with the trivial grading is a graded bimodule over itself. -/
instance matrixGradedSMulOp :
    SetLike.GradedSMul (opGrading (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)))
      (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) :=
  gradedSMul_opGrading_self _

/-- The trace vanishes on the boundaries of degree zero, which are sums of commutators. -/
theorem trace_boundary (z : chains ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 1) :
    Matrix.trace (boundary ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0 z :
      Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
  have h : (show chains ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0 →+ ℤ from
      Matrix.traceAddMonoidHom (Fin 2) ℤ).comp
        (boundary ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0).toAddMonoidHom =
      0 := by
    refine chains_hom_ext fun (m : Matrix (Fin 2) (Fin 2) ℤ) a => ?_
    show Matrix.trace (boundary ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0
      (tmul ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0 m a) :
        Matrix (Fin 2) (Fin 2) ℤ) = 0
    rw [boundary_zero_tmul]
    show Matrix.trace (MulOpposite.op a • m - a • m) = 0
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self]
  exact DFunLike.congr_fun h z

/-- In `HH_{0,0}` of the ring of matrices the class of the matrix unit `E₁₂`, the commutator of
`E₁₁` and `E₁₂`, is zero. -/
theorem mk_matrix_single_zero_one :
    ∃ h : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) ∈
        cycles ℤ (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
          (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) 0 0,
      GradedHochschildHomology.mk (trivialGrading ℤ) (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
        (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 ⟨_, h⟩ = 0 := by
  refine ⟨mem_trivialGrading_zero (K := Matrix (Fin 2) (Fin 2) ℤ) _, ?_⟩
  rw [mk_eq_zero_iff]
  refine ⟨tmul ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0
    (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) (Matrix.single 0 1 1), ?_, ?_⟩
  · exact tmul_mem_degree_of_eq (R := ℤ) (p := 0) (add_zero 0)
      (mem_trivialGrading_zero (K := Matrix (Fin 2) (Fin 2) ℤ) _) (mem_trivialGrading_zero _)
  · show boundary ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0 _ = _
    rw [boundary_zero_tmul]
    show MulOpposite.op (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) •
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) -
        (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) •
          (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.single 0 1 1
    have e : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) * Matrix.single 0 0 1 = 0 :=
      Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul,
      Matrix.single_mul_single_same, e, sub_zero, mul_one]

/-- In `HH_{0,0}` of the ring of matrices the class of the matrix unit `E₁₁` is not zero: its
trace is `1`. -/
theorem mk_matrix_single_zero_zero :
    ∃ h : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) ∈
        cycles ℤ (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
          (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) 0 0,
      GradedHochschildHomology.mk (trivialGrading ℤ) (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
        (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) 0 0 ⟨_, h⟩ ≠ 0 := by
  refine ⟨mem_trivialGrading_zero (K := Matrix (Fin 2) (Fin 2) ℤ) _, fun h0 => ?_⟩
  rw [mk_eq_zero_iff] at h0
  obtain ⟨w, -, hw⟩ := h0
  have h1 := trace_boundary w
  have h2 : boundary ℤ (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) 0 w =
      (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) := hw
  rw [h2, Matrix.trace_single_eq_same] at h1
  exact one_ne_zero h1

end Matrices

/-! ### The standard complex of an algebra without grading -/

section Link

variable (R : Type u) [CommRing R] (A : Type v) [Ring A] [Algebra R A]

/-- With coefficients in the algebra itself, the boundary of the chains of degree one is the
map `x ⊗ a ↦ x a - a x` of `Algebra.hochschildBoundaryOne`. -/
theorem hochschildBoundaryOne_eq_boundary :
    Algebra.hochschildBoundaryOne R A = boundary R A A 0 := by
  refine _root_.TensorProduct.ext' fun m a => ?_
  refine Eq.trans ?_ (boundary_zero_tmul (R := R) (M := A) m a).symm
  simp [Algebra.hochschildBoundaryOne]

/-- With coefficients in the algebra itself, the boundary of the chains of degree two is the
map `x ⊗ a ⊗ c ↦ x a ⊗ c - x ⊗ a c + c x ⊗ a` of `Algebra.hochschildBoundaryTwo`. -/
theorem hochschildBoundaryTwo_eq_boundary :
    Algebra.hochschildBoundaryTwo R A = boundary R A A 1 := by
  refine _root_.TensorProduct.ext_threefold fun m a b => ?_
  refine Eq.trans ?_ (boundary_one_tmul (R := R) (M := A) m a b).symm
  show _ = (MulOpposite.op a • m) ⊗ₜ[R] b - m ⊗ₜ[R] (a * b) + (b • m) ⊗ₜ[R] a
  simp [Algebra.hochschildBoundaryTwo]

end Link

section Commutators

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

/-- The additive group generated by the commutators `m a - a m` contains `a n - n a`. -/
theorem smul_sub_op_smul_mem (a n : A) :
    a • n - MulOpposite.op a • n ∈ AddSubgroup.closure
      {z : A | ∃ i j : ℤ, i + j = 0 ∧ ∃ m ∈ trivialGrading A i, ∃ a ∈ trivialGrading A j,
        MulOpposite.op a • m - a • m = z} := by
  rw [← neg_sub]
  exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure
    ⟨0, 0, add_zero 0, n, mem_trivialGrading_zero n, a, mem_trivialGrading_zero a, rfl⟩)

/-- The additive group generated by the commutators is stable under the scalars of `R`. -/
theorem algebraMap_smul_mem (r : R) {x : A}
    (hx : x ∈ AddSubgroup.closure
      {z : A | ∃ i j : ℤ, i + j = 0 ∧ ∃ m ∈ trivialGrading A i, ∃ a ∈ trivialGrading A j,
        MulOpposite.op a • m - a • m = z}) :
    algebraMap R A r • x ∈ AddSubgroup.closure
      {z : A | ∃ i j : ℤ, i + j = 0 ∧ ∃ m ∈ trivialGrading A i, ∃ a ∈ trivialGrading A j,
        MulOpposite.op a • m - a • m = z} := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, j, -, m, -, a, -, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨0, 0, add_zero 0, algebraMap R A r • m,
      mem_trivialGrading_zero _, a, mem_trivialGrading_zero a, ?_⟩
    rw [smul_sub, smul_comm (algebraMap R A r) (MulOpposite.op a) m, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, Algebra.commutes r a]
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [smul_add]
    exact add_mem hx hy
  | neg x _ hx =>
    rw [smul_neg]
    exact neg_mem hx

/-- For an algebra without grading, the boundaries of degree zero with coefficients in the algebra
itself are the commutators `Algebra.hochschildCommutators` of the bimodule `A`. -/
theorem hochschildCommutators_eq_boundaries :
    ((Algebra.hochschildCommutators R A (Algebra.selfBimodule R A)).toAddSubgroup :
        AddSubgroup A) =
      boundaries R (trivialGrading A) (trivialGrading A) 0 0 := by
  refine Eq.trans ?_
    (boundaries_zero (R := R) (𝒜 := trivialGrading A) (ℳ := trivialGrading A) 0).symm
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx' : (x : ((ModuleCat.restrictScalars (algebraMap R (Algebra.EnvelopingAlgebra R A))).obj
        (Algebra.selfBimodule R A))) ∈
          Algebra.hochschildCommutators R A (Algebra.selfBimodule R A) := hx
    refine Submodule.span_induction
      (p := fun (y : ((ModuleCat.restrictScalars
        (algebraMap R (Algebra.EnvelopingAlgebra R A))).obj (Algebra.selfBimodule R A))) _ =>
          y ∈ AddSubgroup.closure {z : A | ∃ i j : ℤ, i + j = 0 ∧ ∃ m ∈ trivialGrading A i,
            ∃ a ∈ trivialGrading A j, MulOpposite.op a • m - a • m = z}) ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨a, n, rfl⟩
      obtain ⟨n, rfl⟩ : ∃ n' : A, n' = n := ⟨n, rfl⟩
      show a • (1 : Aᵐᵒᵖ) • n - (1 : A) • MulOpposite.op a • n ∈ _
      rw [one_smul, one_smul]
      exact smul_sub_op_smul_mem A a n
    · exact zero_mem _
    · intro x y _ _ hx hy
      exact add_mem hx hy
    · intro r x _ hx
      obtain ⟨x, rfl⟩ : ∃ x' : A, x' = x := ⟨x, rfl⟩
      show algebraMap R A r • (1 : Aᵐᵒᵖ) • x ∈ _
      rw [one_smul]
      exact algebraMap_smul_mem R A r hx
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, j, hij, m, -, a, -, rfl⟩
    have h : ((a ⊗ₜ[R] (1 : Aᵐᵒᵖ)) • (show Algebra.selfBimodule R A from m) -
        ((1 : A) ⊗ₜ[R] MulOpposite.op a) • (show Algebra.selfBimodule R A from m) :
          Algebra.selfBimodule R A) ∈
        Algebra.hochschildCommutators R A (Algebra.selfBimodule R A) :=
      Submodule.subset_span ⟨a, m, rfl⟩
    have h' : a • (1 : Aᵐᵒᵖ) • m - (1 : A) • MulOpposite.op a • m ∈
        ((Algebra.hochschildCommutators R A (Algebra.selfBimodule R A)).toAddSubgroup :
          AddSubgroup A) := h
    rw [one_smul, one_smul, ← neg_sub] at h'
    exact neg_mem_iff.1 h'

end Commutators

end Algebra.GradedHochschildHomologySanity

namespace Algebra.GradedHochschildHomologySanity

universe u v

open scoped _root_.TensorProduct

open GradedHochschildHomology GradedModule FoundationalLemmas.HochschildKoszul

/-! ### The complex with Koszul signs -/

section Signed

variable {A M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  {𝒜 : ℤ → σA} {ℳ : ℤ → σM} [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ]

/-- The boundary of `m ⊗ a` is the graded commutator `m a - (-1)^{|m| |a|} a m`. -/
theorem koszulBoundary_zero_apply {i j : ℤ} {m : M} (hm : m ∈ ℳ i) {a : A} (ha : a ∈ 𝒜 j) :
    koszulBoundary 𝒜 ℳ 0 (tmul ℤ A M 0 m a) =
      MulOpposite.op a • m - ((Int.negOnePow (i * j) : ℤˣ) : ℤ) • (a • m) :=
  koszulBoundary_zero_tmul hm ha

/-- The boundary of `m ⊗ a ⊗ b` is `m a ⊗ b - m ⊗ a b + (-1)^{(|m| + |a|) |b|} b m ⊗ a`: the sign
counts all the factors that `b` passes. -/
theorem koszulBoundary_one_apply {i j k : ℤ} {m : M} (hm : m ∈ ℳ i) {a : A} (ha : a ∈ 𝒜 j)
    {b : A} (hb : b ∈ 𝒜 k) :
    koszulBoundary 𝒜 ℳ 1 (tmul ℤ A M 1 (tmul ℤ A M 0 m a) b) =
      tmul ℤ A M 0 (MulOpposite.op a • m) b - tmul ℤ A M 0 m (a * b) +
        ((Int.negOnePow ((i + j) * k) : ℤˣ) : ℤ) • tmul ℤ A M 0 (b • m) a := by
  have h1 : ∀ x : chains ℤ A M 0, innerBoundary ℤ A M 1 (tmul ℤ A M 1 (tmul ℤ A M 0 x a) b) =
      tmul ℤ A M 0 (innerBoundary ℤ A M 0 (tmul ℤ A M 0 x a)) b - tmul ℤ A M 0 x (a * b) := by
    intro x
    rw [innerBoundary_succ_tmul, rightMul_succ_tmul, chains_zsmul, sub_eq_add_neg]
    exact congrArg₂ (· + ·) rfl (neg_one_zsmul _)
  refine (koszulBoundary_tmul 1 (tmul_mem_degree (p := 0) hm ha) hb).trans ?_
  refine congrArg₂ (· + ·) (h1 m) ?_
  rw [show (1 : ℕ) + 1 = 2 from rfl, neg_one_sq, one_mul]
  rfl

variable [SetLike.GradedMul 𝒜] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]

/-- The boundary keeps the internal degree. -/
theorem koszulBoundary_apply_mem_degree (p : ℕ) (q : ℤ) {y : chains ℤ A M (p + 1)}
    (hy : y ∈ degree ℤ 𝒜 ℳ (p + 1) q) :
    koszulBoundary 𝒜 ℳ p y ∈ degree ℤ 𝒜 ℳ p q :=
  koszulBoundary_mem_degree p hy

/-- The standard complex with signs is a complex. -/
theorem koszulBoundary_comp_koszulBoundary [SMulCommClass A Aᵐᵒᵖ M] (p : ℕ) :
    koszulBoundary 𝒜 ℳ p ∘ₗ koszulBoundary 𝒜 ℳ (p + 1) = 0 :=
  LinearMap.ext fun z => koszulBoundary_koszulBoundary p z

end Signed

/-! ### The group -/

section Group

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [IsScalarTower R A A]
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
  [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
  (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
  (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
    a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
  (hflat : IsFlatByEquations R A)

/-- Every class is the class of a cycle. -/
theorem classOf_surjective (p : ℕ) (q : ℤ) :
    Function.Surjective (classOf 𝓡 𝒜 ℳ hR hA hM hflat p q) :=
  QuotientAddGroup.mk'_surjective _

/-- The class of a cycle is zero exactly when it is a boundary up to scalar relations. -/
theorem classOf_eq_zero_iff {p : ℕ} {q : ℤ} (c : koszulCycles 𝒜 ℳ 𝓡 p q) :
    classOf 𝓡 𝒜 ℳ hR hA hM hflat p q c = 0 ↔
      (c : chains ℤ A M p) ∈ koszulBoundaries 𝒜 ℳ 𝓡 p q :=
  (QuotientAddGroup.eq_zero_iff c).trans AddSubgroup.mem_addSubgroupOf

/-- The group `HH_{0,q}(A; M)` is the quotient of `ℳ q` by the graded commutators
`m' a - (-1)^{|m'| |a|} a m'`. -/
theorem classOf_zero_eq_zero_iff (q : ℤ) (m : M) (hm : m ∈ koszulCycles 𝒜 ℳ 𝓡 0 q) :
    classOf 𝓡 𝒜 ℳ hR hA hM hflat 0 q ⟨m, hm⟩ = 0 ↔
      m ∈ AddSubgroup.closure {z : M | ∃ i j : ℤ, i + j = q ∧ ∃ m' ∈ ℳ i, ∃ a ∈ 𝒜 j,
        MulOpposite.op a • m' - ((Int.negOnePow (i * j) : ℤˣ) : ℤ) • (a • m') = z} := by
  rw [classOf_eq_zero_iff, FoundationalLemmas.HochschildKoszul.koszulBoundaries_zero]
  exact Iff.rfl

end Group

section GradedCommutative

variable {R : Type u} [Ring R] {A : Type v} [Ring A] [Module R A] [IsScalarTower R A A]
  {σR σA : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [SetLike.GradedSMul (opGrading 𝒜) 𝒜]
  (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
  (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
    a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : A⦄, r ∈ 𝓡 i → m ∈ 𝒜 j →
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
  (hflat : IsFlatByEquations R A)

/-- For a graded-commutative algebra `A`, odd degrees allowed, the group `HH_{0,q}(A)` is `𝒜 q`. -/
theorem classOf_zero_bijective_of_comm
    (hc : ∀ ⦃i j : ℤ⦄ ⦃a b : A⦄, a ∈ 𝒜 i → b ∈ 𝒜 j → a * b = Int.negOnePow (i * j) • (b * a))
    (q : ℤ) : Function.Bijective (classOf 𝓡 𝒜 𝒜 hR hA hM hflat 0 q) :=
  classOf_zero_bijective hR hA hM hflat hc q

end GradedCommutative

/-! ### The hypotheses over the integers -/

section OverIntegers

/-- The integers are a graded-commutative ground ring. -/
theorem intHR ⦃i j : ℤ⦄ ⦃r s : ℤ⦄ (hr : r ∈ trivialGrading ℤ i) (hs : s ∈ trivialGrading ℤ j) :
    r * s = Int.negOnePow (i * j) • (s * r) :=
  intGrading_comm hr hs

/-- Every graded ring is an algebra over the integers. -/
theorem intHA {A σA : Type*} [Ring A] [SetLike σA A] (𝒜 : ℤ → σA) ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃a : A⦄
    (hr : r ∈ trivialGrading ℤ i) (_ha : a ∈ 𝒜 j) :
    a * (r • 1) = Int.negOnePow (i * j) • (r • a) :=
  intScalar_comm hr a

/-- Every graded ring is a graded bimodule over itself over the integers. -/
theorem intHM {A σA : Type*} [Ring A] [SetLike σA A] (𝒜 : ℤ → σA) ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃m : A⦄
    (hr : r ∈ trivialGrading ℤ i) (_hm : m ∈ 𝒜 j) :
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m) :=
  intScalar_smul hr m

/-- A free module over the integers is flat by equations. -/
theorem intFlat (A : Type v) [AddCommGroup A] [Module.Flat ℤ A] : IsFlatByEquations ℤ A :=
  (FoundationalLemmas.HochschildBaseChange.isFlatByEquations_iff_flat ℤ A).2 ‹_›

variable {A M : Type v} [Ring A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σA σM : Type*} [SetLike σA A] [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  {𝒜 : ℤ → σA} {ℳ : ℤ → σM} [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℳ]

/-- Over the integers, without odd degrees, the cycles are those of the complex without signs. -/
theorem koszulCycles_eq_cycles (hA : ∀ i, Odd i → ∀ a ∈ 𝒜 i, a = 0) (p : ℕ) (q : ℤ) :
    koszulCycles 𝒜 ℳ (trivialGrading ℤ) p q = cycles ℤ 𝒜 ℳ p q :=
  FoundationalLemmas.HochschildBaseChange.koszulCycles_int (trivialGrading ℤ) 𝒜 ℳ hA p q

/-- Over the integers, without odd degrees, the boundaries are those of the complex without
signs. -/
theorem koszulBoundaries_eq_boundaries (hA : ∀ i, Odd i → ∀ a ∈ 𝒜 i, a = 0) (p : ℕ) (q : ℤ) :
    koszulBoundaries 𝒜 ℳ (trivialGrading ℤ) p q = boundaries ℤ 𝒜 ℳ p q := by
  rw [koszulBoundaries, FoundationalLemmas.HochschildBaseChange.scalarRelations_int, sup_bot_eq]
  ext z
  simp [boundaries, AddSubgroup.mem_map,
      FoundationalLemmas.HochschildBaseChange.koszulBoundary_int 𝒜 ℳ hA]

end OverIntegers

/-! ### Values -/

section Values

/-- The ring `ℤ[x]` with `x` of degree one is no graded-commutative ground ring, for `x x` is not
`-x x`. -/
theorem not_comm_weight_one :
    ¬ ∀ ⦃i j : ℤ⦄ ⦃r s : MvPolynomial Unit ℤ⦄,
      r ∈ MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Unit => (1 : ℤ)) i →
      s ∈ MvPolynomial.weightedHomogeneousSubmodule ℤ (fun _ : Unit => (1 : ℤ)) j →
      r * s = Int.negOnePow (i * j) • (s * r) := by
  intro h
  have hx := MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (1 : ℤ)) ()
  have h1 := h hx hx
  rw [mul_one, Int.negOnePow_one, Units.neg_smul, one_smul] at h1
  have h2 : (2 : MvPolynomial Unit ℤ) * (MvPolynomial.X () * MvPolynomial.X ()) = 0 := by
    linear_combination h1
  simp [MvPolynomial.X_ne_zero] at h2

/-- The class of `1 ⊗ x` in `HH_{1,2}(ℤ[x])`, the differential `dx`, is not zero. -/
theorem classOf_one_tmul_X_ne_zero :
    ∃ h : tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (1 : MvPolynomial Unit ℤ) (MvPolynomial.X ()) ∈
          koszulCycles polyGrading polyGrading (trivialGrading ℤ) 1 2,
      classOf (trivialGrading ℤ) polyGrading polyGrading intHR (intHA _) (intHM _)
        (intFlat _) 1 2 ⟨_, h⟩ ≠ 0 := by
  obtain ⟨h, hne⟩ := mk_one_tmul_X_ne_zero
  have hA : ∀ i, Odd i → ∀ a ∈ polyGrading i, a = 0 := fun i hi => (polyGrading.instFact.out i hi).2
  refine ⟨(koszulCycles_eq_cycles (ℳ := polyGrading) hA 1 2).symm ▸ h, fun h0 => hne ?_⟩
  rw [classOf_eq_zero_iff, koszulBoundaries_eq_boundaries (ℳ := polyGrading) hA] at h0
  exact (mk_eq_zero_iff _ _ _ _).2 h0

/-- The group `HH_{1,0}(ℤ[x])` is zero: the differential `dx` has internal degree two, and a
chain `m ⊗ c` with a constant `c` is the boundary of `m ⊗ c ⊗ 1`. -/
theorem subsingleton_polynomial_one_zero :
    Subsingleton (GradedHochschildHomology (trivialGrading ℤ) polyGrading polyGrading intHR
      (intHA _) (intHM _) (intFlat _) 1 0) := by
  have key : ∀ z ∈ degree ℤ polyGrading polyGrading 1 0,
      z ∈ boundaries ℤ polyGrading polyGrading 1 0 := by
    intro z hz
    refine map_mem_of_mem_degree (AddMonoidHom.id _) _ ?_ hz
    intro i j hij (m : MvPolynomial Unit ℤ) (hm : m ∈ polyGrading i) a ha
    show tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 m a ∈ _
    rcases lt_trichotomy i 0 with hi | hi | hi
    · obtain rfl := eq_zero_of_mem_polyGrading_neg hi hm
      rw [show tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (0 : MvPolynomial Unit ℤ) a = 0 from
          congrArg (fun f => f a) (map_zero (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0))]
      exact zero_mem _
    · subst hi
      rw [zero_add] at hij
      subst hij
      rw [eq_C_of_mem_polyGrading_zero ha]
      refine ⟨_, ?_, boundary_tmul_C m _⟩
      exact tmul_mem_degree_of_eq (R := ℤ) (𝒜 := polyGrading) (ℳ := polyGrading) (add_zero 0)
        (tmul_mem_degree_of_eq (R := ℤ) (𝒜 := polyGrading) (ℳ := polyGrading) (p := 0)
          (add_zero 0) hm (eq_C_of_mem_polyGrading_zero ha ▸ ha)) one_mem_polyGrading
    · have hj : j < 0 := by omega
      rw [eq_zero_of_mem_polyGrading_neg hj ha, map_zero]
      exact zero_mem _
  have hA : ∀ i, Odd i → ∀ a ∈ polyGrading i, a = 0 := fun i hi => (polyGrading.instFact.out i hi).2
  refine ⟨fun x y => ?_⟩
  have hz : ∀ x, x = (0 : GradedHochschildHomology (trivialGrading ℤ) polyGrading polyGrading
      intHR (intHA _) (intHM _) (intFlat _) 1 0) := by
    intro x
    obtain ⟨c, rfl⟩ := classOf_surjective (trivialGrading ℤ) polyGrading polyGrading intHR
      (intHA _) (intHM _) (intFlat _) 1 0 x
    rw [classOf_eq_zero_iff, koszulBoundaries_eq_boundaries (ℳ := polyGrading) hA]
    exact key _ c.2.1
  rw [hz x, hz y]

/-- The group `HH_{0,0}(ℤ)` is `ℤ`: the class of `2` is not zero. -/
theorem classOf_int_two_ne_zero :
    ∃ h : (2 : ℤ) ∈ koszulCycles (trivialGrading ℤ) (trivialGrading ℤ) (trivialGrading ℤ) 0 0,
      classOf (trivialGrading ℤ) (trivialGrading ℤ) (trivialGrading ℤ) intHR (intHA _)
        (intHM _) (intFlat _) 0 0 ⟨_, h⟩ ≠ 0 := by
  refine ⟨mem_trivialGrading_zero (K := ℤ) _, fun h0 => two_ne_zero (α := ℤ) ?_⟩
  exact congrArg Subtype.val ((classOf_zero_bijective_of_comm (trivialGrading ℤ) (trivialGrading ℤ)
    intHR (intHA _) (intHM _) (intFlat _)
    intHR 0).1 (h0.trans (map_zero _).symm))

/-- In `HH_{0,0}` of the ring of matrices the class of `E₁₁` is not zero. -/
theorem classOf_matrix_single_zero_zero :
    ∃ h : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℤ) ∈
        koszulCycles (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
          (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) (trivialGrading ℤ) 0 0,
      classOf (trivialGrading ℤ) (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
        (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) intHR (intHA _) (intHM _)
        (intFlat _) 0 0 ⟨_, h⟩ ≠ 0 := by
  obtain ⟨h, hne⟩ := mk_matrix_single_zero_zero
  have hA : ∀ i, Odd i → ∀ a ∈ trivialGrading (Matrix (Fin 2) (Fin 2) ℤ) i, a = 0 := fun i hi =>
    ((fact_odd_trivialGrading (K := ℤ) (L := Matrix (Fin 2) (Fin 2) ℤ)).out i hi).2
  refine ⟨h, fun h0 => hne ?_⟩
  rw [classOf_eq_zero_iff, koszulBoundaries_eq_boundaries
    (ℳ := trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) hA] at h0
  exact (mk_eq_zero_iff _ _ _ _).2 h0

/-- In `HH_{0,0}` of the ring of matrices the class of the commutator `E₁₂` is zero. -/
theorem classOf_matrix_single_zero_one :
    ∃ h : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℤ) ∈
        koszulCycles (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
          (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) (trivialGrading ℤ) 0 0,
      classOf (trivialGrading ℤ) (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ))
        (trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) intHR (intHA _) (intHM _)
        (intFlat _) 0 0 ⟨_, h⟩ = 0 := by
  obtain ⟨h, hz⟩ := mk_matrix_single_zero_one
  have hA : ∀ i, Odd i → ∀ a ∈ trivialGrading (Matrix (Fin 2) (Fin 2) ℤ) i, a = 0 := fun i hi =>
    ((fact_odd_trivialGrading (K := ℤ) (L := Matrix (Fin 2) (Fin 2) ℤ)).out i hi).2
  refine ⟨h, ?_⟩
  rw [classOf_eq_zero_iff, koszulBoundaries_eq_boundaries
    (ℳ := trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)) hA]
  exact (mk_eq_zero_iff _ _ _ _).1 hz

end Values

/-! ### A generator of degree one -/

section DegreeOne

open MvPolynomial (X weightedHomogeneousSubmodule isWeightedHomogeneous_one
  isWeightedHomogeneous_X)

/-- The grading of `ℤ[x]` with `x` of degree `1`. -/
def lineGrading : ℤ → Submodule ℤ (MvPolynomial Unit ℤ) :=
  weightedHomogeneousSubmodule ℤ (fun _ : Unit => (1 : ℤ))

/-- The grading of `ℤ[x]` with `x` of degree one is a grading of the ring. -/
noncomputable instance lineGrading.instGradedRing : GradedRing lineGrading :=
  MvPolynomial.weightedGradedAlgebra ℤ (fun _ : Unit => (1 : ℤ))

/-- The unit has degree zero. -/
theorem one_mem_lineGrading : (1 : MvPolynomial Unit ℤ) ∈ lineGrading 0 :=
  isWeightedHomogeneous_one ℤ _

/-- The variable has degree one. -/
theorem X_mem_lineGrading : (X () : MvPolynomial Unit ℤ) ∈ lineGrading 1 :=
  isWeightedHomogeneous_X ℤ (fun _ : Unit => (1 : ℤ)) ()

/-- The sign appears when two odd elements pass each other: the boundary of `x ⊗ x` is `2 x²`. -/
theorem koszulBoundary_X_tmul_X :
    koszulBoundary lineGrading lineGrading 0
      (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (X () : MvPolynomial Unit ℤ) (X ())) =
            (X () * X () + X () * X () : MvPolynomial Unit ℤ) := by
  refine (koszulBoundary_zero_apply (ℳ := lineGrading) X_mem_lineGrading X_mem_lineGrading).trans ?_
  simp
  rfl

/-- No sign appears when an odd element passes an even one: the boundary of `1 ⊗ x` is zero. -/
theorem koszulBoundary_one_tmul_X :
    koszulBoundary lineGrading lineGrading 0
      (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (1 : MvPolynomial Unit ℤ) (X ())) = (0 : MvPolynomial Unit ℤ) := by
  refine (koszulBoundary_zero_apply (ℳ := lineGrading) one_mem_lineGrading
      X_mem_lineGrading).trans ?_
  simp
  rfl

/-- The sign counts the factors between: the boundary of the boundary of `1 ⊗ x ⊗ x` is zero. -/
theorem koszulBoundary_koszulBoundary_one_X_X :
    koszulBoundary lineGrading lineGrading 0 (koszulBoundary lineGrading lineGrading 1
      (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1
        (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
          (1 : MvPolynomial Unit ℤ) (X ())) (X ()))) = (0 : MvPolynomial Unit ℤ) :=
  haveI := gradedSMul_opGrading_self lineGrading
  koszulBoundary_koszulBoundary 0 _

/-- The grading of `ℤ[x]` with `x` of degree `-1`. -/
def negLineGrading : ℤ → Submodule ℤ (MvPolynomial Unit ℤ) :=
  weightedHomogeneousSubmodule ℤ (fun _ : Unit => (-1 : ℤ))

/-- The grading of `ℤ[x]` with `x` of degree minus one is a grading of the ring. -/
noncomputable instance negLineGrading.instGradedRing : GradedRing negLineGrading :=
  MvPolynomial.weightedGradedAlgebra ℤ (fun _ : Unit => (-1 : ℤ))

/-- Negative degrees have their parity: with `x` of degree minus one the boundary of `x ⊗ x` is
`2 x²` as well. -/
theorem koszulBoundary_X_tmul_X_negative :
    koszulBoundary negLineGrading negLineGrading 0
      (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
        (X () : MvPolynomial Unit ℤ) (X ())) =
          (X () * X () + X () * X () : MvPolynomial Unit ℤ) := by
  have hx : (X () : MvPolynomial Unit ℤ) ∈ negLineGrading (-1) :=
    isWeightedHomogeneous_X ℤ (fun _ : Unit => (-1 : ℤ)) ()
  refine (koszulBoundary_zero_apply (ℳ := negLineGrading) hx hx).trans ?_
  simp
  rfl

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- In the tensor algebra `ℤ[x]` on one class `x` of degree one the graded commutator of `x` with
itself is `2 x²`: the class of `x²` in `HH_{0,2}` has order two. -/
theorem classOf_sq_order_two :
    haveI : SetLike.GradedSMul (trivialGrading ℤ) oddLine := gradedSMul_trivialGrading oddLine
    haveI := gradedSMul_opGrading_self oddLine
    let c := classOf (trivialGrading ℤ) oddLine oddLine intHR (intHA _) (intHM _)
      (intFlat (MvPolynomial Unit ℤ)) 0 2
      ⟨(X () * X () : MvPolynomial Unit ℤ), sq_mem_oddLine⟩
    c ≠ 0 ∧ (2 : ℤ) • c = 0 :=
  haveI : SetLike.GradedSMul (trivialGrading ℤ) oddLine := gradedSMul_trivialGrading oddLine
  haveI := gradedSMul_opGrading_self oddLine
  ⟨classOf_sq_ne_zero intHR (intHA _) (intHM _) (intFlat _),
    two_zsmul_classOf_sq intHR (intHA _) (intHM _) (intFlat _)⟩

end DegreeOne

/-! ### Scalars that are not integers -/

section Balanced

open MvPolynomial (X)

/-- The degree-two variable acting as a scalar on its own ring: `x ⊗ a` and `1 ⊗ x a` are the
same tensor over `ℤ[x]`. -/
theorem tmul_sub_tmul_mem_scalarRelations :
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (X () : MvPolynomial Unit ℤ) 1 -
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (1 : MvPolynomial Unit ℤ) (X ()) ∈
        scalarRelations polyGrading polyGrading polyGrading 1 := by
  refine AddSubgroup.subset_closure (Or.inr ⟨0, 2, 0, (1 : MvPolynomial Unit ℤ),
    one_mem_polyGrading, X (), X_mem_polyGrading, 1, one_mem_polyGrading, ?_⟩)
  show tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
      (MulOpposite.op ((X () : MvPolynomial Unit ℤ) • (1 : MvPolynomial Unit ℤ)) •
        (1 : MvPolynomial Unit ℤ)) 1 -
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (1 : MvPolynomial Unit ℤ)
      ((X () : MvPolynomial Unit ℤ) • (1 : MvPolynomial Unit ℤ)) = _
  simp

/-- A scalar of odd degree moves across as well: with `x` of degree one, `x ⊗ 1 - 1 ⊗ x` is a
scalar relation. -/
theorem tmul_sub_tmul_mem_scalarRelations_odd :
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (X () : MvPolynomial Unit ℤ) 1 -
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (1 : MvPolynomial Unit ℤ) (X ()) ∈
        scalarRelations lineGrading lineGrading lineGrading 1 := by
  have h := balance_mem_scalarRelations (p := 0) (𝒜 := lineGrading) (ℳ := lineGrading)
    (show (1 : MvPolynomial Unit ℤ) ∈ degree ℤ lineGrading lineGrading 0 0 from one_mem_lineGrading)
    X_mem_lineGrading one_mem_lineGrading
  refine (congrArg (· ∈ scalarRelations lineGrading lineGrading lineGrading 1) ?_).mp h
  show tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0
      (MulOpposite.op ((X () : MvPolynomial Unit ℤ) • (1 : MvPolynomial Unit ℤ)) •
        (1 : MvPolynomial Unit ℤ)) 1 -
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (1 : MvPolynomial Unit ℤ)
      ((X () : MvPolynomial Unit ℤ) • (1 : MvPolynomial Unit ℤ)) = _
  simp

/-- A cycle of the tensors over `ℤ[x]` need have no zero boundary over `ℤ`: `1 ⊗ x ⊗ x - x ⊗ 1 ⊗ x`
is one. -/
theorem tmul_sub_tmul_mem_koszulCycles :
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1
        (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (1 : MvPolynomial Unit ℤ) (X ()))
          (X ()) -
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1
        (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (X () : MvPolynomial Unit ℤ) 1)
          (X ()) ∈ koszulCycles polyGrading polyGrading polyGrading 2 4 := by
  have : SetLike.GradedSMul polyGrading polyGrading :=
    ⟨fun {i j r a} hr ha => SetLike.GradedMul.mul_mem hr ha⟩
  have hc : ∀ ⦃i j : ℤ⦄ ⦃r a : MvPolynomial Unit ℤ⦄, r ∈ polyGrading i → a ∈ polyGrading j →
      r * a = Int.negOnePow (i * j) • (a * r) := by
    intro i j r a hr _
    rcases Int.even_or_odd i with hi | hi
    · rw [Int.negOnePow_even _ (hi.mul_right j), one_smul, mul_comm]
    · simp [(polyGrading.instFact.out i hi).2 r hr]
  have hd := tmul_mem_degree (R := ℤ) (p := 0) (𝒜 := polyGrading) (ℳ := polyGrading)
    one_mem_polyGrading X_mem_polyGrading
  have hd' := tmul_mem_degree_of_eq (R := ℤ) (p := 0) (𝒜 := polyGrading) (ℳ := polyGrading)
    (show (2 : ℤ) + 0 = 0 + 2 by norm_num) X_mem_polyGrading one_mem_polyGrading
  refine ⟨AddSubgroup.sub_mem _ (tmul_mem_degree_of_eq (R := ℤ) (by norm_num) hd X_mem_polyGrading)
    (tmul_mem_degree_of_eq (R := ℤ) (by norm_num) hd' X_mem_polyGrading), AddSubgroup.mem_comap.2
    (koszulBoundary_mem_scalarRelations (mul_smul_one_of_gradedComm hc)
      (fun i j r m hr hm => by simpa using hc hr hm) 1 ?_)⟩
  have h := neg_mem (tmul_mem_scalarRelations 1 tmul_sub_tmul_mem_scalarRelations
    (X () : MvPolynomial Unit ℤ))
  refine (congrArg (· ∈ scalarRelations polyGrading polyGrading polyGrading 2) ?_).mp h
  refine (congrArg Neg.neg ((AddMonoidHom.mk' (fun y => tmul ℤ (MvPolynomial Unit ℤ)
    (MvPolynomial Unit ℤ) 1 y (X ())) fun y z => by rw [map_add, LinearMap.add_apply]).map_sub
      _ _)).trans ?_
  exact neg_sub _ _

/-- The balancing reaches every factor: `x ⊗ 1 ⊗ 1` and `1 ⊗ x ⊗ 1` are the same tensor over
`ℤ[x]`. -/
theorem tmul_sub_tmul_mem_scalarRelations_two :
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1
        (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (X () : MvPolynomial Unit ℤ) 1) 1 -
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1
        (tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (1 : MvPolynomial Unit ℤ) (X ()))
        1 ∈ scalarRelations polyGrading polyGrading polyGrading 2 := by
  have h := tmul_mem_scalarRelations 1 tmul_sub_tmul_mem_scalarRelations (1 : MvPolynomial Unit ℤ)
  refine (congrArg (· ∈ scalarRelations polyGrading polyGrading polyGrading 2) ?_).mp h
  exact (AddMonoidHom.mk' (fun y => tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 1 y 1)
    fun y z => by rw [map_add, LinearMap.add_apply]).map_sub _ _

/-- A relation between tensors over `ℤ[x]` gives zero in homology: `x ⊗ 1 - 1 ⊗ x` is a
boundary. -/
theorem tmul_sub_tmul_mem_koszulBoundaries :
    tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (X () : MvPolynomial Unit ℤ) 1 -
      tmul ℤ (MvPolynomial Unit ℤ) (MvPolynomial Unit ℤ) 0 (1 : MvPolynomial Unit ℤ) (X ()) ∈
        koszulBoundaries polyGrading polyGrading polyGrading 1 2 :=
  AddSubgroup.mem_sup_right tmul_sub_tmul_mem_scalarRelations

end Balanced

/-! ### The complex computes a torsion product -/

section Properties

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [IsScalarTower R A A]
  [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
  [SMulCommClass A Aᵐᵒᵖ M] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
  (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
    a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))

omit [AddSubgroupClass σR R] [GradedRing 𝓡] in
include hA hM in
/-- The boundary is defined on the tensors over `R`: it sends scalar relations to scalar
relations, and the boundaries in each internal degree are cycles. -/
theorem koszulBoundary_balanced (p : ℕ) (q : ℤ) :
    (∀ z ∈ scalarRelations 𝒜 ℳ 𝓡 (p + 1),
      koszulBoundary 𝒜 ℳ p z ∈ scalarRelations 𝒜 ℳ 𝓡 p) ∧
    koszulBoundaries 𝒜 ℳ 𝓡 p q ⊓ degree ℤ 𝒜 ℳ p q ≤ koszulCycles 𝒜 ℳ 𝓡 p q :=
  ⟨fun _ hz => koszulBoundary_mem_scalarRelations hA hM p hz,
    koszulBoundaries_inf_degree_le_koszulCycles hA hM p q⟩

end Properties

section GroundRing

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M] {σR σM : Type*} [SetLike σR R] [AddSubgroupClass σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] [SetLike.GradedSMul 𝓡 𝓡] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul 𝓡 ℳ] [SetLike.GradedSMul (opGrading 𝓡) ℳ]

/-- The Hochschild homology of a graded-commutative ring over itself, odd degrees allowed,
vanishes in positive degrees: the tensors are formed over that ring. -/
theorem subsingleton_self
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : R)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : R)) • m))
    (hflat : IsFlatByEquations R R) (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildHomology 𝓡 𝓡 ℳ hR (mul_smul_one_of_gradedComm hR) hM hflat
      (p + 1) q) :=
  subsingleton_gradedHochschildHomology_self hR hM hflat p q

end GroundRing

section SelfTensor

variable {R : Type u} [Ring R] {σR : Type*} [SetLike σR R] [AddSubgroupClass σR R] (𝓡 : ℤ → σR)

/-- The tensor product of `R` with itself over `R` is `R`: multiplication kills every scalar
relation, the scalar standing to the right of the first factor and to the left of the second,
with no sign, whatever the degrees. -/
theorem rightMul_eq_zero_of_mem_scalarRelations {z : chains ℤ R R 1}
    (hz : z ∈ scalarRelations 𝓡 𝓡 𝓡 1) : rightMul ℤ R R 0 z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | zero => exact map_zero _
  | add z w _ _ hz hw => rw [map_add, hz, hw, add_zero]
  | neg z _ hz => rw [map_neg, hz, neg_zero]
  | mem z hz =>
    rcases hz with ⟨y, hy, a, rfl⟩ | ⟨i, j, k, x, -, r, -, a, -, rfl⟩
    · obtain rfl : y = 0 := AddSubgroup.mem_bot.1 hy
      simp
    · rw [map_sub, sub_eq_zero]
      change R at x
      show MulOpposite.op a • MulOpposite.op (r • (1 : R)) • x = MulOpposite.op (r • a) • x
      simp [mul_assoc]

end SelfTensor

section Induced

variable {A : Type v} [Ring A] {σA : Type*} [SetLike σA A] [AddSubgroupClass σA A]
  (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul (trivialGrading ℤ) 𝒜]

open FoundationalLemmas.HochschildInduced in
/-- With coefficients in the free bimodule `A ⊗ A` the homology vanishes in positive degrees, odd
degrees allowed, as a torsion product does at a free module. -/
theorem subsingleton_free
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : ℤ⦄ ⦃m : Outer A⦄, r ∈ trivialGrading ℤ i → m ∈ outerGrading 𝒜 j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations ℤ A) (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildHomology (trivialGrading ℤ) 𝒜 (outerGrading 𝒜) intHR
      (intHA 𝒜) hM hflat (p + 1) q) :=
  subsingleton_outer (trivialGrading ℤ) intHR (intHA 𝒜) hM hflat p q

omit [SetLike.GradedSMul (trivialGrading ℤ) 𝒜] in
open FoundationalLemmas.HochschildInduced in
/-- Over any graded-commutative ring, odd degrees allowed, the homology vanishes in positive
degrees for coefficients whose right action has a splitting compatible with both actions, as those
of an induced bimodule have. -/
theorem subsingleton_split {R : Type u} [Ring R] [Module R A] [IsScalarTower R A A]
    {σR : Type*} [SetLike σR R] [AddSubgroupClass σR R] (𝓡 : ℤ → σR) [GradedRing 𝓡]
    [SetLike.GradedSMul 𝓡 𝒜] {M : Type v} [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
    [SMulCommClass A Aᵐᵒᵖ M] {σM : Type*} [SetLike σM M] [AddSubgroupClass σM M] (ℳ : ℤ → σM)
    [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
    {σ : chains ℤ A M 0 →ₗ[ℤ] chains ℤ A M 1} (h : IsActionSplitting 𝒜 ℳ σ)
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations R A) (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildHomology 𝓡 𝒜 ℳ hR hA hM hflat (p + 1) q) :=
  subsingleton_of_isActionSplitting h hR hA hM hflat p q

end Induced

/-! ### The case of a commutative ground ring without odd degrees -/

section Even

variable {R : Type u} [CommRing R] {A M : Type v} [Ring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A] [AddSubgroupClass σA A]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [Module.Flat R A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ] [SMulCommClass A Aᵐᵒᵖ M]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
  [Fact (∀ i, Odd i → (∀ r ∈ 𝓡 i, r = 0) ∧ ∀ a ∈ 𝒜 i, a = 0)]

/-- Without odd degrees the group is that of the complex of tensors formed over `R`, without
signs, a class going to the class of the same tensors read over `R`. -/
theorem nonempty_addEquiv_even
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations R A) (p : ℕ) (q : ℤ) :
    ∃ e : GradedHochschildHomology 𝓡 𝒜 ℳ hR hA hM hflat p q ≃+
        cycles R 𝒜 ℳ p q ⧸ (boundaries R 𝒜 ℳ p q).addSubgroupOf (cycles R 𝒜 ℳ p q),
      ∀ y : koszulCycles 𝒜 ℳ 𝓡 p q, ∃ z : cycles R 𝒜 ℳ p q,
        (z : chains R A M p) =
            FoundationalLemmas.HochschildBaseChange.toBase R p (y : chains ℤ A M p) ∧
          e (classOf 𝓡 𝒜 ℳ hR hA hM hflat p q y) = GradedHochschildHomology.mk 𝓡 𝒜 ℳ p q z :=
  ⟨FoundationalLemmas.HochschildBaseChange.evenEquiv 𝓡 𝒜 ℳ hR hA hM hflat p q, fun y =>
    ⟨_, rfl, FoundationalLemmas.HochschildBaseChange.evenEquiv_classOf 𝓡 𝒜 ℳ hR hA hM hflat p q y⟩⟩

/-- Flatness by equations is flatness over a commutative ring. -/
theorem isFlatByEquations_iff (N : Type v) [AddCommGroup N] [Module R N] :
    IsFlatByEquations R N ↔ Module.Flat R N :=
  FoundationalLemmas.HochschildBaseChange.isFlatByEquations_iff_flat R N

end Even

/-- For `ℤ[x]`, with `x` of degree two, the comparison with the complex without signs sends the
class of each cycle to the class of the same tensors. -/
theorem exists_addEquiv_polynomial (p : ℕ) (q : ℤ) :
    ∃ e : GradedHochschildHomology (trivialGrading ℤ) polyGrading polyGrading intHR (intHA _)
          (intHM _) (intFlat _) p q ≃+
        cycles ℤ polyGrading polyGrading p q ⧸
          (boundaries ℤ polyGrading polyGrading p q).addSubgroupOf
            (cycles ℤ polyGrading polyGrading p q),
      ∀ y : koszulCycles polyGrading polyGrading (trivialGrading ℤ) p q,
        ∃ z : cycles ℤ polyGrading polyGrading p q,
        z.1 = y.1 ∧
          e (classOf (trivialGrading ℤ) polyGrading polyGrading intHR (intHA _) (intHM _)
            (intFlat _) p q y) = GradedHochschildHomology.mk (trivialGrading ℤ) polyGrading
              polyGrading p q z := by
  obtain ⟨e, he⟩ := nonempty_addEquiv_even (trivialGrading ℤ) polyGrading polyGrading intHR
    (intHA _) (intHM _) (intFlat _) p q
  refine ⟨e, fun y => ?_⟩
  obtain ⟨z, hz, hez⟩ := he y
  exact ⟨z, hz.trans (FoundationalLemmas.HochschildBaseChange.toBase_int p _), hez⟩

/-- The scalars of the flatness criterion stand to the right of the coefficients: every ring,
commutative or not, meets it over itself. -/
theorem isFlatByEquations_self (R : Type u) [Ring R] : IsFlatByEquations R R :=
  FoundationalLemmas.HochschildKoszul.isFlatByEquations_self R

/-- Flatness is asked: the integers modulo two are not flat by equations over the integers. -/
theorem not_isFlatByEquations_zmod : ¬ IsFlatByEquations ℤ (ZMod 2) :=
  not_isFlatByEquations_zmod_two

/-- The sign rule asked of the scalars is that `R` is a graded-commutative ring. -/
theorem signRule_iff_isGradedCommutative {R σR : Type*} [Ring R] [SetLike σR R]
    [AddSubgroupClass σR R] (𝓡 : ℤ → σR) [SetLike.GradedMul 𝓡] :
    (∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r)) ↔
      letI := SetLike.gnonUnitalRing 𝓡
      DirectSum.IsGradedCommutative (fun i => 𝓡 i) :=
  FoundationalLemmas.HochschildBaseChange.negOnePow_commute_iff_isGradedCommutative 𝓡

/-- Without gradings `HH_{1,0}(A)` is the first homology `Algebra.standardHochschildH1 R A` of the
standard complex of an algebra. -/
theorem nonempty_addEquiv_standardHochschildH1 (R : Type u) [CommRing R] (A : Type v) [Ring A]
    [Algebra R A] [Module.Flat R A] [SetLike.GradedSMul (trivialGrading R) (trivialGrading A)]
    [SetLike.GradedSMul (opGrading (trivialGrading A)) (trivialGrading A)]
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ trivialGrading R i → s ∈ trivialGrading R j →
      r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ trivialGrading R i → a ∈ trivialGrading A j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : A⦄, r ∈ trivialGrading R i → m ∈ trivialGrading A j →
      (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
    (hflat : IsFlatByEquations R A) :
    Nonempty (GradedHochschildHomology (trivialGrading R) (trivialGrading A) (trivialGrading A)
      hR hA hM hflat 1 0 ≃+ Algebra.standardHochschildH1 R A) :=
  ⟨FoundationalLemmas.HochschildBaseChange.standardHochschildH1Equiv R A hR hA hM hflat⟩

/-! ### Exterior algebras -/

section Exterior

open FoundationalLemmas.OddGenerator FoundationalLemmas.TwoOddGenerators

attribute [local instance] FoundationalLemmas.TwoOddGenerators.gradedRing
attribute [local instance] FoundationalLemmas.OddGenerator.gradedRing
attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

/-- The exterior algebra on two generators is free, so flat, over the integers. -/
theorem flat_extTwo : IsFlatByEquations ℤ Ext2 := by
  have : Module.Free ℤ Ext2 := inferInstance
  exact intFlat Ext2

/-- The exterior algebra on two generators is a graded algebra over the integers and a graded
bimodule over itself, so that it is an example of the setting. -/
theorem exterior_setting : SetLike.GradedSMul (trivialGrading ℤ) extGrading ∧
    SetLike.GradedSMul (opGrading extGrading) extGrading :=
  ⟨gradedSMul_intGrading (𝒜 := extGrading), gradedSMul_opGrading_self extGrading⟩

/-- In `HH_{0,2}` of the exterior algebra on two classes of degree one the class of their product
has infinite order; without the Koszul sign twice it would vanish. -/
theorem zsmul_exterior_product_ne_zero {c : ℤ} (hc : c ≠ 0) :
    haveI := exterior_setting.1
    haveI := exterior_setting.2
    c • classOf (trivialGrading ℤ) extGrading extGrading intHR (intHA _) (intHM _) flat_extTwo 0 2
      ⟨(⟨0, 0, 0, 1⟩ : Ext2), i_mul_j_mem_extGrading.2.2.2⟩ ≠ 0 :=
  haveI := exterior_setting.1
  haveI := exterior_setting.2
  zsmul_classOf_i_j_ne_zero intHR (intHA _) (intHM _) flat_extTwo hc

/-- With odd scalars: over the exterior algebra on `i` and `j` acting on itself no multiple of
`i j ⊗ 1` vanishes in the tensors over it. -/
theorem zsmul_product_tmul_one_not_mem {c : ℤ} (hc : c ≠ 0) :
    c • tmul ℤ Ext2 Ext2 0 (⟨0, 0, 0, 1⟩ : Ext2) 1 ∉
      scalarRelations extGrading extGrading extGrading 1 := by
  intro h
  have h' := rightMul_eq_zero_of_mem_scalarRelations extGrading h
  rw [map_zsmul] at h'
  change c • (MulOpposite.op (1 : Ext2) • (⟨0, 0, 0, 1⟩ : Ext2)) = 0 at h'
  rw [MulOpposite.op_one, one_smul] at h'
  exact hc (by simpa using congrArg QuaternionAlgebra.imK h')

/-- The sign rules admit a ground ring with two odd scalars: the exterior algebra on `i` and `j`
over itself meets the hypotheses, and in `HH_{0,2}` the class of `i j` has infinite order. -/
theorem exists_zsmul_exterior_self_ne_zero [SetLike.GradedSMul (opGrading extGrading) extGrading] :
    ∃ hR hA hM hflat, ∀ c : ℤ, c ≠ 0 →
      c • classOf extGrading extGrading extGrading hR hA hM hflat 0 2
        ⟨(⟨0, 0, 0, 1⟩ : Ext2), i_mul_j_mem_extGrading.2.2.2⟩ ≠ 0 :=
  exists_zsmul_classOf_i_j_ne_zero_self

open scoped DualNumber

attribute [local instance] epsModule isScalarTower_eps gradedSMul_eps

/-- An algebra with odd scalars that is not the ground ring: the exterior algebra on `i` and `j`
is flat over the one on `ε`, acting by `ε ↦ i`, and meets the sign rules.  There `i ⊗ i` is zero,
the scalar moving across, and the class of `j ⊗ j` in `HH_{1,2}` has infinite order. -/
theorem zsmul_oddScalars_j_tmul_j_ne_zero {c : ℤ} (hc : c ≠ 0) :
    haveI := gradedSMul_opGrading_self extGrading
    tmul ℤ Ext2 Ext2 0 (⟨0, 1, 0, 0⟩ : Ext2) ⟨0, 1, 0, 0⟩ ∈
        scalarRelations extGrading extGrading (epsGrading ℤ 1) 1 ∧
      c • classOf (epsGrading ℤ 1) extGrading extGrading
        (fun _ _ _ _ hr hs => epsGrading_comm hr hs) mul_eps_smul_one eps_smul_one_smul
        isFlatByEquations_eps 1 2 ⟨_, j_tmul_j_mem_koszulCycles⟩ ≠ 0 :=
  haveI := gradedSMul_opGrading_self extGrading
  ⟨i_tmul_i_mem_scalarRelations, zsmul_classOf_j_tmul_j_ne_zero hc⟩

/-- Over odd scalars the cycles are those of the tensors over them: `i ⊗ i ⊗ j` is a cycle there,
though its boundary over the integers is not zero. -/
theorem oddScalars_cycle :
    tmul ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 0 (⟨0, 1, 0, 0⟩ : Ext2) ⟨0, 1, 0, 0⟩) ⟨0, 0, 1, 0⟩ ∈
        koszulCycles extGrading extGrading (epsGrading ℤ 1) 2 3 ∧
      koszulBoundary extGrading extGrading 1
        (tmul ℤ Ext2 Ext2 1 (tmul ℤ Ext2 Ext2 0 (⟨0, 1, 0, 0⟩ : Ext2) ⟨0, 1, 0, 0⟩)
          ⟨0, 0, 1, 0⟩) ≠ 0 :=
  haveI := gradedSMul_opGrading_self extGrading
  i_i_j_mem_koszulCycles

/-- Over odd scalars the rule for the scalars fails without the sign. -/
theorem oddScalars_sign_needed :
    (⟨0, 0, 1, 0⟩ : Ext2) * ((ε : ℤ[ε]) • 1) ≠ (ε : ℤ[ε]) • (⟨0, 0, 1, 0⟩ : Ext2) :=
  mul_eps_smul_one_ne

/-- The exterior algebra on one generator is free, so flat, over the integers. -/
theorem flat_extOne : IsFlatByEquations ℤ ℤ[ε] := by
  let e : ℤ[ε] ≃+ ℤ × ℤ :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun x => TrivSqZeroExt.inl x.1 + TrivSqZeroExt.inr x.2
      left_inv := fun x => TrivSqZeroExt.inl_fst_add_inr_snd_eq x
      right_inv := fun x => by simp
      map_add' := fun x y => rfl }
  have : Module.Flat ℤ ℤ[ε] := Module.Flat.of_linearEquiv e.toIntLinearEquiv
  exact intFlat ℤ[ε]

/-- In `HH_{1,2}` of the exterior algebra on one class `ε` of degree one the class of `ε ⊗ ε` has
infinite order; without the Koszul sign twice it would vanish. -/
theorem zsmul_exterior_eps_eps_ne_zero {n : ℤ} (hn : n ≠ 0) :
    haveI := gradedSMul_intGrading (𝒜 := epsGrading ℤ 1)
    haveI := gradedSMul_opGrading_self (epsGrading ℤ 1)
    n • classOf (trivialGrading ℤ) (epsGrading ℤ 1) (epsGrading ℤ 1) intHR (intHA _) (intHM _)
      flat_extOne 1 2 ⟨_, eps_tmul_eps_mem_koszulCycles⟩ ≠ 0 :=
  haveI := gradedSMul_intGrading (𝒜 := epsGrading ℤ 1)
  haveI := gradedSMul_opGrading_self (epsGrading ℤ 1)
  zsmul_classOf_eps_eps_ne_zero intHR (intHA _) (intHM _) flat_extOne hn

/-- For every `p` the class of `ε ⊗ ⋯ ⊗ ε` with `p + 1` factors has infinite order in `HH_{p,p+1}`
of the exterior algebra on one class `ε` of degree one, so no homological degree is cut off and
the internal degree of a tensor is the sum of the degrees of all its factors. -/
theorem zsmul_exterior_epsTensor_ne_zero (p : ℕ) {n : ℤ} (hn : n ≠ 0) :
    haveI := gradedSMul_intGrading (𝒜 := epsGrading ℤ 1)
    haveI := gradedSMul_opGrading_self (epsGrading ℤ 1)
    n • classOf (trivialGrading ℤ) (epsGrading ℤ 1) (epsGrading ℤ 1) intHR (intHA _) (intHM _)
      flat_extOne p (p + 1) ⟨_, epsTensor_mem_koszulCycles p⟩ ≠ 0 :=
  haveI := gradedSMul_intGrading (𝒜 := epsGrading ℤ 1)
  haveI := gradedSMul_opGrading_self (epsGrading ℤ 1)
  zsmul_classOf_epsTensor_ne_zero intHR (intHA _) (intHM _) flat_extOne p hn

/-- Internal degrees are integers: for `ε` of degree minus one the class of `ε ⊗ ε` in
`HH_{1,-2}` has infinite order. -/
theorem zsmul_exterior_negative_ne_zero {n : ℤ} (hn : n ≠ 0) :
    haveI := gradedSMul_intGrading (𝒜 := epsGrading ℤ (-1))
    haveI := gradedSMul_opGrading_self (epsGrading ℤ (-1))
    n • classOf (trivialGrading ℤ) (epsGrading ℤ (-1)) (epsGrading ℤ (-1)) intHR (intHA _)
      (intHM _) flat_extOne 1 (-2) ⟨_, eps_tmul_eps_mem_negCycles⟩ ≠ 0 :=
  haveI := gradedSMul_intGrading (𝒜 := epsGrading ℤ (-1))
  haveI := gradedSMul_opGrading_self (epsGrading ℤ (-1))
  zsmul_classOf_negative_ne_zero intHR (intHA _) (intHM _) flat_extOne hn

end Exterior

end Algebra.GradedHochschildHomologySanity
