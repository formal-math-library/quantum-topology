import Canon.Lemmas.FoundationalLemmas.Hochschild.OddPolynomial
import Canon.Lemmas.FoundationalLemmas.Hochschild.OddScalars
import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology.Centre
import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology.Derivation
import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology.Integers
import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology.OddGenerator
import Canon.Lemmas.RingTheory.Hochschild.GradedCohomology.Splitting
import Canon.RingTheory.Hochschild.GradedCohomology
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the Hochschild cohomology of a graded algebra

The groups in degrees zero and one are computed for every graded algebra, odd scalars allowed: in
degree zero the graded centre of the bimodule, in degree one the derivations with Koszul signs
modulo the commutators.  For a separable algebra all groups of positive degree vanish, so for the
ground ring and for matrices.

The examples show the signs.  For `ℤ[x]` with `x` of degree one `HH^{0,-1}` is zero, as `x` does not
commute with itself up to the sign, and `x²` gives a class in `HH^{0,-2}`.  For the exterior algebra
on `ε` of degree one the derivative `d/dε` is a class in `HH^{1,1}`, and `HH^{p,p}` has a class of
infinite order for every `p`; with `ε` of degree two, where there are no signs, `HH^{1,2}` is zero.
-/

namespace Algebra.GradedHochschildCohomologySanity

universe u v

open GradedHochschildCohomology GradedHochschildHomology GradedModule
  ComplementaryLemmas.GradedHochschildCohomology FoundationalLemmas.HochschildKoszul

open scoped _root_.TensorProduct

section General

variable {R : Type u} [Ring R] {A M : Type v} [Ring A] [Module R A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] {σR σA σM : Type*} [SetLike σR R] [AddSubgroupClass σR R] [SetLike σA A]
  [AddSubgroupClass σA A] [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] (𝒜 : ℤ → σA) [GradedRing 𝒜] [SetLike.GradedSMul 𝓡 𝒜]
  [IsScalarTower R A A] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ] [SMulCommClass A Aᵐᵒᵖ M]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul (opGrading 𝒜) ℳ]
  (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
  (hA : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃a : A⦄, r ∈ 𝓡 i → a ∈ 𝒜 j →
    a * (r • 1) = Int.negOnePow (i * j) • (r • a))
  (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
    (r • (1 : A)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : A)) • m))
  (hflat : IsFlatByEquations R A)

omit [AddSubgroupClass σR R] [GradedRing 𝓡] [IsScalarTower R A A] [DirectSum.Decomposition ℳ] in
include hM in
/-- The maps square to zero: every coboundary is a cocycle, of the same internal degree. -/
theorem coboundaries_le_cocycles (p : ℕ) (q : ℤ) :
    coboundaries 𝓡 𝒜 ℳ p q ≤ cocycles 𝓡 𝒜 ℳ p q :=
  ComplementaryLemmas.GradedHochschildCohomology.coboundaries_le_cocycles hM p q

/-- A class is zero exactly when the cocycle is a coboundary. -/
theorem mk_eq_zero_iff (p : ℕ) (q : ℤ) (φ : cocycles 𝓡 𝒜 ℳ p q) :
    GradedHochschildCohomology.mk 𝓡 𝒜 ℳ hR hA hM hflat p q φ = 0 ↔
      φ.1 ∈ coboundaries 𝓡 𝒜 ℳ p q :=
  (QuotientAddGroup.eq_zero_iff φ).trans AddSubgroup.mem_addSubgroupOf

/-- Every class is the class of a cocycle. -/
theorem mk_surjective (p : ℕ) (q : ℤ) :
    Function.Surjective (GradedHochschildCohomology.mk 𝓡 𝒜 ℳ hR hA hM hflat p q) :=
  QuotientAddGroup.mk'_surjective _

/-- In degree zero the group is the graded centre: `HH^{0,q}(A; M)` consists of the elements `m` of
degree `-q` with `m a = (-1)^{q |a|} a m` for all homogeneous `a`. -/
theorem exists_addEquiv_zero (q : ℤ) :
    ∃ e : GradedHochschildCohomology 𝓡 𝒜 ℳ hR hA hM hflat 0 q ≃+ gradedCentre 𝒜 ℳ q,
      ∀ φ, (e (GradedHochschildCohomology.mk 𝓡 𝒜 ℳ hR hA hM hflat 0 q φ) : M) =
        φ.1 (unitGen 𝓡 𝒜) := by
  let ev : cocycles 𝓡 𝒜 ℳ 0 q →+ gradedCentre 𝒜 ℳ q :=
    AddMonoidHom.mk' (fun φ => ⟨φ.1 (unitGen 𝓡 𝒜), apply_unitGen_mem_gradedCentre φ.2⟩)
      fun _ _ => rfl
  have hev : Function.Surjective ev := fun m => by
    obtain ⟨φ, hφ, h⟩ := exists_cocycle_zero (𝓡 := 𝓡) m.2
    exact ⟨⟨φ, hφ⟩, Subtype.ext h⟩
  have hker : (coboundaries 𝓡 𝒜 ℳ 0 q).addSubgroupOf (cocycles 𝓡 𝒜 ℳ 0 q) = ev.ker := by
    ext φ
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker]
    exact ⟨fun h => Subtype.ext (congrFun (AddSubgroup.mem_bot.1 h) _),
      fun h => AddSubgroup.mem_bot.2 (cocycle_zero_ext φ.2 (congrArg Subtype.val h))⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ev hev), fun φ => rfl⟩

/-- In degree one the group is that of the derivations modulo commutators: every class of
`HH^{1,q}(A; M)` comes from an additive map `D` that lowers the degree by `q`, is zero on the
scalars and has `D(a b) = D(a) b + (-1)^{q |a|} a D(b)`, and the class of `D` is zero exactly when
`D(a) = m a - (-1)^{q |a|} a m` for an element `m` of degree `-q`. -/
theorem exists_hom_one (q : ℤ) :
    ∃ f : gradedDerivations R 𝒜 ℳ q →+ GradedHochschildCohomology 𝓡 𝒜 ℳ hR hA hM hflat 1 q,
      Function.Surjective f ∧ ∀ D, f D = 0 ↔ ∃ m ∈ ℳ (-q), ∀ i, ∀ a ∈ 𝒜 i,
        D.1 a = MulOpposite.op a • m - Int.negOnePow (q * i) • a • m := by
  refine ⟨(GradedHochschildCohomology.mk 𝓡 𝒜 ℳ hR hA hM hflat 1 q).comp (AddMonoidHom.mk'
    (fun D => ⟨derivCochain 𝓡 𝒜 D.1, derivCochain_mem_cocycles hA hM D.2⟩) fun D E =>
      Subtype.ext (derivCochain_add D.1 E.1)), fun x => ?_, fun D => ?_⟩
  · obtain ⟨ψ, rfl⟩ := mk_surjective 𝓡 𝒜 ℳ hR hA hM hflat 1 q x
    obtain ⟨D, hD, h⟩ := exists_sub_derivCochain_mem_coboundaries ψ.2
    refine ⟨⟨D, hD⟩, (sub_eq_zero.1 ?_).symm⟩
    exact (map_sub (GradedHochschildCohomology.mk 𝓡 𝒜 ℳ hR hA hM hflat 1 q) ψ _).symm.trans
      ((mk_eq_zero_iff 𝓡 𝒜 ℳ hR hA hM hflat 1 q _).2 h)
  · exact (mk_eq_zero_iff 𝓡 𝒜 ℳ hR hA hM hflat 1 q _).trans (derivCochain_mem_coboundaries_iff D.2)

/-- For a separable algebra the groups of positive degree are zero: it is enough that the tensor
product `A ⊗ Aᵐᵒᵖ` has an element `e` of degree zero with product one and `a e = e a` for all `a`,
up to the relations for the scalars. -/
theorem subsingleton_of_separable (e : A ⊗[ℤ] Aᵐᵒᵖ) (he : e ∈ envelopingDegree 𝒜 0)
    (h1 : act A e (1 : A) = 1) (hc : ∀ a : A, Finsupp.single (unitGen 𝓡 𝒜)
      ((a ⊗ₜ[ℤ] (1 : Aᵐᵒᵖ) - (1 : A) ⊗ₜ[ℤ] MulOpposite.op a) * e) ∈
        GradedHochschildCohomology.scalarRelations 𝓡 (generators 𝒜 𝓡 0)) (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildCohomology 𝓡 𝒜 ℳ hR hA hM hflat (p + 1) q) := by
  have S : Splitting 𝓡 𝒜 p := by
    induction p with
    | zero => exact Splitting.ofSeparable e he h1 hc
    | succ p S => exact S.next
  refine ⟨fun x y => ?_⟩
  obtain ⟨φ, rfl⟩ := mk_surjective 𝓡 𝒜 ℳ hR hA hM hflat (p + 1) q x
  obtain ⟨ψ, rfl⟩ := mk_surjective 𝓡 𝒜 ℳ hR hA hM hflat (p + 1) q y
  rw [(mk_eq_zero_iff 𝓡 𝒜 ℳ hR hA hM hflat (p + 1) q φ).2 (S.cocycles_le_coboundaries φ.2),
    (mk_eq_zero_iff 𝓡 𝒜 ℳ hR hA hM hflat (p + 1) q ψ).2 (S.cocycles_le_coboundaries ψ.2)]

end General

section GroundRing

variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M] {σR σM : Type*} [SetLike σR R] [AddSubgroupClass σR R]
  [SetLike σM M] [AddSubgroupClass σM M]
  (𝓡 : ℤ → σR) [GradedRing 𝓡] [SetLike.GradedSMul 𝓡 𝓡] (ℳ : ℤ → σM) [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul 𝓡 ℳ] [SetLike.GradedSMul (opGrading 𝓡) ℳ]

/-- The Hochschild cohomology of a graded-commutative ring over itself, odd degrees allowed, is zero
in positive degrees. -/
theorem subsingleton_self
    (hR : ∀ ⦃i j : ℤ⦄ ⦃r s : R⦄, r ∈ 𝓡 i → s ∈ 𝓡 j → r * s = Int.negOnePow (i * j) • (s * r))
    (hA : ∀ ⦃i j : ℤ⦄ ⦃r a : R⦄, r ∈ 𝓡 i → a ∈ 𝓡 j →
      a * (r • 1) = Int.negOnePow (i * j) • (r • a))
    (hM : ∀ ⦃i j : ℤ⦄ ⦃r : R⦄ ⦃m : M⦄, r ∈ 𝓡 i → m ∈ ℳ j →
      (r • (1 : R)) • m = Int.negOnePow (i * j) • (MulOpposite.op (r • (1 : R)) • m))
    (hflat : IsFlatByEquations R R) (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildCohomology 𝓡 𝓡 ℳ hR hA hM hflat (p + 1) q) := by
  refine subsingleton_of_separable 𝓡 𝓡 ℳ hR hA hM hflat 1 (one_mem_envelopingDegree 𝓡) (act_one _)
    (fun a => ?_) p q
  rw [mul_one]
  induction a using DirectSum.Decomposition.inductionOn 𝓡 with
  | zero => simp
  | @homogeneous i a =>
    refine Submodule.subset_span ⟨unitGen 𝓡 𝓡, i, a, a.2, ?_⟩
    rw [show i * (generators 𝓡 𝓡 0).deg (unitGen 𝓡 𝓡) = 0 from mul_zero i, Int.negOnePow_zero,
      one_smul, smul_eq_mul, mul_one]
  | add a b ha hb =>
    rw [_root_.TensorProduct.add_tmul, MulOpposite.op_add, _root_.TensorProduct.tmul_add,
      add_sub_add_comm, Finsupp.single_add]
    exact add_mem ha hb

end GroundRing

/-! ### Graded rings over the integers -/

section Integers

attribute [local instance] gradedSMul_intGrading gradedSMul_op_self

/-- The Hochschild cohomology of a graded ring over the integers, with coefficients in itself. -/
noncomputable abbrev overIntegers {A : Type v} [Ring A] {σA : Type*} [SetLike σA A]
    [AddSubgroupClass σA A] (𝒜 : ℤ → σA) [GradedRing 𝒜] (hflat : IsFlatByEquations ℤ A) (p : ℕ)
    (q : ℤ) : AddCommGrpCat.{v} :=
  GradedHochschildCohomology (trivialGrading ℤ) 𝒜 𝒜 (fun _ _ _ _ => intGrading_comm)
    (fun _ _ _ _ hr _ => intScalar_comm hr _) (fun _ _ _ _ hr _ => intScalar_smul hr _) hflat p q

/-- The Hochschild cohomology of the integers is zero in positive degrees. -/
theorem subsingleton_int (p : ℕ) (q : ℤ) :
    Subsingleton (overIntegers (trivialGrading ℤ) (isFlatByEquations_self ℤ) (p + 1) q) :=
  subsingleton_self _ _ _ _ _ _ p q

/-! ### The polynomial ring on a variable of degree one -/

section Polynomial

open MvPolynomial (X)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The variable has degree one. -/
theorem X_mem_oddLine : (X () : MvPolynomial Unit ℤ) ∈ oddLine 1 :=
  MvPolynomial.isWeightedHomogeneous_X ℤ (fun _ : Unit => (1 : ℤ)) ()

/-- What fails: with `x` of degree one the element `x` is not in the graded centre of `ℤ[x]`, for
`x x` is not `-x x`, and `HH^{0,-1}(ℤ[x])` is zero. -/
theorem subsingleton_polynomial_zero_neg_one :
    Subsingleton (overIntegers oddLine (isFlatByEquations_int _) 0 (-1)) := by
  obtain ⟨e, -⟩ := exists_addEquiv_zero (trivialGrading ℤ) oddLine oddLine
    (fun _ _ _ _ => intGrading_comm) (fun _ _ _ _ hr _ => intScalar_comm hr _)
    (fun _ _ _ _ hr _ => intScalar_smul hr _) (isFlatByEquations_int _) (-1)
  have h (c : gradedCentre oddLine oddLine (-1)) : c = 0 := by
    have hc := c.2.2 1 (X ()) X_mem_oddLine
    rw [op_smul_eq_mul, smul_eq_mul, mul_one, Int.negOnePow_neg, Int.negOnePow_one, Units.neg_smul,
      one_smul] at hc
    have h2 : 2 * X () * (c : MvPolynomial Unit ℤ) = 0 := by linear_combination hc
    exact Subtype.ext ((mul_eq_zero.1 h2).resolve_left
      (mul_ne_zero two_ne_zero (MvPolynomial.X_ne_zero ())))
  have : Subsingleton (gradedCentre oddLine oddLine (-1)) :=
    ⟨fun a b => (h a).trans (h b).symm⟩
  exact e.injective.subsingleton

/-- The square of `x` is in the graded centre: `HH^{0,-2}(ℤ[x])` is not zero. -/
theorem nontrivial_polynomial_zero_neg_two :
    Nontrivial (overIntegers oddLine (isFlatByEquations_int _) 0 (-2)) := by
  obtain ⟨e, -⟩ := exists_addEquiv_zero (trivialGrading ℤ) oddLine oddLine
    (fun _ _ _ _ => intGrading_comm) (fun _ _ _ _ hr _ => intScalar_comm hr _)
    (fun _ _ _ _ hr _ => intScalar_smul hr _) (isFlatByEquations_int _) (-2)
  have h : (X () * X () : MvPolynomial Unit ℤ) ∈ gradedCentre oddLine oddLine (-2) := by
    refine ⟨SetLike.GradedMul.mul_mem X_mem_oddLine X_mem_oddLine, fun i a _ => ?_⟩
    rw [Int.negOnePow_even _ (even_neg_two.mul_right i), one_smul, op_smul_eq_mul, smul_eq_mul,
      mul_comm]
  have : Nontrivial (gradedCentre oddLine oddLine (-2)) :=
    ⟨⟨_, h⟩, 0, fun h0 => mul_ne_zero (MvPolynomial.X_ne_zero ()) (MvPolynomial.X_ne_zero ())
      (congrArg Subtype.val h0)⟩
  exact e.symm.injective.nontrivial

end Polynomial

/-! ### The exterior algebra on one generator -/

section Exterior

open FoundationalLemmas.OddGenerator
open scoped DualNumber

attribute [local instance] FoundationalLemmas.OddGenerator.gradedRing
attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

/-- The exterior algebra on one generator is free, so flat, over the integers. -/
theorem isFlatByEquations_exterior : IsFlatByEquations ℤ ℤ[ε] :=
  isFlatByEquations_of_basis ((Module.Basis.finTwoProd ℤ).map
    (AddEquiv.refl (ℤ × ℤ) : ℤ × ℤ ≃+ ℤ[ε]).toIntLinearEquiv)

/-- The coefficient of `ε`. -/
def epsCoeff : ℤ[ε] →+ ℤ where
  toFun := TrivSqZeroExt.snd
  map_zero' := rfl
  map_add' _ _ := rfl

/-- For the exterior algebra on `ε` of degree one and every `p` the group `HH^{p,p}` has an element
of infinite order.  Without the Koszul signs there would be none for odd `p`. -/
theorem exists_zsmul_exterior_ne_zero (p : ℕ) :
    ∃ x : overIntegers (epsGrading ℤ 1) isFlatByEquations_exterior p p,
      ∀ n : ℤ, n ≠ 0 → n • x ≠ 0 := by
  have hd (a : ℤ[ε]) : a = epsCoeff (a * ε) • (1 : ℤ[ε]) + epsCoeff a • (ε : ℤ[ε]) := by
    have h1 : epsCoeff (a * ε) = a.fst := by
      show (a * ε).snd = a.fst
      simp
    have h2 : epsCoeff a = a.snd := rfl
    rw [h1, h2]
    ext <;> simp
  have hd1 : ∀ i ≠ 1, ∀ a ∈ epsGrading ℤ 1 i, epsCoeff a = 0 := fun i hi a ha => ha.2 hi
  refine ⟨GradedHochschildCohomology.mk _ _ _ _ _ _ _ p p
    ⟨_, periodicCochain_mem_cocycles hd hd1 (eps_mem_epsGrading 1) p⟩, fun n hn h => ?_⟩
  rw [← map_zsmul, mk_eq_zero_iff] at h
  refine zsmul_periodicCochain_notMem hd1 (eps_mem_epsGrading 1) ?_ ?_ ?_ ?_ p h
  · exact DualNumber.eps_mul_eps
  · exact DualNumber.snd_eps
  · exact fun a ha => eq_zero_of_mem_epsGrading (by norm_num) (by norm_num) ha
  · exact fun h => hn (by simpa using congrArg TrivSqZeroExt.fst h)

/-- The derivative `d/dε` as an additive map. -/
def epsDeriv : ℤ[ε] →+ ℤ[ε] where
  toFun a := TrivSqZeroExt.inl a.snd
  map_zero' := rfl
  map_add' _ _ := TrivSqZeroExt.inl_add _ _ _

/-- With `ε` of degree one the derivative `d/dε` is a derivation that lowers the degree by one: the
two terms in the derivative of `ε ε = 0` cancel. -/
theorem epsDeriv_mem_gradedDerivations :
    epsDeriv ∈ gradedDerivations ℤ (epsGrading ℤ 1) (epsGrading ℤ 1) 1 := by
  refine ⟨fun i a ha => ?_, fun i a ha b => ?_, fun r => ?_⟩
  · by_cases hi : i = 1
    · rw [hi, sub_self]
      exact inl_mem_epsGrading 1 _
    · have h : epsDeriv a = 0 := congrArg TrivSqZeroExt.inl (ha.2 hi)
      rw [h]
      exact zero_mem _
  · rw [op_smul_eq_mul, smul_eq_mul]
    show TrivSqZeroExt.inl (a * b).snd = TrivSqZeroExt.inl a.snd * b +
      Int.negOnePow (1 * i) • (a * TrivSqZeroExt.inl b.snd)
    rcases eq_or_ne i 1 with rfl | hi
    · have h0 := ha.1 one_ne_zero
      rw [mul_one, Int.negOnePow_one, Units.neg_smul, one_smul]
      ext <;> simp [h0]
    · have h1 := ha.2 hi
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [mul_zero, Int.negOnePow_zero, one_smul]
        ext <;> simp [h1]
      · rw [eq_zero_of_mem_epsGrading hi0 hi ha]
        simp
  · show TrivSqZeroExt.inl (r • (1 : ℤ[ε])).snd = 0
    simp

/-- With `ε` of degree two there are no signs, `d/dε` is no derivation as `2 ε` is not zero, and
`HH^{1,2}` is zero. -/
theorem subsingleton_exterior_even :
    Subsingleton (overIntegers (epsGrading ℤ 2) isFlatByEquations_exterior 1 2) := by
  obtain ⟨f, hf, -⟩ := exists_hom_one (trivialGrading ℤ) (epsGrading ℤ 2) (epsGrading ℤ 2)
    (fun _ _ _ _ => intGrading_comm) (fun _ _ _ _ hr _ => intScalar_comm hr _)
    (fun _ _ _ _ hr _ => intScalar_smul hr _) isFlatByEquations_exterior 2
  have h (D : gradedDerivations ℤ (epsGrading ℤ 2) (epsGrading ℤ 2) 2) : D = 0 := by
    have h1 : D.1 1 = 0 := by simpa using D.2.2.2 1
    have hε : D.1 ε = 0 := by
      have h := congrArg TrivSqZeroExt.snd (D.2.2.1 2 ε (eps_mem_epsGrading 2) ε)
      have h' : (D.1 ε).snd = 0 := (D.2.1 2 ε (eps_mem_epsGrading 2)).2 (by norm_num)
      rw [DualNumber.eps_mul_eps, map_zero, Int.negOnePow_even _ (even_two.mul_right 2), one_smul,
        op_smul_eq_mul, smul_eq_mul] at h
      have h0 : 0 = (D.1 ε).fst + (D.1 ε).fst := by simpa using h
      refine TrivSqZeroExt.ext ?_ h'
      rw [TrivSqZeroExt.fst_zero]
      omega
    refine Subtype.ext (AddMonoidHom.ext fun a => ?_)
    have ha : a = a.fst • (1 : ℤ[ε]) + a.snd • (ε : ℤ[ε]) := by ext <;> simp
    rw [ha, map_add, map_zsmul, map_zsmul, h1, hε, smul_zero, smul_zero, add_zero]
    rfl
  have : Subsingleton (gradedDerivations ℤ (epsGrading ℤ 2) (epsGrading ℤ 2) 2) :=
    ⟨fun a b => (h a).trans (h b).symm⟩
  exact hf.subsingleton

end Exterior

/-! ### Odd scalars -/

section OddScalars

open FoundationalLemmas.OddGenerator FoundationalLemmas.TwoOddGenerators
  FoundationalLemmas.HochschildKoszul
open scoped DualNumber

attribute [local instance] FoundationalLemmas.TwoOddGenerators.gradedRing
attribute [local instance] FoundationalLemmas.OddGenerator.gradedRing
attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra
attribute [local instance] epsModule isScalarTower_eps gradedSMul_eps

/-- Over the exterior algebra on `ε` itself, where `ε` is an odd scalar, every coboundary is a
cocycle. -/
theorem coboundaries_le_cocycles_exterior :
    coboundaries (epsGrading ℤ 1) (epsGrading ℤ 1) (epsGrading ℤ 1) 1 1 ≤
      cocycles (epsGrading ℤ 1) (epsGrading ℤ 1) (epsGrading ℤ 1) 1 1 := by
  refine coboundaries_le_cocycles _ _ _ (fun i j r m hr hm => ?_) 1 1
  rw [smul_eq_mul, smul_eq_mul, mul_one, op_smul_eq_mul, epsGrading_comm hr hm]

/-- The cohomology of the exterior algebra on `ε` over itself is zero in positive degrees.  Over the
integers `d/dε` gives a class in `HH^{1,1}`, but it is not zero on the scalar `ε`. -/
theorem subsingleton_exterior_self (p : ℕ) (q : ℤ) :
    Subsingleton (GradedHochschildCohomology (epsGrading ℤ 1) (epsGrading ℤ 1) (epsGrading ℤ 1)
      (fun _ _ _ _ hr hs => epsGrading_comm hr hs)
      (fun i j r _ hr ha => by
        rw [smul_eq_mul, smul_eq_mul, mul_one, epsGrading_comm ha hr, mul_comm i j])
      (fun _ _ r _ hr hm => by
        rw [smul_eq_mul, smul_eq_mul, mul_one, op_smul_eq_mul, epsGrading_comm hr hm])
      (isFlatByEquations_self _) (p + 1) q) :=
  subsingleton_self _ _ _ _ _ _ p q

/-- The derivative `d/dj` on the exterior algebra on `i` and `j`; it sends `i j` to `-i`. -/
def jDeriv : Ext2 →+ Ext2 where
  toFun a := ⟨a.imJ, -a.imK, 0, 0⟩
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_comm]

/-- Over the exterior algebra on `ε`, acting by `ε ↦ i`, the derivative `d/dj` is a derivation that
lowers the degree by one. -/
theorem jDeriv_mem_gradedDerivations :
    jDeriv ∈ gradedDerivations ℤ[ε] extGrading extGrading 1 := by
  refine ⟨fun i a ha => ?_, fun i a ha b => ?_, fun r => ?_⟩
  · refine ⟨fun hi => (ha.2.1 (by omega)).2, fun hi => ⟨?_, rfl⟩, fun _ => rfl⟩
    show -a.imK = 0
    rw [ha.2.2 (by omega), neg_zero]
  · rw [op_smul_eq_mul, smul_eq_mul, one_mul]
    show (⟨(a * b).imJ, -(a * b).imK, 0, 0⟩ : Ext2) = ⟨a.imJ, -a.imK, 0, 0⟩ * b +
      Int.negOnePow i • (a * ⟨b.imJ, -b.imK, 0, 0⟩)
    rcases eq_or_ne i 1 with rfl | h1
    · have h0 := ha.1 one_ne_zero
      have h2 := ha.2.2 (by norm_num)
      rw [Int.negOnePow_one, Units.neg_smul, one_smul]
      ext <;> simp [h0, h2, sub_eq_add_neg]
    · obtain ⟨hI, hJ⟩ := ha.2.1 h1
      rcases eq_or_ne i 0 with rfl | h0
      · have hK := ha.2.2 (by norm_num)
        rw [Int.negOnePow_zero, one_smul]
        ext <;> simp [hI, hJ, hK]
      · rcases eq_or_ne i 2 with rfl | h2
        · have hr := ha.1 two_ne_zero
          rw [Int.negOnePow_even _ even_two, one_smul]
          ext <;> simp [hI, hJ, hr]
        · rw [eq_zero_of_mem_extGrading h0 h1 h2 ha]
          ext <;> simp
  · rw [eps_smul_eq, mul_one]
    ext <;> simp [jDeriv, epsHom]

/-- With odd scalars: `HH^{1,1}` of the exterior algebra on `i` and `j` over that on `ε`, acting by
`ε ↦ i`, has an element of infinite order, the class of `d/dj`. -/
theorem exists_zsmul_oddScalars_ne_zero :
    ∃ x : GradedHochschildCohomology (epsGrading ℤ 1) extGrading extGrading
      (fun _ _ _ _ hr hs => epsGrading_comm hr hs) mul_eps_smul_one eps_smul_one_smul
      isFlatByEquations_eps 1 1, ∀ n : ℤ, n ≠ 0 → n • x ≠ 0 := by
  obtain ⟨f, -, hf⟩ := exists_hom_one (epsGrading ℤ 1) extGrading extGrading
    (fun _ _ _ _ hr hs => epsGrading_comm hr hs) mul_eps_smul_one eps_smul_one_smul
    isFlatByEquations_eps 1
  refine ⟨f ⟨jDeriv, jDeriv_mem_gradedDerivations⟩, fun n hn h => ?_⟩
  rw [← map_zsmul, hf] at h
  obtain ⟨m, hm, h⟩ := h
  obtain rfl : m = 0 := eq_zero_of_mem_extGrading (by norm_num) (by norm_num) (by norm_num) hm
  have h' := congrArg QuaternionAlgebra.re (h 1 ⟨0, 0, 1, 0⟩ i_mul_j_mem_extGrading.2.1)
  rw [smul_zero, smul_zero, smul_zero, sub_zero] at h'
  exact hn (by simpa [jDeriv] using h')

end OddScalars

/-! ### Matrices of size two -/

section Matrices

attribute [local instance 2000] AddCommGroup.toIntModule Ring.toIntAlgebra

/-- The matrices of size two without grading. -/
abbrev matrixGrading : ℤ → AddSubgroup (Matrix (Fin 2) (Fin 2) ℤ) :=
  trivialGrading (Matrix (Fin 2) (Fin 2) ℤ)

/-- The graded centre of the matrices contains the identity and not `E₁₂`. -/
theorem matrix_centre : 1 ∈ gradedCentre matrixGrading matrixGrading 0 ∧
    !![0, 1; 0, 0] ∉ gradedCentre matrixGrading matrixGrading 0 := by
  refine ⟨⟨mem_trivialGrading_zero _, fun i a _ => by simp⟩, fun h => ?_⟩
  have h1 := congrFun (congrFun (h.2 0 !![1, 0; 0, 0] (mem_trivialGrading_zero _)) 0) 1
  simp at h1

/-- The ring of matrices is separable, so its Hochschild cohomology is zero in positive degrees. -/
theorem subsingleton_matrix (p : ℕ) (q : ℤ) :
    Subsingleton (overIntegers matrixGrading (isFlatByEquations_int _) (p + 1) q) := by
  let e : Matrix (Fin 2) (Fin 2) ℤ ⊗[ℤ] (Matrix (Fin 2) (Fin 2) ℤ)ᵐᵒᵖ :=
    !![1, 0; 0, 0] ⊗ₜ[ℤ] MulOpposite.op !![1, 0; 0, 0] +
      !![0, 0; 1, 0] ⊗ₜ[ℤ] MulOpposite.op !![0, 1; 0, 0]
  refine subsingleton_of_separable _ _ _ _ _ _ _ e
    (add_mem (tmul_mem_envelopingDegree (add_zero 0) (mem_trivialGrading_zero _)
      (mem_trivialGrading_zero _)) (tmul_mem_envelopingDegree (add_zero 0)
        (mem_trivialGrading_zero _) (mem_trivialGrading_zero _))) ?_ (fun a => ?_) p q
  · rw [act_add, act_tmul, act_tmul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have h1 : a * !![1, 0; 0, 0] = a 0 0 • !![1, 0; 0, 0] + a 1 0 • !![0, 0; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have h2 : a * !![0, 0; 1, 0] = a 0 1 • !![1, 0; 0, 0] + a 1 1 • !![0, 0; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have h3 : !![1, 0; 0, 0] * a = a 0 0 • !![1, 0; 0, 0] + a 0 1 • !![0, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have h4 : !![0, 1; 0, 0] * a = a 1 0 • !![1, 0; 0, 0] + a 1 1 • !![0, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    have h : (a ⊗ₜ[ℤ] 1 - 1 ⊗ₜ[ℤ] MulOpposite.op a) * e = 0 := by
      rw [sub_mul, mul_add, mul_add]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← MulOpposite.op_mul, h1, h2, h3, h4,
        MulOpposite.op_add, MulOpposite.op_smul, _root_.TensorProduct.add_tmul,
        _root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_smul,
        ← _root_.TensorProduct.smul_tmul']
      abel
    rw [h, Finsupp.single_zero]
    exact zero_mem _

end Matrices

end Integers

end Algebra.GradedHochschildCohomologySanity
