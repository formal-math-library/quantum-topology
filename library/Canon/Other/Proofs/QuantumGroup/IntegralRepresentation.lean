import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutingPower
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Dual
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Representations of Lusztig's integral form

For a root datum with lattice `X` and a positive integer `d`, `RepQFd R d` is the category of
modules of Lusztig's integral form which are free of finite rank over
`k = ℤ[q^(1/d), q^(-1/d)]` and graded by `X`: weight representations at `q = (q^(1/d))^d` on which
the divided powers of every `E i` and `F i` are defined. It is a `k`-linear rigid monoidal category.
Its braidings by the universal R-matrix depend on a bilinear form on `X` with values in `(1/d) ℤ`.

## Main definitions

* `Canon.WeightRepresentation.integralRepresentations`: the class of integral representations.
* `Canon.RepQFd`: the category `Rep_q^fd(G)` over `ℤ[q^(1/d), q^(-1/d)]`.
* `Canon.RepQFd.rightRigidCategory`, `Canon.RepQFd.leftRigidCategory`: its duals.
* `Canon.RootDatum.IsBraidingForm`: the forms that define braidings.
* `Canon.RepQFd.IsStandardBraiding`: the braiding is that of the universal R-matrix.
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ}

/-- The variable `q^(1/d)` of `ℤ[q^(1/d), q^(-1/d)]`, as a unit.


-/
def rootVariable : ℤ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit

namespace WeightRepresentation

/-- `T` has divided powers at `p`: every power `T ^ n` is `[n]!` times an operator. -/
def HasDividedPowers {M : Type*} [AddCommGroup M] [Module S M] (p : Sˣ) (T : Module.End S M) :
    Prop :=
  ∀ n, ∃ A : Module.End S M, T ^ n = qFactorial p n • A

theorem hasDividedPowers_zero {M : Type*} [AddCommGroup M] [Module S M] (p : Sˣ) :
    HasDividedPowers p (0 : Module.End S M)
  | 0 => ⟨1, by rw [pow_zero, qFactorial_zero, one_smul]⟩
  | n + 1 => ⟨0, by simp⟩

theorem HasDividedPowers.transpose {M : Type*} [AddCommGroup M] [Module S M] {p : Sˣ}
    {T : Module.End S M} (h : HasDividedPowers p T) : HasDividedPowers p T.dualMap := fun n => by
  obtain ⟨A, hA⟩ := h n
  refine ⟨A.dualMap, ?_⟩
  have e := congrArg (transposeAlgHom S M) hA
  rw [map_pow, map_smul] at e
  exact MulOpposite.op_injective (by
    simpa [transposeAlgHom_apply, ← MulOpposite.op_pow, ← MulOpposite.op_smul] using e)

theorem HasDividedPowers.smul {M : Type*} [AddCommGroup M] [Module S M] {p : Sˣ}
    {T : Module.End S M} (h : HasDividedPowers p T) (c : S) : HasDividedPowers p (c • T) :=
  fun n => by
  obtain ⟨A, hA⟩ := h n
  exact ⟨c ^ n • A, by rw [smul_pow, hA, smul_comm]⟩

theorem HasDividedPowers.mul_right {M : Type*} [AddCommGroup M] [Module S M] {p : Sˣ}
    {T L : Module.End S M} {u : S} (h : HasDividedPowers p T) (hL : L * T = u • (T * L)) :
    HasDividedPowers p (T * L) := fun n => by
  obtain ⟨A, hA⟩ := h n
  have hc : ∀ m : ℕ, L ^ m * T = u ^ m • (T * L ^ m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' L, mul_assoc, ih, mul_smul_comm, ← mul_assoc, hL, smul_mul_assoc, smul_smul,
        mul_assoc, pow_succ u]
  have hp : ∀ m : ℕ, ∃ c : S, (T * L) ^ m = c • (T ^ m * L ^ m) := fun m => by
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc'⟩ := ih
      refine ⟨c * u ^ m, ?_⟩
      rw [pow_succ, hc', smul_mul_assoc, mul_assoc, ← mul_assoc (L ^ m), hc m, smul_mul_assoc,
        mul_smul_comm, smul_smul, pow_succ T, pow_succ L]
      simp only [mul_assoc]
  obtain ⟨c, hc'⟩ := hp n
  exact ⟨c • (A * L ^ n), by rw [hc', hA, smul_mul_assoc, smul_comm]⟩

theorem HasDividedPowers.add {M : Type*} [AddCommGroup M] [Module S M] {p : Sˣ}
    {x y : Module.End S M} (hx : HasDividedPowers p x) (hy : HasDividedPowers p y)
    (h : y * x = ((p ^ (-2 : ℤ) : Sˣ) : S) • (x * y)) : HasDividedPowers p (x + y) := fun n => by
  choose A hA using hx
  choose B hB using hy
  refine ⟨∑ j ∈ Finset.range (n + 1),
    ((p ^ (-((j : ℤ) * ((n : ℤ) - j))) : Sˣ) : S) • (A j * B (n - j)), ?_⟩
  rw [add_pow_of_qcomm p h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have e := qBinom_mul_qFactorial p j (n - j)
  rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))] at e
  rw [hA, hB, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul, ← e]
  ring_nf

/-- The integral representations: those on which the divided powers `E i ^ n / [n]_i !` and
`F i ^ n / [n]_i !` act, the modules of Lusztig's integral form.


-/
def integralRepresentations (R : RootDatum D X) (d : ℕ) :
    ObjectProperty (WeightRepresentation R (rootVariable ^ d)) := fun V =>
  ∀ i, HasDividedPowers ((rootVariable ^ d) ^ D.d i) (V.E i) ∧
    HasDividedPowers ((rootVariable ^ d) ^ D.d i) (V.F i)

variable {d : ℕ}

theorem integralRepresentations_unit :
    integralRepresentations R d (𝟙_ (WeightRepresentation R (rootVariable ^ d))) :=
  fun _ => ⟨hasDividedPowers_zero _, hasDividedPowers_zero _⟩

theorem integralRepresentations_tensor {V W : WeightRepresentation R (rootVariable ^ d)}
    (hV : integralRepresentations R d V) (hW : integralRepresentations R d W) :
    integralRepresentations R d (V ⊗ W) := fun i => by
  set r := Module.End.rTensorAlgHom ℤ[T;T⁻¹] V.space W.space
  set l := Module.End.lTensorAlgHom ℤ[T;T⁻¹] W.space V.space
  have hc : ∀ f g, Commute (r f) (l g) := fun f g => TensorProduct.ext' fun v w => rfl
  have map : ∀ {M N : Type} [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [AddCommGroup N]
      [Module ℤ[T;T⁻¹] N] (φ : Module.End ℤ[T;T⁻¹] M →ₐ[ℤ[T;T⁻¹]] Module.End ℤ[T;T⁻¹] N)
      {T : Module.End ℤ[T;T⁻¹] M},
      HasDividedPowers ((rootVariable ^ d) ^ D.d i) T →
        HasDividedPowers ((rootVariable ^ d) ^ D.d i) (φ T) := fun φ T h n => by
    obtain ⟨A, hA⟩ := h n
    exact ⟨φ A, by rw [← map_pow, hA, map_smul]⟩
  constructor
  · refine ((map r (hV i).1).mul_right (u := 1) (by rw [one_smul]; exact (hc _ _).symm.eq)).add
      (map l (hW i).1) ?_
    rw [mul_assoc, ← map_mul, W.K_mul_E, D.a_self, map_smul, map_mul, mul_smul_comm, smul_smul,
      ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
      ← mul_assoc, ← mul_assoc, (hc _ _).eq]
  · change HasDividedPowers _ (r (V.F i) + l (W.F i) * r (V.Kinv i))
    rw [add_comm]
    refine ((map l (hW i).2).mul_right (u := 1) (by rw [one_smul]; exact (hc _ _).eq)).add
      (map r (hV i).2) ?_
    rw [mul_assoc, ← map_mul, V.Kinv_mul_F, D.a_self, map_smul, map_mul, mul_smul_comm,
      smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul,
      ← mul_assoc, ← mul_assoc, (hc _ _).eq]

theorem integralRepresentations_rightDual {V : WeightRepresentation R (rootVariable ^ d)}
    (hV : integralRepresentations R d V) :
    integralRepresentations R d (Vᘁ : WeightRepresentation R (rootVariable ^ d)) := fun i => by
  refine ⟨HasDividedPowers.transpose ?_, HasDividedPowers.transpose ?_⟩
  · rw [← neg_one_smul ℤ[T;T⁻¹]]
    exact ((hV i).1.mul_right (V.Kinv_mul_E i i)).smul _
  · rw [V.K_mul_F i i, ← neg_smul]
    exact ((hV i).2.mul_right (V.K_mul_F i i)).smul _

theorem integralRepresentations_leftDual {V : WeightRepresentation R (rootVariable ^ d)}
    (hV : integralRepresentations R d V) : integralRepresentations R d V.leftDual := fun i =>
  ⟨(integralRepresentations_rightDual hV i).1.smul _,
    (integralRepresentations_rightDual hV i).2.smul _⟩

instance : (integralRepresentations R d).IsMonoidal where
  prop_unit := integralRepresentations_unit
  prop_tensor _ _ hV hW := integralRepresentations_tensor hV hW

instance : IsClosedUnderRightDuals (integralRepresentations R d) where
  prop_rightDual _ hV := integralRepresentations_rightDual hV

end WeightRepresentation

variable (R) (d : ℕ)

/-- The category `Rep_q^fd(G)` as a ribbon category over `k = ℤ[q^(1/d), q^(-1/d)]`: those modules
over Lusztig's integral form, graded by the character lattice and finitely generated over `k`,
that have duals, that is, free of finite rank over `k`, with `K` acting on a weight through the
pairing with it and the linear maps that respect the grading and the action.


-/
abbrev RepQFd : Type _ :=
  (WeightRepresentation.integralRepresentations R d).FullSubcategory

/-- `Rep_q^fd(G)` is right rigid: the dual of an integral weight representation, with `E` and `F`
acting through the antipode, is integral, and it is the right dual with the evaluation and
coevaluation of weight representations.

-/
instance RepQFd.rightRigidCategory : RightRigidCategory (RepQFd R d) :=
  DualClosed.rightRigidCategory _

/-- `Rep_q^fd(G)` is left rigid: the left dual of an integral weight representation, with `E` and
`F` acting through the inverse of the antipode, is integral. With the right duals it is rigid.

-/
instance RepQFd.leftRigidCategory : LeftRigidCategory (RepQFd R d) where
  leftDual V :=
    let W : RepQFd R d :=
      ⟨ᘁV.obj, WeightRepresentation.integralRepresentations_leftDual V.property⟩
    letI : ExactPairing W V :=
      { evaluation' := ObjectProperty.homMk (ExactPairing.evaluation (ᘁV.obj) V.obj)
        coevaluation' := ObjectProperty.homMk (ExactPairing.coevaluation (ᘁV.obj) V.obj)
        evaluation_coevaluation' :=
          ObjectProperty.hom_ext _ (ExactPairing.evaluation_coevaluation (ᘁV.obj) V.obj)
        coevaluation_evaluation' :=
          ObjectProperty.hom_ext _ (ExactPairing.coevaluation_evaluation (ᘁV.obj) V.obj) }
    ⟨W⟩

/-- `b` is `d` times a symmetric form `B` on the character lattice with values in `(1/d) ℤ` which on
a simple root is `B(α_i, λ) = d_i ⟨α_i^∨, λ⟩`; so `B(α_i, α_j) = α_i · α_j`.


-/
structure RootDatum.IsBraidingForm (d : ℕ) (b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ) : Prop where
  /-- The denominator is positive. -/
  pos : 0 < d
  /-- The form is symmetric. -/
  symm : ∀ μ ν, b μ ν = b ν μ
  /-- On a simple root the form is given by the coroot. -/
  root_left : ∀ i μ, b (R.root i) μ = d * (D.d i * R.coroot i μ)

variable {R d}

/-- The braiding is that of the universal R-matrix of a symmetric form `B = b / d` with
`B(α_i, α_j) = α_i · α_j` (see `RootDatum.IsBraidingForm`): it sends `v ⊗ w` to
`q^(B(μ, ν)) w ⊗ v` for `v` of weight `μ` killed by every `E i` and `w` of weight `ν`.


-/
structure RepQFd.IsStandardBraiding [BraidedCategory (RepQFd R d)]
    (b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ) : Prop where
  /-- The form is symmetric and has the values of the Cartan datum on roots. -/
  isBraidingForm : R.IsBraidingForm d b
  /-- On highest weight vectors in the first factor the braiding is the flip after `q^B`. -/
  braiding_tmul :
    ∀ (V W : RepQFd R d) (μ ν : X), ∀ v ∈ V.obj.weightSpace μ, (∀ i, V.obj.E i v = 0) →
      ∀ w ∈ W.obj.weightSpace ν,
        (β_ V W).hom.hom.toLinearMap (v ⊗ₜ[ℤ[T;T⁻¹]] w) =
          ((rootVariable ^ b μ ν : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • (w ⊗ₜ[ℤ[T;T⁻¹]] v)

/-- The weight representation underlying an object of `Rep_q^fd(G)`. -/
abbrev RepQFd.toWeightRepresentation (V : RepQFd R d) :
    WeightRepresentation R (rootVariable ^ d) :=
  V.obj

end Canon

end
