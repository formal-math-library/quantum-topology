import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Canon.Other.Proofs.Lemmas.QuantumGroup.SkewSerre
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Finsupp.Basic

/-!
# Lusztig's algebra `f`

The algebra `f` of a Cartan datum over `ℚ(q)`: the negative half of the quantum group, presented by
the quantum Serre relations.

## Main definitions

* `Canon.NegativeHalf D`, with generators `theta i` and divided powers `dividedPower i n`.
* `Canon.NegativeHalf.weightSpace`: the `ℕ[I]`-grading.
* `Canon.NegativeHalf.bar`: the bar involution.
* `Canon.NegativeHalf.skewDerivation`: the derivations `e'_i`.
* `Canon.NegativeHalf.integralForm`: the `ℤ[q, q⁻¹]`-form spanned by products of divided powers.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*}

/-- The quantum Serre relations on the free algebra over `ℚ(q)`, one for each ordered pair of
distinct indices.

-/
inductive CartanDatum.SerreRel (D : CartanDatum I) :
    FreeAlgebra (RatFunc ℚ) I → FreeAlgebra (RatFunc ℚ) I → Prop
  | serre (i j : I) (h : i ≠ j) :
      CartanDatum.SerreRel D (D.quantumSerre qVar (FreeAlgebra.ι (RatFunc ℚ)) i j) 0

/-- Lusztig's algebra `f` of a Cartan datum: the associative algebra over `ℚ(q)` on generators
`θ_i`, `i ∈ I`, subject to the quantum Serre relations.




-/
def NegativeHalf (D : CartanDatum I) : Type _ := RingQuot D.SerreRel

namespace NegativeHalf

variable {D : CartanDatum I}

instance : Ring (NegativeHalf D) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra (RatFunc ℚ) (NegativeHalf D) :=
  inferInstanceAs (Algebra (RatFunc ℚ) (RingQuot _))

/-- Laurent polynomials act on `f` through their inclusion in `ℚ(q)`. -/
instance : Algebra (LaurentPolynomial ℤ) (NegativeHalf D) :=
  Algebra.compHom (NegativeHalf D) integralLaurentHom

lemma algebraMap_laurent (p : LaurentPolynomial ℤ) :
    algebraMap (LaurentPolynomial ℤ) (NegativeHalf D) p =
      algebraMap (RatFunc ℚ) (NegativeHalf D) (integralLaurentHom p) := rfl

lemma laurent_smul_def (p : LaurentPolynomial ℤ) (x : NegativeHalf D) :
    p • x = integralLaurentHom p • x := rfl

variable (D) in
/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] NegativeHalf D :=
  RingQuot.mkAlgHom (RatFunc ℚ) _

lemma mk_surjective : Function.Surjective (mk D) :=
  RingQuot.mkAlgHom_surjective (RatFunc ℚ) D.SerreRel

/-- The generator `θ_i`. -/
def theta (i : I) : NegativeHalf D := mk D (FreeAlgebra.ι (RatFunc ℚ) i)

/-- The generators satisfy the quantum Serre relations. -/
lemma quantumSerre_theta {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (theta (D := D)) i j = 0 := by
  have e : mk D (D.quantumSerre qVar (FreeAlgebra.ι (RatFunc ℚ)) i j) = mk D 0 :=
    RingQuot.mkAlgHom_rel (RatFunc ℚ) (.serre i j h)
  rw [map_zero, CartanDatum.map_quantumSerre] at e
  exact e

variable {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]

lemma freeLift_eq (x : I → A) (h : ∀ ⦃i j⦄, i ≠ j → D.quantumSerre qVar x i j = 0)
    {a b : FreeAlgebra (RatFunc ℚ) I} (hab : D.SerreRel a b) :
    FreeAlgebra.lift (RatFunc ℚ) x a = FreeAlgebra.lift (RatFunc ℚ) x b := by
  cases hab with
  | serre i j hij => simpa [CartanDatum.map_quantumSerre] using h hij

/-- Elements of an algebra that satisfy the quantum Serre relations give a homomorphism from
`f`. -/
def lift (x : I → A) (h : ∀ ⦃i j⦄, i ≠ j → D.quantumSerre qVar x i j = 0) :
    NegativeHalf D →ₐ[RatFunc ℚ] A :=
  RingQuot.liftAlgHom (RatFunc ℚ) ⟨FreeAlgebra.lift (RatFunc ℚ) x, fun _ _ => freeLift_eq x h⟩

@[simp] lemma lift_theta (x : I → A) (h : ∀ ⦃i j⦄, i ≠ j → D.quantumSerre qVar x i j = 0) (i : I) :
    lift x h (theta i) = x i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (RatFunc ℚ) _ _ _).trans (by simp)

/-- Two homomorphisms out of `f` that agree on every `θ_i` are equal. -/
@[ext] lemma algHom_ext {φ ψ : NegativeHalf D →ₐ[RatFunc ℚ] A}
    (h : ∀ i, φ (theta i) = ψ (theta i)) : φ = ψ :=
  RingQuot.ringQuot_ext' (RatFunc ℚ) φ ψ (FreeAlgebra.hom_ext (funext h))

/-- Induction on the structure of an element of `f`. -/
lemma induction {motive : NegativeHalf D → Prop}
    (algebraMap : ∀ r, motive (algebraMap (RatFunc ℚ) (NegativeHalf D) r))
    (theta : ∀ i, motive (theta i))
    (mul : ∀ a b, motive a → motive b → motive (a * b))
    (add : ∀ a b, motive a → motive b → motive (a + b)) (x : NegativeHalf D) : motive x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap r
  | grade1 i => exact theta i
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

/-- The divided power `θ_i^(n) = θ_i ^ n / [n]_{q_i}!`.


-/
def dividedPower (i : I) (n : ℕ) : NegativeHalf D :=
  (qFactorial (qVar ^ D.d i) n)⁻¹ • theta i ^ n

/-- The weight of a word in the index set: the number of times each index occurs. -/
def wordWeight (w : List I) : I →₀ ℕ := (w.map fun i => Finsupp.single i 1).sum

@[simp] lemma wordWeight_nil : wordWeight ([] : List I) = 0 := rfl

@[simp] lemma wordWeight_cons (i : I) (w : List I) :
    wordWeight (i :: w) = Finsupp.single i 1 + wordWeight w := by
  simp [wordWeight]

@[simp] lemma wordWeight_append (v w : List I) :
    wordWeight (v ++ w) = wordWeight v + wordWeight w := by
  simp [wordWeight]

/-- The homogeneous component `f_ν`: the span of the products of generators in which each `θ_i`
occurs `ν i` times.


-/
def weightSpace (ν : I →₀ ℕ) : Submodule (RatFunc ℚ) (NegativeHalf D) :=
  Submodule.span (RatFunc ℚ) {x | ∃ w : List I, wordWeight w = ν ∧ (w.map theta).prod = x}

lemma prod_mem_weightSpace (w : List I) :
    (w.map theta).prod ∈ weightSpace (D := D) (wordWeight w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

lemma one_mem_weightSpace : (1 : NegativeHalf D) ∈ weightSpace (D := D) 0 :=
  prod_mem_weightSpace []

lemma theta_mem_weightSpace (i : I) :
    theta i ∈ weightSpace (D := D) (Finsupp.single i 1) := by
  simpa using prod_mem_weightSpace (D := D) [i]

lemma mul_mem_weightSpace {μ ν : I →₀ ℕ} {x y : NegativeHalf D} (hx : x ∈ weightSpace μ)
    (hy : y ∈ weightSpace ν) : x * y ∈ weightSpace (μ + ν) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl, rfl⟩ := hx
      obtain ⟨w, rfl, rfl⟩ := hy
      simpa using prod_mem_weightSpace (D := D) (v ++ w)
    | zero => simp
    | add a b _ _ ha hb => simpa [mul_add] using add_mem ha hb
    | smul c a _ ha => simpa using Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => simpa [add_mul] using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

section SkewDerivation

open scoped Classical in
/-- The matrices `!![q ^ -(m·j) • θ_j, δ_mj; 0, θ_j]` satisfy the quantum Serre relations. -/
lemma quantumSerre_skewMatrix_theta (m : I) {i j : I} (h : i ≠ j) :
    D.quantumSerre qVar (fun l => skewMatrix ((qVar ^ (-D.dot m l) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
      (if l = m then 1 else 0) (theta (D := D) l)) i j = 0 := by
  rw [D.quantumSerre_skewMatrix qVar m theta h, quantumSerre_theta h, smul_zero]
  ext u v
  fin_cases u <;> fin_cases v <;> rfl

open scoped Classical in
/-- The representation of `f` by upper triangular matrices that encodes `e'_m`. -/
def skewHom (m : I) : NegativeHalf D →ₐ[RatFunc ℚ] Matrix (Fin 2) (Fin 2) (NegativeHalf D) :=
  lift _ fun _ _ h => quantumSerre_skewMatrix_theta m h

open scoped Classical in
@[simp] lemma skewHom_theta (m l : I) :
    skewHom (D := D) m (theta l) =
      skewMatrix ((qVar ^ (-D.dot m l) : (RatFunc ℚ)ˣ) : RatFunc ℚ)
        (if l = m then 1 else 0) (theta l) :=
  lift_theta _ _ l

lemma skewHom_lower (m : I) (x : NegativeHalf D) :
    skewHom m x 1 0 = 0 ∧ skewHom m x 1 1 = x := by
  induction x using induction with
  | algebraMap r => simp [Matrix.algebraMap_matrix_apply]
  | theta i => simp [skewMatrix]
  | mul a b ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The automorphism `σ_i` that multiplies the component of weight `ν` by `q ^ -(i·ν)`. -/
def twist (m : I) : NegativeHalf D →ₐ[RatFunc ℚ] NegativeHalf D where
  toFun x := skewHom m x 0 0
  map_one' := by simp
  map_mul' x y := by simp [Matrix.mul_apply, Fin.sum_univ_two, (skewHom_lower m y).1]
  map_zero' := by simp
  map_add' x y := by simp
  commutes' r := by simp [Matrix.algebraMap_matrix_apply]

@[simp] lemma twist_theta (m l : I) :
    twist (D := D) m (theta l) =
      ((qVar ^ (-D.dot m l) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • theta l := by
  simp [twist, skewMatrix]

/-- The skew derivation `e'_i` of `f`: the linear map with `e'_i θ_j = δ_ij` and
`e'_i (x * y) = e'_i x * y + q ^ -(i·|x|) x * e'_i y` for homogeneous `x`.
Here `r` is the comultiplication of `f`; the twist is used as the definition.


-/
def skewDerivation (m : I) : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D where
  toFun x := skewHom m x 0 1
  map_add' x y := by simp
  map_smul' c x := by simp

open scoped Classical in
@[simp] lemma skewDerivation_theta (m l : I) :
    skewDerivation (D := D) m (theta l) = if l = m then 1 else 0 := by
  by_cases h : l = m <;> simp [skewDerivation, skewMatrix, h]

@[simp] lemma skewDerivation_one (m : I) : skewDerivation (D := D) m 1 = 0 := by
  simp [skewDerivation]

lemma skewDerivation_mul (m : I) (x y : NegativeHalf D) :
    skewDerivation m (x * y) = skewDerivation m x * y + twist m x * skewDerivation m y := by
  simp [skewDerivation, twist, Matrix.mul_apply, Fin.sum_univ_two, (skewHom_lower m y).2,
    add_comm]

end SkewDerivation

section Bar

/-- The semilinear map to `f` from the monoid algebra on words, `c • w ↦ barQ c • θ_w`. -/
def barWords : MonoidAlgebra (RatFunc ℚ) (FreeMonoid I) →+* NegativeHalf D :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap (RatFunc ℚ) (NegativeHalf D)).comp barQ.toRingHom)
    (FreeMonoid.lift theta) fun x _ => Algebra.commute_algebraMap_left (barQ x) _

/-- The semilinear map from the free algebra to `f` that fixes every generator. -/
def freeBar : FreeAlgebra (RatFunc ℚ) I →+* NegativeHalf D :=
  barWords.comp FreeAlgebra.equivMonoidAlgebraFreeMonoid.toAlgHom.toRingHom

@[simp] lemma freeBar_algebraMap (r : RatFunc ℚ) :
    freeBar (D := D) (algebraMap (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) r) =
      algebraMap (RatFunc ℚ) (NegativeHalf D) (barQ r) := by
  simp [freeBar, barWords, MonoidAlgebra.liftNCRingHom,
    FreeAlgebra.equivMonoidAlgebraFreeMonoid]

@[simp] lemma freeBar_ι (i : I) :
    freeBar (D := D) (FreeAlgebra.ι (RatFunc ℚ) i) = theta i := by
  simp [freeBar, barWords, MonoidAlgebra.liftNCRingHom, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

lemma freeBar_quantumSerre {i j : I} (h : i ≠ j) :
    freeBar (D := D) (D.quantumSerre qVar (FreeAlgebra.ι (RatFunc ℚ)) i j) = 0 := by
  rw [← quantumSerre_theta (D := D) h]
  simp only [CartanDatum.quantumSerre, map_sum, Algebra.smul_def, map_mul, map_pow,
    freeBar_algebraMap, freeBar_ι, map_neg, map_one]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show barQ (qBinom (qVar ^ D.d i) (1 - D.a i j).toNat s) =
    qBinom (qVar ^ D.d i) (1 - D.a i j).toNat s from ?_]
  rw [show barQ _ = (barQ.toRingHom : RatFunc ℚ →+* RatFunc ℚ) _ from rfl, map_qBinom,
    ← qBinom_inv (qVar ^ D.d i)]
  congr 1
  ext
  simp [← inv_pow]

lemma freeBar_eq {a b : FreeAlgebra (RatFunc ℚ) I} (hab : D.SerreRel a b) :
    freeBar (D := D) a = freeBar b := by
  cases hab with
  | serre i j hij => simpa using freeBar_quantumSerre hij

/-- The bar involution of `f`: the ring automorphism that fixes every `θ_i` and sends `q` to
`q⁻¹`.

-/
def bar : NegativeHalf D →+* NegativeHalf D :=
  RingQuot.lift ⟨freeBar, fun _ _ => freeBar_eq⟩

lemma bar_mk (a : FreeAlgebra (RatFunc ℚ) I) : bar (mk D a) = freeBar a := by
  have e : mk D a = RingQuot.mkRingHom D.SerreRel a :=
    RingHom.congr_fun (RingQuot.mkAlgHom_coe (RatFunc ℚ) D.SerreRel) a
  rw [e]
  exact RingQuot.lift_mkRingHom_apply _ _ _

@[simp] lemma bar_algebraMap (r : RatFunc ℚ) :
    bar (algebraMap (RatFunc ℚ) (NegativeHalf D) r) = algebraMap _ _ (barQ r) := by
  rw [← (mk D).commutes, bar_mk, freeBar_algebraMap]

@[simp] lemma bar_theta (i : I) : bar (theta (D := D) i) = theta i := by
  rw [theta, bar_mk, freeBar_ι, theta]

@[simp] lemma bar_bar (x : NegativeHalf D) : bar (bar x) = x := by
  induction x using induction with
  | algebraMap r => simp
  | theta i => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

lemma bar_smul (c : RatFunc ℚ) (x : NegativeHalf D) : bar (c • x) = barQ c • bar x := by
  rw [Algebra.smul_def, map_mul, bar_algebraMap, ← Algebra.smul_def]

end Bar

variable (D) in
/-- The integral form `_A f`: the `ℤ[q, q⁻¹]`-subalgebra of `f` generated by all divided powers
`θ_i^(n)`.


-/
def integralForm : Subalgebra (LaurentPolynomial ℤ) (NegativeHalf D) :=
  Algebra.adjoin (LaurentPolynomial ℤ) (Set.range fun p : I × ℕ => dividedPower p.1 p.2)

lemma dividedPower_mem_integralForm (i : I) (n : ℕ) :
    dividedPower i n ∈ integralForm D :=
  Algebra.subset_adjoin ⟨(i, n), rfl⟩

end NegativeHalf

end Canon
