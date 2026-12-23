import Canon.Other.Proofs.QuantumGroup.SignedSequence
import Canon.Other.Proofs.QuantumGroup.GenericParameter
import Canon.Other.Proofs.QuantumGroup.Serre
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Idempotented quantum groups

The idempotented (modified) quantum group `U̇` of a root datum over `ℚ(q)`, presented by the
idempotents `1_λ` and the elements `E_i 1_λ`, `F_i 1_λ`. It is recorded as a linear category whose
objects are the weights and whose space of morphisms from `λ` to `μ` is `1_μ U̇ 1_λ`; composition is
the product. We also define divided powers, the integral form over `ℤ[q, q⁻¹]` and the bar
involution.
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace RootDatum

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I} (R : RootDatum D X)

/-- Formal linear combinations over `ℚ(q)` of signed sequences, with concatenation as product. -/
abbrev FreeWord (I : Type*) := MonoidAlgebra (RatFunc ℚ) (FreeMonoid (SignedIndex I))

/-- The formal combination that consists of one signed sequence with coefficient one. -/
def word (w : SignedSequence I) : FreeWord I := MonoidAlgebra.single (FreeMonoid.ofList w) 1

@[simp] lemma word_nil : word ([] : SignedSequence I) = 1 := rfl

lemma word_append (v w : SignedSequence I) : word (v ++ w) = word v * word w := by
  simp [word, MonoidAlgebra.single_mul_single, FreeMonoid.ofList_append]

/-- The defining relations of `U̇` at the weight `ν`, written as elements that must act as zero
on `1_ν`: `E_i F_j - F_j E_i` for `i ≠ j`, `E_i F_i - F_i E_i - [⟨h_i, ν⟩]_i`, and the quantum
Serre elements of the `E`s and of the `F`s.



-/
inductive IsUdotRelation (ν : X) : FreeWord I → Prop
  | commute (i j : I) (h : i ≠ j) :
      IsUdotRelation ν (word [.pos i, .neg j] - word [.neg j, .pos i])
  | commutator (i : I) :
      IsUdotRelation ν (word [.pos i, .neg i] - word [.neg i, .pos i]
        - qInt (qVar ^ D.d i) (R.coroot i ν) • (1 : FreeWord I))
  | serrePos (i j : I) (h : i ≠ j) :
      IsUdotRelation ν
        (D.quantumSerre qVar (fun k => word [SignedIndex.pos k]) i j)
  | serreNeg (i j : I) (h : i ≠ j) :
      IsUdotRelation ν
        (D.quantumSerre qVar (fun k => word [SignedIndex.neg k]) i j)

/-- The subspace of combinations that vanish on `1_λ`: it is spanned by the products `u r v` of
words `u`, `v` and a defining relation `r` at the weight reached by `v` from `λ`. -/
def relationSpan (lam : X) : Submodule (RatFunc ℚ) (FreeWord I) :=
  Submodule.span (RatFunc ℚ)
    {x | ∃ u v r, R.IsUdotRelation (lam + R.seqWeight v) r ∧ x = word u * r * word v}

/-- The subspace spanned by the words that lead from the weight `λ` to the weight `μ`. -/
def wordSpan (lam mu : X) : Submodule (RatFunc ℚ) (FreeWord I) :=
  Submodule.span (RatFunc ℚ) {x | ∃ w, lam + R.seqWeight w = mu ∧ x = word w}

lemma word_mem_wordSpan {lam mu : X} {w : SignedSequence I} (h : lam + R.seqWeight w = mu) :
    word w ∈ R.wordSpan lam mu :=
  Submodule.subset_span ⟨w, h, rfl⟩

lemma mul_mem_wordSpan {lam mu nu : X} {x y : FreeWord I} (hx : x ∈ R.wordSpan mu nu)
    (hy : y ∈ R.wordSpan lam mu) : x * y ∈ R.wordSpan lam nu := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v, hv, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨w, hw, rfl⟩ := hb
      rw [← word_append]
      refine R.word_mem_wordSpan ?_
      rw [seqWeight_append, ← hv, ← hw]
      abel
    | zero => simp
    | add b c _ _ hb hc => simpa [mul_add] using add_mem hb hc
    | smul t b _ hb => simpa using Submodule.smul_mem _ t hb
  | zero => simp
  | add b c _ _ hb hc => simpa [add_mul] using add_mem hb hc
  | smul t b _ hb => simpa using Submodule.smul_mem _ t hb

lemma word_mul_mem_relationSpan (w : SignedSequence I) {lam : X} {x : FreeWord I}
    (hx : x ∈ R.relationSpan lam) : word w * x ∈ R.relationSpan lam := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, v, r, hr, rfl⟩ := ha
    exact Submodule.subset_span ⟨w ++ u, v, r, hr, by rw [word_append]; simp [mul_assoc]⟩
  | zero => simp
  | add b c _ _ hb hc => simpa [mul_add] using add_mem hb hc
  | smul t b _ hb => simpa using Submodule.smul_mem _ t hb

lemma mul_mem_relationSpan_left {lam mu nu : X} {x y : FreeWord I} (hx : x ∈ R.wordSpan mu nu)
    (hy : y ∈ R.relationSpan lam) : x * y ∈ R.relationSpan lam := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, -, rfl⟩ := ha
    exact R.word_mul_mem_relationSpan w hy
  | zero => simp
  | add b c _ _ hb hc => simpa [add_mul] using add_mem hb hc
  | smul t b _ hb => simpa using Submodule.smul_mem _ t hb

lemma mul_mem_relationSpan_right {lam mu : X} {x y : FreeWord I} (hx : x ∈ R.relationSpan mu)
    (hy : y ∈ R.wordSpan lam mu) : x * y ∈ R.relationSpan lam := by
  induction hy using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨w, hw, rfl⟩ := hb
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u, v, r, hr, rfl⟩ := ha
      refine Submodule.subset_span ⟨u, v ++ w, r, ?_, by rw [word_append]; simp [mul_assoc]⟩
      convert hr using 1
      rw [seqWeight_append, ← hw]
      abel
    | zero => simp
    | add b c _ _ hb hc => simpa [add_mul] using add_mem hb hc
    | smul t b _ hb => simpa using Submodule.smul_mem _ t hb
  | zero => simp
  | add b c _ _ hb hc => simpa [mul_add] using add_mem hb hc
  | smul t b _ hb => simpa using Submodule.smul_mem _ t hb

/-- The space `1_μ U̇ 1_λ`: combinations of signed sequences from `λ` to `μ`, modulo those that
vanish on `1_λ`.



-/
def IdempotentedHom (lam mu : X) : Type _ :=
  R.wordSpan lam mu ⧸ (R.relationSpan lam).comap (R.wordSpan lam mu).subtype

instance (lam mu : X) : AddCommGroup (R.IdempotentedHom lam mu) :=
  inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (lam mu : X) : Module (RatFunc ℚ) (R.IdempotentedHom lam mu) :=
  inferInstanceAs (Module (RatFunc ℚ) (_ ⧸ _))

/-- The class of a combination of words in `1_μ U̇ 1_λ`. -/
def toHom (lam mu : X) : R.wordSpan lam mu →ₗ[RatFunc ℚ] R.IdempotentedHom lam mu :=
  Submodule.mkQ _

/-- The element `E_{s₁} ⋯ E_{sₘ} 1_λ` of a signed sequence leading from `λ` to `μ`.

-/
def ofSeq {lam mu : X} (w : SignedSequence I) (h : lam + R.seqWeight w = mu) :
    R.IdempotentedHom lam mu :=
  R.toHom lam mu ⟨word w, R.word_mem_wordSpan h⟩

/-- The idempotent `1_λ`, the class of the empty sequence. -/
def idempotent (lam : X) : R.IdempotentedHom lam lam := R.ofSeq [] (by simp)

lemma toHom_surjective (lam mu : X) : Function.Surjective (R.toHom lam mu) :=
  Submodule.mkQ_surjective _

lemma toHom_eq_zero {lam mu : X} {x : R.wordSpan lam mu} :
    R.toHom lam mu x = 0 ↔ (x : FreeWord I) ∈ R.relationSpan lam :=
  Submodule.Quotient.mk_eq_zero _

/-- Concatenation of combinations of words, with values in `1_ν U̇ 1_λ`. -/
def concatToHom (lam mu nu : X) :
    R.wordSpan mu nu →ₗ[RatFunc ℚ] R.wordSpan lam mu →ₗ[RatFunc ℚ] R.IdempotentedHom lam nu :=
  LinearMap.mk₂ (RatFunc ℚ)
    (fun x y => R.toHom lam nu ⟨(x : FreeWord I) * y, R.mul_mem_wordSpan x.2 y.2⟩)
    (fun a b y => by rw [← map_add]; exact congrArg _ (Subtype.ext (add_mul _ _ _)))
    (fun t a y => by rw [← map_smul]; exact congrArg _ (Subtype.ext (smul_mul_assoc t _ _)))
    (fun a b y => by rw [← map_add]; exact congrArg _ (Subtype.ext (mul_add _ _ _)))
    (fun t a y => by rw [← map_smul]; exact congrArg _ (Subtype.ext (mul_smul_comm t _ _)))

/-- Concatenation with a fixed left factor, on `1_μ U̇ 1_λ`. -/
def concatQuotient (lam mu nu : X) :
    R.wordSpan mu nu →ₗ[RatFunc ℚ]
      R.IdempotentedHom lam mu →ₗ[RatFunc ℚ] R.IdempotentedHom lam nu where
  toFun x := Submodule.liftQ _ (R.concatToHom lam mu nu x)
    fun _ hy => R.toHom_eq_zero.2 (R.mul_mem_relationSpan_left x.2 hy)
  map_add' a b := Submodule.linearMap_qext _ (LinearMap.ext fun y => by
    show R.concatToHom lam mu nu (a + b) y =
      R.concatToHom lam mu nu a y + R.concatToHom lam mu nu b y
    simp)
  map_smul' t a := Submodule.linearMap_qext _ (LinearMap.ext fun y => by
    show R.concatToHom lam mu nu (t • a) y = t • R.concatToHom lam mu nu a y
    simp)

/-- The product `1_ν U̇ 1_μ × 1_μ U̇ 1_λ → 1_ν U̇ 1_λ`, induced by concatenation of signed sequences.

-/
def idempotentedMul (lam mu nu : X) :
    R.IdempotentedHom mu nu →ₗ[RatFunc ℚ]
      R.IdempotentedHom lam mu →ₗ[RatFunc ℚ] R.IdempotentedHom lam nu :=
  Submodule.liftQ _ (R.concatQuotient lam mu nu) fun _ hx =>
    Submodule.linearMap_qext _ (LinearMap.ext fun y =>
      R.toHom_eq_zero.2 (R.mul_mem_relationSpan_right hx y.2))

lemma idempotentedMul_toHom {lam mu nu : X} (x : R.wordSpan mu nu) (y : R.wordSpan lam mu) :
    R.idempotentedMul lam mu nu (R.toHom mu nu x) (R.toHom lam mu y) =
      R.toHom lam nu ⟨(x : FreeWord I) * y, R.mul_mem_wordSpan x.2 y.2⟩ := rfl

lemma idempotentedMul_ofSeq {lam mu nu : X} {v w : SignedSequence I}
    (hv : mu + R.seqWeight v = nu) (hw : lam + R.seqWeight w = mu) :
    R.idempotentedMul lam mu nu (R.ofSeq v hv) (R.ofSeq w hw) =
      R.ofSeq (v ++ w) (by rw [seqWeight_append, ← hv, ← hw]; abel) := by
  rw [ofSeq, ofSeq, idempotentedMul_toHom]
  exact congrArg _ (Subtype.ext (word_append v w).symm)

lemma idempotentedMul_idempotent_left {lam mu : X} (f : R.IdempotentedHom lam mu) :
    R.idempotentedMul lam mu mu (R.idempotent mu) f = f := by
  obtain ⟨x, rfl⟩ := R.toHom_surjective _ _ f
  rw [idempotent, ofSeq, idempotentedMul_toHom]
  exact congrArg _ (Subtype.ext (by simp))

lemma idempotentedMul_idempotent_right {lam mu : X} (f : R.IdempotentedHom lam mu) :
    R.idempotentedMul lam lam mu f (R.idempotent lam) = f := by
  obtain ⟨x, rfl⟩ := R.toHom_surjective _ _ f
  rw [idempotent, ofSeq, idempotentedMul_toHom]
  exact congrArg _ (Subtype.ext (by simp))

lemma idempotentedMul_assoc {lam mu nu rho : X} (h : R.IdempotentedHom nu rho)
    (g : R.IdempotentedHom mu nu) (f : R.IdempotentedHom lam mu) :
    R.idempotentedMul lam mu rho (R.idempotentedMul mu nu rho h g) f =
      R.idempotentedMul lam nu rho h (R.idempotentedMul lam mu nu g f) := by
  obtain ⟨x, rfl⟩ := R.toHom_surjective _ _ f
  obtain ⟨y, rfl⟩ := R.toHom_surjective _ _ g
  obtain ⟨z, rfl⟩ := R.toHom_surjective _ _ h
  simp only [idempotentedMul_toHom]
  exact congrArg _ (Subtype.ext (mul_assoc _ _ _))

/-! ### Bar involution -/

/-- The bar map on combinations of words: it fixes every word and conjugates the coefficients. -/
def barWord : FreeWord I →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)] FreeWord I where
  toFun := MonoidAlgebra.mapRingHom _ (barQ : RatFunc ℚ →+* RatFunc ℚ)
  map_add' := map_add _
  map_smul' t x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    simp [MonoidAlgebra.coe_algebraMap]

@[simp] lemma barWord_word (w : SignedSequence I) : barWord (word w) = word w := by
  simp [barWord, word]

lemma barWord_mul (x y : FreeWord I) : barWord (x * y) = barWord x * barWord y :=
  map_mul (MonoidAlgebra.mapRingHom _ (barQ : RatFunc ℚ →+* RatFunc ℚ)) x y

lemma barWord_pow (x : FreeWord I) (n : ℕ) : barWord (x ^ n) = barWord x ^ n :=
  map_pow (MonoidAlgebra.mapRingHom _ (barQ : RatFunc ℚ →+* RatFunc ℚ)) x n

lemma barWord_isUdotRelation {ν : X} {r : FreeWord I} (h : R.IsUdotRelation ν r) :
    barWord r = r := by
  have hu : ∀ i,
      Units.map ((barQ : RatFunc ℚ →+* RatFunc ℚ) : RatFunc ℚ →* RatFunc ℚ) (qVar ^ D.d i) =
      (qVar ^ D.d i)⁻¹ := fun i => by
    ext
    simp [inv_pow]
  induction h with
  | commute i j h => simp [map_sub]
  | commutator i =>
    rw [map_sub, map_sub, LinearMap.map_smulₛₗ, map_qInt, hu, qInt_inv, ← word_nil,
      barWord_word, barWord_word, barWord_word]
  | serrePos i j h =>
    simp only [CartanDatum.quantumSerre, map_sum, LinearMap.map_smulₛₗ, map_mul, map_pow, map_neg,
      map_one, map_qBinom, hu, qBinom_inv, barWord_mul, barWord_pow, barWord_word]
  | serreNeg i j h =>
    simp only [CartanDatum.quantumSerre, map_sum, LinearMap.map_smulₛₗ, map_mul, map_pow, map_neg,
      map_one, map_qBinom, hu, qBinom_inv, barWord_mul, barWord_pow, barWord_word]

lemma barWord_mem_relationSpan {lam : X} {x : FreeWord I} (hx : x ∈ R.relationSpan lam) :
    barWord x ∈ R.relationSpan lam := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, v, r, hr, rfl⟩ := ha
    exact Submodule.subset_span ⟨u, v, r, hr, by
      rw [barWord_mul, barWord_mul, barWord_word, barWord_word, R.barWord_isUdotRelation hr]⟩
  | zero => simp
  | add b c _ _ hb hc => simpa using add_mem hb hc
  | smul t b _ hb => simpa [LinearMap.map_smulₛₗ] using Submodule.smul_mem _ (barQ t) hb

lemma barWord_mem_wordSpan {lam mu : X} {x : FreeWord I} (hx : x ∈ R.wordSpan lam mu) :
    barWord x ∈ R.wordSpan lam mu := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w, hw, rfl⟩ := ha
    rw [barWord_word]
    exact R.word_mem_wordSpan hw
  | zero => simp
  | add b c _ _ hb hc => simpa using add_mem hb hc
  | smul t b _ hb => simpa [LinearMap.map_smulₛₗ] using Submodule.smul_mem _ (barQ t) hb

/-- The bar involution `ψ` on `1_μ U̇ 1_λ`: it is antilinear over `ℚ(q)` for `q ↦ q⁻¹` and fixes
every monomial `E_{s₁} ⋯ E_{sₘ} 1_λ`, in particular every `1_λ`.



-/
def idempotentedBar (lam mu : X) :
    R.IdempotentedHom lam mu →ₛₗ[(barQ : RatFunc ℚ →+* RatFunc ℚ)] R.IdempotentedHom lam mu :=
  Submodule.mapQ _ _
    ((barWord.domRestrict (R.wordSpan lam mu)).codRestrict (R.wordSpan lam mu)
      fun x => R.barWord_mem_wordSpan x.2)
    fun _ hx => R.barWord_mem_relationSpan hx

@[simp] lemma idempotentedBar_ofSeq {lam mu : X} (w : SignedSequence I)
    (h : lam + R.seqWeight w = mu) :
    R.idempotentedBar lam mu (R.ofSeq w h) = R.ofSeq w h :=
  congrArg (Submodule.Quotient.mk (p := (R.relationSpan lam).comap (R.wordSpan lam mu).subtype))
    (Subtype.ext (barWord_word w))

/-! ### Divided powers and the integral form -/

/-- The product of divided powers `E_{s₁}^(a₁) ⋯ E_{sₘ}^(aₘ) 1_λ`, where
`E_i^(a) = E_i^a / [a]_i!` and `F_i^(a) = F_i^a / [a]_i!`.


-/
def dividedMonomial {lam mu : X} (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu) : R.IdempotentedHom lam mu :=
  (s.map fun p => (qFactorial (qVar ^ D.d p.1.index) p.2 : RatFunc ℚ)⁻¹).prod •
    R.ofSeq (expandDivided s) h

lemma idempotentedMul_dividedMonomial {lam mu nu : X} {s t : List (SignedIndex I × ℕ)}
    (hs : mu + R.seqWeight (expandDivided s) = nu)
    (ht : lam + R.seqWeight (expandDivided t) = mu) :
    R.idempotentedMul lam mu nu (R.dividedMonomial s hs) (R.dividedMonomial t ht) =
      R.dividedMonomial (s ++ t)
        (by rw [expandDivided_append, seqWeight_append, ← hs, ← ht]; abel) := by
  simp only [dividedMonomial, map_smul, LinearMap.smul_apply, R.idempotentedMul_ofSeq hs ht,
    smul_smul, List.map_append, List.prod_append, expandDivided_append]
  rw [mul_comm]

@[simp] lemma idempotentedBar_dividedMonomial {lam mu : X} (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu) :
    R.idempotentedBar lam mu (R.dividedMonomial s h) = R.dividedMonomial s h := by
  rw [dividedMonomial, LinearMap.map_smulₛₗ, idempotentedBar_ofSeq, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun p _ => ?_
  have hu : Units.map ((barQ : RatFunc ℚ →+* RatFunc ℚ) : RatFunc ℚ →* RatFunc ℚ)
      (qVar ^ D.d p.1.index) =
      (qVar ^ D.d p.1.index)⁻¹ := by ext; simp [inv_pow]
  simp only [Function.comp_apply, map_inv₀, map_qFactorial, hu, qFactorial_inv]

/-- The integral form `1_μ (_A U̇) 1_λ`: the `ℤ[q, q⁻¹]`-span of the products of divided powers
from `λ` to `μ`. The empty product gives `1_λ`.


-/
def integralForm (lam mu : X) : Submodule integralLaurent (R.IdempotentedHom lam mu) :=
  Submodule.span integralLaurent
    {x | ∃ (s : List (SignedIndex I × ℕ)) (h : lam + R.seqWeight (expandDivided s) = mu),
      x = R.dividedMonomial s h}

lemma dividedMonomial_mem_integralForm {lam mu : X} (s : List (SignedIndex I × ℕ))
    (h : lam + R.seqWeight (expandDivided s) = mu) :
    R.dividedMonomial s h ∈ R.integralForm lam mu :=
  Submodule.subset_span ⟨s, h, rfl⟩

lemma idempotent_mem_integralForm (lam : X) :
    R.idempotent lam ∈ R.integralForm lam lam :=
  Submodule.subset_span ⟨[], by simp, by simp [idempotent, dividedMonomial]⟩

lemma idempotentedMul_mem_integralForm {lam mu nu : X} {x : R.IdempotentedHom mu nu}
    {y : R.IdempotentedHom lam mu} (hx : x ∈ R.integralForm mu nu)
    (hy : y ∈ R.integralForm lam mu) :
    R.idempotentedMul lam mu nu x y ∈ R.integralForm lam nu := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, hs, rfl⟩ := ha
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨t, ht, rfl⟩ := hb
      rw [R.idempotentedMul_dividedMonomial hs ht]
      exact R.dividedMonomial_mem_integralForm _ _
    | zero => simp
    | add b c _ _ hb hc => simpa using add_mem hb hc
    | smul t b _ hb =>
      simpa [Subring.smul_def] using Submodule.smul_mem _ t hb
  | zero => simp
  | add b c _ _ hb hc => simpa using add_mem hb hc
  | smul t b _ hb => simpa [Subring.smul_def] using Submodule.smul_mem _ t hb

lemma barQ_mem_integralLaurent {t : RatFunc ℚ} (h : t ∈ integralLaurent) :
    barQ t ∈ integralLaurent := by
  obtain ⟨f, rfl⟩ := h
  induction f using LaurentPolynomial.induction_on' with
  | add p r hp hr =>
    rw [map_add, map_add]
    exact add_mem hp hr
  | C_mul_T n a =>
    refine ⟨LaurentPolynomial.C a * LaurentPolynomial.T (-n), ?_⟩
    simp [integralLaurentHom, Units.val_zpow_eq_zpow_val]

lemma idempotentedBar_mem_integralForm {lam mu : X} {x : R.IdempotentedHom lam mu}
    (hx : x ∈ R.integralForm lam mu) :
    R.idempotentedBar lam mu x ∈ R.integralForm lam mu := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s, hs, rfl⟩ := ha
    rw [idempotentedBar_dividedMonomial]
    exact R.dividedMonomial_mem_integralForm s hs
  | zero => simp
  | add b c _ _ hb hc => simpa using add_mem hb hc
  | smul t b _ hb =>
    simpa [Subring.smul_def, LinearMap.map_smulₛₗ] using
      Submodule.smul_mem _ (⟨barQ t, barQ_mem_integralLaurent t.2⟩ : integralLaurent) hb

/-- The bar involution of the integral form, as an additive map: the restriction of `ψ`.



-/
def integralBar (lam mu : X) : R.integralForm lam mu →+ R.integralForm lam mu where
  toFun x := ⟨R.idempotentedBar lam mu x, R.idempotentedBar_mem_integralForm x.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

end RootDatum

/-! ### The categories -/

variable {I X : Type*} [AddCommGroup X] {D : CartanDatum I}

namespace RootDatum

variable (R : RootDatum D X)

/-- The category with the weights as objects, `1_μ U̇ 1_λ` as morphisms from `λ` to `μ`, the
idempotents `1_λ` as identities and the product, in reversed order, as composition. -/
@[reducible] def udotCategory : Category X where
  Hom lam mu := R.IdempotentedHom lam mu
  id lam := R.idempotent lam
  comp {lam mu nu} f g := R.idempotentedMul lam mu nu g f
  id_comp f := R.idempotentedMul_idempotent_right f
  comp_id f := R.idempotentedMul_idempotent_left f
  assoc f g h := (R.idempotentedMul_assoc h g f).symm

/-- The addition of the pieces `1_μ U̇ 1_λ` makes the category preadditive. -/
@[reducible] def udotPreadditive : @Preadditive X R.udotCategory :=
  letI := R.udotCategory
  { homGroup := fun lam mu => inferInstanceAs (AddCommGroup (R.IdempotentedHom lam mu))
    add_comp := fun lam mu nu f f' g => by
      exact (R.idempotentedMul lam mu nu g).map_add f f'
    comp_add := fun lam mu nu f g g' => by
      exact (R.idempotentedMul lam mu nu).map_add₂ g g' f }

/-- The scalars make the category linear over `ℚ(q)`. -/
@[reducible] def udotLinear :
    @Linear (RatFunc ℚ) _ X R.udotCategory R.udotPreadditive :=
  letI := R.udotCategory
  letI := R.udotPreadditive
  { homModule := fun lam mu => inferInstanceAs (Module (RatFunc ℚ) (R.IdempotentedHom lam mu))
    smul_comp := fun lam mu nu t f g => by
      exact (R.idempotentedMul lam mu nu g).map_smul t f
    comp_smul := fun lam mu nu f t g => by
      exact (R.idempotentedMul lam mu nu).map_smul₂ t g f }

/-- The product of the integral form, bilinear over `ℤ[q, q⁻¹]`. -/
def integralMul (lam mu nu : X) :
    R.integralForm mu nu →ₗ[integralLaurent]
      R.integralForm lam mu →ₗ[integralLaurent] R.integralForm lam nu :=
  LinearMap.mk₂ integralLaurent
    (fun g f => ⟨R.idempotentedMul lam mu nu g.1 f.1, R.idempotentedMul_mem_integralForm g.2 f.2⟩)
    (fun g g' f => Subtype.ext ((R.idempotentedMul lam mu nu).map_add₂ g.1 g'.1 f.1))
    (fun t g f => Subtype.ext ((R.idempotentedMul lam mu nu).map_smul₂ (t : RatFunc ℚ) g.1 f.1))
    (fun g f f' => Subtype.ext ((R.idempotentedMul lam mu nu g.1).map_add f.1 f'.1))
    (fun t g f => Subtype.ext ((R.idempotentedMul lam mu nu g.1).map_smul (t : RatFunc ℚ) f.1))

/-- The category with the weights as objects and the integral pieces `1_μ (_A U̇) 1_λ` as
morphisms, composed by the product. -/
@[reducible] def integralUdotCategory : Category X where
  Hom lam mu := R.integralForm lam mu
  id lam := ⟨R.idempotent lam, R.idempotent_mem_integralForm lam⟩
  comp {lam mu nu} f g := R.integralMul lam mu nu g f
  id_comp f := Subtype.ext (R.idempotentedMul_idempotent_right f.1)
  comp_id f := Subtype.ext (R.idempotentedMul_idempotent_left f.1)
  assoc f g h := Subtype.ext (R.idempotentedMul_assoc h.1 g.1 f.1).symm


/-- The addition of the integral forms makes the category preadditive. -/
@[reducible] def integralUdotPreadditive : @Preadditive X R.integralUdotCategory :=
  letI := R.integralUdotCategory
  { homGroup := fun lam mu => inferInstanceAs (AddCommGroup (R.integralForm lam mu))
    add_comp := fun lam mu nu f f' g => by
      exact (R.integralMul lam mu nu g).map_add f f'
    comp_add := fun lam mu nu f g g' => by
      exact (R.integralMul lam mu nu).map_add₂ g g' f }

/-- The scalars make the category of integral forms linear over `ℤ[q, q⁻¹]`. -/
@[reducible] def integralUdotLinear :
    @Linear integralLaurent _ X R.integralUdotCategory R.integralUdotPreadditive :=
  letI := R.integralUdotCategory
  letI := R.integralUdotPreadditive
  { homModule := fun lam mu => inferInstanceAs (Module integralLaurent (R.integralForm lam mu))
    smul_comp := fun lam mu nu t f g => by
      exact (R.integralMul lam mu nu g).map_smul t f
    comp_smul := fun lam mu nu f t g => by
      exact (R.integralMul lam mu nu).map_smul₂ t g f }

end RootDatum

/-- The idempotented quantum group `U̇` of a root datum over `ℚ(q)`, as a linear category: the
objects are the weights, the morphisms from `λ` to `μ` form `1_μ U̇ 1_λ`, the identity of `λ` is
`1_λ` and composition is the product.




-/
def IdempotentedQuantumGroup (R : RootDatum D X) :
    Bundled fun α => Σ' (c : Category α) (p : @Preadditive α c), @Linear (RatFunc ℚ) _ α c p :=
  ⟨X, R.udotCategory, R.udotPreadditive, R.udotLinear⟩

namespace IdempotentedQuantumGroup

variable {R : RootDatum D X}

/-- The weight of an object. -/
def weight (a : IdempotentedQuantumGroup R) : X := a

instance : Category (IdempotentedQuantumGroup R) := (IdempotentedQuantumGroup R).str.1

instance : Preadditive (IdempotentedQuantumGroup R) := (IdempotentedQuantumGroup R).str.2.1

instance : Linear (RatFunc ℚ) (IdempotentedQuantumGroup R) := (IdempotentedQuantumGroup R).str.2.2

end IdempotentedQuantumGroup

/-- Lusztig's integral form `_A U̇` over `A = ℤ[q, q⁻¹]` as a linear category: the objects are the
weights, the morphisms from `λ` to `μ` form `1_μ (_A U̇) 1_λ` and composition is the product.




-/
def IntegralIdempotentedQuantumGroup (R : RootDatum D X) :
    Bundled fun α => Σ' (c : Category α) (p : @Preadditive α c), @Linear integralLaurent _ α c p :=
  ⟨X, R.integralUdotCategory, R.integralUdotPreadditive, R.integralUdotLinear⟩

namespace IntegralIdempotentedQuantumGroup

variable {R : RootDatum D X}

/-- The weight of an object. -/
def weight (a : IntegralIdempotentedQuantumGroup R) : X := a

instance : Category (IntegralIdempotentedQuantumGroup R) :=
  (IntegralIdempotentedQuantumGroup R).str.1

instance : Preadditive (IntegralIdempotentedQuantumGroup R) :=
  (IntegralIdempotentedQuantumGroup R).str.2.1

instance : Linear integralLaurent (IntegralIdempotentedQuantumGroup R) :=
  (IntegralIdempotentedQuantumGroup R).str.2.2

end IntegralIdempotentedQuantumGroup

end Canon
