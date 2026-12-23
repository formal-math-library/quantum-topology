/-
Tests of the ring structure of the summands of the arc algebra.
-/
import Canon.Lemmas.FurtherTheory.CircleTheory.LabelPieces
import Canon.Lemmas.Links3.Khovanov.SummandProduct
import Canon.Published3.ArcAlgebra.SummandRing
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The rings `_b(Hⁿ)_a`, tested

* The product of `_a(Hⁿ)_a` is that of the arc algebra, so `_a(Hⁿ)_a` is a subring with the unit
  `1_a`; the elements `1_a` add up to the unit of `Hⁿ`, and `_b(Hⁿ)_a = 1_b Hⁿ 1_a`.
* The element of `H¹` with the label `X` on its circle goes to `X`.
* For the two matchings `a ≠ b` of four points `_b(H²)_a` is the ring `A`, and `_a(H²)_a` is not.
-/

namespace Published3.ArcAlgebra.SummandRingSanity

open KhovanovArc
open scoped TensorProduct DualNumber

variable {n : ℕ}

/-- The ring `_a(Hⁿ)_a` has the product of the arc algebra. -/
theorem coe_mul_eq (a : Matching n) (x y : summand a a) :
    ((x * y : summand a a) : ArcAlgebra n) = x * y :=
  coe_mul x y

/-- The units of the rings `_a(Hⁿ)_a` add up to the unit of the arc algebra. -/
theorem sum_one (n : ℕ) : ∑ a : Matching n, ((1 : summand a a) : ArcAlgebra n) = 1 :=
  sum_coe_one n

/-- The summand `_b(Hⁿ)_a` is `1_b Hⁿ 1_a`. -/
theorem mem_summand_iff (b a : Matching n) (x : ArcAlgebra n) :
    x ∈ summand b a ↔ ∃ y : ArcAlgebra n,
      ((1 : summand b b) : ArcAlgebra n) * y * (1 : summand a a) = x := by
  constructor
  · intro hx
    exact ⟨x, by rw [coe_one_mul ⟨x, hx⟩, mul_coe_one ⟨x, hx⟩]⟩
  · rintro ⟨y, rfl⟩
    exact coe_one_mul_mul_coe_one_mem b a y

/-- The rank of the summand `_b(Hⁿ)_a` is the number of labellings of its circles. -/
theorem finrank_summand (b a : Matching n) :
    Module.finrank ℤ (summand b a) =
      2 ^ Fintype.card (Circle (vertical n) (verticalState n) a b) := by
  rw [((summandEquiv b a).toAddEquiv.toIntLinearEquiv.trans
    (FurtherTheory.CircleTheory.labelEquiv _)).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fun, Fintype.card_bool]

/-- For the two matchings of four points, `_a(H²)_a` has rank four and `_b(H²)_a` has rank two for
`a ≠ b`. -/
theorem finrank_summand_two (a b : Matching 2) :
    Module.finrank ℤ (summand b a) = if a = b then 4 else 2 := by
  have h : ∀ a b : Matching 2, 2 ^ Fintype.card (Circle (vertical 2) (verticalState 2) a b) =
      if a = b then 4 else 2 := by
    decide +kernel
  rw [finrank_summand, h]

/-- For `a ≠ b` the ring `_b(H²)_a` is the ring `A` of the one circle of `W(b) a`. -/
theorem nonempty_ringEquiv (a b : Matching 2) (hab : a ≠ b) : Nonempty (summand b a ≃+* ℤ[ε]) := by
  have h : ∀ a b : Matching 2, a ≠ b →
      Fintype.card (Circle (vertical 2) (verticalState 2) a b) = 1 := by
    decide +kernel
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 (h a b hab)
  have : Subsingleton (Circle (vertical 2) (verticalState 2) a b) :=
    ⟨fun x y => (hi x).trans (hi y).symm⟩
  let f := PiTensorProduct.singleAlgHom (R := ℤ)
    (A := fun _ : Circle (vertical 2) (verticalState 2) a b => ℤ[ε]) i
  have hf : ∀ x, PiTensorProduct.subsingletonEquiv i (f x) = x := fun x => by
    simp [f]
  refine ⟨(summandEquiv b a).trans (RingEquiv.ofBijective f.toRingHom ⟨?_, fun t => ?_⟩).symm⟩
  · exact Function.LeftInverse.injective hf
  · exact ⟨PiTensorProduct.subsingletonEquiv i t,
      (PiTensorProduct.subsingletonEquiv i).injective (hf _)⟩

/-- The ring `_a(H²)_a` is not `A`. -/
theorem isEmpty_ringEquiv (a : Matching 2) : IsEmpty (summand a a ≃+* ℤ[ε]) := by
  refine ⟨fun e => ?_⟩
  have h := (e.toAddEquiv.toIntLinearEquiv.trans
    FurtherTheory.CircleTheory.coeffEquiv).finrank_eq
  rw [finrank_summand_two, if_pos rfl, Module.finrank_fintype_fun_eq_card,
    Fintype.card_bool] at h
  omega

/-- The element of `H¹` with the label `X` on the one circle goes to `X`, and the one with the
label `1` goes to `1`. -/
theorem summandEquiv_label (a : Matching 1) (t : Bool) (x : summand a a)
    (hx : ∀ v : Generator (vertical 1) (verticalState 1),
      (x : ArcAlgebra 1) v = if ∀ C, v.2 C = t then 1 else 0) :
    summandEquiv a a x = ⨂ₜ[ℤ] _, if t then ε else 1 := by
  refine LabelTensor.ext_evalAt fun ℓ => ?_
  refine (evalAt_summandEquiv x ℓ).trans ((hx _).trans
    (Eq.trans ?_ (LabelTensor.evalAt_pure ℓ fun _ => t).symm))
  simp only [funext_iff]

end Published3.ArcAlgebra.SummandRingSanity
