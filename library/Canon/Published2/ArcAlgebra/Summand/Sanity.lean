/-
Tests for the summands of the arc algebras, their product and pairing.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Connected
import Canon.Lemmas.Links2.ArcAlgebra.Labels
import Canon.Lemmas.Links2.ArcAlgebra.Pairing
import Canon.Published2.ArcAlgebra.Summand

/-!
# Tests for the summands of the arc algebras

* The module of `W(a)a` is the tensor power of `A` with one factor for each arc of `a`; the two
  pairings of two plus points with two minus points are glued to one circle.
* The product is associative, has the tensors of ones as units, and is the product of `A` on a
  single circle.  When two circles are contracted to two others it is the product followed by the
  coproduct, and a surface of genus one gives a handle element.
* The pairing is the product of the pairings of `A` over the circles.  It is perfect, and it is the
  trace of the product.
-/

namespace Published2.ArcAlgebra.SummandSanity

open scoped TensorProduct DualNumber
open PiTensorProduct (tprod)

section General

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Coalgebra R A]
  [FrobeniusAlgebra R A] {P Q : Type*} [Finite P]

/-- The closed one-manifold `W(a)a` has one circle for each arc of `a`. -/
theorem card_circle_self (a : P ≃ Q) : Fintype.card (Circle a a) = Nat.card P :=
  card_circle_eq_natCard a

/-- The product is **associative**. -/
theorem mulSummand_assoc (d c b a : P ≃ Q) (z : Summand R A d c) (y : Summand R A c b)
    (x : Summand R A b a) : mulSummand R A d b a (mulSummand R A d c b z y) x =
      mulSummand R A d c a z (mulSummand R A c b a y x) :=
  mulSummand_mulSummand R A d c b a z y x

/-- The tensors of ones of `W(c)c` and `W(a)a` are **units**. -/
theorem one_mulSummand_mulSummand_one (c a : P ≃ Q) (x : Summand R A c a) :
    mulSummand R A c c a 1 x = x ∧ mulSummand R A c a a x 1 = x :=
  ⟨one_mulSummand R A c a x, mulSummand_one R A c a x⟩

/-- **A connected surface** with one outgoing circle multiplies the incoming factors and a power of
the handle element. -/
theorem mulSummand_of_subsingleton (c b a : P ≃ Q) [Nonempty P] [Subsingleton (Component c b a)]
    [Subsingleton (Circle c a)] {g : ℕ}
    (hg : 2 * g + Fintype.card (Circle c b) + Fintype.card (Circle b a) = 1 + Nat.card P)
    (y : Circle c b → A) (x : Circle b a → A) :
    mulSummand R A c b a (tprod R y) (tprod R x) =
      tprod R fun _ => FrobeniusAlgebra.handleElement R A ^ g * ((∏ C, y C) * ∏ C, x C) :=
  mulSummand_of_connected c b a hg y x

/-- On a single circle the product is **the product of `A`**. -/
theorem mulSummand_unit (x y : A) :
    mulSummand R A (Equiv.refl Unit) (Equiv.refl Unit) (Equiv.refl Unit) (tprod R fun _ => x)
      (tprod R fun _ => y) = tprod R fun _ => x * y :=
  mulSummand_refl_unit x y

/-- **A surface of genus one.** For the three pairings of three plus points with three minus points
that differ by rotations, all the closed one-manifolds are single circles, and the product involves
the handle element. -/
theorem mulSummand_rotation (x y : A) :
    mulSummand R A ((finRotate 3).trans (finRotate 3)) (finRotate 3) (Equiv.refl (Fin 3))
        (tprod R fun _ => x) (tprod R fun _ => y) =
      tprod R fun _ => FrobeniusAlgebra.handleElement R A * (x * y) := by
  have h1 : ∀ b a : Fin 3 ≃ Fin 3, (∀ p q, Equiv.Perm.SameCycle (a.trans b.symm) p q) →
      Subsingleton (Circle b a) := fun b a h => ⟨fun p q => by
    induction p using Quotient.inductionOn with | _ p =>
    induction q using Quotient.inductionOn with | _ q => exact Quotient.sound (h p q)⟩
  have h2 := h1 ((finRotate 3).trans (finRotate 3)) (finRotate 3) (by decide)
  have h3 := h1 (finRotate 3) (Equiv.refl _) (by decide)
  have h4 := h1 ((finRotate 3).trans (finRotate 3)) (Equiv.refl _) (by decide)
  have h5 : Subsingleton (Component ((finRotate 3).trans (finRotate 3)) (finRotate 3)
      (Equiv.refl _)) := (Function.Surjective.subsingleton (f := Component.outgoing _ _ _) fun k => by
    induction k using Quotient.inductionOn with | _ p => exact ⟨Circle.mk _ _ p, rfl⟩)
  have h6 : ∀ b a : Fin 3 ≃ Fin 3, Subsingleton (Circle b a) → Fintype.card (Circle b a) = 1 :=
    fun b a h => Fintype.card_eq_one_iff.2 ⟨Circle.mk b a 0, fun _ => h.elim _ _⟩
  rw [mulSummand_of_subsingleton _ _ _ (g := 1) (by rw [h6 _ _ h2, h6 _ _ h3]; simp)]
  simp [h6 _ _ h2, h6 _ _ h3]

/-- **The pairing** of two pure tensors is the product of the pairings of `A` over the circles. -/
theorem pairing_tprod_tprod (b a : P ≃ Q) (x : Circle b a → A) (y : Circle a b → A) :
    pairing R A b a (tprod R x) (tprod R y) =
      ∏ C, Coalgebra.counit (R := R) (x C * y (Circle.mirror b a C)) :=
  pairing_tprod R A b a x y

/-- The pairing is **the trace of the product**. -/
theorem pairing_eq_counitPow (b a : P ≃ Q) (x : Summand R A b a) (y : Summand R A a b) :
    pairing R A b a x y =
      FrobeniusAlgebra.counitPow Coalgebra.counit _ (mulSummand R A b a b x y) :=
  (counitPow_mulSummand R A b a x y).symm

/-- The pairing is **symmetric**. -/
theorem pairing_swap (b a : P ≃ Q) (x : Summand R A b a) (y : Summand R A a b) :
    pairing R A b a x y = pairing R A a b y x :=
  pairing_comm R A b a x y

/-- The pairing is **non-degenerate**. -/
theorem pairing_nondegenerate (b a : P ≃ Q) (x : Summand R A b a)
    (h : ∀ y, pairing R A b a x y = 0) : x = 0 :=
  eq_zero_of_pairing_eq_zero R A b a x h

end General

section Khovanov

attribute [local instance] KhovanovB.coalgebra KhovanovB.frobeniusAlgebra_coalgebra

/-- For Khovanov's algebra the module of `W(b)a` is free of rank `2 ^ k`, with `k` the number of
circles. -/
theorem finrank_summand {P Q : Type} [Finite P] (b a : P ≃ Q) :
    Module.finrank ℤ (Summand ℤ ℤ[ε] b a) = 2 ^ Fintype.card (Circle b a) :=
  finrank_tensorPower _

/-- The two pairings of two plus points with two minus points are glued to **one circle**. -/
theorem finrank_summand_swap :
    Module.finrank ℤ (Summand ℤ ℤ[ε] (Equiv.swap 0 1) (Equiv.refl (Fin 2))) = 2 := by
  have h : ∀ p q, Equiv.Perm.SameCycle ((Equiv.refl (Fin 2)).trans (Equiv.swap 0 1).symm) p q := by
    decide
  rw [finrank_summand, Fintype.card_eq_one_iff.2 ⟨Circle.mk _ _ 0, fun C => ?_⟩, pow_one]
  induction C using Quotient.inductionOn with | _ p => exact Quotient.sound (h p 0)

/-- For Khovanov's algebra the product of the surface of genus one sends `1 ⊗ 1` to **twice the
generator**. -/
theorem mulSummand_rotation_one :
    mulSummand ℤ ℤ[ε] ((finRotate 3).trans (finRotate 3)) (finRotate 3) (Equiv.refl (Fin 3))
      (tprod ℤ fun _ => 1) (tprod ℤ fun _ => 1) = tprod ℤ fun _ => 2 * ε := by
  rw [mulSummand_rotation, handleElement_eq, mul_one, mul_one]

/-- For Khovanov's algebra `1` and `X` on a circle are **dual** to each other. -/
theorem pairing_one_eps :
    pairing ℤ ℤ[ε] (Equiv.refl Unit) (Equiv.refl Unit) (tprod ℤ fun _ => 1) (tprod ℤ fun _ => ε) =
      1 := by
  rw [pairing_tprod, one_mul, Finset.prod_const, Finset.card_univ, card_circle_self]
  simpa [KhovanovArc.pieceValue] using counit_pow_mul_pow 0 1

end Khovanov

end Published2.ArcAlgebra.SummandSanity
