/-
Bubble slides in the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.Bubble
import Mathlib.CategoryTheory.Conj

/-!
# Bubble slides

A bubble beside a strand of a diagram can be moved to the other side of the strand, at the cost of
dots on the strand.

## Main definitions

* `Published3.drawRight`, `Published3.drawLeft`: a closed diagram beside a strand.
* `Published3.BubbleSlide`: bubbles of one colour slide through the strands of a colour.
-/

universe u v w

namespace Published3

open CategoryTheory Bicategory KacMoody PresentedBicategory

section Draw

variable {C : Type*} [Bicategory C] {a b : C}

/-- A closed diagram `s` in the region `a`, drawn on the right of the strand `f` from `a` to `b`. -/
def drawRight (f : a ⟶ b) (s : End (𝟙 a)) : End f :=
  (λ_ f).conj (s ▷ f)

/-- A closed diagram `s` in the region `b`, drawn on the left of the strand `f` from `a` to `b`. -/
def drawLeft (f : a ⟶ b) (s : End (𝟙 b)) : End f :=
  (ρ_ f).conj (f ◁ s)

end Draw

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] (α : I → X)
  (R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X (LeftGen I X))))

/-- The bubbles of colour `i` in the region `λ`, clockwise and counterclockwise, with any number of
dots, in the 2-category with the relations `R`. -/
def bubbles (i : I) (lam : X) :
    Set (End (𝟙 (PresentedBicategory.mk lam : PresentedBicategory k (act α) (Gen.reg leftReg)
      (Gen.dom leftDom) (Gen.cod leftCod) R))) :=
  {b | ∃ m, b = (bubblePair i lam m).1 ∨ b = (bubblePair i lam m).2}

/-- **Bubble slides** for the bubbles of colour `i` and the strand `E_j 1_λ`: a bubble of colour `i`
on one side of the strand is a polynomial in the dot on the strand and the bubbles of colour `i` on
the other side.

See more: khovanov-lauda-iii p.30
Convention: Propositions 3.3 and 3.4 write these polynomials out for the relations of `U`; here `R` may be any relations between the generators of `U`, and the polynomials are only required to exist. -/
def BubbleSlide (i j : I) (lam : X) : Prop :=
  (∀ b ∈ bubbles α R i (lam + α j), drawLeft (Presented.E j lam) b ∈
    Algebra.adjoin k (insert (Presented.dot j lam)
      (drawRight (Presented.E j lam) '' bubbles α R i lam))) ∧
  ∀ b ∈ bubbles α R i lam, drawRight (Presented.E j lam) b ∈
    Algebra.adjoin k (insert (Presented.dot j lam)
      (drawLeft (Presented.E j lam) '' bubbles α R i (lam + α j)))

end Published3
