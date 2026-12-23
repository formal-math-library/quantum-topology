/-
Tests of the braiding of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.IsotopyWrithe
import Canon.Published3.Tangle.RibbonGraphBraiding

/-!
# Tests for the braiding of the category of coloured ribbon graphs

* The braiding of two strands is the elementary crossing in which the first strand is over, and its
  inverse is the crossing back, in which that strand is over as well.
* The braiding of a strand with two strands is the stack of two crossings.
* The braiding is not symmetric: without coupons, two strands that run upwards and cross twice are
  not isotopic to vertical strands.
-/

namespace Published3.RibbonGraphBraidingSanity

open CategoryTheory MonoidalCategory Diagram.Layered Piece RibbonGraphCat

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The braiding of the strands `a` and `b` is the elementary crossing with `a` over `b`. -/
theorem braiding_hom_one (a b : TangleEnd I) :
    (braiding (⟨[a]⟩ : RibbonGraphCat bot top) ⟨[b]⟩).hom =
      homMk ⟨[([], cross a b true, [])], rfl, rfl⟩ :=
  rfl

/-- In the inverse of the braiding of `a` and `b`, the strand `b` comes back under `a`. -/
theorem braiding_inv_one (a b : TangleEnd I) :
    (braiding (⟨[a]⟩ : RibbonGraphCat bot top) ⟨[b]⟩).inv =
      homMk ⟨[([], cross b a false, [])], rfl, rfl⟩ :=
  rfl

/-- The braiding of the strand `a` with the strands `b` and `c`. -/
theorem braiding_hom_two (a b c : TangleEnd I) :
    (braiding (⟨[a]⟩ : RibbonGraphCat bot top) (⟨[b]⟩ ⊗ ⟨[c]⟩)).hom =
      homMk ⟨[([], cross a b true, [c]), ([b], cross a c true, [])], rfl, rfl, rfl⟩ :=
  rfl

/-- The braiding is that of the braided category of ribbon graphs, so that it is natural and
satisfies both hexagon identities. -/
theorem braiding_eq (X Y : RibbonGraphCat bot top) : β_ X Y = braiding X Y :=
  rfl

/-- Without coupons the braiding is not symmetric. -/
theorem braiding_comp_braiding_ne_id [IsEmpty K] (a : TangleEnd I) :
    (braiding (⟨[a]⟩ : RibbonGraphCat bot top) ⟨[a]⟩).hom ≫
      (braiding (⟨[a]⟩ : RibbonGraphCat bot top) ⟨[a]⟩).hom ≠ 𝟙 _ := by
  intro h
  have h1 := SlicedTangle.Isotopic.writhe_eq (Quotient.exact (s := isotopy bot top [a, a] [a, a]) h)
  have h2 : wordSum (K := K) ElementaryTangle.sign
      [([], cross a a true, []), ([], cross a a true, [])] = 0 := h1
  simp [wordSum, ElementaryTangle.sign, cross] at h2

end Published3.RibbonGraphBraidingSanity
