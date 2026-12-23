/-
Tests of the twist of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.IsotopyWrithe
import Canon.Lemmas.Links3.Tangle.RibbonGraphRibbon
import Canon.Published3.Tangle.RibbonGraphTwist

/-!
# Tests for the twist of the category of coloured ribbon graphs

* The twist of one strand is the strand with a positive curl on its right, and its inverse is the
  strand with a negative curl.  The empty row has the identity for its twist.
* The twist of a strand without coupons is not the identity.
* The category of coloured ribbon graphs is a ribbon category with this twist: every ribbon graph
  commutes with the twists of its ends, the twist of a tensor product is the double crossing of the
  factors with their twists, and the dual of the twist is the twist of the dual.
-/

namespace Published3.RibbonGraphTwistSanity

open CategoryTheory MonoidalCategory Diagram.Layered Piece RibbonGraphCat

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The strand `(i, up)` with a curl on its right; at the crossing the strand from the lower left is
over if `over` is true. -/
def curlDiagram (bot top : K → List (TangleEnd I)) (i : I) (up over : Bool) :
    SlicedTangle bot top [(i, up)] [(i, up)] :=
  ⟨[([(i, up)], cup (i, up), []), ([], cross (i, up) (i, up) over, [(i, !up)]),
    ([(i, up)], cap (i, !up), [])], by cases up <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The twist of a strand that runs upwards is the strand with a positive curl: a cup opens on its
right, the strand crosses over the left leg of the cup, and a cap closes the two strands on the
right. -/
theorem twistHom_up (i : I) : twistHom (⟨[(i, true)]⟩ : RibbonGraphCat bot top) =
    homMk ⟨[([(i, true)], cup (i, true), []), ([], cross (i, true) (i, true) true, [(i, false)]),
      ([(i, true)], cap (i, false), [])], rfl, rfl, rfl, rfl⟩ :=
  rfl

/-- The twist of one strand is a positive curl. -/
theorem twistHom_one (i : I) (up : Bool) :
    twistHom (⟨[(i, up)]⟩ : RibbonGraphCat bot top) = homMk (curlDiagram bot top i up true) :=
  rfl

/-- The inverse of the twist of one strand is a negative curl. -/
theorem twistIso_inv_one (i : I) (up : Bool) :
    (twistIso (⟨[(i, up)]⟩ : RibbonGraphCat bot top)).inv =
      homMk (curlDiagram bot top i up false) := by
  have h : (twistIso (⟨[(i, up)]⟩ : RibbonGraphCat bot top)).hom ≫
      homMk (curlDiagram bot top i up false) = 𝟙 _ :=
    homMk_eq ((wordEquivalent_curl_curl (i, up) true).2.2.mono fun _ _ h => .inl h)
  rw [← cancel_epi (twistIso (⟨[(i, up)]⟩ : RibbonGraphCat bot top)).hom, h, Iso.hom_inv_id]

/-- The inverse of the twist of a strand that runs upwards is the strand with a negative curl: at
its crossing the strand passes under the left leg of the cup. -/
theorem twistIso_inv_up (i : I) : (twistIso (⟨[(i, true)]⟩ : RibbonGraphCat bot top)).inv =
    homMk ⟨[([(i, true)], cup (i, true), []), ([], cross (i, true) (i, true) false, [(i, false)]),
      ([(i, true)], cap (i, false), [])], rfl, rfl, rfl, rfl⟩ :=
  twistIso_inv_one i true

/-- The twist of the empty row is the identity. -/
theorem twistHom_unit : twistHom (𝟙_ (RibbonGraphCat bot top)) = 𝟙 _ :=
  rfl

/-- Without coupons the twist of a strand is not the identity. -/
theorem twistHom_ne_id [IsEmpty K] (i : I) (up : Bool) :
    twistHom (⟨[(i, up)]⟩ : RibbonGraphCat bot top) ≠ 𝟙 _ := by
  intro h
  have h1 := SlicedTangle.Isotopic.writhe_eq
    (Quotient.exact (s := isotopy bot top [(i, up)] [(i, up)]) h)
  have h2 : wordSum (K := K) ElementaryTangle.sign (curlDiagram bot top i up true).1 = 0 := h1
  simp [wordSum, curlDiagram, ElementaryTangle.sign, cross, cup, cap] at h2

/-! ### The ribbon category -/

/-- The category of coloured ribbon graphs is a ribbon category, and the twist of a row is its
positive full twist. -/
theorem exists_isRibbon : ∃ θ : 𝟭 (RibbonGraphCat bot top) ≅ 𝟭 (RibbonGraphCat bot top),
    TensorCat.IsRibbon θ ∧ ∀ X, θ.app X = twistIso X :=
  ⟨twist bot top, isRibbon_twist, fun X => Iso.ext (twist_hom_app X)⟩

variable {X Y : RibbonGraphCat bot top}

/-- Every ribbon graph commutes with the twists of its ends. -/
theorem comp_twistHom (f : X ⟶ Y) : f ≫ twistHom Y = twistHom X ≫ f := by
  rw [← twist_hom_app, ← twist_hom_app]
  exact (twist bot top).hom.naturality f

/-- The twist of a tensor product. -/
theorem twistHom_tensor : twistHom (X ⊗ Y) =
    (β_ X Y).hom ≫ (β_ Y X).hom ≫ (twistHom X ⊗ₘ twistHom Y) := by
  rw [← twist_hom_app, ← twist_hom_app, ← twist_hom_app]
  exact isTwist_twist X Y

/-- The dual of the twist is the twist of the dual. -/
theorem twistHom_dual : (twistHom X)ᘁ = twistHom (Xᘁ : RibbonGraphCat bot top) := by
  rw [← twist_hom_app, ← twist_hom_app]
  exact isRibbon_twist.2 X

end Published3.RibbonGraphTwistSanity
