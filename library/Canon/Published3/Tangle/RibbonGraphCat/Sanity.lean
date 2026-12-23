/-
Tests of the category of coloured ribbon graphs.
-/
import Canon.Lemmas.Links3.Tangle.AdditiveInvariant
import Canon.Lemmas.Links3.Tangle.GraphSlices
import Canon.Published3.Tangle.RibbonGraphCat

/-!
# Tests for the category of coloured ribbon graphs

* The objects are the rows of ends, the tensor product concatenates rows, and the unit is the empty
  row.
* Two sliced diagrams present the same morphism exactly when they are isotopic.  The composite of
  two diagrams is the stack of the diagrams, their tensor product is the juxtaposition, and
  associators and unitors are vertical strands.
* A strand crosses another one by an isomorphism that is not its own inverse, a curl is an
  automorphism of a strand that is not the identity, and a zigzag is the identity.  A strand slides
  across a coupon.
* Let the colours be the objects of a monoidal category `C` with duals and the coupons its
  morphisms. Then the category is monoidally equivalent to the category `RibbonDiagramB.GraphCat C`,
  in which ribbon graphs are given by expressions in elementary graphs.
-/

namespace Published3.RibbonGraphCatSanity

open CategoryTheory MonoidalCategory Diagram.Layered Piece RibbonGraphCat

universe u v

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}
  {X Y Z X' Y' : RibbonGraphCat bot top}

/-- The objects are the rows of ends, with strands in both directions. -/
theorem ends_bijective : Function.Bijective (ends : RibbonGraphCat bot top → List (TangleEnd I)) :=
  ⟨fun _ _ => RibbonGraphCat.ext, fun s => ⟨⟨s⟩, rfl⟩⟩

/-- The tensor product concatenates rows, and the unit is the empty row. -/
theorem ends_tensor :
    (X ⊗ Y).ends = X.ends ++ Y.ends ∧ (𝟙_ (RibbonGraphCat bot top)).ends = [] :=
  ⟨rfl, rfl⟩

/-- Two sliced diagrams present the same morphism exactly when they are isotopic. -/
theorem homMk_eq_iff (T T' : SlicedTangle bot top X.ends Y.ends) :
    (homMk T : X ⟶ Y) = homMk T' ↔ T.Isotopic T' :=
  ⟨fun h => Quotient.exact (s := isotopy bot top X.ends Y.ends) h, homMk_eq⟩

/-- The composite is presented by the stack. -/
theorem homMk_comp (T : SlicedTangle bot top X.ends Y.ends)
    (T' : SlicedTangle bot top Y.ends Z.ends) :
    (homMk T : X ⟶ Y) ≫ (homMk T' : Y ⟶ Z) = homMk (T.comp T') :=
  rfl

/-- The identity is presented by vertical strands. -/
theorem homMk_id : (homMk (SlicedTangle.id X.ends) : X ⟶ X) = 𝟙 X :=
  rfl

/-- The tensor product is presented by the juxtaposition. -/
theorem homMk_tensor (T : SlicedTangle bot top X.ends Y.ends)
    (T' : SlicedTangle bot top X'.ends Y'.ends) :
    (homMk T : X ⟶ Y) ⊗ₘ (homMk T' : X' ⟶ Y') = homMk (T.tensor T') :=
  rfl

/-- Associators and unitors are vertical strands. -/
theorem associator_hom : (α_ X Y Z).hom = homMk ⟨[], List.append_assoc X.ends Y.ends Z.ends⟩ ∧
    (λ_ X).hom = homMk ⟨[], rfl⟩ ∧ (ρ_ X).hom = homMk ⟨[], List.append_nil X.ends⟩ :=
  ⟨rfl, rfl, rfl⟩

/-! ### One strand -/

/-- The row of the single end `a`. -/
abbrev one (bot top : K → List (TangleEnd I)) (a : TangleEnd I) : RibbonGraphCat bot top :=
  ⟨[a]⟩

/-- The crossing of two strands, as a morphism. -/
def crossing (bot top : K → List (TangleEnd I)) (a b : TangleEnd I) (over : Bool) :
    one bot top a ⊗ one bot top b ⟶ one bot top b ⊗ one bot top a :=
  homMk ⟨[([], cross a b over, [])], rfl, rfl⟩

/-- A strand with a curl on its right, as a morphism. -/
def curl (bot top : K → List (TangleEnd I)) (a : TangleEnd I) (over : Bool) :
    one bot top a ⟶ one bot top a :=
  homMk ⟨[([a], cup a, []), ([], cross a a over, [a.flip]), ([a], cap a.flip, [])], by
    simp [IsPath, Layer.cod, Piece.cod, cup, cap, Layer.dom, Piece.dom, cross]⟩

/-- A crossing followed by the opposite crossing is the identity. -/
theorem crossing_comp_crossing (a b : TangleEnd I) (over : Bool) :
    crossing bot top a b over ≫ crossing bot top b a (!over) = 𝟙 _ :=
  homMk_eq (.rel _ _ (.of_rel (.inl (.cancel a b over))))

/-- A zigzag is the identity of a strand. -/
theorem zigzag (a : TangleEnd I) :
    (homMk ⟨[([], cup a, [a]), ([a], cap a, [])], rfl, rfl, rfl⟩ :
      one bot top a ⟶ one bot top a) = 𝟙 _ :=
  homMk_eq (.rel _ _ (.of_rel (.inl (.zigzag_right a))))

/-- Two opposite curls on one side of a strand cancel. -/
theorem curl_comp_curl (a : TangleEnd I) (over : Bool) :
    curl bot top a over ≫ curl bot top a (!over) = 𝟙 _ :=
  homMk_eq ((wordEquivalent_curl_curl a over).2.2.mono fun _ _ h => .inl h)

/-- The coupon with the end `a` below and the end `b` above, as a morphism. -/
def coupon (a b : TangleEnd I) : one (fun _ : PUnit.{v + 1} => [a]) (fun _ => [b]) a ⟶
    one (fun _ : PUnit.{v + 1} => [a]) (fun _ => [b]) b :=
  homMk (.ofElementary (node ⟨⟩))

/-- A strand slides across a coupon, over it or under it. -/
theorem whiskerLeft_coupon_comp_crossing (a b z : TangleEnd I) (over : Bool) :
    one _ _ z ◁ coupon.{u, v} a b ≫ crossing _ _ z b over =
      crossing _ _ z a over ≫ coupon a b ▷ one _ _ z :=
  homMk_eq (.rel _ _ (.of_rel (.inr (.inl ⟨z, ⟨⟩, over, rfl, rfl⟩))))

/-- The writhe of a morphism in the category of ribbon graphs without coupons. -/
def writhe [IsEmpty K] (f : X ⟶ Y) : ℤ :=
  Quotient.lift (s := isotopy bot top X.ends Y.ends) SlicedTangle.writhe (fun _ _ h =>
    SlicedTangle.LocallyEquivalent.wordSum_eq (R := IsotopyMove bot top) ElementaryTangle.sign
      (fun _ _ h => by
        rcases h with h | ⟨-, k, -⟩ | ⟨k, -⟩
        · exact h.wordSum_sign
        · exact isEmptyElim k
        · exact isEmptyElim k) h) f

/-- The double crossing of a strand with another one of the same colour is not the identity: the
crossings do not make the category symmetric. -/
theorem crossing_comp_self_ne_id [IsEmpty K] (a : TangleEnd I) :
    crossing bot top a a true ≫ crossing bot top a a true ≠ 𝟙 _ := by
  intro h
  have h1 : writhe (crossing bot top a a true ≫ crossing bot top a a true) = 0 := congrArg writhe h
  have h2 : writhe (crossing bot top a a true ≫ crossing bot top a a true) =
      wordSum (K := K) ElementaryTangle.sign
        [([], cross a a true, []), ([], cross a a true, [])] := rfl
  simp [h2, wordSum, ElementaryTangle.sign, cross] at h1

/-- A curl is not the identity of its strand. -/
theorem curl_ne_id [IsEmpty K] (a : TangleEnd I) (over : Bool) : curl bot top a over ≠ 𝟙 _ := by
  intro h
  have h1 : writhe (curl bot top a over) = 0 := congrArg writhe h
  have h2 : writhe (curl bot top a over) = wordSum (K := K) ElementaryTangle.sign
      [([a], cup a, []), ([], cross a a over, [a.flip]), ([a], cap a.flip, [])] := rfl
  cases over <;> simp [h2, wordSum, ElementaryTangle.sign, cross, cup, cap] at h1

/-! ### Expressions in elementary graphs

In the category `RibbonDiagramB.GraphCat C` the colours of the strands are the objects of `C`, and
the coupons are the morphisms of `C` between the objects of two rows of ends.  The functor
`GraphSlices.slices C` cuts the ribbon graph of an expression into slices. -/

section GraphCat

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The category of the expressions in elementary graphs is given back: cutting into slices is an
equivalence of monoidal categories. -/
theorem isEquivalence_slices :
    (GraphSlices.slices C).IsEquivalence ∧ Nonempty (GraphSlices.slices C).Monoidal :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- Cutting into slices keeps the ends of a row and forgets its brackets. -/
theorem ends_slices_obj (X : RibbonDiagramB.GraphCat C) :
    ((GraphSlices.slices C).obj X).ends = RibbonDiagramB.ends X :=
  rfl

variable {C}

/-- A crossing of two strands has one slice. -/
theorem slices_map_crossing (a b : C × Bool) : (GraphSlices.slices C).map
    (RibbonDiagramB.GraphCat.homMk (.crossing (.of a) (.of b))) =
      crossing GraphSlices.Coupon.bot GraphSlices.Coupon.top a b true :=
  rfl

/-- A cup and a cap have one slice. -/
theorem slices_map_cup (V : C) :
    (GraphSlices.slices C).map (RibbonDiagramB.GraphCat.homMk (.cup V)) =
        homMk ⟨[([], cup (V, true), [])], rfl, rfl⟩ ∧
      (GraphSlices.slices C).map (RibbonDiagramB.GraphCat.homMk (.cap V)) =
        homMk ⟨[([], cap (V, true), [])], rfl, rfl⟩ :=
  ⟨rfl, rfl⟩

/-- A coupon between the rows `X` and `Y` has one slice, the coupon named by its morphism. -/
theorem slices_map_coupon (X Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    (GraphSlices.slices C).map (RibbonDiagramB.GraphCat.homMk (.coupon X Y f)) =
      homMk (SlicedTangle.ofElementary (.inl (GraphSlices.couponOf X Y f))) :=
  rfl

end GraphCat

end Published3.RibbonGraphCatSanity
