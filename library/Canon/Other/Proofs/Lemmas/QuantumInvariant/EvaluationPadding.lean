import Canon.Other.Proofs.QuantumInvariant.Evaluation

/-!
# The morphism of an elementary tangle beside vertical strands

With strands on the left the morphism of a slice is whiskered once for each of them; a crossing,
a minimum or a maximum at the left of a line is a braiding or a duality morphism, whiskered.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u w w'

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {κ : Type w}
  (F : κ → V)

/-- Identities on the left are put on one end at a time. -/
lemma padEnds_cons (a : TangleEnd κ) (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (g : endsObject F s ⟶ endsObject F t) :
    padEnds F (a :: l) r g = endObject F a ◁ padEnds F l r g := by
  have k : ∀ {A B D E P Q : V} (Z : V) (i : P ≅ B ⊗ A) (j : Q ≅ B ⊗ D) (h : A ⟶ D),
      (whiskerLeftIso Z i ≪≫ (α_ Z B A).symm).hom ≫ (Z ⊗ B) ◁ h ≫
        (whiskerLeftIso Z j ≪≫ (α_ Z B D).symm).inv = Z ◁ (i.hom ≫ B ◁ h ≫ j.inv) := by
    intros; simp
  exact k (E := 𝟙_ V) _ _ _ _

/-- A morphism with identities on the right only. -/
lemma padEnds_nil (r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (g : endsObject F s ⟶ endsObject F t) :
    padEnds F [] r g = (tensorListAppendIso _ s r).hom ≫ g ▷ endsObject F r ≫
      (tensorListAppendIso _ t r).inv := by
  simp [padEnds]

variable [BraidedCategory V] [RibbonCategory V]

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w'}
  (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t))

/-- A crossing at the left of a line. -/
lemma padEnds_crossing (a b : TangleEnd κ) (o : Bool) (r : List (TangleEnd κ)) :
    padEnds F [] r ((SlicedTangle.Generator.crossing a b o).eval F G) =
      (α_ (endObject F a) (endObject F b) (endsObject F r)).inv ≫
        SlicedTangle.crossingMap F a b o ▷ endsObject F r ≫
          (α_ (endObject F b) (endObject F a) (endsObject F r)).hom := by
  rw [padEnds_nil]
  change (endObject F a ◁ (endObject F b ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
    (endObject F a ◁ (ρ_ (endObject F b)).hom ≫ SlicedTangle.crossingMap F a b o ≫
      endObject F b ◁ (ρ_ (endObject F a)).inv) ▷ endsObject F r ≫
    (α_ _ _ _).hom ≫ endObject F b ◁ ((α_ _ _ _).hom ≫ endObject F a ◁ (λ_ _).hom) = _
  monoidal

/-- A minimum at the left of a line. -/
lemma padEnds_cup (a : TangleEnd κ) (r : List (TangleEnd κ)) :
    padEnds F [] r ((SlicedTangle.Generator.cup a).eval F G) =
      (λ_ (endsObject F r)).inv ≫ SlicedTangle.cupMap F a ▷ endsObject F r ≫
        (α_ (endObject F a) (endObject F a.flip) (endsObject F r)).hom := by
  rw [padEnds_nil]
  change (λ_ _).inv ≫
    (SlicedTangle.cupMap F a ≫ endObject F a ◁ (ρ_ (endObject F a.flip)).inv) ▷ endsObject F r ≫
    (α_ _ _ _).hom ≫ endObject F a ◁ ((α_ _ _ _).hom ≫ endObject F a.flip ◁ (λ_ _).hom) = _
  monoidal

/-- A maximum at the left of a line. -/
lemma padEnds_cap (a : TangleEnd κ) (r : List (TangleEnd κ)) :
    padEnds F [] r ((SlicedTangle.Generator.cap a).eval F G) =
      (α_ (endObject F a) (endObject F a.flip) (endsObject F r)).inv ≫
        SlicedTangle.capMap F a ▷ endsObject F r ≫ (λ_ (endsObject F r)).hom := by
  rw [padEnds_nil]
  change (endObject F a ◁ (endObject F a.flip ◁ (λ_ _).inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
    (endObject F a ◁ (ρ_ (endObject F a.flip)).hom ≫ SlicedTangle.capMap F a) ▷ endsObject F r ≫
    (λ_ _).hom = _
  monoidal

end Canon
