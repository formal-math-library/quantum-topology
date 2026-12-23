/-
Tests for the forgetful functor from the oriented bordism category to the unoriented one.
-/
import Canon.Bordism.Unoriented.Witnesses.Elbow
import Canon.Bordism.Unoriented.Witnesses.NonOrientable
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Published2.Bordism.ForgetOrientation

/-!
# Tests for `Published2.Bordism.forgetOrientation`

* Values: the manifold of an object is kept with its smooth structure, the manifold and the
  collars of a bordism are kept; disjoint unions, the empty manifold and cylinders go to disjoint
  unions, the empty manifold and cylinders.
* What is lost: a manifold and the same manifold with the opposite orientation have one image,
  and the functor is neither injective on objects nor full.  The interval with two incoming end
  points is not the image of a morphism from two positive points, and the Klein bottle is not the
  image of any morphism.
* The functor is symmetric monoidal, so an unoriented field theory gives an oriented one.
* It is the functor `BordismB.forgetFunctor` of the library.
-/

noncomputable section

namespace Published2.Bordism.ForgetOrientationSanity

open CategoryTheory MonoidalCategory

variable {m : ℕ}

/-- The functor is monoidal, with identities as structure maps. -/
def coreMonoidal (m : ℕ) : (forgetOrientation m).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f _ := by
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right _ f := by
    obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z :=
    have h (A B C : Unoriented.BordismB.ClosedManifold m) :
        𝟙 (A ⊗ B) ▷ C ≫ 𝟙 _ ≫ (α_ A B C).hom = (α_ A B C).hom ≫ A ◁ 𝟙 (B ⊗ C) ≫ 𝟙 _ := by
      simp
    h (underlyingManifold X) (underlyingManifold Y) (underlyingManifold Z)
  left_unitality X :=
    have h (A : Unoriented.BordismB.ClosedManifold m) :
        (λ_ A).hom = 𝟙 (𝟙_ _) ▷ A ≫ 𝟙 _ ≫ (λ_ A).hom := by simp
    h (underlyingManifold X)
  right_unitality X :=
    have h (A : Unoriented.BordismB.ClosedManifold m) :
        (ρ_ A).hom = A ◁ 𝟙 (𝟙_ _) ≫ 𝟙 _ ≫ (ρ_ A).hom := by simp
    h (underlyingManifold X)

/-- The functor is symmetric monoidal, hence its composite with a symmetric monoidal functor on
the unoriented bordism category, an unoriented field theory, is an oriented field theory. -/
theorem exists_braided : Nonempty (forgetOrientation m).Braided := by
  let _ := (coreMonoidal m).toMonoidal
  exact ⟨{ braided := fun X Y => (Category.id_comp _).trans (Category.comp_id _).symm }⟩

open scoped Manifold ContDiff

/-- The identity is a diffeomorphism from a closed oriented manifold to the manifold without
orientation. -/
def toUnderlying (M : BordismB.ClosedOrientedManifold m) :
    M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ (underlyingManifold M).carrier :=
  Diffeomorph.refl (𝓡 m) M.carrier ∞

/-- A finite manifold keeps its number of points. -/
theorem card_underlyingManifold (M : BordismB.ClosedOrientedManifold m) :
    Nat.card (underlyingManifold M).carrier = Nat.card M.carrier :=
  rfl

/-- The functor sends an object to its manifold. -/
theorem forgetOrientation_obj (M : BordismB.ClosedOrientedManifold m) :
    (forgetOrientation m).obj M = underlyingManifold M :=
  rfl

/-- The image of a finite manifold under the functor has as many points as the manifold. -/
theorem card_forgetOrientation_obj (M : BordismB.ClosedOrientedManifold m) :
    Nat.card ((forgetOrientation m).obj M).carrier = Nat.card M.carrier :=
  rfl

/-- The class of an oriented bordism `W` goes to the class of those bordisms which have a
diffeomorphism from the manifold of `W` that agrees with the collars near the boundary, no matter
what it does to orientations. -/
theorem forgetOrientation_map_eq_iff {M N : BordismB.ClosedOrientedManifold m} (W : BordismB M N)
    (V : Unoriented.BordismB (underlyingManifold M) (underlyingManifold N)) :
    (forgetOrientation m).map (X := M) (Y := N) (BordismB.Hom.mk W) =
        Unoriented.BordismB.Hom.mk V ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ V.carrier,
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
          ψ (W.inCollar p) = V.inCollar p) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
          ψ (W.outCollar p) = V.outCollar p :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- The disjoint union goes to the disjoint union. -/
theorem underlyingManifold_sum (M N : BordismB.ClosedOrientedManifold m) :
    underlyingManifold (M.sum N) = (underlyingManifold M).sum (underlyingManifold N) :=
  rfl

/-- The empty oriented manifold goes to the empty manifold. -/
theorem underlyingManifold_empty :
    underlyingManifold (BordismB.ClosedOrientedManifold.empty m) =
      Unoriented.BordismB.ClosedManifold.empty m :=
  rfl

/-- Reversing the orientation does not change the image. -/
theorem underlyingManifold_reverse (M : BordismB.ClosedOrientedManifold m) :
    underlyingManifold M.reverse = underlyingManifold M :=
  rfl

/-- The positive and the negative point have the point as image. -/
theorem underlyingManifold_point :
    underlyingManifold BordismB.point = Unoriented.BordismB.point ∧
      underlyingManifold BordismB.negPoint = Unoriented.BordismB.point :=
  ⟨rfl, rfl⟩

/-- The functor is not injective on objects. -/
theorem not_injective_obj : ¬ Function.Injective (forgetOrientation 0).obj := by
  intro h
  have h' : BordismB.point = BordismB.negPoint := h rfl
  have h1 := BordismB.signedCount_point
  rw [h', BordismB.signedCount_negPoint] at h1
  exact absurd h1 (by norm_num)

/-- The functor is not full: the positive and the negative point are not bordant, and the
identity of the point is a morphism between their images. -/
theorem not_full : ¬ (forgetOrientation 0).Full := by
  intro h
  obtain ⟨f, -⟩ := (forgetOrientation 0).map_surjective (X := BordismB.point)
    (Y := BordismB.negPoint) (𝟙 Unoriented.BordismB.point)
  obtain ⟨W, -⟩ := BordismB.Hom.exists_rep f
  have h1 := BordismB.signedCount_eq_of_bordism W
  rw [BordismB.signedCount_point, BordismB.signedCount_negPoint] at h1
  exact absurd h1 (by norm_num)

/-- The interval with both end points incoming is not the image of a morphism from two positive
points to the empty manifold. -/
theorem map_ne_elbow
    (f : BordismB.point.sum BordismB.point ⟶ BordismB.ClosedOrientedManifold.empty 0) :
    (forgetOrientation 0).map f ≠ Unoriented.BordismB.Hom.mk Unoriented.BordismB.elbow :=
  Unoriented.BordismB.forget_ne_mk_elbow f

/-- The Klein bottle, as an endomorphism of the empty manifold, is not the image of a
morphism. -/
theorem map_ne_kleinBottle
    (f : BordismB.ClosedOrientedManifold.empty 1 ⟶ BordismB.ClosedOrientedManifold.empty 1) :
    (forgetOrientation 1).map f ≠
      Unoriented.BordismB.Hom.mk Unoriented.BordismB.kleinBottle :=
  Unoriented.BordismB.forget_ne_mk_kleinBottle f

/-- It is the functor of the library. -/
theorem forgetOrientation_eq : forgetOrientation m = BordismB.forgetFunctor m :=
  rfl

end Published2.Bordism.ForgetOrientationSanity

end
