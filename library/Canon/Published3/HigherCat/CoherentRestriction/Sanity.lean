/-
Tests for the restriction of homotopy coherent natural transformations along a functor.
-/
import Canon.HigherCat.LevelwiseHolim
import Canon.Published3.HigherCat.CoherentRestriction

/-!
# Tests for the restriction of homotopy coherent natural transformations

* Restriction is functorial in the functor along which one restricts.
* A natural transformation, seen as a homotopy coherent one, restricts in the usual way.
* The value of the restriction at an object is the value at the image of the object.
* Restriction commutes with composition with natural transformations on either side.
* For transformations from the point it is the map `holim X ⟶ holim (P ⋙ X)` of homotopy limits.
-/

namespace Published3.CoherentRestrictionSanity

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

variable {B C D : Type} [SmallCategory B] [SmallCategory C] [SmallCategory D]
  (Q : B ⥤ C) (P : C ⥤ D)
  {F F' G G' : D ⥤ SSet.{u}} {K : SSet.{u}}

/-- Restriction along the identity functor changes nothing. -/
theorem restrictCoherentFamily_id (φ : CoherentFamily F G K) :
    restrictCoherentFamily (𝟭 D) φ = φ :=
  rfl

theorem restrictCoherentNat_id : restrictCoherentNat (𝟭 D) F G = 𝟙 (coherentNat F G) :=
  rfl

/-- Restriction along a composite of functors is restriction along one after the other. -/
theorem restrictCoherentNat_comp : restrictCoherentNat (Q ⋙ P) F G =
    restrictCoherentNat P F G ≫ restrictCoherentNat Q (P ⋙ F) (P ⋙ G) :=
  rfl

/-- Example: a natural transformation restricts to its components at the images of the objects. -/
theorem restrictCoherentNat_ofNatTrans (α : F ⟶ G) :
    (restrictCoherentNat P F G).app (op ⦋0⦌) (coherentNat.ofNatTrans α) =
      coherentNat.ofNatTrans (Functor.whiskerLeft P α) :=
  rfl

theorem heq_evalAt (φ : CoherentFamily F G K) {σ τ : ComposableArrows D 0} (h : σ = τ)
    (x : K ⟶ F.obj σ.left ⊗ Δ[0] ⊗ K) (y : K ⟶ F.obj τ.left ⊗ Δ[0] ⊗ K) (hxy : HEq x y) :
    HEq (x ≫ φ 0 σ) (y ≫ φ 0 τ) := by
  subst h
  rw [eq_of_heq hxy]

/-- The value of the restriction at an object `c` is the value at `P c`. -/
theorem restrictCoherentNat_evalAt (c : C) (x : F.obj (P.obj c) _⦋0⦌) :
    restrictCoherentNat P F G ≫ coherentNat.evalAt (F := P ⋙ F) (G := P ⋙ G) c x =
      coherentNat.evalAt (P.obj c) x := by
  ext m φ
  exact congrArg SSet.yonedaEquiv (eq_of_heq (heq_evalAt φ.1
    (ComposableArrows.ext₀ rfl : (P.mapComposableArrows 0).obj (ComposableArrows.mk₀ c) =
      ComposableArrows.mk₀ (P.obj c)) _ _ HEq.rfl))

theorem restrictCoherentNat_precomp (α : F' ⟶ F) :
    coherentNat.precomp α G ≫ restrictCoherentNat P F' G =
      restrictCoherentNat P F G ≫ coherentNat.precomp (Functor.whiskerLeft P α) (P ⋙ G) :=
  rfl

theorem restrictCoherentNat_postcomp (β : G ⟶ G') :
    coherentNat.postcomp F β ≫ restrictCoherentNat P F G' =
      restrictCoherentNat P F G ≫ coherentNat.postcomp (P ⋙ F) (Functor.whiskerLeft P β) :=
  rfl

/-! ### Homotopy limits -/

variable {n : ℕ} (X : D ⥤ NUpleSimplicialSpace.{u} n)

/-- The map from the homotopy limit of a diagram `X` to that of its restriction along `P`. -/
def restrictHolim : levelwiseHolim X ⟶ levelwiseHolim (P ⋙ X) where
  app K := restrictCoherentNat P (𝟙_ (D ⥤ SSet.{u})) (X ⋙ (evaluation _ _).obj K)

/-- The projection to the value at `c` becomes the projection to the value at `P c`. -/
theorem restrictHolim_π (c : C) :
    restrictHolim P X ≫ levelwiseHolim.π (P ⋙ X) c = levelwiseHolim.π X (P.obj c) := by
  ext K : 2
  exact restrictCoherentNat_evalAt P c _

end Published3.CoherentRestrictionSanity
