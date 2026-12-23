/-
Tests for `Canon.Published2.HomotopyFibreProduct.Levelwise`.
-/
import Canon.Published2.HomotopyFibreProduct.Levelwise
import Canon.CobordismLurie.CellsSegal
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.HigherCat.HomSpaceSegal

/-!
# Tests for levelwise homotopy fibre products

* The levelwise homotopy fibre product has a point at an index exactly when there are points of
  the two factors and a path between their images, from the first to the second.
* It differs from the ordinary fibre product: over the interval, two different ends have a path in
  between, in one order and not in the other.  Over the point it is the product.
* The levelwise homotopy fibre product of Segal spaces is a Segal space, and that of n-fold Segal
  spaces is an n-fold Segal space; rows of bisimplicial spaces are treated one by one.
-/

namespace Published2.HomotopyFibreProductSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory HomotopyFibreProduct

variable {J : Type*} [Category J] {X Y Z : J ⥤ SSet.{u}}

/-! ### Points, and comparison with ordinary fibre products -/

/-- The level at an index `j` has a point exactly when some points `x` and `y` of the two factors
have images in `Z j` that are joined by a path from that of `x` to that of `y`. -/
theorem nonempty_levelwise_iff (f : X ⟶ Z) (g : Y ⟶ Z) (j : J) :
    Nonempty (((levelwise f g).obj j) _⦋0⦌) ↔
      ∃ (x : (X.obj j) _⦋0⦌) (y : (Y.obj j) _⦋0⦌),
        Nonempty (SSet.Edge ((f.app j).app _ x) ((g.app j).app _ y)) := by
  constructor
  · rintro ⟨v⟩
    exact ⟨_, _, (exists_vertex_hoPullback_iff (f.app j) (g.app j) _ _).1 ⟨v, rfl, rfl⟩⟩
  · rintro ⟨x, y, h⟩
    obtain ⟨v, -⟩ := (exists_vertex_hoPullback_iff (f.app j) (g.app j) x y).2 h
    exact ⟨v⟩

/-- The ends `0` and `1` of the interval are different points of it, yet as maps of constant
simplicial spaces they have a homotopy fibre product with a point in every level: the path from
`0` to `1`. -/
theorem nonempty_levelwise_zero_one (n : ℕ) :
    Nonempty (((levelwise
      ((Functor.const SimplexCategoryᵒᵖ).map
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      ((Functor.const SimplexCategoryᵒᵖ).map
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).obj
          (op ⦋n⦌)) _⦋0⦌) :=
  nonempty_hoPullback_vertex_zero_one _ _ rfl rfl

/-- In the other order there is no point in any level: the paths run from the first map to the
second, and the interval has no edge from `1` to `0`. -/
theorem isEmpty_levelwise_one_zero (n : ℕ) :
    IsEmpty (((levelwise
      ((Functor.const SimplexCategoryᵒᵖ).map
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))
      ((Functor.const SimplexCategoryᵒᵖ).map
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))).obj
          (op ⦋n⦌)) _⦋0⦌) :=
  isEmpty_hoPullback_vertex_one_zero _ _ rfl rfl

/-- Over the point the levelwise homotopy fibre product is the product. -/
theorem nonempty_levelwise_toPoint_iso (A B : J ⥤ SSet.{u}) :
    Nonempty (levelwise (toPoint A) (toPoint B) ≅ A ⊗ B) :=
  ⟨hoPullbackFunctorToPointIso A B⟩

/-! ### Segal spaces -/

/-- The levelwise homotopy fibre product of Segal spaces is a Segal space. -/
theorem isSegalSpace_levelwise {X Y Z : SimplicialObject SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : IsSegalSpace X) (hY : IsSegalSpace Y) (hZ : IsSegalSpace Z) :
    IsSegalSpace (levelwise f g) :=
  isSegalSpace_hoPullbackFunctor f g hX hZ hY

/-- The levelwise homotopy fibre product of n-fold Segal spaces is an n-fold Segal space. -/
theorem isNFoldSegal_levelwise {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} n} (f : X ⟶ Z)
    (g : Y ⟶ Z) (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) (hZ : IsNFoldSegal Z) :
    IsNFoldSegal (levelwise f g) :=
  isNFoldSegal_hoPullbackFunctor f g hX hZ hY

/-! ### Relation to the library's constructions -/

/-- The homotopy fibre product of bisimplicial spaces is formed row by row. -/
theorem bisimplicialRow_levelwise {X Y Z : NUpleSimplicialSpace.{u} 2} (f : X ⟶ Z) (g : Y ⟶ Z)
    (q : SimplexCategory) :
    CobordismLurie.bisimplicialRow (levelwise f g) q =
      levelwise (X := CobordismLurie.bisimplicialRow X q) (Y := CobordismLurie.bisimplicialRow Y q)
        (Z := CobordismLurie.bisimplicialRow Z q)
        (Functor.whiskerLeft (sliceFunctor 0 fun _ => q).op f)
        (Functor.whiskerLeft (sliceFunctor 0 fun _ => q).op g) :=
  rfl

/-- The n-uple simplicial space of arrows of an (n+1)-uple simplicial space is the levelwise
homotopy fibre product of the source and target map with the pair of the two objects. -/
theorem homSpace_eq_levelwise {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    X.homSpace x y = levelwise
      (CartesianMonoidalCategory.lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (CartesianMonoidalCategory.lift (X.objPoint x) (X.objPoint y)) :=
  rfl

end Published2.HomotopyFibreProductSanity
