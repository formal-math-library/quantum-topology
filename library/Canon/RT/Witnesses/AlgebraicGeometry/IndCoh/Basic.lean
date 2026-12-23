import Canon.AlgebraicGeometry.IndCoh.Basic

open CategoryTheory Limits Simplicial

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.Basic

/-- Membership of `i` in `U ⊆ Fin 2`, as a vertex of `[1]`. -/
def memIndex (i : Fin 2) (U : ULift.{1} (Finset (Fin 2))) : Fin 2 :=
  if i ∈ U.down then 1 else 0

/-- `U ↦ [i ∈ U]` is monotone. -/
theorem memIndex_mono (i : Fin 2) : Monotone (memIndex i) := fun U V h ↦ by
  unfold memIndex
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h h₁) h₂
  · exact Fin.zero_le _
  · exact le_rfl

/-- The index `U ↦ (0 ∈ U, 1 ∈ U)` of the square `P(Fin 2) ≅ [1] × [1]`. -/
def sqIndex : ULift.{1} (Finset (Fin 2)) ⥤ Fin 2 × Fin 2 :=
  Functor.prod' (memIndex_mono 0).functor (memIndex_mono 1).functor

variable {C : Type 1} [Category.{0} C]

/-- The commutative square `P → X, P → X', X → Y, X' → Y` as a functor on `P(Fin 2)`
(`∅ ↦ P`, `{0} ↦ X`, `{1} ↦ X'`, `{0, 1} ↦ Y`). -/
def sqFunctor {P X X' Y : C} (p₀ : P ⟶ X) (p₁ : P ⟶ X') (f : X ⟶ Y) (f' : X' ⟶ Y)
    (w : p₁ ≫ f' = p₀ ≫ f) : ULift.{1} (Finset (Fin 2)) ⥤ C :=
  sqIndex ⋙ Functor.uncurry.obj
    (ComposableArrows.mk₁ (ComposableArrows.homMk₁ (F := ComposableArrows.mk₁ p₁)
      (G := ComposableArrows.mk₁ f) p₀ f' w))

/-- The cube `N(P(Fin 2)) ⟶ N(C)` of a functor `P(Fin 2) ⥤ C`. -/
def cubeOfFunctor (F : ULift.{1} (Finset (Fin 2)) ⥤ C) : SSet.cube.{1} 2 ⟶ nerve C where
  app _ := ↾fun X ↦ (F.mapComposableArrows _).obj X

/-- The chosen pullback square `x ×_y x' → x, x', y` of a cospan of edges of `N(C)`, the
`fiberSquare` of the classical `DerivedGeometry` with `DSch = N(C)`. -/
noncomputable def pullbackCube [HasPullbacks C] {x x' y : (nerve C) _⦋0⦌}
    (e : (nerve C).Edge x y) (e' : (nerve C).Edge x' y) : SSet.cube.{1} 2 ⟶ nerve C :=
  cubeOfFunctor (sqFunctor (pullback.fst (nerve.homEquiv e) (nerve.homEquiv e'))
    (pullback.snd _ _) (nerve.homEquiv e) (nerve.homEquiv e') pullback.condition.symm)

end RT.Witnesses.AlgebraicGeometry.IndCoh.Basic
