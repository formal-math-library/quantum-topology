/-
Tests for closed manifolds as bordisms between empty bordisms.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.SolidTorus
import Canon.Lemmas.Links3.Bordism.ClosedTwoBordism
import Canon.Manifold.Orientation.Sphere
import Canon.Published3.Bordism.ClosedTwoBordism

/-!
# Tests for closed manifolds as bordisms between empty bordisms

* Every closed oriented manifold, for instance the sphere, is a 2-morphism between the empty
  bordisms.
* The 2-morphism is determined by the closed manifold up to equivalence.
* A manifold that is a 2-morphism between empty bordisms is compact and has no boundary.
* The solid torus is no closed manifold.
-/

namespace Published3.ClosedTwoBordismSanity

open BordismB BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T : BordismB M N} {W W' : TwoBordism S T}

/-- A closed oriented manifold over the model of the bordisms with corners is a 2-morphism between
bordisms without points. -/
theorem isClosedTwoBordism_ofClosed [IsEmpty M.carrier] [IsEmpty N.carrier] [IsEmpty S.carrier]
    [IsEmpty T.carrier] (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) X]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ X]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X]
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X) :
    IsClosedTwoBordism (TwoBordism.ofClosed S T X o) o :=
  ⟨inferInstance, inferInstance, Diffeomorph.refl _ X ∞,
    Manifold.Orientation.preserves_diffeomorph_refl o⟩

/-- Every closed oriented manifold of dimension `m + 2` is a 2-morphism between bordisms without
points, for instance the sphere. -/
theorem exists_isClosedTwoBordism_sphere (m : ℕ) :
    ∃ W : TwoBordism (emptyBordism (empty m) (empty m)) (emptyBordism (empty m) (empty m)),
      IsClosedTwoBordism W (Manifold.sphereOrientation (m + 2)) :=
  exists_isClosedTwoBordism _ _ _

section

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {o : Manifold.Orientation I X}

/-- The 2-morphism of a closed manifold is unique up to equivalence. -/
theorem equiv_of_isClosedTwoBordism (h : IsClosedTwoBordism W o) (h' : IsClosedTwoBordism W' o) :
    W.Equiv W' := by
  obtain ⟨hS, hT, ψ, hψ⟩ := h
  obtain ⟨-, -, ψ', hψ'⟩ := h'
  have hM : IsEmpty M.carrier := ⟨fun x => hS.false (S.inEnd x)⟩
  have hN : IsEmpty N.carrier := ⟨fun y => hS.false (S.outEnd y)⟩
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  exact ⟨ψ.trans ψ'.symm, hψ.diffeomorph_trans hψ'.diffeomorph_symm, 1, one_pos,
    fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2,
    fun p _ => isEmptyElim p.2⟩

/-- A manifold that is a 2-morphism between empty bordisms is compact and has no boundary. -/
theorem compactSpace_and_boundarylessManifold (h : IsClosedTwoBordism W o) :
    CompactSpace X ∧ BoundarylessManifold I X := by
  obtain ⟨hS, hT, ψ, -⟩ := h
  have hM : IsEmpty M.carrier := ⟨fun x => hS.false (S.inEnd x)⟩
  have hN : IsEmpty N.carrier := ⟨fun y => hS.false (S.outEnd y)⟩
  have := isEmpty_cylinder_carrier M
  have := isEmpty_cylinder_carrier N
  refine ⟨ψ.toHomeomorph.compactSpace, ⟨fun x => ?_⟩⟩
  obtain ⟨w, rfl⟩ := ψ.surjective x
  refine ((ψ.isLocalDiffeomorph w).isInteriorPoint_iff (by simp)).1 ?_
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : w ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := hb
  rw [W.boundary_eq] at hb'
  rcases hb' with (⟨p, -⟩ | ⟨p, -⟩) | (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.2

end

/-- The solid torus, a 2-morphism from the empty surface to the torus, is no closed manifold. -/
theorem not_isClosedTwoBordism_solidTorus :
    ¬ IsClosedTwoBordism SolidTorus.solidTorus SolidTorus.solidTorus.orientation := fun h =>
  h.2.1.elim (Manifold.TorusOverHalfSpace.mk 1 1)

end Published3.ClosedTwoBordismSanity
