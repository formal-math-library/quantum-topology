import Canon.Lemmas.TuraevViro.CobordismBoundary

/-!
# The Turaev–Viro operator of a combinatorial cobordism

The state space of the boundary of a cobordism is the space of linear maps between the state
spaces of its two surfaces, so the invariant of the manifold is such a linear map.

## Main definitions

* `TuraevViro.CombinatorialCobordism.boundaryEquiv`: the identification of the state space of the
  boundary with the linear maps.
* `TuraevViro.CombinatorialCobordism.operator`: the Turaev–Viro operator.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The identification `H(∂M) = Homₖ(H(N₁), H(N₂))` of the state space of the boundary of a
cobordism with the space of linear maps between the state spaces of its two surfaces: on every
face of the first surface the colour on the boundary is read as a functional of the colours of
the face, by the evaluation of the two orientations of a 2-cell.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: the state spaces are written with the orientations of edges and the first sides that `o` and `b` give on `N₁` and `N₂`. -/
noncomputable def CombinatorialCobordism.boundaryEquiv (M : CombinatorialCobordism N₁ N₂)
    (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides) :
    M.manifold.boundarySpace k (C := C) o b ≃ₗ[k]
      (surfaceStateSpace k C N₁ (M.sourceOrientation o) (M.sourceBase b) →ₗ[k]
        surfaceStateSpace k C N₂ (M.target.orientation o) (M.target.base b)) :=
  LinearEquiv.ofBijective (M.boundaryHom k o b) (M.bijective_boundaryHom k o b)

/-- The Turaev–Viro operator `Z(M) : H(N₁) → H(N₂)` of a combinatorial 3-cobordism `M`, for a
spherical fusion category over an algebraically closed field of characteristic zero and the
square roots `r` and `Dg`: the invariant of `M` in the state space of its boundary, which is the
dual space of `H(N₁)` times `H(N₂)`, read as a linear map.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: the ground field is in the standing setting of §1 of Balsam–Kirillov, algebraically closed of characteristic zero, where `dim C` is never zero; the state spaces are written with the orientations of edges and the first sides that `o` and `b` give on `N₁` and `N₂`; other ones give isomorphic spaces. -/
noncomputable def CombinatorialCobordism.operator [IsAlgClosed k] [CharZero k]
    [MonoidalPreadditive C] [MonoidalLinear k C] (M : CombinatorialCobordism N₁ N₂)
    (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}) :
    surfaceStateSpace k C N₁ (M.sourceOrientation o) (M.sourceBase b) →ₗ[k]
      surfaceStateSpace k C N₂ (M.target.orientation o) (M.target.base b) :=
  M.boundaryEquiv k o b (M.manifold.stateSumInvariant k o b r Dg)

end TuraevViro
