import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Oriented
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.StateSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SurgeryValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SphereValue

/-!
# Reshetikhin–Turaev values of all closed oriented three-manifolds

Surgery gives every connected manifold one value, so every closed oriented manifold has exactly
one multiplicative value, and a sphere the value `D⁻¹`. A comparison with a state sum only has to
be made on the manifolds given by surgery.

## Main results

* `IsMultiplicativeReshetikhinTuraevValue.exists_value`, `unique_value`.
* `IsMultiplicativeReshetikhinTuraevValue.iff_eq_inv_of_homeomorph_sphere`.
* `IsMultiplicativeReshetikhinTuraevValue.stateSum_eq`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

universe w v u v' u' i

/-- A manifold homeomorphic to the three-sphere is orientation-preservingly homeomorphic to it,
whichever of the two orientations it carries. -/
theorem ClosedOrientedManifold.areOrientedHomeomorphic_sphere_of_homeomorph
    {M : ClosedOrientedManifold 3} (e : M.carrier ≃ₜ SphereThree) :
    AreOrientedHomeomorphic M.orientation orientedSphereThree.orientation := by
  have : ConnectedSpace SphereThree := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have : ConnectedSpace orientedSphereThree.carrier := ‹ConnectedSpace SphereThree›
  have : ConnectedSpace M.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨f⟩ := nonempty_diffeomorph_of_homeomorph M.orientation orientedSphereThree.orientation e
  exact areOrientedHomeomorphic_sphere_of_diffeomorph f

namespace IsMultiplicativeReshetikhinTuraevValue

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsModularCategory k C] {D : k}

/-- Every closed oriented three-manifold has a value. -/
theorem exists_value (hD : D ^ 2 = sphericalDim k C) (M : ClosedOrientedManifold 3) :
    ∃ x, IsMultiplicativeReshetikhinTuraevValue k C D M x :=
  have := Fintype.ofFinite (SimpleClass C)
  exists_of_connected hD (fun Y _ =>
    let ⟨y, hy⟩ := Modular.exists_isReshetikhinTuraevValue Y.carrier Y.orientation hD
    ⟨Y, y, .refl _, hy⟩) M

/-- No closed oriented three-manifold has two values. -/
theorem unique_value {M : ClosedOrientedManifold 3} {x x' : k}
    (h : IsMultiplicativeReshetikhinTuraevValue k C D M x)
    (h' : IsMultiplicativeReshetikhinTuraevValue k C D M x') : x = x' :=
  have := Fintype.ofFinite (SimpleClass C)
  h.unique (fun _ _ _ _ e hy hy' =>
    Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic e hy hy') h'

/-- A manifold homeomorphic to the sphere has the value `D⁻¹` and no other. -/
theorem iff_eq_inv_of_homeomorph_sphere (hD : D ^ 2 = sphericalDim k C)
    {S : ClosedOrientedManifold 3} (hS : Nonempty (S.carrier ≃ₜ SphereThree)) (x : k) :
    IsMultiplicativeReshetikhinTuraevValue k C D S x ↔ x = D⁻¹ := by
  obtain ⟨e⟩ := hS
  have h : IsMultiplicativeReshetikhinTuraevValue k C D S D⁻¹ :=
    (of_isValue (M := orientedSphereThree)
      (isReshetikhinTuraevValue_sphere k C D hD)).of_areOrientedHomeomorphic
      (ClosedOrientedManifold.areOrientedHomeomorphic_sphere_of_homeomorph e).symm
  exact ⟨fun hx => unique_value hx h, fun hx => hx ▸ h⟩

variable {K : Type w} [Field K] {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear K A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear K A] [RightRigidCategory A]
  [PivotalCategory A] [IsFiniteSemisimpleSpherical K A]
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → A} {hJ : IsCompleteSimpleFamily K J}

/-- If on connected manifolds with a value by surgery the state sum of every oriented
triangulation is a multiplicative function `f` of the value, then on every manifold it is `f` of
the value. -/
theorem stateSum_eq (f : k →* K)
    (hS : ∀ (N : ClosedOrientedManifold 3) (y : k), ConnectedSpace N.carrier →
      IsReshetikhinTuraevValue k C D N.orientation y →
      ∀ (n : ℕ) (T : OrientedSingularManifold (Fin n))
        (h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ N.carrier),
        T.IsOrientedTriangulation h N.orientation → StateSum.stateSum K T J hJ = f y)
    {M : ClosedOrientedManifold 3} {x : k}
    (hx : IsMultiplicativeReshetikhinTuraevValue k C D M x) {n : ℕ}
    {T : OrientedSingularManifold (Fin n)}
    {h : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M.carrier}
    (hT : T.IsOrientedTriangulation h M.orientation) :
    StateSum.stateSum K T J hJ = f x :=
  have := Fintype.ofFinite (SimpleClass C)
  stateSum_eq_of_connected hx.1 (fun Y _ =>
    let ⟨y, hy⟩ := Modular.exists_isReshetikhinTuraevValue Y.carrier Y.orientation hx.1
    ⟨Y, y, .refl _, hy⟩)
    (fun _ _ _ _ e hy hy' =>
      Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic e hy hy')
    f (fun N y hy => hS N y hy.connectedSpace hy) hx hT

end IsMultiplicativeReshetikhinTuraevValue

end Canon

end
