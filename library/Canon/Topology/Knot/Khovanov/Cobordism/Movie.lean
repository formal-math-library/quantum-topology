import Canon.Topology.Knot.Khovanov.Complex
import Canon.Topology.Knot.Khovanov.Cobordism

noncomputable section

open CategoryTheory Limits Set
open scoped TensorProduct

namespace Khovanov

local notation "𝔽(" C ")" => ⨂[GroundRing] _ : ConnectedComponents C, DualNumber GroundRing

open Classical in
/-- The death map along an injection `φ : κ → ι` of circles: the `c`-deformed counit `ε` on the
circles off the image of `φ` and the identity on the others,
`⊗ᵢ wᵢ ↦ (∏_{i ∉ φ(κ)} ε(wᵢ)) ⊗ₖ w_{φ k}`.
See more: Khovanov, A categorification of the Jones polynomial, §6.3, unnumbered (p. 39, prose).
Catalogue: qt-def-death-cobordism-move. -/
def counitAlong (R : Type*) [CommRing R] {ι κ : Type*} [Fintype ι] (c : R) (φ : κ → ι) :
    (⨂[R] _ : ι, DualNumber R) →ₗ[R] ⨂[R] _ : κ, DualNumber R :=
  PiTensorProduct.lift <| (MultilinearMap.mkPiAlgebra R ι (⨂[R] _ : κ, DualNumber R)).compLinearMap
    fun i => if h : ∃ k, φ k = i then
      (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : κ => DualNumber R) h.choose).toLinearMap
    else Algebra.linearMap R _ ∘ₗ deformedCounit R c

namespace PlaneDiagram

variable {D₀ D₁ : PlaneDiagram}

/-- `P₀ = Q₀ ∪ T` and `P₁ = Q₁ ∪ T` cap one tangle `T′ ⊆ (ℝ² \ int U) × ℝ` with two systems
`Qᵢ = Pᵢ ∩ U` of arcs (and circles) in the closed disc `U` joining the points of `T ∩ ∂U`: `U` is
free of crossings and the links agree off the cylinder over `int U`, so `I` is shared. Each `Pᵢ`
meets `∂U` in finitely many points, each a genuine crossing of `∂U` (in the closure of both
`Pᵢ ∩ int U` and `Pᵢ \ U`): the endpoints of `T′` and of the arcs of `Qᵢ`.
See more: Khovanov, A categorification of the Jones polynomial, §4.3, unnumbered, prose.
Catalogue: qt-con-capping-a-tangle-with-two-arc-systems-to-form-two-plane-diag. -/
def IsCappingPair (U : Set (ℝ × ℝ)) (P₀ P₁ : PlaneDiagram) : Prop :=
  CurveDiagram.IsClosedDisc (ℝ × ℝ) U ∧ P₀.crossings ∩ U = ∅ ∧ P₁.crossings ∩ U = ∅ ∧
    {x ∈ P₀.link | x.1 ∉ interior U} = {x ∈ P₁.link | x.1 ∉ interior U} ∧
    ∀ P ∈ ({P₀, P₁} : Set PlaneDiagram), (P.image ∩ frontier U).Finite ∧
      ∀ x ∈ P.image ∩ frontier U, x ∈ closure (P.image ∩ interior U) ∧ x ∈ closure (P.image \ U)

/-- `f : C(P₀) → C(P₁)`, `P₀`, `P₁` with the same crossings, is the map of complexes of the cube map
with vertex maps satisfying `r`: it sends `V_{P₀}(L)` to `V_{P₁}(L)` by a map `g` with `r L L g`
(read through `V(L) ≅ F(P(L))`) and to zero in the other summands.
See more: Khovanov, A categorification of the Jones polynomial, §4.3, unnumbered, prose,
equation (64).
See more: Khovanov, A categorification of the Jones polynomial, §6.3, unnumbered (p. 39, prose).
Catalogue: qt-def-birth-cobordism-move, qt-def-fusion-saddle-cobordism-move,
qt-def-death-cobordism-move. -/
def IsCubeComplexMap (Q₀ : D₀.CubeOfResolutions) (Q₁ : D₁.CubeOfResolutions)
    (r : ∀ (L₀ : Finset D₀.crossingFinset) (L₁ : Finset D₁.crossingFinset),
      (𝔽(Q₀.resolutions.res fun x => decide (x ∈ L₀)) →ₗ[GroundRing]
        𝔽(Q₁.resolutions.res fun x => decide (x ∈ L₁))) → Prop)
    (f : Q₀.signedCubeComplex ⟶ Q₁.signedCubeComplex) : Prop :=
  ∀ (n : ℤ) (L₀ : {L : Finset D₀.crossingFinset // (L.card : ℤ) = n})
    (L₁ : {L : Finset D₁.crossingFinset // (L.card : ℤ) = n}),
    (L₀.1.map (.subtype _) = L₁.1.map (.subtype _) → ∃ g, r L₀ L₁ g ∧
      (biproduct.ι (fun L : {L : Finset D₀.crossingFinset // (L.card : ℤ) = n} =>
          Q₀.signedCube.obj L.1) L₀ ≫ f.f n ≫
        biproduct.π (fun L : {L : Finset D₁.crossingFinset // (L.card : ℤ) = n} =>
          Q₁.signedCube.obj L.1) L₁).hom =
        (Q₁.vertexEquiv L₁).symm.toLinearMap ∘ₗ g ∘ₗ (Q₀.vertexEquiv L₀).toLinearMap) ∧
    (L₀.1.map (.subtype _) ≠ L₁.1.map (.subtype _) →
      biproduct.ι (fun L : {L : Finset D₀.crossingFinset // (L.card : ℤ) = n} =>
          Q₀.signedCube.obj L.1) L₀ ≫ f.f n ≫
        biproduct.π (fun L : {L : Finset D₁.crossingFinset // (L.card : ℤ) = n} =>
          Q₁.signedCube.obj L.1) L₁ = 0)

end PlaneDiagram

end Khovanov
