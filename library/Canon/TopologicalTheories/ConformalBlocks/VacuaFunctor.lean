/-
Modular functors whose spaces, morphisms, disjoint unions and glueings are those of the covariantly
constant vacua.
-/
import Canon.TopologicalTheories.ConformalBlocks.SectionSpace
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.TopologicalTheories.ConformalBlocks.VacuaFunctor.GhostFactor

/-!
# Identifications with the vacua modular functor

The modular functor of conformal field theory gives to a labelled marked surface the covariantly
constant sections of the twisted vacua, carries them along a morphism by the diffeomorphism and
by the action of the morphism on the power of the ghost theory, takes disjoint unions to tensor
products of forms and glueings to sewing.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsUnion`: a curve on a disjoint union made of curves
  on the two surfaces.
* `FarTopology.ConformalBlocks.IsVacuaIdentification`: identifications of the spaces of a modular
  functor with the flat sections, compatible with morphisms, disjoint unions and sewing.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT

namespace FarTopology.ConformalBlocks

/-- The pointed curve `c` on the disjoint union of `S` and `T` is **made of** `c₁` on `S` and
`c₂` on `T`: the two inclusions are holomorphic, the further points of `c₁` come first and those
of `c₂` after them, and the coordinates are those of `c₁` and `c₂` near the points. -/
def PointedCurve.IsUnion {S T : MarkedSurface} {m₁ m₂ : ℕ} (c₁ : PointedCurve S m₁)
    (c₂ : PointedCurve T m₂) (c : PointedCurve (S.union T) (m₁ + m₂)) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₁.complexStructure.Curve) (M' := c.complexStructure.Curve)
      Sum.inl ∧
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (M := c₂.complexStructure.Curve) (M' := c.complexStructure.Curve)
      Sum.inr ∧
    (∀ k, c.point (Sum.inr (Fin.castAdd m₂ k)) = Sum.inl (c₁.point (Sum.inr k))) ∧
    (∀ k, c.point (Sum.inr (Fin.natAdd m₁ k)) = Sum.inr (c₂.point (Sum.inr k))) ∧
    (∀ i, c.coord (i.map (MarkedSurface.sumInl S T) (Fin.castAdd m₂)) ∘ Sum.inl
      =ᶠ[𝓝 (c₁.point i)] c₁.coord i) ∧
    ∀ i, c.coord (i.map (MarkedSurface.sumInr S T) (Fin.natAdd m₁)) ∘ Sum.inr
      =ᶠ[𝓝 (c₂.point i)] c₂.coord i

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The section `Ψ` is the image of the section `Φ` under the morphism `f`: at the image of a curve
under a diffeomorphism of the class of `f` it is the push-forward of the value at the curve, times
the number by which `f` acts there on the power `c / 2` of the ghost theory. -/
def IsSectionImage {X Y : MarkedSurface.Labeled (LevelLabel hN K)} (f : X ⟶ Y)
    (Φ : sectionSpace X) (Ψ : sectionSpace Y) : Prop :=
  ∀ (φ : MarkedSurface.Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) (m : ℕ)
    (c : PointedCurve X.toMarkedSurface m) (c' : PointedCurve Y.toMarkedSurface m),
    PointedCurve.IsImage φ c c' →
      IsPushforward hN φ (labelWeight X) (labelWeight Y)
        (fun p => congrArg LevelLabel.weight (f.preservesLabels φ hφ p))
        (ghostFactor (centralCharge N K / 2) f.toMorphism c' • Φ.1 m c) (Ψ.1 m c')

/-- The section `Ψ` on the disjoint union of `X` and `Y` is the **product** of the sections `Φ₁` on
`X` and `Φ₂` on `Y`: at a curve made of two curves, on a tensor made of two tensors, its value is
the product of the values of the factors. -/
def IsSectionProduct {X Y : MarkedSurface.Labeled (LevelLabel hN K)} (Φ₁ : sectionSpace X)
    (Φ₂ : sectionSpace Y) (Ψ : sectionSpace (X.sum Y)) : Prop :=
  ∀ (m₁ m₂ : ℕ) (c₁ : PointedCurve X.toMarkedSurface m₁) (c₂ : PointedCurve Y.toMarkedSurface m₂)
    (c : PointedCurve (X.sum Y).toMarkedSurface (m₁ + m₂)), PointedCurve.IsUnion c₁ c₂ c →
    ∀ (u₁ : ∀ i, slModule hN (pointWeight hN (labelWeight X) i))
      (u₂ : ∀ i, slModule hN (pointWeight hN (labelWeight Y) i))
      (u : ∀ i, slModule hN (pointWeight hN (labelWeight (X.sum Y)) i)),
      (∀ p, u (Sum.inl (MarkedSurface.sumInl _ _ p)) = u₁ (Sum.inl p)) →
      (∀ p, u (Sum.inl (MarkedSurface.sumInr _ _ p)) = u₂ (Sum.inl p)) →
      (∀ k, u (Sum.inr (Fin.castAdd m₂ k)) = u₁ (Sum.inr k)) →
      (∀ k, u (Sum.inr (Fin.natAdd m₁ k)) = u₂ (Sum.inr k)) →
        Ψ.1 _ c (PiTensorProduct.tprod ℂ u) =
          Φ₁.1 _ c₁ (PiTensorProduct.tprod ℂ u₁) * Φ₂.1 _ c₂ (PiTensorProduct.tprod ℂ u₂)

/-- **The identifications by which a modular functor is the one of the vacua**, on its spaces,
morphisms, disjoint unions and glueings: the data by which the vacua modular functor is constructed.
Each space is identified with the covariantly constant sections of the vacua twisted by the power
`c / 2` of the ghost theory, read in the frame fixed by the Lagrangian subgroup.

A morphism takes a section to the one which at the image of a curve under a diffeomorphism of its
class is the push-forward of the value at the curve, times the number by which the morphism acts on
the power `c / 2` of the ghost theory (`ghostFactor`).  On a disjoint union the section of `x ⊗ y`
is the product of the sections of `x` and `y`.  The glueing isomorphisms are sewing.

See more: andersen-ueno-rt-from-cft p.22
See more: andersen-ueno-rt-from-cft p.3
See more: Andersen, Ueno (2007), Geometric construction of modular functors from conformal field theory, Sections 5 to 8
Convention: a property that singles out the modular functor of the vacua; that there is one is Theorem 6.1. The twist, by the power `c / 2` of the ghost vacua (it makes the connection flat), is read in preferred frames: a section is a family of vacua, moved by push-forward and by `ghostFactor (c / 2)`. -/
def IsVacuaIdentification (V : BordismB.ModularFunctor (LevelLabel hN K))
    (e : SectionIdentification V) : Prop :=
  (∀ (X Y : MarkedSurface.Labeled (LevelLabel hN K)) (f : X ⟶ Y) (x : V.obj X),
    IsSectionImage f (e X x) (e Y (V.map f x))) ∧
  (∀ (X Y : MarkedSurface.Labeled (LevelLabel hN K)) (x : V.obj X) (y : V.obj Y),
    IsSectionProduct (e X x) (e Y y) (e (X.sum Y) ((V.unionIso X Y).symm (x ⊗ₜ[ℂ] y)))) ∧
  IsSewing V e

end FarTopology.ConformalBlocks

end
