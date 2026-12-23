import Canon.Published5.StringNet.CirclesCat
import Canon.Published5.StringNet.Insertion
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# String nets with an object on the boundary

The boundary of a surface may carry an object of the pseudo-abelian completion of the category of
boundary values. The string nets of the surface are then pairs of a coloured graph and of a morphism
from its boundary value to this object.

## Main definitions

* `Published5.StringNet.BoundaryGraph`: these pairs.
* `Published5.StringNet.BoundarySpace`: the string-net space.
* `Published5.StringNet.BoundarySpace.mk`: the class of a pair.
-/

open CategoryTheory MonoidalCategory TensorCat Idempotents
open BordismPresentation.StringNet
open scoped Manifold

universe w s v u

namespace Published5.StringNet

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C]

variable (C) in
/-- The boundary values on the circles `a : A` as objects of the completion. -/
noncomputable abbrev circlesEmbedding (A : Type) :
    CirclesCat k C A ⥤ Karoubi (Mat_ (CirclesCat k C A)) :=
  Mat_.embedding _ ⋙ toKaroubi _

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type} [Fintype A]

/-- The morphisms from a boundary value `V` to the object `Y`. -/
abbrev BoundaryHom (Y : Karoubi (Mat_ (CirclesCat k C A))) (V : A → CircleValue C) :
    Type max w v u :=
  (circlesEmbedding k C A).obj (CirclesCat.obj k V) ⟶ Y

/-- The pairs `(φ, Γ)` of a coloured graph `Γ` on the surface, with some boundary value `V`, and a
morphism `φ` from `V` to `Y`. -/
abbrev BoundaryGraph (c : Collars σ A) (Y : Karoubi (Mat_ (CirclesCat k C A))) :
    Type max w s v u :=
  Σ V : A → CircleValue C, BoundaryHom k Y V × GraphWithLegs σ c.interior (c.value V)

variable {c : Collars σ A} {Y : Karoubi (Mat_ (CirclesCat k C A))}

/-- The local relations of the discs in the surface. -/
def IsDiscRelation (d : BoundaryGraph k c Y →₀ k) : Prop :=
  ∃ (V : A → CircleValue C) (φ : BoundaryHom k Y V)
    (e : GraphWithLegs σ c.interior (c.value V) →₀ k),
    e ∈ nullWithLegs k σ c.interior (c.value V) ∧ d = e.mapDomain fun Γ => ⟨V, φ, Γ⟩

/-- The relations `(φ f, Γ) = (φ, f Γ)` for combinations `f` of graphs on the annuli along the
boundary circles. -/
def IsCollarRelation (d : BoundaryGraph k c Y →₀ k) : Prop :=
  ∃ (V W : A → CircleValue C) (φ : BoundaryHom k Y W) (f : (∀ a, AnnulusGraph (V a) (W a)) →₀ k)
    (Γ : GraphWithLegs σ c.interior (c.value V)),
    d = .single ⟨V, (circlesEmbedding k C A).map
        (Finsupp.linearCombination k (CirclesCat.homMk k) f) ≫ φ, Γ⟩ 1 -
      f.mapDomain fun F => ⟨W, φ, collarInsertion Γ F⟩

/-- The relations `(φ + ψ, Γ) = (φ, Γ) + (ψ, Γ)`. -/
def IsSumRelation (d : BoundaryGraph k c Y →₀ k) : Prop :=
  ∃ (V : A → CircleValue C) (φ ψ : BoundaryHom k Y V) (Γ : GraphWithLegs σ c.interior (c.value V)),
    d = .single ⟨V, φ + ψ, Γ⟩ 1 - .single ⟨V, φ, Γ⟩ 1 - .single ⟨V, ψ, Γ⟩ 1

variable (c Y)

/-- The string-net space `H^string(Σ, Y)` of an oriented surface `Σ` with parametrised boundary
circles, whose boundary carries an object `Y` of the pseudo-abelian completion `C(∂Σ)` of the
category of boundary values: the formal combinations of pairs `(φ, Γ)` of a coloured graph `Γ` with
some boundary value `V` and a morphism `φ` from `V` to `Y`, modulo the local relations of the discs
in `Σ` and the relations `(φ f, Γ) = (φ, f Γ)` for the string nets `f` on `∂Σ × I`.

See more: kirillov-string-net-turaev-viro p.20
Convention: the boundary circles are parametrised, so that `∂Σ` is a union of standard circles; the pairs are also made additive in `φ`, which follows from the other relations if there is a boundary circle. -/
abbrev BoundarySpace : Type max w s v u :=
  (BoundaryGraph k c Y →₀ k) ⧸
    Submodule.span k {d | IsDiscRelation k d ∨ IsCollarRelation k d ∨ IsSumRelation k d}

variable {c Y}

/-- The class of a pair in the string-net space. -/
noncomputable def BoundarySpace.mk (Γ : BoundaryGraph k c Y) : BoundarySpace k c Y :=
  Submodule.Quotient.mk (Finsupp.single Γ 1)

end Published5.StringNet
