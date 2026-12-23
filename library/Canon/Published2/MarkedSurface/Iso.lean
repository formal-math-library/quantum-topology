/-
Marked surfaces and the isomorphisms between them.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isomorphisms of marked surfaces

By a marked surface `(X, P)` we mean a smooth oriented surface `X`, whose boundary may or may not
be empty, and a set `P` of points of `X`, called marked; in every application `P` is finite.  An
isomorphism of two such pairs is an orientation-preserving diffeomorphism which takes the one set
of marked points onto the other.  This makes the marked surfaces into a groupoid, and the mapping
class group of a marked surface consists of the isotopy classes of its automorphisms.

## Main definitions

* `Published2.MarkedSurface.Iso θ₁ P₁ θ₂ P₂`: the type of isomorphisms between two marked
  surfaces, the source having orientation `θ₁` and marked points `P₁`, the target having
  orientation `θ₂` and marked points `P₂`.
* `Published2.MarkedSurface.Iso.refl`, `Published2.MarkedSurface.Iso.symm`,
  `Published2.MarkedSurface.Iso.trans`: the groupoid operations, namely identity, inverse and
  composition.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.MarkedSurface

-- The source surface.
variable {V₁ : Type*} [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] {B₁ : Type*} [TopologicalSpace B₁]
  {J₁ : ModelWithCorners ℝ V₁ B₁} {X₁ : Type*}
  [TopologicalSpace X₁] [ChartedSpace B₁ X₁]
  [IsManifold J₁ ∞ X₁]

-- The target surface.
variable {V₂ : Type*} [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂] {B₂ : Type*} [TopologicalSpace B₂]
  {J₂ : ModelWithCorners ℝ V₂ B₂} {X₂ : Type*}
  [TopologicalSpace X₂] [ChartedSpace B₂ X₂]
  [IsManifold J₂ ∞ X₂]

-- A third surface, needed for composition.
variable {V₃ : Type*} [NormedAddCommGroup V₃]
  [NormedSpace ℝ V₃] {B₃ : Type*} [TopologicalSpace B₃]
  {J₃ : ModelWithCorners ℝ V₃ B₃} {X₃ : Type*}
  [TopologicalSpace X₃] [ChartedSpace B₃ X₃]
  [IsManifold J₃ ∞ X₃]

/-- An **isomorphism of marked surfaces** `(X₁, P₁) → (X₂, P₂)`, where `X₁` carries the
orientation `θ₁` and `X₂` the orientation `θ₂`: a `C^∞` diffeomorphism of `X₁` onto `X₂` that
respects these orientations and under which the image of the marked set `P₁` is precisely the
marked set `P₂`.

See more: fock-goncharov-moduli-local-systems p.7
See more: fock-goncharov-moduli-local-systems p.47
Convention: stated for oriented smooth manifolds of any dimension, with boundary or corners, and any sets of marked points, in the source compact surfaces with finitely many; marked points are chosen sets, not sets up to isotopy; the source has automorphisms, whose isotopy classes form the mapping class group. -/
structure Iso
    (θ₁ : Manifold.Orientation J₁ X₁) (P₁ : Set X₁) (θ₂ : Manifold.Orientation J₂ X₂)
    (P₂ : Set X₂) extends X₁ ≃ₘ^∞⟮J₁, J₂⟯ X₂ where
  /-- Orientations are respected by the underlying diffeomorphism. -/
  preserves :
    θ₁.Preserves θ₂ toDiffeomorph
  /-- The marked points of the source are mapped onto those of the target. -/
  image_eq :
    toDiffeomorph '' P₁ = P₂

namespace Iso

variable
  {θ₁ : Manifold.Orientation J₁ X₁} {P₁ : Set X₁}
  {θ₂ : Manifold.Orientation J₂ X₂} {P₂ : Set X₂}
  {θ₃ : Manifold.Orientation J₃ X₃} {P₃ : Set X₃}

private theorem preserves_refl
    (θ : Manifold.Orientation J₁ X₁) : θ.Preserves θ (Diffeomorph.refl J₁ X₁ ∞) :=
  θ.preserves_diffeomorph_refl

omit [IsManifold J₁ ∞ X₁] in
private theorem image_refl (P : Set X₁) :
    Diffeomorph.refl J₁ X₁ ∞ '' P = P :=
  Set.image_id P

/-- The **identity isomorphism** from the marked surface `(X₁, P)` to itself.

See more: standard textbooks -/
def refl
    (θ : Manifold.Orientation J₁ X₁)
    (P : Set X₁) : Iso θ P θ P where
  toDiffeomorph := Diffeomorph.refl J₁ X₁ ∞
  preserves := preserves_refl θ
  image_eq := image_refl P

private theorem preserves_symm (f : Iso θ₁ P₁ θ₂ P₂) : θ₂.Preserves θ₁ f.toDiffeomorph.symm :=
  f.preserves.diffeomorph_symm

private theorem image_symm (f : Iso θ₁ P₁ θ₂ P₂) :
    f.toDiffeomorph.symm '' P₂ = P₁ :=
  calc
    f.toDiffeomorph.symm '' P₂ = f.toDiffeomorph.symm '' (f.toDiffeomorph '' P₁) := by
      rw [f.image_eq]
    _ = P₁ := by
      simp only [Set.image_image, Diffeomorph.symm_apply_apply, Set.image_id']

/-- The **inverse** of an isomorphism of marked surfaces, given by inverting the underlying
diffeomorphism.

See more: standard textbooks -/
def symm (f : Iso θ₁ P₁ θ₂ P₂) : Iso θ₂ P₂ θ₁ P₁ where
  toDiffeomorph := f.toDiffeomorph.symm
  preserves := preserves_symm f
  image_eq := image_symm f

private theorem preserves_trans (f : Iso θ₁ P₁ θ₂ P₂) (g : Iso θ₂ P₂ θ₃ P₃) :
    θ₁.Preserves θ₃ (f.toDiffeomorph.trans g.toDiffeomorph) :=
  f.preserves.diffeomorph_trans g.preserves

private theorem image_trans (f : Iso θ₁ P₁ θ₂ P₂) (g : Iso θ₂ P₂ θ₃ P₃) :
    f.toDiffeomorph.trans g.toDiffeomorph '' P₁ = P₃ :=
  calc
    f.toDiffeomorph.trans g.toDiffeomorph '' P₁
        = g.toDiffeomorph '' (f.toDiffeomorph '' P₁) := by
      rw [Diffeomorph.coe_trans, Set.image_comp]
    _ = g.toDiffeomorph '' P₂ := by rw [f.image_eq]
    _ = P₃ := g.image_eq

/-- The **composite** of two isomorphisms of marked surfaces, `f` from `(X₁, P₁)` to `(X₂, P₂)`
and `g` from `(X₂, P₂)` to `(X₃, P₃)`, with `f` applied first and `g` second.

See more: standard textbooks -/
def trans (f : Iso θ₁ P₁ θ₂ P₂) (g : Iso θ₂ P₂ θ₃ P₃) : Iso θ₁ P₁ θ₃ P₃ where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  preserves := preserves_trans f g
  image_eq := image_trans f g

end Iso

end Published2.MarkedSurface
