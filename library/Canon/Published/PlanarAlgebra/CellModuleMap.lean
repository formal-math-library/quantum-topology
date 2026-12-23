import Canon.PlanarAlgebra.AnnularTL.CellModule

/-!
# The universal property of the cell modules

A vector of a representation of the annular Temperley–Lieb category on which the rotation by one
point acts by a scalar gives a map from a cell module to the representation.

## Main definitions

* `Published.PlanarAlgebra.AnnularRep`: representations of the annular Temperley–Lieb category.
* `Published.PlanarAlgebra.cellModuleMap`: the map from a cell module.
-/

universe u

namespace Published.PlanarAlgebra

open AnnularTL

/-- A representation at loop value `δ` of the category of annular Temperley–Lieb diagrams, with one
object `x` for a circle with `size x` marked points: a complex vector space for each object and a
linear map for each diagram. The radial diagrams act as the identity, and the product of two
diagrams is the composite diagram times `δ` to the number of circles erased in it.

For the objects `ℕ` and `size n = n` these are the functors from the category of all diagrams to
vector spaces.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2) -/
structure AnnularRep {X : Type*} (size : X → ℕ) (δ : ℂ) where
  /-- The vector space of an object. -/
  space : X → Type u
  [addCommGroup : ∀ x, AddCommGroup (space x)]
  [module : ∀ x, Module ℂ (space x)]
  /-- The linear map of a diagram. -/
  map : ∀ {x y : X}, Diagram (size x) (size y) → space x →ₗ[ℂ] space y
  map_id : ∀ x, map (Diagram.id (size x)) = LinearMap.id
  map_comp : ∀ {x y z : X} (E : Diagram (size y) (size z)) (D : Diagram (size x) (size y)),
    map E ∘ₗ map D = δ ^ E.circles D • map (E.comp D)

/-- The spaces of a representation are additive groups. -/
instance AnnularRep.instAddCommGroup {X : Type*} {size : X → ℕ} {δ : ℂ} (V : AnnularRep size δ)
    (x : X) : AddCommGroup (V.space x) :=
  V.addCommGroup x

/-- The spaces of a representation are complex vector spaces. -/
instance AnnularRep.instModule {X : Type*} {size : X → ℕ} {δ : ℂ} (V : AnnularRep size δ)
    (x : X) : Module ℂ (V.space x) :=
  V.module x

/-- The linear map from the cell module `W_{t,z}` to a representation, at the object `y`, that a
vector `v` at an object `x` with `t` points gives when the rotation by one point multiplies `v` by
`z`: it sends the class of a diagram to the value of the diagram at `v`. For `t = 0` every vector
gives such a map.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2)
Convention: for every such `v`; the maps at all `y` form a homomorphism of representations, as in the source, when the diagrams with fewer than `t` through curves send `v` to zero and, for `t = 0`, a curve around the hole multiplies it by `z + z⁻¹`. -/
noncomputable def cellModuleMap {X : Type*} {size : X → ℕ} {δ : ℂ} (V : AnnularRep size δ) {x : X}
    (z : ℂˣ) (v : V.space x)
    (hv : 0 < size x → V.map (Diagram.rotation (size x) 1) v = (z : ℂ) • v) (y : X) :
    CellModule (size x) z (size y) →ₗ[ℂ] V.space y :=
  (cellRelations (size x) z (size y)).liftQ
    (Finsupp.linearCombination ℂ fun D => V.map D.diagram v) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨ht, D, D', hD, rfl⟩
      have h := LinearMap.congr_fun (V.map_comp D.diagram (Diagram.rotation (size x) 1)) v
      simp only [LinearMap.comp_apply, hv ht, map_smul, (Diagram.comp_rotation D.diagram 1).2,
        pow_zero, one_smul] at h
      simp [hD, ← h])

end Published.PlanarAlgebra
