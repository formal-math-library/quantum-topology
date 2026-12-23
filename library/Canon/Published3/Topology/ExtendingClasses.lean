/-
The classes of a space that extend over a larger space.
-/
import Canon.Lemmas.Links3.Topology.InducedClass

/-!
# Classes that extend over a larger space

A map from the boundary of a manifold to the circle need not extend to a map of the whole manifold.
If the boundary `∂M` is connected, the classes in `H¹(∂M; ℤ)` of the maps that extend are the image
of the restriction `H¹(M; ℤ) → H¹(∂M; ℤ)`.  For a compact orientable 3-manifold `M` this subgroup
has half the rank of `H¹(∂M; ℤ)`.

## Main definition

* `Published3.extendingClasses i t`: this subgroup, for a continuous map `i : T → X`.
-/

universe u v

noncomputable section

namespace Published3

/-- The classes of maps `T → S¹` which **extend over** `X`, for a continuous map `i : T → X`,
usually the inclusion of a subset. They are the classes in `Hom(π₁(T, t), ℤ)` of the maps `f ∘ i`
with a continuous map `f : X → S¹`. When `T` is path-connected and `X` has the homotopy type of a CW
complex, this is the image of the restriction `i^* : H¹(X; ℤ) → H¹(T; ℤ)`.

See more: standard textbooks
Convention: in the sources `T` is path-connected and `X` has the homotopy type of a CW complex; for other spaces the subgroup is defined by maps to the circle. -/
def extendingClasses {T : Type u} {X : Type v} [TopologicalSpace T] [TopologicalSpace X]
    (i : C(T, X)) (t : T) : Subgroup (FundamentalGroup.Concat T t →* Multiplicative ℤ) where
  carrier := {φ | ∃ f : C(X, Circle), Circle.inducedClassOfMap (f.comp i) t = φ}
  one_mem' := ⟨1, inducedClassOfMap_one t⟩
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f * g, inducedClassOfMap_mul (f.comp i) (g.comp i) t⟩
  inv_mem' := by
    rintro _ ⟨f, rfl⟩
    exact ⟨f⁻¹, inducedClassOfMap_inv (f.comp i) t⟩

end Published3
