/-
The mapping path space of a map of simplicial sets: its projections and the maps into it.
-/
import Canon.Published2.InfinityCat.CommaObject

/-!
# The mapping path space

The mapping path space of a map `f : X ⟶ Y` of simplicial sets is the comma object `f ↓ 𝟙 Y`, that
is `SSet.comma f (𝟙 Y)`: its simplices are a simplex `x` of `X` together with a path in `Y` that
starts at `f x`.

## Main definitions

* `Published3.MappingPathSpace.start`: the projection to `X`.
* `Published3.MappingPathSpace.finish`: the end point map to `Y`.
* `Published3.MappingPathSpace.ofCylinder`: the map into the mapping path space given by a cylinder.
* `Published3.MappingPathSpace.map`: the map induced by a commutative square.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Published2

namespace Published3.MappingPathSpace

variable {W X Y X' Y' : SSet.{u}}

/-- The projection from the mapping path space of `f : X ⟶ Y` to `X`: it sends a simplex `x` of `X`
together with a path that starts at `f x` to `x`.

See more: standard textbooks
Convention: `X` and `Y` are any simplicial sets; `Y` need not be a Kan complex. -/
noncomputable def start (f : X ⟶ Y) : comma f (𝟙 Y) ⟶ X :=
  CommaObject.source f (𝟙 Y)

/-- The end point map from the mapping path space of `f : X ⟶ Y` to `Y`: it sends a simplex `x` of
`X` together with a path that starts at `f x` to the end of the path.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.136.
See more: May, A Concise Course in Algebraic Topology, Ch. 7 §3
Convention: the mapping path space of a map of simplicial sets, with the interval `Δ[1]`. -/
noncomputable def finish (f : X ⟶ Y) : comma f (𝟙 Y) ⟶ Y :=
  CommaObject.target f (𝟙 Y)

/-- The map into the mapping path space of `f : X ⟶ Y` given by a map `x : W ⟶ X` and a cylinder `h`
in `Y` that starts at `x ≫ f`: it sends a simplex `w` of `W` to `x w` and the path `h (w, -)`, which
starts at `f (x w)`.

Original citation: Riehl (2014), Categorical homotopy theory, p.186.
See more: Lurie, Kerodon, Example 3.1.7.10 (Tag 0101)
Convention: the mapping path space of a map of simplicial sets, with the interval `Δ[1]`. -/
noncomputable def ofCylinder {f : X ⟶ Y} (x : W ⟶ X) (h : W ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ h = x ≫ f) : W ⟶ comma f (𝟙 Y) :=
  CommaObject.lift x (ι₁ ≫ h) h h₀ (Category.comp_id _).symm

/-- The map of mapping path spaces induced by a commutative square from `f : X ⟶ Y` to
`f' : X' ⟶ Y'` with the maps `a : X ⟶ X'` and `b : Y ⟶ Y'`: it sends a simplex `x` of `X` and a path
`γ` that starts at `f x` to `a x` and the path `b γ`, which starts at `f' (a x)`.

See more: standard textbooks -/
noncomputable def map {f : X ⟶ Y} {f' : X' ⟶ Y'} (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ f') : comma f (𝟙 Y) ⟶ comma f' (𝟙 Y') :=
  CommaObject.map a b b h.symm ((Category.comp_id b).trans (Category.id_comp b).symm)

end Published3.MappingPathSpace
