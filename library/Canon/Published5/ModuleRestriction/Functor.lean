/-
The restriction functor of topologically free modules along an algebra map.
-/
import Canon.Hadic.ModuleCategory

/-!
# The restriction functor along an algebra map

Let `A` and `B` be algebras over `k⟦X⟧`, `h = X`, and `φ : A → B` an algebra map.  A topologically
free `B`-module `V[[h]]` becomes an `A`-module on which `a` acts as `φ a`: this is the restriction
functor `φ*`.

## Main definitions

* `Published5.restriction φ`: the functor `φ*`.

## See more

* C. Kassel, *Quantum groups*, Graduate Texts in Mathematics 155.
-/

universe u v w

open CategoryTheory PowerSeries

namespace Published5

open Hadic

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {B : Type w} [Ring B]
  [Algebra k⟦X⟧ B]

/-- The **restriction functor** `φ*` along an algebra map `φ : A → B` over `k⟦X⟧`, from the
topologically free `B`-modules to the topologically free `A`-modules.  The module `V[[h]]` over
`B` goes to the same module `V[[h]]`, on which an element `a` of `A` acts as `φ a` does; a
morphism of `B`-modules is also a morphism of `A`-modules and is kept as it is.

Original citation: Kassel, Quantum Groups.
See more: standard notion (Flake, Laugwitz, Posur, Projection formulas and induced functors on centers of
monoidal categories, arXiv:2402.10094, Section 7: restriction of modules along a morphism of
algebras, here for topologically free modules; Habiro, Lê, Unified quantum invariants for integral
homology spheres, arXiv:1503.03549, 2.1.2) -/
noncomputable def restriction (φ : A →ₐ[k⟦X⟧] B) :
    TopologicallyFreeModule k B ⥤ TopologicallyFreeModule k A where
  obj M := { V := M.V, ρ := M.ρ.comp φ }
  map f := ⟨f.1, fun a => f.2 (φ a)⟩

end Published5
