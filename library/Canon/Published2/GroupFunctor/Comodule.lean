/-
The representation of an affine group scheme on a comodule, and the comodule of a representation.
-/
import Canon.Lemmas.Links2.GroupFunctor.UniversalPoint
import Canon.Published2.GroupFunctor.Coaction

/-!
# Comodules and representations

Let `H` be a commutative Hopf algebra over a field `k` and `G` the affine group scheme `Spec H`,
given by its functor of points.  A point `g : H → R` acts on a right comodule `V` over `H`: it sends
`1 ⊗ v` to `∑ g hᵢ ⊗ vᵢ` if the coaction sends `v` to `∑ vᵢ ⊗ hᵢ`.  Conversely the universal point,
the identity of `H`, acts on a representation of `G` by a coaction of `H`.

## Main definitions

* `Published2.GroupFunctor.Rep.ofComod`: the representation of a comodule.
* `Published2.GroupFunctor.Rep.toComod`: the comodule of a representation.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace Published2.GroupFunctor.Rep

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The **representation of a comodule**: the functor from the right comodules over a commutative
Hopf algebra `H` to the representations of `Spec H` that keeps the vector space and lets a point
`g : H → R` send `1 ⊗ v` to `∑ g hᵢ ⊗ vᵢ` if the coaction sends `v` to `∑ vᵢ ⊗ hᵢ`.

Original citation: Waterhouse, Introduction to Affine Group Schemes.
See more: Ciappara, Williamson, Lectures on the geometry and modular representation theory of algebraic
groups, arXiv:2004.14791, Definitions 2.2-2.3, Proposition 2.4; Costantino and Lê, Stated skein
algebras of surfaces, arXiv:1907.11400 -/
def ofComod : Comod.{u, u, u} k H ⥤ Rep (AffineGroup.points k H) where
  obj M := ⟨M, representationOfEnd (G := AffineGroup.points k H) (fun R => comodHom M R)
    fun φ g m => comodHom_map M φ.hom g m⟩
  map f := ⟨f.1, fun _ g => comodHom_comp_baseChange f g⟩

/-- The **comodule of a representation**: the functor from the representations of `Spec H` to the
right comodules over `H` that keeps the vector space and takes for coaction the action of the
universal point, the identity of `H`.

Original citation: Waterhouse, Introduction to Affine Group Schemes.
See more: Ciappara, Williamson, Lectures on the geometry and modular representation theory of algebraic
groups, arXiv:2004.14791, Definitions 2.2-2.3, Proposition 2.4; Costantino and Lê, Stated skein
algebras of surfaces, arXiv:1907.11400 -/
def toComod : Rep (AffineGroup.points k H) ⥤ Comod.{u, u, u} k H where
  obj V :=
    { carrier := V
      coact := (TensorProduct.comm k H V).toLinearMap ∘ₗ
        V.coaction (U := CommAlgCat.of k H) (universalPoint k H)
      coassoc := LinearMap.ext (universalCoact_coassoc V)
      counit := LinearMap.ext (universalCoact_counit V) }
  map f := ⟨f.1, LinearMap.ext (universalCoact_hom f)⟩

end Published2.GroupFunctor.Rep
