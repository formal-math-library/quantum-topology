import Canon.Lemmas.Links2.DouglasReutter.BoundaryPair
import Canon.Lemmas.Links2.DouglasReutter.Relative
import Canon.Published2.DouglasReutter.Representatives
import Canon.Published2.DouglasReutter.Weight

/-!
# The state sum of a complex with boundary

For an oriented 4-manifold with boundary Douglas and Reutter sum over the labels of the interior
simplices only, with those of the boundary held fixed.

## Main definitions

* `Published2.DouglasReutter.relativeStateSum`: the state sum with boundary.
-/

namespace Published2.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open _root_.DouglasReutter

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}

/-- The *state sum with boundary* `Z_C(K, o)` of a finite oriented complex `K` of dimension four
with ordered vertices, such as a combinatorial 4-manifold with boundary, for a spherical prefusion
2-category `C`: the labels on a subcomplex `L` that contains the boundary are held fixed, and `L` is
the boundary `∂K` in the source.

Let `Γ₀` be a state of `L`, and let `x κ` in `V⁺(Γ₀, κ)` and `y κ` in `V⁻(Γ₀, κ)` be vectors at the
tetrahedra `κ` of `L`.  The value is the sum, over the states `Γ` of `K` with chosen labels that
restrict to `Γ₀`, and over the choices of a vector of a basis of `V⁺(Γ, κ)` for every tetrahedron
`κ` of `K` outside `L`, of the product of the weights of the simplices of `K` outside `L`: the
factor `dim(C)⁻¹` for every vertex, `d(Γ(e))⁻¹` for every edge `e`, `dim(Γ(s))` for every triangle
`s`, and the 10j symbols of the 4-simplices on the given vectors and on those of the bases and their
dual vectors.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.85
Convention: the linear map from `k` to the sum, over the boundary states, of tensor products of associator state spaces is given by its values on vectors of the dual spaces, `x κ` or `y κ` at a boundary tetrahedron, whichever its 4-simplex takes; at most two 4-simplices lie on a tetrahedron. -/
noncomputable def relativeStateSum (ω : Representatives M V) (oK : K.realization.Orientation 4)
    (hK : IsBoundaryPair K L) (Γ₀ : State M L) (x : ∀ κ, Γ₀.AssocSpace true κ)
    (y : ∀ κ, Γ₀.AssocSpace false κ) : k :=
  ∑ᶠ Γ : {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀},
    ∑ᶠ c : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
        Fin (Module.finrank k (Γ.1.AssocSpace true κ.1)),
      ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces}, weight h S oK Γ.1
        (glue hK.le (Γ.2.2.symm ▸ x) fun κ => posBasis h Γ.1 κ.1 (c κ))
        (glue hK.le (Γ.2.2.symm ▸ y) fun κ => dualVector h S Γ.1 κ.1 (c κ)) s.1

end Published2.DouglasReutter
