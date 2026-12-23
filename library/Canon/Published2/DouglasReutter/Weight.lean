import Canon.DouglasReutter.TenJ
import Canon.Lemmas.Links2.DouglasReutter.OrdSimplex
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The weight of a simplex in the state sum of Douglas and Reutter

## Main definitions

* `Published2.DouglasReutter.weight`: the factor of a vertex, edge, triangle, tetrahedron or
  4-simplex in the summand of a complete state.
-/

namespace Published2.DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open _root_.DouglasReutter

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The *weight* of a simplex in the state sum of Douglas and Reutter, for a spherical prefusion
2-category `C`, on a complex with ordered vertices and oriented 4-simplices.  Let `Γ` be a state,
and let a vector `x κ` of `V⁺(Γ, κ)` and a vector `y κ` of `V⁻(Γ, κ)` be given at every tetrahedron
`κ`: a vector of a basis and its dual one, when `Γ` and the choice of this vector are a complete
state.  The weight is

* `dim(C)⁻¹` for a vertex;
* `d(Γ(e))⁻¹` for an edge `e`, with `d(X) = dim(X) dim(End X) n(X)` for a simple object `X`;
* `dim(Γ(s))` for a triangle `s`;
* `1` for a tetrahedron;
* the 10j symbol `z(Γ, μ)` for a 4-simplex `μ`, on the vectors of its faces: it takes `x κ` at the
  faces `κ` on which `μ` induces the orientation of the order of the vertices and `y κ` at the
  others.

The summand of the state sum is the product of the weights of all simplices.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.67
See more: douglas-reutter-fusion-2-categories-4-manifolds p.68
See more: douglas-reutter-fusion-2-categories-4-manifolds p.65
Convention: the factors of the sources are gathered in one function of the simplices, with the factor `1` for a tetrahedron; sphericality is not assumed (back trace). -/
noncomputable def weight (oK : K.realization.Orientation 4) (Γ : State M K)
    (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ) : OrdSimplex K → k
  | .vertex _ => (Bicategory.dim B k)⁻¹
  | .edge e => (h.simpleDim S ⟨Γ.obj e, Γ.isSimple_obj e⟩)⁻¹
  | .triangle s => h.dim S (Γ.hom s)
  | .tetrahedron _ => 1
  | .fourSimplex μ =>
    if oK.toFun (fun i => Finsupp.single (μ.toFun i) 1) = 1 then
      Γ.tenJOfSign h S μ true (x μ.face0) (y μ.face1) (x μ.face2) (y μ.face3) (x μ.face4)
    else
      Γ.tenJOfSign h S μ false (y μ.face0) (x μ.face1) (y μ.face2) (x μ.face3) (y μ.face4)

end Published2.DouglasReutter
