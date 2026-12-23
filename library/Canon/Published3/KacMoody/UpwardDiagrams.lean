/-
Diagrams of upward strands in the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.DividedPower.Idempotent

/-!
# Diagrams of upward strands

Dots and crossings of upward strands satisfy the relations of the quiver Hecke algebras, so a
diagram of such an algebra becomes a 2-morphism of the Khovanov–Lauda 2-category when its strands
are oriented upward.

## Main definitions

* `Published3.upwardHoms`: the combinations of diagrams of upward strands with dots and crossings.
-/

universe u v w

namespace Published3

open CategoryTheory KacMoody PresentedBicategory

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The 2-morphisms from `E_x 1_λ` to `E_y 1_λ` given by **diagrams of upward strands**, for two
sequences `x` and `y` of colours: the `k`-linear combinations of the vertical composites of dots and
crossings that lead from `x` to `y`.  They are the action of the quiver Hecke algebra on upward
strands.

See more: khovanov-lauda-iii p.29
See more: khovanov-lauda-iii p.30
See more: khovanov-lauda-iii p.58
Convention: these are the images of the elements `d ⊗ 1` under the map (3.28), which places no bubbles beside the diagram `d`; `U` is taken for any matrix `Q` and compatible bubble parameters. -/
def upwardHoms (x y : List I) (lam mu : X)
    (hx : lam + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu)
    (hy : lam + QuantumGroup.Udot.wtDiv α (y.map fun i => (1, i, 1)) = mu) :
    Submodule k (U.word k α h Q c (x.map fun i => (1, i, 1)) lam mu hx ⟶
      U.word k α h Q c (y.map fun i => (1, i, 1)) lam mu hy) :=
  Submodule.span k {η | ∃ d ∈ Submonoid.closure
    ({d | ∃ u i v, d = gen k α lam u (Gen.dot i) v} ∪
      {d | ∃ u i j v, d = gen k α lam u (Gen.cross i j) v}), ∃ hd, η = cell _ _ d hd}

end Published3
