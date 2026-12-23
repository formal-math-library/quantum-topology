import Canon.Braid.PlaneConfiguration

/-!
# Braid monodromy

A set of `n` points of the plane that varies with a point of a space `X` moves along every path in
`X` and sweeps out a braid. For a continuous family this gives a homomorphism from the fundamental
group of `X` to the braid group.

## Main definitions

* `Published.Braid.IsMonodromyAlong`: a braid is the one swept out along a path.
* `Published.Braid.monodromy`: the braid monodromy of a continuous family.
-/

open MulOpposite

namespace Published.Braid

open _root_.Braid

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The braid `b` is the **monodromy along the path** `a` of the family `E` of point sets of the
plane, one for each point of `X`: it is the class of a loop of configurations of `n` points, based
at `{1, …, n}`, whose points at every time `t` are those of `E (a t)`.

See more: cjkls-quandle-cohomology-state p.26
Convention: the point sets lie in the whole plane and are given over any space; `{1, …, n}` is the base point of the configurations, so the path begins and ends over it. -/
def IsMonodromyAlong (E : X → Set ℂ) {x y : X} (a : Path x y) (b : ConfigBraidGroup n) : Prop :=
  ∃ γ : Path (planeBase n) (planeBase n), loopGraph γ = {p | p.1 ∈ E (a p.2)} ∧
    b = op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))

/-- The **braid monodromy** of a continuous family `E` of `n`-point subsets of the plane over the
space `X`, based at a point `x` with `E x = {1, …, n}`: the homomorphism to the braid group that
sends the class of a loop `a` at `x` to the class of the loop `t ↦ E (a t)` of configurations.

See more: cjkls-quandle-cohomology-state p.26
Convention: products of loops are concatenations, the left factor first, in both groups. -/
noncomputable def monodromy (E : C(X, UnorderedConfigurationSpace (Fin n) ℂ)) {x : X} (hx : E x = planeBase n) :
    (FundamentalGroup X x)ᵐᵒᵖ →* ConfigBraidGroup n :=
  MonoidHom.op (FundamentalGroup.mapOfEq E hx)

end Published.Braid
