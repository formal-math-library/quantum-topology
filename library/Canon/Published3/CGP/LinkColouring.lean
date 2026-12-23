/-
The renormalised invariant of a ribbon graph together with a framed link whose components are
coloured by formal linear combinations of modules.
-/
import Canon.CGP.RenormalizedGraph

/-!
# Links coloured by formal linear combinations of modules

Let `r ≥ 2` and `q = e^{iπ/r}`.  In the surgery formula of Costantino, Geer and Patureau-Mirand the
components of the surgery link are coloured by Kirby colours, which are formal linear combinations
of weight modules of the unrolled quantum group of `sl(2)`.  A link so coloured stands for the
linear combination of the links obtained by choosing one module for every component, and the
renormalised invariant `F'` is extended to such combinations by linearity.

## Main definitions

* `Published3.IsLinkColouredValue r Λ κ c x`: `x` is the value of `F'` on the ribbon graph `Λ` with
  the components `κ i` of a link in it coloured by the combinations `c i`.
-/

namespace Published3

open QuantumGroup UnrolledSl2

/-- The number `x` is the value `F'(L ∪ T)` of the renormalised invariant of a ribbon graph `T` and
a framed link `L` disjoint from it, when the components of `L` are coloured by **formal linear
combinations** `c i` of weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`,
`r ≥ 2`:

`x = ∑_V (∏_i c_i(V_i)) F'(L_V ∪ T)`,

the sum over the families `V` of modules `V i` that occur in `c i`, where `L_V` is the link with its
`i`-th component coloured by `V i`.  The graph `L ∪ T` is the closed ribbon diagram `Λ` of the cube,
and the components of `L` are its ribbons `κ i`.  When every `c i` is a Kirby colour, this is the
number `F'(L ∪ T)` of the surgery formula, `CGP.IsKirbyColouredValue`.

See more: costantino-geer-patureau-surgery-non-semisimple p.9
See more: bcgp-non-semisimple-tqft p.8
Convention: a relation, as `CGP.IsRenormalizedValue`: there is no value for `r < 2`, nor if one of the coloured graphs of the sum has none; the colours that the ribbons `κ i` have in `Λ` play no role; the sources expand Kirby colours and one more combination, here any finite combinations are allowed. -/
def IsLinkColouredValue (r : ℕ) [NeZero r] {n : ℕ}
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons) (c : Fin n → WeightModuleB r →₀ ℂ) (x : ℂ) : Prop :=
  2 ≤ r ∧ ∃ v : (Fin n → WeightModuleB r) → ℂ,
    (∀ V ∈ Fintype.piFinset fun i => (c i).support,
      ∃ Λ' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
          RibbonGraphB.Boundary (WeightModuleB r)) RibbonGraphB.Boundary.empty,
        Λ.IsRecolouring κ V Λ' ∧ CGP.IsRenormalizedValue r Λ' (v V)) ∧
      x = ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) * v V

end Published3
