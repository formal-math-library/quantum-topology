/-
Brunnian braids.
-/
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Brunnian braids

A pure braid is a loop of ordered configurations of points, up to homotopy.  It is Brunnian if it
becomes trivial when any one of its strands is pulled out.

## Main definitions

* `Published2.PureBraid.pullOut i`: forgetting the point with the label `i`.
* `Published2.PureBraid.brunnian x`: the group of the Brunnian braids at the configuration `x`.
-/

noncomputable section

namespace Published2.PureBraid

variable {ι X : Type*} [TopologicalSpace X]

/-- Forgetting the point with the label `i` of an ordered configuration. -/
def pullOut (i : ι) :
    C(TopCat.configurationSpace ι X, TopCat.configurationSpace {j // j ≠ i} X) where
  toFun w := ⟨fun j => w.1 j, w.2.comp Subtype.val_injective⟩
  continuous_toFun := continuous_induced_rng.2
    (continuous_pi fun j => (continuous_apply (j : ι)).comp continuous_induced_dom)

/-- The group of **Brunnian braids**.  A pure braid with one strand for each label in `ι`, in a
space `X` and starting at the configuration `x`, is an element of the fundamental group of the space
of ordered configurations at `x`.  It is Brunnian if on pulling out any strand it becomes the
trivial braid on the others: the group is the intersection of the kernels of the homomorphisms which
forget one point.

See more: birman-brendle-braids-survey p.9
Convention: the strands move in any space `X`, from any configuration; the braids of the source are the case of `n + 1` points of the plane. -/
def brunnian (x : TopCat.configurationSpace ι X) :
    Subgroup (FundamentalGroup (TopCat.configurationSpace ι X) x) :=
  ⨅ i, (FundamentalGroup.map (pullOut i) x).ker

end Published2.PureBraid
