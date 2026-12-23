/-
The modified trace on the projective weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.CGP.RenormalizedGraph

/-!
# The modified trace on projective weight modules

The quantum trace vanishes on the projective weight modules of the unrolled quantum group of `sl(2)`
at a root of unity.  The modified trace takes its place there.

## Main definition

* `Published2.UnrolledSl2.modifiedTrace r P`: the modified trace `t_P`, a linear form on the
  endomorphisms of the projective module `P`.
-/

namespace Published2.UnrolledSl2

open CategoryTheory QuantumGroup.UnrolledSl2

/-- The **modified trace** `t_P : End(P) → ℂ` on the projective weight modules `P` of the unrolled
quantum group of `sl(2)` at `q = e^{iπ/r}`.  It is the family `t` of linear forms that is a right
trace on the ideal of the projective modules, for the twist of the category, and for which `t(id)`
is the modified dimension `d(α)` for the module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`.

See more: bcgp-non-semisimple-tqft p.58 ; geer-patureau-virelizier-traces-ideals p.7
Convention: exactly one family has these properties, and the definition names it by choice; any `r ≥ 1`, where the source has `r ≥ 2`. -/
noncomputable def modifiedTrace (r : ℕ) [NeZero r] :
    ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ :=
  Classical.epsilon (CGP.IsModifiedTrace r)

end Published2.UnrolledSl2
