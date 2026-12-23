/-
The splitting of an Artin group at an infinite bond.
-/
import Canon.Published3.Coxeter.CosetComplex
import Mathlib.Data.Fin.VecNotation

/-!
# The splitting of an Artin group at an infinite bond

Let `s` and `t` be indices of a Coxeter matrix whose entry is infinite.  No defining relation of the
Artin group `A` contains both `σ s` and `σ t`, so that `A` is the amalgamated product of the
standard parabolic subgroup of all indices but `t` and that of all indices but `s`, over the
standard parabolic subgroup of all indices but `s` and `t`.

## Main definitions

* `Published3.Coxeter.splitFactor M s t`: the two factors.
-/

namespace Published3.Coxeter

variable {B : Type*} (M : CoxeterMatrix B)

/-- The two **factors of the splitting** of the Artin group of `M` at the indices `s` and `t`: the
standard parabolic subgroup of all indices other than `t`, and that of all indices other than `s`.

Original citation: van der Lek, The homotopy type of complex hyperplane complements.
See more: standard notion (Charney, Martin and Morris-Wright, Acylindrical hyperbolicity for Artin groups with
a visual splitting, arXiv:2404.11393, Definition 2.4 and the paragraph after it (after van der Lek,
1983))
Convention: the two subgroups are defined for every pair of indices; the Artin group is their amalgamated product when the bond of `s` and `t` is infinite, which is the entry `0` of `M`. -/
def splitFactor (s t : B) : Fin 2 → Subgroup M.BraidGroup :=
  ![artinParabolicSubgroup M {t}ᶜ, artinParabolicSubgroup M {s}ᶜ]

end Published3.Coxeter
