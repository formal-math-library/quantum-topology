/-
The supertrace form on the endomorphisms of a super vector space.
-/
import Canon.LieSuper.Supertrace

/-!
# The supertrace form

The supertrace of a composite is a bilinear form on the space `gl(V)` of endomorphisms of a super
vector space `V`.  It is even, supersymmetric and invariant for the supercommutator, and for a
finite-dimensional `V` it is non-degenerate.

## Main definitions

* `Published2.SuperLinear.supertraceForm part h`: the form `(f, g) ↦ str (f g)`.
-/

namespace Published2.SuperLinear

/-- The **supertrace form** on the endomorphisms of a super vector space with even part `part 0` and
odd part `part 1`: the form of `f` and `g` is the supertrace of the composite `f g`.

See more: cdm-vassiliev-book p.471
Convention: for every super vector space, where the source takes the one of dimension `1 + 1`; the supertrace is the trace of the even diagonal block minus that of the odd one, and it is zero on a module without a finite basis. -/
noncomputable def supertraceForm {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (part : ZMod 2 → Submodule R L) (h : IsCompl (part 0) (part 1)) :
    LinearMap.BilinForm R (Module.End R L) :=
  (LinearMap.mul R (Module.End R L)).compr₂ (LieSuper.supertrace part h)

end Published2.SuperLinear
