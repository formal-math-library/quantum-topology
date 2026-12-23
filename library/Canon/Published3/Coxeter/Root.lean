/-
The roots of a Coxeter group.
-/
import Canon.Coxeter.TitsCone

/-!
# The roots of a Coxeter group

The Coxeter group `W` of a Coxeter matrix acts on the real vector space `V` with basis `(e_s)` by
the canonical representation (`CoxeterMatrix.titsRepresentation`).  The basis vectors are the
simple roots, and the roots are all the vectors that the group carries them to.

## Main definitions

* `Published3.Coxeter.root M w s`: the root `w e_s`.
* `Published3.Coxeter.rootSystem M`: the set of the roots.
-/

namespace Published3.Coxeter

variable {B : Type*} [Finite B] (M : CoxeterMatrix B)

open Classical in
/-- The **root** `w e_s` of the Coxeter group of `M`: the image of the simple root `e_s` under the
group element `w`, which acts on `V = ⊕_s ℝ e_s` by the canonical representation.  The root is
written by its coordinates in the basis `(e_s)`.

See more: paris-braid-groups-artin p.16
See more: paris-braid-groups-artin p.15 -/
noncomputable def root (w : M.Group) (s : B) : B → ℝ := M.titsRepresentation w (Pi.single s 1)

/-- The **root system** of the Coxeter group of `M`: the set of all the roots `w e_s`, the union of
the orbits of the simple roots.

See more: paris-braid-groups-artin p.16 -/
def rootSystem : Set (B → ℝ) := {f | ∃ w s, root M w s = f}

end Published3.Coxeter
