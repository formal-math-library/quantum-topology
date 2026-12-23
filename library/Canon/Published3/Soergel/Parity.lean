import Canon.Soergel.Hochschild

/-!
# Parity complexes

A complex of graded bimodules over a polynomial ring is parity when its triply graded homology does
not mix even and odd homological degrees, as for the Rouquier complexes of positive torus links.

## Main definition

* `Published3.IsParityComplex M r`: the homology of `M` lies in the homological degrees of parity
  `r`.
-/

namespace Published3

open Soergel

/-- The complex `M` of graded bimodules is **parity**, with the parity `r`: its triply graded
homology is zero in every homological degree that is not congruent to `r` modulo two.

See more: gorsky-hogancamp-hilbert-schemes-y p.33
See more: gorsky-hogancamp-hilbert-schemes-y p.42
See more: hogancamp-mellit-torus-link-homology p.3
Convention: the parity is an argument, `0` for even and `1` for odd degrees; `M` is parity if one of the two holds. -/
def IsParityComplex {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n) (r : ZMod 2) : Prop :=
  ∀ a j b : ℤ, (b : ZMod 2) ≠ r → Subsingleton (HHH M a j b)

end Published3
