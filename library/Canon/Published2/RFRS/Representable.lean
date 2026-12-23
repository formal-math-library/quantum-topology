import Canon.Published2.Novikov
import Canon.Published2.RFRS.Rich
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Representable elements of a division ring around a group ring

Let `D` be a division ring around the group ring of a group `G` with an RFRS filtration `F`.  An
element of `D` need not be a limit of elements of the group ring for a given real character of `G`,
but for many characters of the later terms of the filtration it is a sum of translates of such
limits.

## Main definitions

* `Published2.RFRS.RepresentableOver f H φ x`: the element `x` is a sum of translates by elements of
  `H` of elements of the Novikov completion at the character `φ` of a subgroup.
* `Published2.RFRS.RepresentableAt f hF n x`: it is so for a rich set of characters of `F n`.
* `Published2.RFRS.Representable f hF x`: it is so at some level `n`.

## See more

* D. Kielak, *Residually finite rationally solvable groups and virtual fibring*, J. Amer. Math. Soc.
  33 (2020).
-/

namespace Published2.RFRS

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]

attribute [local instance] characterTopology

/-- Let `f` be a homomorphism from the group ring `K[G]` to a division ring `D`, and `φ` a real
character of a subgroup `H'` of the subgroup `H` of `G`.  An element of `D` is representable over
`H` at `φ` if it is a finite sum of products `g * y` of elements `g` of `H` and elements `y` of the
Novikov completion of `K[H']` at `φ`. -/
def RepresentableOver (f : MonoidAlgebra K G →+* D) (H : Subgroup G) {H' : Subgroup G}
    (φ : H' →* Multiplicative ℝ) (x : D) : Prop :=
  x ∈ AddSubgroup.closure {a | ∃ g ∈ H, ∃ y,
    IsNovikov (f.comp (MonoidAlgebra.mapDomainRingHom K H'.subtype)) φ y ∧
      a = f (.single g 1) * y}

variable (f : MonoidAlgebra K G →+* D) {F : ℕ → Subgroup G} (hF : ∀ i, F (i + 1) ≤ F i)

/-- An element `x` of `D` is **representable at level `n`** of the descending chain of subgroups
`F 0 ⊇ F 1 ⊇ ⋯`: there are open sets `U m` of real characters of the terms `F m` with `n ≤ m`, each
restricting into the next one, such that `U n` is rich and `x` is representable over `F 0` at all
characters in these sets.

See more: D. Kielak, Residually finite rationally solvable groups and virtual fibring (2020) -/
def RepresentableAt (n : ℕ) (x : D) : Prop :=
  ∃ U : ∀ m, Set (F m →* Multiplicative ℝ), IsRich hF n (U n) ∧
    ∀ m ≥ n, IsOpen (U m) ∧ ∀ φ ∈ U m,
      φ.comp (Subgroup.inclusion (hF m)) ∈ U (m + 1) ∧ RepresentableOver f (F 0) φ x

/-- An element `x` of `D` is **representable** along the descending chain of subgroups
`F 0 ⊇ F 1 ⊇ ⋯` if it is so at some level.

See more: D. Kielak, Residually finite rationally solvable groups and virtual fibring (2020) -/
def Representable (x : D) : Prop :=
  ∃ n, RepresentableAt f hF n x

end Published2.RFRS
