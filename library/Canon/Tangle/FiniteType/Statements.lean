/-
Separation of string links by finite type invariants: statement.
-/
import Canon.Tangle.FiniteType

/-!
# Do finite type invariants distinguish string links?

An open conjecture on string links with a fixed positive number of strings in a box of height
`1`: two string links on which every finite type invariant takes the same value are isotopic with
fixed end points.  The invariants take values in arbitrary abelian groups and have arbitrary
finite order.
-/

namespace TangleB

/-- **Finite type invariants distinguish string links** (open conjecture).  Let `L` and `L'` be
string links on `m > 0` strings over the same points `p`, in the box of height `1`.  If every
Vassiliev invariant `v` of such string links, of any order and with values in any abelian group,
takes the same value on `L` and on `L'`, then `L` and `L'` are isotopic with fixed end points.

Catalogue: qt-thm-newst-149
First proved or stated (we believe): Vassiliev (1990), Cohomology of knot spaces (for knots); Habiro (2000), Claspers and finite type invariants of links (string-link version). -/
theorem fixedEndIsotopic_of_forall_isVassilievStringLinkInvariant
    {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ) (L L' : TangleB m 0)
    (hL : L.IsStringLink p) (hL' : L'.IsStringLink p) (hh : L.height = 1) (hh' : L'.height = 1)
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ) (v : TangleB m 0 → A),
      IsVassilievStringLinkInvariant p 1 d v → v L = v L') :
    L.FixedEndIsotopic L' := sorry

end TangleB
