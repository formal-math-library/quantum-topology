/-
Milnor's invariants of string links are of finite type: statement.
-/
import Canon.Tangle.MilnorInvariant
import Canon.Tangle.FiniteType

/-!
# Milnor's invariants of string links are of finite type

* `TangleB.isVassilievStringLinkInvariant_milnorInvariant`: Milnor's invariants of length `k + 1`
  are well defined and are Vassiliev invariants of order at most `k`.
-/

namespace TangleB

/-- **Milnor invariants of string links are of finite type** (Bar-Natan, Lin).  Let `m ≥ 1`,
`k ≥ 1`, let `i₁, …, i_k, j` be strings and `p` the end points.  For every string link over `p`
the zero-framed longitude of the `j`-th string has a word modulo every term of the lower central
series, and the coefficient `μ(i₁ ⋯ i_k j)` of the Magnus expansion is one integer, the same for
every such word and every term deep enough.  As a function of the string link it is invariant
under isotopy fixing the end points and is a Vassiliev invariant of order at most `k`: its
extension to singular string links vanishes on those with more than `k` double points.

Catalogue: qt-thm-w-milnor-invariants-of-string-links-are-of-finite
Convention: string links lie in boxes `[0, 1] × [-1, 1] × [0, h]` with end points on a line, any `p` and any height; the invariant is a function on all tangles of intervals, of which only the values on string links over `p` matter.
First proved or stated (we believe): Bar-Natan (1995), Vassiliev homotopy string link invariants; Lin (1997), Power series expansions and invariants of links. -/
theorem isVassilievStringLinkInvariant_milnorInvariant {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (p : Fin m → ℝ) (i : Fin k → Fin m) (j : Fin m) :
    (∀ (T : TangleB m 0) (hT : T.IsStringLink p),
      (∀ q, ∃ w, hT.IsZeroFramedLongitudeWord q j w) ∧
        ∃! μ : ℤ, hT.IsMilnorInvariant (List.ofFn i) j μ) ∧
    ∃ v : TangleB m 0 → ℤ,
      (∀ (T : TangleB m 0) (hT : T.IsStringLink p),
        hT.IsMilnorInvariant (List.ofFn i) j (v T)) ∧
      ∀ h : ℝ, IsVassilievStringLinkInvariant p h k v :=
  sorry

end TangleB
