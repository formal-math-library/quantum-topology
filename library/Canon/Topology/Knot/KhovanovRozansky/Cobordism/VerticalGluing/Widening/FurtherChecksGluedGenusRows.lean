import Canon.Topology.Knot.KhovanovRozansky.Cobordism.Category

open OneCobordism

namespace TwoCobordism

/-- Wherever `S` and `T` have a vertical gluing, twice the glued genus of a glued component is `2 -
b - χ`: the division by `2` is exact and the cut-off at `0` is not reached. -/
theorem two_mul_gluedGenus_of_isVerticalGluing {M N : OrientedZeroManifold}
    {c c' c'' : OneCobordism M N} (S : TwoCobordism c c') (T : TwoCobordism c' c'')
    {U : TwoCobordism c c''} (hU : S.IsVerticalGluing T U) (K : GluedComp S T) :
    2 * (gluedGenus S T K : ℤ) =
      2 - (Nat.card {b // glueBoundary S T b = K} : ℤ) - gluedEuler S T K := by
  obtain ⟨g, hg⟩ := (exists_isVerticalGluing_iff S T).1 ⟨U, hU⟩ K
  have hG : gluedGenus S T K = g := by
    unfold gluedGenus
    rw [hg]
    omega
  rw [hG, hg]
  omega

/-- The same for every pair of normal forms: a vertical gluing always exists. -/
theorem two_mul_gluedGenus {M N : OrientedZeroManifold}
    {c c' c'' : OneCobordism M N} (S : TwoCobordism c c') (T : TwoCobordism c' c'')
    (K : GluedComp S T) :
    2 * (gluedGenus S T K : ℤ) =
      2 - (Nat.card {b // glueBoundary S T b = K} : ℤ) - gluedEuler S T K := by
  obtain ⟨U, hU⟩ := exists_isVerticalGluing S T
  exact two_mul_gluedGenus_of_isVerticalGluing S T hU K

/-- The Euler number of a glued component is `2 - 2 g - b` with `g` its glued genus. -/
theorem gluedEuler_eq_two_sub {M N : OrientedZeroManifold}
    {c c' c'' : OneCobordism M N} (S : TwoCobordism c c') (T : TwoCobordism c' c'')
    (K : GluedComp S T) :
    gluedEuler S T K =
      2 - 2 * (gluedGenus S T K : ℤ) - (Nat.card {b // glueBoundary S T b = K} : ℤ) := by
  have h := two_mul_gluedGenus S T K
  omega

end TwoCobordism
