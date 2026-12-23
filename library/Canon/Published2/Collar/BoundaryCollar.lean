import Canon.Skein.CollarAction

/-!
# Collars of the boundary of a compact manifold, seen in the interior

The boundary `F` of a compact manifold `N` has a collar, an embedding of `F × [0, 1)` in `N` that
is the identity on `F × {0}`.  Often only the interior `M` of `N` is given, for instance an open
handlebody in space.  The part of the collar over the open interval is then an open embedding of
`F` times a line in `M`, whose outer parts fill `M` up to a compact set and run to the missing
boundary.

## Main definitions

* `Published2.Collar.IsBoundaryCollar oF o e`: the map `e : F × ℝ → M` is a collar of the missing
  boundary `F` of the oriented manifold `M`.
-/

open scoped Manifold ContDiff

namespace Published2.Collar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- A **collar of the boundary** of a compact oriented manifold with boundary `F`, of which only
the interior `M` is given: an orientation-preserving smooth open embedding `e : F × ℝ → M` whose
heights increase towards the missing boundary.  It is an end collar (`Skein.IsCollarOfEnd`) that
reaches the whole end of `M`: the points of `M` that are not above the height `0` of the collar
form a compact set.  Then the same holds for every height `t` in place of `0`, and the parts
`e (F × (t, ∞))` leave every compact subset of `M` as `t` grows.

See more: standard textbooks
Convention: the manifold is given without its boundary, so of the collar only the part over the open interval is left, written as the whole line `ℝ` with heights that increase towards the missing boundary; it is smooth, and `F × ℝ` is oriented by `F` first and the line last. -/
def IsBoundaryCollar (oF : Manifold.Orientation I F) (o : Manifold.Orientation I' M)
    (e : F × ℝ → M) : Prop :=
  Skein.IsCollarOfEnd oF o e ∧ IsCompact (e '' {p | 0 < p.2})ᶜ

end Published2.Collar
