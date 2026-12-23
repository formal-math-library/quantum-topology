/-
The type of a surface of finite type is determined by its topology.
-/
import Canon.Surface.Basic.Witnesses.Invariants
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TypeGenus

/-!
# The type `(g, n, p)` of a surface is well defined

A topological space has at most one type in the sense of `Surface.IsOfType`.  The numbers of
boundary circles and of punctures are invariants by `IsOfType.boundaryCount_eq` and
`IsOfType.punctureCount_eq`, and the genus is one by `Surface.IsOfType.genus_unique`: the closed
surface is recovered from the surface with boundary circles and punctures, and the standard
closed surfaces of different genus are not homeomorphic.

## Main statements

* `Surface.IsOfType.genus_eq_of_isOfType`: the genus is determined by the space, whatever the
  numbers of boundary circles and punctures.
* `Surface.IsOfType.type_unique`: the triple `(g, n, p)` is determined by the space.
* `Surface.isOfType_iff_of_isOfType`: a space of type `(g, n, p)` has type `(g', n', p')` only
  for `(g', n', p') = (g, n, p)`.

Conversely the type determines the space (`Surface.nonempty_homeomorph_of_isOfType`, by the disc
theorem), so the triple is a complete invariant:

* `Surface.IsOfType.nonempty_homeomorph_iff`: two surfaces of finite type are homeomorphic
  exactly when they have the same genus, the same number of boundary circles and the same number
  of punctures.
-/

open Topology Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] {g n p g' n' p' : ℕ}

/-- **The genus of a surface is well defined.**  A space that is a surface of genus `g` with `n`
boundary circles and `p` punctures and also one of genus `g'` with `n'` boundary circles and `p'`
punctures has `g = g'`. -/
theorem IsOfType.genus_eq_of_isOfType (h : IsOfType S g n p) (h' : IsOfType S g' n' p') :
    g = g' :=
  h.genus_unique h'

/-- **The type of a surface is well defined.**  A topological space is a surface of genus `g`
with `n` boundary circles and `p` punctures for at most one triple `(g, n, p)`. -/
theorem IsOfType.type_unique (h : IsOfType S g n p) (h' : IsOfType S g' n' p') :
    g = g' ∧ n = n' ∧ p = p' :=
  ⟨h.genus_eq_of_isOfType h', h.boundaryCount_eq h', h.punctureCount_eq h'⟩

/-- A space of type `(g, n, p)` has type `(g', n', p')` exactly when the two triples agree. -/
theorem isOfType_iff_of_isOfType (h : IsOfType S g n p) :
    IsOfType S g' n' p' ↔ g' = g ∧ n' = n ∧ p' = p := by
  constructor
  · intro h'
    exact h'.type_unique h
  · rintro ⟨rfl, rfl, rfl⟩
    exact h

/-- **Classification of the surfaces of finite type.**  Two spaces with types `(g, n, p)` and
`(g', n', p')` are homeomorphic exactly when `g = g'`, `n = n'` and `p = p'`. -/
theorem IsOfType.nonempty_homeomorph_iff {S' : Type*} [TopologicalSpace S']
    (h : IsOfType S g n p) (h' : IsOfType S' g' n' p') :
    Nonempty (S ≃ₜ S') ↔ g = g' ∧ n = n' ∧ p = p' := by
  constructor
  · rintro ⟨e⟩
    exact (h.of_homeomorph e).type_unique h'
  · rintro ⟨rfl, rfl, rfl⟩
    exact nonempty_homeomorph_of_isOfType h h'

end Surface
