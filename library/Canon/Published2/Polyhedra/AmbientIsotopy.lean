import Canon.StatementNotions.PLHomeo

/-!
# Piecewise-linear ambient isotopy

## Main definitions

* `Published2.Polyhedra.AmbientIsotopicIn B P Q`: a piecewise-linear isotopy of the whole space that
  moves only points of `B` carries the subset `P` to the subset `Q`.
-/

namespace Published2.Polyhedra

/-- Two subsets `P` and `Q` of a real normed space `E`, such as three-space, are *ambient isotopic
with support in `B`* if a piecewise-linear ambient isotopy that leaves every point outside the
subset `B` fixed carries `P` to `Q`.  The isotopy is a piecewise-linear homeomorphism `H` of the
cylinder `[0, 1] × E` that keeps every level and is the identity on the level `0`; on the level `1`
it maps `P` onto `Q`.

See more: standard textbooks
Convention: as in Rourke and Sanderson, Introduction to Piecewise-Linear Topology, Chapter 3; the support of the isotopy lies in `B` if all points outside `B` are fixed, and `B` need not be closed. -/
def AmbientIsotopicIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B P Q : Set E) : Prop :=
  ∃ H : PLBlob.PLHomeo (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E)) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ),
    (∀ p, (H p).1.1 = p.1.1) ∧ (∀ p, p.1.1 = 0 ∨ p.1.2 ∉ B → H p = p) ∧
      ∀ p, p.1.1 = 1 → (p.1.2 ∈ P ↔ (H p).1.2 ∈ Q)

end Published2.Polyhedra
