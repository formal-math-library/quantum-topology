import Canon.Topology.Knot.Tangle.Category

namespace BraidGroup

/-- Adding a straight strand on the right sends the Artin generator `σ_i ∈ B_{n+1}` to the
generator `σ_i ∈ B_{n+2}` of the same index, for every `n` and every `i < n`. Ours.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.4, unnumbered.
Catalogue: qt-def-markov-moves. -/
theorem addStrand_sigma (n : ℕ) (i : Fin n) :
    addStrand n (sigma (n := n + 1) i) = sigma (n := n + 2) i.castSucc :=
  PresentedGroup.toGroup.of _

end BraidGroup
