import Canon.Topology.Knot.Braid
import Canon.Topology.Knot.Braid.Group
import Canon.Topology.Knot.Braid.Permutation
import Canon.Topology.Knot.StringLink.Monoid.Core
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Perm.List

noncomputable section

open Set unitInterval Manifold

namespace BraidGroup

variable {n : ℕ}

/-- The pure braid group `P_n`: the kernel of the permutation epimorphism `B_n → S_n`, the braids
whose strands end where they start.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, §1.7.4, unnumbered.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
§1, unnumbered, prose.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.2.5.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §3.7, unnumbered (p. 435).
See more: Rowell–Wang, Mathematics of topological quantum computing, §2.1, unnumbered, p. 6.
See more: Bar-Natan, On the Vassiliev knot invariants, §4.2, unnumbered.
Catalogue: qt-con-pure-braid-group. -/
def pureBraidGroup (n : ℕ) : Subgroup (BraidGroup n) := (toPerm n).ker

/-- The generator `A_ij ∈ P_n` (`i < j`, 0-indexed): strands `i` and `j` wind once around each
other, the others straight (`pureGenerator j i`): the word `w σ_i² w⁻¹` with
`w = σ_{j-1} σ_{j-2} ⋯ σ_{i+1}`, which is `a_{ji}²`, the square of the band generator of
Birman–Ko–Lee ("… groups"), (4), p. 3.

Difference from the source's figure (not proved here). The source prints
no word. Exercise 15(b), p. 38, asks to show that these elements generate `P_n`, and shows them
in a figure. In the figure the two strands pass behind the strands between them, and their twist
is two crossings of the sign opposite to the book's picture of `σ_i` (p. 30). The library's word,
drawn in the same picture, passes in front, with the twist `σ_i²`: the figure draws the mirror
image of the library's word, in general a different element of `P_n`. What this declaration
takes from the book is the statement of the exercise, that the family generates `P_n`; it holds
for either family, since `σ_k ↦ σ_k⁻¹` is an automorphism of the braid group that preserves
`P_n`. (In the library's own picture, which differs from the sources' by a rotation exchanging
front and back, the library's word passes behind the strands between them.)
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev knot invariants, Exercise 15(b).
Catalogue: qt-con-standard-generators-of-the-pure-braid-group-a-ij. -/
def pureBraidGenerator (i j : Fin n) (h : i < j) : pureBraidGroup n :=
  ⟨pureGenerator j ⟨i, h⟩, by
    have hsq : ∀ k : ℕ, toPerm n (sigmaOfNat k) ^ 2 = 1 := fun k => by
      unfold sigmaOfNat
      split_ifs with hk
      · have hσ : toPerm n (sigma ⟨k, hk⟩) =
            Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, by omega⟩ := PresentedGroup.toGroup.of _
        rw [hσ, sq, Equiv.swap_mul_self]
      · rw [map_one, one_pow]
    rw [pureBraidGroup, MonoidHom.mem_ker, pureGenerator]
    simp only [map_mul, map_inv, map_pow, hsq, mul_one, mul_inv_cancel]⟩

end BraidGroup

/-- The pure braid group `P_n(X) = π₁(F_n(X), x)` of a space `X` (a surface `Σ`) with `n`
strings: the fundamental group of the ordered configuration space `F_n(X)` of `n` distinct
labelled points of `X`, at the configuration `x`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, Problem 3.28, p. 444.
Catalogue: qt-not-pure-braid-group-of-a-surface. -/
abbrev SurfacePureBraidGroup (X : Type*) [TopologicalSpace X] (n : ℕ)
    (x : {f : Fin n → X // Function.Injective f}) : Type _ :=
  FundamentalGroup {f : Fin n → X // Function.Injective f} x

namespace Equiv.Perm

/-- The one-line notation `(π(1), …, π(n))` of a permutation `π ∈ S_n`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 25, prose.
Catalogue: qt-not-one-line-notation-and-cycle-notation-for-permutations. -/
def oneLine {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Fin n) := List.ofFn π

/-- The permutation written in cycle notation as the product `π₁ ⋯ π_k` of the cycles in `cs`:
the cycle `(c₁, …, c_m)` sends `c₁ ↦ c₂ ↦ ⋯ ↦ c_m ↦ c₁` (`List.formPerm`), and the product is
composed right to left. The descending cycle `(5, 4, 3, 1)` is the image of `a₅₄ a₄₃ a₃₁`.
See more: Birman–Ko–Lee, A new approach to the word and conjugacy problems in the braid groups,
p. 25, prose.
Catalogue: qt-not-one-line-notation-and-cycle-notation-for-permutations. -/
def ofCycles {α : Type*} [DecidableEq α] (cs : List (List α)) : Equiv.Perm α :=
  (cs.map List.formPerm).prod

end Equiv.Perm
