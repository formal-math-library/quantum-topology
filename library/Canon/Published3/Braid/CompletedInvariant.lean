/-
The universal invariant of braids over a power series ring.
-/
import Canon.Braid.Perm
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Links3.Braid.CompletedLegs
import Canon.Published3.Braid.Word

/-!
# The universal invariant of braids over a power series ring

Let `A` be a topological Hopf algebra over the power series in `h`, such as a quantized enveloping
algebra, with a universal R-matrix `R`. The crossings of a braid diagram put the legs of `R` and of
its inverse on the strands. Their products along the strands form an element of the completed tensor
power of `A` with one factor for each strand, and this element depends only on the braid.

## Main definition

* `Published3.universalBraidInvariant hR w`: the universal invariant of the braid drawn by the word
  `w`.
-/

noncomputable section

namespace Published3

open PowerSeries
open _root_.Braid (BraidGroup)

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}
  {Δ : A →ₐ[k⟦X⟧] Hadic.completedTensor k A A} {R : Hadic.completedTensor k A A}

/-- The algebra map from `A ⊗̂ A` to a completed tensor power that puts the first factor in the
place `i` and the second one in the place `i + 1`. -/
def adjacentLegs (i : Fin (n - 1)) :
    Hadic.completedTensor k A A →ₐ[k⟦X⟧] Hadic.completedPower k A n :=
  completedLegs (i := ⟨i, by omega⟩) (j := ⟨i + 1, by omega⟩) (by simp [Fin.ext_iff])

/-- The beads of a crossing of a braid whose strands are directed downwards. Let `R = ∑ α ⊗ β` be
the universal R-matrix and `R⁻¹ = ∑ α' ⊗ β'`. At the positive crossing `(i, true)` the strand that
comes from the place `i` gets the bead `α` and the strand that comes from the place `i + 1` gets
`β`. At the negative crossing `(i, false)` the strand from `i` gets `β'` and the strand from `i + 1`
gets `α'`. -/
def completedCrossingBeads (hR : Hadic.IsUniversalRMatrix k Δ R) :
    Fin (n - 1) × Bool → Hadic.completedPower k A n
  | (i, true) => adjacentLegs i R
  | (i, false) => adjacentLegs i (Hadic.completedTensorComm k A A ↑hR.isUnit.unit⁻¹)

/-- The **universal invariant of a braid** for the universal R-matrix `R` of a topological Hopf
algebra `A` with coproduct `Δ`. The braid is drawn downwards from the first letter of its word, with
strands directed downwards. The beads of the crossings are multiplied along every strand against its
direction, so that the lowest bead is the first factor of the product. The product for the strand
that starts at the place `i` is in the factor `i` of the completed tensor power.

See more: habiro-bottom-tangles p.43
See more: standard notion (Habiro, Bottom tangles and universal invariants, arXiv:math/0505219, Section 7.3)
Convention: the components are numbered by their upper ends. A standard treatment has a ribbon Hopf algebra and all tangles; a braid has no maxima and minima, so its invariant depends on the universal R-matrix alone, and the antipode and the ribbon element are not part of the data. -/
def universalBraidInvariant (hR : Hadic.IsUniversalRMatrix k Δ R) :
    Braid.Word n → Hadic.completedPower k A n
  | [] => 1
  | a :: w =>
    permuteLegs (BraidGroup.adjSwap n a.1) (universalBraidInvariant hR w) *
      completedCrossingBeads hR a

end Published3

end
