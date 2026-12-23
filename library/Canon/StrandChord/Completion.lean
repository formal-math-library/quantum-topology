/-
Operations on the completed algebra of chord diagrams on strands.
-/
import Mathlib.Logic.Equiv.Fin.Rotate
import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.StrandChord.Cabling

/-!
# Operations on the completed algebra of chord diagrams on strands

The cabling maps extend to the completed algebras of chord diagrams term by term; among them
are the deletion of a strand, the doubling of a strand, the permutations of the strands and the
insertion of a strand without end points.  The exponential of half a chord is the element `R`
of the theory of associators.
-/

namespace StrandChord

namespace CompletedChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The cabling map `ChordAlgebra.pull R f` extended to the completed algebras: it acts on each
term of a formal sum. -/
noncomputable def pull [Fintype κ] (f : κ → Option ι) :
    CompletedChordAlgebra R ι →ₐ[R] CompletedChordAlgebra R κ :=
  GradedCompletion.map (ChordAlgebra.pull R f) (ChordAlgebra.pull_mem_degreePart R f)

/-- The operation `ε_i` that deletes the strand `i`: a diagram with an end point on the strand
`i` goes to `0`, and from any other diagram the strand `i` is removed, the strands keeping their
order.  The strands are numbered from `0`.

See more: cdm-vassiliev-book p.310
Convention: the strands are numbered from 0, so `delete R i` is the source's `ε` with index `i + 1`; the strands that remain keep their order; the coefficients form any commutative ring. -/
noncomputable def delete {n : ℕ} (i : Fin (n+1)) :
    CompletedChordAlgebra R (Fin (n+1)) →ₐ[R] CompletedChordAlgebra R (Fin n) :=
  pull R (fun a => some (i.succAbove a))

/-- The operation `Δ_i` that doubles the strand `i`: the strand `i` is replaced by the two
strands `i` and `i + 1`, the later strands move up by one, and a diagram goes to the sum of all
the diagrams got by lifting each of its end points on the strand `i` to one of the two new
strands.  The strands are numbered from `0`.

See more: cdm-vassiliev-book p.310
Convention: the strands are numbered from 0, so `double R i` is the source's `Δ` with index `i + 1`; the copies of the strand `i` are the strands `i` and `i + 1`, and the later strands move up by one; the coefficients form any commutative ring. -/
noncomputable def double {n : ℕ} (i : Fin n) :
    CompletedChordAlgebra R (Fin n) →ₐ[R] CompletedChordAlgebra R (Fin (n+1)) :=
  pull R (fun a => some (i.predAbove a))

/-- The action of a permutation `σ` of the strands: the strand `a` of a diagram is moved to the
place `σ a`.  For three strands numbered `1, 2, 3` the image of `D` under the permutation
`1 ↦ i`, `2 ↦ j`, `3 ↦ k` is written `D^{ijk}`.

See more: cdm-vassiliev-book p.310
Convention: the strand `a` goes to the place `σ a`; with the strands numbered 0, 1, 2 the source's `D^{ijk}` is `permute R σ D` for the `σ` sending 0, 1, 2 to `i - 1`, `j - 1`, `k - 1`; any finite set of strands and any commutative ring of coefficients, where the source has three strands. -/
noncomputable def permute [Fintype ι] (σ : Equiv.Perm ι) :
    CompletedChordAlgebra R ι →ₐ[R] CompletedChordAlgebra R ι :=
  pull R (fun a => some (σ.symm a))

/-- The operation that inserts a strand without end points at the place `i`, the strands from
`i` on moving up by one.  For `G` on `n` strands, `addStrand R 0 G` is `id ⊗ G` and
`addStrand R (Fin.last n) G` is `G ⊗ id`.  The strands are numbered from `0`. -/
noncomputable def addStrand {n : ℕ} (i : Fin (n+1)) :
    CompletedChordAlgebra R (Fin n) →ₐ[R] CompletedChordAlgebra R (Fin (n+1)) :=
  pull R (Fin.insertNth i none (fun a => some a))

/-- The class of a diagram with `d` chords as an element of the completed algebra: the formal
sum whose only term is this class, in degree `d`. -/
noncomputable def ofDiagram (D : Diagram ι) : CompletedChordAlgebra R ι :=
  GradedCompletion.ofHomogeneous (ChordAlgebra.degreePart R ι) D.degree
    ⟨ChordAlgebra.of R ι D, ChordAlgebra.of_mem_degreePart R ι D⟩

variable [Algebra ℚ R]

/-- Half of the diagram `u_ij` with one chord joining the strands `i` and `j`, as an element of
the completed algebra. -/
noncomputable def halfChord (i j : ι) : CompletedChordAlgebra R ι :=
  algebraMap ℚ R 2⁻¹ • ofDiagram R (Diagram.chord i j)

/-- Half a chord has no term of degree `0`. -/
theorem component_zero_halfChord (i j : ι) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) 0 (halfChord R i j) = 0 := by
  unfold halfChord ofDiagram
  rw [map_smul, GradedCompletion.component_ofHomogeneous,
    if_neg (by rw [Diagram.degree_chord]; decide), smul_zero]

/-- The element `R_ij = exp(u_ij / 2)` of the completed algebra, where `u_ij` is the diagram
with one chord joining the strands `i` and `j`; it is invertible, with inverse
`exp(-u_ij / 2)`.  On two strands, `rMatrix R 0 1` is the element `R`.

See more: cdm-vassiliev-book p.311
Convention: on the strands `Fin 2`, numbered from 0, the value at `0`, `1` is the source's `exp(u / 2)`; for `i = j` the chord has both end points on the strand `i`; half a chord has no term of degree 0, so the exponential series is used where it has its meaning; any commutative ring containing the rationals. -/
noncomputable def rMatrix (i j : ι) : (CompletedChordAlgebra R ι)ˣ where
  val := GradedCompletion.exp (halfChord R i j)
  inv := GradedCompletion.exp (-halfChord R i j)
  val_inv := GradedCompletion.exp_mul_exp_neg (component_zero_halfChord R i j)
  inv_val := by
    have h := GradedCompletion.exp_mul_exp_neg (x := -halfChord R i j)
      (by rw [map_neg, component_zero_halfChord, neg_zero])
    rwa [neg_neg] at h

end CompletedChordAlgebra

end StrandChord
