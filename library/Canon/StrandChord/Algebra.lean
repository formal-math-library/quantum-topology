/-
The algebra of chord diagrams on strands modulo the four-term relations.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.GradedMonoid
import Canon.RingTheory.GradedCompletion
import Canon.Lemmas.StrandChord.Monoid

/-!
# The algebra of chord diagrams on strands

`ChordAlgebra R ι` is the module spanned by the chord diagrams on the strands `ι`, with the
product induced by stacking, modulo the four-term relations.  It is graded by the number of
chords, and `CompletedChordAlgebra R ι` is its completion with respect to this grading.
-/

namespace StrandChord

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- `addChord D x y` adds to `D` a chord with end points `x` and `y`, given in the coordinates in
which the `h`-th end point of `D` on a strand has height `4 * h + 2`. -/
def addChord (D : Diagram ι) (x y : ι × ℕ) : Diagram ι :=
  ofRaw (insert s(x, y) (D.chords.image (Sym2.map (fun z => (z.1, 4 * z.2 + 2)))))

/-- The four diagrams of a four-term relation, for two end points `p` and `q` of `D`, in a
four-term relation the two ends of the fixed chord, and a place `r`.  The moving chord is added
to `D`: its fixed end lies on the strand `r.1`, above exactly `r.2` end points of `D`, or above
all of them if there are fewer, and its other end lies next to `p` or `q`: just below `p`, just
above `p`, just below `q`, just above `q`, in this order. -/
def fourTerm (D : Diagram ι) (p q r : ι × ℕ) : Fin 4 → Diagram ι :=
  ![D.addChord (r.1, 4 * r.2) (p.1, 4 * p.2 + 1), D.addChord (r.1, 4 * r.2) (p.1, 4 * p.2 + 3),
    D.addChord (r.1, 4 * r.2) (q.1, 4 * q.2 + 1), D.addChord (r.1, 4 * r.2) (q.1, 4 * q.2 + 3)]

end Diagram

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The four-term relations among combinations of diagrams: for a chord `{p, q}` of a diagram
`D` and a place `r` for the fixed end of the moving chord, the sum of the diagrams with the
moving end just below `p` and just below `q` is related to the sum of those with the moving end
just above `p` and just above `q`.  The end points `p`, `q` and the place `r` may lie on any
strands.

See more: cdm-vassiliev-book p.98; cdm-vassiliev-book p.154
Convention: the sides are the two sums whose difference is the source's alternating sum: moving end just before an end of the fixed chord against just after it, strands oriented upwards; `r` above all end points of its strand is its top; chord sets formed are valid, so the default of `ofRaw` is not reached. -/
def FourTermRel (x y : MonoidAlgebra R (Diagram ι)) : Prop :=
  ∃ (D : Diagram ι) (p q r : ι × ℕ), s(p, q) ∈ D.chords ∧
    x = MonoidAlgebra.of R (Diagram ι) (D.fourTerm p q r 0) +
        MonoidAlgebra.of R (Diagram ι) (D.fourTerm p q r 2) ∧
    y = MonoidAlgebra.of R (Diagram ι) (D.fourTerm p q r 1) +
        MonoidAlgebra.of R (Diagram ι) (D.fourTerm p q r 3)

noncomputable section

/-- The algebra of chord diagrams on the strands `ι` over `R`: the monoid algebra of the monoid
of diagrams under stacking (first factor on top), modulo the four-term relations.  For
`ι = Fin n` this is the algebra of tangle chord diagrams on `n` vertical strands.

See more: cdm-vassiliev-book p.310
Convention: any commutative ring of coefficients and any type of strands with decidable equality, where the source has `n` vertical strands; the first factor of a product is on top; the default of `ofRaw`, no chords for a chord set that is not valid, is not reached by the unit or by products. -/
def ChordAlgebra : Type _ :=
  RingQuot (FourTermRel R ι)
deriving Ring, Algebra R

end

namespace ChordAlgebra

/-- The quotient map from the monoid algebra of the diagrams to the algebra of chord
diagrams. -/
noncomputable def mk : MonoidAlgebra R (Diagram ι) →ₐ[R] ChordAlgebra R ι :=
  RingQuot.mkAlgHom R _

/-- The class of a diagram in the algebra of chord diagrams; it is multiplicative. -/
noncomputable def of : Diagram ι →* ChordAlgebra R ι :=
  (mk R ι : MonoidAlgebra R (Diagram ι) →* ChordAlgebra R ι).comp (MonoidAlgebra.of R (Diagram ι))

/-- The part of degree `m` of the algebra of chord diagrams: the span of the classes of the
diagrams with `m` chords. On finitely many strands this is the space of Jacobi diagrams of degree
`m`, which may have trivalent vertices off the strands, modulo the STU relations: the chord diagrams
span it, the four-term relations are those among them, and the two spaces agree, see the test
`StrandChord.ChordAlgebra.exists_linearEquiv_tangleSpace`.

See more: cdm-vassiliev-book p.155 -/
noncomputable def degreePart (m : ℕ) : Submodule R (ChordAlgebra R ι) :=
  Submodule.span R (of R ι '' {D | D.degree = m})

/-- The parts of the algebra of chord diagrams by degree are multiplicative: the class of the
empty diagram has degree `0`, and degrees add up under products. -/
instance degreePart.gradedMonoid : SetLike.GradedMonoid (degreePart R ι) where
  one_mem := Submodule.subset_span ⟨1, Diagram.degree_one, map_one _⟩
  mul_mem := by
    intro i j a b ha hb
    have h := Submodule.mul_mem_mul ha hb
    unfold degreePart at h ⊢
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨D, hD, rfl⟩, _, ⟨E, hE, rfl⟩, rfl⟩
    refine ⟨D * E, ?_, map_mul _ D E⟩
    show (D * E).degree = i + j
    rw [Diagram.degree_mul, show D.degree = i from hD, show E.degree = j from hE]

/-- The algebra map out of the algebra of chord diagrams that is given on the classes of
diagrams by a multiplicative map whose linear extension takes the same value on the two sides of
every four-term relation. -/
noncomputable def lift {B : Type*} [Semiring B] [Algebra R B] (g : Diagram ι →* B)
    (hg : ∀ x y : MonoidAlgebra R (Diagram ι), FourTermRel R ι x y →
      MonoidAlgebra.lift R B (Diagram ι) g x = MonoidAlgebra.lift R B (Diagram ι) g y) :
    ChordAlgebra R ι →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R B (Diagram ι) g, fun x y h => hg x y h⟩

end ChordAlgebra

/-- The completed algebra of chord diagrams on the strands `ι` over `R`: the graded completion,
with respect to the number of chords, of the algebra of chord diagrams modulo the four-term
relations.  Its elements are the formal infinite sums `x₀ + x₁ + x₂ + ⋯` with `x_d` a
combination of diagrams with `d` chords.

See more: cdm-vassiliev-book p.310 -/
abbrev CompletedChordAlgebra : Type _ :=
  GradedCompletion (ChordAlgebra.degreePart R ι)

end StrandChord
