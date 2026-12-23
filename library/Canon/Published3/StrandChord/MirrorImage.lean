import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.StrandChord.FourTerm
import Canon.StrandChord.Algebra

/-!
# The mirror image operation on chord diagrams

The Kontsevich integral of the mirror image of a knot is obtained from that of the knot by changing
the sign of the terms with an odd number of chords. On chord diagrams the corresponding operation
`σ` multiplies a diagram with `m` chords by `(-1) ^ m`. It is multiplicative, so that it is an
automorphism of the algebra of chord diagrams, and it extends to the completion.

## Main definitions

* `Published3.chordMirror R ι`: the automorphism `σ` of the algebra of chord diagrams on strands.
* `Published3.completedChordMirror R ι`: its extension to the completed algebra.
-/

noncomputable section

namespace Published3

open StrandChord

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The **mirror image operation** `σ` on chord diagrams: the automorphism of the algebra of chord
diagrams on the strands `ι` that sends the class of a diagram `D` with `m` chords to `(-1) ^ m`
times the class of `D`.

Convention: the diagrams lie on any set of strands, one strand giving the source's algebra of one circle, with coefficients in any commutative ring; only the four-term relations are imposed, where the source also sets diagrams with an isolated chord to zero, and the operation passes to that quotient.

See more: cdm-vassiliev-book p.251 -/
def chordMirror : ChordAlgebra R ι ≃ₐ[R] ChordAlgebra R ι :=
  AlgEquiv.ofBijective
    (ChordAlgebra.lift R ι
      { toFun := fun D => (-1 : R) ^ D.degree • ChordAlgebra.of R ι D
        map_one' := by rw [Diagram.degree_one, pow_zero, one_smul, map_one]
        map_mul' := fun D E => by rw [Diagram.degree_mul, map_mul, smul_mul_smul_comm, pow_add] }
      (ChordAlgebra.lift_rel R _ fun D p q r h => by
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, Diagram.degree_fourTerm, ← smul_add,
          ChordAlgebra.of_fourTerm R h r]))
    (Function.Involutive.bijective fun x => by
      rw [← AlgHom.comp_apply]
      refine AlgHom.congr_fun (φ₂ := AlgHom.id R _) (ChordAlgebra.algHom_ext R fun D => ?_) x
      rw [AlgHom.comp_apply, ChordAlgebra.lift_of]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_smul, ChordAlgebra.lift_of, smul_smul]
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, AlgHom.id_apply])

theorem chordMirror_of (D : Diagram ι) :
    chordMirror R ι (ChordAlgebra.of R ι D) = (-1 : R) ^ D.degree • ChordAlgebra.of R ι D :=
  ChordAlgebra.lift_of R _ _ D

variable {R ι} in
/-- On the part of degree `d` the mirror image operation is multiplication by `(-1) ^ d`. -/
theorem chordMirror_of_mem_degreePart {d : ℕ} {a : ChordAlgebra R ι}
    (ha : a ∈ ChordAlgebra.degreePart R ι d) : chordMirror R ι a = (-1 : R) ^ d • a := by
  have h : ChordAlgebra.degreePart R ι d ≤
      LinearMap.eqLocus (chordMirror R ι).toLinearMap ((-1 : R) ^ d • LinearMap.id) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, rfl, rfl⟩
    exact chordMirror_of R ι D
  exact h ha

/-- The mirror image operation keeps the number of chords. -/
theorem chordMirror_mem_degreePart (d : ℕ) (a : ChordAlgebra R ι)
    (ha : a ∈ ChordAlgebra.degreePart R ι d) :
    (chordMirror R ι).toAlgHom a ∈ ChordAlgebra.degreePart R ι d := by
  rw [AlgEquiv.coe_toAlgHom, chordMirror_of_mem_degreePart ha]
  exact Submodule.smul_mem _ _ ha

/-- The **mirror image operation** `σ` on the completed algebra of chord diagrams on the strands
`ι`: the automorphism that applies `chordMirror` to every term, and so sends a formal sum
`a₀ + a₁ + a₂ + ⋯`, with `a_m` a combination of diagrams with `m` chords, to
`a₀ - a₁ + a₂ - ⋯`.

Convention: the diagrams lie on any set of strands, one strand giving the source's algebra of one circle, with coefficients in any commutative ring; only the four-term relations are imposed, where the source also sets diagrams with an isolated chord to zero, and the operation passes to that quotient.

See more: cdm-vassiliev-book p.251 -/
def completedChordMirror : CompletedChordAlgebra R ι ≃ₐ[R] CompletedChordAlgebra R ι :=
  AlgEquiv.ofBijective
    (GradedCompletion.map (chordMirror R ι).toAlgHom (chordMirror_mem_degreePart R ι))
    (Function.Involutive.bijective fun x => GradedCompletion.ext fun d => by
      have h := GradedCompletion.component_mem d x
      rw [GradedCompletion.component_map, GradedCompletion.component_map, AlgEquiv.coe_toAlgHom,
        chordMirror_of_mem_degreePart h, map_smul, chordMirror_of_mem_degreePart h, smul_smul,
        ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul])

end Published3
