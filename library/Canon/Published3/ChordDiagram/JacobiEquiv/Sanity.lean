/-
Tests for the isomorphism of chord diagrams and Jacobi diagrams on strands.
-/
import Canon.Published3.ChordDiagram.JacobiEquiv
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.StrandChord.Algebra.Sanity
import Canon.StrandChord.SignChange
import Canon.Lemmas.Links3.ChordDiagram.JacobiEquiv

/-!
# Tests for chord diagrams and Jacobi diagrams on strands

* Reversing all strands: the value on a diagram, the order of products, a product of two chords
  that it changes, and the comparison with the reversal of one strand at a time.
* The isomorphism is the map of the library from chord diagrams to Jacobi diagrams, read downwards;
  it keeps the degree, and its inverse obeys the STU relation.
* The commutator of two chords is the Jacobi diagram with one vertex off the strands.
-/

noncomputable section

namespace Published3.ChordDiagram

open Jacobi StrandChord StrandChord.Diagram StrandChord.ChordAlgebra FiniteTypeFoundations

variable (R : Type*) [CommRing R] (X : Type) [DecidableEq X]

/-! ### The reversal of all strands -/

/-- Value. On a strand with `k` end points the end point number `h` from below goes to the place
`k - 1 - h`. -/
theorem reverseStrands_of (D : StrandChord.Diagram X) :
    reverseStrands R X (of R X D) = of R X (ofRaw (D.chords.image
      (Sym2.map fun z => (z.1, D.count z.1 - 1 - z.2)))) := by
  refine (StrandResolution.turnAll_of D).trans (congrArg _ ?_)
  rw [glue_self_eq_ofRaw]
  rfl

/-- Property. The reversal is its own inverse and reverses the order of products. -/
theorem reverseStrands_mul (a b : ChordAlgebra R X) :
    reverseStrands R X (reverseStrands R X a) = a ∧
      reverseStrands R X (a * b) = reverseStrands R X b * reverseStrands R X a :=
  ⟨StrandResolution.turnAll_turnAll a, StrandResolution.turnAll_mul a b⟩

/-- Value. Two chords on three strands, from the first strand to the second and to the third, change
their order, which gives another element. -/
theorem reverseStrands_chord_mul_chord :
    reverseStrands ℚ (Fin 3) (of ℚ (Fin 3) (chord 0 1) * of ℚ (Fin 3) (chord 0 2)) =
        of ℚ (Fin 3) (chord 0 2) * of ℚ (Fin 3) (chord 0 1) ∧
      of ℚ (Fin 3) (chord 0 2) * of ℚ (Fin 3) (chord 0 1) ≠
        of ℚ (Fin 3) (chord 0 1) * of ℚ (Fin 3) (chord 0 2) := by
  refine ⟨?_, chord_mul_chord_ne ℚ⟩
  rw [(reverseStrands_mul ℚ (Fin 3) _ _).2, reverseStrands_of, reverseStrands_of]
  rfl

/-- Property. On two strands it is the composite of the sign-change operations of the strands, which
reverse one strand and multiply by `-1` for every end point on it. -/
theorem reverseStrands_eq_signChange (a : ChordAlgebra R (Fin 2)) :
    reverseStrands R (Fin 2) a = signChange R 2 0 (signChange R 2 1 a) := by
  have h : ∀ i : Fin 2, signChange R 2 i =
      ChordAlgebra.glue R (fun s : Fin 2 => (s, 0)) fun s => decide (s = i) :=
    fun i => liftLinear_turnLine R i
  have hp : Function.Injective fun s : Fin 2 => (s, (0 : ℕ)) := fun _ _ e => (Prod.mk.inj e).1
  rw [h, h, ChordAlgebra.glue_glue R hp hp _ _ hp (t := fun _ => true) (fun _ => rfl)
    (fun a b _ h => absurd h (lt_irrefl 0)) (by decide)]
  rfl

/-! ### The isomorphism -/

variable [Fintype X]

/-- Property. After the reversal of all strands it is the map of the library that reads every strand
of a chord diagram upwards. -/
theorem jacobiEquiv_reverseStrands (a : ChordAlgebra R X) :
    jacobiEquiv R X (reverseStrands R X a) = chordsToJacobi R (fun _ => false) a := by
  refine (StrandResolution.downEquiv_apply _).trans (congrArg _ ?_)
  exact StrandResolution.turnAll_turnAll a

/-- Property. The isomorphism keeps the degree. -/
theorem jacobiEquiv_mem_degreePart (a : ChordAlgebra R X) (d : ℕ) :
    jacobiEquiv R X a ∈ TangleSpace.degreePart R (fun _ : X => SiteKind.interval) d ↔
      a ∈ ChordAlgebra.degreePart R X d :=
  StrandResolution.downEquiv_mem_degreePart

/-- Property. The inverse resolves vertices by the STU relation: for two neighbouring legs `p`, `q`
of a Jacobi diagram `D`, the diagram in which they are merged into one leg goes to the difference of
the values of `D` and of `D` with `p` and `q` exchanged. -/
theorem jacobiEquiv_symm_fuse (D : Jacobi.TangleDiagram X) (s : X) (l₁ l₂ : List D.L) (p q : D.L)
    (hpq : p ≠ q) (h : D.legs s = l₁ ++ p :: q :: l₂) :
    (jacobiEquiv R X).symm (TangleSpace.of R _ (D.fuse p q hpq)) =
      (jacobiEquiv R X).symm (TangleSpace.of R _ D) -
        (jacobiEquiv R X).symm (TangleSpace.of R _ (D.permLegs (Equiv.swap p q))) := by
  rw [← map_sub]
  congr 1
  exact TangleSpace.of_stu D hpq (Or.inl rfl) h

/-- Value. The Jacobi diagram on three strands with one vertex off the strands, joined to each of
them, is the commutator of the chord from the first strand to the third and the chord from the first
to the second. -/
theorem jacobiEquiv_symm_strandTripod :
    (jacobiEquiv R (Fin 3)).symm (TangleSpace.of R _ strandTripod) =
      of R (Fin 3) (chord 0 2) * of R (Fin 3) (chord 0 1) -
        of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 0 2) := by
  have h : ∀ i j : Fin 3, i ≠ j →
      reverseStrands R (Fin 3) (of R (Fin 3) (chord i j)) = of R (Fin 3) (chord i j) := by
    intro i j hij
    rw [reverseStrands_of]
    congr 1
    revert i j
    decide
  rw [AlgEquiv.symm_apply_eq, ← chordsToJacobi_commutator, ← jacobiEquiv_reverseStrands, map_sub,
    (reverseStrands_mul R (Fin 3) _ _).2, (reverseStrands_mul R (Fin 3) _ _).2,
    h 0 1 (by decide), h 0 2 (by decide)]

/-- Property. On one strand the products of Jacobi diagrams do not depend on the order, as those of
chord diagrams. -/
theorem mul_comm_jacobi (x y : TangleSpace R fun _ : Fin 1 => SiteKind.interval) :
    x * y = y * x := by
  obtain ⟨a, rfl⟩ := (jacobiEquiv R (Fin 1)).surjective x
  obtain ⟨b, rfl⟩ := (jacobiEquiv R (Fin 1)).surjective y
  rw [← map_mul, ← map_mul, mul_comm_fin_one]

/-- The isomorphism is the homomorphism of algebras that turns chords into edges. -/
theorem jacobiEquiv_toAlgHom (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X] :
    (jacobiEquiv k X).toAlgHom = Published2.JacobiDiagram.ofStrandChords k X :=
  jacobiEquiv_eq_ofStrandChords k X

end Published3.ChordDiagram

end
