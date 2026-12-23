/-
Associators in the completed algebra of chord diagrams on three strands, and their twists.
-/
import Canon.StrandChord.Completion

/-!
# Associators

An associator is an element of the completed algebra of chord diagrams on three strands that
satisfies four axioms: strong invertibility, skew symmetry, the pentagon relation and the hexagon
relation.  An invertible element of the completed algebra on two strands twists an associator
into another element of the completed algebra on three strands.
-/

namespace StrandChord

open CompletedChordAlgebra

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- An associator: an element `Φ` of the completed algebra of chord diagrams on three strands,
numbered `1, 2, 3` in the formulas and `0, 1, 2` in the code, such that

* deleting any one of the three strands sends `Φ` to `1` (strong invertibility);
* `Φ^{321}`, the image of `Φ` under the exchange of the strands `1` and `3`, is the inverse
  of `Φ` (skew symmetry);
* `(id ⊗ Φ) * Δ₂ Φ * (Φ ⊗ id) = Δ₃ Φ * Δ₁ Φ` on four strands (pentagon relation), where
  `id ⊗ Φ` and `Φ ⊗ id` are `Φ` with a strand without end points added in the first and in the
  last place;
* `Φ^{231} * Δ₂ R * Φ = R₁₃ * Φ^{213} * R₁₂` (hexagon relation), where `R = exp(u / 2)` for the
  diagram `u` on two strands with one chord and `R_ij = exp(u_ij / 2)`.

See more: cdm-vassiliev-book p.311
Convention: the strands are numbered 0, 1, 2, so the source's `ε_i`, `Δ_i`, `R_ij` are `delete R (i - 1)`, `double R (i - 1)`, `rMatrix R (i - 1) (j - 1)`; `id ⊗ Φ` and `Φ ⊗ id` are `Φ` with a strand without end points added first and last; `Φ⁻¹ = Φ^{321}` is stated as both products being 1. -/
structure IsAssociator (Φ : CompletedChordAlgebra R (Fin 3)) : Prop where
  /-- Deleting the first strand gives `1`. -/
  delete_zero : delete R 0 Φ = 1
  /-- Deleting the second strand gives `1`. -/
  delete_one : delete R 1 Φ = 1
  /-- Deleting the third strand gives `1`. -/
  delete_two : delete R 2 Φ = 1
  /-- `Φ * Φ^{321} = 1`. -/
  mul_permute : Φ * permute R (Equiv.swap 0 2) Φ = 1
  /-- `Φ^{321} * Φ = 1`. -/
  permute_mul : permute R (Equiv.swap 0 2) Φ * Φ = 1
  /-- The pentagon relation. -/
  pentagon : addStrand R 0 Φ * double R 1 Φ * addStrand R 3 Φ = double R 2 Φ * double R 0 Φ
  /-- The hexagon relation. -/
  hexagon : permute R (finRotate 3) Φ * double R 1 (rMatrix R (0 : Fin 2) 1).val * Φ =
    (rMatrix R (0 : Fin 3) 2).val * permute R (Equiv.swap 0 1) Φ * (rMatrix R (0 : Fin 3) 1).val

/-- The twist of an element `Φ` of the completed algebra on three strands by an invertible
element `F` of the completed algebra on two strands:
`(id ⊗ F⁻¹) * Δ₂ (F⁻¹) * Φ * Δ₁ F * (F ⊗ id)`, where `id ⊗ F⁻¹` and `F ⊗ id` are `F⁻¹` and `F`
with a strand without end points added in the first and in the last place.

See more: cdm-vassiliev-book p.313
Convention: the strands are numbered from 0, so the source's `Δ₂` and `Δ₁` are `double R 1` and `double R 0`; `id ⊗ F⁻¹` and `F ⊗ id` are `F⁻¹` and `F` with a strand without end points added first and last; `Φ` is any element, where the source takes an associator. -/
noncomputable def twist (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (Φ : CompletedChordAlgebra R (Fin 3)) : CompletedChordAlgebra R (Fin 3) :=
  addStrand R 0 F⁻¹.val * double R 1 F⁻¹.val * Φ * double R 0 F.val * addStrand R 2 F.val

/-- An element of the completed algebra of chord diagrams is rational when each of its terms is
a combination, with rational coefficients, of diagrams: the term of degree `d` is a combination
of diagrams with `d` chords.

See more: le-murakami-universal-vk p.9 -/
def IsRational {ι : Type*} [DecidableEq ι] (x : CompletedChordAlgebra R ι) : Prop :=
  ∀ d : ℕ, ∃ (s : Finset (Diagram ι)) (c : Diagram ι → ℚ), (∀ D ∈ s, D.degree = d) ∧
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d x =
      ∑ D ∈ s, algebraMap ℚ R (c D) • ChordAlgebra.of R ι D

end StrandChord
