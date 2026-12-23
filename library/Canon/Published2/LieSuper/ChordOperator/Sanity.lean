/-
Tests for the operator of a chord diagram in a representation of a Lie superalgebra.
-/
import Canon.LieSuper.ChordWeightSystem.Sanity
import Canon.LieSuper.WeightSystem.Sanity
import Canon.Published2.LieSuper.ChordOperator

/-!
# Tests for `Published2.LieSuper.chordOperator`

* Link: the supertrace of the operator is the weight system of the representation.
* Special case: for a Lie algebra it is the sum over the labellings of the products along the
  circle.
* Values: the identity at the empty diagram, the Casimir operator at the diagram with one chord.
* Example: for the rotation algebra in its adjoint representation the chord gives `-2`.
-/

namespace Published2.LieSuper.ChordOperatorSanity

open LieSuperalgebraB _root_.LieSuper
open LieSuperalgebraB.Witness

section General

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] {κ : Type*} [Fintype κ] [DecidableEq κ] {g : LieSuperalgebraB K L}
  {B : LinearMap.BilinForm K L} {ε : κ → ZMod 2} {ρ : L →ₗ[K] Matrix κ κ K}

/-- Link. The supertrace of the operator is the value of the weight system of the
representation. -/
theorem supertrace_chordOperator (hB : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ)
    (D : ChordDiagram.OnCircles 1) :
    Matrix.supertrace ε (chordOperator hB hρ D) =
      g.chordWeightSystem K B ε ρ (ChordDiagram.Space.of K D) :=
  (ChordWeightSystemSanity.chordWeightSystem_of K hB hρ D).symm

/-- Value. The empty diagram acts as the identity. -/
theorem chordOperator_empty (hB : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ) :
    chordOperator hB hρ (ChordDiagram.OnCircles.mk (fun _ => []) (by decide)) = 1 := by
  unfold chordOperator
  rw [WeightSystemSanity.coe_universalWeightSystem_empty g hB, map_one]

/-- Value. At the diagram with one chord the operator is the Casimir operator
`∑ i, ρ e_i * ρ e_i^*`. -/
theorem chordOperator_chord {I : Type*} [Fintype I] [DecidableEq I] (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) (b : Module.Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) :
    chordOperator hB hρ (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) =
      ∑ i, ρ (b i) * ρ (B.dualBasis hB.nondegenerate b i) := by
  unfold chordOperator
  rw [WeightSystemSanity.coe_universalWeightSystem_chord g hB b hb]
  simp [ClosedWeightSystemSanity.envelopingMap_ι]

/-- Value. At two crossing chords the factors alternate, and two odd factors give a sign. -/
theorem chordOperator_cross {I : Type*} [Fintype I] [DecidableEq I] (hB : g.IsMetrized B)
    (hρ : g.IsRepresentation ε ρ) (b : Module.Basis I K L) {par : I → ZMod 2}
    (hb : ∀ i, b i ∈ g.part (par i)) :
    chordOperator hB hρ (ChordDiagram.OnCircles.mk (fun _ => [0, 1, 0, 1]) (by decide)) =
      ∑ i, ∑ j, sign K (par i * par j) • (ρ (b i) * ρ (b j) *
        ρ (B.dualBasis hB.nondegenerate b i) * ρ (B.dualBasis hB.nondegenerate b j)) := by
  unfold chordOperator
  rw [WeightSystemSanity.coe_universalWeightSystem_cross g hB b hb]
  simp [ClosedWeightSystemSanity.envelopingMap_ι]

/-- The product along a word is compatible with homomorphisms. -/
theorem map_wordProd {α A A' F : Type*} [DecidableEq α] [Monoid A] [Monoid A'] [FunLike F A A']
    [MonoidHomClass F A A'] (φ : F) (x y : α → A) (v : List α) :
    φ (wordProd x y v) = wordProd (φ ∘ x) (φ ∘ y) v := by
  induction v with
  | nil => exact map_one φ
  | cons a v ih =>
    simp only [wordProd, map_mul, ih]
    split_ifs <;> rfl

/-- Special case. For a Lie algebra, that is, without odd part, let `v` be the word of the chords of
a diagram along the circle. The operator is the sum, over all ways of giving a vector of a basis `b`
to each chord, of the products along `v` of the operators of these vectors at the first ends and of
those of the dual vectors at the second ends. -/
theorem chordOperator_of_part_one_eq_bot {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (hB : g.IsMetrized B) (hρ : g.IsRepresentation ε ρ) (hg : g.part 1 = ⊥) (b : Module.Basis I K L)
    (v : List (Fin n)) (hv : ∀ a, v.count a = 2)
    (hc : ChordDiagram.IsCode fun _ : Fin 1 => v.map Fin.val) :
    chordOperator hB hρ (ChordDiagram.OnCircles.mk (fun _ => v.map Fin.val) hc) =
      ∑ l : Fin n → I, wordProd (fun a => ρ (b (l a)))
        (fun a => ρ (B.dualBasis hB.nondegenerate b (l a))) v := by
  unfold chordOperator
  rw [WeightSystemSanity.coe_universalWeightSystem_mk_map_of_part_one_eq_bot g hB hg b v hv _
    Fin.val_injective hc, map_sum]
  refine Finset.sum_congr rfl fun l _ => (map_wordProd _ _ _ v).trans ?_
  congr 1 <;> funext a <;> exact ClosedWeightSystemSanity.envelopingMap_ι _ _

end General

/-- Example. For the rotation algebra with the dot product, in its adjoint representation, the
diagram with one chord acts as multiplication by `-2`. -/
theorem chordOperator_rotation :
    chordOperator LieSuperalgebraB.MetrizedSanity.rotation_isMetrized_dotForm
      ClosedWeightSystemSanity.isRepresentation_rotationAdMatrix
      (ChordDiagram.OnCircles.mk (fun _ => [0, 0]) (by decide)) = -2 := by
  rw [chordOperator_chord _ _ (Pi.basisFun ℚ (Fin 3)) (par := fun _ => 0)
    fun i => mem_evenPart_zero _,
    WeightSystemSanity.dualBasis_eq_self _ _ WeightSystemSanity.dotForm_basisFun]
  simp only [ClosedWeightSystemSanity.rotationAdMatrix_basisFun]
  decide +kernel

end Published2.LieSuper.ChordOperatorSanity
