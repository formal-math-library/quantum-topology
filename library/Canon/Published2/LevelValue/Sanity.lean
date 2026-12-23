/-
Tests for the values of elementary levels.
-/
import Canon.Lemmas.StrandChord.CrossingAssociator
import Canon.Lemmas.StrandChord.EvenAssociator
import Canon.Published2.LevelValue
import Canon.StrandChord.CrossedProduct.Sanity
import Canon.StrandChord.KohnoDrinfeld.Sanity

/-!
# Tests for the values of elementary levels

* The element of a crossing begins with one plus or minus half the chord; the elements of the two
  crossings are inverse to each other. Two equal crossings make a full twist, which is not trivial.
* The first generator of the braid group has this element in the Kohno–Drinfeld representation.
* A crossing has the element of its two strands, a maximum and a minimum have none, a move of
  brackets has the associator or its inverse, cabled along the three words.
* A strand can be crossed with two parallel strands at once or one after the other.
-/

noncomputable section

namespace Published2.LevelValue.Sanity

open StrandChord Kontsevich StrandChord.CompletedChordAlgebra
open crossedProduct (pair)
open crossedProductSanity (pair_mul_pair)

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- Property. The elements of the two crossings of two strands are inverse to each other. -/
theorem crossing_mul_crossing (i j : ι) : crossing R i j true * crossing R i j false = 1 :=
  mul_inv_cancel _

/-- Value. The term of degree `d` of a positive crossing is `u ^ d / (2 ^ d * d!)`. -/
theorem component_crossing (i j : ι) (d : ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R ι) d (crossing R i j true).val =
      algebraMap ℚ R ((2 ^ d * d.factorial : ℚ)⁻¹) •
        ChordAlgebra.of R ι (StrandChord.Diagram.chord i j) ^ d :=
  component_rMatrix R i j d

/-- Property. For two strands the element of a crossing does not depend on their order. -/
theorem crossing_comm {i j : ι} (h : i ≠ j) (positive : Bool) :
    crossing R i j positive = crossing R j i positive := by
  unfold crossing
  rw [rMatrix_comm R h]

/-- Value. The Kohno–Drinfeld representation gives the first generator of the braid group the
element of a positive crossing of the first two strands. -/
theorem crossing_eq_gen (n : ℕ) (i : Fin (n - 1)) (hi : i.val = 0) :
    (crossing ℂ (KohnoDrinfeld.left n i) (KohnoDrinfeld.right n i) true).val =
      CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (kohnoDrinfeldRep.gen n i) := by
  have h : pull ℂ (BraidRep.cab n i.val) kzAssociator = 1 := by
    rw [← KohnoDrinfeld.toCompleted_phiAt, KohnoDrinfeld.phiAt_of_val_eq_zero i hi, map_one]
  rw [KohnoDrinfeldSanity.toCompleted_gen, h, Ring.inverse_one, one_mul, map_one, mul_one]
  rfl

/-- Property. Two crossings of different signs, one above the other, are trivial. -/
theorem crossingStep_mul_crossingStep {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    crossingStep R i j true * crossingStep R i j false = 1 := by
  have h₁ : permute R (Equiv.swap i j) (crossing R i j false).val = (crossing R i j false).val := by
    refine (permute_rMatrix_inv R _ h).trans ?_
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← rMatrix_comm R h]
    rfl
  rw [crossingStep, crossingStep, pair_mul_pair, h₁, Equiv.swap_mul_self, ← Units.val_mul,
    crossing_mul_crossing]
  rfl

/-- Value. Two positive crossings, one above the other, are a full twist: `exp(u)` and no
permutation. -/
theorem crossingStep_mul_self {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    crossingStep R i j true * crossingStep R i j true =
      pair R (GradedCompletion.exp (ofDiagram R (StrandChord.Diagram.chord i j))) 1 := by
  have h₁ : permute R (Equiv.swap i j) (crossing R i j true).val = (crossing R i j true).val := by
    refine (permute_rMatrix_val R _ h).trans ?_
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← rMatrix_comm R h]
    rfl
  have h₂ : (crossing R i j true).val * (crossing R i j true).val =
      GradedCompletion.exp (ofDiagram R (StrandChord.Diagram.chord i j)) := by
    change GradedCompletion.exp (halfChord R i j) * GradedCompletion.exp (halfChord R i j) = _
    rw [← GradedCompletion.exp_add (component_zero_halfChord R i j)
      (component_zero_halfChord R i j) (Commute.refl _), halfChord, ← add_smul, ← map_add,
      show (2⁻¹ + 2⁻¹ : ℚ) = 1 by norm_num, map_one, one_smul]
  rw [crossingStep, pair_mul_pair, h₁, Equiv.swap_mul_self, h₂]

/-- Non-example. A crossing is not a braid that returns every strand to its place. -/
theorem crossingStep_ne_pair [Nontrivial R] {n : ℕ} {i j : Fin n} (h : i ≠ j)
    (D : CompletedChordAlgebra R (Fin n)) : crossingStep R i j true ≠ pair R D 1 := by
  intro e
  have h₀ := component_crossing R i j 0
  rw [crossedProductSanity.eq_zero_of_pair_eq_pair R e fun hs => h (Equiv.swap_eq_one_iff.1 hs),
    map_zero, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, inv_one, map_one,
    one_smul] at h₀
  exact ChordAlgebra.of_ne_zero R _ 1 (((ChordAlgebra.of R (Fin n)).map_one).trans h₀.symm)

variable {R}

/-- Value. A crossing has the element of its two strands. -/
theorem chords_crossing (Φ : CompletedChordAlgebra R (Fin 3)) (positive : Bool)
    (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    chords Φ (@Level.Shape.crossing positive t i hi) =
      (crossing R (⟨i, Nat.lt_of_succ_lt (succ_lt_width positive t i hi)⟩ : Fin _)
        ⟨i + 1, succ_lt_width positive t i hi⟩ positive).val :=
  dif_pos (succ_lt_width positive t i hi)

/-- Value. A maximum and a minimum have no chords. -/
theorem chords_cap_cup (Φ : CompletedChordAlgebra R (Fin 3)) (t : FreeMagma Unit) (i : ℕ)
    (hi : i < t.length) :
    chords Φ (@Level.Shape.cap t i hi) = 1 ∧ chords Φ (@Level.Shape.cup t i hi) = 1 :=
  ⟨rfl, rfl⟩

/-- The word with one letter. -/
private abbrev x : FreeMagma Unit := .of ()

/-- Value. The move of the brackets of three letters has the element `Φ` when `x (x x)` is above,
and its inverse when `(x x) x` is above. -/
theorem chords_move (Φ : CompletedChordAlgebra R (Fin 3)) :
    chords Φ (.move false x 0 x x x (hi := by decide)) = Φ ∧
      chords Φ (.move true x 0 x x x (hi := by decide)) = Ring.inverse Φ := by
  have h : (Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) = some := by
    funext p
    revert p
    decide
  constructor
  · change pull R (Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) Φ = Φ
    rw [h, pull_some]
  · change pull R (Level.Shape.cabling 0 1 1 1 : Fin 3 → Option (Fin 3)) (Ring.inverse Φ) = _
    rw [h, pull_some]

/-- Value. When the first word has two letters, the first strand of `Φ` is doubled. -/
theorem chords_move_double (Φ : CompletedChordAlgebra R (Fin 3)) :
    chords Φ (.move false x 0 (x * x) x x (hi := by decide)) = double R 0 Φ := by
  have h : (Level.Shape.cabling 0 2 1 1 : Fin 4 → Option (Fin 3)) =
      fun a => some ((0 : Fin 3).predAbove a) := by
    funext p
    revert p
    decide
  change pull R (Level.Shape.cabling 0 2 1 1 : Fin 4 → Option (Fin 3)) Φ = _
  rw [h]
  rfl

/-- Value. A crossing is a level with the value of a crossing of a braid. -/
theorem step_crossing (Φ : CompletedChordAlgebra R (Fin 3)) (positive : Bool)
    (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    step Φ (@Level.Shape.crossing positive t i hi) =
      crossingStep R ⟨i, Nat.lt_of_succ_lt (succ_lt_width positive t i hi)⟩
        ⟨i + 1, succ_lt_width positive t i hi⟩ positive := by
  rw [crossingStep, ← chords_crossing Φ]
  rfl

/-- Value. A move of brackets does not permute the strands. -/
theorem step_move (Φ : CompletedChordAlgebra R (Fin 3)) :
    step Φ (.move false x 0 x x x (hi := by decide)) = pair R Φ 1 :=
  congrArg (pair R · 1) (chords_move Φ).1

/-- The crossing of the last two of three strands, under the brackets `x (x x)`. -/
private def lastTwo (Φ : CompletedChordAlgebra R (Fin 3)) : crossedProduct R 3 :=
  step Φ (.crossing true (x * x) 1 (hi := by decide))

/-- The crossing of the first two of three strands, under the brackets `(x x) x`. -/
private def firstTwo (Φ : CompletedChordAlgebra R (Fin 3)) : crossedProduct R 3 :=
  step Φ (.crossing true (x * x) 0 (hi := by decide))

/-- The move from `(x x) x` below to `x (x x)` above. -/
private def regroup (Φ : CompletedChordAlgebra R (Fin 3)) : crossedProduct R 3 :=
  step Φ (.move false x 0 x x x (hi := by decide))

/-- Property. For an associator `Φ` a strand crosses two parallel strands one after the other, with
a move of brackets between the two crossings, as it crosses them at once between two moves. -/
theorem step_hexagon {Φ : CompletedChordAlgebra R (Fin 3)} (h : IsAssociator R Φ) :
    lastTwo Φ * regroup Φ * firstTwo Φ =
      regroup Φ *
        pair R (permute R (finRotate 3).symm (double R 1 (crossing R (0 : Fin 2) 1 true).val))
          (finRotate 3).symm *
        regroup Φ := by
  have h₁ := congrArg (permute R (finRotate 3).symm) h.hexagon
  simp only [map_mul, permute_permute] at h₁
  rw [permute_rMatrix_val R _ (by decide), permute_rMatrix_val R _ (by decide),
    show (finRotate 3).symm * finRotate 3 = 1 by decide, permute_one,
    show (finRotate 3).symm * Equiv.swap 0 1 = Equiv.swap (1 : Fin 3) 2 by decide,
    show (finRotate 3).symm 0 = 2 by decide, show (finRotate 3).symm 1 = 0 by decide,
    show (finRotate 3).symm 2 = 1 by decide, rMatrix_comm R (i := (2 : Fin 3)) (j := 1) (by decide),
    rMatrix_comm R (i := (2 : Fin 3)) (j := 0) (by decide)] at h₁
  have e₁ : lastTwo Φ = pair R (rMatrix R (1 : Fin 3) 2).val (Equiv.swap 1 2) := rfl
  have e₂ : firstTwo Φ = pair R (rMatrix R (0 : Fin 3) 1).val (Equiv.swap 0 1) := rfl
  have e₃ : regroup Φ = pair R Φ 1 := step_move Φ
  rw [e₁, e₂, e₃, pair_mul_pair, pair_mul_pair, pair_mul_pair, pair_mul_pair, mul_one, one_mul,
    mul_one, permute_one, permute_rMatrix_val R _ (by decide),
    show Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = (finRotate 3).symm by decide,
    show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide]
  exact congrArg (pair R · _) h₁.symm

end Published2.LevelValue.Sanity

end
