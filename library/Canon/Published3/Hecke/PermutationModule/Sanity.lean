import Canon.Published.Hecke.PermutationModule
import Canon.Published3.Hecke.PermutationModule
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the permutation modules

The action on words of two letters; the permutation module of the symmetric group; words with one
letter; the number of words.  For the relation of the source the module is the submodule
`Published.Hecke.permutationModule` of the tensor power, with the action by Jimbo's R-matrix on
neighbouring factors.
-/

noncomputable section

namespace Published3.Hecke.PermutationModuleSanity

open HeckeAlgebraB

variable {R ι : Type*} [CommRing R] [LinearOrder ι] {a b r : R} {n : ℕ} {c : ι → ℕ}

/-- The action of a generator on a word. -/
theorem generator_single (h : r ^ 2 = a * r + b) (i : Fin (n - 1)) (s : Arrangement n c) :
    permutationModule h n c (T a b i) (Finsupp.single s 1) =
      exchangeOp a b r ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Finsupp.single s 1) := by
  rw [permutationModule, lift_T]

/-- For `T² = 1` a generator exchanges two neighbouring letters: this is the permutation module of
the symmetric group. -/
theorem symmetric_group (i : Fin (n - 1)) (s : Arrangement n c) :
    permutationModule (show (1 : R) ^ 2 = 0 * 1 + 1 by ring) n c (T 0 1 i) (Finsupp.single s 1) =
      Finsupp.single (s.exchange ⟨i, by omega⟩ ⟨i + 1, by omega⟩) 1 := by
  rw [generator_single, exchangeOp_single]
  split_ifs with h₁ h₂
  · rw [one_smul]
    congr 1
    refine Subtype.ext (funext fun k => ?_)
    simp only [Arrangement.exchange, Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h₂ h₃
    · rw [h₂, h₁]
    · rw [h₃, h₁]
    · rfl
  · rfl
  · simp

/-- Words with a single letter: every generator acts by the root `r`. -/
theorem one_letter (h : r ^ 2 = a * r + b) (x : ι) (i : Fin (n - 1)) (s : Arrangement n c)
    (hs : ∀ k, s.1 k = x) :
    permutationModule h n c (T a b i) (Finsupp.single s 1) = r • Finsupp.single s 1 := by
  rw [generator_single, exchangeOp_single, if_pos (by rw [hs, hs])]

/-- There are six words with two letters `0` and two letters `1`, as many as there are subsets with
two elements of a set with four elements. -/
theorem card_four_choose_two : Nat.card (Arrangement 4 (![2, 2] : Fin 2 → ℕ)) = 6 := by
  unfold Arrangement
  rw [Nat.card_eq_fintype_card]
  decide

/-! ### Words of two letters -/

/-- A word of two letters. -/
def word (x y : ι) : Arrangement 2 fun z => ({k | ![x, y] k = z} : Finset (Fin 2)).card :=
  ⟨![x, y], fun _ => rfl⟩

/-- Ascending letters are exchanged; the word itself does not occur in the image. -/
theorem ascending :
    permutationModule (show (2 : ℤ) ^ 2 = 1 * 2 + 2 by decide) 2 _ (T 1 2 0)
      (Finsupp.single (word 0 1) 1) (word (0 : ℕ) 1) = 0 := by
  have h : (word (0 : ℕ) 1).exchange 0 1 ≠ word 0 1 := fun h =>
    absurd (congrFun (congrArg Subtype.val h) 0) (by decide)
  rw [generator_single]
  exact (DFunLike.congr_fun (exchangeOp_single 1 2 2 (0 : Fin 2) 1 (word (0 : ℕ) 1)) _).trans
    (Finsupp.single_eq_of_ne h.symm)

/-- Equal letters are multiplied by the root. -/
theorem equal :
    permutationModule (show (2 : ℤ) ^ 2 = 1 * 2 + 2 by decide) 2 _ (T 1 2 0)
      (Finsupp.single (word 0 0) 1) (word (0 : ℕ) 0) = 2 :=
  (DFunLike.congr_fun (one_letter _ 0 0 (word (0 : ℕ) 0) (by decide)) _).trans (by simp)

/-! ### Tensors -/

open scoped TensorProduct

/-- A word as a tensor of basis vectors. -/
def toTensor (R : Type*) [CommRing R] {N n : ℕ} (c : Fin N → ℕ) :
    (Arrangement n c →₀ R) →ₗ[R] ⨂[R]^n (Fin N → R) :=
  Finsupp.linearCombination R fun s => Published.Hecke.word R s.1

/-- The source has the words as tensors: the permutation module is a submodule of the tensor power,
spanned by the tensors of basis vectors with given numbers of letters. -/
theorem toTensor_injective_and_range {N : ℕ} (c : Fin N → ℕ) :
    Function.Injective (toTensor R (n := n) c) ∧
      LinearMap.range (toTensor R (n := n) c) = Published.Hecke.permutationModule R n c := by
  have h : (fun s : Arrangement n c => Published.Hecke.word R s.1) =
      Published.Hecke.wordBasis R (Fin N) n ∘ Subtype.val :=
    funext fun s => (Published.Hecke.wordBasis_apply s.1).symm
  constructor
  · rw [toTensor, h]
    exact (Published.Hecke.wordBasis R (Fin N) n).linearIndependent.comp _ Subtype.val_injective
  · rw [toTensor, Finsupp.range_linearCombination, Published.Hecke.permutationModule,
      Set.image_eq_range]
    rfl

/-- The action of the source is the one on the tensor power, by Jimbo's R-matrix on neighbouring
factors. -/
theorem toTensor_permutationModule (q : Rˣ) {N : ℕ} (c : Fin N → ℕ)
    (h : (q : R) ^ 2 = (q - ((q⁻¹ : Rˣ) : R)) * q + 1) (x : HeckeAlgebraB R _ 1 n)
    (v : Arrangement n c →₀ R) :
    toTensor R c (permutationModule h n c x v) =
      Published.Hecke.tensorRep q N n x (toTensor R c v) := by
  have hs (s : Arrangement n c) :
      toTensor R c (Finsupp.single s 1) = Published.Hecke.word R s.1 := by
    rw [toTensor, Finsupp.linearCombination_single, one_smul]
  induction x using HeckeAlgebraB.induction_on generalizing v with
  | scalar r => simp only [AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
  | gen i =>
    refine LinearMap.congr_fun (f := toTensor R c ∘ₗ permutationModule h n c (T _ _ i))
      (g := Published.Hecke.tensorRep q N n (T _ _ i) ∘ₗ toTensor R c)
      (Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_) v
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [hs, Published.Hecke.tensorRep_T_word, permutationModule, lift_T, exchangeOp_single]
    have he : toTensor R c (Finsupp.single (s.exchange ⟨i, by omega⟩ ⟨i + 1, by omega⟩) 1) =
        Published.Hecke.word R (Published.Hecke.exchanged s.1 i) := hs _
    rcases lt_trichotomy (s.1 ⟨i, by omega⟩) (s.1 ⟨i + 1, by omega⟩) with h' | h' | h'
    · rw [if_neg h'.ne, if_pos h', if_neg h'.ne, if_neg h'.not_gt, add_zero, he]
    · rw [if_pos h', if_pos h', map_smul, hs]
    · rw [if_neg h'.ne', if_neg h'.not_gt, if_neg h'.ne', if_pos h', map_add, map_smul, map_smul,
        he, hs, one_smul]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | mul x y hx hy => simp only [map_mul, Module.End.mul_apply, hx, hy]

end Published3.Hecke.PermutationModuleSanity

end
