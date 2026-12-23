/-
Tests for simple reflections of the root lattice, reduced words and roots of words.
-/
import Canon.RootSystem.ReducedWord
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.RootSystem.AffineA1
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.RootSystem.WordRootOrder
import Canon.Lemmas.RootSystem.BraidRelation
import Canon.Lemmas.RootSystem.TypeAPermutation
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.RootSystem.Basic
import Canon.QuantumGroup.RootLattice
import Canon.QuantumGroup.RootDatum
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Tests for reduced words of a Cartan datum

Values of the simple reflections of the root lattice and of the roots of a word in types `A₁`,
`A₂`, `B₂`, `G₂`; the link with the invariant form of the root lattice datum, whose walls the
reflections fix, and with the simple reflections of the weight lattice; the longest reduced
words of these types and the action of the longest element in types `A₂` and `G₂`; commuting
and non-commuting reflections in type `A₃`; the absence of longest words in the affine type
`A₁⁽¹⁾`, where both reflections fix `α_0 + α_1`.

The product of a concatenation of words is the composite of the products, and the reversed word
spells the inverse.

For every Cartan datum: the roots of a reduced word are positive and pairwise distinct and their
order is convex; the roots of a longest reduced word are exactly the positive roots, as many as
the word has letters, and the first and the last of them are simple roots; the images of the
simple roots under the words are the roots of `Canon.RootSystem.Basic`; all longest reduced
words spell the same element, an involution; the braid relations of two simple reflections
with `a i j * a j i = 0, 1, 2, 3`.  In type `A_n` the reflections are the transpositions of
adjacent coordinates and the Weyl group acts by permutations; the reduced words are those of
the symmetric group as a Coxeter system, in the sense of `CoxeterSystem.IsReduced`.
-/

namespace QuantumGroup

namespace CartanDatum

namespace ReducedWordSanity

open Finsupp RankTwo

/-! ### Simple reflections -/

/-- The reflection `s_i` sends the simple root `α_j` to `α_j - a i j • α_i`. -/
theorem rootLatticeReflection_simple_root {I : Type*} (C : CartanDatum I) (i j : I) :
    C.rootLatticeReflection i (single j 1) = single j 1 - single i (C.cartan i j) := by
  rw [C.rootLatticeReflection_single, one_mul]

/-- A simple reflection negates its simple root. -/
theorem rootLatticeReflection_self {I : Type*} (C : CartanDatum I) (i : I) :
    C.rootLatticeReflection i (single i 1) = -single i 1 := by
  rw [C.rootLatticeReflection_single_self, single_neg]

/-- Simple reflections are involutions. -/
theorem rootLatticeReflection_involutive {I : Type*} (C : CartanDatum I) (i : I) :
    Function.Involutive (C.rootLatticeReflection i) :=
  C.rootLatticeReflection_rootLatticeReflection i

/-- Link to Mathlib: the simple reflection `s_i` is the reflection of the root lattice attached to
the `i`-th simple root and the `i`-th simple coroot. -/
theorem exists_reflection_eq_rootLatticeReflection {I : Type*} (C : CartanDatum I) (i : I) :
    ∃ h : (C.simpleCoroot i).toIntLinearMap (single i 1) = 2,
      ∀ μ, Module.reflection h μ = C.rootLatticeReflection i μ := by
  have h : (C.simpleCoroot i).toIntLinearMap (single i 1) = 2 := by
    simp [C.cartan_diag]
  exact ⟨h, fun μ => by simp [Module.reflection_apply, rootLatticeReflection_apply]⟩

/-- A simple reflection is not the identity. -/
theorem rootLatticeReflection_ne_id {I : Type*} (C : CartanDatum I) (i : I) :
    C.rootLatticeReflection i ≠ AddMonoidHom.id (I →₀ ℤ) := by
  intro h
  have h1 := DFunLike.congr_fun h (single i 1)
  rw [rootLatticeReflection_self] at h1
  have h2 := DFunLike.congr_fun h1 i
  simp at h2

/-- The braid relation of two reflections with `a i j = 0`: they commute. -/
theorem rootLatticeReflection_braid_two {I : Type*} (C : CartanDatum I) {i j : I}
    (h : C.cartan i j = 0) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j μ) =
      C.rootLatticeReflection j (C.rootLatticeReflection i μ) :=
  C.rootLatticeReflection_braid_two h μ

/-- The braid relation `s_i s_j s_i = s_j s_i s_j` of two reflections with
`a i j * a j i = 1`, for every Cartan datum. -/
theorem rootLatticeReflection_braid_three {I : Type*} (C : CartanDatum I) {i j : I}
    (hij : i ≠ j) (h : C.cartan i j * C.cartan j i = 1) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i μ)) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j μ)) :=
  C.rootLatticeReflection_braid_three hij h μ

/-- The braid relation `s_i s_j s_i s_j = s_j s_i s_j s_i` of two reflections with
`a i j * a j i = 2`, for every Cartan datum. -/
theorem rootLatticeReflection_braid_four {I : Type*} (C : CartanDatum I) {i j : I}
    (hij : i ≠ j) (h : C.cartan i j * C.cartan j i = 2) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
        (C.rootLatticeReflection j μ))) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
        (C.rootLatticeReflection i μ))) :=
  C.rootLatticeReflection_braid_four hij h μ

/-- The braid relation `s_i s_j s_i s_j s_i s_j = s_j s_i s_j s_i s_j s_i` of two reflections
with `a i j * a j i = 3`, for every Cartan datum. -/
theorem rootLatticeReflection_braid_six {I : Type*} (C : CartanDatum I) {i j : I}
    (hij : i ≠ j) (h : C.cartan i j * C.cartan j i = 3) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
        (C.rootLatticeReflection j (C.rootLatticeReflection i
          (C.rootLatticeReflection j μ))))) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
        (C.rootLatticeReflection i (C.rootLatticeReflection j
          (C.rootLatticeReflection i μ))))) :=
  C.rootLatticeReflection_braid_six hij h μ

/-- The reflections are isometries of the invariant form of the root lattice datum, in the
form `(α_j | s_i μ) = (α_j | μ) - a i j (α_i | μ)`. -/
theorem pairing_rootLatticeReflection {I : Type*} (C : CartanDatum I) (i j : I) (μ : I →₀ ℤ) :
    RootDatum.pairing (RootDatum.rootLattice C) j (C.rootLatticeReflection i μ) =
      RootDatum.pairing (RootDatum.rootLattice C) j μ -
        C.cartan i j * RootDatum.pairing (RootDatum.rootLattice C) i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; ring
  | single l n =>
    rw [C.rootLatticeReflection_single, map_sub]
    simp only [RootDatum.rootLattice, LatticeDatum.pairing_mk, liftAddHom_apply_single,
      zmultiplesHom_apply, smul_eq_mul]
    linear_combination (-(n * C.cartan i j)) * C.symm i l

/-- A simple reflection is the reflection along the wall orthogonal to its simple root for the
invariant form of the root lattice datum: it fixes `μ` exactly when `(α_i | μ) = 0`. -/
theorem rootLatticeReflection_eq_self_iff {I : Type*} (C : CartanDatum I) (i : I)
    (μ : I →₀ ℤ) :
    C.rootLatticeReflection i μ = μ ↔ RootDatum.pairing (RootDatum.rootLattice C) i μ = 0 := by
  have key : (RootDatum.rootLattice C).pairing i μ = (C.d i : ℤ) * C.simpleCoroot i μ := by
    induction μ using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]; ring
    | single l n =>
      rw [C.simpleCoroot_single]
      simp only [RootDatum.rootLattice, LatticeDatum.pairing_mk, liftAddHom_apply_single,
        zmultiplesHom_apply, smul_eq_mul]
      linear_combination (-n) * C.symm i l
  have hd : (C.d i : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos i).ne'
  rw [key, C.rootLatticeReflection_apply, sub_eq_self, single_eq_zero, mul_eq_zero]
  exact ⟨Or.inr, fun h => h.resolve_left hd⟩

/-- The pairing with a simple coroot is the corresponding coordinate of the weight of an element
of the root lattice. -/
theorem simpleCoroot_eq_toWeight {I : Type*} [Fintype I] (C : CartanDatum I) (i : I)
    (β : I →₀ ℤ) : C.simpleCoroot i β = C.toWeight β i := by
  simp [simpleCoroot, toWeight, simpleRoot, Finsupp.liftAddHom_apply, Finsupp.sum_fintype,
    Finset.sum_apply]

/-- The reflections of the root lattice and the simple reflections of the weight lattice are
intertwined by the map that sends an element of the root lattice to its weight: they are the
same action of the Weyl group on the two lattices. -/
theorem toWeight_rootLatticeReflection {I : Type*} [Fintype I] (C : CartanDatum I) (i : I)
    (β : I →₀ ℤ) :
    C.toWeight (C.rootLatticeReflection i β) = C.simpleReflection i (C.toWeight β) := by
  classical
  funext l
  rw [C.rootLatticeReflection_apply, simpleCoroot_eq_toWeight]
  simp only [toWeight, simpleReflection, simpleRoot, Finset.sum_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finsupp.coe_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The product of a word on the root lattice and the composite of the simple reflections of
the weight lattice along the same word are intertwined by the weight map: a word spells the
same element of the Weyl group on both lattices. -/
theorem toWeight_wordProd {I : Type*} [Fintype I] (C : CartanDatum I) (w : List I)
    (β : I →₀ ℤ) :
    C.toWeight (C.wordProd w β) =
      (w.foldr (fun i f => C.simpleReflection i ∘ f) id) (C.toWeight β) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [wordProd_cons, AddMonoidHom.comp_apply, toWeight_rootLatticeReflection, ih]
    rfl

/-- The empty word spells the identity and a one-letter word spells its simple reflection. -/
theorem wordProd_nil_singleton {I : Type*} (C : CartanDatum I) (i : I) :
    C.wordProd [] = AddMonoidHom.id (I →₀ ℤ) ∧ C.wordProd [i] = C.rootLatticeReflection i :=
  ⟨rfl, AddMonoidHom.comp_id _⟩

/-- The product of a concatenation of two words is the composite of their products, the second
word acting first. -/
theorem wordProd_append_apply {I : Type*} (C : CartanDatum I) (u w : List I) (μ : I →₀ ℤ) :
    C.wordProd (u ++ w) μ = C.wordProd u (C.wordProd w μ) := by
  rw [C.wordProd_append, AddMonoidHom.comp_apply]

/-- The reversed word spells the inverse element of the Weyl group. -/
theorem wordProd_reverse_wordProd {I : Type*} (C : CartanDatum I) (w : List I) (μ : I →₀ ℤ) :
    C.wordProd w.reverse (C.wordProd w μ) = μ := by
  induction w generalizing μ with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, C.wordProd_append, AddMonoidHom.comp_apply, C.wordProd_cons,
      C.wordProd_cons, AddMonoidHom.comp_apply, C.wordProd_nil, AddMonoidHom.id_apply,
      AddMonoidHom.comp_apply, C.rootLatticeReflection_rootLatticeReflection, ih]

/-- Two longest words have the same length. -/
theorem isLongestWord_length_eq {I : Type*} (C : CartanDatum I) {w w' : List I}
    (h : C.IsLongestWord w) (h' : C.IsLongestWord w') : w.length = w'.length :=
  le_antisymm (h'.2 w h.1) (h.2 w' h'.1)

/-- A word with a repeated letter is not reduced. -/
theorem not_isReducedWord_repeat {I : Type*} (C : CartanDatum I) (i : I) :
    ¬ C.IsReducedWord [i, i] :=
  C.not_isReducedWord_of_adjacent [] i []

/-- The root of the first letter of a word is the simple root of that letter. -/
theorem wordRoot_first {I : Type*} (C : CartanDatum I) (i : I) (w : List I) :
    C.wordRoot (i :: w) ⟨0, Nat.succ_pos _⟩ = single i 1 :=
  C.wordRoot_zero i w

/-! ### Reduced words and positive roots -/

/-- The image of a simple root under a word is a combination of simple roots with all
coefficients `≥ 0` or all coefficients `≤ 0`. -/
theorem wordProd_single_nonneg_or_nonpos {I : Type*} (C : CartanDatum I) (x : List I) (i : I) :
    0 ≤ C.wordProd x (single i 1) ∨ C.wordProd x (single i 1) ≤ 0 :=
  C.wordProd_single_nonneg_or_nonpos x i

/-- A reduced word followed by a letter `i` is reduced exactly when the word sends the simple
root `α_i` to a combination of simple roots with coefficients `≥ 0`. -/
theorem isReducedWord_append_singleton_iff {I : Type*} (C : CartanDatum I) {u : List I}
    (hu : C.IsReducedWord u) (i : I) :
    C.IsReducedWord (u ++ [i]) ↔ 0 ≤ C.wordProd u (single i 1) := by
  refine ⟨fun h => C.wordProd_single_nonneg hu i fun v hv => ?_,
    IsReducedWord.append_singleton C hu i⟩
  have h1 := h v hv
  simp only [List.length_append, List.length_cons, List.length_nil] at h1
  omega

/-- The roots of a reduced word are positive: not zero, with coefficients `≥ 0`. -/
theorem wordRoot_pos_of_isReducedWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsReducedWord w) (r : Fin w.length) : 0 ≤ C.wordRoot w r ∧ C.wordRoot w r ≠ 0 :=
  ⟨IsReducedWord.wordRoot_nonneg C hw r, C.wordRoot_ne_zero w r⟩

/-- If `i :: u` is reduced, the simple root `α_i` is not a root of the word `u`. -/
theorem wordRoot_ne_single_of_isReducedWord_cons {I : Type*} (C : CartanDatum I) {i : I}
    {u : List I} (h : C.IsReducedWord (i :: u)) (r : Fin u.length) :
    C.wordRoot u r ≠ single i 1 :=
  IsReducedWord.wordRoot_ne_single C h r

/-- A longest reduced word sends every simple root to a combination of simple roots with
coefficients `≤ 0`. -/
theorem wordProd_single_nonpos_of_isLongestWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsLongestWord w) (j : I) : C.wordProd w (single j 1) ≤ 0 :=
  IsLongestWord.wordProd_single_nonpos C hw j

/-- Every simple root is a root of a longest reduced word. -/
theorem exists_wordRoot_eq_single_of_isLongestWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsLongestWord w) (j : I) : ∃ r : Fin w.length, C.wordRoot w r = single j 1 :=
  IsLongestWord.exists_wordRoot_eq_single C hw j

/-- The roots of a reduced word are pairwise distinct. -/
theorem wordRoot_injective_of_isReducedWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsReducedWord w) : Function.Injective (C.wordRoot w) :=
  IsReducedWord.wordRoot_injective C hw

/-- The roots of a word that is not reduced need not be distinct: in the word `[i, i, i]` the
first and the third root are both the simple root `α_i`. -/
theorem wordRoot_repeat_eq {I : Type*} (C : CartanDatum I) (i : I) :
    C.wordRoot [i, i, i] ⟨0, by simp⟩ = single i 1 ∧
      C.wordRoot [i, i, i] ⟨2, by simp⟩ = single i 1 := by
  refine ⟨C.wordRoot_zero i [i, i], ?_⟩
  change C.wordProd [i, i] (single i 1) = single i 1
  rw [wordProd_cons_cons_self, wordProd_nil, AddMonoidHom.id_apply]

/-- Convexity of the order of the roots of a reduced word: if the sum of the roots at the
positions `r < s` is the root at the position `m`, then `m` lies strictly between `r` and
`s`. -/
theorem wordRoot_convex_of_isReducedWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsReducedWord w) {r s m : Fin w.length} (hrs : r < s)
    (h : C.wordRoot w r + C.wordRoot w s = C.wordRoot w m) : r < m ∧ m < s :=
  IsReducedWord.lt_and_lt_of_wordRoot_add_eq C hw hrs h

/-- The roots of a longest reduced word are exactly the positive roots, a positive root being
the image of a simple root under a word that is a combination of simple roots with coefficients
`≥ 0`. -/
theorem range_wordRoot_of_isLongestWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsLongestWord w) :
    Set.range (C.wordRoot w) =
      {β | 0 ≤ β ∧ ∃ (x : List I) (i : I), C.wordProd x (single i 1) = β} :=
  IsLongestWord.range_wordRoot C hw

/-- The number of positive roots is the length of a longest reduced word. -/
theorem ncard_positive_roots_of_isLongestWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsLongestWord w) :
    Set.ncard {β | 0 ≤ β ∧ ∃ (x : List I) (i : I), C.wordProd x (single i 1) = β} =
      w.length := by
  rw [← IsLongestWord.range_wordRoot C hw,
    Set.ncard_range_of_injective (IsReducedWord.wordRoot_injective C hw.1),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The roots of a Cartan datum, in the coordinates of `CartanDatum.roots`, are the images of the
simple roots under the words in the simple reflections of the root lattice: the reflections of
this file and the chains of simple reflections by which the roots are defined give the same
set. -/
theorem mem_roots_iff_exists_wordProd {I : Type*} [Fintype I] (C : CartanDatum I) (β : I → ℤ) :
    β ∈ C.roots ↔ ∃ (x : List I) (i : I), ⇑(C.wordProd x (single i 1)) = β := by
  classical
  constructor
  · rintro ⟨α, ⟨i, hi1, hi0⟩, h⟩
    induction h with
    | refl =>
      refine ⟨[], i, ?_⟩
      funext j
      rw [wordProd_nil, AddMonoidHom.id_apply, single_apply]
      by_cases hj : i = j
      · rw [if_pos hj, ← hj, hi1]
      · rw [if_neg hj, hi0 j (Ne.symm hj)]
    | tail _ hbc ih =>
      obtain ⟨x, i', rfl⟩ := ih
      obtain ⟨j, hj, hne⟩ := hbc
      refine ⟨j :: x, i', ?_⟩
      funext l
      rw [wordProd_cons, AddMonoidHom.comp_apply, rootLatticeReflection_apply,
        simpleCoroot_eq_toWeight, Finsupp.sub_apply, single_apply]
      by_cases hl : j = l
      · rw [if_pos hl, ← hl, hj]
      · rw [if_neg hl, sub_zero, hne l (Ne.symm hl)]
  · rintro ⟨x, i, rfl⟩
    induction x with
    | nil =>
      refine ⟨_, ⟨i, ?_, fun j hj => ?_⟩, Relation.ReflTransGen.refl⟩
      · rw [wordProd_nil, AddMonoidHom.id_apply, single_eq_same]
      · rw [wordProd_nil, AddMonoidHom.id_apply, single_apply, if_neg (Ne.symm hj)]
    | cons j x ih =>
      obtain ⟨α, hα, h⟩ := ih
      refine ⟨α, hα, h.tail ⟨j, ?_, fun l hl => ?_⟩⟩
      · rw [wordProd_cons, AddMonoidHom.comp_apply, rootLatticeReflection_apply,
          simpleCoroot_eq_toWeight, Finsupp.sub_apply, single_eq_same]
      · rw [wordProd_cons, AddMonoidHom.comp_apply, rootLatticeReflection_apply,
          Finsupp.sub_apply, single_apply, if_neg (Ne.symm hl), sub_zero]

/-- The root attached to a letter of a word is a root of the Cartan datum. -/
theorem wordRoot_mem_roots {I : Type*} [Fintype I] (C : CartanDatum I) (w : List I)
    (r : Fin w.length) : ⇑(C.wordRoot w r) ∈ C.roots :=
  (mem_roots_iff_exists_wordProd C _).mpr ⟨w.take r, w.get r, rfl⟩

/-- The roots of a longest reduced word are exactly the positive roots of the Cartan datum, in
the coordinates of `CartanDatum.positiveRoots`. -/
theorem image_range_wordRoot_of_isLongestWord {I : Type*} [Fintype I] (C : CartanDatum I)
    {w : List I} (hw : C.IsLongestWord w) :
    (fun β : I →₀ ℤ => ⇑β) '' Set.range (C.wordRoot w) = C.positiveRoots := by
  rw [IsLongestWord.range_wordRoot C hw]
  ext β
  constructor
  · rintro ⟨μ, ⟨hμ, x, i, rfl⟩, rfl⟩
    exact ⟨(mem_roots_iff_exists_wordProd C _).mpr ⟨x, i, rfl⟩, fun j => hμ j⟩
  · rintro ⟨hβ, hpos⟩
    obtain ⟨x, i, rfl⟩ := (mem_roots_iff_exists_wordProd C β).mp hβ
    exact ⟨_, ⟨fun j => hpos j, x, i, rfl⟩, rfl⟩

/-- The last root of a longest reduced word is a simple root. -/
theorem exists_wordRoot_last_eq_single_of_isLongestWord {I : Type*} (C : CartanDatum I)
    {w : List I} (hw : C.IsLongestWord w) (r : Fin w.length) (hr : (r : ℕ) + 1 = w.length) :
    ∃ j : I, C.wordRoot w r = single j 1 :=
  IsLongestWord.exists_wordRoot_eq_single_of_last C hw r hr

/-- A reduced word has at most as many letters as there are positive roots, when a longest
reduced word exists. -/
theorem length_le_ncard_positive_roots_of_isReducedWord {I : Type*} (C : CartanDatum I)
    {u w : List I} (hu : C.IsReducedWord u) (hw : C.IsLongestWord w) :
    u.length ≤
      Set.ncard {β | 0 ≤ β ∧ ∃ (x : List I) (i : I), C.wordProd x (single i 1) = β} := by
  rw [ncard_positive_roots_of_isLongestWord C hw]
  exact hw.2 u hu

/-- A word that sends every simple root to a combination of simple roots with coefficients
`≥ 0` spells the identity. -/
theorem wordProd_eq_id_of_forall_nonneg {I : Type*} (C : CartanDatum I) (x : List I)
    (h : ∀ j, 0 ≤ C.wordProd x (single j 1)) : C.wordProd x = AddMonoidHom.id _ :=
  C.wordProd_eq_id_of_forall_nonneg x h

/-- All longest reduced words spell the same element, the longest element of the Weyl group. -/
theorem wordProd_eq_of_isLongestWord {I : Type*} (C : CartanDatum I) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') : C.wordProd w = C.wordProd w' :=
  IsLongestWord.wordProd_eq C hw hw'

/-- The longest element of the Weyl group is an involution. -/
theorem wordProd_wordProd_of_isLongestWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsLongestWord w) (μ : I →₀ ℤ) : C.wordProd w (C.wordProd w μ) = μ :=
  IsLongestWord.wordProd_wordProd C hw μ

/-- A Cartan datum with a longest reduced word has a finite index set. -/
theorem finite_of_isLongestWord {I : Type*} (C : CartanDatum I) {w : List I}
    (hw : C.IsLongestWord w) : Finite I :=
  IsLongestWord.finite C hw

/-- A Cartan datum on a finite index set has a longest reduced word exactly when it is of
finite type, that is, when its invariant form is positive definite. -/
theorem exists_isLongestWord_iff_isFiniteType {I : Type*} [Fintype I] (C : CartanDatum I) :
    (∃ w : List I, C.IsLongestWord w) ↔ C.IsFiniteType :=
  C.exists_isLongestWord_iff

/-- In finite type a reduced word has at most as many letters as there are positive roots. -/
theorem length_le_ncard_positive_roots_of_isFiniteType {I : Type*} [Fintype I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {u : List I} (hu : C.IsReducedWord u) :
    u.length ≤
      Set.ncard {β | 0 ≤ β ∧ ∃ (x : List I) (i : I), C.wordProd x (single i 1) = β} := by
  obtain ⟨w, hw⟩ := (exists_isLongestWord_iff_isFiniteType C).mpr hC
  exact length_le_ncard_positive_roots_of_isReducedWord C hu hw

/-! ### Type `A_n`: the Weyl group acts by permutations -/

/-- In type `A_n` the simple reflections are the transpositions `(i, i + 1)`: there is an
additive map `φ` of the root lattice to `ℤ^{n+1}` with `φ α_i = e_i - e_{i+1}`, and under it the
reflection `s_i` exchanges the coordinates `i` and `i + 1`. -/
theorem typeA_exists_rootLatticeReflection_eq_swap (n : ℕ) :
    ∃ φ : (Fin n →₀ ℤ) →+ (Fin (n + 1) → ℤ),
      (∀ i, φ (single i 1) = Pi.single i.castSucc 1 - Pi.single i.succ 1) ∧
      ∀ (i : Fin n) (μ : Fin n →₀ ℤ),
        φ ((typeA n).rootLatticeReflection i μ) = φ μ ∘ Equiv.swap i.castSucc i.succ := by
  have hφ : ∀ i, Finsupp.liftAddHom (fun i : Fin n => zmultiplesHom (Fin (n + 1) → ℤ)
      (Pi.single i.castSucc 1 - Pi.single i.succ 1)) (single i 1) =
      Pi.single i.castSucc 1 - Pi.single i.succ 1 := fun i => by simp
  exact ⟨_, hφ, typeA_rootLatticeReflection_eq_swap n _ hφ⟩

/-- In type `A_n`, under an additive map `φ` of the root lattice to `ℤ^{n+1}` with
`φ α_i = e_i - e_{i+1}`, the product of a word `[i_1, …, i_r]` permutes the coordinates by the
product `π` of the transpositions `(i_k, i_k + 1)` of its letters: the coordinate `k` of the
image is the coordinate `π⁻¹ k`. -/
theorem typeA_wordProd_eq_perm (n : ℕ) (φ : (Fin n →₀ ℤ) →+ (Fin (n + 1) → ℤ))
    (hφ : ∀ i, φ (single i 1) = Pi.single i.castSucc 1 - Pi.single i.succ 1)
    (w : List (Fin n)) (μ : Fin n →₀ ℤ) :
    φ ((typeA n).wordProd w μ) =
      φ μ ∘ ⇑((w.map fun i : Fin n => Equiv.swap i.castSucc i.succ).prod)⁻¹ :=
  CartanDatum.typeA_wordProd_eq_perm n φ hφ w μ

/-! ### The reduced words of Mathlib's Coxeter systems -/

/-- The reduced words of a Coxeter system and those of a Cartan datum agree as soon as two
words spell the same element in the one exactly when they do in the other. -/
theorem isReducedWord_iff_isReduced {I W : Type*} [Group W] {M : CoxeterMatrix I}
    (cs : CoxeterSystem M W) (C : CartanDatum I)
    (h : ∀ u v : List I, C.wordProd u = C.wordProd v ↔ cs.wordProd u = cs.wordProd v)
    (w : List I) : C.IsReducedWord w ↔ cs.IsReduced w := by
  constructor
  · intro hw
    obtain ⟨u, hu, hu'⟩ := cs.exists_isReduced (cs.wordProd w)
    refine le_antisymm (cs.length_wordProd_le w) ?_
    rw [hu', hu]
    exact hw u ((h u w).2 hu'.symm)
  · intro hw u hu
    rw [← hw, ← (h u w).1 hu]
    exact cs.length_wordProd_le u

/-- In type `A_n` two words have the same product on the root lattice exactly when they spell
the same permutation. -/
theorem typeA_wordProd_eq_iff (n : ℕ) (u v : List (Fin n)) :
    (typeA n).wordProd u = (typeA n).wordProd v ↔
      (Equiv.Perm.coxeterSystem n).wordProd u = (Equiv.Perm.coxeterSystem n).wordProd v := by
  obtain ⟨φ, hφ, -⟩ := typeA_exists_rootLatticeReflection_eq_swap n
  have hπ : ∀ w : List (Fin n), (w.map fun i : Fin n => Equiv.swap i.castSucc i.succ).prod =
      (Equiv.Perm.coxeterSystem n).wordProd w := fun w => by
    simp only [CoxeterSystem.wordProd]
    exact congrArg List.prod
      (List.map_congr_left fun i _ => (Equiv.Perm.coxeterSystem_simple n i).symm)
  have hinj : Function.Injective φ := by
    let ψ : (Fin (n + 1) → ℤ) → Fin n → ℤ := fun f j =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => (k : ℕ) ≤ j), f k
    have hψ : ∀ μ j, ψ (φ μ) j = μ j := by
      intro μ j
      induction μ using Finsupp.induction_linear with
      | zero => simp [ψ]
      | add f g hf hg => simp only [ψ, map_add, Pi.add_apply, Finset.sum_add_distrib] at *; simp [hf, hg]
      | single i c =>
        rw [← Finsupp.smul_single_one i c, map_zsmul, hφ]
        simp only [ψ, Pi.smul_apply, Pi.sub_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
          Finset.sum_pi_single', Finset.mem_filter, Finset.mem_univ, true_and,
          Finsupp.smul_apply, Finsupp.single_apply, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
        split_ifs <;> simp <;> omega
    intro a b hab
    ext j
    rw [← hψ a j, ← hψ b j, hab]
  rw [← hπ u, ← hπ v]
  constructor
  · intro h
    have key : ∀ i : Fin n, ∀ k, φ (single i 1) ((((u.map fun i : Fin n =>
        Equiv.swap i.castSucc i.succ).prod)⁻¹ : Equiv.Perm _) k) = φ (single i 1) ((((v.map fun i : Fin n =>
        Equiv.swap i.castSucc i.succ).prod)⁻¹ : Equiv.Perm _) k) := by
      intro i k
      have := congrFun (((typeA_wordProd_eq_perm n φ hφ u (single i 1)).symm.trans
        (by rw [h])).trans (typeA_wordProd_eq_perm n φ hφ v (single i 1))) k
      exact this
    refine inv_injective (Equiv.ext fun k => ?_)
    by_contra hne
    set a := (((u.map fun i : Fin n => Equiv.swap i.castSucc i.succ).prod)⁻¹ : Equiv.Perm _) k
    set b := (((v.map fun i : Fin n => Equiv.swap i.castSucc i.succ).prod)⁻¹ : Equiv.Perm _) k
    have hv : (a : ℕ) ≠ b := fun e => hne (Fin.ext e)
    have hlt : min (a : ℕ) b < n := by have := a.isLt; have := b.isLt; omega
    have h1 := key ⟨min (a : ℕ) b, hlt⟩ k
    rw [hφ] at h1
    simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h1
    change (if (a : ℕ) = _ then (1 : ℤ) else 0) - _ = (if (b : ℕ) = _ then (1 : ℤ) else 0) - _ at h1
    split_ifs at h1 <;> omega
  · intro h
    refine AddMonoidHom.ext fun μ => ?_
    apply hinj
    rw [typeA_wordProd_eq_perm n φ hφ u, typeA_wordProd_eq_perm n φ hφ v, h]

/-- In type `A_n` the reduced words are the reduced words of the symmetric group as a Coxeter
system. -/
theorem typeA_isReducedWord_iff_isReduced (n : ℕ) (w : List (Fin n)) :
    (typeA n).IsReducedWord w ↔ (Equiv.Perm.coxeterSystem n).IsReduced w :=
  isReducedWord_iff_isReduced _ _ (typeA_wordProd_eq_iff n) w

/-! ### Type `A₁` -/

/-- In type `A₁` the empty word and the one-letter word are reduced. -/
theorem typeA1_isReducedWord : (typeA 1).IsReducedWord [] ∧ (typeA 1).IsReducedWord [0] :=
  ⟨isReducedWord_nil _, isReducedWord_singleton _ 0⟩

/-- In type `A₁` the one-letter word is the longest reduced word. -/
theorem typeA1_isLongestWord : (typeA 1).IsLongestWord [0] := by
  refine (isReducedWord_singleton _ 0).isLongestWord _ fun u => ?_
  induction u with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons i u ih =>
    obtain ⟨u', hlen, hprod⟩ := ih
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rcases u' with _ | ⟨j, u'⟩
    · exact ⟨[0], by simp, by rw [wordProd_cons, wordProd_cons, hprod]⟩
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      have hu' : u' = [] := by
        simp only [List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hu'
      exact ⟨[], by simp, by
        rw [wordProd_cons, ← hprod, ← wordProd_cons, wordProd_cons_cons_self]⟩

/-- The empty word is not a longest word in type `A₁`. -/
theorem typeA1_nil_not_longest : ¬ (typeA 1).IsLongestWord [] := by
  intro h
  have := h.2 [0] (isReducedWord_singleton _ 0)
  simp at this

/-- The word `[0, 0]` is not a longest word in type `A₁`, although no reduced word is longer:
it is not reduced. -/
theorem typeA1_repeat_not_longest : ¬ (typeA 1).IsLongestWord [0, 0] :=
  fun h => not_isReducedWord_repeat _ 0 h.1

/-! ### Type `A₂` -/

/-- The braid relation `s_0 s_1 s_0 = s_1 s_0 s_1` of type `A₂`. -/
theorem typeA2_braid : (typeA 2).wordProd [0, 1, 0] = (typeA 2).wordProd [1, 0, 1] :=
  wordProd_eq_of_evalWord_eq _ (by decide) (by decide)

/-- In type `A₂` the word `[0, 1, 0]` is a longest reduced word. -/
theorem typeA2_isLongestWord : (typeA 2).IsLongestWord [0, 1, 0] :=
  isLongestWord_of_forall _ _ (isReducedWord_of_forall _ _ (by decide)) (by decide)

/-- In type `A₂` the word `[1, 0, 1]` is a longest reduced word. -/
theorem typeA2_isLongestWord' : (typeA 2).IsLongestWord [1, 0, 1] :=
  isLongestWord_of_forall _ _ (isReducedWord_of_forall _ _ (by decide)) (by decide)

/-- In type `A₂` the longest reduced words are exactly `[0, 1, 0]` and `[1, 0, 1]`. -/
theorem typeA2_isLongestWord_iff (w : List (Fin 2)) :
    (typeA 2).IsLongestWord w ↔ w = [0, 1, 0] ∨ w = [1, 0, 1] := by
  constructor
  · intro hw
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp
      (isLongestWord_length_eq (typeA 2) hw typeA2_isLongestWord)
    have hab : a ≠ b := by
      rintro rfl
      exact (typeA 2).not_isReducedWord_of_adjacent [] a [c] hw.1
    have hbc : b ≠ c := by
      rintro rfl
      exact (typeA 2).not_isReducedWord_of_adjacent [a] b [] hw.1
    have key : ∀ a b c : Fin 2, a ≠ b → b ≠ c →
        ([a, b, c] = [0, 1, 0] ∨ [a, b, c] = [1, 0, 1]) := by decide
    exact key a b c hab hbc
  · rintro (rfl | rfl)
    · exact typeA2_isLongestWord
    · exact typeA2_isLongestWord'

/-- In type `A₂` the word `[0, 1]` is reduced but not a longest word. -/
theorem typeA2_reduced_not_longest :
    (typeA 2).IsReducedWord [0, 1] ∧ ¬ (typeA 2).IsLongestWord [0, 1] := by
  refine ⟨isReducedWord_of_forall _ _ (by decide), fun h => ?_⟩
  have := h.2 [0, 1, 0] typeA2_isLongestWord.1
  simp at this

/-- In type `A₂` the word `[0, 1, 0, 1]` is not reduced: it has the product of `[1, 0]`. -/
theorem typeA2_not_reduced : ¬ (typeA 2).IsReducedWord [0, 1, 0, 1] := by
  intro h
  have := h [1, 0] (wordProd_eq_of_evalWord_eq _ (by decide) (by decide))
  simp at this

/-- The roots of the word `[0, 1, 0]` in type `A₂` are `α_0`, `α_0 + α_1`, `α_1`: the three
positive roots. -/
theorem typeA2_wordRoot :
    (typeA 2).wordRoot [0, 1, 0] ⟨0, by decide⟩ = single 0 1 ∧
      (typeA 2).wordRoot [0, 1, 0] ⟨1, by decide⟩ = single 0 1 + single 1 1 ∧
      (typeA 2).wordRoot [0, 1, 0] ⟨2, by decide⟩ = single 1 1 := by
  refine ⟨by simp [wordRoot], ?_, ?_⟩
  · have h := wordProd_single_one (typeA 2) [0]
    have e : evalWord (typeA 2) [0] (0, 1) = (1, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  · have h := wordProd_single_zero (typeA 2) [0, 1]
    have e : evalWord (typeA 2) [0, 1] (1, 0) = (0, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h

/-- The last letter of a word acts first, and the order matters: in type `A₂`,
`s_0 s_1 α_0 = s_0 (α_0 + α_1) = α_1` while `s_1 s_0 α_0 = s_1 (-α_0) = -α_0 - α_1`. -/
theorem typeA2_wordProd_order :
    (typeA 2).wordProd [0, 1] (single 0 1) = single 1 1 ∧
      (typeA 2).wordProd [1, 0] (single 0 1) = single 0 (-1) + single 1 (-1) := by
  constructor
  · have h := wordProd_single_zero (typeA 2) [0, 1]
    have e : evalWord (typeA 2) [0, 1] (1, 0) = (0, 1) := by decide
    rw [e] at h
    simpa using h
  · have h := wordProd_single_zero (typeA 2) [1, 0]
    have e : evalWord (typeA 2) [1, 0] (1, 0) = (-1, -1) := by decide
    rwa [e] at h

/-- In type `A₂` the longest element `s_0 s_1 s_0` sends `α_0` to `-α_1` and `α_1` to `-α_0`:
it is not `-1`. -/
theorem typeA2_wordProd_longest :
    (typeA 2).wordProd [0, 1, 0] (single 0 1) = single 1 (-1) ∧
      (typeA 2).wordProd [0, 1, 0] (single 1 1) = single 0 (-1) := by
  constructor
  · have h := wordProd_single_zero (typeA 2) [0, 1, 0]
    have e : evalWord (typeA 2) [0, 1, 0] (1, 0) = (0, -1) := by decide
    rw [e] at h
    simpa using h
  · have h := wordProd_single_one (typeA 2) [0, 1, 0]
    have e : evalWord (typeA 2) [0, 1, 0] (0, 1) = (-1, 0) := by decide
    rw [e] at h
    simpa using h

/-! ### Type `A₃` -/

/-- Reflections of simple roots that are not joined in the Dynkin diagram commute, those of
joined simple roots do not: in type `A₃` the reflections `s_0` and `s_2` commute, while `s_0`
and `s_1` do not. -/
theorem typeA3_rootLatticeReflection_comm :
    ((typeA 3).rootLatticeReflection 0).comp ((typeA 3).rootLatticeReflection 2) =
        ((typeA 3).rootLatticeReflection 2).comp ((typeA 3).rootLatticeReflection 0) ∧
      ((typeA 3).rootLatticeReflection 0).comp ((typeA 3).rootLatticeReflection 1) ≠
        ((typeA 3).rootLatticeReflection 1).comp ((typeA 3).rootLatticeReflection 0) := by
  have e01 : (typeA 3).cartan 0 1 = -1 := by decide
  have e10 : (typeA 3).cartan 1 0 = -1 := by decide
  have e02 : (typeA 3).cartan 0 2 = 0 := by decide
  have e20 : (typeA 3).cartan 2 0 = 0 := by decide
  constructor
  · apply Finsupp.addHom_ext
    intro j n
    simp only [AddMonoidHom.comp_apply, rootLatticeReflection_apply, map_sub, simpleCoroot_single,
      e02, e20, mul_zero, single_zero, sub_zero]
    exact sub_right_comm _ _ _
  · intro h
    have h1 := DFunLike.congr_fun (DFunLike.congr_fun h (single 1 1)) 1
    simp only [AddMonoidHom.comp_apply, rootLatticeReflection_apply, map_sub, simpleCoroot_single,
      e01, e10, (typeA 3).cartan_diag] at h1
    simp at h1

/-! ### Type `B₂` -/

/-- In type `B₂` the reflection of the short simple root `α_0` sends the long simple root
`α_1` to `2 α_0 + α_1`, and the reflection of `α_1` sends `α_0` to `α_0 + α_1`. -/
theorem typeB2_rootLatticeReflection :
    typeB2.rootLatticeReflection 0 (single 1 1) = single 0 2 + single 1 1 ∧
      typeB2.rootLatticeReflection 1 (single 0 1) = single 0 1 + single 1 1 := by
  constructor
  · have h := rootLatticeReflection_zero typeB2 0 1
    have e : typeB2.cartan 0 1 = -2 := by decide
    rw [e] at h
    simpa using h
  · have h := rootLatticeReflection_one typeB2 1 0
    have e : typeB2.cartan 1 0 = -1 := by decide
    rw [e] at h
    simpa using h

/-- The last letter of a word acts first: in type `B₂`, `s_0 s_1 α_0 = α_0 + α_1` while
`s_1 s_0 α_0 = -α_0 - α_1`. -/
theorem typeB2_wordProd_order :
    typeB2.wordProd [0, 1] (single 0 1) = single 0 1 + single 1 1 ∧
      typeB2.wordProd [1, 0] (single 0 1) = single 0 (-1) + single 1 (-1) := by
  constructor
  · have h := wordProd_single_zero typeB2 [0, 1]
    have e : evalWord typeB2 [0, 1] (1, 0) = (1, 1) := by decide
    rwa [e] at h
  · have h := wordProd_single_zero typeB2 [1, 0]
    have e : evalWord typeB2 [1, 0] (1, 0) = (-1, -1) := by decide
    rwa [e] at h

/-- In type `B₂` the word `[0, 1, 0, 1]` is a longest reduced word. -/
theorem typeB2_isLongestWord : typeB2.IsLongestWord [0, 1, 0, 1] :=
  isLongestWord_of_forall _ _ (isReducedWord_of_forall _ _ (by decide)) (by decide)

/-- In type `B₂` the word `[0, 1, 0]`, a longest word of type `A₂`, is reduced but not
longest. -/
theorem typeB2_reduced_not_longest :
    typeB2.IsReducedWord [0, 1, 0] ∧ ¬ typeB2.IsLongestWord [0, 1, 0] := by
  refine ⟨isReducedWord_of_forall _ _ (by decide), fun h => ?_⟩
  have := h.2 [0, 1, 0, 1] typeB2_isLongestWord.1
  simp at this

/-- The roots of the word `[0, 1, 0, 1]` in type `B₂` are `α_0`, `2 α_0 + α_1`, `α_0 + α_1`,
`α_1`: the four positive roots. -/
theorem typeB2_wordRoot :
    typeB2.wordRoot [0, 1, 0, 1] ⟨0, by decide⟩ = single 0 1 ∧
      typeB2.wordRoot [0, 1, 0, 1] ⟨1, by decide⟩ = single 0 2 + single 1 1 ∧
      typeB2.wordRoot [0, 1, 0, 1] ⟨2, by decide⟩ = single 0 1 + single 1 1 ∧
      typeB2.wordRoot [0, 1, 0, 1] ⟨3, by decide⟩ = single 1 1 := by
  refine ⟨by simp [wordRoot], ?_, ?_, ?_⟩
  · have h := wordProd_single_one typeB2 [0]
    have e : evalWord typeB2 [0] (0, 1) = (2, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  · have h := wordProd_single_zero typeB2 [0, 1]
    have e : evalWord typeB2 [0, 1] (1, 0) = (1, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  · have h := wordProd_single_one typeB2 [0, 1, 0]
    have e : evalWord typeB2 [0, 1, 0] (0, 1) = (0, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h

/-! ### Type `G₂` -/

/-- In type `G₂` the word `[0, 1, 0, 1, 0, 1]` is a longest reduced word. -/
theorem typeG2_isLongestWord : typeG2.IsLongestWord [0, 1, 0, 1, 0, 1] :=
  isLongestWord_of_forall _ _ (isReducedWord_of_forall _ _ (by decide +kernel))
    (by decide +kernel)

/-- The roots of the first three positions of the word `[0, 1, 0, 1, 0, 1]` in type `G₂`, with
`α_0` short and `α_1` long, are `α_0`, `3 α_0 + α_1`, `2 α_0 + α_1`. -/
theorem typeG2_wordRoot :
    typeG2.wordRoot [0, 1, 0, 1, 0, 1] ⟨0, by decide⟩ = single 0 1 ∧
      typeG2.wordRoot [0, 1, 0, 1, 0, 1] ⟨1, by decide⟩ = single 0 3 + single 1 1 ∧
      typeG2.wordRoot [0, 1, 0, 1, 0, 1] ⟨2, by decide⟩ = single 0 2 + single 1 1 := by
  refine ⟨by simp [wordRoot], ?_, ?_⟩
  · have h := wordProd_single_one typeG2 [0]
    have e : evalWord typeG2 [0] (0, 1) = (3, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  · have h := wordProd_single_zero typeG2 [0, 1]
    have e : evalWord typeG2 [0, 1] (1, 0) = (2, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h

/-- The roots of the last three positions of the word `[0, 1, 0, 1, 0, 1]` in type `G₂` are
`3 α_0 + 2 α_1`, `α_0 + α_1`, `α_1`: with the first three, the six positive roots. -/
theorem typeG2_wordRoot_last :
    typeG2.wordRoot [0, 1, 0, 1, 0, 1] ⟨3, by decide⟩ = single 0 3 + single 1 2 ∧
      typeG2.wordRoot [0, 1, 0, 1, 0, 1] ⟨4, by decide⟩ = single 0 1 + single 1 1 ∧
      typeG2.wordRoot [0, 1, 0, 1, 0, 1] ⟨5, by decide⟩ = single 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := wordProd_single_one typeG2 [0, 1, 0]
    have e : evalWord typeG2 [0, 1, 0] (0, 1) = (3, 2) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  · have h := wordProd_single_zero typeG2 [0, 1, 0, 1]
    have e : evalWord typeG2 [0, 1, 0, 1] (1, 0) = (1, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h
  · have h := wordProd_single_one typeG2 [0, 1, 0, 1, 0]
    have e : evalWord typeG2 [0, 1, 0, 1, 0] (0, 1) = (0, 1) := by decide
    rw [e] at h
    simpa [wordRoot] using h

/-- In type `G₂` the reflection of the short simple root `α_0` sends the long simple root `α_1`
to `3 α_0 + α_1`, and the reflection of `α_1` sends `α_0` to `α_0 + α_1`. -/
theorem typeG2_rootLatticeReflection :
    typeG2.rootLatticeReflection 0 (single 1 1) = single 0 3 + single 1 1 ∧
      typeG2.rootLatticeReflection 1 (single 0 1) = single 0 1 + single 1 1 := by
  constructor
  · have h := rootLatticeReflection_zero typeG2 0 1
    have e : typeG2.cartan 0 1 = -3 := by decide
    rw [e] at h
    simpa using h
  · have h := rootLatticeReflection_one typeG2 1 0
    have e : typeG2.cartan 1 0 = -1 := by decide
    rw [e] at h
    simpa using h

/-- In type `G₂` the longest element `(s_0 s_1)³` acts on the root lattice by `-1`. -/
theorem typeG2_wordProd_longest (μ : Fin 2 →₀ ℤ) :
    typeG2.wordProd [0, 1, 0, 1, 0, 1] μ = -μ := by
  have h0 := wordProd_single_zero typeG2 [0, 1, 0, 1, 0, 1]
  have h1 := wordProd_single_one typeG2 [0, 1, 0, 1, 0, 1]
  have e0 : evalWord typeG2 [0, 1, 0, 1, 0, 1] (1, 0) = (-1, 0) := by decide
  have e1 : evalWord typeG2 [0, 1, 0, 1, 0, 1] (0, 1) = (0, -1) := by decide
  rw [e0] at h0
  rw [e1] at h1
  have key : ∀ j : Fin 2, typeG2.wordProd [0, 1, 0, 1, 0, 1] (single j 1) = -single j 1 := by
    intro j
    fin_cases j
    · simpa using h0
    · simpa using h1
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, hf, hg, neg_add]
  | single j n =>
    have hn : single j n = n • single j (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hn, map_zsmul, key, smul_neg]

/-! ### Affine type `A₁⁽¹⁾`: no longest word -/

/-- The alternating word sends `α_0` to `(n + 1) α_0 + n α_1` or `n α_0 + (n + 1) α_1`. -/
theorem affineA1_evalWord_alternating (n : ℕ) :
    evalWord affineA1 (alternating n) (1, 0) =
      if n % 2 = 0 then ((n : ℤ) + 1, (n : ℤ)) else ((n : ℤ), (n : ℤ) + 1) :=
  CartanDatum.affineA1_evalWord_alternating n

/-- In affine type `A₁⁽¹⁾` a word of length `m` moves `α_0` to a combination of height at most
`2 m + 1` in absolute value, the difference of whose coefficients is `±1`. -/
theorem affineA1_evalWord_bound (w : List (Fin 2)) :
    |(evalWord affineA1 w (1, 0)).1 - (evalWord affineA1 w (1, 0)).2| = 1 ∧
      |(evalWord affineA1 w (1, 0)).1 + (evalWord affineA1 w (1, 0)).2| ≤ 2 * w.length + 1 :=
  CartanDatum.affineA1_evalWord_bound w

/-- In affine type `A₁⁽¹⁾` the alternating words are reduced. -/
theorem affineA1_isReducedWord_alternating (n : ℕ) :
    affineA1.IsReducedWord (alternating n) :=
  CartanDatum.affineA1_isReducedWord_alternating n

/-- Affine type `A₁⁽¹⁾` has no longest reduced word: its Weyl group is infinite. -/
theorem affineA1_no_longest : ¬ ∃ w : List (Fin 2), affineA1.IsLongestWord w :=
  not_exists_isLongestWord_affineA1

/-- In affine type `A₁⁽¹⁾` both simple reflections fix `α_0 + α_1`, a non-zero vector of the
root lattice; `s_0` sends `α_1` to `2 α_0 + α_1`. -/
theorem affineA1_rootLatticeReflection :
    (∀ i, affineA1.rootLatticeReflection i (single 0 1 + single 1 1) =
        single 0 1 + single 1 1) ∧
      affineA1.rootLatticeReflection 0 (single 1 1) = single 0 2 + single 1 1 := by
  have e01 : affineA1.cartan 0 1 = -2 := by decide
  have e10 : affineA1.cartan 1 0 = -2 := by decide
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · have h := rootLatticeReflection_zero affineA1 1 1
      rw [e01] at h
      simpa using h
    · have h := rootLatticeReflection_one affineA1 1 1
      rw [e10] at h
      simpa using h
  · have h := rootLatticeReflection_zero affineA1 0 1
    rw [e01] at h
    simpa using h

end ReducedWordSanity

end CartanDatum

end QuantumGroup
