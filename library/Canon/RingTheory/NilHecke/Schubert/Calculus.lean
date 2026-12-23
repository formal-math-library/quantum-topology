import Canon.RingTheory.NilHecke.Schubert.Header
import Mathlib.GroupTheory.Perm.Sign

/-!
# First properties of the divided differences attached to permutations

This file settles those clauses of `MvPolynomial.Schubert` which need nothing beyond the
definitions. On the side of permutations: the chosen word is reduced and multiplies to its
permutation, and length zero characterises the identity. On the side of operators: the identity
acts as the identity, an adjacent transposition acts as its divided difference, every operator is
linear over the symmetric polynomials, and the common kernel of the divided differences consists
of symmetric polynomials.

Two conditional statements close the file. The word property yields the product rule for a pair of
permutations; the product rule, combined with additivity of length at the longest element, yields
the action of the operators on Schubert polynomials.
-/

noncomputable section

open Equiv MvPolynomial

namespace MvPolynomial.Schubert

section Length

variable (n : ℕ)

/-- Each permutation is the product of its chosen word, and that word is reduced. -/
theorem hWordSpec : HWordSpec n := fun τ => Perm.reducedWord_spec n τ

/-- The adjacent transpositions generate: any permutation is the product of a word in them. -/
theorem exists_word (τ : Perm (Fin (n + 1))) :
    ∃ s : List (Fin n), (s.map (Perm.coxeterGen n)).prod = τ :=
  ⟨Perm.reducedWord n τ, (hWordSpec n τ).2⟩

/-- A word with `k` letters multiplies to a permutation of length at most `k`. -/
theorem coxeterLength_le (s : List (Fin n)) :
    Perm.coxeterLength n (s.map (Perm.coxeterGen n)).prod ≤ s.length := by
  have hs : s.length ∈ {k | ∃ t : List (Fin n), t.length = k ∧
      (t.map (Perm.coxeterGen n)).prod = (s.map (Perm.coxeterGen n)).prod} := ⟨s, rfl, rfl⟩
  have hinf := Nat.sInf_le hs
  exact hinf

/-- The number of letters of the chosen word is the length of the permutation. -/
theorem length_reducedWord (τ : Perm (Fin (n + 1))) :
    (Perm.reducedWord n τ).length = Perm.coxeterLength n τ := by
  have hs := hWordSpec n τ
  have hred : Perm.coxeterLength n ((Perm.reducedWord n τ).map (Perm.coxeterGen n)).prod =
      (Perm.reducedWord n τ).length := hs.1
  exact hred.symm.trans (congrArg (Perm.coxeterLength n) hs.2)

/-- The length of a permutation is attained by one of its words. -/
theorem exists_word_length (τ : Perm (Fin (n + 1))) :
    ∃ s : List (Fin n), s.length = Perm.coxeterLength n τ ∧
      (s.map (Perm.coxeterGen n)).prod = τ :=
  ⟨Perm.reducedWord n τ, length_reducedWord n τ, (hWordSpec n τ).2⟩

/-- The length of the identity vanishes. -/
theorem coxeterLength_one :
    Perm.coxeterLength n (1 : Perm (Fin (n + 1))) = 0 :=
  Nat.le_zero.mp (coxeterLength_le n [])

/-- The word chosen for the identity has no letters. -/
theorem reducedWord_one :
    Perm.reducedWord n (1 : Perm (Fin (n + 1))) = [] :=
  List.eq_nil_of_length_eq_zero ((length_reducedWord n 1).trans (coxeterLength_one n))

/-- A permutation of length zero is the identity. -/
theorem hLenZero : HLenZero n := by
  intro τ hτ
  have hempty : Perm.reducedWord n τ = [] :=
    List.eq_nil_of_length_eq_zero ((length_reducedWord n τ).trans hτ)
  have hp := (hWordSpec n τ).2
  rw [hempty] at hp
  exact hp.symm

/-- Adjacent transpositions are nontrivial permutations. -/
theorem coxeterGen_ne_one (a : Fin n) : Perm.coxeterGen n a ≠ 1 := by
  intro htriv
  have hval : (Perm.coxeterGen n a) a.castSucc = a.castSucc := by
    rw [htriv, Perm.one_apply]
  rw [Perm.coxeterGen_eq_swap, swap_apply_left] at hval
  exact (Fin.castSucc_lt_succ (i := a)).ne' hval

/-- An adjacent transposition determines its index. -/
theorem coxeterGen_injective :
    Function.Injective (Perm.coxeterGen n) := by
  intro a b hab
  have hval : (Perm.coxeterGen n a) a.castSucc = (Perm.coxeterGen n b) a.castSucc := by
    rw [hab]
  rw [Perm.coxeterGen_eq_swap, Perm.coxeterGen_eq_swap, swap_apply_left, swap_apply_def] at hval
  split_ifs at hval with hsame hnext
  · exact Fin.castSucc_injective n hsame
  · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hval hnext
    omega
  · exact absurd hval (Fin.castSucc_lt_succ (i := a)).ne'

/-- Adjacent transpositions are of length one. -/
theorem coxeterLength_coxeterGen (a : Fin n) :
    Perm.coxeterLength n (Perm.coxeterGen n a) = 1 := by
  have hupper : Perm.coxeterLength n (Perm.coxeterGen n a) ≤ 1 := by
    simpa using coxeterLength_le n [a]
  refine le_antisymm hupper (Nat.one_le_iff_ne_zero.mpr fun hz => ?_)
  exact coxeterGen_ne_one n a (hLenZero n _ hz)

/-- The word chosen for an adjacent transposition consists of its index alone. -/
theorem reducedWord_coxeterGen (a : Fin n) :
    Perm.reducedWord n (Perm.coxeterGen n a) = [a] := by
  have hone : (Perm.reducedWord n (Perm.coxeterGen n a)).length = 1 :=
    (length_reducedWord n (Perm.coxeterGen n a)).trans (coxeterLength_coxeterGen n a)
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hone
  have hp := (hWordSpec n (Perm.coxeterGen n a)).2
  rw [hb] at hp
  have hba : Perm.coxeterGen n b = Perm.coxeterGen n a := by simpa using hp
  rw [hb, coxeterGen_injective n hba]

/-- No permutation is longer than the longest element. -/
theorem coxeterLength_le_longestElement (τ : Perm (Fin (n + 1))) :
    Perm.coxeterLength n τ ≤ Perm.coxeterLength n (Perm.longestElement n) := by
  have htop := Classical.choose_spec (Finite.exists_max (Perm.coxeterLength n))
  exact htop τ

end Length

variable (A : Type*) [CommRing A] [IsDomain A] (r : ℕ)

/-- Multiplying a Demazure operator by its denominator gives the antisymmetrised polynomial. -/
theorem demazure_spec (a : Fin r) (f : MvPolynomial (Fin (r + 1)) A) :
    (X a.succ - X a.castSucc) * demazure A a f = f - rename (Perm.coxeterGen r a) f :=
  mul_demazure_eq_sub_rename A a f

/-- Any polynomial solving the equation of the Demazure operator is its value. -/
theorem demazure_unique (a : Fin r) (f g : MvPolynomial (Fin (r + 1)) A)
    (hg : (X a.succ - X a.castSucc) * g = f - rename (Perm.coxeterGen r a) f) :
    demazure A a f = g := by
  have hden : (X a.succ - X a.castSucc : MvPolynomial (Fin (r + 1)) A) ≠ 0 := by
    intro hz
    have hX := sub_eq_zero.1 hz
    exact (Fin.castSucc_lt_succ (i := a)).ne' (X_injective hX)
  exact mul_left_cancel₀ hden ((demazure_spec A r a f).trans hg.symm)

/-- Any polynomial solving the equation of the divided difference is its value. -/
theorem divDiff_eq (a : Fin r) (f g : MvPolynomial (Fin (r + 1)) A)
    (hg : (X a.castSucc - X a.succ) * g = f - rename (Perm.coxeterGen r a) f) :
    divDiff A a f = g := by
  have hden : (X a.castSucc - X a.succ : MvPolynomial (Fin (r + 1)) A) ≠ 0 := by
    intro hz
    have hX := sub_eq_zero.1 hz
    exact (Fin.castSucc_lt_succ (i := a)).ne (X_injective hX)
  refine mul_left_cancel₀ hden ?_
  rw [mul_divDiff_eq_sub_rename, hg, Perm.coxeterGen_eq_swap]

omit [IsDomain A] in
/-- Invariance under the adjacent transpositions is enough for a polynomial to be symmetric. -/
theorem mem_symmetricSubalgebra_of_coxeterGen (f : MvPolynomial (Fin (r + 1)) A)
    (hinv : ∀ a : Fin r, rename (Perm.coxeterGen r a) f = f) :
    f ∈ symmetricSubalgebra (Fin (r + 1)) A := by
  -- Invariance passes to products of words, letter by letter.
  have hword : ∀ s : List (Fin r), rename (s.map (Perm.coxeterGen r)).prod f = f := by
    intro s
    induction s with
    | nil => simp
    | cons a s hs =>
      rw [List.map_cons, List.prod_cons, Perm.coe_mul, ← rename_rename, hs, hinv]
  exact fun τ => by
    obtain ⟨s, rfl⟩ := exists_word r τ
    exact hword s

/-- The common kernel of the divided differences contains only symmetric polynomials. -/
theorem hKer : HKer A r := by
  intro f hf
  refine mem_symmetricSubalgebra_of_coxeterGen A r f fun a => ?_
  have hdiff := mul_divDiff_eq_sub_rename A a f
  rw [hf a, mul_zero] at hdiff
  exact (sub_eq_zero.mp hdiff.symm).symm

/-- Symmetric factors can be pulled out of the operator of any permutation. -/
theorem hLin : HLin A r := by
  intro τ c f
  -- The same holds for the composite of divided differences along any word.
  have hword : ∀ s : List (Fin r),
      ((s.map (divDiff A)).prod : Module.End A (MvPolynomial (Fin (r + 1)) A))
          ((c : MvPolynomial (Fin (r + 1)) A) * f) =
        (c : MvPolynomial (Fin (r + 1)) A) *
          ((s.map (divDiff A)).prod : Module.End A (MvPolynomial (Fin (r + 1)) A)) f := by
    intro s
    induction s with
    | nil => simp
    | cons a s hs =>
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Module.End.mul_apply, hs]
      exact (divDiffSymmLinear A a).map_smul c
        (((s.map (divDiff A)).prod : Module.End A (MvPolynomial (Fin (r + 1)) A)) f)
  exact hword (Perm.reducedWord r τ)

/-- The identity permutation acts trivially. -/
theorem hOne : HOne A r := by
  have hempty := reducedWord_one r
  simp [HOne, divDiffOfPerm, hempty]

/-- The identity permutation acts trivially, stated as an equation of operators. -/
theorem divDiffOfPerm_one :
    divDiffOfPerm A (1 : Perm (Fin (r + 1))) = 1 :=
  hOne A r

/-- Adjacent transpositions act by the divided differences. -/
theorem hGen : HGen A r := by
  intro a
  simp [divDiffOfPerm, reducedWord_coxeterGen]

/-- Adjacent transpositions act by the divided differences, stated for a single index. -/
theorem divDiffOfPerm_coxeterGen (a : Fin r) :
    divDiffOfPerm A (Perm.coxeterGen r a) = divDiff A a :=
  hGen A r a

/-- The product rule is the word property applied to two chosen words in succession. -/
theorem stepMul : StepMul A r := by
  intro hs hw σ τ
  have happ := hw (Perm.reducedWord r σ ++ Perm.reducedWord r τ)
  simpa only [divDiffOfPerm, length_reducedWord, List.length_append, List.map_append,
    List.prod_append, (hs σ).2, (hs τ).2] using happ

/-- Operators send Schubert polynomials to Schubert polynomials or to zero, granted the product
rule and the additivity of length at the longest element. -/
theorem stepTrans : StepTrans A r := by
  intro htop hmul σ τ
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = τ⁻¹ * Perm.longestElement r := ⟨_, rfl⟩
  have hcompl : (τ * σ⁻¹)⁻¹ * Perm.longestElement r = σ * ρ := by
    rw [hρ, mul_inv_rev, inv_inv, mul_assoc]
  have hτ := htop.2 τ
  have hτσ := htop.2 (τ * σ⁻¹)
  rw [← hρ] at hτ
  rw [hcompl] at hτσ
  -- Passing to complements turns one length condition into the other.
  have hiff :
      Perm.coxeterLength r (τ * σ⁻¹) + Perm.coxeterLength r σ = Perm.coxeterLength r τ ↔
        Perm.coxeterLength r (σ * ρ) = Perm.coxeterLength r σ + Perm.coxeterLength r ρ := by
    constructor <;> intro hlen <;> omega
  simp only [hiff]
  rw [schubertPolynomial_eq_stair, schubertPolynomial_eq_stair]
  rw [← hρ, hcompl, ← Module.End.mul_apply, hmul]
  split_ifs <;> rfl

end MvPolynomial.Schubert
