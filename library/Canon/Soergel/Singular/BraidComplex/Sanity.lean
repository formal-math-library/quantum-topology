import Canon.Lemmas.Braid.Geometric
import Canon.Lemmas.Checks.Soergel.SingularFree
import Canon.Lemmas.FurtherTheory.Soergel.BimodulePoint
import Canon.Lemmas.Soergel.Singular.BraidInvariant
import Canon.Lemmas.Soergel.Singular.ExtendScalars
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.AdicImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.OpenComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernExistence
import Canon.Soergel.Singular.BraidComplex
import Canon.Soergel.Singular.BraidComplex.Witnesses.Uncoloured
import Canon.Soergel.Singular.Crossing.Sanity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Defs

/-!
# Tests for complexes of coloured braid words

The colours travel with the strands; a letter gives the complex of its crossing with the other
strands acting alike on both sides; a word gives the tensor product in the order of the word.  The
strands can be followed through every word, and the differential of `σ₁²` is computed.  Over a field
that contains the `ℓ`-adic integers, the complex of a word consists of the `ℓ`-adic cohomology of the
quotient stacks of webs.
-/

namespace Soergel.BraidComplexSanity

open Singular Braid.BraidGroup TensorProduct

variable {n : ℕ}

/-- The strand that starts in the slot `s` carries its colour to the slot in which it ends. -/
theorem endColours_strandPerm (w : List (Fin (n - 1) × Bool)) (μ : Fin n → ℕ) (s : Fin n) :
    endColours w μ (Braid.strandPerm w s) = μ s := by
  induction w generalizing μ s with
  | nil => rfl
  | cons l w ih =>
    rw [Braid.strandPerm_cons, Equiv.Perm.mul_apply]
    refine (ih (μ ∘ adjSwap n l.1) (adjSwap n l.1 s)).trans ?_
    exact congrArg μ (Equiv.swap_apply_self _ _ s)

/-- In a closable word the slots of one cycle have one colour. -/
theorem colour_eq_of_sameCycle {w : List (Fin (n - 1) × Bool)} {μ : Fin n → ℕ}
    (h : endColours w μ = μ) {s t : Fin n} (hst : (Braid.strandPerm w).SameCycle s t) :
    μ t = μ s := by
  obtain ⟨r, hr⟩ := hst
  have key : ∀ x, μ (Braid.strandPerm w x) = μ x := fun x => by
    rw [← congrFun h (Braid.strandPerm w x), endColours_strandPerm]
  have hpow : ∀ (r : ℤ) x, μ ((Braid.strandPerm w ^ r) x) = μ x := fun r => by
    induction r using Int.induction_on with
    | zero => exact fun x => rfl
    | succ r ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, key]
    | pred r ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      exact (key _).symm.trans (by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply])
  rw [← hr, hpow]

/-- The colours after a product of words are those after the second from those after the first. -/
theorem endColours_append (u v : List (Fin (n - 1) × Bool)) (μ : Fin n → ℕ) :
    endColours (u ++ v) μ = endColours v (endColours u μ) := by
  induction u generalizing μ with
  | nil => rfl
  | cons l u ih => exact ih _

/-- Two colours are exchanged by one crossing of either sign, so that word is not closable, and
restored by a second one. -/
theorem endColours_two_strands (e e' : Bool) :
    endColours [((0 : Fin (2 - 1)), e)] ![1, 2] = ![2, 1] ∧
      endColours [((0 : Fin (2 - 1)), e)] ![1, 2] ≠ ![1, 2] ∧
      endColours [((0 : Fin (2 - 1)), e), ((0 : Fin (2 - 1)), e')] ![1, 2] = ![1, 2] := by
  have h1 : endColours [((0 : Fin (2 - 1)), e)] ![1, 2] = ![2, 1] := by
    funext s
    fin_cases s <;> rfl
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    exact fun h => absurd (congrFun h 0) (by decide)
  · funext s
    fin_cases s <;> rfl

/-- A word whose slots all have one colour is closable. -/
theorem endColours_const (w : List (Fin (n - 1) × Bool)) (a : ℕ) :
    endColours w (fun _ => a) = fun _ => a := by
  induction w with
  | nil => rfl
  | cons l w ih => exact ih

/-- Three colours: the first letter acts first. -/
theorem endColours_example :
    endColours (n := 3) [(0, true), (1, false)] ![2, 1, 3] = ![1, 3, 2] := by
  decide

noncomputable section

variable (k : Type) [CommRing k]

/-- The degrees of the variables: the sum of the roots of a slot has degree two, their product
twice the colour. -/
theorem colourWeight_top_bottom (μ : Fin n → ℕ) (s : Fin n) (h : 1 ≤ μ s) :
    colourWeight μ ⟨s, ⟨μ s - 1, by omega⟩⟩ = 2 ∧
      colourWeight μ ⟨s, ⟨0, h⟩⟩ = 2 * (μ s : ℤ) := by
  simp only [colourWeight, Nat.cast_sub h, Nat.cast_one, Nat.cast_zero]
  omega

/-- A strand outside the crossing acts alike from both sides. -/
theorem other_strand_alike (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) (s : Fin n)
    (h : s ≠ lo n j) (h' : s ≠ hi n j) (r : Fin (μ s))
    (t : (letterComplex μ j k e).carrier) :
    (letterComplex μ j k e).xl ⟨s, r⟩ t =
      (letterComplex μ j k e).xr
        ⟨s, Fin.cast (by simp [adjSwap_apply_of_ne j h h']) r⟩ t := by
  change GradedBimoduleComplex.extendedOp _ _ (leftStrandVar μ j ⟨s, r⟩) t =
    GradedBimoduleComplex.extendedOp _ _ (rightStrandVar μ j _) t
  rw [leftStrandVar, rightStrandVar, dif_neg h, dif_neg h', dif_neg h, dif_neg h']
  rfl

/-- The left variables of the lower slot act through the first left block of the crossing, and
the right variables of that slot through the first right block. -/
theorem crossing_slots (μ : Fin n → ℕ) (j : Fin (n - 1)) (r : Fin (μ (lo n j)))
    (m : (positiveCrossing k (μ (lo n j)) (μ (hi n j))).carrier)
    (p : MvPolynomial (OtherVar μ j) k) :
    (letterComplex μ j k true).xl ⟨lo n j, r⟩ (m ⊗ₜ[k] p) =
        ((positiveCrossing k (μ (lo n j)) (μ (hi n j))).xl (.inl r) m ⊗ₜ[k] p :
          (positiveCrossing k (μ (lo n j)) (μ (hi n j))).carrier ⊗[k] _) ∧
      ∀ s : Fin ((μ ∘ adjSwap n j) (lo n j)),
        (letterComplex μ j k true).xr ⟨lo n j, s⟩ (m ⊗ₜ[k] p) =
          ((positiveCrossing k (μ (lo n j)) (μ (hi n j))).xr
              (.inl (Fin.cast (colour_swap_lo μ j) s)) m ⊗ₜ[k] p :
            (positiveCrossing k (μ (lo n j)) (μ (hi n j))).carrier ⊗[k] _) := by
  refine ⟨?_, fun s => ?_⟩
  · change GradedBimoduleComplex.extendedOp _ _ (leftStrandVar μ j ⟨lo n j, r⟩) (m ⊗ₜ[k] p) = _
    rw [leftStrandVar, dif_pos rfl]
    rfl
  · change GradedBimoduleComplex.extendedOp _ _ (rightStrandVar μ j ⟨lo n j, s⟩) (m ⊗ₜ[k] p) = _
    rw [rightStrandVar, dif_pos rfl]
    rfl

/-- A generator of a positive letter lies in homological degree `-i`, that of a negative one in
degree `i`, with the internal degrees of the crossing. -/
theorem letter_gen_mem (μ : Fin n → ℕ) (j : Fin (n - 1)) {p h : ℤ}
    (m : (positiveCrossing k (μ (lo n j)) (μ (hi n j))).carrier) :
    (m ∈ (positiveCrossing k (μ (lo n j)) (μ (hi n j))).piece p h →
        (m ⊗ₜ[k] (1 : MvPolynomial (OtherVar μ j) k) :
          (positiveCrossing k (μ (lo n j)) (μ (hi n j))).carrier ⊗[k] _) ∈
          (letterComplex μ j k true).piece p h) ∧
      (m ∈ (negativeCrossing k (μ (lo n j)) (μ (hi n j))).piece p h →
        (m ⊗ₜ[k] (1 : MvPolynomial (OtherVar μ j) k) :
          (negativeCrossing k (μ (lo n j)) (μ (hi n j))).carrier ⊗[k] _) ∈
          (letterComplex μ j k false).piece p h) := by
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · change _ ∈ GradedBimoduleComplex.extendedPiece (positiveCrossing k _ _) _ p h
    exact Submodule.subset_span ⟨(p, h), m, 1, hm, by
      simp [MvPolynomial.mem_weightedHomogeneousSubmodule,
        MvPolynomial.isWeightedHomogeneous_one], rfl⟩
  · change _ ∈ GradedBimoduleComplex.extendedPiece (negativeCrossing k _ _) _ p h
    exact Submodule.subset_span ⟨(p, h), m, 1, hm, by
      simp [MvPolynomial.mem_weightedHomogeneousSubmodule,
        MvPolynomial.isWeightedHomogeneous_one], rfl⟩

/-- The differential of a letter is that of its crossing on the first factor. -/
theorem letter_d (μ : Fin n → ℕ) (j : Fin (n - 1))
    (m : (positiveCrossing k (μ (lo n j)) (μ (hi n j))).carrier)
    (p : MvPolynomial (OtherVar μ j) k) :
    (letterComplex μ j k true).d (m ⊗ₜ[k] p) =
        ((positiveCrossing k (μ (lo n j)) (μ (hi n j))).d m ⊗ₜ[k] p :
          (positiveCrossing k (μ (lo n j)) (μ (hi n j))).carrier ⊗[k] _) ∧
      (letterComplex μ j k false).d (m ⊗ₜ[k] p) =
        ((negativeCrossing k (μ (lo n j)) (μ (hi n j))).d m ⊗ₜ[k] p :
          (negativeCrossing k (μ (lo n j)) (μ (hi n j))).carrier ⊗[k] _) :=
  ⟨rfl, rfl⟩

open CrossingSanity

variable (μ : Fin n → ℕ) (j : Fin (n - 1))

/-- For the empty word one has bidegree zero and the two actions agree. -/
theorem empty_one :
    (1 : MvPolynomial (ColourVar μ) k) ∈ (braidComplex k μ []).piece 0 0 ∧
      ∀ x : ColourVar μ, (braidComplex k μ []).xl x = (braidComplex k μ []).xr x := by
  refine ⟨?_, fun x => rfl⟩
  change (1 : MvPolynomial (ColourVar μ) k) ∈
    if (0 : ℤ) = 0 then MvPolynomial.weightedHomogeneousSubmodule k (colourWeight μ) 0 else ⊥
  rw [if_pos rfl, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_one k _

/-- The generator of `M_i` in the complex of a letter. -/
def letterGenerator (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) :
    CrossingModule k (μ (lo n j)) (μ (hi n j)) ⊗[k] MvPolynomial (OtherVar μ j) k :=
  gen k (μ (lo n j)) (μ (hi n j)) i ⊗ₜ 1

/-- The generators of a positive letter. -/
theorem positive_letterGenerator_mem [Nontrivial k]
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) :
    letterGenerator k μ j i ∈ (letterComplex μ j k true).piece
      ((i : ℤ) * i + i - μ (lo n j) * μ (hi n j)) (-(i : ℤ)) :=
  GradedBimoduleComplex.tmul_one_mem_extendedPiece (positiveCrossing k _ _) _
    ((positive_generator_mem_iff k _ _ i _ _).mpr ⟨rfl, rfl⟩)

/-- The generators of a negative letter. -/
theorem negative_letterGenerator_mem [Nontrivial k]
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) :
    letterGenerator k μ j i ∈ (letterComplex μ j k false).piece
      ((i : ℤ) * i - i - μ (lo n j) * μ (hi n j)) (i : ℤ) :=
  GradedBimoduleComplex.tmul_one_mem_extendedPiece (negativeCrossing k _ _) _
    ((negative_generator_mem_iff k _ _ i _ _).mpr ⟨rfl, rfl⟩)

theorem letterGenerator_ne_zero [Nontrivial k]
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) : letterGenerator k μ j i ≠ 0 := by
  refine GradedBimoduleComplex.tmul_one_ne_zero (positiveCrossing k _ _) ?_
  intro h
  have := nontrivial_squareRing (k := k) (a := μ (lo n j)) (b := μ (hi n j)) (i := (i : ℕ))
    (by omega) (by omega)
  have h' : gen k (μ (lo n j)) (μ (hi n j)) i i = 0 := congrFun h i
  rw [gen, Pi.single_eq_same] at h'
  exact one_ne_zero h'

/-- A positive letter has nothing in positive homological degrees. -/
theorem positive_letter_piece_eq_bot {p h : ℤ} (hh : 0 < h) :
    (letterComplex μ j k true).piece p h = ⊥ := by
  refine GradedBimoduleComplex.extendedPiece_eq_bot (positiveCrossing k _ _) _ (fun q => ?_) p
  refine eq_bot_iff.mpr fun m hm => ?_
  exact funext fun i => (Internal.mem_placedPiece.mp hm i).2 (by omega)

/-- A negative letter has nothing in negative homological degrees. -/
theorem negative_letter_piece_eq_bot {p h : ℤ} (hh : h < 0) :
    (letterComplex μ j k false).piece p h = ⊥ := by
  refine GradedBimoduleComplex.extendedPiece_eq_bot (negativeCrossing k _ _) _ (fun q => ?_) p
  refine eq_bot_iff.mpr fun m hm => ?_
  exact funext fun i => (Internal.mem_placedPiece.mp hm i).2 (by omega)

/-- Two strands of colour one: a generator sends one to the difference of the variable of the
second slot at the start and that of the first slot at the end, the two ends of one strand. -/
theorem one_one_strand :
    (letterComplex (n := 2) ![1, 1] 0 k true).d (letterGenerator k ![1, 1] 0 1) =
      ((letterComplex (n := 2) ![1, 1] 0 k true).xl ⟨1, ⟨0, Nat.one_pos⟩⟩
          (letterGenerator k ![1, 1] 0 0) :
        CrossingModule k 1 1 ⊗[k] MvPolynomial (OtherVar (n := 2) ![1, 1] 0) k) -
        (letterComplex (n := 2) ![1, 1] 0 k true).xr ⟨0, ⟨0, Nat.one_pos⟩⟩
          (letterGenerator k ![1, 1] 0 0) :=
  (congrArg (fun m : CrossingModule k 1 1 =>
    m ⊗ₜ[k] (1 : MvPolynomial (OtherVar (n := 2) ![1, 1] 0) k))
      (positive_d_colour_one k 1 (0 : Fin 1))).trans (TensorProduct.sub_tmul _ _ _)

section Words

open Braid GradedBimoduleComplex

variable {k} {μ}

/-- The complex of a product of words is the tensor product of their complexes over the ring of the
colours in between. -/
theorem isIsomorphic_append (μ : Fin n → ℕ) (u v : List (Fin (n - 1) × Bool)) :
    IsIsomorphic (recolour (endColours_append u v μ) (braidComplex k μ (u ++ v)))
      ((braidComplex k μ u).tensor (braidComplex k (endColours u μ) v)) := by
  induction u generalizing μ with
  | nil => exact isIsomorphic_leftUnit _
  | cons l u ih =>
    refine IsIsomorphic.trans ?_ (isIsomorphic_assoc _ _ _)
    have h := (ih (μ ∘ adjSwap n l.1)).tensor (letterComplex μ l.1 k l.2)
    rwa [← recolour_tensor] at h

/-- The complex of a word is a free module over its right ring. So no derived tensor product is
needed for products of words. -/
theorem exists_equiv_finsupp (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) :
    ∃ (B : Type) (e : (braidComplex k μ w).carrier ≃ₗ[k]
        (B →₀ MvPolynomial (ColourVar (endColours w μ)) k)),
      ∀ x m, e ((braidComplex k μ w).xr x m) = (MvPolynomial.X x : MvPolynomial _ k) • e m :=
  Checks.SingularFree.rightFree_braidComplex μ w

/-- The complex of a word of one letter is that of the letter. -/
theorem isIsomorphic_singleton (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) :
    IsIsomorphic (braidComplex k μ [(j, e)]) (letterComplex μ j k e) :=
  isIsomorphic_rightUnit _

/-- A word of positive letters has nothing in positive homological degrees. -/
theorem positive_piece_eq_bot {w : List (Fin (n - 1) × Bool)} (hw : ∀ l ∈ w, l.2 = true)
    (p : ℤ) {h : ℤ} (hh : 0 < h) : (braidComplex k μ w).piece p h = ⊥ := by
  induction w generalizing μ p h with
  | nil => exact if_neg hh.ne'
  | cons l w ih =>
    obtain ⟨j, e⟩ := l
    obtain rfl : e = true := hw _ List.mem_cons_self
    exact tensor_piece_eq_bot _ _ (P := fun b => 0 < b) (fun b q _ => by omega)
      (fun a b hb => positive_letter_piece_eq_bot k μ j hb)
      (fun a b hb => ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)) a hb) hh

/-- A word of negative letters has nothing in negative homological degrees. -/
theorem negative_piece_eq_bot {w : List (Fin (n - 1) × Bool)} (hw : ∀ l ∈ w, l.2 = false)
    (p : ℤ) {h : ℤ} (hh : h < 0) : (braidComplex k μ w).piece p h = ⊥ := by
  induction w generalizing μ p h with
  | nil => exact if_neg hh.ne
  | cons l w ih =>
    obtain ⟨j, e⟩ := l
    obtain rfl : e = false := hw _ List.mem_cons_self
    exact tensor_piece_eq_bot _ _ (P := fun b => b < 0) (fun b q _ => by omega)
      (fun a b hb => negative_letter_piece_eq_bot k μ j hb)
      (fun a b hb => ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)) a hb) hh

/-- With all colours one, the complex of a word is the Rouquier complex of the word in the
normalisation of Elias and Khovanov, with internal degrees raised by one for each positive letter
and lowered by one for each negative letter. -/
theorem areHomotopyEquivalent_rouquierEK (w : List (Fin (n - 1) × Bool)) :
    AreHomotopyEquivalent (recolour (endColours_const w 1) (braidComplex k (fun _ => 1) w))
      (ofStrands ((rouquierEK k n w).shift
        ((w.countP fun l => l.2 = true) - (w.countP fun l => l.2 = false)) 0)) := by
  have hN : ∑ _a : Fin n, 1 = n := by simp
  have hmodel := isCableModel_one (k := k) hN w
  unfold IsCableModel at hmodel
  rw [cableBraid_unit] at hmodel
  rw [areHomotopyEquivalent_iff]
  refine (of_model hN (endColours_const w 1) _ _ _ hmodel).trans (HtpyEquiv.ofStrands ?_)
  refine (htpyEquiv_rouquierBraid_mk k n (flipLetters w)).trans ?_
  refine BimoduleComplex.HtpyEquiv.trans ?_ ((htpyEquiv_rouquierEK_shift w).shift _ _).symm
  refine ((BimoduleComplex.HtpyEquiv.shift_shift _ _ _ _ _ ?_ rfl).trans
    (BimoduleComplex.HtpyEquiv.shift_zero _)).symm
  rw [toAdd_exponentSum_mk]
  ring

/-- With all colours one, words of one braid have homotopy equivalent complexes; so a letter and its
inverse cancel. -/
theorem areHomotopyEquivalent_of_one {u v : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk u) = BraidGroup.mk n (FreeGroup.mk v)) :
    AreHomotopyEquivalent (recolour (endColours_const u 1) (braidComplex k (fun _ => 1) u))
      (recolour (endColours_const v 1) (braidComplex k (fun _ => 1) v)) := by
  have hN : ∑ _a : Fin n, 1 = n := by simp
  have hu := isCableModel_one (k := k) hN u
  have hv := isCableModel_one (k := k) hN v
  unfold IsCableModel at hu hv
  rw [cableBraid_unit] at hu hv
  rw [areHomotopyEquivalent_iff]
  refine (of_model hN (endColours_const u 1) _ _ _ hu).trans (HtpyEquiv.trans ?_
    (of_model hN (endColours_const v 1) _ _ _ hv).symm)
  rw [mk_flipLetters_eq_of_mk_eq h]
  exact HtpyEquiv.refl _

/-- Words of one braid end with the same colours. -/
theorem endColours_eq_of_mk_eq {u v : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk u) = BraidGroup.mk n (FreeGroup.mk v)) :
    endColours u μ = endColours v μ := by
  rw [← comp_slotsAfter_symm_eq_endColours, ← comp_slotsAfter_symm_eq_endColours,
    (slotsAfter_cableBraid_eq_of_mk_eq μ rfl h (Equiv.refl _)).1]

/-- **The complex of a braid**: over a field, words of one braid with positive colours have homotopy
equivalent complexes. -/
theorem areHomotopyEquivalent_of_mk_eq (K : Type) [Field K] (hμ : ∀ s, 1 ≤ μ s)
    {u v : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk u) = BraidGroup.mk n (FreeGroup.mk v)) :
    AreHomotopyEquivalent (recolour (endColours_eq_of_mk_eq h) (braidComplex K μ u))
      (braidComplex K μ v) := by
  rw [areHomotopyEquivalent_iff]
  exact htpyEquiv_braidComplex_of_mk_eq hμ h (endColours_eq_of_mk_eq h)

/-- On the complex of a word with all colours one, the variable of the slot in which a strand
starts and that of the slot in which it ends are homotopic. -/
theorem areHomotopic_strand (w : List (Fin (n - 1) × Bool)) (s : Fin n) :
    AreHomotopic (recolour (endColours_const w 1) (braidComplex k (fun _ : Fin n => 1) w))
      ((recolour (endColours_const w 1) (braidComplex k (fun _ => 1) w)).xl (slotVar s))
      ((recolour (endColours_const w 1) (braidComplex k (fun _ => 1) w)).xr
        (slotVar (strandPerm w s))) := by
  generalize endColours_const w 1 = h
  induction w generalizing s with
  | nil => exact areHomotopic_refl (regularGraded k (colourWeight fun _ : Fin n => 1)) _
  | cons l w ih =>
    rw [strandPerm_cons, Equiv.Perm.mul_apply]
    exact areHomotopic_recolour_tensor h _ _ (areHomotopic_letter l.1 l.2 s)
      (ih (adjSwap n l.1 s) h)

end Words

section TwoLetters

open FurtherTheory FurtherTheory.SingularSoergel GradedBimoduleComplex

/-- The variable at the start of the strand that has the given one at the end. -/
def startVar : ∀ (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)),
    ColourVar (endColours w μ) → ColourVar μ
  | _, [], x => x
  | μ, l :: w, x => ⟨adjSwap n l.1 (startVar (μ ∘ adjSwap n l.1) w x).1,
      (startVar (μ ∘ adjSwap n l.1) w x).2⟩

theorem strandPerm_startVar (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool))
    (x : ColourVar (endColours w μ)) : Braid.strandPerm w (startVar μ w x).1 = x.1 := by
  induction w generalizing μ with
  | nil => rfl
  | cons l w ih =>
    rw [Braid.strandPerm_cons, Equiv.Perm.mul_apply]
    exact (congrArg _ (Equiv.swap_apply_self _ _ _)).trans (ih (μ ∘ adjSwap n l.1) x)

/-- In the complex of a letter the two strands can change places. -/
theorem exists_isPoint_letter (μ : Fin n → ℕ) (j : Fin (n - 1)) (e : Bool) (z : ColourVar μ → k) :
    ∃ v : (letterComplex μ j k e).carrier →ₗ[k] k, (∃ t, v t = 1) ∧
      IsPoint (letterComplex μ j k e) z (fun x => z ⟨adjSwap n j x.1, x.2⟩) v := by
  obtain ⟨v, hv, h⟩ := exists_isPoint_crossing e (fun y : OtherVar μ j => colourWeight μ y.1)
    (Sum.elim (fun r => z ⟨lo n j, r⟩) fun r => z ⟨hi n j, r⟩) fun y => z y.1
  refine ⟨v, hv, (h.comap (leftStrandVar μ j) (rightStrandVar μ j) (weight_leftStrandVar μ j)
    (weight_rightStrandVar μ j)).congr ?_ ?_⟩
  · rintro ⟨s, r⟩
    by_cases h : s = lo n j
    · subst h
      simp [leftStrandVar]
    · by_cases h' : s = hi n j
      · subst h'
        simp [leftStrandVar, h]
      · simp [leftStrandVar, h, h']
  · have key : ∀ {s t : Fin n} (h : s = t) (r : Fin (μ s)),
        z ⟨t, r.cast (congrArg μ h)⟩ = z ⟨s, r⟩ := by
      rintro s _ rfl r
      rfl
    rintro ⟨s, r⟩
    by_cases h : s = lo n j
    · subst h
      simpa [rightStrandVar] using
        key (show adjSwap n j (lo n j) = hi n j from Equiv.swap_apply_left _ _) r
    · by_cases h' : s = hi n j
      · subst h'
        simpa [rightStrandVar, h] using
          key (show adjSwap n j (hi n j) = lo n j from Equiv.swap_apply_right _ _) r
      · simpa [rightStrandVar, h, h'] using key (adjSwap_apply_of_ne j h h') r

/-- **The strands go through the complex of a word**: any values of the variables at the start are
those of a point at which every strand has the same values at its end. -/
theorem exists_isPoint (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) (z : ColourVar μ → k) :
    ∃ v : (braidComplex k μ w).carrier →ₗ[k] k, (∃ t, v t = 1) ∧
      IsPoint (braidComplex k μ w) z (z ∘ startVar μ w) v := by
  induction w generalizing μ with
  | nil => exact ⟨_, ⟨(1 : MvPolynomial _ k), map_one (MvPolynomial.aeval z)⟩, isPoint_regular z⟩
  | cons l w ih =>
    obtain ⟨v, ⟨t, ht⟩, hv⟩ := exists_isPoint_letter k μ l.1 l.2 z
    obtain ⟨v', ⟨t', ht'⟩, hv'⟩ := ih (μ ∘ adjSwap n l.1) fun x => z ⟨adjSwap n l.1 x.1, x.2⟩
    obtain ⟨φ, hφ, hφ'⟩ := hv.exists_tensor hv' fun _ => rfl
    exact ⟨φ, ⟨_, (hφ' t t').trans (by rw [ht, ht', one_mul])⟩, hφ⟩

/-- The product of the generators of the terms `M_i` and `M_i'` of two positive letters. -/
def pairGenerator (μ : Fin n → ℕ) (j j' : Fin (n - 1))
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1))
    (i' : Fin (min ((μ ∘ adjSwap n j) (lo n j')) ((μ ∘ adjSwap n j) (hi n j')) + 1)) :
    (braidComplex k μ [(j, true), (j', true)]).carrier :=
  tmul (letterComplex μ j k true) (braidComplex k (μ ∘ adjSwap n j) [(j', true)])
    (letterGenerator k μ j i)
    (tmul (letterComplex (μ ∘ adjSwap n j) j' k true) (regularGraded k _)
      (letterGenerator k (μ ∘ adjSwap n j) j' i') (ofPoly k _ 1))

/-- The product of two generators lies in the sum of their bidegrees. -/
theorem pairGenerator_mem [Nontrivial k] (μ : Fin n → ℕ) (j j' : Fin (n - 1))
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1))
    (i' : Fin (min ((μ ∘ adjSwap n j) (lo n j')) ((μ ∘ adjSwap n j) (hi n j')) + 1)) :
    pairGenerator k μ j j' i i' ∈ (braidComplex k μ [(j, true), (j', true)]).piece
      (((i : ℤ) * i + i - μ (lo n j) * μ (hi n j)) +
        ((i' : ℤ) * i' + i' - (μ ∘ adjSwap n j) (lo n j') * (μ ∘ adjSwap n j) (hi n j')))
      (-(i : ℤ) - i') := by
  have h := tmul_mem_piece _ _ (positive_letterGenerator_mem k μ j i)
    (tmul_mem_piece _ _ (positive_letterGenerator_mem k (μ ∘ adjSwap n j) j' i')
      (ofPoly_one_mem (k := k)))
  rw [add_zero, add_zero, ← sub_eq_add_neg] at h
  exact h

/-- A positive letter has the origin, at which its generators are one. -/
theorem exists_letter_origin (μ : Fin n → ℕ) (j : Fin (n - 1))
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1)) :
    ∃ v : (letterComplex μ j k true).carrier →ₗ[k] k, v (letterGenerator k μ j i) = 1 ∧
      IsPoint (letterComplex μ j k true) (fun _ => 0) (fun _ => 0) v := by
  obtain ⟨P, hl, hr⟩ := exists_squareOrigin (k := k) i
  refine ⟨_, ?_, (((isPoint_positiveCrossing i P).extendScalars _ fun _ => 0).comap
    (leftStrandVar μ j) (rightStrandVar μ j) (weight_leftStrandVar μ j)
    (weight_rightStrandVar μ j)).congr (fun x => ?_) fun x => ?_⟩
  · show P (gen k _ _ i i) * MvPolynomial.aeval _ (1 : MvPolynomial _ k) = 1
    rw [gen, Pi.single_eq_same, map_one, map_one, one_mul]
  · rw [Function.comp_apply]
    rcases leftStrandVar μ j x with y | y
    exacts [hl y, rfl]
  · rw [Function.comp_apply]
    rcases rightStrandVar μ j x with y | y
    exacts [hr y, rfl]

/-- The product of two generators is not zero. -/
theorem pairGenerator_ne_zero [Nontrivial k] (μ : Fin n → ℕ) (j j' : Fin (n - 1))
    (i : Fin (min (μ (lo n j)) (μ (hi n j)) + 1))
    (i' : Fin (min ((μ ∘ adjSwap n j) (lo n j')) ((μ ∘ adjSwap n j) (hi n j')) + 1)) :
    pairGenerator k μ j j' i i' ≠ 0 := by
  obtain ⟨v, hv, hp⟩ := exists_letter_origin k μ j i
  obtain ⟨v', hv', hp'⟩ := exists_letter_origin k (μ ∘ adjSwap n j) j' i'
  obtain ⟨φ, hφ, hφ'⟩ := hp'.exists_tensor (isPoint_regular fun _ => 0) fun _ => rfl
  obtain ⟨ψ, -, hψ⟩ := hp.exists_tensor hφ fun _ => rfl
  intro h
  have h1 : ψ (pairGenerator k μ j j' i i') = 1 * (1 * 1) :=
    (hψ _ _).trans (congrArg₂ (· * ·) hv ((hφ' _ _).trans (congrArg₂ (· * ·) hv'
      (map_one (MvPolynomial.aeval fun _ => (0 : k))))))
  rw [one_mul, one_mul] at h1
  exact zero_ne_one ((map_zero ψ).symm.trans ((congrArg ψ h).symm.trans h1))

/-- On the term `M_1` of a crossing of colours one the two rings act alike. -/
theorem leftValue_eq_rightValue (x : Fin 1 ⊕ Fin 1) :
    leftValue k 1 1 1 x = rightValue k 1 1 1 x := by
  have h := squarePoly_relation k 1 1 1
  rcases x with r | r <;> obtain rfl := Subsingleton.elim r 0
  · simp [leftValue, rightValue, leftImage, squarePoly, monicOf]
  · have h0 := congrArg (fun P => P.coeff 0) h
    simp [squarePoly, monicOf] at h0
    simp [leftValue, rightValue, leftImage, squarePoly, monicOf, h0]

/-- The complex of `σ₁²` on two strands of colour one. -/
abbrev twoTwists := braidComplex k (fun _ : Fin 2 => 1) [(0, true), (0, true)]

/-- The generator of `M_i ⊗ M_i'` in the complex of `σ₁²`. -/
def twistGenerator (i i' : Fin (min 1 1 + 1)) : (twoTwists k).carrier :=
  pairGenerator k (fun _ : Fin 2 => 1) 0 0 i i'

/-- **The differential of a word of two letters**: in the complex of `σ₁²` the generator of the
lowest term goes to both neighbours, with opposite signs, by the difference of the second strand at
the end and the first at the start. -/
theorem twoTwists_d :
    (twoTwists k).d (twistGenerator k 1 1) =
      (twoTwists k).xr (slotVar 1) (twistGenerator k 0 1 - twistGenerator k 1 0) -
        (twoTwists k).xl (slotVar 0) (twistGenerator k 0 1 - twistGenerator k 1 0) := by
  let L : GradedBimoduleComplex k (colourWeight fun _ : Fin 2 => 1)
    (colourWeight fun _ : Fin 2 => 1) := letterComplex (fun _ : Fin 2 => 1) 0 k true
  let R := regularGraded k (colourWeight fun _ : Fin 2 => 1)
  let g : Fin (min 1 1 + 1) → L.carrier := fun i => letterGenerator k (fun _ : Fin 2 => 1) 0 i
  let F := L.tensor (L.tensor R)
  let q : Fin (min 1 1 + 1) → (L.tensor R).carrier := fun i => tmul L R (g i) (ofPoly k _ 1)
  let G : Fin (min 1 1 + 1) → Fin (min 1 1 + 1) → F.carrier := fun i i' =>
    tmul L (L.tensor R) (g i) (q i')
  have hd : L.d (g 1) = L.xr (slotVar 1) (g 0) - L.xl (slotVar 0) (g 0) := by
    change (positiveCrossing k 1 1).d (gen k 1 1 1) ⊗ₜ[k] _ =
      (((positiveCrossing k 1 1).xr (Sum.inr 0) (gen k 1 1 0) : CrossingModule k 1 1) ⊗ₜ[k]
          (1 : MvPolynomial (OtherVar (fun _ : Fin 2 => 1) 0) k)) -
        ((positiveCrossing k 1 1).xl (Sum.inl 0) (gen k 1 1 0) : CrossingModule k 1 1) ⊗ₜ[k]
          (1 : MvPolynomial (OtherVar (fun _ : Fin 2 => 1) 0) k)
    rw [← TensorProduct.sub_tmul]
    exact congrArg (fun m : CrossingModule k 1 1 =>
      m ⊗ₜ[k] (1 : MvPolynomial (OtherVar (fun _ : Fin 2 => 1) 0) k)) positiveD_inclOne_one
  have hsign : L.sign (g 1) = -g 1 := by
    refine (L.sign_of_mem (tmul_one_mem_extendedPiece
      (positiveCrossing k 1 1) _ (inclOne_mem _ _))).trans ?_
    show ((-1 : ℤ) : k) • g 1 = -g 1
    rw [Int.cast_neg, Int.cast_one, neg_one_smul]
  have hv : ∀ x : Fin 1 ⊕ Fin 1, (crossingMul k 1 1 fun i => leftValue k 1 1 i x) (gen k 1 1 1) =
      (crossingMul k 1 1 fun i => rightValue k 1 1 i x) (gen k 1 1 1) := fun x => funext fun i => by
    rcases (by decide : ∀ i : Fin (min 1 1 + 1), i = 0 ∨ i = 1) i with rfl | rfl
    · have h0 : gen k 1 1 1 0 = 0 := Pi.single_eq_of_ne (by decide) _
      exact (congrArg _ h0).trans ((mul_zero _).trans ((mul_zero _).symm.trans
        (congrArg _ h0.symm)))
    · exact congrArg (· * gen k 1 1 1 1) (leftValue_eq_rightValue k x)
  have hg : ∀ s, L.xl (slotVar s) (g 1) = L.xr (slotVar s) (g 1) := fun s => by
    let one : MvPolynomial (OtherVar (fun _ : Fin 2 => 1) 0) k := 1
    fin_cases s
    · exact congrArg (· ⊗ₜ[k] one) (hv (.inl 0))
    · exact congrArg (· ⊗ₜ[k] one) (hv (.inr 0))
  have h1 : ∀ (s : Fin 2) (l : L.carrier), F.xr (slotVar s) (tmul L (L.tensor R) l (q 1)) =
      tmul L (L.tensor R) (L.xr (slotVar s) l) (q 1) := fun s l => by
    rw [xr_tmul, tensor_xl_tmul, hg, xr_tmul]
    rfl
  have h2 : (L.tensor R).d (q 1) =
      (L.tensor R).xr (slotVar 1) (q 0) - (L.tensor R).xl (slotVar 0) (q 0) := by
    rw [tensor_d_tmul, regular_d, GradedBimoduleComplex.tmul_zero, add_zero, hd,
      GradedBimoduleComplex.sub_tmul, xr_tmul]
    rfl
  change F.d (G 1 1) = F.xr (slotVar 1) (G 0 1 - G 1 0) - F.xl (slotVar 0) (G 0 1 - G 1 0)
  rw [map_sub, map_sub, tensor_d_tmul, hsign, hd, h2, h1, GradedBimoduleComplex.sub_tmul,
    GradedBimoduleComplex.neg_tmul, GradedBimoduleComplex.tmul_sub, ← xr_tmul, ← hg]
  have h3 : ∀ i i', F.xl (slotVar 0) (G i i') =
      tmul L (L.tensor R) (L.xl (slotVar 0) (g i)) (q i') := fun _ _ => rfl
  have h4 : F.xr (slotVar 1) (G 1 0) =
      tmul L (L.tensor R) (g 1) ((L.tensor R).xr (slotVar 1) (q 0)) := rfl
  rw [h3, h3, h4]
  abel

end TwoLetters

section Cohomology

open CategoryTheory StatementNotions.EtaleCohomology WebsterWilliamson WebsterWilliamson.QuotientStack
  WebsterWilliamson.LevelWebs

universe u

variable {q F : Type} [Field q] [Fintype q] [Field F] [Algebra q F] [IsAlgClosure q F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : q)]
  [∀ S : QuotientStack q, HasExt.{u} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

/-- There are Chern classes for `ℓ`-adic cohomology. -/
example : Nonempty (ChernClasses.{u} q F ℓ) := nonempty_chernClasses q F ℓ

/-- The cohomology of the open webs is that of the constant sheaf: in each even degree the part with
this weight. -/
theorem nonempty_weightCohomology_equiv (c : ChernClasses.{u} q F ℓ)
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]
    {w : List (Fin (n - 1) × Bool)} (I : Levels μ w) {p : ℕ} (hp : Even p) :
    Nonempty ((Weil.RationalComplex.weightCohomology ((opened.web I).stack q) F E p p).obj
      (Weil.rankOneSheaf _ F 1) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        (c.cohomologyGrading (AlgebraicClosure ℚ_[ℓ]) 0).piece ((opened.web I).stack q) p) :=
  c.nonempty_weightCohomology_equiv_piece E _ (add_zero _) (by exact_mod_cast hp)

/-- **All colours**: the complex of a word is the total complex of the `ℓ`-adic cohomology of the
open webs that resolve its crossings.  Its differential is made of inverse and direct images.  The
variables at both ends act by the Chern classes of the strands there. -/
theorem exists_equiv_cohomology (c : ChernClasses.{u} q F ℓ) (K : Type) [Field K] [CharZero K]
    [Algebra ℤ_[ℓ] K] (μ : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)) :
    ∃ e : (braidComplex K μ w).carrier ≃ₗ[K]
        ∀ I : Levels μ w, (c.cohomologyTheory K 0).H ((opened.web I).stack q),
      (∀ m, e ((braidComplex K μ w).d m) =
        levelDiff (opened.letterMap (c.pivotImage K 0)) (e m)) ∧
      (∀ p b m, m ∈ (braidComplex K μ w).piece p b ↔ e m ∈
        levelPiece (fun I ↦ (c.cohomologyGrading K 0).piece ((opened.web I).stack q)) p b) ∧
      ∀ m I x, e m I = ringEquiv (c.cohomologyUnit K) I x →
        (∀ y, e ((braidComplex K μ w).xl y m) I =
          ringEquiv (c.cohomologyUnit K) I (levelWeb.leftVar K rfl I y * x)) ∧
        ∀ y, e ((braidComplex K μ w).xr y m) I =
          ringEquiv (c.cohomologyUnit K) I (levelWeb.rightVar K rfl I y * x) :=
  exists_braidComplex_equiv _ _ _ (c.one_mem_cohomologyGrading K)

/-- These groups are the whole cohomology: in the degree `p` it has the weight `p` alone. -/
theorem subsingleton_cohomology (c : ChernClasses.{u} q F ℓ) (K : Type) [Field K] [CharZero K]
    [Algebra ℤ_[ℓ] K] {w : List (Fin (n - 1) × Bool)} (I : Levels μ w) {l : ℤ} (hl : l ≠ 0) :
    Subsingleton ((c.cohomologyTheory K l).H ((opened.web I).stack q)) := by
  have h : (opened.web I).IsOpen := isOpen_openWeb _
  have := opened.finite_vertex I
  have := opened.finite_edge I
  have := Fintype.ofFinite (opened.web I).Edge
  exact c.subsingleton_cohomologyTheory K h hl

end Cohomology

end

end Soergel.BraidComplexSanity
