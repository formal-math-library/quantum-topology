import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalComb
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPaths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CyclicExpansion.MassBound
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counting the colourings of combs

The colourings of a row of petals at level `r - 2` are points of the lattice of combs, up to the
bounded fibre next to the handle. The points with an inequality within a bound of equality lie in
finitely many slabs, so outside of `O(r ^ (d - 1))` of them, `d` the dimension of the lattice, all
colourings are over points well inside.

## Main results

* `Canon.StrandShift.card_combPoints_le_sum_petalMultiplicity`: points well inside are colourings
  without handle;
* `Canon.StrandShift.exists_sum_petalMultiplicity_bounded_le`,
  `Canon.StrandShift.exists_sum_petalMultiplicity_le`: few colourings are near the boundary;
* `Canon.StrandShift.exists_combPoints_bounds`: the numbers of points well inside and of colourings
  agree to first order.
-/

noncomputable section

open Finset
open Canon.TL (petalMultiplicity truncatedCG colourPaths)

namespace Canon.StrandShift

/-- The coordinates of the lattice of combs. -/
abbrev CombIndex (g : ℕ) : Type := Fin g ⊕ Fin (2 * g - 3)

variable {g : ℕ}

lemma card_combIndex (hg : 2 ≤ g) : Fintype.card (CombIndex g) = 3 * g - 3 := by
  simp
  omega

/-- The points of size at most `r`. -/
def combBox (g r : ℕ) : Finset (CombIndex g → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(r : ℤ)) r

open Classical in
/-- The points `w` inside the colours below `r`, as a finite set. -/
def combPoints (g j r w : ℕ) : Finset (CombIndex g → ℤ) :=
  (combBox g r).filter fun σ => IsInterior j r w σ

lemma mem_combBox {r : ℕ} {σ : CombIndex g → ℤ} : σ ∈ combBox g r ↔ ∀ u, |σ u| ≤ (r : ℤ) := by
  simp [combBox, Fintype.mem_piFinset, abs_le]

/-- An interval of integers has at most that many points. -/
lemma card_Icc_neg_le (n : ℕ) : (Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  omega

/-- A slab in a box has at most one layer for each value of a function that is injective in one
coordinate. -/
lemma card_le_slab {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ℤ) → ℤ) (i : ι)
    (hf : ∀ σ τ : ι → ℤ, (∀ u, u ≠ i → σ u = τ u) → f σ = f τ → σ i = τ i) (r K : ℕ)
    (S : Finset (ι → ℤ)) (hbox : ∀ σ ∈ S, ∀ u, |σ u| ≤ (r : ℤ)) (hS : ∀ σ ∈ S, |f σ| ≤ (K : ℤ)) :
    S.card ≤ (2 * K + 1) * (2 * r + 1) ^ (Fintype.card ι - 1) := by
  let T : Finset (ι → ℤ) :=
    Fintype.piFinset fun u => if u = i then Icc (-(K : ℤ)) K else Icc (-(r : ℤ)) r
  have hmap : ∀ σ ∈ S, Function.update σ i (f σ) ∈ T := fun σ hσ => by
    refine Fintype.mem_piFinset.2 fun u => ?_
    rcases eq_or_ne u i with rfl | hu
    · simpa [abs_le] using hS σ hσ
    · simpa [hu, abs_le] using hbox σ hσ u
  have hinj : Set.InjOn (fun σ : ι → ℤ => Function.update σ i (f σ)) S := fun σ _ τ _ h => by
    have hne : ∀ u, u ≠ i → σ u = τ u := fun u hu => by simpa [hu] using congrFun h u
    have hfi : f σ = f τ := by simpa using congrFun h i
    funext u
    rcases eq_or_ne u i with rfl | hu
    exacts [hf σ τ hne hfi, hne u hu]
  refine (card_le_card_of_injOn _ hmap hinj).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i), if_pos rfl, card_Icc_neg_le]
  congr 1
  rw [prod_congr rfl fun u hu => ?_, prod_const, card_erase_of_mem (mem_univ i), card_univ]
  rw [if_neg (mem_erase.1 hu).1, card_Icc_neg_le]

variable {j r : ℕ}

/-- The colours of a path in the middle, as affine forms. -/
lemma pathColour_of_mid (σ : CombIndex g → ℤ) (l : Fin (j + 1)) {t : ℕ} (h2 : 2 ≤ t)
    (h : t < 2 * g - 1) :
    pathColour j σ l t = (if t % 2 = 1 then σ (.inl ⟨t / 2, by omega⟩) else 0) +
      2 * σ (.inr ⟨t - 2, by omega⟩) := by
  rw [pathColour, dif_neg (by omega), dif_neg (by omega), dif_pos h]

lemma pathColour_one (hg : 0 < g) (σ : CombIndex g → ℤ) (l : Fin (j + 1)) :
    pathColour j σ l 1 = σ (.inl ⟨0, hg⟩) + 2 * l - j := by
  rw [pathColour, dif_neg (by omega), dif_pos rfl, dif_pos hg]

lemma pathColour_last (hg : 2 ≤ g) (σ : CombIndex g → ℤ) (l : Fin (j + 1)) :
    pathColour j σ l (2 * g - 1) = σ (.inl ⟨g - 1, by omega⟩) := by
  rw [pathColour, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]

/-- Only the first colour of a path sees the fibre. -/
lemma abs_pathColour_sub_fibre (σ : CombIndex g → ℤ) (l l' : Fin (j + 1)) (t : ℕ) :
    |pathColour j σ l t - pathColour j σ l' t| ≤ 2 * (j : ℤ) := by
  have := l.isLt
  have := l'.isLt
  simp only [pathColour]
  split_ifs <;> rw [abs_le] <;> constructor <;> omega

/-- The colours of a path move by at most three times the distance of the points. -/
lemma abs_pathColour_sub {σ τ : CombIndex g → ℤ} {M : ℕ} (h : ∀ u, |τ u - σ u| ≤ (M : ℤ))
    (l : Fin (j + 1)) (t : ℕ) : |pathColour j τ l t - pathColour j σ l t| ≤ 3 * (M : ℤ) := by
  simp only [abs_le] at h
  simp only [pathColour]
  split_ifs with h₀ h₁ hg ht ho hlast <;> rw [abs_le] <;> constructor
  all_goals first
    | omega
    | linarith [h (.inl ⟨0, hg⟩)]
    | linarith [h (.inl ⟨t / 2, by omega⟩), h (.inr ⟨t - 2, by omega⟩)]
    | linarith [h (.inr ⟨t - 2, by omega⟩)]
    | linarith [h (.inl ⟨g - 1, by omega⟩)]

/-- The points of the interior have size at most `r`. -/
lemma abs_le_of_isInterior (hg : 2 ≤ g) {w : ℕ} {σ : CombIndex g → ℤ} (h : IsInterior j r w σ)
    (u : CombIndex g) : |σ u| ≤ (r : ℤ) := by
  rcases u with i | u
  · have := h.1 i
    rw [abs_le]
    omega
  · have ha := h.1 ⟨((u : ℕ) + 2) / 2, by omega⟩
    have hp := h.2 ((u : ℕ) + 2) ⟨0, by omega⟩ (by omega) (by omega)
    dsimp only at hp
    rw [pathColour_of_mid σ _ (by omega) (by omega)] at hp
    simp only [Nat.add_sub_cancel, Fin.eta] at hp
    rw [abs_le]
    split_ifs at hp <;> omega

/-- The indices of the inequalities of a comb. -/
abbrev CombBound (g j : ℕ) : Type := (Fin g × Bool) ⊕ (Fin (2 * g - 2) × Fin (j + 1) × Fin 4)

/-- The margins in the inequalities of a comb. -/
def combSlack (j r : ℕ) (σ : CombIndex g → ℤ) : CombBound g j → ℤ
  | .inl (i, false) => σ (.inl i)
  | .inl (i, true) => r - 2 - σ (.inl i)
  | .inr (t, l, q) =>
    let p := pathColour j σ l ((t : ℕ) + 1); let p' := pathColour j σ l ((t : ℕ) + 2)
    let b := σ (.inl ⟨((t : ℕ) + 1) / 2, by omega⟩)
    ![p' + b - p, p + b - p', p + p' - b, 2 * r - 4 - p - p' - b] q

lemma isInterior_of_combSlack {σ : CombIndex g → ℤ} {w : ℕ}
    (h : ∀ x, (w + 2 * j : ℤ) ≤ combSlack j r σ x) : IsInterior j r w σ := by
  refine ⟨fun i => ?_, fun t l ht htg => ?_⟩
  · have h0 := h (.inl (i, false))
    have h1 := h (.inl (i, true))
    simp only [combSlack] at h0 h1
    constructor <;> omega
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have h' := fun q => h (.inr (⟨s, by omega⟩, l, q))
    have h0 := h' 0; have h1 := h' 1; have h2 := h' 2; have h3 := h' 3
    simp [combSlack] at h0 h1 h2 h3
    simp only [add_assoc, Nat.reduceAdd]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The margins move by at most seven times the distance of the points. -/
lemma abs_combSlack_sub {σ τ : CombIndex g → ℤ} {M : ℕ} (h : ∀ u, |τ u - σ u| ≤ (M : ℤ))
    (x : CombBound g j) : |combSlack j r τ x - combSlack j r σ x| ≤ 7 * (M : ℤ) := by
  rcases x with ⟨i, b⟩ | ⟨t, l, q⟩
  · have := abs_le.1 (h (.inl i))
    cases b <;> simp only [combSlack] <;> rw [abs_le] <;> constructor <;> omega
  · have hb := abs_le.1 (h (.inl ⟨((t : ℕ) + 1) / 2, by omega⟩))
    have hp := abs_le.1 (abs_pathColour_sub h l ((t : ℕ) + 1))
    have hp' := abs_le.1 (abs_pathColour_sub h l ((t : ℕ) + 2))
    fin_cases q <;> simp [combSlack] <;> rw [abs_le] <;> constructor <;> omega

/-- Every margin is injective in one coordinate. -/
lemma exists_combSlack_injective (hg : 2 ≤ g) (x : CombBound g j) :
    ∃ u : CombIndex g, ∀ σ τ : CombIndex g → ℤ, (∀ v, v ≠ u → σ v = τ v) →
      combSlack j r σ x = combSlack j r τ x → σ u = τ u := by
  rcases x with ⟨i, b⟩ | ⟨t, l, q⟩
  · refine ⟨.inl i, fun σ τ _ h => ?_⟩
    cases b <;> simp only [combSlack] at h <;> omega
  · -- the coordinate of the colour between the two bundles of one petal
    obtain ⟨t, ht⟩ := t
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · refine ⟨.inr ⟨t, by omega⟩, fun σ τ hne h => ?_⟩
      have hl : ∀ i, σ (.inl i) = τ (.inl i) := fun i => hne _ (by simp)
      have e : pathColour j σ l (t + 1) = pathColour j τ l (t + 1) := by
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · simp only [Nat.zero_add, pathColour_one (show 0 < g by omega), hl]
        · rw [pathColour_of_mid σ l (by omega) (by omega),
            pathColour_of_mid τ l (by omega) (by omega), hl,
            hne (.inr ⟨t + 1 - 2, by omega⟩) (by simp [Fin.ext_iff]; omega)]
      have e' : ∀ ρ : CombIndex g → ℤ,
          pathColour j ρ l (t + 2) = 2 * ρ (.inr ⟨t, by omega⟩) := fun ρ => by
        rw [pathColour_of_mid ρ l (by omega) (by omega), if_neg (by omega)]
        simp
      fin_cases q <;> simp [combSlack, e, e', hl] at h <;> omega
    · refine ⟨.inr ⟨t - 1, by omega⟩, fun σ τ hne h => ?_⟩
      have hl : ∀ i, σ (.inl i) = τ (.inl i) := fun i => hne _ (by simp)
      have e : ∀ ρ : CombIndex g → ℤ,
          pathColour j ρ l (t + 1) = 2 * ρ (.inr ⟨t - 1, by omega⟩) := fun ρ => by
        rw [pathColour_of_mid ρ l (by omega) (by omega), if_neg (by omega)]
        simp only [zero_add, show t + 1 - 2 = t - 1 by omega]
      have e' : pathColour j σ l (t + 2) = pathColour j τ l (t + 2) := by
        rcases (show t + 2 < 2 * g - 1 ∨ t + 2 = 2 * g - 1 by omega) with h2 | h2
        · rw [pathColour_of_mid σ l (by omega) h2, pathColour_of_mid τ l (by omega) h2, hl,
            hne (.inr ⟨t + 2 - 2, by omega⟩) (by simp [Fin.ext_iff]; omega)]
        · rw [h2, pathColour_last hg, pathColour_last hg, hl]
      fin_cases q <;> simp [combSlack, e, e', hl] at h <;> omega

/-- Two colours and a third one within a product of level `k`. -/
lemma truncatedCG_eq_one_iff {k a b c : ℕ} :
    truncatedCG k a b c = 1 ↔
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0 := by
  unfold truncatedCG
  split_ifs with h
  · simp [h]
  · simpa using h

/-- A colouring of a row and a path, read from the handle, as a point of the lattice. -/
def combPoint (a : Fin g → ℕ) (p : ℕ → ℕ) : CombIndex g → ℤ
  | .inl i => a i
  | .inr u => ((p ((u : ℕ) + 2) : ℤ) -
      if ((u : ℕ) + 2) % 2 = 1 then (a ⟨((u : ℕ) + 2) / 2, by omega⟩ : ℤ) else 0) / 2

/-- The fibre of a colouring of a row and a path. -/
def combFibre (j : ℕ) (a₀ p₁ : ℕ) : Fin (j + 1) :=
  ⟨min j ((p₁ + j - a₀) / 2), by omega⟩

/-- A path to `0` has the colour of the last petal before its end. -/
lemma path_last {k : ℕ} {a : Fin g → ℕ} {p : ℕ → ℕ} (hlast : p (2 * g) = 0)
    (hstep : ∀ (t : ℕ) (ht : t < 2 * g),
      truncatedCG k (p (t + 1)) (a ⟨t / 2, by omega⟩) (p t) = 1) (hg : 2 ≤ g) :
    p (2 * g - 1) = a ⟨g - 1, by omega⟩ := by
  have h := truncatedCG_eq_one_iff.1 (hstep (2 * g - 1) (by omega))
  simp only [show 2 * g - 1 + 1 = 2 * g by omega, hlast,
    show (2 * g - 1) / 2 = g - 1 by omega] at h
  omega

section Paths

variable {k c : ℕ} {a : Fin g → ℕ} {p : ℕ → ℕ} (h0 : p 0 = c) (hlast : p (2 * g) = 0)
  (hstep : ∀ (t : ℕ) (ht : t < 2 * g),
    truncatedCG k (p (t + 1)) (a ⟨t / 2, by omega⟩) (p t) = 1)
  (hc : Even c) (hcj : c ≤ j) (hj : Even j) (hg : 2 ≤ g)
include h0 hlast hstep hc

omit hlast in
lemma parity_path : ∀ t, t ≤ 2 * g →
    (p t + if h : t % 2 = 1 ∧ t / 2 < g then a ⟨t / 2, h.2⟩ else 0) % 2 = 0
  | 0, _ => by simp [h0, Nat.even_iff.1 hc]
  | t + 1, ht => by
    have ih := parity_path t (by omega)
    have h := (truncatedCG_eq_one_iff.1 (hstep t (by omega))).2.2.2.2
    rcases Nat.mod_two_eq_zero_or_one t with hpar | hpar
    · rw [dif_neg (by omega)] at ih
      rw [dif_pos (by omega)]
      simp only [show (t + 1) / 2 = t / 2 by omega]
      omega
    · rw [dif_pos (by omega)] at ih
      rw [dif_neg (by omega)]
      omega

include hcj hj hg in
/-- The point of a colouring gives back its path. -/
lemma pathColour_combPoint {t : ℕ} (h1 : 1 ≤ t) (ht : t < 2 * g) :
    pathColour j (combPoint a p) (combFibre j (a ⟨0, by omega⟩) (p 1)) t = (p t : ℤ) := by
  have hpar := parity_path h0 hstep hc t (by omega)
  have hjp := Nat.even_iff.1 hj
  rcases (show t = 1 ∨ (2 ≤ t ∧ t < 2 * g - 1) ∨ t = 2 * g - 1 by omega) with rfl | h | rfl
  · have h := truncatedCG_eq_one_iff.1 (hstep 0 (by omega))
    simp only [h0, Nat.zero_add, Nat.zero_div] at h
    rw [pathColour_one (show 0 < g by omega)]
    simp only [combPoint, combFibre]
    have := Nat.even_iff.1 hc
    omega
  · rw [pathColour_of_mid _ _ h.1 h.2]
    simp only [combPoint, show t - 2 + 2 = t by omega]
    rcases Nat.mod_two_eq_zero_or_one t with hp | hp
    · rw [dif_neg (by omega)] at hpar
      simp only [hp, Nat.zero_ne_one, if_false]
      omega
    · rw [dif_pos (by omega)] at hpar
      simp only [hp, if_true]
      omega
  · have e := path_last hlast hstep hg
    rw [pathColour_last hg, e]
    rfl

include hcj hj hg in
/-- The margins at the point of a colouring are not very negative. -/
lemma combSlack_combPoint_ge (hk : k + 2 = r) (ha : ∀ i, a i ≤ k) (x : CombBound g j) :
    -(4 * (j : ℤ)) ≤ combSlack j r (combPoint a p) x := by
  rcases x with ⟨i, b⟩ | ⟨⟨t, ht⟩, l, q⟩
  · have := ha i
    cases b <;> simp [combSlack, combPoint] <;> omega
  · have h := truncatedCG_eq_one_iff.1 (hstep (t + 1) (by omega))
    have e1 := abs_le.1 (abs_pathColour_sub_fibre (combPoint a p) l
      (combFibre j (a ⟨0, by omega⟩) (p 1)) (t + 1))
    have e2 := abs_le.1 (abs_pathColour_sub_fibre (combPoint a p) l
      (combFibre j (a ⟨0, by omega⟩) (p 1)) (t + 2))
    rw [pathColour_combPoint h0 hlast hstep hc hcj hj hg (by omega) (by omega)] at e1 e2
    have hb : combPoint a p (.inl ⟨(t + 1) / 2, by omega⟩) = a ⟨(t + 1) / 2, by omega⟩ := rfl
    simp only [show t + 1 + 1 = t + 2 by omega] at h
    fin_cases q <;> simp [combSlack, hb] <;> omega

omit hlast in
include hcj hj hg in
/-- The point and the fibre lie in bounds. -/
lemma combPoint_mem (hk : k + 2 = r) (ha : ∀ i, a i ≤ k) :
    combPoint a p ∈ combBox g r ∧
      ((combFibre j (a ⟨0, by omega⟩) (p 1) : ℕ) * 2 ≤ j + c ∧
        j ≤ (combFibre j (a ⟨0, by omega⟩) (p 1) : ℕ) * 2 + c) := by
  refine ⟨mem_combBox.2 fun u => ?_, ?_⟩
  · rcases u with i | u
    · have := ha i
      simp only [combPoint]
      rw [abs_le]
      omega
    · have h := truncatedCG_eq_one_iff.1 (hstep ((u : ℕ) + 2) (by omega))
      have := ha ⟨((u : ℕ) + 2) / 2, by omega⟩
      simp only [combPoint]
      rw [abs_le]
      split_ifs <;> omega
  · have h := truncatedCG_eq_one_iff.1 (hstep 0 (by omega))
    simp only [h0, Nat.zero_add, Nat.zero_div] at h
    have := Nat.even_iff.1 hc
    have := Nat.even_iff.1 hj
    simp only [combFibre]
    omega

end Paths

/-- The colours of a colouring read from the handle. -/
def readPetals {k : ℕ} (a : Fin g → Fin (k + 1)) : Fin g → ℕ := fun i => a i.rev

/-- A path read from the handle. -/
def readPath {k : ℕ} (p : Fin (2 * g + 1) → Fin (k + 1)) (t : ℕ) : ℕ := p ⟨2 * g - t, by omega⟩

/-- All colourings of a row of petals with their paths to `c`. -/
def rowColourings (g k c : ℕ) :
    Finset ((_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1))) :=
  univ.sigma fun a => colourPaths k (fun t : Fin (2 * g) => (a ⟨(t : ℕ) / 2, by omega⟩ : ℕ)) c

lemma card_rowColourings {k c : ℕ} (hc : c ≤ k) :
    (rowColourings g k c).card =
      ∑ a : Fin g → Fin (k + 1), petalMultiplicity k (fun i => (a i : ℕ)) c := by
  rw [rowColourings, card_sigma]
  exact sum_congr rfl fun a _ =>
    (TL.petalMultiplicity_eq_card_colourPaths (fun i => (a i : ℕ)) hc).symm

lemma readPath_step {k c : ℕ} {x : (_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1))}
    (hx : x ∈ rowColourings g k c) :
    readPath x.2 0 = c ∧ readPath x.2 (2 * g) = 0 ∧ ∀ (t : ℕ) (ht : t < 2 * g),
      truncatedCG k (readPath x.2 (t + 1)) (readPetals x.1 ⟨t / 2, by omega⟩) (readPath x.2 t)
        = 1 := by
  simp only [rowColourings, mem_sigma, mem_univ, true_and, colourPaths, mem_filter] at hx
  refine ⟨hx.2.1, ?_, fun t ht => ?_⟩
  · rw [readPath, show (⟨2 * g - 2 * g, by omega⟩ : Fin (2 * g + 1)) = 0 from Fin.ext (by simp)]
    exact hx.1
  · have h := hx.2.2 ⟨2 * g - (t + 1), by omega⟩
    have e0 : (⟨2 * g - (t + 1), by omega⟩ : Fin (2 * g)).succ =
        (⟨2 * g - t, by omega⟩ : Fin (2 * g + 1)) := Fin.ext (by simp; omega)
    have e1 : (⟨(2 * g - (t + 1)) / 2, by omega⟩ : Fin g) =
        (⟨t / 2, by omega⟩ : Fin g).rev := Fin.ext (by simp; omega)
    rw [e0] at h
    simp only [e1] at h
    exact h

/-- Few colourings with petals of colours at most `B` are near the boundary: all others lie over
points of the interior with these colours. -/
theorem exists_sum_petalMultiplicity_bounded_le (hg : 2 ≤ g) (hj : Even j) {c : ℕ} (hc : Even c)
    (hcj : c ≤ j) (w M : ℕ) :
    ∃ C : ℕ, ∀ r B, c + 2 ≤ r →
      ∑ a ∈ univ.filter (fun a : Fin g → Fin (r - 1) => ∀ i, (a i : ℕ) ≤ B),
          petalMultiplicity (r - 2) (fun i => (a i : ℕ)) c ≤
        (c + 1) * Nat.card {σ : combPoints g j r w //
          (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M ∧
            ∀ i, (σ : CombIndex g → ℤ) (.inl i) ≤ B} +
        C * r ^ (3 * g - 4) := by
  classical
  set K := w + 4 * j + 7 * M
  refine ⟨(c + 1) * (Fintype.card (CombBound g j) * ((2 * K + 1) * 3 ^ (3 * g - 4))),
    fun r B hr => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  simp only [show k + 2 - 2 = k from rfl]
  change ∑ a ∈ univ.filter (fun a : Fin g → Fin (k + 1) => ∀ i, (a i : ℕ) ≤ B),
    petalMultiplicity k (fun i => (a i : ℕ)) c ≤ _
  set Rows := (rowColourings g k c).filter fun x => ∀ i, (x.1 i : ℕ) ≤ B
  have hRows : Rows = (univ.filter fun a : Fin g → Fin (k + 1) => ∀ i, (a i : ℕ) ≤ B).sigma
      fun a => colourPaths k (fun t : Fin (2 * g) => (a ⟨(t : ℕ) / 2, by omega⟩ : ℕ)) c := by
    ext x
    simp [Rows, rowColourings, and_comm]
  rw [sum_congr rfl fun a _ => TL.petalMultiplicity_eq_card_colourPaths (fun i => (a i : ℕ))
    (by omega : c ≤ k), ← card_sigma, ← hRows]
  let Φ : (_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1)) →
      (CombIndex g → ℤ) × Fin (j + 1) := fun x =>
    (combPoint (readPetals x.1) (readPath x.2),
      combFibre j (readPetals x.1 ⟨0, by omega⟩) (readPath x.2 1))
  -- the map to points and fibres is injective
  have hinj : Set.InjOn Φ Rows := fun x hx y hy h => by
    obtain ⟨x0, xl, xs⟩ := readPath_step (mem_filter.1 hx).1
    obtain ⟨y0, yl, ys⟩ := readPath_step (mem_filter.1 hy).1
    obtain ⟨hσ, hl⟩ := Prod.mk.inj h
    have ha : ∀ i : Fin g, x.1 i = y.1 i := fun i => by
      have := congrFun hσ (.inl i.rev)
      simp only [combPoint, readPetals, Fin.rev_rev, Nat.cast_inj] at this
      exact Fin.ext this
    have hp : ∀ t ≤ 2 * g, readPath x.2 t = readPath y.2 t := fun t ht => by
      rcases (show t = 0 ∨ t = 2 * g ∨ (1 ≤ t ∧ t < 2 * g) by omega) with rfl | rfl | ⟨h1, h2⟩
      · rw [x0, y0]
      · rw [xl, yl]
      · have e := pathColour_combPoint x0 xl xs hc hcj hj hg h1 h2
        rw [hσ, hl, pathColour_combPoint y0 yl ys hc hcj hj hg h1 h2] at e
        exact_mod_cast e.symm
    refine Sigma.ext (funext ha) (heq_of_eq (funext fun s => Fin.ext ?_))
    have := hp (2 * g - s) (by omega)
    simp only [readPath, show 2 * g - (2 * g - (s : ℕ)) = (s : ℕ) by omega] at this
    exact this
  -- its values
  let L : Finset (Fin (j + 1)) :=
    univ.filter fun l => (l : ℕ) * 2 ≤ j + c ∧ j ≤ (l : ℕ) * 2 + c
  have hL : L.card ≤ c + 1 := by
    calc L.card ≤ (Icc ((j - c) / 2) ((j - c) / 2 + c)).card := by
          refine card_le_card_of_injOn (fun l => (l : ℕ)) (fun l hl => ?_) (Fin.val_injective.injOn)
          simp only [L, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hl
          have := Nat.even_iff.1 hj
          have := Nat.even_iff.1 hc
          simp only [coe_Icc, Set.mem_Icc]
          omega
      _ ≤ c + 1 := by simp; omega
  let G := (combPoints g j (k + 2) w).filter fun σ =>
    σ ∈ BandedFamily.boxInterior (combPoints g j (k + 2) w) M ∧ ∀ i, σ (.inl i) ≤ B
  let slab : CombBound g j → Finset (CombIndex g → ℤ) := fun x =>
    (combBox g (k + 2)).filter fun σ => |combSlack j (k + 2) σ x| ≤ (K : ℤ)
  have hmem : ∀ x ∈ Rows, Φ x ∈ (G ∪ univ.biUnion slab) ×ˢ L := fun x hx => by
    obtain ⟨x0, xl, xs⟩ := readPath_step (mem_filter.1 hx).1
    have ha : ∀ i, readPetals x.1 i ≤ k := fun i => Nat.le_of_lt_succ (x.1 i.rev).isLt
    obtain ⟨hbox, hfib⟩ := combPoint_mem x0 xs hc hcj hj hg rfl ha
    refine mem_product.2 ⟨?_, mem_filter.2 ⟨mem_univ _, hfib⟩⟩
    by_cases hnear : ∃ b, |combSlack j (k + 2) (combPoint (readPetals x.1) (readPath x.2)) b| ≤ K
    · obtain ⟨b, hb⟩ := hnear
      exact mem_union_right _ (mem_biUnion.2 ⟨b, mem_univ _, mem_filter.2 ⟨hbox, hb⟩⟩)
    · simp only [not_exists, not_le] at hnear
      refine mem_union_left _ ?_
      have hall : ∀ τ : CombIndex g → ℤ,
          (∀ u, |τ u - combPoint (readPetals x.1) (readPath x.2) u| ≤ (M : ℤ)) →
          τ ∈ combPoints g j (k + 2) w := fun τ hτ => by
        have hint : IsInterior j (k + 2) w τ := isInterior_of_combSlack fun b => by
          have h1 := combSlack_combPoint_ge x0 xl xs hc hcj hj hg rfl ha b
          have h2 := abs_le.1 (abs_combSlack_sub (r := k + 2) hτ b)
          have h3 := hnear b
          rw [lt_abs] at h3
          omega
        exact mem_filter.2 ⟨mem_combBox.2 (abs_le_of_isInterior hg hint), hint⟩
      exact mem_filter.2 ⟨hall _ fun u => by
        rw [sub_self, abs_zero]
        exact Int.natCast_nonneg M, hall, fun i => by
          simpa [Φ, combPoint, readPetals] using (mem_filter.1 hx).2 i.rev⟩
  refine (card_le_card_of_injOn Φ hmem hinj).trans ?_
  rw [card_product]
  refine (Nat.mul_le_mul (card_union_le _ _) hL).trans ?_
  rw [add_mul, mul_comm G.card]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (le_of_eq ?_)) ?_
  · rw [Nat.card_eq_fintype_card]
    refine card_bij' (fun σ hσ => (⟨⟨σ, (mem_filter.1 hσ).1⟩, (mem_filter.1 hσ).2⟩ :
        {σ : combPoints g j (k + 2) w //
          (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j (k + 2) w) M ∧
            ∀ i, (σ : CombIndex g → ℤ) (.inl i) ≤ B}))
      (fun σ _ => (σ.1 : CombIndex g → ℤ)) (fun _ _ => mem_univ _)
      (fun σ _ => mem_filter.2 ⟨σ.1.2, σ.2⟩) (fun _ _ => rfl) fun _ _ => rfl
  · have hs : ∀ b ∈ (univ : Finset (CombBound g j)),
        (slab b).card ≤ (2 * K + 1) * (3 ^ (3 * g - 4) * (k + 2) ^ (3 * g - 4)) := fun b _ => by
      obtain ⟨u, hu⟩ := exists_combSlack_injective (r := k + 2) hg b
      refine (card_le_slab (fun σ => combSlack j (k + 2) σ b) u hu (k + 2) K (slab b)
        (fun σ hσ => mem_combBox.1 (mem_filter.1 hσ).1) fun σ hσ => (mem_filter.1 hσ).2).trans ?_
      rw [card_combIndex hg, show 3 * g - 3 - 1 = 3 * g - 4 by omega, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    refine (Nat.mul_le_mul_right _ (card_biUnion_le_card_mul _ _ _ hs)).trans (le_of_eq ?_)
    rw [card_univ]
    ring

/-- Few colourings are near the boundary: all others lie over points of the interior. -/
theorem exists_sum_petalMultiplicity_le (hg : 2 ≤ g) (hj : Even j) {c : ℕ} (hc : Even c)
    (hcj : c ≤ j) (w M : ℕ) :
    ∃ C : ℕ, ∀ r, c + 2 ≤ r →
      ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) c ≤
        (c + 1) * Nat.card {σ : combPoints g j r w //
          (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M} +
        C * r ^ (3 * g - 4) := by
  obtain ⟨C, hC⟩ := exists_sum_petalMultiplicity_bounded_le hg hj hc hcj w M
  refine ⟨C, fun r hr => ?_⟩
  have h := hC r r hr
  rw [filter_true_of_mem fun a _ i => by have := (a i).isLt; omega] at h
  refine h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)
  exact Nat.card_le_card_of_injective (Subtype.impEmbedding _ _ fun _ h => h.1)
    (Subtype.impEmbedding _ _ _).injective

/-- A point well inside with its path, as a colouring of a row with path to `0`, read from the
other end. -/
theorem card_combPoints_le_sum_petalMultiplicity (hg : 2 ≤ g) (hj : Even j) (w : ℕ) (hr : 2 ≤ r) :
    (combPoints g j r w).card ≤
      ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  simp only [show k + 2 - 2 = k from rfl]
  change _ ≤ ∑ a : Fin g → Fin (k + 1), petalMultiplicity k (fun i => (a i : ℕ)) 0
  rw [← card_rowColourings (g := g) (Nat.zero_le k)]
  have hjp := Nat.even_iff.1 hj
  let l₀ : Fin (j + 1) := ⟨j / 2, by omega⟩
  let v : (CombIndex g → ℤ) → ℕ → ℤ := fun σ t =>
    if t = 0 ∨ t = 2 * g then 0 else pathColour j σ l₀ t
  -- the inequalities along the whole path
  have key : ∀ σ : CombIndex g → ℤ, IsInterior j (k + 2) w σ →
      ∀ (t : ℕ) (ht : t < 2 * g), let b := σ (.inl ⟨t / 2, by omega⟩)
        v σ t ≤ v σ (t + 1) + b ∧ v σ (t + 1) ≤ v σ t + b ∧ b ≤ v σ t + v σ (t + 1) ∧
          v σ t + v σ (t + 1) + b ≤ 2 * (k : ℤ) ∧ (v σ t + v σ (t + 1) + b) % 2 = 0 := by
    intro σ hσ t ht
    have ha := hσ.1 ⟨t / 2, by omega⟩
    rcases (show t = 0 ∨ t + 1 = 2 * g ∨ (1 ≤ t ∧ t + 1 < 2 * g) by omega) with rfl | h | ⟨h1, h2⟩
    · have e : v σ 1 = σ (.inl ⟨0, by omega⟩) := by
        simp only [v, if_neg (show ¬((1 : ℕ) = 0 ∨ 1 = 2 * g) by omega),
          pathColour_one (show 0 < g by omega), l₀]
        omega
      have e0 : v σ 0 = 0 := if_pos (.inl rfl)
      simp only [Nat.zero_div] at ha
      simp only [Nat.zero_div, Nat.zero_add, e, e0]
      omega
    · have e1 : v σ (t + 1) = 0 := if_pos (.inr h)
      have et : t = 2 * g - 1 := by omega
      have eb : t / 2 = g - 1 := by omega
      simp only [eb] at ha
      simp only [eb, e1]
      simp only [v, et, pathColour_last hg]
      omega
    · have hp := hσ.2 t l₀ h1 h2
      simp only [v, if_neg (show ¬(t = 0 ∨ t = 2 * g) by omega),
        if_neg (show ¬(t + 1 = 0 ∨ t + 1 = 2 * g) by omega)]
      dsimp only at hp
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | h2'
      · simp only [pathColour_one (show 0 < g by omega),
          pathColour_of_mid σ l₀ (show 2 ≤ 1 + 1 by omega) (show 1 + 1 < 2 * g - 1 by omega),
          Nat.reduceDiv, l₀]
        simp
        omega
      · rw [pathColour_of_mid σ l₀ h2' (by omega)]
        rcases (show t + 1 < 2 * g - 1 ∨ t + 1 = 2 * g - 1 by omega) with h3 | h3
        · rw [pathColour_of_mid σ l₀ (by omega) h3]
          rcases Nat.mod_two_eq_zero_or_one t with hp2 | hp2
          · simp only [hp2, Nat.zero_ne_one, if_false, if_pos (show (t + 1) % 2 = 1 by omega),
              show (t + 1) / 2 = t / 2 by omega]
            omega
          · simp only [hp2, if_true, if_neg (show ¬(t + 1) % 2 = 1 by omega)]
            omega
        · rw [h3, pathColour_last hg]
          simp only [show t % 2 = 0 by omega, Nat.zero_ne_one, if_false,
            show t / 2 = g - 1 by omega]
          omega
  have hle : ∀ σ : CombIndex g → ℤ, IsInterior j (k + 2) w σ → ∀ t ≤ 2 * g,
      0 ≤ v σ t ∧ v σ t ≤ k := fun σ hσ t ht => by
    rcases (show t < 2 * g ∨ t = 2 * g by omega) with h | rfl
    · have := key σ hσ t h
      dsimp only at this
      omega
    · simp [v]
  let Ψ : (CombIndex g → ℤ) → (_ : Fin g → Fin (k + 1)) × (Fin (2 * g + 1) → Fin (k + 1)) :=
    fun σ => ⟨fun i => ⟨min k (σ (.inl i.rev)).toNat, by omega⟩,
      fun s => ⟨min k (v σ (2 * g - s)).toNat, by omega⟩⟩
  refine card_le_card_of_injOn Ψ (fun σ hσ => ?_) fun σ hσ τ hτ h => ?_
  · have hi := (mem_filter.1 (mem_coe.1 hσ)).2
    refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_, ?_, fun s => ?_⟩⟩)
    · simp [Ψ, v]
    · simp [Ψ, v]
    · have hk := key σ hi (2 * g - (s : ℕ) - 1) (by omega)
      have ha := hi.1 ⟨(2 * g - (s : ℕ) - 1) / 2, by omega⟩
      have h1 := hle σ hi (2 * g - (s : ℕ)) (by omega)
      have h2 := hle σ hi (2 * g - (s : ℕ) - 1) (by omega)
      have eb : (⟨(s : ℕ) / 2, by omega⟩ : Fin g).rev =
          ⟨(2 * g - (s : ℕ) - 1) / 2, by omega⟩ := Fin.ext (by simp; omega)
      refine truncatedCG_eq_one_iff.2 ?_
      simp only [Ψ, Fin.val_castSucc, Fin.val_succ, eb,
        show 2 * g - ((s : ℕ) + 1) = 2 * g - (s : ℕ) - 1 by omega]
      simp only [show 2 * g - (s : ℕ) - 1 + 1 = 2 * g - (s : ℕ) by omega] at hk
      omega
  · obtain ⟨hi, hi'⟩ := And.intro (mem_filter.1 (mem_coe.1 hσ)).2 (mem_filter.1 (mem_coe.1 hτ)).2
    obtain ⟨ha, hp⟩ := Sigma.mk.inj_iff.1 h
    have hl : ∀ i, σ (.inl i) = τ (.inl i) := fun i => by
      have e := congrArg Fin.val (congrFun ha i.rev)
      simp only [Fin.rev_rev] at e
      have := hi.1 i
      have := hi'.1 i
      omega
    have hv : ∀ t ≤ 2 * g, v σ t = v τ t := fun t ht => by
      have e := congrArg Fin.val (congrFun (eq_of_heq hp) ⟨2 * g - t, by omega⟩)
      simp only [show 2 * g - (2 * g - t) = t by omega] at e
      have := hle σ hi t ht
      have := hle τ hi' t ht
      omega
    funext u
    rcases u with i | u
    · exact hl i
    · have e := hv ((u : ℕ) + 2) (by omega)
      simp only [v, if_neg (show ¬((u : ℕ) + 2 = 0 ∨ (u : ℕ) + 2 = 2 * g) by omega),
        pathColour_of_mid _ l₀ (show 2 ≤ (u : ℕ) + 2 by omega)
          (show (u : ℕ) + 2 < 2 * g - 1 by omega),
        Nat.add_sub_cancel, Fin.eta, hl] at e
      omega

/-- A box of side proportional to `r` is well inside. -/
theorem le_card_boxInterior (hg : 2 ≤ g) (w M : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ((r : ℝ) / 40) ^ (3 * g - 3) ≤
      Nat.card {σ : combPoints g j r w //
        (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M} := by
  classical
  refine ⟨40 * (w + 2 * j + 7 * M + 4), fun r hr => ?_⟩
  set q := r / 40 with hq
  have hqr : 40 * q ≤ r := Nat.mul_div_le r 40
  have hq4 : w + 2 * j + 7 * M + 4 ≤ q := by omega
  let side : CombIndex g → ℕ := Sum.elim (fun _ => 10) fun u => if (u : ℕ) % 2 = 0 then 5 else 0
  let S : Finset (CombIndex g → ℤ) :=
    Fintype.piFinset fun u => Icc ((side u * q : ℕ) : ℤ) ((side u * q + q : ℕ) : ℤ)
  have hS : ∀ σ ∈ S, ∀ τ : CombIndex g → ℤ, (∀ u, |τ u - σ u| ≤ (M : ℤ)) →
      τ ∈ combPoints g j r w := fun σ hσ τ hτ => by
    have hu := fun u => mem_Icc.1 (Fintype.mem_piFinset.1 hσ u)
    have hτ' := fun u => abs_le.1 (hτ u)
    have ha : ∀ i : Fin g, 10 * (q : ℤ) - M ≤ τ (.inl i) ∧ τ (.inl i) ≤ 11 * (q : ℤ) + M :=
      fun i => by
        have := hu (.inl i)
        have := hτ' (.inl i)
        simp only [side, Sum.elim_inl] at *
        omega
    have hp : ∀ (t : ℕ) (l : Fin (j + 1)), 1 ≤ t → t < 2 * g →
        10 * (q : ℤ) - 3 * M - j ≤ pathColour j τ l t ∧
          pathColour j τ l t ≤ 13 * (q : ℤ) + 3 * M + j := by
      intro t l h1 ht
      rcases (show t = 1 ∨ (2 ≤ t ∧ t < 2 * g - 1) ∨ t = 2 * g - 1 by omega) with rfl | h | rfl
      · have := ha ⟨0, by omega⟩
        rw [pathColour_one (show 0 < g by omega)]
        omega
      · have := ha ⟨t / 2, by omega⟩
        have := hu (.inr ⟨t - 2, by omega⟩)
        have := hτ' (.inr ⟨t - 2, by omega⟩)
        rw [pathColour_of_mid _ _ h.1 h.2]
        simp only [side, Sum.elim_inr] at *
        rcases Nat.mod_two_eq_zero_or_one t with hp | hp
        · simp only [show (t - 2) % 2 = 0 by omega, if_true, hp, Nat.zero_ne_one, if_false] at *
          omega
        · simp only [show (t - 2) % 2 = 1 by omega, hp, Nat.one_ne_zero, if_false, if_true] at *
          omega
      · have := ha ⟨g - 1, by omega⟩
        rw [pathColour_last hg]
        omega
    have hint : IsInterior j r w τ := by
      refine ⟨fun i => ?_, fun t l h1 h2 => ?_⟩
      · have := ha i
        omega
      · have := ha ⟨t / 2, by omega⟩
        have := hp t l h1 (by omega)
        have := hp (t + 1) l (by omega) (by omega)
        dsimp only
        omega
    exact mem_filter.2 ⟨mem_combBox.2 (abs_le_of_isInterior hg hint), hint⟩
  have hcard : S.card ≤ Nat.card {σ : combPoints g j r w //
      (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun σ => (⟨⟨σ.1, hS σ.1 σ.2 σ.1 fun u => by
      rw [sub_self, abs_zero]
      exact Int.natCast_nonneg M⟩, fun τ hτ => hS σ.1 σ.2 τ hτ⟩ : {σ : combPoints g j r w //
        (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M})) ?_
    intro x y h
    exact Subtype.ext (congrArg (fun z => (z.1 : CombIndex g → ℤ)) h)
  refine le_trans ?_ (Nat.cast_le.2 hcard)
  have hSc : S.card = (q + 1) ^ (3 * g - 3) := by
    rw [Fintype.card_piFinset, prod_congr rfl fun u _ => (?_ : _ = q + 1), prod_const, card_univ,
      card_combIndex hg]
    rw [Int.card_Icc]
    omega
  rw [hSc]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_le_iff₀ (by norm_num)]
  have : r ≤ (q + 1) * 40 := by omega
  exact_mod_cast this

/-- To first order all colourings of a row, without handle or behind a handle of even colour `j`,
lie over the points well inside: the hypotheses of the mass bound on the lattice of combs. -/
theorem exists_combPoints_bounds (hg : 2 ≤ g) (hj : Even j) (w : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε > 0, ∀ M : ℕ, ∃ r₀ : ℕ, ∀ r ≥ r₀,
      let D : ℝ := (∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ)
      c * (r : ℝ) ^ (3 * g - 3) ≤ D ∧
        ((∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j : ℕ) : ℝ) ≤
          (j + 1) * D + ε * (r : ℝ) ^ (3 * g - 3) ∧
        (∀ σ ∈ combPoints g j r w, ∀ i, |σ i| ≤ (r : ℤ)) ∧
        (1 - ε) * D ≤ Nat.card {σ : combPoints g j r w //
          (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M} := by
  classical
  refine ⟨(1 / 40) ^ (3 * g - 3), by positivity, fun ε hε M => ?_⟩
  obtain ⟨C₀, h₀⟩ := exists_sum_petalMultiplicity_le hg hj (c := 0) (by simp) (Nat.zero_le j) w M
  obtain ⟨C, hC⟩ := exists_sum_petalMultiplicity_le hg hj hj le_rfl w M
  obtain ⟨r₁, hr₁⟩ := le_card_boxInterior (j := j) hg w M
  set c₀ : ℝ := (1 / 40) ^ (3 * g - 3)
  have hc₀ : 0 < c₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((C₀ : ℝ) / (ε * c₀))
  obtain ⟨N, hN⟩ := exists_nat_ge ((C : ℝ) / ε)
  refine ⟨max (max r₁ (j + 2)) (max N₀ (max N 1)), fun r hr => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  intro D
  set I : ℕ := Nat.card {σ : combPoints g j r w //
    (σ : CombIndex g → ℤ) ∈ BandedFamily.boxInterior (combPoints g j r w) M}
  have hrpow : (r : ℝ) * (r : ℝ) ^ (3 * g - 4) = (r : ℝ) ^ (3 * g - 3) := by
    rw [← pow_succ']
    congr 1
    omega
  have hbig : ∀ (C' : ℕ) (N' : ℕ) (a : ℝ), 0 < a → (C' : ℝ) / a ≤ N' → N' ≤ r →
      (C' : ℝ) * (r : ℝ) ^ (3 * g - 4) ≤ a * (r : ℝ) ^ (3 * g - 3) := fun C' N' a ha h1 h2 => by
    rw [← hrpow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ ha] at h1
    have : (N' : ℝ) ≤ r := by exact_mod_cast h2
    nlinarith
  have hI : (I : ℝ) ≤ D := by
    have h : I ≤ (combPoints g j r w).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective (fun σ => σ.1) fun _ _ h => Subtype.ext h
    exact Nat.cast_le.2 (h.trans (card_combPoints_le_sum_petalMultiplicity hg hj w (by omega)))
  have hlow : c₀ * (r : ℝ) ^ (3 * g - 3) ≤ I := by
    have := hr₁ r hr.1.1
    rwa [div_eq_mul_inv, mul_comm, mul_pow, ← one_div] at this
  refine ⟨hlow.trans hI, ?_, fun σ hσ => mem_combBox.1 (mem_filter.1 hσ).1, ?_⟩
  · have h := hC r (by omega)
    have h' :
        ((∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j : ℕ) : ℝ) ≤
          ((j : ℝ) + 1) * I + C * (r : ℝ) ^ (3 * g - 4) := by exact_mod_cast h
    refine h'.trans (add_le_add (mul_le_mul_of_nonneg_left hI (by positivity)) ?_)
    exact hbig C N ε hε hN hr.2.2.1
  · have h := h₀ r (by omega)
    have h' : D ≤ I + C₀ * (r : ℝ) ^ (3 * g - 4) := by
      simp only [D, I]
      exact_mod_cast (by simpa using h : _)
    have h2 := hbig C₀ N₀ (ε * c₀) (by positivity) hN₀ hr.2.1
    have h3 : ε * c₀ * (r : ℝ) ^ (3 * g - 3) ≤ ε * D := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlow.trans hI) hε.le
    linarith

end Canon.StrandShift

end
