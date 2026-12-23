import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StablePaths
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Colourings
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceDimension

/-!
# The coloured path of a comb

A comb of colour `j` at a point well inside, read behind a first petal of colour `j / 2`, is a
path of colours from `0` to `0` in a row of one more petal, and the point and fibre can be read
off the path.

## Main definitions

* `Canon.BHMVPlanar.combPathColour`: the colours of the path;
* `Canon.BHMVPlanar.combPath`: the coloured path of a comb.

## Main results

* `Canon.BHMVPlanar.combPath_injective`
* `Canon.BHMVPlanar.comb_eq_forkPath`: the comb is the path of forks along its path
-/

noncomputable section

open Finset
open Canon.StrandShift

namespace Canon.BHMVPlanar

variable {g j r w : ℕ} {σ : CombIndex g → ℤ}

/-- The colours along a comb behind the petal of the handle. -/
def combPathColour (j : ℕ) (σ : CombIndex g → ℤ) (l : Fin (j + 1)) : ℕ → ℕ
  | 0 => 0
  | 1 => j / 2
  | t + 2 => (pathColour j σ l t).toNat

/-- The colours of the petals behind the petal of the handle. -/
def combPetals (j : ℕ) (σ : CombIndex g → ℤ) : Fin (g + 1) → ℕ := Fin.cons (j / 2) (petalColours σ)

lemma combPetals_succ (t : ℕ) (ht : t < g) :
    combPetals j σ ⟨t + 1, by omega⟩ = (σ (.inl ⟨t, ht⟩)).toNat := by
  rw [show (⟨t + 1, by omega⟩ : Fin (g + 1)) = (⟨t, ht⟩ : Fin g).succ from rfl, combPetals,
    Fin.cons_succ]
  rfl

/-- The colours of consecutive bundles of a comb are products at level `r - 2`. -/
lemma truncatedCG_combPath (hg : 2 ≤ g) (hj : Even j) (hσ : IsInterior j r w σ) (l : Fin (j + 1))
    (t : ℕ) (ht : t < 2 * (g + 1)) :
    TL.truncatedCG (r - 2) (combPathColour j σ l t) (combPetals j σ ⟨t / 2, by omega⟩)
      (combPathColour j σ l (t + 1)) = 1 := by
  have hl := l.isLt
  have hjp := Nat.even_iff.1 hj
  have h₀ := hσ.1 ⟨0, by omega⟩
  rw [truncatedCG_eq_one_iff]
  rcases t with - | - | t
  · simp [combPathColour, combPetals]
    omega
  · simp [combPathColour, combPetals, show pathColour j σ l 0 = j from dif_pos rfl]
    omega
  · have hb : combPetals j σ ⟨(t + 1 + 1) / 2, by omega⟩ = (σ (.inl ⟨t / 2, by omega⟩)).toNat := by
      rw [← combPetals_succ (j := j) (t / 2) (by omega)]
      exact congrArg _ (Fin.ext (by simp; omega))
    simp only [hb, combPathColour]
    have ha := hσ.1 ⟨t / 2, by omega⟩
    rcases (show t = 0 ∨ t + 1 = 2 * g ∨ (1 ≤ t ∧ t + 1 < 2 * g) by omega) with rfl | h | ⟨h1, h2⟩
    · rw [show pathColour j σ l 0 = j from dif_pos rfl, pathColour_one (show 0 < g by omega)]
      simp only [Nat.zero_div]
      omega
    · have e0 : pathColour j σ l (t + 1) = 0 := by
        rw [pathColour, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
          dif_neg (by omega)]
      obtain rfl : t = 2 * g - 1 := by omega
      simp only [show (2 * g - 1) / 2 = g - 1 by omega] at ha ⊢
      rw [e0, pathColour_last hg]
      omega
    · have hp := hσ.2 t l h1 h2
      dsimp only at hp
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | h2'
      · simp only [pathColour_one (show 0 < g by omega),
          pathColour_of_mid σ l (show 2 ≤ 1 + 1 by omega) (show 1 + 1 < 2 * g - 1 by omega)] at hp ⊢
        simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceDiv, if_neg zero_ne_one, zero_add]
          at hp ⊢
        omega
      · rw [pathColour_of_mid σ l h2' (by omega)] at hp ⊢
        rcases (show t + 1 < 2 * g - 1 ∨ t + 1 = 2 * g - 1 by omega) with h3 | h3
        · rw [pathColour_of_mid σ l (by omega) h3] at hp ⊢
          rcases Nat.mod_two_eq_zero_or_one t with hp2 | hp2
          · simp only [hp2, Nat.zero_ne_one, if_false, if_pos (show (t + 1) % 2 = 1 by omega),
              show (t + 1) / 2 = t / 2 by omega] at hp ⊢
            omega
          · simp only [hp2, if_true, if_neg (show ¬(t + 1) % 2 = 1 by omega)] at hp ⊢
            omega
        · rw [h3, pathColour_last hg] at hp ⊢
          simp only [show t % 2 = 0 by omega, Nat.zero_ne_one, if_false,
            show t / 2 = g - 1 by omega] at hp ⊢
          omega

/-- The colours of a comb lie in the level. -/
lemma combPathColour_le (hg : 2 ≤ g) (hj : Even j) (hσ : IsInterior j r w σ) (l : Fin (j + 1))
    {t : ℕ} (ht : t ≤ 2 * (g + 1)) : combPathColour j σ l t ≤ r - 2 := by
  rcases (show t < 2 * (g + 1) ∨ t = (2 * g + 1) + 1 by omega) with h | rfl
  · have := truncatedCG_eq_one_iff.1 (truncatedCG_combPath hg hj hσ l t h)
    omega
  · have := truncatedCG_eq_one_iff.1 (truncatedCG_combPath hg hj hσ l (2 * g + 1) (by omega))
    omega

/-- The petals of a comb lie in the level. -/
lemma combPetals_lt (hσ : IsInterior j r w σ) (hg : 2 ≤ g) (i : Fin (g + 1)) :
    combPetals j σ i < r - 1 := by
  have h₀ := hσ.1 ⟨0, by omega⟩
  induction i using Fin.cases with
  | zero => simp [combPetals]; omega
  | succ i =>
    have := hσ.1 i
    simp only [combPetals, Fin.cons_succ, petalColours]
    omega

/-- The coloured path of a comb. -/
def combPath (hg : 2 ≤ g) (hj : Even j) (hσ : IsInterior j r w σ) (l : Fin (j + 1)) :
    ColouredPath (r - 2) (r - 1) (g + 1) :=
  ⟨⟨fun i => ⟨combPetals j σ i, combPetals_lt hσ hg i⟩,
    fun t => ⟨combPathColour j σ l t, Nat.lt_succ_of_le (combPathColour_le hg hj hσ l (by omega))⟩⟩,
    by
      simp only [TL.colourPaths, mem_filter, mem_univ, true_and, Fin.val_zero, Fin.val_last,
        Fin.val_castSucc, Fin.val_succ]
      refine ⟨rfl, ?_, fun t => truncatedCG_combPath hg hj hσ l t t.isLt⟩
      show (pathColour j σ l (2 * g)).toNat = 0
      rw [pathColour, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega)]
      rfl⟩

/-- The first petal of the path has the colour `j / 2`. -/
lemma combPath_zero (hg : 2 ≤ g) (hj : Even j) (hσ : IsInterior j r w σ) (l : Fin (j + 1)) :
    ((combPath hg hj hσ l).1.1 0 : ℕ) = j / 2 :=
  rfl

/-- Behind the first petal the path has the colour `j`. -/
lemma combPath_two (hg : 2 ≤ g) (hj : Even j) (hσ : IsInterior j r w σ) (l : Fin (j + 1)) :
    ((combPath hg hj hσ l).1.2 ⟨2, by omega⟩ : ℕ) = j := by
  show (pathColour j σ l 0).toNat = j
  rw [pathColour, dif_pos rfl]
  rfl

/-- The path determines the point and the fibre. -/
theorem combPath_injective (hg : 2 ≤ g) (hj : Even j) {τ : CombIndex g → ℤ}
    (hσ : IsInterior j r w σ) (hτ : IsInterior j r w τ) {l l' : Fin (j + 1)}
    (h : combPath hg hj hσ l = combPath hg hj hτ l') : σ = τ ∧ l = l' := by
  have hl : ∀ i, σ (.inl i) = τ (.inl i) := fun i => by
    have e := congrArg (fun x => ((x.1.1 i.succ : Fin (r - 1)) : ℕ)) h
    simp only [combPath, combPetals, Fin.cons_succ, petalColours] at e
    have := hσ.1 i
    have := hτ.1 i
    omega
  have hp : ∀ t, 1 ≤ t → t < 2 * g → pathColour j σ l t = pathColour j τ l' t := fun t h1 ht => by
    have e : (pathColour j σ l t).toNat = (pathColour j τ l' t).toNat :=
      congrArg (fun x => ((x.1.2 ⟨t + 2, by omega⟩ : Fin _) : ℕ)) h
    have hnn : ∀ {ν : CombIndex g → ℤ} (m : Fin (j + 1)), IsInterior j r w ν →
        0 ≤ pathColour j ν m t := fun m hν => by
      rcases (show t + 1 < 2 * g ∨ t = 2 * g - 1 by omega) with h' | rfl
      · have := hν.2 t m h1 h'
        dsimp only at this
        omega
      · rw [pathColour_last hg]
        have := hν.1 ⟨g - 1, by omega⟩
        omega
    have := hnn l hσ
    have := hnn l' hτ
    omega
  refine ⟨funext fun u => ?_, ?_⟩
  · rcases u with i | u
    · exact hl i
    · have e := hp ((u : ℕ) + 2) (by omega) (by omega)
      rw [pathColour_of_mid _ _ (by omega) (by omega),
        pathColour_of_mid _ _ (by omega) (by omega), hl] at e
      simp only [Nat.add_sub_cancel, Fin.eta] at e
      omega
  · have e := hp 1 le_rfl (by omega)
    rw [pathColour_one (show 0 < g by omega), pathColour_one (show 0 < g by omega), hl] at e
    exact Fin.ext (by omega)

section Forks

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  {q : Kˣ}

/-- A comb is the path of forks along its path, the first two forking the handle off. -/
theorem comb_eq_forkPath (hδ : δ = -qInt q 2) (hq : ∀ d : ℕ, 0 < d → d < r → qInt q d ≠ 0)
    (hj : Even j) (hjr : j < r) (l : Fin (j + 1)) : ∀ t, t ≤ 2 * g →
    S.comb q j σ l t = S.forkPath q
      (fun s => if h : s / 2 < g + 1 then combPetals j σ ⟨s / 2, h⟩ else 0)
      (combPathColour j σ l) (t + 2)
  | 0, _ => by
    obtain ⟨h, rfl⟩ := hj
    have e1 : (h + h) / 2 = h := by omega
    have e0 : combPathColour (h + h) σ l 2 = h + h := by
      show (pathColour (h + h) σ l 0).toNat = h + h
      rw [pathColour, dif_pos rfl]
      omega
    simp only [StrandShift.forkPath, one_mul]
    simp only [show (1 : ℕ) / 2 = 0 from rfl, Nat.succ_pos, dif_pos, combPetals,
      Fin.zero_eta, Fin.cons_zero, zero_add, Nat.reduceAdd, e0]
    simp only [combPathColour, e1]
    rw [S.forkOf_eq q (zero_add 0) (zero_add h) (zero_add h),
      S.forkOf_eq q (add_zero h) (zero_add h) (rfl : h + h = _),
      S.fork_zero hδ hq (show 0 + h < r by omega), S.fork_zero hδ hq hjr, zero_add,
      S.projection_mul_projection' hδ hq hjr (by omega)]
    rfl
  | t + 1, ht => by
    rw [StrandShift.comb, comb_eq_forkPath hδ hq hj hjr l t (by omega),
      show t + 1 + 2 = (t + 2) + 1 from rfl, StrandShift.forkPath]
    congr 1
    simp only [dif_pos (show t / 2 < g by omega), dif_pos (show (t + 2) / 2 < g + 1 by omega)]
    show S.forkOf q (pathColour j σ l t).toNat _ (pathColour j σ l (t + 1)).toNat = _
    rw [show (⟨(t + 2) / 2, by omega⟩ : Fin (g + 1)) = ⟨t / 2 + 1, by omega⟩ from
      Fin.ext (by simp), combPetals_succ _ (by omega)]
    rfl

end Forks

end Canon.BHMVPlanar

end
