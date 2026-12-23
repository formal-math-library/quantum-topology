import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalCombs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Colourings

/-!
# The combs at the points of the interior

At a point well inside, the colours of every comb meet at every vertex, and the colours tell the
point and the fibre.

## Main results

* `Canon.StrandShift.IsInterior.isCombPath`
* `Canon.StrandShift.injOn_combColour`
-/

noncomputable section

open Finset

namespace Canon.StrandShift

variable {g j r w : ℕ} {σ : CombIndex g → ℤ}

/-- A larger margin is a stronger condition. -/
lemma IsInterior.mono {w' : ℕ} (h : IsInterior j r w σ) (hw : w' ≤ w) : IsInterior j r w' σ := by
  refine ⟨fun i => ?_, fun t l ht htg => ?_⟩
  · have := h.1 i
    omega
  · have := h.2 t l ht htg
    dsimp only at this ⊢
    omega

/-- Beyond the last bundle the colour is zero. -/
lemma pathColour_end (hg : 0 < g) (l : Fin (j + 1)) : pathColour j σ l (2 * g) = 0 := by
  rw [pathColour, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]

/-- The colours of a path in the middle are not negative. -/
lemma IsInterior.pathColour_nonneg (hg : 2 ≤ g) (h : IsInterior j r w σ) (l : Fin (j + 1)) {t : ℕ}
    (h1 : 1 ≤ t) (ht : t < 2 * g) : 0 ≤ pathColour j σ l t := by
  rcases (show t + 1 < 2 * g ∨ t = 2 * g - 1 by omega) with h2 | rfl
  · have := h.2 t l h1 h2
    dsimp only at this
    omega
  · have := h.1 ⟨g - 1, by omega⟩
    rw [pathColour_last hg]
    omega

/-- At a point well inside the colours of every comb meet at every vertex. -/
theorem IsInterior.isCombPath (hg : 2 ≤ g) (hj : Even j) (h : IsInterior j r w σ)
    (l : Fin (j + 1)) : IsCombPath σ l := by
  intro t ht
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℤ, b = σ (.inl ⟨t / 2, by omega⟩) ∧
      ((bundleSize (petalColours σ) t : ℕ) : ℤ) = b := by
    refine ⟨_, rfl, ?_⟩
    have := h.1 ⟨t / 2, by omega⟩
    rw [bundleSize, dif_pos (by omega), petalColours]
    omega
  have hjp := Nat.even_iff.1 hj
  have hl := l.isLt
  rcases (show t = 0 ∨ t + 1 = 2 * g ∨ (1 ≤ t ∧ t + 1 < 2 * g) by omega) with rfl | h0 | ⟨h1, h2⟩
  · have := h.1 ⟨0, by omega⟩
    simp only [Nat.zero_div] at hb
    rw [combColour_zero, combColour, pathColour_one (show 0 < g by omega)]
    unfold IsVertex
    omega
  · obtain rfl : t = 2 * g - 1 := by omega
    have := h.1 ⟨g - 1, by omega⟩
    simp only [show (2 * g - 1) / 2 = g - 1 by omega] at hb
    simp only [combColour, pathColour_last hg, h0, pathColour_end (show 0 < g by omega)]
    unfold IsVertex
    omega
  · have hp := h.2 t l h1 h2
    have hp₀ := h.pathColour_nonneg hg l h1 (by omega)
    have hp₁ := h.pathColour_nonneg hg l (show 1 ≤ t + 1 by omega) h2
    dsimp only at hp
    rw [← hb] at hp
    have hpar : (pathColour j σ l t + b + pathColour j σ l (t + 1)) % 2 = 0 := by
      rcases (show t = 1 ∨ 2 ≤ t by omega) with rfl | h3
      · simp only [Nat.reduceDiv] at hb
        rw [pathColour_one (show 0 < g by omega), pathColour_of_mid σ l (by omega) (by omega)]
        simp
        omega
      · rw [pathColour_of_mid σ l h3 (by omega)]
        rcases (show t + 1 < 2 * g - 1 ∨ t + 1 = 2 * g - 1 by omega) with h4 | h4
        · rw [pathColour_of_mid σ l (by omega) h4]
          rcases Nat.mod_two_eq_zero_or_one t with h5 | h5
          · simp only [h5, Nat.zero_ne_one, if_false, if_pos (show (t + 1) % 2 = 1 by omega),
              show (t + 1) / 2 = t / 2 by omega, ← hb]
            omega
          · simp only [h5, if_true, if_neg (show ¬(t + 1) % 2 = 1 by omega), ← hb]
            omega
        · rw [h4, pathColour_last hg]
          simp only [show t % 2 = 0 by omega, Nat.zero_ne_one, if_false]
          simp only [show t / 2 = g - 1 by omega] at hb
          omega
    simp only [combColour]
    unfold IsVertex
    omega

/-- The colours of the combs at points well inside tell the points and the fibres. -/
theorem injOn_combColour (hg : 2 ≤ g) (S : Set ((CombIndex g → ℤ) × Fin (j + 1)))
    (hS : ∀ x ∈ S, IsInterior j r w x.1) :
    Set.InjOn (fun x : (CombIndex g → ℤ) × Fin (j + 1) =>
      (petalColours x.1, combColour x.1 x.2)) S := by
  intro x hx y hy e
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  have ha : ∀ i, x.1 (.inl i) = y.1 (.inl i) := fun i => by
    have h := congrFun e₁ i
    have := (hS x hx).1 i
    have := (hS y hy).1 i
    simp only [petalColours] at h
    omega
  have hp : ∀ t, 1 ≤ t → t < 2 * g → pathColour j x.1 x.2 t = pathColour j y.1 y.2 t :=
    fun t h1 h2 => by
      have h := congrFun e₂ t
      have := (hS x hx).pathColour_nonneg hg x.2 h1 h2
      have := (hS y hy).pathColour_nonneg hg y.2 h1 h2
      simp only [combColour] at h
      omega
  refine Prod.ext (funext fun u => ?_) ?_
  · rcases u with i | u
    · exact ha i
    · have h := hp ((u : ℕ) + 2) (by omega) (by omega)
      rw [pathColour_of_mid _ _ (by omega) (by omega),
        pathColour_of_mid _ _ (by omega) (by omega)] at h
      simp only [Nat.add_sub_cancel, Fin.eta, ha] at h
      omega
  · have h := hp 1 le_rfl (by omega)
    rw [pathColour_one (show 0 < g by omega), pathColour_one (show 0 < g by omega), ha] at h
    exact Fin.ext (by omega)

end Canon.StrandShift

end
