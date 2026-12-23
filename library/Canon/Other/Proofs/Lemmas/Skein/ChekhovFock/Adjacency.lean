import Canon.Other.Proofs.Skein.ChekhovFock.Gluing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# The skew adjacency matrix under a diagonal exchange

The matrix is a sum over the faces, so exchanging the diagonal of a square changes it by an
explicit bilinear expression in the row of the exchanged edge.

## Main results

* `Canon.TriangleGluing.skewAdjacency_row_of_square`
* `Canon.TriangleGluing.skewAdjacency_of_exchange`
* `Canon.TriangleGluing.isSquare_unique`
-/

namespace Canon

variable {E F F' : Type*}

/-- A sum over the three consecutive pairs of a triple does not change under rotation. -/
theorem IsRotation.sum_eq {M : Type*} [AddCommMonoid M] {s t : Fin 3 → E} (h : IsRotation s t)
    (w : E → E → M) : ∑ n, w (s (n + 1)) (s n) = ∑ n, w (t (n + 1)) (t n) := by
  obtain ⟨d, hd⟩ := h
  rw [← Equiv.sum_comp (Equiv.addRight d) fun n => w (t (n + 1)) (t n)]
  exact Finset.sum_congr rfl fun n _ => by simp [hd, add_right_comm]

namespace TriangleGluing

/-- Every edge is a side of some face, also on the boundary. -/
theorem exists_side_eq (G : TriangleGluing E F) (e : E) :
    ∃ h : F × Fin 3, G.side h.1 h.2 = e :=
  Set.nonempty_of_ncard_ne_zero (s := {p : F × Fin 3 | G.side p.1 p.2 = e})
    (by rcases G.ncard_incidences e with h | h <;> rw [h] <;> simp)

variable [DecidableEq E]

/-- The contribution of the corners of one face to `σ h g`. -/
def faceSkew (t : Fin 3 → E) (h g : E) : ℤ :=
  ∑ n, ((if t (n + 1) = h ∧ t n = g then 1 else 0) - if t (n + 1) = g ∧ t n = h then 1 else 0)

/-- The contribution of a face does not depend on the side it is read from. -/
theorem faceSkew_congr {s t : Fin 3 → E} (hr : IsRotation s t) (h g : E) :
    faceSkew s h g = faceSkew t h g :=
  hr.sum_eq fun a b => ((if a = h ∧ b = g then 1 else 0) - if a = g ∧ b = h then (1 : ℤ) else 0)

/-- The skew adjacency matrix is the sum of the contributions of the faces. -/
theorem skewAdjacency_eq_sum [Fintype F] (G : TriangleGluing E F) (h g : E) :
    G.skewAdjacency h g = ∑ f, faceSkew (G.side f) h g := by
  classical
  have hc : ∀ a b, (G.cornerCount a b : ℤ) =
      ∑ f, ∑ n, if G.side f (n + 1) = a ∧ G.side f n = b then (1 : ℤ) else 0 := fun a b => by
    rw [cornerCount, Set.ncard_eq_toFinset_card', ← Fintype.sum_prod_type']
    rw [Finset.sum_boole]
    congr 2
    ext p
    simp
  simp [skewAdjacency, hc, faceSkew, Finset.sum_sub_distrib]

variable {G : TriangleGluing E F} {i j k l m : E} {T₁ T₂ : F}

omit [DecidableEq E] in
/-- An edge is a side of at most two darts. -/
theorem incidences_eq_or_eq_or_eq {e : E} {a b c : F × Fin 3} (ha : G.side a.1 a.2 = e)
    (hb : G.side b.1 b.2 = e) (hc : G.side c.1 c.2 = e) : a = b ∨ a = c ∨ b = c := by
  classical
  by_contra! h
  have h3 : ({a, b, c} : Set (F × Fin 3)).ncard = 3 :=
    Set.ncard_eq_three.2 ⟨a, b, c, h.1, h.2.1, h.2.2, rfl⟩
  have hsub : ({a, b, c} : Set (F × Fin 3)) ⊆ {p | G.side p.1 p.2 = e} := by
    rintro p (rfl | rfl | rfl) <;> assumption
  have hne : {p : F × Fin 3 | G.side p.1 p.2 = e}.ncard ≠ 0 := by
    rcases G.ncard_incidences e with h' | h' <;> omega
  have := Set.ncard_le_ncard hsub (Set.finite_of_ncard_ne_zero hne)
  rcases G.ncard_incidences e with h' | h' <;> omega

omit [DecidableEq E] in
/-- An exchanged edge is only the last side of the two faces of its square. -/
theorem incidence_of_square {d₁ d₂ : Fin 3} (hne : T₁ ≠ T₂)
    (h₁ : ∀ n, G.side T₁ n = ![l, k, i] (n + d₁)) (h₂ : ∀ n, G.side T₂ n = ![j, m, i] (n + d₂))
    {f : F} {n : Fin 3} (h : G.side f n = i) :
    (f, n) = (T₁, 2 - d₁) ∨ (f, n) = (T₂, 2 - d₂) := by
  have a : G.side (T₁, 2 - d₁).1 (T₁, 2 - d₁).2 = i := by simp [h₁]
  have b : G.side (T₂, 2 - d₂).1 (T₂, 2 - d₂).2 = i := by simp [h₂]
  rcases incidences_eq_or_eq_or_eq (c := (f, n)) a b h with e | e | e
  · exact absurd (congrArg Prod.fst e) hne
  · exact Or.inl e.symm
  · exact Or.inr e.symm

omit [DecidableEq E] in
/-- The diagonal of a square is none of its sides. -/
theorem side_ne_of_square (hsq : G.IsSquare i j k l m) : j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ m ≠ i := by
  obtain ⟨T₁, T₂, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := hsq
  have key : ∀ f n, G.side f n = i → (f, n) = (T₁, 2 - d₁) ∨ (f, n) = (T₂, 2 - d₂) :=
    fun f n => incidence_of_square hne h₁ h₂
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · rcases key T₂ (0 - d₂) (by simp [h₂, e]) with h | h
    · exact hne.symm (congrArg Prod.fst h)
    · simpa using congrArg (fun p => p.2 + d₂) h
  · rcases key T₁ (1 - d₁) (by simp [h₁, e]) with h | h <;>
      simp [hne] at h
  · rcases key T₁ (0 - d₁) (by simp [h₁, e]) with h | h
    · simpa using congrArg (fun p => p.2 + d₁) h
    · exact hne (congrArg Prod.fst h)
  · rcases key T₂ (1 - d₂) (by simp [h₂, e]) with h | h <;>
      simp [hne.symm] at h

omit [DecidableEq E] in
/-- No edge is three of the sides of a square. -/
theorem not_three_sides_of_square (hsq : G.IsSquare i j k l m) :
    ¬(j = k ∧ j = l) ∧ ¬(j = k ∧ j = m) ∧ ¬(j = l ∧ j = m) ∧ ¬(k = l ∧ k = m) := by
  obtain ⟨T₁, T₂, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := hsq
  have sl : G.side (T₁, 0 - d₁).1 (T₁, 0 - d₁).2 = l := by simp [h₁]
  have sk : G.side (T₁, 1 - d₁).1 (T₁, 1 - d₁).2 = k := by simp [h₁]
  have sj : G.side (T₂, 0 - d₂).1 (T₂, 0 - d₂).2 = j := by simp [h₂]
  have sm : G.side (T₂, 1 - d₂).1 (T₂, 1 - d₂).2 = m := by simp [h₂]
  refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
  · rcases incidences_eq_or_eq_or_eq sj (sk.trans a.symm) (sl.trans b.symm) with h | h | h <;>
      simp [hne.symm, sub_eq_add_neg] at h
  · rcases incidences_eq_or_eq_or_eq sj (sk.trans a.symm) (sm.trans b.symm) with h | h | h <;>
      simp [hne, hne.symm, sub_eq_add_neg] at h
  · rcases incidences_eq_or_eq_or_eq sj (sl.trans a.symm) (sm.trans b.symm) with h | h | h <;>
      simp [hne, hne.symm, sub_eq_add_neg] at h
  · rcases incidences_eq_or_eq_or_eq sk (sl.trans a.symm) (sm.trans b.symm) with h | h | h <;>
      simp [hne, sub_eq_add_neg] at h

/-- The row of the diagonal of a square: `-1` at `j` and `l`, `+1` at `k` and `m`, added up
when sides coincide. -/
theorem skewAdjacency_row_of_square [Fintype F] (hsq : G.IsSquare i j k l m) (g : E) :
    G.skewAdjacency i g = -(if j = g then 1 else 0) + (if k = g then 1 else 0) -
      (if l = g then 1 else 0) + (if m = g then 1 else 0) := by
  classical
  obtain ⟨hj, hk, hl, hm⟩ := side_ne_of_square hsq
  obtain ⟨T₁, T₂, hne, r₁, r₂⟩ := hsq
  rw [skewAdjacency_eq_sum, Finset.sum_eq_add T₁ T₂ hne]
  · rw [faceSkew_congr r₁, faceSkew_congr r₂]
    simp only [faceSkew, Fin.sum_univ_three]
    simp [hj, hk, hl, hm]
    ring
  · rintro f - ⟨hf₁, hf₂⟩
    obtain ⟨d₁, h₁⟩ := r₁
    obtain ⟨d₂, h₂⟩ := r₂
    have hni : ∀ n, G.side f n ≠ i := fun n h => by
      rcases incidence_of_square hne h₁ h₂ h with e | e
      exacts [hf₁ (congrArg Prod.fst e), hf₂ (congrArg Prod.fst e)]
    simp [faceSkew, hni]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The contribution of a face with sides `a, b, c`, expanded in indicators. -/
theorem faceSkew_triple (a b c h g : E) :
    faceSkew ![a, b, c] h g =
      (if b = h then 1 else 0) * (if a = g then 1 else 0) -
        (if b = g then 1 else 0) * (if a = h then 1 else 0) +
      ((if c = h then 1 else 0) * (if b = g then 1 else 0) -
        (if c = g then 1 else 0) * (if b = h then 1 else 0)) +
      ((if a = h then 1 else 0) * (if c = g then 1 else 0) -
        (if a = g then 1 else 0) * (if c = h then 1 else 0)) := by
  have ind : ∀ x y z w : E, (if x = z ∧ y = w then (1 : ℤ) else 0) =
      (if x = z then 1 else 0) * if y = w then 1 else 0 := fun x y z w => by
    by_cases hx : x = z <;> simp [hx]
  simp only [faceSkew, Fin.sum_univ_three, ind]
  rfl

/-- The number of times an edge is one of the sides `k, m`, less twice whether it is `i`. -/
def exchangeShift (i k m h : E) : ℤ :=
  (if k = h then 1 else 0) + (if m = h then 1 else 0) - 2 * if i = h then 1 else 0

/-- The skew adjacency matrix after an exchange, in terms of the row of the exchanged edge. -/
theorem skewAdjacency_of_exchange [Fintype F] [Fintype F'] (G' : TriangleGluing E F')
    (π : F ≃ F') (hne : T₁ ≠ T₂) (h₁ : IsRotation (G.side T₁) ![l, k, i])
    (h₂ : IsRotation (G.side T₂) ![j, m, i]) (h₁' : IsRotation (G'.side (π T₁)) ![m, l, i])
    (h₂' : IsRotation (G'.side (π T₂)) ![k, j, i])
    (hf : ∀ f, f ≠ T₁ → f ≠ T₂ → IsRotation (G'.side (π f)) (G.side f)) (h g : E) :
    G'.skewAdjacency h g = G.skewAdjacency h g +
      exchangeShift i k m h * G.skewAdjacency i g - exchangeShift i k m g *
        G.skewAdjacency i h := by
  classical
  have hsq : G.IsSquare i j k l m := ⟨T₁, T₂, hne, h₁, h₂⟩
  obtain ⟨hj, hk, hl, hm⟩ := side_ne_of_square hsq
  have hsum : G'.skewAdjacency h g - G.skewAdjacency h g =
      (faceSkew ![m, l, i] h g - faceSkew ![l, k, i] h g) +
        (faceSkew ![k, j, i] h g - faceSkew ![j, m, i] h g) := by
    rw [skewAdjacency_eq_sum, skewAdjacency_eq_sum, ← π.sum_comp, ← Finset.sum_sub_distrib,
      Finset.sum_eq_add T₁ T₂ hne, faceSkew_congr h₁, faceSkew_congr h₂, faceSkew_congr h₁',
      faceSkew_congr h₂']
    · rintro f - ⟨e₁, e₂⟩
      rw [faceSkew_congr (hf f e₁ e₂), sub_self]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [skewAdjacency_row_of_square hsq, skewAdjacency_row_of_square hsq]
  simp only [faceSkew_triple] at hsum
  simp only [exchangeShift]
  linear_combination hsum

omit [DecidableEq E] in
/-- The sides of the square around an edge are determined up to the half turn. -/
theorem isSquare_unique {j' k' l' m' : E} (hsq : G.IsSquare i j k l m)
    (hsq' : G.IsSquare i j' k' l' m') :
    (j' = j ∧ k' = k ∧ l' = l ∧ m' = m) ∨ (j' = l ∧ k' = m ∧ l' = j ∧ m' = k) := by
  obtain ⟨T₁, T₂, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩⟩ := hsq
  obtain ⟨S₁, S₂, hne', ⟨e₁, g₁⟩, ⟨e₂, g₂⟩⟩ := hsq'
  have a := incidence_of_square hne h₁ h₂ (f := S₁) (n := 2 - e₁) (by simp [g₁])
  have b := incidence_of_square hne h₁ h₂ (f := S₂) (n := 2 - e₂) (by simp [g₂])
  have v₁ := g₁ (0 - e₁)
  have v₁' := g₁ (1 - e₁)
  have v₂ := g₂ (0 - e₂)
  have v₂' := g₂ (1 - e₂)
  simp only [sub_add_cancel, Matrix.cons_val_zero, Matrix.cons_val_one] at v₁ v₁' v₂ v₂'
  simp only [Prod.mk.injEq, sub_right_inj] at a b
  rcases a with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd rfl hne'
  · left
    rw [h₁] at v₁ v₁'; rw [h₂] at v₂ v₂'
    simp_all
  · right
    rw [h₂] at v₁ v₁'; rw [h₁] at v₂ v₂'
    simp_all
  · exact absurd rfl hne'

end TriangleGluing

end Canon
