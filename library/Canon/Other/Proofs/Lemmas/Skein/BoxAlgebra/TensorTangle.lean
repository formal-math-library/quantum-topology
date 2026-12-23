import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.StripTangle
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Tangles side by side

Two disjoint crossingless tangles in one strip realise together the juxtaposition of their
matchings, the circles of both being kept.

## Main results

* `Canon.Skein.IsPlanarTangle.tensor`
-/

noncomputable section

open Set Function Sum

namespace Canon.Skein

open PlanarMatching

variable {m n m' n' : ℕ}

/-- Disjoint tangles in one strip realise the juxtaposed matching. -/
theorem IsPlanarTangle.tensor {x : Fin m → ℝ} {y : Fin n → ℝ} {x' : Fin m' → ℝ} {y' : Fin n' → ℝ}
    {a b : ℝ} {T T' : Set (ℝ × ℝ)} {D : PlanarMatching m n} {D' : PlanarMatching m' n'} {c c' : ℕ}
    (h : IsPlanarTangle x y a b T D c) (h' : IsPlanarTangle x' y' a b T' D' c')
    (hd : Disjoint T T') :
    IsPlanarTangle (Fin.append x x') (Fin.append y y') a b (T ∪ T') (D.tensor D') (c + c') := by
  obtain ⟨K, O, hT, hK, hO, hKK, hKO, hOO⟩ := h.exists_pieces
  obtain ⟨K', O', hT', hK', hO', hKK', hKO', hOO'⟩ := h'.exists_pieces
  set e := tensorEquiv m n m' n'
  have hend : ∀ z, stripEnd (Fin.append x x') (Fin.append y y') a b (e z) =
      Sum.elim (stripEnd x y a b) (stripEnd x' y' a b) z := by
    rintro ((i | j) | (i | j)) <;> simp [e, tensorEquiv, stripEnd]
  let P : (Fin m ⊕ Fin n) ⊕ (Fin m' ⊕ Fin n') → Set (ℝ × ℝ) := Sum.elim K K'
  let Q : Fin c ⊕ Fin c' → Set (ℝ × ℝ) := Sum.elim O O'
  have hPT : ∀ z, P z ⊆ Sum.elim (fun _ => T) (fun _ => T') z := by
    rintro (z | z) p hp
    exacts [hT.symm.subset (.inl (mem_iUnion.2 ⟨z, hp⟩)),
      hT'.symm.subset (.inl (mem_iUnion.2 ⟨z, hp⟩))]
  have hQT : ∀ i, Q i ⊆ Sum.elim (fun _ => T) (fun _ => T') i := by
    rintro (i | i) p hp
    exacts [hT.symm.subset (.inr (mem_iUnion.2 ⟨i, hp⟩)),
      hT'.symm.subset (.inr (mem_iUnion.2 ⟨i, hp⟩))]
  refine ⟨⟨fun z => P (e.symm z), fun i => Q (finSumFinEquiv.symm i), ?_, fun z => ?_, fun i => ?_,
    fun z w h₁ h₂ => ?_, fun z i => ?_, fun i j hij => ?_⟩⟩
  · have hP : (⋃ z, P (e.symm z)) = ⋃ z, P z := Surjective.iUnion_comp e.symm.surjective P
    have hQ : (⋃ i, Q (finSumFinEquiv.symm i)) = ⋃ i, Q i :=
      Surjective.iUnion_comp (finSumFinEquiv (m := c) (n := c')).symm.surjective Q
    rw [hP, hQ, hT, hT']
    ext p
    simp only [P, Q, mem_union, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr]
    exact or_or_or_comm
  · obtain ⟨z, rfl⟩ := e.surjective z
    have hp : (D.tensor D').partner (e z) = e (Sum.map D.partner D'.partner z) := by
      simp [PlanarMatching.tensor, e]
    simp only [hp, Equiv.symm_apply_apply, hend]
    rcases z with z | z
    · exact hK z
    · exact hK' z
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    simp only [Equiv.symm_apply_apply]
    rcases i with i | i
    exacts [hO i, hO' i]
  · obtain ⟨z, rfl⟩ := e.surjective z
    obtain ⟨w, rfl⟩ := e.surjective w
    have hp : (D.tensor D').partner (e z) = e (Sum.map D.partner D'.partner z) := by
      simp [PlanarMatching.tensor, e]
    rw [hp, ne_eq, e.apply_eq_iff_eq] at h₂
    rw [ne_eq, e.apply_eq_iff_eq] at h₁
    simp only [Equiv.symm_apply_apply]
    rcases z with z | z <;> rcases w with w | w
    · exact hKK z w (fun e => h₁ (congrArg inl e)) fun e => h₂ (congrArg inl e)
    · exact hd.mono (hPT (inl z)) (hPT (inr w))
    · exact hd.symm.mono (hPT (inr z)) (hPT (inl w))
    · exact hKK' z w (fun e => h₁ (congrArg inr e)) fun e => h₂ (congrArg inr e)
  · obtain ⟨z, rfl⟩ := e.surjective z
    simp only [Equiv.symm_apply_apply]
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    simp only [Equiv.symm_apply_apply]
    rcases z with z | z <;> rcases i with i | i
    · exact hKO z i
    · exact hd.mono (hPT (inl z)) (hQT (inr i))
    · exact hd.symm.mono (hPT (inr z)) (hQT (inl i))
    · exact hKO' z i
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · exact hOO fun e => hij (by rw [e])
    · exact hd.mono (hQT (inl i)) (hQT (inr j))
    · exact hd.symm.mono (hQT (inr i)) (hQT (inl j))
    · exact hOO' fun e => hij (by rw [e])

end Canon.Skein
