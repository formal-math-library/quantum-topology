import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotSource
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.ThinStaged
import Canon.TangleGeneral.Higher.Proofs.Slots.SlotHomotopy

/-!
# The sides selected by a slot

The standard intervals of the cell selected by a map into it are on the same sides of the origin as
given ones of a point exactly when the point is between these and has the map as its slot.  So at
the centres of the families of a slot they are, and as the intervals and the centre move together
to standard ones the slot stays.

## Main results

* `TangleGeneral.Higher.isStandardSide_reindex_iff`: **standard sides are slots.**
* `TangleGeneral.Higher.isStandardSide_morseCentre`: the families of a slot.
* `TangleGeneral.Higher.SaddleGraph.isStandardSide_movedIntervals`: the moved intervals.
* `TangleGeneral.Higher.SaddleGraph.slotAt_movedIntervals`: they keep the slot.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Generation (IsBetween slotAt OffBoundary two_eq_len)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Side

variable {d l : ℕ} {J : (Fin (d + 1) → SimplexCategory)ᵒᵖ}
  {I : ∀ i, IntSimplex (J.unop i).len l} {c : Fin (d + 1) → ℝ} {s : ExtSimplex l}

/-- **Standard sides are slots**: selected standard intervals are on the same sides as given ones
of a point exactly when it is between these and the selection is its slot. -/
theorem isStandardSide_reindex_iff {t : J.unop ⟶ HigherCat.cellIndex (d + 1) (d + 1)} :
    IsStandardSide I (fun i ↦ (standardIntervals _ l).reindex (t i).toOrderHom) c s ↔
      (∀ i, IsBetween (I i) s (c i)) ∧ slotAt I s c = t := by
  have hlt : ∀ i a, (((t i).toOrderHom a : ℕ)) ≤ 1 := fun i a ↦ by
    have := ((t i).toOrderHom a).isLt
    have := two_eq_len i
    omega
  have hval : ∀ i a, ((slotAt I s c i).toOrderHom a : ℕ) = if (I i).b a s < c i then 0 else 1 :=
    fun i a ↦ by
      show (((if (I i).b a s < c i then 0 else 1 : Fin 2)) : ℕ) = _
      split_ifs <;> rfl
  constructor
  · intro h
    have hb : ∀ i, IsBetween (I i) s (c i) := fun i a ha ↦ by
      rcases h.side i a with ⟨h', -⟩ | ⟨h', -⟩
      · exact h'.not_ge ha.2
      · exact h'.not_ge ha.1
    refine ⟨hb, funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦
      Fin.ext ((hval i a).trans ?_)))⟩
    rcases h.side i a with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [if_pos h₁]
      change 4 * (((t i).toOrderHom a : ℕ) : ℝ) - 1 ≤ -1 at h₂
      have : (((t i).toOrderHom a : ℕ) : ℝ) ≤ 0 := by linarith
      exact (Nat.le_zero.1 (by exact_mod_cast this)).symm
    · rw [if_neg fun h' ↦ (h'.trans (h₁.trans ((I i).lt a s))).false]
      change 1 ≤ 4 * (((t i).toOrderHom a : ℕ) : ℝ) - 3 at h₂
      have : (1 : ℝ) ≤ (((t i).toOrderHom a : ℕ) : ℝ) := by linarith
      exact (le_antisymm (hlt i a) (by exact_mod_cast this)).symm
  · rintro ⟨hb, rfl⟩
    refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i a ↦ ?_⟩
    · show -3 ≤ 4 * (((slotAt I s c i).toOrderHom 0 : ℕ) : ℝ) - 3
      linarith [Nat.cast_nonneg (α := ℝ) ((slotAt I s c i).toOrderHom 0 : ℕ)]
    · show 4 * (((slotAt I s c i).toOrderHom (Fin.last _) : ℕ) : ℝ) - 1 ≤ 3
      have : (((slotAt I s c i).toOrderHom (Fin.last _) : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast hlt i _
      linarith
    · by_cases h : (I i).b a s < c i
      · refine Or.inl ⟨h, ?_⟩
        show 4 * (((slotAt I s c i).toOrderHom a : ℕ) : ℝ) - 1 ≤ -1
        rw [hval, if_pos h]
        norm_num
      · refine Or.inr ⟨not_le.1 fun h' ↦ hb i a ⟨h', not_lt.1 h⟩, ?_⟩
        show 1 ≤ 4 * (((slotAt I s c i).toOrderHom a : ℕ) : ℝ) - 3
        rw [hval, if_neg h]
        norm_num

end Side

section Slot

variable {k n j : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G G₀ : MarkCondition k (n + 1) V} (h₀ : IsGoodOffHorizontal π G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- **At the centres of the families of a slot** the selected standard intervals are on the same
sides. -/
theorem isStandardSide_morseCentre {L : SimplexCategoryᵒᵖ} (z : (morseSlot h₀ hle j t).obj L)
    (s : ExtSimplex L.unop.len) :
    IsStandardSide (d := k + n) (morseStepFamily (k := k) (n := n) h₀ hle j z.1).I
      (fun i ↦ (standardIntervals (capLengths k n i) L.unop.len).reindex (t.1 i).toOrderHom)
      (morseCentre (k := k) (n := n) h₀ hle j z.1 s) s := by
  have h := isCentredStep_morseChartSub (π := π) h₀ hle j
  have hp := h.isPoint_centre z.1 s
  exact isStandardSide_reindex_iff.2
    ⟨(newMarking π G₀).isBetween hp, h.slotAt_of_mem_slotPart z hp⟩

end Slot

namespace SaddleGraph

variable {k n j l : ℕ} {Γ : SaddleGraph k n j l} {P : Γ.StraightPath} {ξ : Progress l}

/-- **The moved intervals are on the same sides** of the moved centre. -/
theorem isStandardSide_movedIntervals {K : Fin (k + (n + 1)) → ℕ}
    {I J : ∀ i, IntSimplex (K i) l} {s : ExtSimplex l}
    (h : IsStandardSide (d := k + n) I J (Γ.centre s) s) :
    IsStandardSide (d := k + n) (movedIntervals ξ I J) J ((Γ.staged P ξ).centre s) s := by
  refine ⟨h.le_three, fun i a ↦ ?_⟩
  obtain ⟨h₀, h₁⟩ := ξ.mem_Icc 4 s
  have key : ∀ θ ∈ Icc (0 : ℝ) 1,
      ((I i).b a s < Γ.centre s i ∧ (J i).b a s ≤ -1 →
        (1 - θ) * (I i).b a s + θ * (J i).b a s < (1 - θ) * Γ.centre s i) ∧
      (Γ.centre s i < (I i).a a s ∧ 1 ≤ (J i).a a s →
        (1 - θ) * Γ.centre s i < (1 - θ) * (I i).a a s + θ * (J i).a a s) := fun θ hθ ↦ by
    rcases hθ.1.eq_or_lt with e | e
    · rw [← e]
      exact ⟨fun h ↦ by linarith [h.1], fun h ↦ by linarith [h.1]⟩
    · constructor <;> rintro ⟨h, h'⟩ <;> nlinarith [hθ.2]
  obtain ⟨r, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last (n := k + n) i
  · rw [centre_staged_castSucc]
    obtain ⟨ea, eb⟩ := movedIntervals_castSucc ξ I J r a s
    exact (h.side _ a).imp (fun hs ↦ ⟨eb.trans_lt ((key _ ⟨h₀, h₁⟩).1 hs), hs.2⟩)
      fun hs ↦ ⟨((key _ ⟨h₀, h₁⟩).2 hs).trans_eq ea.symm, hs.2⟩
  · rw [centre_staged_last]
    obtain ⟨ea, eb⟩ := movedIntervals_last ξ I J a s
    have hθ : ξ.step 4 s * ξ.step 4 s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_self_nonneg _, mul_le_one₀ h₁ h₀ h₁⟩
    exact (h.side _ a).imp (fun hs ↦ ⟨eb.trans_lt ((key _ hθ).1 hs), hs.2⟩)
      fun hs ↦ ⟨((key _ hθ).2 hs).trans_eq ea.symm, hs.2⟩

/-- **As the intervals and the centre move the slot stays.** -/
theorem slotAt_movedIntervals {K : (Fin (k + n + 1) → SimplexCategory)ᵒᵖ}
    {I : ∀ i, IntSimplex (K.unop i).len l} {s : ExtSimplex l}
    {t : K.unop ⟶ HigherCat.cellIndex (k + n + 1) (k + n + 1)}
    (h : IsStandardSide (d := k + n) I
      (fun i ↦ (standardIntervals _ l).reindex (t i).toOrderHom) (Γ.centre s) s) :
    slotAt (movedIntervals ξ I fun i ↦ (standardIntervals _ l).reindex (t i).toOrderHom) s
      ((Γ.staged P ξ).centre s) = t :=
  (isStandardSide_reindex_iff.1 (isStandardSide_movedIntervals h)).2

end SaddleGraph

end TangleGeneral.Higher
