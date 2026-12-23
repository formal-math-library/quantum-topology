/-
A flip done and undone in the layout world.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Classification.Agree
import Canon.ThreeDIndex.Invariance.Proofs.Filling.BackForth

/-!
# A back and forth between two layouts

If two layouts agree off one orbit of 2-cells and on it the triangulations of the second are those
of the first with a flip and its inverse inserted, then the second lays out what some layout lays
out which is literally the first with two flips inserted.

## Main results

* `SpineCalculus.IsChoiceLayout.exists_isBackForth`
-/

noncomputable section

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells TuraevViro
  TuraevViro.GluedTetrahedra
open SpineCalculus.EpsteinPenner SpineCalculus.PolygonFlips
open scoped Manifold MatrixGroups OnePoint Classical

namespace SpineCalculus

namespace Filling

variable {ι : Type*} {L L' : Layout ι} {F : Finset ι} {A B : Triangles ι}
  {l r : List (Triangles ι)}

/-- The numbers of flips and the triangulations when a back and forth is inserted. -/
theorem Layout.stages_of_insert (e : L.stageList F = l ++ A :: r)
    (e' : L'.stageList F = l ++ A :: B :: A :: r) :
    l.length ≤ L.len F ∧ L'.len F = L.len F + 2 ∧
      (∀ j ≤ l.length, L'.stage F j = L.stage F j) ∧
      ∀ j, l.length ≤ j → j ≤ L.len F → L'.stage F (j + 2) = L.stage F j := by
  have hn := congrArg List.length e
  have hn' := congrArg List.length e'
  simp only [Layout.stageList, List.length_map, List.length_range, List.length_append,
    List.length_cons] at hn hn'
  have g : ∀ {L : Layout ι} {w : List (Triangles ι)}, L.stageList F = w → ∀ {j} (hj : j < w.length),
      L.stage F j = w[j] := by
    rintro L _ rfl j hj
    simp [Layout.stageList]
  refine ⟨by omega, by omega, fun j hj => ?_, fun j hj hjn => ?_⟩
  · rw [g e (by simp; omega), g e' (by simp; omega)]
    rcases hj.lt_or_eq with h | rfl
    · simp [List.getElem_append_left h]
    · simp
  · rw [g e (by simp; omega), g e' (by simp; omega)]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [Nat.add_assoc, Nat.add_sub_cancel_left]
    cases i <;> simp

end Filling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {S : CompleteStructure ↥((𝓡∂ 3).interior M)} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {hS : S.IsOriented}
  {h : S.IsCuspCoordinates m l g a b} {hk : 0 < k}
  {R : Space → Finset (Fin 4 → CuspSite hS g)}

/-- **A back and forth, normalised.** If `L'` has on the orbit of `F₀` the triangulations of `L`
with a flip and its inverse inserted, a layout that is `L` with two flips inserted lays out
whatever `L'` does. -/
theorem IsChoiceLayout.exists_isBackForth {L L' : Filling.Layout (CuspSite hS g)}
    (hL : IsChoiceLayout h hk R L) (hL' : IsChoiceLayout h hk R L')
    {F₀ : Finset (CuspSite hS g)} (hF₀ : Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F₀)
    (hoff : L.AgreeOff S.Γ F₀ L') {A B : Triangles (CuspSite hS g)}
    {p r : List (Triangles (CuspSite hS g))} (e : L.stageList F₀ = p ++ A :: r)
    (e' : L'.stageList F₀ = p ++ A :: B :: A :: r) :
    ∃ L₁, IsChoiceLayout h hk R L₁ ∧
      (∀ (T : GluedTetrahedra M) (v : T.Lift S → Fin 4 → OnePoint ℂ),
        IsLaidOut h hk R L' T v → IsLaidOut h hk R L₁ T v) ∧
      Filling.IsBackForth (cuspSites (hΓ := hS) hk h) L L₁
        (fun F => ∃ γ : S.Γ, F₀.image (γ • ·) = F) p.length := by
  obtain ⟨hpn, hlen, hle, hge⟩ := Filling.Layout.stages_of_insert e e'
  set i := p.length with hi
  set n := L.len F₀ with hn
  set q : ℕ → Fin 4 → CuspSite hS g := fun j =>
    if j < i then L.flip F₀ j else if j < i + 2 then L'.flip F₀ j else L.flip F₀ (j - 2) with hq
  set W : ℕ → Triangles (CuspSite hS g) := fun j =>
    if j ≤ i then L.stage F₀ j else if j = i + 1 then L'.stage F₀ j else L.stage F₀ (j - 2)
    with hW
  have hWlow : ∀ j ≤ i, W j = L.stage F₀ j := fun j hj => by simp [hW, hj]
  have hWhigh : ∀ j, i ≤ j → W (j + 2) = L.stage F₀ j := fun j hj => by
    simp [hW, show ¬ j + 2 ≤ i by omega]
    omega
  have hW' : ∀ j ≤ n + 2, W j = L'.stage F₀ j := fun j hj => by
    rcases le_or_gt j i with h1 | h1
    · rw [hWlow j h1, hle j h1]
    rcases (show i + 1 ≤ j from h1).lt_or_eq with h2 | h2
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      rw [hWhigh j (by omega), hge j (by omega) (by omega)]
    · subst h2
      simp [hW]
  obtain ⟨L₁, hL₁, hE₁, htri, hbel, habv, hon, hnot⟩ :=
    Filling.exists_relist hL.isLayout hL.isEquivariant hF₀ (n + 2) q W (hWlow 0 i.zero_le)
      (hWhigh n hpn)
      (fun j hj => hW' j hj ▸ hL'.isLayout.isTriangulation F₀ hF₀ j (hlen ▸ hj))
      (fun j hj => by
        rcases lt_or_ge j i with h1 | h1
        · rw [hWlow j h1.le, hWlow (j + 1) h1]
          simpa [hq, h1] using hL.isLayout.isFlip F₀ hF₀ j (by omega)
        rcases lt_or_ge j (i + 2) with h2 | h2
        · rw [hW' j hj.le, hW' (j + 1) hj]
          simpa [hq, h1.not_gt, h2] using hL'.isLayout.isFlip F₀ hF₀ j (by omega)
        · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
          rw [hWhigh j (by omega), show j + 2 + 1 = j + 1 + 2 by omega, hWhigh (j + 1) (by omega)]
          simpa [hq, h1.not_gt, h2.not_gt] using hL.isLayout.isFlip F₀ hF₀ j (by omega))
  have hC : IsChoiceLayout h hk R L₁ := ⟨hL₁, hE₁, fun A hA => htri ▸ hL.tri_eq A hA⟩
  have orbit : ∀ γ : S.Γ, L.len (F₀.image (γ • ·)) = n ∧
      (∀ j, L.flip (F₀.image (γ • ·)) j = fun c => γ • L.flip F₀ j c) ∧
      ∀ j, L.stage (F₀.image (γ • ·)) j = (L.stage F₀ j).image (Finset.image (γ • ·)) := fun γ =>
    let t := hL.isEquivariant.twoCell γ F₀ hF₀
    ⟨t.2.2.1, fun j => funext fun c => t.2.2.2.1 j c, t.2.2.2.2⟩
  have hstage_le : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
      (∃ γ : S.Γ, F₀.image (γ • ·) = F) → ∀ j ≤ i, L₁.stage F j = L.stage F j := by
    rintro _ - ⟨γ, rfl⟩ j hj
    rw [(hon γ).2.2 j, (orbit γ).2.2 j, hWlow j hj]
  have hstage_ge : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
      (∃ γ : S.Γ, F₀.image (γ • ·) = F) → ∀ j, i ≤ j → L₁.stage F (j + 2) = L.stage F j := by
    rintro _ - ⟨γ, rfl⟩ j hj
    rw [(hon γ).2.2 _, (orbit γ).2.2 j, hWhigh j hj]
  have hlen_on : ∀ F, Filling.IsTwoCell (cuspSites (hΓ := hS) hk h) F →
      (∃ γ : S.Γ, F₀.image (γ • ·) = F) → L₁.len F = L.len F + 2 ∧ i ≤ L.len F := by
    rintro _ - ⟨γ, rfl⟩
    rw [(hon γ).1, (orbit γ).1]
    exact ⟨rfl, hpn⟩
  refine ⟨L₁, hC, fun T v hT => hT.congr hL' hC (by rw [hbel, hoff.2.1])
    (by rw [habv, hoff.2.2.1]) (IsChoiceLayout.stageList_eq_of_agreeOff hL' hC hF₀
      ⟨by rw [htri, hoff.1], by rw [hbel, hoff.2.1], by rw [habv, hoff.2.2.1], fun F hF => ?_⟩ ?_),
        ?_⟩
  · obtain ⟨e₁, e₂, e₃⟩ := hnot F hF
    obtain ⟨f₁, f₂, f₃⟩ := hoff.2.2.2 F hF
    exact ⟨e₁.trans f₁.symm, e₂.trans f₂.symm, e₃.trans f₃.symm⟩
  · obtain ⟨h1, -, h3⟩ := hon 1
    simp only [one_smul, Finset.image_id'] at h1 h3
    simp only [Filling.Layout.stageList, h1, hlen]
    refine List.map_congr_left fun j hj => ?_
    rw [h3, hW' j (Nat.lt_succ_iff.1 (List.mem_range.1 hj))]
    exact (Finset.image_congr fun t _ => Finset.image_id').trans Finset.image_id'
  · refine
      { tri := htri
        below := hbel
        above := habv
        len_off := fun F _ hΦ => (hnot F (not_exists.1 hΦ)).1
        flip_off := fun F _ hΦ => (hnot F (not_exists.1 hΦ)).2.1
        stage_off := fun F _ hΦ => (hnot F (not_exists.1 hΦ)).2.2
        le_len := fun F hF hΦ => (hlen_on F hF hΦ).2
        len_on := fun F hF hΦ => (hlen_on F hF hΦ).1
        flip_lt := ?_
        flip_ge := ?_
        stage_le := hstage_le
        stage_ge := hstage_ge
        newPair_back := ?_
        oldPair_back := ?_ }
    · rintro _ - ⟨γ, rfl⟩ j hj
      funext c
      rw [(hon γ).2.1 j c, (orbit γ).2.1 j]
      simp [hq, hj]
    · rintro _ - ⟨γ, rfl⟩ j hj
      funext c
      rw [(hon γ).2.1 _ c, (orbit γ).2.1 j]
      simp [hq, show ¬ j + 2 < i by omega, show ¬ j + 2 < i + 2 by omega]
    all_goals
      intro F hF hΦ
      have hs := (hL₁.isFlipSequence hF)
      obtain ⟨e₁, e₂⟩ := hlen_on F hF hΦ
      have key : L₁.stage F (i + 2) = L₁.stage F i :=
        (hstage_ge F hF hΦ i le_rfl).trans (hstage_le F hF hΦ i le_rfl).symm
      ext t
      have k₀ := hs.mem_oldPair_iff (k := i) (t := t) (by omega)
      have k₁ := hs.mem_oldPair_iff (k := i + 1) (t := t) (by omega)
      simp only [show i + 1 + 1 = i + 2 from rfl, key] at k₁
      simp only [k₁.1, k₁.2, k₀.1, k₀.2]

end SpineCalculus

end
