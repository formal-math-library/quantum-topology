import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValuesKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightKeep

/-!
# Equal axes keep the part at the births and its new middle

Whether members with charts are stars, and new in the middle, is read from the boxes, from the
axis values over which they have points of the fold and from the values there.  The member of a
straight frame at a time has these values from the axis and the profile of that time alone.  So
graphs of two frames whose axes at two times agree are in the part at the births and its new
middle together, as soon as their data along the axis are in the condition.

## Main results

* `TangleGeneral.Higher.mem_birthPart_inf_newPart_of_fold_eq`: equal folds keep the part.
* `TangleGeneral.Higher.IsStraightFrame.mem_birthPart_inf_newPart_of_axis_eq`: **equal axes keep
  the part.**
-/

open CategoryTheory Opposite Matrix Set Filter HigherBord HigherTangle
open CobordismGeneral (axisRestriction CriticalData)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  {ρ₁ ρ₂ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len}

/-- **Equal boxes, axis values over the folds and values there keep the part at the births and its
new middle**, for tangles with charts and allowed data. -/
theorem mem_birthPart_inf_newPart_of_fold_eq
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 1 ≤ n)
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (eI : ρ₂.toPBordSimplex.I = ρ₁.toPBordSimplex.I)
    (hc : HasMemberCharts ρ₁.toPBordSimplex p)
    (efold : ∀ s, foldSet ρ₂.toPBordSimplex s = foldSet ρ₁.toPBordSimplex s)
    (evalue : ∀ s, ∀ Y ∈ foldSet ρ₁.toPBordSimplex s,
      foldValue ρ₂.toPBordSimplex (Y, s) = foldValue ρ₁.toPBordSimplex (Y, s))
    (hρ : ρ₁ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)
    (hform : ∀ s, ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint ρ₂.toPBordSimplex.M s) dom φ F sh ∧
        HasMemberAxisData p Q (simplexMembers ρ₂ s) dom φ F)
    (hB : B.Mem (K := d) (l := L) ρ₂) :
    ρ₂ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  have hc₂ : HasMemberCharts ρ₂.toPBordSimplex p := fun s ↦ by
    obtain ⟨dom, φ, F, sh, hch, -⟩ := hform s
    exact ⟨dom, φ, F, sh, hch⟩
  have hself : ∀ (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len),
      HasMemberCharts ρ.toPBordSimplex p →
        ∀ s, IsStarMember (simplexMembers ρ s) ↔ IsStarAt ρ.toPBordSimplex s := fun ρ hρc s ↦
    isStarMember_simplexMembers_iff ρ ρ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ ρ.toPBordSimplex.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hρc s
  have hv : foldValue ρ₂.toPBordSimplex = foldValue ρ₁.toPBordSimplex := funext fun z ↦ by
    by_cases hz : z.1 ∈ foldSet ρ₁.toPBordSimplex z.2
    · exact evalue z.2 z.1 hz
    · rw [foldValue, foldValue, dif_neg hz, dif_neg (efold z.2 ▸ hz), eI]
  have hat₁ : ∀ s, IsStarAt ρ₁.toPBordSimplex s := fun s ↦ (hself ρ₁ hc s).1 (hρ.1.2 s)
  have hat₂ : ∀ s, IsStarAt ρ₂.toPBordSimplex s := fun s ↦ by
    simpa only [IsStarAt, RisesAt, eI, efold, hv] using hat₁ s
  have hmem : ρ₂ ∈ (birthPart π p Q B IsStarMember d).obj L :=
    mem_birthPart_of_memberCharts hπ ρ₂ hB (fun s ↦ (hself ρ₂ hc₂ s).2 (hat₂ s)) hform
  refine ⟨hmem, (mem_newPart_iff_new_middle h hBP hmem).2
    ((new_middle_iff ρ₂ hn hc₂ (hall _ hB) hat₂).2 ?_)⟩
  simpa only [efold, hv] using (new_middle_iff ρ₁ hn hc (hall _ hρ.1.1.2) hat₁).1
    ((mem_newPart_iff_new_middle h hBP hρ.1).1 hρ.2)

variable {ι : Type} [Fintype ι] {ax : Fin (k + n)}
  {R R' : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F F' : StraightFrame k n i L.unop.len} {J : ∀ a, IntSimplex (d.unop a).len L.unop.len}
  {w w' : Fin (L.unop.len + 1) → ℝ}

/-- **Graphs of frames with equal axes at two times are in the part together**, when the data of
the second along the axis are in the condition. -/
theorem IsStraightFrame.mem_birthPart_inf_newPart_of_axis_eq (hF : IsStraightFrame R F)
    (hF' : IsStraightFrame R' F') (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hn : 0 < n) (hp : (p : ℕ) = i) (hax : (ax : ℕ) + 1 = k + n)
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hle : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π) (a₀ : ι)
    (hR : ∀ (s : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)),
      i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (hR' : ∀ (s : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)),
      i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R' s.1 a₀ *ᵥ x) a = F'.lift s.1 x r)
    (haxis : ∀ (s : ExtSimplex L.unop.len) Y,
      F'.axisPoint ax (StraightFrame.moveTime w' s.1) Y s.1 =
        F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1)
    (hI : ρ₁.toPBordSimplex.I = J)
    (hM : ρ₁.toPBordSimplex.M = planeGraphSet F.centre F.plane (F.timedHeight ax w) J)
    (hI' : ρ₂.toPBordSimplex.I = J)
    (hM' : ρ₂.toPBordSimplex.M = planeGraphSet F'.centre F'.plane (F'.timedHeight ax w') J)
    (hρ : ρ₁ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)
    (hform : ∀ s, ∃ dom φ G sh,
      IsBirthChart (l := 0) p (memberOverPoint ρ₂.toPBordSimplex.M s) dom φ G sh ∧
        HasMemberAxisData p Q (simplexMembers ρ₂ s) dom φ G) :
    ρ₂ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  have hB : B.Mem (K := d) (l := L) ρ₂ := hle _ fun s ↦ by
    obtain ⟨dom, φ, G, sh, hch, hd⟩ := hform s
    exact hasBirthFormNear_of_memberChart hπ hch hd
  have hchart : ∀ s, (∃ dom φ G sh,
      IsBirthChart (l := 0) p (memberOverPoint ρ₁.toPBordSimplex.M s) dom φ G sh) ∧
      ∀ Y, (Y ∈ foldSet ρ₂.toPBordSimplex s ↔ Y ∈ foldSet ρ₁.toPBordSimplex s) ∧
        (Y ∈ foldSet ρ₁.toPBordSimplex s →
          foldValue ρ₂.toPBordSimplex (Y, s) = foldValue ρ₁.toPBordSimplex (Y, s)) := fun s ↦ by
    obtain ⟨dom, φ, G, sh, hch, hG, hdom⟩ := hF.exists_isBirthChart hn hp hax a₀ (hR s) w J
    obtain ⟨dom', φ', G', sh', hch', hG', hdom'⟩ :=
      hF'.exists_isBirthChart hn hp hax a₀ (hR' s) w' J
    rw [← hM] at hch
    rw [← hM'] at hch'
    refine ⟨⟨dom, φ, G, sh, hch⟩, fun Y ↦ ?_⟩
    have e : Y ∈ foldSet ρ₂.toPBordSimplex s ↔ Y ∈ foldSet ρ₁.toPBordSimplex s := by
      rw [mem_foldSet_iff hn hch', mem_foldSet_iff hn hch, hdom, hdom', haxis]
    refine ⟨e, fun hY ↦ ?_⟩
    rw [foldValue_eq hn hch' (e.2 hY), foldValue_eq hn hch hY, hG, hG']
    simpa [StraightFrame.axisPoint] using congrFun (haxis s Y) (Fin.last (k + n))
  exact mem_birthPart_inf_newPart_of_fold_eq h hπ hn hBP hall (hI'.trans hI.symm)
    (fun s ↦ (hchart s).1) (fun s ↦ Set.ext fun Y ↦ ((hchart s).2 Y).1)
    (fun s Y hY ↦ ((hchart s).2 Y).2 hY) hρ hform hB

end TangleGeneral.Higher

end
