import Canon.TangleGeneral.Higher.Proofs.Birth.GraphValues
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.NewMiddleKeep

/-!
# Tangles with the same points and other values

That a member is a star is read on its points, and so is, for stars with charts whose data are
allowed, being new in the middle.  So a marked tangle with the points and boxes of one in the part
at the births and its new middle is in both as soon as it is in the class and its members have
charts with the data in the condition: moving values alone keeps the part.

## Main results

* `TangleGeneral.Higher.isStarMember_iff_of_base_eq`: stars are read on the points.
* `TangleGeneral.Higher.new_middle_iff_of_toPBordSimplex_eq`: so is the new middle of stars.
* `TangleGeneral.Higher.mem_birthPart_inf_newPart_of_toPBordSimplex_eq`: **the part and its new
  middle.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}

/-- **Stars are read on the points and boxes.** -/
theorem isStarMember_iff_of_base_eq {μ ν : TangMember π K} (h : μ.base = ν.base) :
    IsStarMember μ ↔ IsStarMember ν := by
  have hf : memberFibre μ = memberFibre ν := by rw [memberFibre, memberFibre, h]
  simp only [IsStarMember, memberFoldPoints, memberTangents, hf, h]

variable {σ₁ σ₂ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
  (pathStart (markProj π (Mark k n))) K l}

/-- Tangles with the same points and boxes have the same stars. -/
theorem isStarMember_simplexMembers_iff_of_eq (e : σ₁.toPBordSimplex = σ₂.toPBordSimplex)
    (s : ExtSimplex l) :
    IsStarMember (simplexMembers σ₁ s) ↔ IsStarMember (simplexMembers σ₂ s) :=
  isStarMember_iff_of_base_eq
    (congrArg (fun σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l ↦
      (stableTuple σ).toFamily.member s) e)

/-- **The new middle of stars with charts is read on the points.** -/
theorem new_middle_iff_of_toPBordSimplex_eq (e : σ₁.toPBordSimplex = σ₂.toPBordSimplex)
    (hn : 1 ≤ n) (hc : HasMemberCharts σ₂.toPBordSimplex p)
    (hstar : ∀ s, IsStarMember (simplexMembers σ₂ s))
    (h₁ : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers σ₁ s))
    (h₂ : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers σ₂ s)) :
    ((∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers σ₁ s)) ∧
        ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers σ₁ s)) ↔
      (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers σ₂ s)) ∧
        ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers σ₂ s) := by
  have hat : ∀ s, IsStarAt σ₂.toPBordSimplex s := fun s ↦
    (isStarMember_simplexMembers_iff σ₂ σ₂.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ σ₂.toPBordSimplex.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hc s).1 (hstar s)
  rw [new_middle_iff σ₁ hn (e ▸ hc) h₁ (e ▸ hat), new_middle_iff σ₂ hn hc h₂ hat, e]

variable {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  {ρ₁ ρ₂ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len}

/-- **The same points and allowed data keep the part at the births and its new middle.** -/
theorem mem_birthPart_inf_newPart_of_toPBordSimplex_eq
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 1 ≤ n)
    (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
    (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
    (e : ρ₂.toPBordSimplex = ρ₁.toPBordSimplex)
    (hρ : ρ₁ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L)
    (hform : ∀ s, ∃ dom φ F sh,
      IsBirthChart (l := 0) p (memberOverPoint ρ₂.toPBordSimplex.M s) dom φ F sh ∧
        HasMemberAxisData p Q (simplexMembers ρ₂ s) dom φ F)
    (hB : B.Mem (K := d) (l := L) ρ₂) :
    ρ₂ ∈ (birthPart π p Q B IsStarMember d ⊓ newPart h.mem_of_simplicial d).obj L := by
  have hstar : ∀ s, IsStarMember (simplexMembers ρ₂ s) := fun s ↦
    (isStarMember_simplexMembers_iff_of_eq e s).2 (hρ.1.2 s)
  have hmem : ρ₂ ∈ (birthPart π p Q B IsStarMember d).obj L :=
    mem_birthPart_of_memberCharts hπ ρ₂ hB hstar hform
  have hc : HasMemberCharts ρ₂.toPBordSimplex p := fun s ↦ by
    obtain ⟨dom, φ, F, sh, hch, -⟩ := hform s
    exact ⟨dom, φ, F, sh, hch⟩
  exact ⟨hmem, (mem_newPart_iff_new_middle h hBP hmem).2
    ((new_middle_iff_of_toPBordSimplex_eq e.symm hn hc hstar (hall _ hρ.1.1.2) (hall _ hB)).1
      ((mem_newPart_iff_new_middle h hBP hρ.1).1 hρ.2))⟩

end TangleGeneral.Higher
