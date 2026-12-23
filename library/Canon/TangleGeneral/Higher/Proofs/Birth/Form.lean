import Canon.CobordismGeneral.Generation.Proofs.Forms.Birth
import Canon.TangleGeneral.Continuous.Proofs.Marked.CutModel
import Canon.TangleGeneral.Higher.Proofs.Classes.Slope.Condition

/-!
# The form of a birth for one marked member

A member of marked tangles has the form of a birth with axis `p` when its points, read as points
of bordisms, are a part with a chart of the form of a birth of some family at one parameter, and
along the axis of this chart, in every frame orthonormal for the inner product of the mark, the
data with the second derivative along the axis shrunk towards zero lie in a given condition on
data which record the normalised horizontal coordinates of the frame.  A chart of a larger part
gives the form in every box whose points it covers.

## Main definitions

* `TangleGeneral.Higher.HasFramedAxisData p Q v dom φ F`: the data along the axis.
* `TangleGeneral.Higher.HasBirthForm p Q μ`: the form of a member.

## Main results

* `TangleGeneral.Higher.hasBirthForm_regrid_of_isBirthChart`: charts of larger parts.
* `TangleGeneral.Higher.HasBirthForm.regrid`: smaller boxes keep the form.
-/

open CategoryTheory Set Filter Canon Canon.Bordism HigherBord CobordismLow CobordismGeneral
open CobordismGeneral.Generation (Coord IsBirthChart axisJet)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside isOpen_timesInside)
open TangleGeneral.Labels (regridLabels label_regridLabels_of_mem)

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K K' : Fin (k + (n + 1)) → ℕ} {a : SimplexCategory} {N : ℕ}

/-- **The data along the axis of a patch of members with marks**: at each point of the axis, in
each frame orthonormal for the inner product of the mark and with each second derivative along the
axis between zero and its own, the data lie in the condition. -/
def HasFramedAxisData (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (v : Canon.TopologicalSimplex a.len → TangMember (markProj π (Mark k n)) K)
    (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len))
    (φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1))
    (F : Coord (n + 1) × Canon.TopologicalSimplex a.len → ℝ) : Prop :=
  ∀ q ∈ dom, q.1 = Pi.single p (q.1 p) → ∀ e ∈ (v q.2).base.part 0,
    (inclPoint N (φ q, q.2)).1 = prependTimesEquiv k (n + 1) e → ∀ z, (v q.2).label e = some z →
      ∀ M : Fin (n + 1) → Coord (n + 1),
        IsOrthoFrame z.1.1.2.2.1 (fun i ↦ inclLinear (n + 1) N (fibreDeriv φ q (M i))) →
          ∀ c ∈ uIcc 0 (deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)),
            Q (ofJet (axisJet (fun y ↦ F (y, q.2)) p (q.1 p)
              ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ q)) M
              (slopeLabels z.1.1.2 fun i ↦ inclLinear (n + 1) N (fibreDeriv φ q (M i))) c))

/-- **The form of a birth** with axis `p` and condition `Q` of one marked member: a chart of the
form of a part consisting of its points, with the data along the axis in the condition. -/
def HasBirthForm (p : Fin (n + 1)) (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (μ : TangMember (markProj π (Mark k n)) K) : Prop :=
  ∃ (k' : Fin (n + 1) → ℕ)
    (σ : StructuredFamily (fieldStructure (labelType (n + 1))) 1 k' (SimplexCategory.mk 0))
    (W : Set (Point (n + 1) 0)) (N : ℕ) (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex 0))
    (φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N → ℝ) × Coord (n + 1))
    (F : Coord (n + 1) × Canon.TopologicalSimplex 0 → ℝ)
    (sh : ℝ × Canon.TopologicalSimplex 0 → Coord (n + 1)),
    IsOpen W ∧ W ∩ σ.family.total = Prod.fst ⁻¹' (prependTimesEquiv k (n + 1) '' μ.base.part 0) ∧
      IsBirthChart p (fun _ ↦ True) σ W dom φ F sh ∧
        HasFramedAxisData (a := SimplexCategory.mk 0) p Q (fun _ ↦ μ) dom φ F

variable {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {μ : TangMember (markProj π (Mark k n)) K}

/-- **Boxes in a chart**: a chart of a part of a family at one parameter among the points of a
member, with the data along its axis, gives the form to the member in every box whose points lie
in the part. -/
theorem hasBirthForm_regrid_of_isBirthChart {k' : Fin (n + 1) → ℕ}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) 1 k' (SimplexCategory.mk 0)}
    {W : Set (Point (n + 1) 0)} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex 0)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N → ℝ) × Coord (n + 1)}
    {F : Coord (n + 1) × Canon.TopologicalSimplex 0 → ℝ}
    {sh : ℝ × Canon.TopologicalSimplex 0 → Coord (n + 1)} (hW : IsOpen W)
    (h : IsBirthChart p (fun _ ↦ True) σ W dom φ F sh)
    (hdata : HasFramedAxisData (a := SimplexCategory.mk 0) p Q (fun _ ↦ μ) dom φ F)
    (hsub : W ∩ σ.family.total ⊆ Prod.fst ⁻¹' (prependTimesEquiv k (n + 1) '' μ.base.part 0))
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
    (hcov : ∀ e ∈ μ.base.part 0, e ∈ timesInside lo hi →
      ∀ s, ((prependTimesEquiv k (n + 1) e, s) : Point (n + 1) 0) ∈ W ∩ σ.family.total) :
    HasBirthForm p Q (regridLabels lo hi μ) := by
  let T := prependTimesEquiv k (n + 1)
  let B : Set (Point (n + 1) 0) := (fun z ↦ T.symm z.1) ⁻¹' timesInside lo hi
  have hB : IsOpen (W ∩ B) :=
    hW.inter ((isOpen_timesInside lo hi).preimage (T.symm.continuous.comp continuous_fst))
  refine ⟨k', σ, W ∩ B, N, _, φ, F, sh, hB, ?_, h.restrict hB fun z hz ↦ hz.1.1,
    fun q hq hax e he hqe z hz ↦ ?_⟩
  · ext z
    constructor
    · rintro ⟨⟨hzW, hzB⟩, hzσ⟩
      obtain ⟨e, he, hze⟩ := hsub ⟨hzW, hzσ⟩
      refine ⟨e, ⟨he, ?_⟩, hze⟩
      simpa [B, T, ← hze] using hzB
    · rintro ⟨e, ⟨he, hbox⟩, hze⟩
      obtain ⟨hW', hσ⟩ := hcov e he hbox z.2
      rw [hze] at hW' hσ
      exact ⟨⟨hW', by simpa [B, T, ← hze] using hbox⟩, hσ⟩
  · have hz' : μ.label e = some z := (label_regridLabels_of_mem μ he.2).symm.trans hz
    exact hdata q hq.1 hax e he.1 hqe z hz'

/-- **Smaller boxes keep the form.** -/
theorem HasBirthForm.regrid (h : HasBirthForm p Q μ) (lo hi : ∀ i, Fin (K' i + 1) → ℝ) :
    HasBirthForm p Q (regridLabels lo hi μ) := by
  obtain ⟨k', σ, W, N, dom, φ, F, sh, hW, heq, hc, hdata⟩ := h
  exact hasBirthForm_regrid_of_isBirthChart hW hc hdata heq.subset lo hi fun e he _ s ↦
    heq.ge (show ((prependTimesEquiv k (n + 1) e, s) : Point (n + 1) 0) ∈
      Prod.fst ⁻¹' (prependTimesEquiv k (n + 1) '' μ.base.part 0) from mem_image_of_mem _ he)

end TangleGeneral.Higher
