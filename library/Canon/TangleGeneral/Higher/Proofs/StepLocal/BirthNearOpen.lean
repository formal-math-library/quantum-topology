import Canon.TangleGeneral.Continuous.Proofs.OpenCondition
import Canon.TangleGeneral.Excision.Proofs.Margins.Parameters
import Canon.TangleGeneral.Higher.Proofs.Birth.FormMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass

/-!
# The form of a birth near the centred box is an open condition on members

The form of a birth depends only on the points and the values of a member.  So the form near the
centred box is a condition on members and their values, and by the box margins of the form it is
open along families of marked members.

## Main results

* `TangleGeneral.Higher.HasBirthForm.congr`: the form depends on points and values.
* `TangleGeneral.Higher.HasBirthForm.trim_le`: smaller trimmings keep the form.
* `TangleGeneral.Higher.hasBirthFormNearOn_iff`: the form near the centred box as such a
  condition.
* `TangleGeneral.Higher.isOpenMemberCondition_hasBirthFormNear`: the openness.
-/

open Set Canon.Bordism HigherBord CobordismGeneral
open HigherTangle (basePlane)
open TangleGeneral.Continuous
open TangleGeneral.Excision (trimLo trimHi timesInside)
open TangleGeneral.Labels (labelModel regridLabels label_regridLabels_of_mem
  label_regridLabels_of_notMem)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {μ μ' : TangMember (markProj π (Mark k n)) K}

/-- **The form of a birth depends only on the points and the values** of a member. -/
theorem HasBirthForm.congr (h : HasBirthForm p Q μ) (hpart : μ'.base.part 0 = μ.base.part 0)
    (hval : ∀ e, markValue μ' e = markValue μ e) : HasBirthForm p Q μ' := by
  obtain ⟨k', σ, W, N, dom, φ, F, sh, hW, heq, hc, hdata⟩ := h
  refine ⟨k', σ, W, N, dom, φ, F, sh, hW, by rw [hpart]; exact heq, hc,
    fun q hq hax e he hee z hz M hM c hc ↦ ?_⟩
  have hz' : markValue μ e = some z.1.1.2 := by rw [← hval]; simp [markValue, hz]
  obtain ⟨z', hz', hzz⟩ := Option.map_eq_some_iff.1 hz'
  have := hdata q hq hax e (hpart ▸ he) hee z' hz' M (by rw [hzz]; exact hM) c hc
  rwa [hzz] at this

/-- The form on a trimmed box stays on smaller trimmed boxes. -/
theorem HasBirthForm.trim_le (hlt : ∀ i j, μ.base.lo i j < μ.base.hi i j) {c d : ℝ}
    (h : HasBirthForm p Q ((labelModel (markProj π (Mark k n))).trimMember c μ)) (hdc : d ≤ c) :
    HasBirthForm p Q ((labelModel (markProj π (Mark k n))).trimMember d μ) := by
  have hle : ∀ i, trimLo c μ.base.lo μ.base.hi i 0 ≤ trimLo d μ.base.lo μ.base.hi i 0 ∧
      trimHi d μ.base.lo μ.base.hi i (Fin.last _) ≤
        trimHi c μ.base.lo μ.base.hi i (Fin.last _) := fun i ↦ by
    have h₀ := hlt i 0
    have h₁ := hlt i (Fin.last _)
    constructor <;> simp only [trimLo, trimHi] <;> nlinarith
  rw [show (labelModel (markProj π (Mark k n))).trimMember d μ = _ from
    ((labelModel (markProj π (Mark k n))).regrid_regrid μ hle).symm]
  exact h.regrid _ _

/-- The form near the centred box depends only on the base and the values. -/
theorem HasBirthFormNear.congr (h : HasBirthFormNear p Q μ) (hbase : μ'.base = μ.base)
    (hval : markValue μ' = markValue μ) : HasBirthFormNear p Q μ' := by
  obtain ⟨hI, c, hc, hf⟩ := h
  refine ⟨by rw [hbase]; exact hI, c, hc, ?_⟩
  show HasBirthForm p Q (regridLabels (trimLo c μ'.base.lo μ'.base.hi)
    (trimHi c μ'.base.lo μ'.base.hi) μ')
  rw [hbase]
  refine hf.congr (by show μ'.base.part 0 ∩ _ = μ.base.part 0 ∩ _; rw [hbase]; rfl) fun e ↦ ?_
  show markValue (regridLabels _ _ μ') e = markValue (regridLabels _ _ μ) e
  by_cases he : e ∈ timesInside (trimLo c μ.base.lo μ.base.hi) (trimHi c μ.base.lo μ.base.hi)
  · refine ((congrArg (Option.map _) (label_regridLabels_of_mem μ' he)).trans
      (congrFun hval e)).trans ?_
    exact (congrArg (Option.map _) (label_regridLabels_of_mem μ he)).symm
  · refine (congrArg (Option.map _) (label_regridLabels_of_notMem μ' he)).trans ?_
    exact (congrArg (Option.map _) (label_regridLabels_of_notMem μ he)).symm

variable (π p Q) in
/-- The form near the centred box as a condition on bases and values. -/
def HasBirthFormNearOn (b : FamilyMember (k + (n + 1)) 1 K)
    (u : Canon.Bordism.Ambient (k + (n + 1)) → Option (Mark k n)) : Prop :=
  ∃ μ : TangMember (markProj π (Mark k n)) K,
    μ.base = b ∧ markValue μ = u ∧ HasBirthFormNear p Q μ

/-- At members it is the form near the centred box. -/
theorem hasBirthFormNearOn_iff :
    HasBirthFormNearOn π p Q μ.base (markValue μ) ↔ HasBirthFormNear p Q μ :=
  ⟨fun ⟨_, hb, hu, h⟩ ↦ h.congr hb.symm hu.symm, fun h ↦ ⟨μ, rfl, rfl, h⟩⟩

/-- **The form near the centred box is an open condition on members.** -/
theorem isOpenMemberCondition_hasBirthFormNear
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q)
    (G : MarkCondition k (n + 1) (Mark k n)) :
    IsOpenMemberCondition (K := K) G π (HasBirthFormNearOn π p Q) := by
  intro P _ _ _ _ v hv
  convert Excision.CutModel.HasBoxMargin.isOpen_exists_trimMember (M := markedCutModel G π)
    (hasBoxMargin_hasBirthForm (p := p) hπ hQ) (isFamily_markedCutModel_iff.2 hv)
    (r := 0) le_rfl using 1
  ext s
  have hI : (∀ i j, (v s).base.lo i j < (v s).base.hi i j) ∧
      (∀ i, Monotone ((v s).base.lo i)) ∧ ∀ i, Monotone ((v s).base.hi i) := by
    obtain ⟨F, hF⟩ := hv.isTangFamily.isMemberFamily
    rw [← congrFun hF s]
    exact ⟨fun i j ↦ F.grid.lo_lt_hi i j s, fun i ↦ F.grid.monotone_lo i s,
      fun i ↦ F.grid.monotone_hi i s⟩
  refine hasBirthFormNearOn_iff.trans ⟨fun ⟨_, c, hc, h⟩ ↦
    ⟨c / 2, ⟨by linarith [hc.1], by linarith [hc.2]⟩, h.trim_le hI.1 (by linarith [hc.1])⟩,
    fun ⟨c, hc, h⟩ ↦ ⟨hI, c, ⟨hc.1, hc.2.le⟩, h⟩⟩

end TangleGeneral.Higher
