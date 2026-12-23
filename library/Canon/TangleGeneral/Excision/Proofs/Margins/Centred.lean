import Canon.TangleGeneral.Excision.Proofs.Margins.Base
import Canon.TangleGeneral.Excision.Proofs.Top

/-!
# Properties of members near the centred box

A property of members with box margins gives a subdiagram with the margin property for trimmings.
Its robust families are those all whose members have the property after some trimming, that is,
near the box between the centres of the outer intervals; those of several properties are the
families robust for one of them.  Such a subdiagram includes locally in its robust families, so
these include locally in all as soon as it does.

## Main results

* `TangleGeneral.Excision.CutModel.hasMargin_memberSub`.
* `TangleGeneral.Excision.CutModel.mem_robustUnion_memberSub_iff`: the robust families.
* `TangleGeneral.Excision.CutModel.mem_robustUnion_iUnion_memberSub_iff`: those of several.
* `TangleGeneral.Excision.CutModel.isLocal_robustUnion_ι_of_isHereditary`: the locality.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open TangleGeneral.Local (Sub IsLocal)
open CobordismLow.Tower (Scale)
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N}

/-- A hereditary subdiagram includes locally in its robust families, so these include locally in
all when it does. -/
theorem isLocal_robustUnion_ι_of_isHereditary {Y : Sub M.diagram} (hY : IsHereditary Y 0)
    (h : IsLocal Y.ι) : IsLocal (M.trimming.robustUnion Y).ι := by
  have hi := Local.Trimming.isLocal_le_robustUnion (T := M.trimming) (le_refl Y)
    (isTrimClosed_of_isHereditary hY) (fun u _ hx ↦ hY.mem_pull u hx)
    (fun u _ hx ↦ hY.mem_pull u hx) (fun r _ _ hx ↦ isTrimClosed_of_isHereditary hY r hx)
    (Local.isLocal_of_isIso (𝟙 Y.toDiagram))
  exact IsLocal.of_comp_left hi h

variable {P : ∀ {K : Fin N → ℕ}, M.Member K → Prop}
  (hP : ∀ {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
    P μ → P (M.regrid lo hi μ))

/-- The families all whose members have a property are decided near each parameter. -/
theorem isLocalInParameter_memberSub : M.trimming.IsLocalInParameter (M.memberSub P hP) :=
  fun x h s ↦ by
    obtain ⟨O, -, hsO, hu⟩ := h s
    exact hu (ContinuousMap.const (Canon.TopologicalSimplex 0) s)
      (range_subset_iff.2 fun _ ↦ hsO) (stdSimplex.vertex 0)

/-- **Margins for trimmings.** A property with box margins is kept by the smaller trimmings near
a parameter at which a larger one has it. -/
theorem hasMargin_memberSub (hbox : M.HasBoxMargin P) :
    M.trimming.HasMargin (M.memberSub P hP) := by
  intro d l v r x c hc hv hrc
  let c₀ : ℝ := (r.1 x + c) / 2
  have hc₀ : 0 < c₀ ∧ c₀ < 1 ∧ r.1 x < c₀ := by
    simp only [c₀]
    exact ⟨by linarith [(r.2 x).1, hc.1], by linarith [hc.2], by linarith⟩
  let C := closedWindow (L := op ⦋l⦌) v r c₀ N (fun _ ↦ ContinuousMap.const _ 0)
    fun _ ↦ ContinuousMap.const _ 0
  have hnear := hbox v x C (isCompact_closedWindow (L := op ⦋l⦌) v r hc₀.1 hc₀.2.1 _ _ _)
    (fun p hp ↦ hp.1) _ _ (hv (stdSimplex.vertex 0)) fun p hp hpx i ↦ by
      obtain ⟨e, y⟩ := p
      obtain rfl : y = x := hpx
      have hlt₀ := (intervals (L := op ⦋l⦌) v i).lo_lt_hi 0 y
      have hlt₁ := (intervals (L := op ⦋l⦌) v i).lo_lt_hi (Fin.last _) y
      have h₁ : (1 + r.1 y) / 2 * (M.base (v.1 y)).lo i 0 +
          (1 - r.1 y) / 2 * (M.base (v.1 y)).hi i 0 ≤ e.2 i := (hp.2.1 i).1
      have h₂ : e.2 i ≤ (1 - r.1 y) / 2 * (M.base (v.1 y)).lo i (Fin.last _) +
          (1 + r.1 y) / 2 * (M.base (v.1 y)).hi i (Fin.last _) := (hp.2.1 i).2
      change (M.base (v.1 y)).lo i 0 < (M.base (v.1 y)).hi i 0 at hlt₀
      change (M.base (v.1 y)).lo i (Fin.last _) < (M.base (v.1 y)).hi i (Fin.last _) at hlt₁
      change (1 + c) / 2 * (M.base (v.1 y)).lo i 0 + (1 - c) / 2 * (M.base (v.1 y)).hi i 0 <
          e.2 i ∧ e.2 i < (1 - c) / 2 * (M.base (v.1 y)).lo i (Fin.last _) +
            (1 + c) / 2 * (M.base (v.1 y)).hi i (Fin.last _)
      constructor <;> nlinarith
  obtain ⟨O, hsub, hO, hxO⟩ := mem_nhds_iff.1
    (inter_mem hnear ((isOpen_lt r.1.continuous continuous_const).mem_nhds hc₀.2.2))
  refine ⟨O, hO, hxO, fun {l'} u hu t ↦ (hsub (hu ⟨t, rfl⟩)).1 _ _ fun e he hin ↦ ?_⟩
  exact ⟨he, fun i ↦ ⟨(hin i).1.le, (hin i).2.le⟩, (hsub (hu ⟨t, rfl⟩)).2.le,
    fun i hi ↦ absurd i.2 (not_lt.2 hi)⟩

/-- **The robust families of a property** are those each member of which has it after some
trimming. -/
theorem mem_robustUnion_memberSub_iff (hbox : M.HasBoxMargin P)
    {d : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} {v : (M.diagram.obj d) _⦋l⦌} :
    (M.trimming.robustUnion (M.memberSub P hP)).Mem v ↔
      ∀ s, ∃ c ∈ Ioc (0 : ℝ) 1, P (M.trimMember c (v.1 s)) :=
  (Local.Trimming.mem_robustUnion_iff (isLocalInParameter_memberSub hP)
    (hasMargin_memberSub hP hbox)).trans
    ⟨fun h s ↦ (h s).elim fun c ⟨hc, hm⟩ ↦ ⟨c, hc, hm (stdSimplex.vertex 0)⟩,
      fun h s ↦ (h s).elim fun c ⟨hc, hm⟩ ↦ ⟨c, hc, fun _ ↦ hm⟩⟩

variable {ι : Sort*} {Ps : ι → ∀ {K : Fin N → ℕ}, M.Member K → Prop}

/-- **The robust families of several properties** are the families robust for one of them. -/
theorem mem_robustUnion_iUnion_memberSub_iff
    (hPs : ∀ a {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K),
      Ps a μ → Ps a (M.regrid lo hi μ)) (hbox : ∀ a, M.HasBoxMargin (Ps a))
    {d : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} {v : (M.diagram.obj d) _⦋l⦌} :
    (M.trimming.robustUnion (Sub.iUnion fun a ↦ M.memberSub (Ps a) (hPs a))).Mem v ↔
      ∃ a, ∀ s, ∃ c ∈ Ioc (0 : ℝ) 1, Ps a (M.trimMember c (v.1 s)) := by
  refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · have hc : ((1 : ℝ) / 2) ^ j ∈ Ioc (0 : ℝ) 1 :=
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    obtain ⟨a, ha⟩ := hj (ContinuousMap.id _) (Scale.const l _ hc) fun _ ↦ le_rfl
    exact ⟨a, fun s ↦ ⟨_, hc, ha s⟩⟩
  · obtain ⟨j, hj⟩ := (mem_robustUnion_memberSub_iff (hPs a) (hbox a)).2 ha
    exact ⟨j, fun u r hr ↦ ⟨a, hj u r hr⟩⟩

end TangleGeneral.Excision.CutModel
