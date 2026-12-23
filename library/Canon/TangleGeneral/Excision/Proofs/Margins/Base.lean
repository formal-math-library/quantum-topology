import Canon.TangleGeneral.Excision.Proofs.Margins.Step
import Canon.TangleGeneral.Excision.Proofs.SmallBase

/-!
# The margin property of the base of a tower

A property of members has margins when it passes from a box containing a compact part of a family
over one parameter to all boxes inside this part over nearby parameters.  A subdiagram described
over points by such properties, and containing every family whose members have one of them, gives
a base with the margin property for windows.  Conditions on the points which are open along
families and are read in any box around a point are an example.

## Main definitions

* `TangleGeneral.Excision.CutModel.HasBoxMargin`: the margins of a property of members.

## Main results

* `TangleGeneral.Excision.CutModel.hasWindowMargin_smallBase_of_hasBoxMargin`.
* `TangleGeneral.Excision.CutModel.hasWindowMargin_smallBase`: conditions on points.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open CobordismLow.Tower (Scale)
open scoped Topology

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N} {ι : Sort*}

variable (M) in
/-- A property of members has box margins: when a member in a box has it and the box contains
the points of a compact part of the family over the parameter, near this parameter the members in
all boxes whose points lie in the compact part have it. -/
def HasBoxMargin (P : ∀ {K : Fin N → ℕ}, M.Member K → Prop) : Prop :=
  ∀ {K K' : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌) (x : Canon.TopologicalSimplex l)
    (C : Set (Canon.Bordism.Ambient N × Canon.TopologicalSimplex l)), IsCompact C →
    (∀ p ∈ C, p.1 ∈ (M.base (v.1 p.2)).part 0) →
    ∀ lo hi : ∀ i, Fin (K' i + 1) → ℝ, P (M.regrid lo hi (v.1 x)) →
    (∀ p ∈ C, p.2 = x → p.1 ∈ timesInside lo hi) →
    ∀ᶠ s in 𝓝 x, ∀ {K'' : Fin N → ℕ} (lo' hi' : ∀ i, Fin (K'' i + 1) → ℝ),
      (∀ e ∈ (M.base (v.1 s)).part 0, e ∈ timesInside lo' hi' → (e, s) ∈ C) →
        P (M.regrid lo' hi' (v.1 s))

/-- **Margins of the base.** A subdiagram of families whose members have one of several
properties with box margins gives a base with the margin property for windows. -/
theorem hasWindowMargin_smallBase_of_hasBoxMargin {Y : Local.Sub M.diagram}
    (P : ι → ∀ {K : Fin N → ℕ}, M.Member K → Prop) (hP : ∀ a, M.HasBoxMargin (P a))
    (hout : ∀ {d : Local.Index N} {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))},
      Y.Mem ρ → ∃ a, ∀ s, P a (ρ.1 s))
    (hmem : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} {τ : (M.diagram.obj d).obj L} (a : ι),
      (∀ s, P a (τ.1 s)) → Y.Mem τ) :
    HasWindowMargin (smallBase Y) 0 := by
  intro K l v r x c hc d ρ hw hρ lo hi hlohi
  let pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  have hr : r.1 x < 1 := (hc pt).trans_le (c.2 pt).2
  let c₀ : ℝ := (r.1 x + 1) / 2
  have hrc : r.1 x < c₀ := by simp only [c₀]; linarith
  obtain ⟨O₀, -, hpt, hO₀⟩ :=
    (Local.mem_locallyIn_iff Y M.trimming.pullbacks M.trimming.map_pull ρ).1 hρ pt
  have hρY : Y.Mem ρ := hO₀ (m := 0) (ContinuousMap.id _) fun y _ ↦ by
    rwa [CobordismLow.Tower.point_eq y pt]
  obtain ⟨a, ha⟩ := hout hρY
  have hρa := ha pt
  rw [hw.eq_regrid pt] at hρa
  -- the property holds inside the closed window over nearby parameters
  have hnear := hP a v x (closedWindow (L := op ⦋l⦌) v r c₀ 0 lo hi)
    (isCompact_closedWindow (L := op ⦋l⦌) v r (by linarith [(r.2 x).1])
      (by simp only [c₀]; linarith) 0 lo hi) (fun p hp ↦ hp.1) _ _ hρa fun p hp hpx ↦ by
        have h := hw.mem_part_of_mem_closedWindow (L := op ⦋l⦌) hc hlohi hp hpx pt
        rw [hw.part_eq pt] at h
        exact h.2
  obtain ⟨O, hsub, hO, hxO⟩ := mem_nhds_iff.1 (inter_mem hnear
    ((isOpen_lt r.1.continuous continuous_const).mem_nhds hrc))
  refine ⟨O, hO.mem_nhds hxO, fun {d' L'} τ u hu hτ hspan ↦ ?_⟩
  have hτv : IsPiece (L := op ⦋l⦌) 0 v τ u := (isPiece_trimFamily r v).trans hτ
  have hτa : ∀ s, P a (τ.1 s) := fun s ↦ by
    rw [hτv.eq_regrid s]
    exact (hsub (hu ⟨s, rfl⟩)).1 _ _ fun e he hbox ↦ mem_closedWindow_of_isPiece hτ hspan
      (by rw [hτv.part_eq s]; exact ⟨he, hbox⟩) (hsub (hu ⟨s, rfl⟩)).2.le
  exact (Local.mem_locallyIn_iff Y M.trimming.pullbacks M.trimming.map_pull τ).2 fun _ ↦
    ⟨univ, isOpen_univ, trivial, fun w _ ↦ hmem a fun s ↦ hτa (w s)⟩

/-- **Margins of pointwise conditions.** A subdiagram of families whose points satisfy one of
several open conditions gives a base with the margin property for windows. -/
theorem hasWindowMargin_smallBase {Y : Local.Sub M.diagram}
    (Q : ι → ∀ {K : Fin N → ℕ}, M.Member K → Canon.Bordism.Ambient N → Prop)
    (hregrid : ∀ a {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K) e,
      e ∈ timesInside lo hi → (Q a (M.regrid lo hi μ) e ↔ Q a μ e))
    (hopen : ∀ a {K : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌)
      (p : Canon.Bordism.Ambient N × Canon.TopologicalSimplex l),
      p.1 ∈ (M.base (v.1 p.2)).part 0 → Q a (v.1 p.2) p.1 →
        ∀ᶠ q in 𝓝 p, q.1 ∈ (M.base (v.1 q.2)).part 0 → Q a (v.1 q.2) q.1)
    (hout : ∀ {d : Local.Index N} {ρ : (M.diagram.obj d).obj (op (SimplexCategory.mk 0))},
      Y.Mem ρ → ∃ a, ∀ s, ∀ e ∈ (M.base (ρ.1 s)).part 0, Q a (ρ.1 s) e)
    (hmem : ∀ {d : Local.Index N} {L : SimplexCategoryᵒᵖ} {τ : (M.diagram.obj d).obj L} (a : ι),
      (∀ s, ∀ e ∈ (M.base (τ.1 s)).part 0, Q a (τ.1 s) e) → Y.Mem τ) :
    HasWindowMargin (smallBase Y) 0 := by
  refine hasWindowMargin_smallBase_of_hasBoxMargin
    (fun a {K} μ ↦ ∀ e ∈ (M.base μ).part 0, Q a μ e) (fun a ↦ ?_) hout hmem
  intro K K' l v x C hC hCv lo hi hQ hCin
  refine (CobordismLow.Tower.eventually_forall_fibre continuous_snd hC
    (Q := fun z ↦ Q a (v.1 z.2) z.1) fun z hz hzx ↦ ?_).mono
      fun s hs {K''} lo' hi' hsub e he ↦ ?_
  · subst hzx
    have hzin := hCin z hz rfl
    have hq := hQ z.1 (by rw [M.base_regrid]; exact ⟨hCv z hz, hzin⟩)
    rw [hregrid a _ _ _ _ hzin] at hq
    exact (hopen a v z (hCv z hz) hq).mono fun y hy hyC ↦ hy (hCv y hyC)
  · rw [M.base_regrid] at he
    rw [hregrid a _ _ _ _ he.2]
    exact hs _ (hsub e he.1 he.2) rfl

end TangleGeneral.Excision.CutModel
