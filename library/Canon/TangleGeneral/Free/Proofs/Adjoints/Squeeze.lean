import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalTimes
import Canon.TangleGeneral.Free.Proofs.Adjoints.MemberIntervals
import Canon.TangleGeneral.Free.Proofs.Adjoints.UpperChange

/-!
# Squeezes of members on wide bands

Over an interval the tangent spaces of a member surject onto the later times, so over a band of a
member on wide bands the planes at the starts of the labels do.  Hence a squeeze of the times
whose weights vanish off a closed set of such times is a change of the upper times of the member.

## Main results

* `TangleGeneral.Free.surjects_of_label`: surjections read at the start of a label.
* `TangleGeneral.Free.surjectsOntoTimesFrom_of_mem_Icc`: intervals of members.
* `TangleGeneral.Free.isUpperChange_squeezeTime`: **squeezes are changes of the upper times.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism Filter
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace labelModel)
open scoped unitInterval ContDiff Topology
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {μ : TangMember π K}

/-- Where the tangent space of a member surjects onto the times from a direction on, so does the
complement of the plane at the start of its label. -/
theorem surjects_of_label (hμ : IsMember μ) {e : Ambient (k + n)} {z : PathSpace π}
    (hz : μ.label e = some z) {i : Fin (k + n)}
    (h : SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ μ.base.union e)) i) :
    Surjects i (z.1.2 0) := fun w ↦ by
  obtain ⟨l, -, hl⟩ := hμ.exists_label
  obtain ⟨he, hp⟩ := hl ⟨(e, default), hμ.mem_union (s := default) hz⟩
  rw [Option.some_injective _ (hz.symm.trans he)]
  obtain ⟨a, ha, haw⟩ := h w
  exact ⟨a.2, hp.start_apply_eq_zero.2 ⟨a, ha, toEuclid_eq_timeVector a⟩, haw⟩

/-- Over an interval a member surjects onto the times from its direction on. -/
theorem surjectsOntoTimesFrom_of_mem_Icc (hμ : IsMember μ) {e : Ambient (k + n)}
    (he : e ∈ μ.base.union) {i : Fin (k + n)} {j : Fin (K i + 1)}
    (h : e.2 i ∈ Icc (μ.base.lo i j) (μ.base.hi i j)) :
    SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ μ.base.union e)) i := by
  obtain ⟨G, hG⟩ := hμ.isMemberFamily
  have hm : G.member default = μ.base := congrFun hG default
  have hu : μ.base.union = {x | (x, default) ∈ G.part 0} := by
    ext x
    simp [FamilyMember.union, ← hm, ParamFamily.member]
  obtain ⟨N, hN⟩ := G.isFamily 0
  rw [hu] at he ⊢
  exact hN.submersive (e, default) he i j (by simpa [← hm, ParamFamily.member] using h)

namespace IsWideMember

variable {q : ℝ} (hw : IsWideMember q μ)
include hw

/-- The box of a member on wide bands is the unit cube. -/
theorem mem_timesInside_iff {e : Ambient (k + n)} :
    e ∈ timesInside μ.base.lo μ.base.hi ↔ ∀ i, e.2 i ∈ Ioo (0 : ℝ) 1 := by
  simp [timesInside, hw.lo_zero, hw.hi_last]

/-- A time in a band lies in an interval. -/
theorem exists_mem_Icc {i : Fin (k + n)} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hb : t ≤ q ∨ 1 - q ≤ t) : ∃ j, t ∈ Icc (μ.base.lo i j) (μ.base.hi i j) := by
  rcases hb with hb | hb
  · exact ⟨0, hw.lo_zero i ▸ ht.1.le, hb.trans (hw.le_hi_zero i)⟩
  · exact ⟨Fin.last _, (hw.lo_last_le i).trans hb, (hw.hi_last i).symm ▸ ht.2.le⟩

/-- With one interval in a direction every time of the unit interval lies in it. -/
theorem mem_Icc_of_eq_zero {i : Fin (k + n)} (hK : K i = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t ∈ Icc (μ.base.lo i 0) (μ.base.hi i 0) := by
  have e : Fin.last (K i) = 0 := Fin.ext (by simpa using hK)
  have h1 := hw.hi_last i
  rw [e] at h1
  exact ⟨hw.lo_zero i ▸ ht.1.le, h1.symm ▸ ht.2.le⟩

end IsWideMember

/-- The intervals of a member as a grid over parameters. -/
def constGrid (hμ : IsMember μ) : ParamGrid K I where
  lo i j := .const _ (μ.base.lo i j)
  hi i j := .const _ (μ.base.hi i j)
  lo_lt_hi i j _ := (intervals_of_isMember hμ i).2.2 j
  monotone_lo i _ := (intervals_of_isMember hμ i).1
  monotone_hi i _ := (intervals_of_isMember hμ i).2.1

variable {q : ℝ} {m : Fin (k + n)} {a b : ℝ → ℝ} {C : Set ℝ}

/-- A squeeze is a change of the upper times of a member on wide bands, when its weights vanish
off a closed set over which the member surjects onto those times. -/
theorem isUpperChange_squeezeTime (hμ : IsMember μ) (hI : IsWideMember q μ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hw : ∀ x, 0 ≤ a x ∧ 0 ≤ b x ∧ a x + b x ≤ 1) (hC : IsClosed C)
    (hzero : ∀ x ∉ C, a x = 0 ∧ b x = 0)
    (hsurj : ∀ (t : Fin (k + n) → ℝ) (u : ℝ), (∀ i, t i ∈ Ioo (0 : ℝ) 1) → t m ∈ C →
      u ∈ Icc (0 : ℝ) 1 → ((0 : ℕ → ℝ), squeezeTime m a b u t) ∈ μ.base.union →
        SurjectsOntoTimesFrom (Submodule.span ℝ
          (tangentConeAt ℝ μ.base.union ((0 : ℕ → ℝ), squeezeTime m a b u t))) m) :
    IsUpperChange (fun _ : I ↦ μ) (constGrid hμ) (fun x ↦ squeezeTime m a b x.2 x.1) m := by
  have hbox : ∀ {x : (Fin (k + n) → ℝ) × I}, x ∈ (constGrid hμ).box →
      ∀ i, x.1 i ∈ Ioo (0 : ℝ) 1 := fun {x} hx ↦
    hI.mem_timesInside_iff.1 (show ((0 : ℕ → ℝ), x.1) ∈ timesInside μ.base.lo μ.base.hi from hx)
  refine ⟨IsSmoothAlongFibres.of_contDiff_param (contDiff_squeezeTime ha hb)
    continuous_subtype_val univ, fun x hx i ↦ ?_, fun _ i hi ↦ squeezeTime_of_lt hi,
    fun x y hxy h i hi ↦ ?_, ?_, ?_⟩
  · show _ ∈ Ioo (μ.base.lo i 0) (μ.base.hi i _)
    rw [hI.lo_zero, hI.hi_last]
    exact squeezeTime_mem_Ioo x.2.2 (hw _).1 (hw _).2.1 (hw _).2.2 (hbox hx) i
  · rw [hxy]
    exact squeezeTime_congr h hi
  · rintro ⟨x, P⟩ ⟨hx, z, hz, rfl⟩
    by_cases hm : x.1 m ∈ C
    · exact Or.inl (surjects_of_label hμ hz
        (hsurj x.1 x.2 (hbox hx) hm x.2.2 (hμ.mem_union (s := default) hz)))
    have hout : ∀ᶠ y in 𝓝 x, y.1 m ∉ C :=
      ((continuous_apply m).comp continuous_fst).continuousAt.eventually
        (hC.isOpen_compl.mem_nhds hm)
    refine Or.inr (hout.mono fun y hy ↦ ?_)
    have h : (fun e ↦ squeezeTime m a b y.2 e) =ᶠ[𝓝 y.1] id :=
      (((continuous_apply m).continuousAt (x := y.1)).eventually
        (hC.isOpen_compl.mem_nhds hy)).mono fun e he ↦
          squeezeTime_of_weights_zero (hzero _ he).1 (hzero _ he).2
    exact h.fderiv_eq.trans fderiv_id
  · rintro ⟨x, P⟩ ⟨hx, z, hz, rfl⟩ i j hij
    refine surjects_of_label hμ hz ?_
    have he := hμ.mem_union (s := default) hz
    have key : squeezeTime m a b x.2 x.1 i = x.1 i →
        SurjectsOntoTimesFrom (Submodule.span ℝ (tangentConeAt ℝ μ.base.union
          ((0 : ℕ → ℝ), squeezeTime m a b x.2 x.1))) i := fun e ↦
      surjectsOntoTimesFrom_of_mem_Icc hμ he (j := j) (by
        show squeezeTime m a b x.2 x.1 i ∈ _
        rw [e]
        exact hij)
    rcases lt_or_ge i m with hi | hi
    · exact key (squeezeTime_of_lt hi)
    · by_cases hm : x.1 m ∈ C
      · intro w
        obtain ⟨v, hv, hvw⟩ := hsurj x.1 x.2 (hbox hx) hm x.2.2 he w
        exact ⟨v, hv, fun l hl ↦ hvw l (hi.trans hl)⟩
      · exact key (congrFun (squeezeTime_of_weights_zero (hzero _ hm).1 (hzero _ hm).2) i)

end TangleGeneral.Free
