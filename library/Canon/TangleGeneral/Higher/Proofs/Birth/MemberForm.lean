import Canon.TangleGeneral.Higher.Proofs.Birth.FormMargin
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# The form of a birth from a chart

An aligned birth chart of the points of a member of marked tangles, with the data along its axis
in a condition, gives the member the form of a birth, and so the form near the centred box.  Here
the data are asked in the positions of tangles, for the velocities of the chart.

## Main definitions

* `TangleGeneral.Higher.HasMemberAxisData p Q μ dom φ F`: the data along the axis of a member.

## Main results

* `TangleGeneral.Higher.mem_part_simplexMembers_iff`: the points of the members.
* `TangleGeneral.Higher.hasBirthForm_of_memberChart`,
  `hasBirthFormNear_of_memberChart`: the forms from a chart of the whole member.
-/

open CategoryTheory Set Filter Canon Canon.Bordism HigherBord CobordismLow CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart union_eq_part)
open HigherTangle (basePlane)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **The data along the axis of a chart of a member**: at each of its points of the axis the
data for the mark of the point lie in the condition. -/
def HasMemberAxisData (p : Fin (n + 1))
    (Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop)
    (μ : TangMember (markProj π (Mark k n)) K) (dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ)))
    (φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ)
    (F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ) : Prop :=
  let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  ∀ X : ℝ, (Pi.single p X, o) ∈ dom → ∀ z,
    μ.label ((0 : ℕ → ℝ), φ (Pi.single p X, o)) = some z →
      HasAxisDataAt p Q z.1.1.2 (sheetVelocity φ (Pi.single p X, o)) (fun x ↦ F (x, o)) X

/-- **The points of the members** of marked tangles. -/
theorem mem_part_simplexMembers_iff
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l) (s : ExtSimplex l)
    (e : Canon.Bordism.Ambient (k + (n + 1))) :
    e ∈ (simplexMembers σ s).base.part 0 ↔ e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s) ∈ σ.M := by
  rw [← union_eq_part]
  refine mem_union_stableTuple.trans (and_congr_right fun _ ↦ iff_of_eq ?_)
  exact congrArg (fun a : Fin 0 → ℝ ↦ ((a, e.2, s) : Total 0 (k + (n + 1)) l) ∈ σ.M)
    (Subsingleton.elim _ 0)

variable {σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l} {s : ExtSimplex l}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}

/-- **A chart of the whole member gives the form of a birth.** -/
theorem hasBirthForm_of_memberChart (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (h : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh)
    (hdata : HasMemberAxisData p Q (simplexMembers σ s) dom φ F) :
    HasBirthForm p Q (simplexMembers σ s) := by
  let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
  let T := prependTimesEquiv k (n + 1)
  have hv : IsTangFamily fun _ : Canon.TopologicalSimplex (SimplexCategory.mk 0).len ↦
      simplexMembers σ s :=
    (isTangFamily_simplexMembers σ).comp (ContinuousMap.const _ s)
  obtain ⟨σ₀, w, hfib, -⟩ := exists_markedRealisation (b := SimplexCategory.mk 0) hπ hv
  have htot : univ ∩ σ₀.family.total =
      Prod.fst ⁻¹' (T '' (simplexMembers σ s).base.part 0) := by
    ext ⟨e, t⟩
    rw [univ_inter, mem_preimage]
    exact ⟨fun he ↦ (hfib t).le he, fun he ↦ (hfib t).ge he⟩
  have hP : univ ∩ σ₀.family.total = Prod.fst ⁻¹' (T ''
      {e | e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, (ExtSimplex.vertex 0 : ExtSimplex 0)) ∈
        memberOverPoint σ.M s}) := by
    rw [htot]
    congr 2
    exact Set.ext fun e ↦ mem_part_simplexMembers_iff σ s e
  refine ⟨_, σ₀, univ, k, _, _, _, _, isOpen_univ, htot, isBirthChart_formPoint h hP,
    fun q hq hax e _ he z hz M hM c hc' ↦ ?_⟩
  obtain ⟨u, t⟩ := q
  obtain ⟨X, rfl⟩ : ∃ X, u = Pi.single p X := ⟨_, hax⟩
  simp only [Pi.single_eq_same] at hc' ⊢
  rw [inclPoint_eq, inclLinear_formPoint] at he
  obtain rfl : ((0 : ℕ → ℝ), φ (Pi.single p X, o)) = e := T.injective he
  let D := sheetVelocity φ (Pi.single p X, o)
  let S : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin k → ℝ) × Coord (n + 1) :=
    (ContinuousLinearMap.pi fun a ↦ ContinuousLinearMap.proj (Fin.castAdd (n + 1) a)).prod
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (Fin.natAdd k i))
  have hd : HasFDerivAt (fun x ↦ φ (x, o)) D (Pi.single p X) :=
    HasFDerivAt.comp (Pi.single p X : Coord (n + 1))
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_left (Pi.single p X : Coord (n + 1)) o)
  have hD : fibreDeriv (formPoint φ) (Pi.single p X, t) = S.comp D :=
    (HasFDerivAt.comp (Pi.single p X : Coord (n + 1)) S.hasFDerivAt hd).fderiv
  have hframe : (fun i ↦ inclLinear (n + 1) k
      (fibreDeriv (formPoint φ) (Pi.single p X, t) (M i))) = velocityFrame D M := funext fun i ↦ by
    rw [hD]
    exact inclLinear_formPoint (fun _ ↦ D (M i)) (Pi.single p X, t)
  rw [hframe] at hM ⊢
  rw [hD, show (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Coord (n + 1))).comp (S.comp D) =
    velocityTimes D from ContinuousLinearMap.ext fun _ ↦ rfl]
  exact hdata X hq z hz M hM c hc'

/-- **A chart of the whole member gives the form near the centred box.** -/
theorem hasBirthFormNear_of_memberChart (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (h : IsBirthChart (l := 0) p (memberOverPoint σ.M s) dom φ F sh)
    (hdata : HasMemberAxisData p Q (simplexMembers σ s) dom φ F) :
    HasBirthFormNear p Q (simplexMembers σ s) :=
  (hasBirthFormNear_simplexMembers_iff σ s).2
    ⟨1, ⟨one_pos, le_rfl⟩, (hasBirthForm_of_memberChart hπ h hdata).regrid _ _⟩

end TangleGeneral.Higher
