import Canon.TangleGeneral.Higher.Proofs.Birth.CoreCharts
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenStage
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Regular

/-!
# Charts of open parts of members

A curve in a member gives a vertical vector, so a member is submersive onto the directions from
one on where a parametrisation of it has every value there.  In a chart of an open part of a
member the points of the fold are on the axis.

## Main results

* `TangleGeneral.Higher.surjectsFrom_of_eventually_mem`: parametrised members.
* `TangleGeneral.Higher.IsBirthChart.exists_eq_single_of_mem_foldPoints`: the fold in a chart of
  an open part of a member.
-/

open Set Filter HigherBord Function
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (axisCross axisZoom axisZoom_one single_add_axisCross)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **A parametrised member surjects** from a direction on where the differential of the
parametrisation has every value there. -/
theorem surjectsFrom_of_eventually_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d l : ℕ} {M : Set (Total 0 d l)} {φ : E → Fin d → ℝ} {x : E} {s : ExtSimplex l}
    (hd : DifferentiableAt ℝ φ x) (hmem : ∀ᶠ x' in 𝓝 x, ((0 : Fin 0 → ℝ), φ x', s) ∈ M)
    {r : Fin d} (hsur : Surjective fun v (a : {a // r ≤ a}) ↦ fderiv ℝ φ x v a.1) :
    SurjectsFrom M ((0 : Fin 0 → ℝ), φ x, s) r := fun f ↦ by
  obtain ⟨v, hv⟩ := hsur f
  refine ⟨((0 : Fin 0 → ℝ), fderiv ℝ φ x v), ?_, congrFun hv⟩
  show ((0, fderiv ℝ φ x v, 0) : HigherBord.Ambient 0 d l) ∈ tangentSpace _ _
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  refine mem_tangentSpace_of_hasDerivAt
    (γ := fun t ↦ ((0 : Fin 0 → ℝ), φ (x + t • v), s.1))
    ((hasDerivAt_const 0 _).prodMk ((hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).prodMk
      (hasDerivAt_const 0 _))) (by simp [Total.toAmbient]) ?_
  filter_upwards [hline.continuousAt.eventually
    (show ∀ᶠ x' in 𝓝 (x + (0 : ℝ) • v), ((0 : Fin 0 → ℝ), φ x', s) ∈ M by simpa using hmem)]
    with t ht
  exact ⟨_, ht, rfl⟩

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {s : ExtSimplex l}

/-- **The fold in a chart of an open part of a member** is on the axis. -/
theorem IsBirthChart.exists_eq_single_of_mem_foldPoints (hn : 1 ≤ n)
    {W₀ : Set (Fin (k + (n + 1)) → ℝ)} (hW₀ : IsOpen W₀)
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh) {X : ℝ}
    {y : Fin (k + (n + 1)) → ℝ} (hy : y ∈ foldPoints σ (X, s)) (hyW : y ∈ W₀) :
    (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom ∧
      φ (Pi.single p X, (ExtSimplex.vertex 0 : ExtSimplex 0).1) = y := by
  obtain ⟨hyM, hfold, hyX⟩ := hy
  obtain ⟨V, dom', φ', F', sh', -, hyV, -, hch, -, -, -, hq⟩ :=
    exists_isBirthChart_near σ hW₀ h isCompact_singleton (singleton_subset_iff.2 hyW)
      fun _ e ↦ (mem_singleton_iff.1 e).symm ▸ hyM
  obtain ⟨x, hx, rfl⟩ := (hch.mem_iff y s).1 ⟨hyM, hyV y rfl⟩
  obtain rfl : x = Pi.single p X :=
    (hch.eq_single_of_isFoldTangent hn inter_subset_left hx hfold).trans
      (congrArg _ ((hch.part_axisDir hn hx).symm.trans hyX))
  obtain ⟨hx₀, e⟩ := hq _ hx rfl
  exact ⟨hx₀, e.symm⟩

end TangleGeneral.Higher
