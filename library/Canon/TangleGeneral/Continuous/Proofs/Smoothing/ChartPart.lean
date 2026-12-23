import Canon.CobordismLow.Structured.Proofs.Continuous.Transport

/-!
# Families of bordisms from families in coordinates

A family of submanifolds in `ℝ^N × ℝ^d` over any parameters, which lie over the chart of the
extended simplex, gives families of bordisms with the intervals pulled back from the simplex: its
parts in disjoint open sets of coordinates, when it is closed in the box, bounded in the heights
and submerses onto the times over the intervals.

## Main definitions

* `TangleGeneral.Continuous.chartPart N φ S U`: the part in an open set of coordinates.

## Main results

* `TangleGeneral.Continuous.isParamFamilyIn_chartPart`: it is a family.
* `TangleGeneral.Continuous.paramTangent_chartPart`: its tangent spaces.
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open scoped Topology

namespace TangleGeneral.Continuous

variable {n d m l N : ℕ} {k : Fin d → ℕ} {P : Type} [TopologicalSpace P]

/-- The part of a family in coordinates lying in a set of coordinates and chart points. -/
def chartPart (N : ℕ) (φ : P → ExtSimplex l) (S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × P))
    (U : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))) :
    Set (Canon.Bordism.Ambient d × P) :=
  {p | (∀ j, N ≤ j → p.1.1 j = 0) ∧ (projLinear d N p.1, p.2) ∈ S ∧
    (projLinear d N p.1, ExtSimplex.chart l (φ p.2)) ∈ U}

omit [TopologicalSpace P] in
/-- A point of `ℝ^N` is in a part exactly when its coordinates are. -/
theorem paramIncl_mem_chartPart_iff {φ : P → ExtSimplex l}
    {S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × P)}
    {U : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))}
    (x : ((Fin N → ℝ) × (Fin d → ℝ)) × P) :
    paramIncl N x ∈ chartPart N φ S U ↔ x ∈ S ∧ (x.1, ExtSimplex.chart l (φ x.2)) ∈ U := by
  rw [paramIncl_eq]
  change _ ∧ (projLinear d N (inclLinear d N x.1), x.2) ∈ S ∧ _ ↔ _
  rw [projLinear_inclLinear]
  exact and_iff_right fun j hj ↦ by
    change (inclLinear d N x.1).1 j = 0
    simp [inclLinear, not_lt.2 hj]

/-- The tangent space of a part is that of the family. -/
theorem paramTangent_chartPart (φ : C(P, ExtSimplex l))
    {S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × P)}
    {U : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))} (hU : IsOpen U)
    {p : Canon.Bordism.Ambient d × P} (hp : p ∈ chartPart N φ S U) :
    paramTangent (chartPart N φ S U) p = (Submodule.span ℝ (tangentConeAt ℝ
      {e | (e, p.2) ∈ S} (projLinear d N p.1))).map (inclLinear d N).toLinearMap := by
  obtain ⟨x, rfl⟩ := exists_paramIncl hp.1
  obtain ⟨-, hxU⟩ := (paramIncl_mem_chartPart_iff x).1 hp
  rw [paramTangent_paramIncl (N := N) (fun y hy ↦ hy.1) x, paramIncl_eq]
  simp only [projLinear_inclLinear]
  congr 2
  refine tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 (Filter.eventuallyEq_set.2 ?_))
  filter_upwards [((Continuous.prodMk_left (ExtSimplex.chart l (φ x.2))).tendsto x.1).eventually
    (hU.mem_nhds hxU)] with e he
  exact (paramIncl_mem_chartPart_iff (e, x.2)).trans (and_iff_left he)

/-- **The parts are families of bordisms** with intervals pulled back from the simplex. -/
theorem isParamFamilyIn_chartPart (I : ParamGrid k (ExtSimplex l)) (φ : C(P, ExtSimplex l))
    {S : Set (((Fin N → ℝ) × (Fin d → ℝ)) × P)} (hS : IsFibrewiseSubmanifold n S)
    (hSB : ∀ z ∈ S, (z.1.2, φ z.2) ∈ I.box)
    (hcl : ∀ z ∈ closure S, (z.1.2, φ z.2) ∈ I.box → z ∈ S)
    {U : Fin m → Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ))} (hU : ∀ β, IsOpen (U β))
    (hUd : Pairwise (Function.onFun Disjoint U))
    (hUS : ∀ z ∈ S, ∃ β, (z.1, ExtSimplex.chart l (φ z.2)) ∈ U β)
    {C : ℝ} (hC : ∀ z ∈ S, ‖z.1.1‖ ≤ C)
    (hcut : ∀ z ∈ S, ∀ i j, z.1.2 i ∈ Icc (I.lo i j (φ z.2)) (I.hi i j (φ z.2)) →
      ∃ A : (Fin N → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin d → ℝ),
        LinearMap.range A.toLinearMap = Submodule.span ℝ (tangentConeAt ℝ {e | (e, z.2) ∈ S} z.1) ∧
          Function.Surjective ((lastTimes N i).comp A)) (β : Fin m) :
    IsParamFamilyIn n N (I.pull φ) (chartPart N φ S (U β)) := by
  have hcoord : Continuous fun p : Canon.Bordism.Ambient d × P ↦
      ((projLinear d N p.1, p.2) : ((Fin N → ℝ) × (Fin d → ℝ)) × P) :=
    ((projLinear d N).continuous.comp continuous_fst).prodMk continuous_snd
  have hψ : Continuous fun z : ((Fin N → ℝ) × (Fin d → ℝ)) × P ↦
      (z.1, ExtSimplex.chart l (φ z.2)) :=
    continuous_fst.prodMk ((ExtSimplex.chart l).continuous.comp (φ.continuous.comp continuous_snd))
  refine
    { mem_box := fun p hp ↦ hSB _ hp.2.1
      eq_zero := fun p hp ↦ hp.1
      isFibrewiseSubmanifold := ?_
      isClosed := fun p hp hpB ↦ ?_
      bounded := ?_
      submersive := fun p hp i j hj ↦ ?_ }
  · rw [show paramIncl N ⁻¹' chartPart N φ S (U β) =
      S ∩ (fun z ↦ (z.1, ExtSimplex.chart l (φ z.2))) ⁻¹' U β from
      Set.ext fun x ↦ paramIncl_mem_chartPart_iff x]
    exact .of_local fun z hz ↦
      ⟨S, _, hS, hz.1, (hU β).preimage hψ, hz.2, fun w hw ↦ and_iff_left hw⟩
  · have hm := map_mem_closure hcoord hp (t := S) fun q hq ↦ hq.2.1
    have hz : (projLinear d N p.1, p.2) ∈ S := hcl _ hm hpB
    refine ⟨fun j hj ↦ closure_minimal (fun y hy ↦ hy.1 j hj) (isClosed_eq
      ((continuous_apply j).comp (continuous_fst.comp continuous_fst)) continuous_const) hp,
      hz, ?_⟩
    obtain ⟨γ, hγ⟩ := hUS _ hz
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hp _ ((hU γ).preimage (hψ.comp hcoord)) hγ
    rcases eq_or_ne γ β with rfl | hne
    · exact hγ
    · exact absurd hy.2.2 (disjoint_left.1 (hUd hne) hyU)
  · refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hj : j < N
    · exact ((norm_le_pi_norm (projLinear d N p.1).1 ⟨j, hj⟩).trans (hC _ hp.2.1)).trans
        (le_max_left _ _)
    · change ‖p.1.1 j‖ ≤ _
      rw [hp.1 j (not_lt.1 hj), norm_zero]
      exact le_max_right _ _
  · obtain ⟨x, rfl⟩ := exists_paramIncl hp.1
    obtain ⟨hxS, hxU⟩ := (paramIncl_mem_chartPart_iff x).1 hp
    rw [paramIncl_eq] at hj
    obtain ⟨A, hA, hsurj⟩ := hcut x hxS i j hj
    rw [paramTangent_chartPart φ (hU β) hp, paramIncl_eq, projLinear_inclLinear, ← hA]
    exact surjectsOntoTimesFrom_map_range_iff.2 hsurj

end TangleGeneral.Continuous
