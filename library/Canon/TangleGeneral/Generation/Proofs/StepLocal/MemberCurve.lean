import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member

/-!
# Points near a point of a family of members

A point of a family of members of any dimension has points of the nearby members close to it, and
near a point over an interval of a direction the times from this direction on move freely.

## Main results

* `TangleGeneral.Generation.eventually_exists_mem_part`: nearby members have nearby points.
* `TangleGeneral.Generation.eventually_exists_times_eq`: lines of times over intervals.
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : Fin (k + 1) → ℕ} {P : Type} [TopologicalSpace P]
  {n : ℕ} {v : P → FamilyMember (k + 1) 1 K}

/-- The members near a parameter have points near each point of its member. -/
theorem eventually_exists_mem_part (hv : IsMemberFamily n v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0)
    {U : Set (Canon.Bordism.Ambient (k + 1))} (hU : U ∈ 𝓝 e) :
    ∀ᶠ q in 𝓝 s, ∃ y ∈ U, y ∈ (v q).part 0 := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  obtain ⟨x, hx⟩ := exists_paramIncl (p := (e, s)) (hN.eq_zero (e, s) he)
  have hxS : x ∈ paramIncl N ⁻¹' F.part 0 := show paramIncl N x ∈ F.part 0 from hx ▸ he
  rw [paramIncl_eq] at hx
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
  set T := Submodule.span ℝ (tangentConeAt ℝ {y | (y, x.2) ∈ paramIncl N ⁻¹' F.part 0} x.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  obtain ⟨O, W, σ, hO, -, hxW, hσ, hval, huniq⟩ :=
    hN.isFibrewiseSubmanifold.exists_graph hxS rfl π₀.toContinuousLinearMap
      fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨hxO, hσx⟩ := huniq x hxW hxS
  have hc : Continuous fun q : P ↦ (π₀.toContinuousLinearMap x.1, q) := by fun_prop
  have hσc : ContinuousOn σ O := by
    refine (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ T)
      ((Fin N → ℝ) × (Fin (k + 1) → ℝ)) 0).continuous.comp_continuousOn (hσ.2 0))).congr
      fun p _ ↦ ?_
    simp
  have ht : Tendsto (fun q : P ↦ inclLinear (k + 1) N (σ (π₀.toContinuousLinearMap x.1, q)))
      (𝓝 x.2) (𝓝 (inclLinear (k + 1) N x.1)) := by
    have h1 : Tendsto (fun q : P ↦ σ (π₀.toContinuousLinearMap x.1, q)) (𝓝 x.2) (𝓝 x.1) := by
      have := (hσc.continuousAt (hO.mem_nhds hxO)).tendsto.comp (hc.tendsto x.2)
      rwa [hσx] at this
    exact ((inclLinear (k + 1) N).continuous.tendsto _).comp h1
  filter_upwards [hc.continuousAt.eventually (hO.mem_nhds hxO), ht.eventually hU] with q hq hqU
  refine ⟨_, hqU, ?_⟩
  have hmem : paramIncl N (σ (π₀.toContinuousLinearMap x.1, q), q) ∈ F.part 0 := (hval _ hq).1
  rw [paramIncl_eq] at hmem
  exact hmem

/-- **Over an interval the later times move freely**: near a point over an interval of a
direction the member has points with the times from this direction on moved along any line. -/
theorem eventually_exists_times_eq (hv : IsMemberFamily n v) {s : P}
    {e : Canon.Bordism.Ambient (k + 1)} (he : e ∈ (v s).part 0) {i : Fin (k + 1)}
    {j : Fin (K i + 1)} (hi : e.2 i ∈ Icc ((v s).lo i j) ((v s).hi i j))
    {U : Set (Canon.Bordism.Ambient (k + 1))} (hU : U ∈ 𝓝 e) (u : Fin (k + 1) → ℝ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∃ y ∈ U, y ∈ (v s).part 0 ∧ ∀ a, i ≤ a → y.2 a = e.2 a + r * u a := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hN⟩ := F.isFamily 0
  have hsur : SurjectsOntoTimesFrom (paramTangent (F.part 0) (e, s)) i :=
    hN.submersive (e, s) he i j hi
  obtain ⟨x, hx⟩ := exists_paramIncl (p := (e, s)) (hN.eq_zero (e, s) he)
  have hxS : x ∈ paramIncl N ⁻¹' F.part 0 := show paramIncl N x ∈ F.part 0 from hx ▸ he
  rw [← hx, paramTangent_paramIncl hN.eq_zero] at hsur
  rw [paramIncl_eq] at hx
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hx
  set T := Submodule.span ℝ (tangentConeAt ℝ {y | (y, x.2) ∈ paramIncl N ⁻¹' F.part 0} x.1)
  -- a projection onto the tangent space which keeps the later times
  let L : ((Fin N → ℝ) × (Fin (k + 1) → ℝ)) →ₗ[ℝ] ({a // i ≤ a} → ℝ) :=
    LinearMap.pi fun a ↦ (LinearMap.proj a.1).comp (LinearMap.snd ℝ _ _)
  have hL : Function.Surjective (L ∘ₗ T.subtype) := fun f ↦ by
    obtain ⟨_, ⟨w, hwT, rfl⟩, hw⟩ := hsur fun a ↦ if h : i ≤ a then f ⟨a, h⟩ else 0
    exact ⟨⟨w, hwT⟩, funext fun a ↦ (hw a.1 a.2).trans (dif_pos a.2)⟩
  obtain ⟨sec, hsec⟩ := (L ∘ₗ T.subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hL)
  have hsec' : ∀ f, L (sec f : T) = f := fun f ↦ LinearMap.congr_fun hsec f
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : ((Fin N → ℝ) × (Fin (k + 1) → ℝ)) →L[ℝ] T :=
    (π₀ + sec ∘ₗ (L - L ∘ₗ T.subtype ∘ₗ π₀)).toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ by
    have h : π₀ y = y := DFunLike.congr_fun hπ₀ y
    simp [π, h]
  have hLπ : ∀ z, L (π z : T) = L z := fun z ↦ by simp [π, hsec']
  obtain ⟨O, W, σ, hO, -, hxW, hσ, hval, huniq⟩ :=
    hN.isFibrewiseSubmanifold.exists_graph hxS rfl π hπ
  obtain ⟨hxO, hσx⟩ := huniq x hxW hxS
  have hσc : ContinuousOn σ O := by
    refine (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ T)
      ((Fin N → ℝ) × (Fin (k + 1) → ℝ)) 0).continuous.comp_continuousOn (hσ.2 0))).congr
      fun p _ ↦ ?_
    simp
  let c : ℝ → T × P := fun r ↦ (π x.1 + r • sec fun a ↦ u a.1, x.2)
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = (π x.1, x.2) := by simp [c]
  have hcO : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ O :=
    hc.continuousAt.eventually (hO.mem_nhds (hc0 ▸ hxO))
  have ht : Tendsto (fun r ↦ inclLinear (k + 1) N (σ (c r))) (𝓝 0)
      (𝓝 (inclLinear (k + 1) N x.1)) := by
    have h1 := (hσc.continuousAt (hO.mem_nhds (hc0 ▸ hxO))).tendsto.comp (hc.tendsto 0)
    rw [hc0, hσx] at h1
    exact ((inclLinear (k + 1) N).continuous.tendsto _).comp h1
  filter_upwards [hcO, ht.eventually hU] with r hr hrU
  refine ⟨_, hrU, ?_, fun a ha ↦ ?_⟩
  · have hmem : paramIncl N (σ (c r), x.2) ∈ F.part 0 := (hval _ hr).1
    rw [paramIncl_eq] at hmem
    exact hmem
  · have h : L (σ (c r)) = L (c r).1 := by rw [← hLπ, (hval _ hr).2]
    have h' := congrFun h ⟨a, ha⟩
    simp only [c, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, hLπ, hsec'] at h'
    exact h'

end TangleGeneral.Generation
