import Canon.Bridge.Proofs.HigherBord.Families.Tangent
import Canon.CobordismLow.Structured.Proofs.Generic.Move
import Canon.CobordismLow.Structured.Proofs.Generic.Stable
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Canon.TangleGeneral.Continuous.Proofs.Heights

/-!
# Families without heights moved in the times

A move of the times over the parameters, supported over a closed part of the boxes, carries a
family without heights to one with the same intervals, when the moved tangent spaces surject onto
the later times over the intervals.  The tangent spaces of the moved family are the images under
the derivative of the move.  Over compact parameters small moves supported over a compact part of
the boxes keep the surjectivity.

## Main results

* `TangleGeneral.Continuous.paramTangent_image_move`: the moved tangent spaces.
* `TangleGeneral.Continuous.isParamFamilyIn_image_move`: moved families are families.
* `TangleGeneral.Continuous.exists_submersive_move`: small moves keep the surjectivity.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (eventually_tangent_surjects)
open CobordismLow.Generic (Move)
open scoped Topology ContDiff

noncomputable section

namespace TangleGeneral.Continuous

variable {n d : ℕ} {K : Fin d → ℕ} {P : Type} [TopologicalSpace P] {I : ParamGrid K P}
  {M : Set (Canon.Bordism.Ambient d × P)}

/-- A move commutes with the inclusion of the times. -/
theorem apply_paramIncl (F : Move d 0 P) (q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P) :
    F.apply (paramIncl 0 q) = paramIncl 0 (F.chartMap q, q.2) := by
  rw [paramIncl_eq, paramIncl_eq]
  exact Prod.ext (by simp [Move.apply, Move.chartMap, projLinear_inclLinear, map_add]) rfl

/-- The points moved in the times have no heights. -/
theorem eq_zero_image_move (F : Move d 0 P) (hM : ∀ p ∈ M, ∀ j, 0 ≤ j → p.1.1 j = 0) :
    ∀ p ∈ F.apply '' M, ∀ j, 0 ≤ j → p.1.1 j = 0 := by
  rintro _ ⟨p, hp, rfl⟩ j hj
  simp [Move.apply, inclLinear, hM p hp j hj]

/-- In the times a moved set is the image by the move there. -/
theorem paramIncl_preimage_image_move (F : Move d 0 P)
    (hM : ∀ p ∈ M, ∀ j, 0 ≤ j → p.1.1 j = 0) :
    paramIncl 0 ⁻¹' (F.apply '' M) =
      (fun q ↦ (F.chartMap q, q.2)) '' (paramIncl 0 ⁻¹' M) := by
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨q, rfl⟩ := exists_paramIncl (N := 0) (hM p hp)
    rw [apply_paramIncl, paramIncl_eq, paramIncl_eq] at hpx
    exact ⟨q, hp, Prod.ext ((Function.LeftInverse.injective projLinear_inclLinear)
      (congrArg Prod.fst hpx :)) (congrArg Prod.snd hpx :)⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, hq, apply_paramIncl F q⟩

/-- A moved fibrewise submanifold is one. -/
theorem isFibrewiseSubmanifold_image_move (F : Move d 0 P)
    (hM : ∀ p ∈ M, ∀ j, 0 ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold n (paramIncl 0 ⁻¹' M)) :
    IsFibrewiseSubmanifold n (paramIncl 0 ⁻¹' (F.apply '' M)) := by
  rcases isEmpty_or_nonempty P with hP | hP
  · exact fun q ↦ (IsEmpty.false q.2).elim
  obtain ⟨G, hGs, -, hG, hG'⟩ := F.exists_chartHomeo
  rw [paramIncl_preimage_image_move F hM, ← funext hG]
  exact hfam.image_openPartialHomeomorph G (hGs ▸ subset_univ _) (fun q _ ↦ by rw [hG])
    ((F.isSmoothAlongFibres_chartMap.mono (subset_univ _)).congr G.open_source fun q _ ↦ by
      rw [hG]) hG'

/-- **The moved tangent spaces** are the images under the derivative of the move. -/
theorem paramTangent_image_move (F : Move d 0 P) (hM : ∀ p ∈ M, ∀ j, 0 ≤ j → p.1.1 j = 0)
    (hfam : IsFibrewiseSubmanifold n (paramIncl 0 ⁻¹' M)) {p : Canon.Bordism.Ambient d × P}
    (hp : p ∈ M) :
    (paramTangent M p).map (F.tangentMap p).toLinearMap =
      paramTangent (F.apply '' M) (F.apply p) := by
  obtain ⟨q, rfl⟩ := exists_paramIncl (N := 0) (hM p hp)
  rw [apply_paramIncl, paramTangent_paramIncl hM, paramTangent_paramIncl (eq_zero_image_move F hM),
    ← Submodule.map_comp]
  set A : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ) :=
    ContinuousLinearMap.id ℝ _ + fibreDeriv F.change q with hA
  set W := Submodule.span ℝ (tangentConeAt ℝ {v | (v, q.2) ∈ paramIncl 0 ⁻¹' M} q.1)
  have hcomp : (F.tangentMap (paramIncl 0 q)).toLinearMap.comp (inclLinear d 0).toLinearMap =
      (inclLinear d 0).toLinearMap.comp A.toLinearMap :=
    LinearMap.ext fun v ↦ by
      simp [Move.tangentMap, paramIncl_eq, projLinear_inclLinear, map_add, hA]
  rw [hcomp, Submodule.map_comp]
  congr 1
  have hm : (F.chartMap q, q.2) ∈ paramIncl 0 ⁻¹' (F.apply '' M) := by
    rw [paramIncl_preimage_image_move F hM]
    exact ⟨q, hp, rfl⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    refine tangentConeAt_mono ?_
      ((F.hasFDerivAt_chartMap q).hasFDerivWithinAt.mapsTo_tangent_cone hv)
    rintro _ ⟨e, he, rfl⟩
    exact (paramIncl_preimage_image_move F hM).symm ▸ ⟨(e, q.2), he, rfl⟩
  · rw [← (Submodule.equivMapOfInjective A.toLinearMap (F.injective_fibreDeriv q) W).finrank_eq,
      hfam.finrank_span_tangentConeAt (p := q) hp]
    exact ((isFibrewiseSubmanifold_image_move F hM hfam).finrank_span_tangentConeAt hm).symm

/-- **A family moved in the times is a family** over the same intervals, when the move is
supported over a closed part of the boxes and keeps the tangent spaces surjective over the
intervals. -/
theorem isParamFamilyIn_image_move (hM : IsParamFamilyIn n 0 I M) (F : Move d 0 P)
    {T : Set ((Fin d → ℝ) × P)} (hT : IsClosed T) (hTI : T ⊆ I.box) (hF : F.SupportedIn T)
    (hsub : ∀ p ∈ M, ∀ i j, (F.apply p).1.2 i ∈ Icc (I.lo i j p.2) (I.hi i j p.2) →
      SurjectsOntoTimesFrom ((paramTangent M p).map (F.tangentMap p).toLinearMap) i) :
    IsParamFamilyIn n 0 I (F.apply '' M) where
  mem_box := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((hF.keepsTimes F M).timeParam_apply_mem_iff F hT hTI (subset_closure hp)).2
      (hM.mem_box p hp)
  eq_zero := eq_zero_image_move F hM.eq_zero
  isFibrewiseSubmanifold :=
    isFibrewiseSubmanifold_image_move F hM.eq_zero hM.isFibrewiseSubmanifold
  isClosed p hp hbox := by
    rw [show F.apply = F.homeo from rfl, ← F.homeo.image_closure] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hM.isClosed q hq
      (((hF.keepsTimes F M).timeParam_apply_mem_iff F hT hTI hq).1 hbox), rfl⟩
  bounded := by
    refine (Bornology.isBounded_singleton (x := (0 : ℕ → ℝ))).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact funext fun j ↦ eq_zero_image_move F hM.eq_zero p hp j (Nat.zero_le j)
  submersive := by
    rintro _ ⟨p, hp, rfl⟩ i j hj
    rw [← paramTangent_image_move F hM.eq_zero hM.isFibrewiseSubmanifold hp]
    exact hsub p hp i j hj

/-- Near no move at all, linear maps composed with moves keep the tangent spaces surjective over
the intervals, uniformly over a compact set of times and parameters. -/
theorem eventually_submersive_times [T2Space P] (hM : IsParamFamilyIn n 0 I M)
    {T : Set ((Fin d → ℝ) × P)} (hT : IsCompact T) (hTI : T ⊆ I.box) :
    ∀ᶠ z : ((Fin 0 → ℝ) × (Fin d → ℝ)) ×
        (((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ)) in 𝓝 0,
      ∀ p ∈ M, paramTime p ∈ T → ∀ i j,
        p.1.2 i + z.1.2 i ∈ Icc (I.lo i j p.2) (I.hi i j p.2) →
          ∀ w : Fin d → ℝ, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
            {e | (e, p.2) ∈ paramIncl 0 ⁻¹' M} (projLinear d 0 p.1)),
            ∀ j', i ≤ j' → (v + z.2 v).2 j' = w j' := by
  refine ((hM.proper hT hTI).eventually_forall_of_forall_eventually
    (P := fun z p ↦ ∀ i j, p ∈ M →
      p.1.2 i + z.1.2 i ∈ Icc (I.lo i j p.2) (I.hi i j p.2) →
        ∀ w : Fin d → ℝ, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ
          {e | (e, p.2) ∈ paramIncl 0 ⁻¹' M} (projLinear d 0 p.1)),
          ∀ j', i ≤ j' → (v + z.2 v).2 j' = w j')
    fun p hp ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_).mono
    fun z hz p hp hpT i j ↦ hz p ⟨hp, hpT⟩ i j hp
  let Z := (((Fin 0 → ℝ) × (Fin d → ℝ)) ×
    (((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ))) ×
      (Canon.Bordism.Ambient d × P)
  have hp₀ : paramIncl 0 (projLinear d 0 p.1, p.2) ∈ M := by
    rw [paramIncl_projLinear (hM.eq_zero p hp.1)]
    exact hp.1
  by_cases hij : p.1.2 i ∈ Icc (I.lo i j p.2) (I.hi i j p.2)
  · let τ : ((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] {j' : Fin d // i ≤ j'} → ℝ :=
      (ContinuousLinearMap.pi fun j' ↦ ContinuousLinearMap.proj (R := ℝ) j'.1).comp
        (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) (Fin d → ℝ))
    let q : Z → ((Fin 0 → ℝ) × (Fin d → ℝ)) × P := fun z ↦ (projLinear d 0 z.2.1, z.2.2)
    let A : Z → ((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] {j' : Fin d // i ≤ j'} → ℝ := fun z ↦
      τ.comp (ContinuousLinearMap.id ℝ _ + z.1.2)
    have h := eventually_tangent_surjects hM.isFibrewiseSubmanifold (q := q) (A := A)
      (x₀ := ((0 : ((Fin 0 → ℝ) × (Fin d → ℝ)) ×
        (((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ))), p)) (by fun_prop)
      (by fun_prop) hp₀ fun w ↦ by
        obtain ⟨e, he, hew⟩ := hM.submersive p hp.1 i j hij
          fun j' ↦ if h : i ≤ j' then w ⟨j', h⟩ else 0
        rw [← paramIncl_projLinear (hM.eq_zero p hp.1), paramTangent_paramIncl hM.eq_zero] at he
        obtain ⟨v, hv, rfl⟩ := he
        refine ⟨v, by simpa [q] using hv, funext fun j' ↦ ?_⟩
        have := hew j'.1 j'.2
        simp only [j'.2, dite_true] at this
        simpa [A, τ, inclLinear] using this
    filter_upwards [h] with z hz hzm _ w
    obtain ⟨v, hv, hvw⟩ := hz (show paramIncl 0 (projLinear d 0 z.2.1, z.2.2) ∈ M by
      rw [paramIncl_projLinear (hM.eq_zero z.2 hzm)]; exact hzm) fun j' ↦ w j'.1
    exact ⟨v, hv, fun j' hj' ↦ congrFun hvw ⟨j', hj'⟩⟩
  · have hc : Continuous fun z : Z ↦ (z.2.1.2 i + z.1.1.2 i, z.2.2) := by fun_prop
    have hcl : IsClosed {r : ℝ × P | r.1 ∈ Icc (I.lo i j r.2) (I.hi i j r.2)} :=
      (isClosed_le ((I.lo i j).continuous.comp continuous_snd) continuous_fst).inter
        (isClosed_le continuous_fst ((I.hi i j).continuous.comp continuous_snd))
    filter_upwards [(hcl.isOpen_compl.preimage hc).eventually_mem
      (x := ((0 : ((Fin 0 → ℝ) × (Fin d → ℝ)) ×
        (((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ))), p))
          (fun hmem ↦ hij (by simpa using hmem))] with z hz _ hzi
    exact absurd hzi hz

/-- **Small moves keep the surjectivity.** Moves supported over a compact part of the boxes which
are small with their derivatives keep the tangent spaces surjective over the intervals. -/
theorem exists_submersive_move [T2Space P] (hM : IsParamFamilyIn n 0 I M)
    {T : Set ((Fin d → ℝ) × P)} (hT : IsCompact T) (hTI : T ⊆ I.box) :
    ∃ ε > 0, ∀ F : Move d 0 P, F.SupportedIn T → (∀ q, ‖F.change q‖ ≤ ε) →
      (∀ q, ‖fibreDeriv F.change q‖ ≤ ε) → ∀ p ∈ M, ∀ i j,
        (F.apply p).1.2 i ∈ Icc (I.lo i j p.2) (I.hi i j p.2) →
          SurjectsOntoTimesFrom ((paramTangent M p).map (F.tangentMap p).toLinearMap) i := by
  obtain ⟨η, hη, hball⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_submersive_times hM hT hTI)
  refine ⟨η / 2, half_pos hη, fun F hF h₀ h₁ p hp i j hij w ↦ ?_⟩
  set q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P := (projLinear d 0 p.1, p.2)
  by_cases hpT : paramTime p ∈ T
  · obtain ⟨v, hv, hvw⟩ := hball (y := (F.change q, fibreDeriv F.change q))
      (by
        rw [dist_zero_right, Prod.norm_def]
        exact (max_le (h₀ q) (h₁ q)).trans_lt (half_lt_self hη))
      p hp hpT i j hij w
    refine ⟨F.tangentMap p (inclLinear d 0 v), Submodule.mem_map_of_mem ?_, fun j' hj' ↦ ?_⟩
    · rw [← paramIncl_projLinear (hM.eq_zero p hp), paramTangent_paramIncl hM.eq_zero]
      exact Submodule.mem_map_of_mem hv
    · rw [← hvw j' hj']
      simp only [Move.tangentMap, q, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.id_apply, projLinear_inclLinear]
      rw [← map_add]
      rfl
  · have hc : Continuous fun y : (Fin 0 → ℝ) × (Fin d → ℝ) ↦ (y.2, p.2) := by fun_prop
    have hz : (fun y ↦ F.change (y, p.2)) =ᶠ[𝓝 q.1] fun _ ↦ 0 :=
      ((hT.isClosed.preimage hc).isOpen_compl.eventually_mem (x := q.1) hpT).mono
        fun y hy ↦ hF (y, p.2) hy
    obtain ⟨e, he, hew⟩ := hM.submersive p hp i j (by
      have h0 : F.change (projLinear d 0 p.1, p.2) = 0 := hz.self_of_nhds
      rw [F.time_apply, h0] at hij
      simpa using hij) w
    refine ⟨F.tangentMap p e, Submodule.mem_map_of_mem he, fun j' hj' ↦ ?_⟩
    have hd : fibreDeriv F.change q = 0 := by
      change fderiv ℝ (fun y ↦ F.change (y, p.2)) q.1 = 0
      rw [hz.fderiv_eq]
      exact fderiv_const_apply 0
    rw [← hew j' hj']
    simp [Move.tangentMap, q] at hd ⊢
    simp [hd]

end TangleGeneral.Continuous
