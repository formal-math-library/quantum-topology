import Canon.TangleGeneral.Continuous.Proofs.Follow
import Canon.TangleGeneral.Free.Proofs.Segal.Blend.Image

/-!
# Labels on a moved piece

A moved piece takes its labels from a family of labelled members through a continuous choice of an
old point for each of its points and projections onto its tangent spaces which are injective on
the old ones there; a label is the old one where the old tangent vectors are tangent to the piece.

## Main results

* `TangleGeneral.Segal.exists_follow_movedPiece`: the labelled family on a moved piece.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Continuous
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

omit [TopologicalSpace P] in
/-- Tangent spaces of a member without heights, on points without heights. -/
theorem span_tangentConeAt_union_eq {μ : FamilyMember (k + n) 1 K}
    {M : Set (Canon.Bordism.Ambient (k + n) × P)} {s : P}
    (hu : ∀ e, e ∈ μ.union ↔ (e, s) ∈ M) (hM : ∀ p ∈ M, ∀ j, 0 ≤ j → p.1.1 j = 0)
    (x : (Fin 0 → ℝ) × (Fin (k + n) → ℝ)) :
    Submodule.span ℝ (tangentConeAt ℝ μ.union (inclLinear (k + n) 0 x)) =
      (Submodule.span ℝ (tangentConeAt ℝ {y | (y, s) ∈ paramIncl 0 ⁻¹' M} x)).map
        (inclLinear (k + n) 0).toLinearMap := by
  have h := paramTangent_paramIncl hM (x, s)
  rw [paramIncl_eq] at h
  rw [show μ.union = {e | (e, s) ∈ M} from Set.ext hu]
  exact h

/-- A map on points without heights, extended by zero, is injective on included subspaces where
it was, and maps them to the included images. -/
theorem injOn_map_inclLinear_proj {d : ℕ}
    {L : ((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ)}
    {T : Submodule ℝ ((Fin 0 → ℝ) × (Fin d → ℝ))} (h : InjOn L T) :
    InjOn ((inclLinear d 0).comp (L.comp (projLinear d 0)))
        (T.map (inclLinear d 0).toLinearMap : Set (Canon.Bordism.Ambient d)) ∧
      (T.map (inclLinear d 0).toLinearMap).map
          ((inclLinear d 0).comp (L.comp (projLinear d 0))).toLinearMap =
        (T.map L.toLinearMap).map (inclLinear d 0).toLinearMap := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ hvv
    refine congrArg _ (h hv hv' ?_)
    have h' := Function.LeftInverse.injective (projLinear_inclLinear (n := d) (N := 0)) hvv
    change L (projLinear d 0 (inclLinear d 0 v)) = L (projLinear d 0 (inclLinear d 0 v')) at h'
    rwa [projLinear_inclLinear, projLinear_inclLinear] at h'
  · rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · T) (LinearMap.ext fun v ↦
      congrArg (inclLinear d 0) (congrArg L (projLinear_inclLinear v)))

variable {v : P → TangMember π K} {M : Set (Canon.Bordism.Ambient (k + n) × P)}
  {J : ParamGrid K P'}
  {Θ : OpenPartialHomeomorph (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P')
    (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P')}
  {A : Set (((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P')} {C : Set (Fin (k + n) → ℝ)}
  {g : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P' → (Fin 0 → ℝ) × (Fin (k + n) → ℝ)}
  {c : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P' → P}
  {L₀ : ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) × P' →
    ((Fin 0 → ℝ) × (Fin (k + n) → ℝ)) →L[ℝ] (Fin 0 → ℝ) × (Fin (k + n) → ℝ)}

/-- An idempotent map without heights, extended by zero, fixes the included vectors of its
range. -/
theorem eqOn_inclLinear_proj_id {d : ℕ}
    {L : ((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin 0 → ℝ) × (Fin d → ℝ)} (hL : IsIdempotentElem L)
    {T : Submodule ℝ ((Fin 0 → ℝ) × (Fin d → ℝ))} (hT : T ≤ LinearMap.range L.toLinearMap) :
    EqOn ((inclLinear d 0).comp (L.comp (projLinear d 0))) id
      (T.map (inclLinear d 0).toLinearMap : Set (Canon.Bordism.Ambient d)) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, rfl⟩ := hT hx
  change inclLinear _ 0 (L (projLinear _ 0 (inclLinear _ 0 (L y)))) = _
  rw [projLinear_inclLinear]
  exact congrArg _ (DFunLike.congr_fun hL.eq y)

/-- The tangent spaces of the member of a moved piece at a point, from those at the point behind. -/
theorem span_union_movedPiece {μ : FamilyMember (k + n) 1 K}
    {p : Canon.Bordism.Ambient (k + n) × P'}
    (hu : ∀ e, e ∈ μ.union ↔ (e, p.2) ∈ movedPiece J Θ A C)
    (hp : paramIncl 0 (Θ (movedBack Θ p)) = p) :
    Submodule.span ℝ (tangentConeAt ℝ μ.union p.1) =
      (Submodule.span ℝ (tangentConeAt ℝ {y | (y, (Θ (movedBack Θ p)).2) ∈
        paramIncl 0 ⁻¹' movedPiece J Θ A C} (Θ (movedBack Θ p)).1)).map
          (inclLinear (k + n) 0).toLinearMap := by
  rw [paramIncl_eq] at hp
  have h₁ := congrArg Prod.fst hp
  have h₂ : (Θ (movedBack Θ p)).2 = p.2 := congrArg Prod.snd hp
  refine (congrArg (fun z ↦ Submodule.span ℝ (tangentConeAt ℝ μ.union z)) h₁.symm).trans
    (span_tangentConeAt_union_eq (fun e ↦ ?_) eq_zero_of_mem_movedPiece _)
  rw [hu e, h₂]

/-- A moved piece takes labels along projections onto its tangent spaces. -/
theorem exists_follow_movedPiece (hv : IsTangFamily v)
    (hvu : ∀ s e, e ∈ (v s).base.union ↔ (e, s) ∈ M) (hM : ∀ p ∈ M, ∀ j, 0 ≤ j → p.1.1 j = 0)
    (hM' : IsParamFamilyIn n 0 J (movedPiece J Θ A C)) (hsrc : {q ∈ A | q.1.2 ∈ C} ⊆ Θ.source)
    (hg : ContinuousOn g {q ∈ A | q.1.2 ∈ C}) (hc : ContinuousOn c {q ∈ A | q.1.2 ∈ C})
    (hL : ContinuousOn L₀ {q ∈ A | q.1.2 ∈ C})
    (hgM : ∀ q ∈ A, q.1.2 ∈ C → paramIncl 0 (g q, c q) ∈ M)
    (hLp : ∀ q ∈ A, q.1.2 ∈ C → ((Θ q).1.2, (Θ q).2) ∈ J.box → IsIdempotentElem (L₀ q) ∧
      LinearMap.range (L₀ q).toLinearMap = Submodule.span ℝ (tangentConeAt ℝ
        {y | (y, (Θ q).2) ∈ paramIncl 0 ⁻¹' movedPiece J Θ A C} (Θ q).1))
    (hLρ : ∀ q ∈ A, q.1.2 ∈ C →
      InjOn (L₀ q) (Submodule.span ℝ (tangentConeAt ℝ {y | (y, c q) ∈ paramIncl 0 ⁻¹' M} (g q))) ∧
      (Submodule.span ℝ (tangentConeAt ℝ {y | (y, c q) ∈ paramIncl 0 ⁻¹' M} (g q))).map
        (L₀ q).toLinearMap = LinearMap.range (L₀ q).toLinearMap) :
    ∃ u : P' → TangMember π K, IsTangFamily u ∧
      (∀ s, (u s).base.lo = (J.lo · · s) ∧ (u s).base.hi = (J.hi · · s)) ∧
      (∀ s e, e ∈ (u s).base.union ↔ (e, s) ∈ movedPiece J Θ A C) ∧
      ∀ q ∈ A, q.1.2 ∈ C → ((Θ q).1.2, (Θ q).2) ∈ J.box →
        Submodule.span ℝ (tangentConeAt ℝ {y | (y, c q) ∈ paramIncl 0 ⁻¹' M} (g q)) ≤
          LinearMap.range (L₀ q).toLinearMap →
        (u (Θ q).2).label (inclLinear (k + n) 0 (Θ q).1) =
          (v (c q)).label (inclLinear (k + n) 0 (g q)) := by
  let F : ParamFamily n (k + n) 1 K P' :=
    ⟨J, fun _ ↦ movedPiece J Θ A C, fun _ ↦ ⟨0, hM'⟩,
      fun a b h ↦ absurd (Subsingleton.elim a b) h⟩
  have hFu : ∀ s e, e ∈ (F.member s).union ↔ (e, s) ∈ movedPiece J Θ A C := fun s e ↦ by
    simp [F, FamilyMember.union, ParamFamily.member]
  let back := fun p : totalSet F.member ↦ movedBack Θ p.1
  have hback := fun p : totalSet F.member ↦ movedBack_mem hsrc ((hFu _ _).1 p.2)
  have hbc : Continuous back := (continuous_movedBack hsrc).comp_continuous
    continuous_subtype_val fun p ↦ (hFu _ _).1 p.2
  have hbm := fun p ↦ (hback p).1
  have hρ : ∀ p, (inclLinear (k + n) 0 (g (back p)), c (back p)) ∈
      totalSet fun s ↦ (v s).base := fun p ↦ by
    have h := hgM _ (hbm p).1 (hbm p).2
    rw [paramIncl_eq] at h
    exact (hvu _ _).2 h
  let ρ : C(totalSet F.member, totalSet fun s ↦ (v s).base) :=
    ⟨fun p ↦ ⟨_, hρ p⟩, (((inclLinear (k + n) 0).continuous.comp (hg.comp_continuous hbc hbm)
      ).prodMk (hc.comp_continuous hbc hbm)).subtype_mk hρ⟩
  have hnew : ∀ p : totalSet F.member,
      Submodule.span ℝ (tangentConeAt ℝ (F.member p.1.2).union p.1.1) =
        (LinearMap.range (L₀ (back p)).toLinearMap).map (inclLinear (k + n) 0).toLinearMap :=
    fun p ↦ by
      rw [(hLp _ (hbm p).1 (hbm p).2 (hback p).2.1).2]
      exact span_union_movedPiece (hFu _) (hback p).2.2
  have hold := fun p : totalSet F.member ↦
    span_tangentConeAt_union_eq (hvu (c (back p))) hM (g (back p))
  let L : totalSet F.member → Canon.Bordism.Ambient (k + n) →L[ℝ]
      Canon.Bordism.Ambient (k + n) :=
    fun p ↦ (inclLinear (k + n) 0).comp ((L₀ (back p)).comp (projLinear (k + n) 0))
  have hLc : Continuous fun x : totalSet F.member × Canon.Bordism.Ambient (k + n) ↦
      L x.1 x.2 :=
    (inclLinear (k + n) 0).continuous.comp (((hL.comp_continuous hbc hbm).comp
      continuous_fst).clm_apply ((projLinear (k + n) 0).continuous.comp continuous_snd))
  have hLp' : ∀ p, IsIdempotentElem (L p) ∧ LinearMap.range (L p).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ (F.member p.1.2).union p.1.1) := fun p ↦
    ⟨isIdempotentElem_inclLinear_proj (hLp _ (hbm p).1 (hbm p).2 (hback p).2.1).1,
      (range_inclLinear_proj _).trans (hnew p).symm⟩
  have hLρ' : ∀ p, InjOn (L p) (Submodule.span ℝ
        (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)) ∧
      (Submodule.span ℝ (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)).map
        (L p).toLinearMap = Submodule.span ℝ (tangentConeAt ℝ (F.member p.1.2).union p.1.1) :=
    fun p ↦ by
      obtain ⟨hinj, hmap⟩ := hLρ _ (hbm p).1 (hbm p).2
      rw [show Submodule.span ℝ (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1) = _ from
        hold p, hnew p, ← hmap]
      exact injOn_map_inclLinear_proj hinj
  obtain ⟨u, hu, hbase, hlab⟩ := hv.exists_follow_pointwise ⟨F, rfl⟩
    (fun s e he ↦ funext fun j ↦
      eq_zero_of_mem_movedPiece (e, s) ((hFu s e).1 he) j (Nat.zero_le j)) ρ hLc hLp' hLρ'
  refine ⟨u, hu, fun s ↦ by rw [hbase]; exact ⟨rfl, rfl⟩,
    fun s e ↦ by rw [hbase]; exact hFu s e, fun q hq hqC hb hle ↦ ?_⟩
  have hp : (inclLinear (k + n) 0 (Θ q).1, (Θ q).2) ∈ totalSet F.member :=
    (hFu _ _).2 ⟨Θ q, ⟨hb, q, ⟨hq, hqC⟩, rfl⟩, paramIncl_eq _⟩
  have hbq : back ⟨_, hp⟩ = q := by
    simp only [back, movedBack, projLinear_inclLinear, Prod.mk.eta, Θ.left_inv (hsrc ⟨hq, hqC⟩)]
  obtain ⟨z, z', hz, hz', -, hzz⟩ := hlab ⟨_, hp⟩
  rw [show (ρ ⟨_, hp⟩).1.2 = c (back ⟨_, hp⟩) from rfl,
    show (ρ ⟨_, hp⟩).1.1 = inclLinear (k + n) 0 (g (back ⟨_, hp⟩)) from rfl, hold ⟨_, hp⟩,
    hbq] at hzz
  rw [show (ρ ⟨_, hp⟩).1.2 = c (back ⟨_, hp⟩) from rfl,
    show (ρ ⟨_, hp⟩).1.1 = inclLinear (k + n) 0 (g (back ⟨_, hp⟩)) from rfl, hbq] at hz
  refine hz'.trans ((congrArg some (hzz ?_)).trans hz.symm)
  have h := eqOn_inclLinear_proj_id (hLp q hq hqC hb).1 hle
  simp only [L, hbq]
  exact h

end TangleGeneral.Segal
