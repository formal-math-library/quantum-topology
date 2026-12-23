import Canon.TangleGeneral.Free.Proofs.Segal.Blend.Projection

/-!
# Blends where the weight is extreme

Where the weight is zero a blend is the member over the first parameter, where it is one that over
the second, and where the parameters agree both; the intermediate parameter, the retracted point
and the tangent spaces are then those of that member.

## Main results

* `TangleGeneral.Segal.exists_blendHomeo_eq`: every point of that member is a blended one.
* `TangleGeneral.Segal.eq_of_blendHomeo_eq`: the data at such a point are those of that member.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace TangleGeneral.Segal

/-- Where a function with values in the unit interval takes an extreme value its derivative
vanishes. -/
theorem deriv_eq_zero_of_extreme {χ : ℝ → ℝ} (hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (h : χ t = 0 ∨ χ t = 1) : deriv χ t = 0 := by
  rcases h with h | h
  · exact IsLocalMin.deriv_eq_zero (Eventually.of_forall fun u ↦ h.trans_le (hχI u).1)
  · exact IsLocalMax.deriv_eq_zero (Eventually.of_forall fun u ↦ (hχI u).2.trans h.ge)

variable {n d : ℕ} {K₀ : Fin d → ℕ} {P : Type} [MetricSpace P]
  {S : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)} {τ : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ}
  {U : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)}
  {r : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P → (Fin 0 → ℝ) × (Fin d → ℝ)}
  {G : OpenPartialHomeomorph
    ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P)) ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P))}
  {P' : Type} [TopologicalSpace P'] {hG : IsBlending S τ U r G} {α β : C(P', P)} {χ : C(ℝ, ℝ)}
  {C₁ C₂ : Set (Fin d → ℝ)} {lo hi : ∀ j, Fin (K₀ j + 1) → ℝ} {mid : C((P × P) × ℝ, P)}
  {δ : ℝ} (room : IsBlendRoom S r G C₁ C₂ lo hi mid δ) (hd : ∀ s, dist (α s) (β s) < δ)
  (hχI : ∀ t, χ t ∈ Icc (0 : ℝ) 1) {x : (Fin 0 → ℝ) × (Fin d → ℝ)} {s : P'} {a : P}
  (ha : (χ (τ x) = 0 ∧ a = α s) ∨ (χ (τ x) = 1 ∧ a = β s) ∨ (α s = β s ∧ a = α s))

include room hd hχI ha in
/-- Every point of the agreeing member at the smaller set of times is a blended point. -/
theorem exists_blendHomeo_eq (hC : C₂ ⊆ C₁) (hxC : x.2 ∈ C₂) (hxa : (x, a) ∈ S) :
    ∃ q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P', (q.1, α q.2) ∈ S ∧ q.1.2 ∈ C₁ ∧
      blendHomeo hG α β χ q = (x, s) := by
  obtain ⟨hxw, rfl⟩ | ⟨hxw, rfl⟩ | ⟨hab, rfl⟩ := ha
  · refine ⟨(x, s), hxa, hC hxC, ?_⟩
    rw [blendHomeo_apply,
      blendPoint_of_weight_zero (x := ((x, χ (τ x)), (α s, β s))) hxw]
  · obtain ⟨e, he, heC, hes, rfl⟩ := room.exists_preimage x (α s) (β s) hxa hxC (hd s)
    have hτe : τ (r (e, β s)) = τ e := by
      have h := (hG.mem_domain _ hes).2
      rw [hG.retraction.2.2.2 _ (hG.mem_domain _ hes).1 he] at h
      exact (hG.retraction.2.2.1 _ h).2
    refine ⟨(e, s), he, heC, ?_⟩
    rw [blendHomeo_apply, show ((e, χ (τ e)), (α s, β s)) = ((e, (1 : ℝ)), (α s, β s)) from
      Prod.ext (Prod.ext rfl ((congrArg χ hτe).symm.trans hxw)) rfl,
      (hG.blendPoint_of_mem hes he).1]
  · refine ⟨(x, s), hxa, hC hxC, ?_⟩
    rw [blendHomeo_apply, hG.blendPoint_of_eq (x := ((x, χ (τ x)), (α s, β s)))
      (mem_source_blendHomeo (hG := hG) (q := (x, s)) room hxa (hC hxC) (hd s) hχI) hab]

variable {q : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P'}

include room hd hχI ha in
/-- At a blended point of an agreeing member the intermediate parameter, the retracted point and
the tangent space are those of that member. -/
theorem eq_of_blendHomeo_eq (hχ : ContDiff ℝ ∞ χ) (hS : IsFibrewiseSubmanifold n S)
    (h0 : ∀ a b, mid ((a, b), 0) = a) (h1 : ∀ a b, mid ((a, b), 1) = b)
    (hself : ∀ a c, mid ((a, a), c) = a) (hqS : (q.1, α q.2) ∈ S) (hqC : q.1.2 ∈ C₁)
    (hqx : blendHomeo hG α β χ q = (x, s)) :
    blendMid τ mid α β χ q = a ∧ r (q.1, a) = x ∧
      Submodule.span ℝ (tangentConeAt ℝ {y | (y, a) ∈ S} x) ≤
        LinearMap.range (followMap hG α β χ q).toLinearMap := by
  have hq : q ∈ (blendHomeo hG α β χ).source :=
    mem_source_blendHomeo room hqS hqC (hd q.2) hχI
  rw [(isIdempotentElem_followMap hχ hq hqS).2]
  obtain ⟨e, s'⟩ := q
  rw [blendHomeo_apply] at hqx
  obtain ⟨hpt, rfl⟩ := Prod.mk.inj hqx
  have hτ' : τ e = τ x := by
    rw [← hpt]
    exact (hG.tau_blendPoint hq).symm
  have hre : r (e, α s') = e := hG.retraction.2.2.2 _ (hG.mem_domain _ hq).1 hqS
  have hX := fibreDeriv_blendHomeo (hG := hG) hχ hq
  obtain ⟨hxw, rfl⟩ | ⟨hxw, rfl⟩ | ⟨hab, rfl⟩ := ha
  · rw [← hτ'] at hxw
    rw [blendPoint_of_weight_zero (x := ((e, χ (τ e)), (α s', β s'))) hxw] at hpt
    obtain rfl : e = x := hpt
    refine ⟨(congrArg (fun c ↦ mid ((α s', β s'), c)) hxw).trans (h0 _ _), hre,
      fun v hv ↦ ⟨v, hv, (hX v).trans ?_⟩⟩
    rw [deriv_eq_zero_of_extreme hχI (.inl hxw), zero_mul]
    exact congrArg Prod.fst (hG.fibreDeriv_of_weight_zero hq hxw v)
  · rw [← hτ'] at hxw
    have hone : ((e, χ (τ e)), (α s', β s')) = ((e, (1 : ℝ)), (α s', β s')) :=
      Prod.ext (Prod.ext rfl hxw) rfl
    have hes : ((e, (1 : ℝ)), (α s', β s')) ∈ G.source := hone ▸ hq
    rw [hone, (hG.blendPoint_of_mem hes hqS).1] at hpt
    obtain rfl : r (e, β s') = x := hpt
    refine ⟨(congrArg (fun c ↦ mid ((α s', β s'), c)) hxw).trans (h1 _ _), rfl, fun z hz ↦ ?_⟩
    obtain ⟨hv, hvz⟩ := hG.exists_preimage_tangent hS hes hqS hz
    refine ⟨_, hv, (hX _).trans ?_⟩
    rw [deriv_eq_zero_of_extreme hχI (.inr hxw), zero_mul]
    exact (congrArg (fun y ↦ (fibreDeriv (blendPoint r) y _).1) hone).trans hvz
  · rw [hG.blendPoint_of_eq hq hab] at hpt
    obtain rfl : e = x := hpt
    refine ⟨?_, hre, fun v hv ↦ ⟨v, hv, (hX v).trans ?_⟩⟩
    · change mid ((α s', β s'), _) = _
      rw [← hab]
      exact hself _ _
    · rw [hG.fibreDeriv_of_eq hq hab]
      rfl

end TangleGeneral.Segal
