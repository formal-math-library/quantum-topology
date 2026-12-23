import Canon.TangleGeneral.Higher.Proofs.Members.Points

/-!
# The marks of bowls

On a bowl the height is four times the square of the horizontal coordinates.  So in every frame
chart a critical point of the height is the origin, where the Hessian is positive definite: with
any mark the bowls lie in the step of index zero of the filtration, and their faces in the step
without critical points.

## Main results

* `TangleGeneral.Higher.Member.isMorse_zero_criticalData_bowl`: the data at a critical point.
* `TangleGeneral.Higher.Member.bowlTangle_constMark_mem`: the bowls are in the first step.
* `TangleGeneral.Higher.Member.bowlTangle_reindex_constMark_mem`: the faces are regular.
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open scoped ContDiff Topology Matrix unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

namespace Member

variable {dir : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  (hdir : ContDiff ℝ ∞ dir)
  (turn : C(ExtSimplex l × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
  (hinj : ∀ q, Function.Injective (turn q))
  (h0 : ∀ s : ExtSimplex l, turn (s, 0) = (horizontalIncl k n).comp (dir s.1))
  (h1 : ∀ s : ExtSimplex l, turn (s, 1) = lastFrame k n)

/-- **At a critical point of the height a bowl is at the origin and has a minimum.** -/
theorem isMorse_zero_criticalData_bowl (s : ExtSimplex l)
    {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hS : ∀ y ∈ S, ∃ τ, coordVector (k := k) y = (bowl hdir turn hinj h0 h1).point (τ, s.1))
    {w : Mark k n} (hf : IsOrthoFrame w.2.1 f) (hc : IsFrameChart S x f c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) (a : Fin (n + 1) → Fin (n + 1) → ℝ) :
    coordVector (k := k) x = 0 ∧ (criticalData c a).IsMorse 0 := by
  obtain ⟨τ₀, L, hx, hslope, -, hH⟩ := exists_criticalData_member _ s hS hf hc hcrit a
  obtain rfl := (slope_bowl_eq_zero_iff hdir turn hinj h0 h1 τ₀ s).1 hslope
  let P : Fin (k + n) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun r ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + n) ↦ ℝ) r).comp (dir s.1)
  let B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    ∑ r, (8 : ℝ) • (P r).smulRight (P r)
  have hB : fderiv ℝ (fun τ ↦ (bowl hdir turn hinj h0 h1).height (τ, s.1)) = fun τ ↦ B τ :=
    funext fun τ ↦ (((bowl hdir turn hinj h0 h1).smooth_height.differentiable (by simp)
      _).hasFDerivAt.comp τ ((hasFDerivAt_id τ).prodMk (hasFDerivAt_const s.1 τ))).fderiv.trans
      (ContinuousLinearMap.ext fun v ↦ by
        show (bowl hdir turn hinj h0 h1).slope (τ, s.1) v = _
        rw [slope_bowl]
        simp [B, P, Finset.mul_sum])
  have hH' : ∀ u v, (criticalData c a).hessian u v =
      ∑ r, 8 * (dir s.1 (L u) r * dir s.1 (L v) r) := fun u v ↦ by
    rw [hH, hB, B.fderiv]
    simp [B, P]
  refine ⟨hx.trans (point_bowl_zero hdir turn hinj h0 h1 s.1), Nat.zero_le _, 0, ⟨fun _ ↦ rfl,
    fun u v ↦ by simp, by simp, fun u v ↦ by simp [hH'], fun u h ↦ absurd (by simp) h⟩,
    fun u _ hu ↦ ?_, linearIndependent_empty_type⟩
  rw [hH']
  have hne : dir s.1 (L u) ≠ 0 := fun e ↦ hu (L.map_eq_zero_iff.1
    (injective_of_horizontalIncl (h0 s ▸ hinj (s, 0)) (e.trans (map_zero _).symm)))
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (by norm_num) (mul_self_nonneg _))
    ⟨r, Finset.mem_univ r, mul_pos (by norm_num) (mul_self_pos.2 hr)⟩

variable {d d' : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {dir : (Fin (L.unop.len + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  (hdir : ContDiff ℝ ∞ dir)
  (turn : C(ExtSimplex L.unop.len × I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)))
  (hinj : ∀ q, Function.Injective (turn q))
  (h0 : ∀ s : ExtSimplex L.unop.len, turn (s, 0) = (horizontalIncl k n).comp (dir s.1))
  (h1 : ∀ s : ExtSimplex L.unop.len, turn (s, 1) = lastFrame k n)
  (hkk : ∀ i, (d.unop i).len ≤ 1) (v : Mark k n)

/-- **The bowls with any mark are in the step of index zero.** -/
theorem bowlTangle_constMark_mem :
    (markedSub (filtrationCondition k n 1) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app L (bowlTangle hdir turn hinj h0 h1 hkk)) := by
  intro s e z _ f hf c hc hcrit
  refine (CriticalData.isInFiltration_succ _).2 (Or.inl ⟨0, le_rfl,
    (isMorse_zero_criticalData_bowl hdir turn hinj h0 h1 s ?_ hf hc hcrit _).2⟩)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hp).2
  exact ⟨τ, (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply p)).trans hτ⟩

/-- **The faces of the bowls are regular**: where in some direction one interval is selected there
is no critical point of the height. -/
theorem bowlTangle_reindex_constMark_mem (g : d ⟶ d') {i : Fin (k + (n + 1))}
    (hg : (g.unop i).toOrderHom 0 = (g.unop i).toOrderHom (Fin.last _)) :
    (markedSub (filtrationCondition k n 0) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d').app L
        ((bowlTangle hdir turn hinj h0 h1 hkk).reindex fun j ↦ (g.unop j).toOrderHom)) := by
  intro s e z hz f hf c hc hcrit
  have hU := (mem_union_stableTuple.1 ((isTangFamily_simplexMembers _).mem_union hz)).2
  obtain ⟨hcar, hbox⟩ := hU
  obtain ⟨-, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 hcar
  have hzero : coordVector (k := k) (prependTimesEquiv k (n + 1) e) = 0 := by
    refine (isMorse_zero_criticalData_bowl hdir turn hinj h0 h1 s ?_ hf hc hcrit
      (readLabels z.1.1.2 f)).1
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨-, τ', hτ'⟩, -⟩ : (_ ∧ ∃ τ', _ = _) ∧ _ :=
      And.imp_left (Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hp).2
    exact ⟨τ', (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply p)).trans hτ'⟩
  rw [coordVector, ContinuousLinearEquiv.symm_apply_apply] at hzero
  have he := (slope_bowl_eq_zero_iff hdir turn hinj h0 h1 0 s).2 rfl
  refine absurd ?_ (point_bowl_not_mem_face hdir turn hinj h0 h1 hkk
    (fun j ↦ (g.unop j).toOrderHom) hg 0 s he)
  rw [point_bowl_zero, ← hzero]
  exact hbox

end Member

end TangleGeneral.Higher
