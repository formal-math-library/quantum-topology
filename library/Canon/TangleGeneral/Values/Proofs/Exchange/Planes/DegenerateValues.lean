import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.RegularModels

/-!
# Degenerate values of regular models

A regular model of the plane whose intervals in one direction may be made the whole span, the
graph staying transverse, has up to paths the value of the model with these intervals, and that
is a degenerate one.  So over a box without turns near it the value is degenerate in the second
direction, and over an edge whose box the graph misses in the first.

## Main results

* `TangleGeneral.Values.ModelTheory.π₀_mk_value_app`: parameters give one component.
* `TangleGeneral.Values.isTransverse_planeMove_whole`: intervals growing to the whole span.
* `TangleGeneral.Values.exists_degenerate_plane`: **degenerate values.**
-/

open CategoryTheory Simplicial Opposite Set HigherCat
open CobordismLow (MovingGrid)
open CobordismGeneral.Values (IsTransverse wholeGrid span_wholeGrid)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} (τ : ModelTheory Z) {E F : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Fin 3 → SimplexCategory}
  {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}

/-- The values at two parameters lie in one component. -/
theorem ModelTheory.π₀_mk_value_app (h : IsSolidModel G q) (ha : τ.Allowed G q) (x y : E) :
    SSet.π₀.mk ((τ.value h ha).app (op ⦋0⦌) fun _ ↦ x) =
      SSet.π₀.mk ((τ.value h ha).app (op ⦋0⦌) fun _ ↦ y) := by
  let v : (SSet.codisc E) _⦋1⦌ := ![x, y]
  refine SSet.π₀.sound (SSet.Edge.mk ((τ.value h ha).app (op ⦋1⦌) v) ?_ ?_)
  all_goals
    refine ((τ.value h ha).naturality_apply _ v).symm.trans ?_
    exact congrArg ((τ.value h ha).app (op ⦋0⦌)) (funext fun i ↦ by fin_cases i; rfl)

/-- Models agreeing at two parameters have equal values there. -/
theorem ModelTheory.value_app_eq {G' : SolidGrid F K} {q' : (Fin 2 → ℝ) × F → ℝ}
    (h : IsSolidModel G q) (ha : τ.Allowed G q) (h' : IsSolidModel G' q') (ha' : τ.Allowed G' q')
    (p : E) (p' : F) (hlo : ∀ r y, G.lo r y p = G'.lo r y p')
    (hhi : ∀ r y, G.hi r y p = G'.hi r y p') (hq : ∀ z, q (z, p) = q' (z, p')) :
    (τ.value h ha).app (op ⦋0⦌) (fun _ ↦ p) = (τ.value h' ha').app (op ⦋0⦌) fun _ ↦ p' := by
  have e := congrArg SSet.yonedaEquiv (τ.value_congr_along h ha h' ha'
    (ContinuousAffineMap.const ℝ ℝ p) (ContinuousAffineMap.const ℝ ℝ p')
    (fun r y _ ↦ hlo r y) (fun r y _ ↦ hhi r y) (fun z _ ↦ hq z) fun _ : Fin 1 ↦ (0 : ℝ))
  rw [yonedaEquiv_codiscSimplex_comp, yonedaEquiv_codiscSimplex_comp] at e
  exact e

variable {k k' : Fin 2 → SimplexCategory}

/-- At time zero moving intervals are the first ones, at time one the second. -/
theorem planeSolid_ends (D₀ D₁ : MovingGrid PUnit fun r ↦ (k r).len) (r : Fin 3)
    (y : Fin (((appendZeroFunctor 2 1).obj k r).len + 1)) :
    ((planeSolid D₀ D₁).lo r y 0 = (planeConst D₀).lo r y 0 ∧
      (planeSolid D₀ D₁).hi r y 0 = (planeConst D₀).hi r y 0) ∧
      (planeSolid D₀ D₁).lo r y 1 = (planeConst D₁).lo r y 0 ∧
        (planeSolid D₀ D₁).hi r y 1 = (planeConst D₁).hi r y 0 := by
  simp only [planeSolid, SolidGrid.mix, planeConst,
    Real.smoothTransition.zero_of_nonpos le_rfl, Real.smoothTransition.one_of_one_le le_rfl]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- **Intervals growing to the whole span** keep the graph transverse. -/
theorem isTransverse_planeMove_whole {D : MovingGrid PUnit fun r ↦ (k r).len} {f : ℝ → ℝ}
    (s : Fin 2) (h : IsTransverse (wholeGrid D s) fun x ↦ f x.1) :
    IsTransverse (planeMove D (wholeGrid D s)) fun x ↦ f x.1 := by
  have hspan : ∀ (v : I) t, t ∈ (planeMove D (wholeGrid D s)).span v →
      t ∈ (wholeGrid D s).span ⟨⟩ := fun v t ht r ↦ by
    obtain ⟨e₁, e₂⟩ := CobordismGeneral.Values.wholeGrid_ends D s r ⟨⟩
    have h₁ := (ht r).1
    have h₂ := (ht r).2
    simp only [planeMove, MovingGrid.comap, MovingGrid.mix, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, e₁, e₂] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  have hin : ∀ (r : Fin 2) y (v : I) x, x ∈ Icc ((planeMove D (wholeGrid D s)).lo r y v)
      ((planeMove D (wholeGrid D s)).hi r y v) →
      x ∈ Icc ((wholeGrid D s).lo r y ⟨⟩) ((wholeGrid D s).hi r y ⟨⟩) := by
    intro r y v x hx
    simp only [planeMove, MovingGrid.comap, MovingGrid.mix, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, wholeGrid, mem_Icc] at hx ⊢
    have h₁ := D.monotone_lo r ⟨⟩ (Fin.zero_le y)
    have h₂ := D.monotone_hi r ⟨⟩ (Fin.le_last y)
    dsimp only at h₁ h₂
    obtain ⟨hv₀, hv₁⟩ := v.2
    split_ifs at hx ⊢ <;> constructor <;> nlinarith [hx.1, hx.2]
  exact
    { first := fun y v t ht hy ↦ h.first y ⟨⟩ t (hspan v t ht) (hin 0 y v _ hy)
      second := fun y v t ht hy hd ↦ h.second y ⟨⟩ t (hspan v t ht) (hin 1 y v _ hy) hd
      bound := fun v t ht ↦ h.bound ⟨⟩ t (hspan v t ht) }

variable {τ} {σ₀ : ℝ} {g : ℝ → ℝ}

/-- **Degenerate values.**  When the intervals may move to ones selected from fewer, the graph
staying transverse, the value of a model with the first intervals is degenerate up to paths. -/
theorem exists_degenerate_plane (hτ : τ.AllowsRegular) (hg : ContDiff ℝ ∞ g) (hσ : |σ₀| = 1)
    (θ : k ⟶ k') (θ' : k' ⟶ k) {D D₁ : MovingGrid PUnit fun r ↦ (k r).len}
    (htr : IsTransverse (planeMove D D₁) fun x ↦ g x.1)
    (hθ : ∀ r y, D₁.lo r ((θ' r).toOrderHom ((θ r).toOrderHom y)) ⟨⟩ = D₁.lo r y ⟨⟩ ∧
      D₁.hi r ((θ' r).toOrderHom ((θ r).toOrderHom y)) ⟨⟩ = D₁.hi r y ⟨⟩)
    {G : SolidGrid E ((appendZeroFunctor 2 1).obj k)} (h : IsSolidModel G q) (ha : τ.Allowed G q)
    (p : E) (hlo : ∀ r y, G.lo r y p = (planeConst D).lo r y 0)
    (hhi : ∀ r y, G.hi r y p = (planeConst D).hi r y 0)
    (hq : ∀ z, q (z, p) = σ₀ * (z 1 - g (z 0))) :
    ∃ z : ((bottomPlane Z).obj (op k')) _⦋0⦌,
      SSet.π₀.mk (show ((bottomPlane Z).obj (op k)) _⦋0⦌ from
          (τ.value h ha).app (op ⦋0⦌) fun _ ↦ p) =
        SSet.π₀.mk (((bottomPlane Z).map θ.op).app (op ⦋0⦌) z) := by
  have hg' : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ g x.1 := hg.comp contDiff_fst
  have hm := isSolidModel_planeHeight hg' hσ htr
  have hσ0 : σ₀ ≠ 0 := fun e ↦ by simp [e] at hσ
  have hma : τ.Allowed (planeSolid D D₁) (movingHeight σ₀ fun x ↦ g x.1) :=
    hτ hm fun x z _ _ ↦ ⟨1, by simp [fderiv_movingHeight hg', hσ0]⟩
  refine ⟨(τ.value (hm.reindex ((appendZeroFunctor 2 1).map θ')) (τ.allowed_reindex hma _)).app
    (op ⦋0⦌) fun _ ↦ (1 : ℝ), ?_⟩
  refine Eq.trans (congrArg SSet.π₀.mk (τ.value_app_eq h ha hm hma p (0 : ℝ)
    (fun r y ↦ (hlo r y).trans (planeSolid_ends D D₁ r y).1.1.symm)
    (fun r y ↦ (hhi r y).trans (planeSolid_ends D D₁ r y).1.2.symm) hq)) ?_
  refine (τ.π₀_mk_value_app hm hma 0 1).trans (congrArg SSet.π₀.mk ?_)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (τ.value_map (hm.reindex _) (τ.allowed_reindex hma _) ((appendZeroFunctor 2 1).map θ))
      (op ⦋0⦌)) (fun _ ↦ (1 : ℝ))).symm
  refine τ.value_app_eq _ _ _ _ _ _ (fun r y ↦ ?_) (fun r y ↦ ?_) fun _ ↦ rfl <;>
    refine Eq.symm ?_ <;>
    simp only [SolidGrid.reindex, (planeSolid_ends D D₁ r _).2] <;> fin_cases r
  exacts [(hθ 0 y).1, (hθ 1 y).1, rfl, (hθ 0 y).2, (hθ 1 y).2, rfl]

end TangleGeneral.Values

end
