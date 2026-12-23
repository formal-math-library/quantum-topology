import Canon.TangleGeneral.Continuous.Proofs.Member
import Canon.TangleGeneral.Continuous.Proofs.SubmanifoldSubspace

/-!
# Labels following a transport of tangent spaces

A family of members without heights with a continuous map to a labelled family and projections
onto its tangent spaces, injective on the old ones at the images, carries the labels along: the
points keep their points of the label space, and the paths follow the projections.

## Main definitions

* `TangleGeneral.Continuous.euclidMap L`: a map of tangent spaces without heights, on times.

## Main results

* `TangleGeneral.Continuous.IsTangFamily.exists_follow_pointwise`: the followed family, keeping
  each label where the transport is trivial.
* `TangleGeneral.Continuous.IsTangFamily.exists_follow`: the same, keeping whole members.
-/

open Set Filter Canon.Bordism HigherBord
open CobordismLow (totalSet)
open TangleGeneral.Labels (PathSpace)
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

/-- A linear map of points, on the vectors of their times. -/
def euclidMap {d : ℕ} (L : Canon.Bordism.Ambient d →L[ℝ] Canon.Bordism.Ambient d) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
  (toEuclid d).comp (L.comp (ofEuclid d))

/-- Tangent vectors to sets without heights have no heights. -/
theorem fst_eq_zero_of_mem_span_tangentConeAt {d : ℕ} {A : Set (Canon.Bordism.Ambient d)}
    (hA : ∀ e ∈ A, e.1 = 0) {e v : Canon.Bordism.Ambient d}
    (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ A e)) : v.1 = 0 := by
  have h : Submodule.span ℝ (tangentConeAt ℝ A e) ≤
      (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin d → ℝ)).toLinearMap.ker := by
    refine Submodule.span_le.2 fun w hw ↦ ?_
    obtain ⟨α, Fl, hFl, c, y, hy, hyA, hlim⟩ := exists_fun_of_mem_tangentConeAt hw
    have := hFl
    have hcl : e ∈ closure A := mem_closure_of_nonempty_tangentConeAt ⟨w, hw⟩
    have hA' : IsClosed {x : Canon.Bordism.Ambient d | x.1 = 0} :=
      isClosed_singleton.preimage continuous_fst
    have he : e.1 = 0 := closure_minimal (fun x hx ↦ hA x hx) hA' hcl
    refine tendsto_nhds_unique ((continuous_fst.tendsto w).comp hlim)
      (tendsto_const_nhds.congr' (hyA.mono fun a ha ↦ ?_))
    have h1 := hA _ ha
    rw [Prod.fst_add, he, zero_add] at h1
    simp [h1]
  exact h hv

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]

/-- Labels follow a transport of tangent spaces to a family without heights, keeping their points
of the label space, and are kept at each point where the transport is trivial. -/
theorem IsTangFamily.exists_follow_pointwise {v : P → TangMember π K} (hv : IsTangFamily v)
    {b : Q → FamilyMember (k + n) 1 K} (hb : IsMemberFamily n b)
    (h0 : ∀ s, ∀ e ∈ (b s).union, e.1 = 0) (ρ : C(totalSet b, totalSet fun s ↦ (v s).base))
    {L : totalSet b → Canon.Bordism.Ambient (k + n) →L[ℝ] Canon.Bordism.Ambient (k + n)}
    (hL : Continuous fun q : totalSet b × Canon.Bordism.Ambient (k + n) ↦ L q.1 q.2)
    (hLp : ∀ p, IsIdempotentElem (L p) ∧ LinearMap.range (L p).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ (b p.1.2).union p.1.1))
    (hLρ : ∀ p, InjOn (L p) (Submodule.span ℝ
        (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)) ∧
      (Submodule.span ℝ (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)).map
        (L p).toLinearMap = Submodule.span ℝ (tangentConeAt ℝ (b p.1.2).union p.1.1)) :
    ∃ u : Q → TangMember π K, IsTangFamily u ∧ (∀ q, (u q).base = b q) ∧
      ∀ p : totalSet b, ∃ z z', (v (ρ p).1.2).label (ρ p).1.1 = some z ∧
        (u p.1.2).label p.1.1 = some z' ∧ z'.1.1 = z.1.1 ∧
        (EqOn (L p) id (Submodule.span ℝ
          (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)) → z' = z) := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  let L' := fun p ↦ euclidMap (L p)
  let old := fun p : totalSet b ↦
    Submodule.span ℝ (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)
  have hzero : ∀ p, ∀ e ∈ old p, e.1 = 0 := fun p e he ↦
    fst_eq_zero_of_mem_span_tangentConeAt (hv.fst_eq_zero _) he
  have hLzero : ∀ p e, (L p e).1 = 0 := fun p e ↦
    fst_eq_zero_of_mem_span_tangentConeAt (h0 _) ((hLp p).2.le ⟨e, rfl⟩)
  have hcomm : ∀ p, ∀ e ∈ old p, L' p (toEuclid (k + n) e) = toEuclid (k + n) (L p e) :=
    fun p e he ↦ by
      change toEuclid (k + n) (L p (ofEuclid (k + n) (toEuclid (k + n) e))) = _
      rw [ofEuclid_toEuclid (hzero p e he)]
  have hidem : ∀ p, IsIdempotentElem (L' p) := fun p ↦ ContinuousLinearMap.ext fun x ↦ by
    change toEuclid (k + n) (L p (ofEuclid (k + n) (toEuclid (k + n) (L p (ofEuclid
        (k + n) x))))) = _
    rw [ofEuclid_toEuclid (hLzero p _)]
    exact congrArg _ (DFunLike.congr_fun (hLp p).1.eq _)
  have hstart : ∀ p x, ((w (ρ p)).1.2 0).1 x = 0 → ∃ e ∈ old p, toEuclid (k + n) e = x :=
    fun p x hx ↦ (hwv (ρ p)).2.start_apply_eq_zero.1 hx
  have hinj : ∀ p x, ((w (ρ p)).1.2 0).1 x = 0 → L' p x = 0 → x = 0 := fun p x hx hLx ↦ by
    obtain ⟨e, he, rfl⟩ := hstart p x hx
    rw [hcomm p e he] at hLx
    have h := congrArg (ofEuclid (k + n)) hLx
    rw [ofEuclid_toEuclid (hLzero p e), map_zero] at h
    rw [(hLρ p).1 he (Submodule.zero_mem _) (h.trans (map_zero _).symm), map_zero]
  have hL'c : Continuous L' := continuous_clm_apply.2 fun x ↦ (toEuclid (k + n)).continuous.comp
    (hL.comp (continuous_id.prodMk continuous_const))
  let w' : totalSet b → PathSpace π := fun p ↦
    followLabel (w (ρ p)) (L' p) (hidem p) (hinj p)
  refine ⟨withLabel b w', isTangFamily_withLabel hb h0
    (continuous_followLabel (hw.comp ρ.continuous) hL'c hidem hinj) fun p ↦ ?_, fun _ ↦ rfl,
    fun p ↦ ⟨w (ρ p), w' p, (hwv (ρ p)).1, dif_pos p.2, rfl, fun hfix ↦
      followLabel_of_fixed _ (hidem p) (hinj p) fun x hx ↦ ?_⟩⟩
  · refine IsPlanePath.followPath (hwv (ρ p)).2 (hidem p) (hinj p) ?_
    rw [← (hLρ p).2, ← Submodule.map_comp, ← Submodule.map_comp]
    ext x
    exact ⟨fun ⟨e, he, h⟩ ↦ ⟨e, he, (hcomm p e he).symm.trans h⟩,
      fun ⟨e, he, h⟩ ↦ ⟨e, he, (hcomm p e he).trans h⟩⟩
  · obtain ⟨e', he', rfl⟩ := hstart p x hx
    rw [hcomm p e' he']
    exact congrArg _ (hfix he')

/-- Labels follow a transport of tangent spaces to a family without heights, keeping their points
of the label space, and a member where the transport is trivial keeps all its labels. -/
theorem IsTangFamily.exists_follow {v : P → TangMember π K} (hv : IsTangFamily v)
    {b : Q → FamilyMember (k + n) 1 K} (hb : IsMemberFamily n b)
    (h0 : ∀ s, ∀ e ∈ (b s).union, e.1 = 0) (ρ : C(totalSet b, totalSet fun s ↦ (v s).base))
    {L : totalSet b → Canon.Bordism.Ambient (k + n) →L[ℝ] Canon.Bordism.Ambient (k + n)}
    (hL : Continuous fun q : totalSet b × Canon.Bordism.Ambient (k + n) ↦ L q.1 q.2)
    (hLp : ∀ p, IsIdempotentElem (L p) ∧ LinearMap.range (L p).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ (b p.1.2).union p.1.1))
    (hLρ : ∀ p, InjOn (L p) (Submodule.span ℝ
        (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)) ∧
      (Submodule.span ℝ (tangentConeAt ℝ (v (ρ p).1.2).base.union (ρ p).1.1)).map
        (L p).toLinearMap = Submodule.span ℝ (tangentConeAt ℝ (b p.1.2).union p.1.1)) :
    ∃ u : Q → TangMember π K, IsTangFamily u ∧ (∀ q, (u q).base = b q) ∧
      (∀ p : totalSet b, ∃ z z', (v (ρ p).1.2).label (ρ p).1.1 = some z ∧
        (u p.1.2).label p.1.1 = some z' ∧ z'.1.1 = z.1.1) ∧
      ∀ q s, b q = (v s).base → (∀ p : totalSet b, p.1.2 = q → (ρ p).1 = (p.1.1, s) ∧
        EqOn (L p) id (Submodule.span ℝ (tangentConeAt ℝ (v s).base.union p.1.1))) →
          u q = v s := by
  obtain ⟨u, hu, hub, hl⟩ := hv.exists_follow_pointwise hb h0 ρ hL hLp hLρ
  refine ⟨u, hu, hub, fun p ↦ (hl p).imp fun z h ↦ h.imp fun z' h ↦ ⟨h.1, h.2.1, h.2.2.1⟩,
    fun q s hqs hfix ↦ TangMember.ext ((hub q).trans hqs) (funext fun e ↦ ?_)⟩
  by_cases he : e ∈ (b q).union
  · obtain ⟨hρ, hLe⟩ := hfix ⟨(e, q), he⟩ rfl
    obtain ⟨z, z', hz, hz', -, hzz⟩ := hl ⟨(e, q), he⟩
    rw [hρ] at hz hzz
    exact hz'.trans ((congrArg some (hzz hLe)).trans hz.symm)
  · exact (hu.label_eq_none q e (by rwa [hub q])).trans (hv.label_eq_none s e (hqs ▸ he)).symm

end TangleGeneral.Continuous
