import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeSet
import Canon.TangleGeneral.Free.Proofs.Adjoints.UpperTurn

/-!
# Changes of the upper times of labelled members

A change of the times that keeps those before the `m`-th and moves the others among themselves
pulls members back as soon as, at each label met, the tangent plane surjects onto the moved times
or the change is nearby a translation.  The vectors are turned by `upperTurn`, which does nothing
at translations, so the turns stay continuous.  Along an interval of such changes that starts at
the identity, a member stays in its component.

## Main definitions and results

* `TangleGeneral.Free.IsUpperChange`: changes of the times from the `m`-th on of this kind.
* `TangleGeneral.Free.IsUpperChange.isMemberChange`: they pull families back.
* `TangleGeneral.Free.exists_isMember_changed`: changing a member keeps its component.
-/

open CategoryTheory Simplicial Opposite Set Filter HigherBord Canon.Bordism
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace labelModel)
open scoped unitInterval Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]

/-- A change of the times from the `m`-th on along which a family of labelled members pulls back:
it keeps the times before and moves the others through these alone, and at each label met the
tangent plane surjects onto the later times or the change is nearby a translation. -/
structure IsUpperChange (v : P → TangMember π K) (J : ParamGrid K' P)
    (F : (Fin (k + n) → ℝ) × P → Fin (k + n) → ℝ) (m : Fin (k + n)) : Prop where
  /-- It is smooth in the times, continuously in the parameter. -/
  smooth : IsSmoothAlongFibres F univ
  /-- It carries the new boxes into the old ones. -/
  mapsTo : ∀ x ∈ J.box, ∀ i, F x i ∈ Ioo ((v x.2).base.lo i 0)
    ((v x.2).base.hi i (Fin.last _))
  /-- The times before the `m`-th are kept. -/
  apply_of_lt : ∀ x, ∀ i < m, F x i = x.1 i
  /-- The times from the `m`-th on are moved through these alone. -/
  congr : ∀ x y, x.2 = y.2 → (∀ i, m ≤ i → x.1 i = y.1 i) → ∀ i, m ≤ i → F x i = F y i
  /-- The tangent planes surject onto the moved times or the change is nearby a translation. -/
  surjects_or_translation : ∀ q ∈ changeStarts v J F, Surjects m q.2 ∨
    ∀ᶠ x in 𝓝 q.1, fibreDeriv F x = ContinuousLinearMap.id ℝ _
  /-- Over the new intervals the tangent planes surject onto the later times. -/
  submersive : ∀ q ∈ changeStarts v J F, ∀ i j,
    q.1.1 i ∈ Icc (J.lo i j q.1.2) (J.hi i j q.1.2) → Surjects i q.2

namespace IsUpperChange

variable {v : P → TangMember π K} {J : ParamGrid K' P}
  {F : (Fin (k + n) → ℝ) × P → Fin (k + n) → ℝ} {m : Fin (k + n)}

/-- The derivative keeps the times before the `m`-th. -/
theorem fibreDeriv_of_lt (h : IsUpperChange v J F m) (x : (Fin (k + n) → ℝ) × P)
    (u : Fin (k + n) → ℝ) {i : Fin (k + n)} (hi : i < m) : fibreDeriv F x u i = u i := by
  have h₁ := hasFDerivAt_pi'.1 (h.smooth.hasFDerivAt (mem_univ x)) i
  have h₂ := (hasFDerivAt_apply (𝕜 := ℝ) i x.1).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ h.apply_of_lt (t, x.2) i hi)
  exact DFunLike.congr_fun (h₁.unique h₂) u

/-- The moved times of the derivative only see the moved times. -/
theorem fibreDeriv_eq_zero (h : IsUpperChange v J F m) (x : (Fin (k + n) → ℝ) × P)
    (u : Fin (k + n) → ℝ) (hu : ∀ i, m ≤ i → u i = 0) (i : Fin (k + n)) (hi : m ≤ i) :
    fibreDeriv F x u i = 0 := by
  have hd : DifferentiableAt ℝ (fun t ↦ F (t, x.2)) x.1 :=
    (h.smooth.hasFDerivAt (mem_univ x)).differentiableAt
  have hl : HasLineDerivAt ℝ (fun t ↦ F (t, x.2) i) (fibreDeriv F x u i) x.1 u :=
    (hasFDerivAt_pi'.1 hd.hasFDerivAt i).hasLineDerivAt u
  refine hl.unique ?_
  have hc : (fun r : ℝ ↦ F (x.1 + r • u, x.2) i) = fun _ ↦ F x i := funext fun r ↦
    h.congr (x.1 + r • u, x.2) x rfl (fun j hj ↦ by simp [hu j hj]) i hi
  show HasDerivAt (fun r : ℝ ↦ F (x.1 + r • u, x.2) i) 0 0
  rw [hc]
  exact hasDerivAt_const 0 _

/-- The derivative is of the kind that `upperTurn` takes. -/
theorem isUpperLinear (h : IsUpperChange v J F m) (x : (Fin (k + n) → ℝ) × P) :
    IsUpperLinear m (fibreDeriv F x) :=
  ⟨fun u _ hi ↦ h.fibreDeriv_of_lt x u hi, h.fibreDeriv_eq_zero x⟩

/-- A vector of times can be changed before the `m`-th so that the derivative takes it to any
vector with the same moved times. -/
theorem fibreDeriv_ite (h : IsUpperChange v J F m) (x : (Fin (k + n) → ℝ) × P)
    (a w : Fin (k + n) → ℝ) (ha : ∀ i, m ≤ i → a i = fibreDeriv F x w i) :
    fibreDeriv F x (fun i ↦ if m ≤ i then w i else a i) = a := by
  funext i
  by_cases hi : m ≤ i
  · have := h.fibreDeriv_eq_zero x ((fun i ↦ if m ≤ i then w i else a i) - w)
      (fun j hj ↦ by simp [hj]) i hi
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at this
    rw [this, ha i hi]
  · rw [h.fibreDeriv_of_lt x _ (not_le.1 hi), if_neg hi]

/-- A change of the upper times is a change of times along which the family pulls back. -/
theorem isMemberChange (h : IsUpperChange v J F m) :
    IsMemberChange v J F fun x P τ ↦ upperTurn m (fibreDeriv F x) P τ where
  smooth := h.smooth
  mapsTo := h.mapsTo
  transverse q hq w := by
    rcases h.surjects_or_translation q hq with hs | ht
    · obtain ⟨a, ha, haw⟩ := hs w
      refine ⟨a, fun i ↦ if m ≤ i then 0 else w i - a i, ha, funext fun i ↦ ?_⟩
      by_cases hi : m ≤ i
      · rw [Pi.add_apply, h.fibreDeriv_eq_zero q.1 _ (fun j hj ↦ by simp [hj]) i hi, add_zero,
          haw i hi]
      · rw [Pi.add_apply, h.fibreDeriv_of_lt q.1 _ (not_le.1 hi), if_neg hi]
        ring
    · exact ⟨0, w, by simp, by simp [ht.self_of_nhds]⟩
  submersive q hq i j hij w := by
    rcases h.surjects_or_translation q hq with hs | ht
    · set b : Fin (k + n) → ℝ := fun l ↦ if m ≤ l then fibreDeriv F q.1 w l else w l with hb
      obtain ⟨a, ha, hm, hi⟩ : ∃ a, q.2.1 (timeVector (k + n) a) = 0 ∧
          (∀ l, m ≤ l → a l = b l) ∧ ∀ l, i ≤ l → a l = b l := by
        rcases le_total i m with hle | hle
        · obtain ⟨a, ha, hab⟩ := h.submersive q hq i j hij b
          exact ⟨a, ha, fun l hl ↦ hab l (hle.trans hl), hab⟩
        · obtain ⟨a, ha, hab⟩ := hs b
          exact ⟨a, ha, hab, fun l hl ↦ hab l (hle.trans hl)⟩
      refine ⟨fun l ↦ if m ≤ l then w l else a l, ?_, fun l hl ↦ ?_⟩
      · rw [h.fibreDeriv_ite q.1 a w fun l hl ↦ by simp [hm l hl, hb, hl]]
        exact ha
      · by_cases hl' : m ≤ l
        · simp [hl']
        · simp [hl', hi l hl, hb]
    · obtain ⟨a, ha, haw⟩ := h.submersive q hq i j hij w
      exact ⟨a, by simpa [ht.self_of_nhds] using ha, haw⟩
  injective q _ τ := injective_upperTurn (h.isUpperLinear q.1) q.2 τ
  turn_one q _ := upperTurn_one _ q.2
  turn_zero q hq u := by
    rcases h.surjects_or_translation q hq with hs | ht
    · exact upperTurn_zero_iff (h.isUpperLinear q.1) hs u
    · simp [ht.self_of_nhds, upperTurn_id]
  continuousOn := by
    have hD : Continuous fun x ↦ fibreDeriv F x :=
      continuousOn_univ.1 (h.smooth.fibreDeriv isOpen_univ).continuousOn
    have hg : Continuous fun q : (((Fin (k + n) → ℝ) × P) × Plane k n) × I ↦
        (fibreDeriv F q.1.1, q.1.2, q.2) :=
      (hD.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    intro q hq
    rcases h.surjects_or_translation q.1 hq.1 with hs | ht
    · exact (ContinuousAt.comp (x := q) (continuousAt_upperTurn hs (fibreDeriv F q.1.1) q.2)
        hg.continuousAt).continuousWithinAt
    · refine ContinuousAt.continuousWithinAt (continuousAt_const
        (y := ContinuousLinearMap.id ℝ (TimeSpace (k + n))) |>.congr ?_)
      filter_upwards [(continuous_fst.comp continuous_fst).continuousAt.eventually ht] with p hp
      rw [show fibreDeriv F p.1.1 = _ from hp, upperTurn_id]

end IsUpperChange

/-- A member changed along an interval of changes of the upper times, which starts at the
identity and keeps the intervals, stays in its component. -/
theorem exists_isMember_changed {μ : TangMember π K} (hμ : IsMember μ) (J : ParamGrid K I)
    (hlo : ∀ i j s, J.lo i j s = μ.base.lo i j) (hhi : ∀ i j s, J.hi i j s = μ.base.hi i j)
    {F : (Fin (k + n) → ℝ) × I → Fin (k + n) → ℝ} {m : Fin (k + n)}
    (h : IsUpperChange (fun _ : I ↦ μ) J F m) (h0 : ∀ t, F (t, 0) = t) :
    ∃ τ, ∃ hτ : IsMember τ, SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧
      τ.base.lo = μ.base.lo ∧ τ.base.hi = μ.base.hi ∧ ∀ e, e ∈ τ.base.union ↔
        e ∈ timesInside μ.base.lo μ.base.hi ∧ (e.1, F (e.2, 1)) ∈ μ.base.union := by
  set w : I → TangMember π K := fun s ↦ changeMember (J.lo · · s) (J.hi · · s)
    (fun t ↦ F (t, s)) (fun t P τ ↦ upperTurn m (fibreDeriv F (t, s)) P τ) μ with hw
  have hv : IsTangFamily fun _ : I ↦ μ := hμ.comp ⟨fun _ ↦ Classical.arbitrary _, continuous_const⟩
  have hfam : IsTangFamily w := isTangFamily_changeMember hv h.isMemberChange
  have hJ : ∀ s, (fun i j ↦ J.lo i j s) = μ.base.lo ∧ (fun i j ↦ J.hi i j s) = μ.base.hi :=
    fun s ↦ ⟨funext₂ fun i j ↦ hlo i j s, funext₂ fun i j ↦ hhi i j s⟩
  have hw0 : w 0 = μ := by
    have hd : ∀ t, fibreDeriv F (t, 0) = ContinuousLinearMap.id ℝ _ := fun t ↦ by
      rw [fibreDeriv, show (fun e ↦ F (e, (t, (0 : I)).2)) = id from funext h0]
      exact fderiv_id
    refine Eq.trans ?_ ((labelModel π).regrid_self hμ (Classical.arbitrary _))
    refine TangMember.ext (FamilyMember.ext (hJ 0).1 (hJ 0).2 (funext fun β ↦ Set.ext fun e ↦ ?_))
      (funext fun e ↦ ?_)
    · show e ∈ timesInside (J.lo · · 0) (J.hi · · 0) ∧ (e.1, F (e.2, 0)) ∈ μ.base.part β ↔ _
      rw [(hJ 0).1, (hJ 0).2, h0]
      exact and_comm
    · by_cases he : e ∈ timesInside μ.base.lo μ.base.hi
      · refine Eq.trans ?_ (Labels.label_regridLabels_of_mem μ he).symm
        simp only [hw, changeMember]
        rw [if_pos (by rwa [(hJ 0).1, (hJ 0).2]), h0]
        cases μ.label (e.1, e.2) with
        | none => rfl
        | some z => exact congrArg some (turnLabel_of_fixed fun τ ↦ by rw [hd, upperTurn_id]; rfl)
      · refine Eq.trans ?_ (Labels.label_regridLabels_of_notMem μ he).symm
        simp only [hw, changeMember]
        rw [if_neg (by rwa [(hJ 0).1, (hJ 0).2])]
  have hmem : ∀ s, IsMember (w s) := fun s ↦ hfam.comp ⟨fun _ ↦ s, continuous_const⟩
  refine ⟨w 1, hmem 1, ?_, (hJ 1).1, (hJ 1).2, fun e ↦ ?_⟩
  · rw [← π₀_mk_vertex_eq hfam (hmem 0) (hmem 1)]
    exact congrArg SSet.π₀.mk (Subtype.ext (funext fun _ ↦ hw0))
  · rw [← (hJ 1).1, ← (hJ 1).2]
    exact mem_union_changeMember

end TangleGeneral.Free
