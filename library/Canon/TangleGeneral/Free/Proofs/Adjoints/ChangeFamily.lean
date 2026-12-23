import Canon.TangleGeneral.Free.Proofs.Adjoints.TurnLabel

/-!
# Families of labelled members pulled back along changes of the times

A change of the times which is transverse to a family of labelled members and turns their tangent
spaces pulls the family back to one.

## Main results

* `TangleGeneral.Free.isTangFamily_changeMember_of_set`: the labels of a changed family follow
  as soon as its points form a family with the pulled back tangent spaces.
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (PathSpace labelModel)
open CobordismLow (totalSet)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]
  {v : P → TangMember π K} {J : ParamGrid K' P} {F : (Fin (k + n) → ℝ) × P → Fin (k + n) → ℝ}
  {L : (Fin (k + n) → ℝ) × P → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n)}

/-- The vector of the times of a point only sees its times. -/
theorem toEuclid_eq_timeVector {d : ℕ} (a : Ambient d) : toEuclid d a = timeVector d a.2 := by
  ext (i | i)
  · exact i.elim0
  · rfl

/-- A vector is killed by the start of an admissible path when it is the times of a tangent
vector. -/
theorem apply_timeVector_eq_zero_iff {W : Submodule ℝ (Ambient (k + n))} {γ : PlanePath k n}
    (h : IsPlanePath W γ) {u : Fin (k + n) → ℝ} :
    (γ 0).1 (timeVector (k + n) u) = 0 ↔ ∃ a ∈ W, a.2 = u := by
  rw [h.start_apply_eq_zero]
  refine ⟨fun ⟨a, ha, e⟩ ↦ ⟨a, ha, funext fun i ↦ ?_⟩, fun ⟨a, ha, e⟩ ↦
    ⟨a, ha, e ▸ toEuclid_eq_timeVector a⟩⟩
  exact congrArg (fun v : TimeSpace (k + n) ↦ v (Sum.inr i)) e

/-- A family of labelled members changed along the times is a family as soon as its points form
one with the pulled back tangent spaces. -/
theorem isTangFamily_changeMember_of_set (hv : IsTangFamily v) (h : IsMemberChange v J F L)
    (hset : IsMemberFamily n fun s ↦ (changeMember (J.lo · · s) (J.hi · · s)
      (fun t ↦ F (t, s)) (fun t ↦ L (t, s)) (v s)).base)
    (htan : ∀ s e, e ∈ timesInside (J.lo · · s) (J.hi · · s) →
      (e.1, F (e.2, s)) ∈ (v s).base.union → ∀ a : Ambient (k + n),
      a ∈ Submodule.span ℝ (tangentConeAt ℝ (changeMember (J.lo · · s) (J.hi · · s)
        (fun t ↦ F (t, s)) (fun t ↦ L (t, s)) (v s)).base.union e) ↔
      ((a.1, fibreDeriv F (e.2, s) a.2) : Ambient (k + n)) ∈
        Submodule.span ℝ (tangentConeAt ℝ (v s).base.union (e.1, F (e.2, s)))) :
    IsTangFamily fun s ↦ changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
      (fun t ↦ L (t, s)) (v s) := by
  obtain ⟨w, hw, hwv⟩ := hv.exists_label
  set v' := fun s ↦ changeMember (J.lo · · s) (J.hi · · s) (fun t ↦ F (t, s))
    (fun t ↦ L (t, s)) (v s)
  have hold : ∀ p : totalSet (fun s ↦ (v' s).base),
      (p.1.1.1, F (p.1.1.2, p.1.2)) ∈ (v p.1.2).base.union :=
    fun p ↦ (mem_union_changeMember.1 p.2).2
  let old : totalSet (fun s ↦ (v' s).base) → totalSet (fun s ↦ (v s).base) := fun p ↦
    ⟨((p.1.1.1, F (p.1.1.2, p.1.2)), p.1.2), hold p⟩
  have hFc : Continuous F := continuousOn_univ.1 h.smooth.continuousOn
  have hcold : Continuous old := by
    refine (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hFc.comp ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have hq : ∀ p : totalSet (fun s ↦ (v' s).base),
      ((p.1.1.2, p.1.2), (w (old p)).1.2 0) ∈ changeStarts v J F := fun p ↦ by
    refine ⟨(mem_union_changeMember.1 p.2).1, w (old p), ?_, rfl⟩
    have he : (0, F (p.1.1.2, p.1.2)) = (old p).1.1 :=
      Prod.ext (hv.fst_eq_zero _ _ (hold p)).symm rfl
    rw [he]
    exact (hwv (old p)).1
  have hstart : Continuous fun p : totalSet (fun s ↦ (v' s).base) ↦
      (((p.1.1.2, p.1.2), (w (old p)).1.2 0) : ((Fin (k + n) → ℝ) × P) × Plane k n) :=
    (((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val))).prodMk
      ((continuous_eval_const (0 : I)).comp
        (continuous_snd.comp (continuous_subtype_val.comp (hw.comp hcold))))
  have hL : Continuous fun q : totalSet (fun s ↦ (v' s).base) × I ↦
      L (q.1.1.1.2, q.1.1.2) ((w (old q.1)).1.2 0) q.2 :=
    h.continuousOn.comp_continuous ((hstart.comp continuous_fst).prodMk continuous_snd)
      fun q ↦ ⟨hq q.1, trivial⟩
  refine ⟨hset, fun s e he ↦ hv.fst_eq_zero s (e.1, F (e.2, s)) (mem_union_changeMember.1 he).2,
    fun s e he ↦ ?_, ⟨fun p ↦ turnLabel (L (p.1.1.2, p.1.2)) (w (old p)),
      continuous_turnLabel (L := fun p : totalSet (fun s ↦ (v' s).base) ↦ L (p.1.1.2, p.1.2))
        (hw.comp hcold) hL (fun p ↦ h.injective _ (hq p)) fun p ↦ h.turn_one _ (hq p),
      fun p ↦ ⟨?_, ?_⟩⟩⟩
  · by_cases hb : e ∈ timesInside (J.lo · · s) (J.hi · · s)
    · have hno : (e.1, F (e.2, s)) ∉ (v s).base.union := fun hm ↦
        he (mem_union_changeMember.2 ⟨hb, hm⟩)
      classical
      refine (if_pos hb).trans ?_
      rw [hv.label_eq_none s _ hno]
      rfl
    · classical
      exact if_neg hb
  · have hb := (mem_union_changeMember.1 p.2).1
    change (changeMember _ _ _ _ _).label _ = _
    simp only [changeMember, hb, if_true]
    rw [(hwv (old p)).1]
    rfl
  · obtain ⟨hb, hm⟩ := mem_union_changeMember.1 p.2
    have hadm := (hwv (old p)).2
    refine isPlanePath_turnLabel hadm (hL.comp (Continuous.prodMk_right p))
      (h.injective _ (hq p)) (h.turn_one _ (hq p)) (Submodule.ext fun x ↦ ?_)
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h0 : ((w (old p)).1.2 0).1
          (timeVector (k + n) (fibreDeriv F (p.1.1.2, p.1.2) a.2)) = 0 :=
        (apply_timeVector_eq_zero_iff hadm).2 ⟨_, (htan _ _ hb hm a).1 ha, rfl⟩
      obtain ⟨y, hy, e⟩ := (h.turn_zero _ (hq p) a.2).1 h0
      exact ⟨y, hadm.start_apply_eq_zero.1 hy, e.trans (toEuclid_eq_timeVector a).symm⟩
    · rintro ⟨y, hy, rfl⟩
      set u : Fin (k + n) → ℝ :=
        fun i ↦ L (p.1.1.2, p.1.2) ((w (old p)).1.2 0) 0 y (Sum.inr i)
      have hu : timeVector (k + n) u = L (p.1.1.2, p.1.2) ((w (old p)).1.2 0) 0 y := by
        ext (i | i)
        · exact i.elim0
        · rfl
      have h0 := (h.turn_zero _ (hq p) u).2 ⟨y, hadm.start_apply_eq_zero.2 hy, hu.symm⟩
      obtain ⟨a, ha, he⟩ := (apply_timeVector_eq_zero_iff hadm).1 h0
      refine ⟨(a.1, u), (htan _ _ hb hm (a.1, u)).2 ?_, (toEuclid_eq_timeVector _).trans hu⟩
      rwa [show ((a.1, fibreDeriv F (p.1.1.2, p.1.2) u) : Ambient (k + n)) = a from
        Prod.ext rfl he.symm]

end TangleGeneral.Free
