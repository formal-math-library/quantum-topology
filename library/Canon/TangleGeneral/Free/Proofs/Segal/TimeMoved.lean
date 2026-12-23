import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeMember
import Canon.TangleGeneral.Free.Proofs.Segal.TimeInverse

/-!
# Members with labels moved by changes of time

A change of each time with positive rate which is onto the line moves a member with labels to a
new box: the member is pulled back along the inverse change and the paths of the labels are
rescaled by the rates, fading to one along the paths.

## Main definitions

* `TangleGeneral.Free.rateTurn F`: the rescalings of tangent vectors.
* `TangleGeneral.Free.timeMoved F J v`: the moved members.

## Main results

* `TangleGeneral.Free.isMemberChange_timeMoved`: moving is a change of members, when times in the
  new box and intervals come from the old box and intervals.
-/

open Set Filter HigherBord Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Labels (PathSpace)
open scoped unitInterval Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n l : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}

/-- The rates of a change of times at the times before it, fading to one. -/
def rateTurn (F : AmbientMove (k + n) l) (x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l)
    (_ : Plane k n) (τ : I) : TimeSpace (k + n) →L[ℝ] TimeSpace (k + n) :=
  scaleEuclid (scaleFactors (fun i ↦ deriv (fun r ↦ F.time i (r, x.2)) (inverseTime F x i)) τ)

/-- The members moved by a change of times to new intervals. -/
def timeMoved (F : AmbientMove (k + n) l) (J : IntervalGrid K l)
    (v : Canon.TopologicalSimplex l → TangMember π K) (s : Canon.TopologicalSimplex l) :
    TangMember π K :=
  changeMember (fun i j ↦ (J i).lo j s) (fun i j ↦ (J i).hi j s)
    (fun t ↦ inverseTime F (t, s)) (fun t ↦ rateTurn F (t, s)) (v s)

/-- Scaled vectors of times are the vectors of the scaled times. -/
theorem scaleEuclid_timeVector (a u : Fin (k + n) → ℝ) :
    scaleEuclid a (timeVector (k + n) u) = timeVector (k + n) fun i ↦ a i * u i := by
  ext (i | i)
  · exact i.elim0
  · rfl

/-- A change of the members inside selected intervals is the selection of the changed ones, when
the times of the new box come from the selected one. -/
theorem changeMember_regridLabels {K' K₁ K₁' : Fin (k + n) → ℕ}
    (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (lo₁ hi₁ : ∀ i, Fin (K₁ i + 1) → ℝ)
    (lo' hi' : ∀ i, Fin (K₁' i + 1) → ℝ) (G : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ)
    (L : (Fin (k + n) → ℝ) → Plane k n → I → TimeSpace (k + n) →L[ℝ] TimeSpace (k + n))
    (μ : TangMember π K)
    (hsub : Excision.timesInside lo hi ⊆ Excision.timesInside lo₁ hi₁)
    (hin : ∀ e ∈ Excision.timesInside lo hi, (e.1, G e.2) ∈ Excision.timesInside lo' hi') :
    changeMember lo hi G L (Labels.regridLabels lo' hi' μ) =
      Labels.regridLabels lo hi (changeMember lo₁ hi₁ G L μ) := by
  refine Eq.trans ?_ (regridLabels_changeMember G L μ hsub).symm
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_))
    (funext fun e ↦ ?_)
  · exact and_congr_right fun he ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hin e he⟩⟩
  · by_cases he : e ∈ Excision.timesInside lo hi
    · refine (if_pos he).trans (Eq.trans ?_ (if_pos he).symm)
      exact congrArg (Option.map _) (Labels.label_regridLabels_of_mem μ (hin e he))
    · exact (if_neg he).trans (if_neg he).symm

variable {F : AmbientMove (k + n) l} (hF : ∀ i s, Function.Surjective fun r ↦ F.time i (r, s))

include hF in
/-- The derivative of the inverse change of times divides by the rates. -/
theorem fibreDeriv_inverseTime (q : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l)
    (u : Fin (k + n) → ℝ) (i : Fin (k + n)) :
    deriv (fun r ↦ F.time i (r, q.2)) (inverseTime F q i) *
      fibreDeriv (inverseTime F) q u i = u i := by
  have hg : HasFDerivAt (fun x ↦ inverseTime F (x, q.2)) (fibreDeriv (inverseTime F) q) q.1 :=
    (((isSmoothAlongFibres_inverseTime hF).1 q trivial).differentiableAt (by simp)).hasFDerivAt
  have hT : HasFDerivAt (fun x ↦ (F.timeMap (x, q.2)).1)
      (fibreDeriv (fun q ↦ (F.timeMap q).1) (inverseTime F q, q.2)) (inverseTime F q) :=
    (((isSmoothAlongFibres_timeMap (F := F)).1 (inverseTime F q, q.2) trivial).differentiableAt
      (by simp)).hasFDerivAt
  have hid : (fun x ↦ (F.timeMap (x, q.2)).1) ∘ (fun x ↦ inverseTime F (x, q.2)) = id :=
    funext fun x ↦ funext fun i ↦ time_inverseTime hF (x, q.2) i
  have h := (hid ▸ hT.comp q.1 hg).unique (hasFDerivAt_id q.1)
  exact (congrFun (fibreDeriv_timeMap (F := F) (inverseTime F q, q.2)
    (fibreDeriv (inverseTime F) q u)) i).symm.trans (congrFun (DFunLike.congr_fun h u) i)

include hF in
/-- Where a change of times is the identity, moving only gives the new intervals. -/
theorem timeMoved_eq_regridLabels {s : Canon.TopologicalSimplex l}
    (hid : ∀ i r, F.time i (r, s) = r) (J : IntervalGrid K l)
    (v : Canon.TopologicalSimplex l → TangMember π K) :
    timeMoved F J v s =
      Labels.regridLabels (fun i j ↦ (J i).lo j s) (fun i j ↦ (J i).hi j s) (v s) := by
  have hinv : ∀ x, inverseTime F (x, s) = x := fun x ↦ funext fun i ↦
    (hid i _).symm.trans (time_inverseTime hF (x, s) i)
  have hrate : ∀ x P τ, rateTurn F (x, s) P τ = 1 := fun x P τ ↦ by
    refine ContinuousLinearMap.ext fun a ↦ ?_
    have h : ∀ i, deriv (fun r ↦ F.time i (r, s)) (inverseTime F (x, s) i) = 1 := fun i ↦ by
      simp [hid]
    rw [rateTurn, show scaleFactors _ τ = 1 from funext fun i ↦ by simp [scaleFactors, h]]
    exact scaleEuclid_one a
  refine TangMember.ext (FamilyMember.ext rfl rfl (funext fun β ↦ Set.ext fun e ↦ ?_))
    (funext fun e ↦ ?_)
  · simp only [timeMoved, changeMember, Labels.regridLabels, Excision.regridMember, hinv,
      mem_ofPred_eq, mem_inter_iff]
    exact and_comm
  · by_cases he : e ∈ Excision.timesInside (fun i j ↦ (J i).lo j s) fun i j ↦ (J i).hi j s
    · refine Eq.trans ?_ (Labels.label_regridLabels_of_mem _ he).symm
      have : turnLabel (π := π) (rateTurn F (e.2, s)) = id :=
        funext fun z ↦ turnLabel_of_fixed (hrate e.2 _)
      simp [timeMoved, changeMember, he, hinv, this]
    · refine Eq.trans ?_ (Labels.label_regridLabels_of_notMem _ he).symm
      simp [timeMoved, changeMember, he]

include hF in
/-- Over an interval of a family the tangent spaces of its members surject onto the changed later
times. -/
theorem exists_fibreDeriv_mem_span {v : Canon.TopologicalSimplex l → TangMember π K}
    (hv : IsTangFamily v) (x : (Fin (k + n) → ℝ) × Canon.TopologicalSimplex l)
    (he : ((0, inverseTime F x) : Ambient (k + n)) ∈ (v x.2).base.union) {i : Fin (k + n)}
    {j : Fin (K i + 1)} (hj : inverseTime F x i ∈ Icc ((v x.2).base.lo i j) ((v x.2).base.hi i j))
    (w : Fin (k + n) → ℝ) :
    ∃ a ∈ Submodule.span ℝ (tangentConeAt ℝ (v x.2).base.union (0, inverseTime F x)),
      ∃ u, fibreDeriv (inverseTime F) x u = a.2 ∧ ∀ m, i ≤ m → u m = w m := by
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  have hu : (v x.2).base.union = {e' | (e', x.2) ∈ G.part 0} := by
    rw [← congrFun hG x.2]
    exact subset_antisymm (iUnion_subset fun γ ↦ by rw [Subsingleton.elim γ 0]; rfl)
      (subset_iUnion (G.member x.2).part 0)
  obtain ⟨N, hN⟩ := G.isFamily 0
  obtain ⟨a, ha, haw⟩ := hN.submersive ((0, inverseTime F x), x.2) (hu ▸ he :) i j
    (by rw [← congrFun hG x.2] at hj; exact hj)
    fun m ↦ w m / deriv (fun r ↦ F.time m (r, x.2)) (inverseTime F x m)
  refine ⟨a, ?_, fun m ↦ deriv (fun r ↦ F.time m (r, x.2)) (inverseTime F x m) * a.2 m,
    funext fun m ↦ mul_left_cancel₀ (F.deriv_time_pos m _ _).ne'
      (fibreDeriv_inverseTime hF x _ m), fun m hm ↦ ?_⟩
  · rw [hu]
    exact ha
  · simp only [haw m hm, mul_div_cancel₀ _ (F.deriv_time_pos m _ _).ne']

include hF in
/-- The turns by the rates are jointly continuous. -/
theorem continuous_rateTurn :
    Continuous fun q : (((Fin (k + n) → ℝ) × Canon.TopologicalSimplex l) × Plane k n) × I ↦
      rateTurn F q.1.1 q.1.2 q.2 := by
  have hinv : Continuous (inverseTime F) :=
    continuousOn_univ.1 (isSmoothAlongFibres_inverseTime hF).continuousOn
  refine continuous_scaleEuclid.comp (continuous_pi fun i ↦ Continuous.add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul ?_)
    (continuous_subtype_val.comp continuous_snd))
  have hd : Continuous fun p : ℝ × Canon.TopologicalSimplex l ↦
      deriv (fun r ↦ F.time i (r, p.2)) p.1 := by
    have h := (continuousOn_univ.1 ((F.smooth_time i).2 1)).eval
      (continuous_const (y := (![1] : Fin 1 → ℝ)))
    simpa only [iteratedFDeriv_one_apply, fderiv_apply_one_eq_deriv, Matrix.cons_val_zero] using h
  exact hd.comp ((((continuous_apply i).comp hinv).comp (continuous_fst.comp continuous_fst)
    ).prodMk ((continuous_snd.comp continuous_fst).comp continuous_fst))

include hF in
/-- **Moving by a change of times is a change of members**, when the times in the new box and
intervals come from the old box and intervals. -/
theorem isMemberChange_timeMoved {v : Canon.TopologicalSimplex l → TangMember π K}
    (hv : IsTangFamily v) (J : IntervalGrid K l)
    (hbox : ∀ s i y, F.time i (y, s) ∈ Ioo ((J i).lo 0 s) ((J i).hi (Fin.last _) s) →
      y ∈ Ioo ((v s).base.lo i 0) ((v s).base.hi i (Fin.last _)))
    (hIcc : ∀ s i j y, y ∈ Ioo ((v s).base.lo i 0) ((v s).base.hi i (Fin.last _)) →
      F.time i (y, s) ∈ Icc ((J i).lo j s) ((J i).hi j s) →
        ∃ j', y ∈ Icc ((v s).base.lo i j') ((v s).base.hi i j')) :
    IsMemberChange v (ParamGrid.ofIntervalGrid J) (inverseTime F) (rateTurn F) := by
  have hpos : ∀ x i, 0 < deriv (fun r ↦ F.time i (r, x.2)) (inverseTime F x i) :=
    fun x i ↦ F.deriv_time_pos i _ _
  have hmaps : ∀ x ∈ (ParamGrid.ofIntervalGrid J).box, ∀ i,
      inverseTime F x i ∈ Ioo ((v x.2).base.lo i 0) ((v x.2).base.hi i (Fin.last _)) :=
    fun x hx i ↦ hbox x.2 i _ ((time_inverseTime hF x i).symm ▸ hx i)
  refine
    { smooth := isSmoothAlongFibres_inverseTime hF
      mapsTo := hmaps
      transverse := fun q _ w ↦ ⟨0,
        fun i ↦ deriv (fun r ↦ F.time i (r, q.1.2)) (inverseTime F q.1 i) * w i,
        by simp, funext fun i ↦ ?_⟩
      submersive := fun q hq i j hj w ↦ ?_
      injective := fun q _ τ a b h ↦ sub_eq_zero.1 (eq_zero_of_scaleEuclid_eq_zero
        (scaleFactors_ne_zero (hpos q.1) τ) (by rw [map_sub]; exact sub_eq_zero.2 h))
      turn_one := fun q _ ↦ ?_
      turn_zero := fun q _ u ↦ ?_
      continuousOn := ?_ }
  · rw [Pi.add_apply, Pi.zero_apply, zero_add]
    exact mul_left_cancel₀ (hpos q.1 i).ne' (fibreDeriv_inverseTime hF q.1 _ i)
  · obtain ⟨hqbox, z, hz, hzq⟩ := hq
    obtain ⟨w', -, hwv⟩ := hv.exists_label
    have he : ((0, inverseTime F q.1) : Ambient (k + n)) ∈ (v q.1.2).base.union := hv.mem_union hz
    obtain rfl : z = w' ⟨((0, inverseTime F q.1), q.1.2), he⟩ :=
      Option.some_injective _ (hz.symm.trans (hwv ⟨(_, q.1.2), he⟩).1)
    obtain ⟨j', hj'⟩ := hIcc q.1.2 i j _ (hmaps q.1 hqbox i)
      ((time_inverseTime hF q.1 i).symm ▸ hj)
    obtain ⟨a, ha, u, hua, huw⟩ := exists_fibreDeriv_mem_span hF hv q.1 he hj' w
    refine ⟨u, ?_, huw⟩
    rw [← hzq, (hwv ⟨(_, q.1.2), he⟩).2.start_apply_eq_zero]
    refine ⟨a, ha, ?_⟩
    ext (m | m)
    · exact m.elim0
    · exact (congrFun hua m).symm
  · refine ContinuousLinearMap.ext fun a ↦ ?_
    rw [rateTurn, show scaleFactors _ (1 : I) = 1 from funext fun i ↦ by simp [scaleFactors]]
    exact scaleEuclid_one a
  · have e : rateTurn F q.1 q.2 0 (timeVector (k + n) (fibreDeriv (inverseTime F) q.1 u)) =
        timeVector (k + n) u := by
      rw [rateTurn, scaleEuclid_timeVector]
      refine congrArg _ (funext fun i ↦ ?_)
      simpa [scaleFactors] using fibreDeriv_inverseTime hF q.1 u i
    refine ⟨fun h ↦ ⟨_, h, e⟩, fun ⟨a, ha, hau⟩ ↦ ?_⟩
    rwa [show timeVector (k + n) (fibreDeriv (inverseTime F) q.1 u) = a from
      sub_eq_zero.1 (eq_zero_of_scaleEuclid_eq_zero (scaleFactors_ne_zero (hpos q.1) 0)
        (by rw [map_sub]; exact sub_eq_zero.2 (e.trans hau.symm)))]
  · exact (continuous_rateTurn hF).continuousOn

end TangleGeneral.Free
