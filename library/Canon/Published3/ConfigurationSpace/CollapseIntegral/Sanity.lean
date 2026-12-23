import Canon.Lemmas.Links3.ConfigurationSpace.CollapseIntegral
import Canon.Manifold3.KKTInvariant.Sanity
import Canon.Published3.ConfigurationSpace.CollapseIntegral

/-!
# Tests for the integrals over the face of total collapse

* The integral of a graph without loops is a multiple of the Pontryagin form, so each such graph has
  exactly one anomaly coefficient.
* The integral of a disconnected graph is zero.
* The coefficient of the theta graph is a quarter.
* The anomaly series exists, is unique and begins with `θ / 48`.  Four times it is a correction with
  which the invariant of Kontsevich, Kuperberg and Thurston is one for the three-sphere.
-/

noncomputable section

namespace Published3.CollapseIntegralSanity

open CollapseLemmas Jacobi Manifold3 MeasureTheory
open Jacobi.PointClusters (slotPair_involutive mem_tailSlots_iff)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {m : ℕ}

private theorem collapseIntegral_eq {D : Diagram (Fin (m + 1)) Empty} (hD : D.HasNoLoop)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W) :
    collapseIntegral D F w = -(8 * KKT.graphCoefficient D) *
      (inner ℝ (F ![w 0, w 1]) (F ![w 2, w 3]) - inner ℝ (F ![w 0, w 2]) (F ![w 1, w 3]) +
        inner ℝ (F ![w 0, w 3]) (F ![w 1, w 2])) := by
  refine integral_sphere (form := fun x h X Z => edgeAngularForm D F x h ![X, Z])
    (frame := collapseFrame w) hD F w (fun x h X Z => ?_) fun _ _ => rfl
  refine congrArg (-globalAngularForm F _ ·) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- **Axelrod and Singer's formula.** The integral of a graph without loops is a multiple of the
Pontryagin form, and the factor depends on the graph alone. -/
theorem exists_collapseIntegral_eq {D : Diagram (Fin (m + 1)) Empty} (hD : D.HasNoLoop) :
    ∃ c : ℝ, ∀ (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W),
      collapseIntegral D F w = c * (inner ℝ (F ![w 0, w 1]) (F ![w 2, w 3]) -
        inner ℝ (F ![w 0, w 2]) (F ![w 1, w 3]) + inner ℝ (F ![w 0, w 3]) (F ![w 1, w 2])) :=
  ⟨_, collapseIntegral_eq hD⟩

private theorem vertexOf_pair (D : Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    Diagram.vertexOf (D.pair (Sum.inl h)) = Sum.inl (D.slotPair h).1 := by
  rcases e : D.pair (Sum.inl h) with q | q
  · simp [Diagram.slotPair, e, Diagram.vertexOf]
  · exact q.elim

/-- The source has no graph with an edge from a vertex to itself.  Here its integral is zero. -/
theorem collapseIntegral_of_not_hasNoLoop {D : Diagram (Fin (m + 1)) Empty} (hD : ¬ D.HasNoLoop)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W) :
    collapseIntegral D F w = 0 := by
  obtain ⟨h, hh, he⟩ : ∃ h ∈ D.tailSlots, (D.slotPair h).1 = h.1 := by
    unfold Diagram.HasNoLoop Diagram.IsLoopFree at hD
    push Not at hD
    obtain ⟨h | l, he⟩ := hD
    · replace he : (D.slotPair h).1 = h.1 := by
        rw [vertexOf_pair] at he
        exact Sum.inl_injective he
      by_cases hT : h ∈ D.tailSlots
      · exact ⟨_, hT, he⟩
      · exact ⟨_, (mem_tailSlots_iff D _).2 (by rwa [slotPair_involutive]),
          by rw [slotPair_involutive, he]⟩
    · exact l.elim
  have h0 : ∀ x (f : Fin (m + 1) × Fin 3 → W × (Fin (m + 1) → EuclideanSpace ℝ (Fin 3))),
      edgeProductValue D F x f = 0 := fun x f => by
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _
      (Finset.prod_eq_zero hh ?_))
    simp [edgeAngularForm, he, globalAngularForm, Manifold.solidAngleForm]
  simp [collapseIntegral, h0]

private theorem edgeAngularForm_apply (D : Diagram (Fin m) Empty)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (h : Fin m × Fin 3) (X Z : W × (Fin m → EuclideanSpace ℝ (Fin 3))) :
    edgeAngularForm D F x h ![X, Z] =
      KKT.flatEdgeForm KKT.anomalyConstant D.slotPair x (curvatureComponent F) h X Z := by
  rw [← neg_globalAngularForm_edge]
  refine congrArg (-globalAngularForm F _ ·) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The vertices of a disconnected graph that are not joined to the first vertex. -/
private theorem exists_part {D : Diagram (Fin (m + 1)) Empty} (hD : ¬ D.Connected) :
    ∃ C : Set (Fin (m + 1)), 0 ∉ C ∧ C.Nonempty ∧ ∀ h, (D.slotPair h).1 ∈ C ↔ h.1 ∈ C := by
  have hadj : Std.Symm D.Adj := ⟨fun a b ⟨h, ha, hb⟩ => ⟨D.pair h, hb, by simp [ha]⟩⟩
  have hsymm : ∀ {a b}, D.Linked a b → D.Linked b a := symm_of (Relation.ReflTransGen D.Adj)
  have hpair : ∀ h, D.Linked (Sum.inl h.1) (Sum.inl (D.slotPair h).1) := fun h =>
    Relation.ReflTransGen.single ⟨Sum.inl h, rfl, vertexOf_pair D h⟩
  refine ⟨{v | ¬ D.Linked (Sum.inl 0) (Sum.inl v)}, fun h => h Relation.ReflTransGen.refl, ?_,
    fun h => not_congr ⟨fun h' => h'.trans (hsymm (hpair h)), fun h' => h'.trans (hpair h)⟩⟩
  by_contra hC
  replace hC : ∀ v, D.Linked (Sum.inl 0) (Sum.inl v) := fun v =>
    not_not.1 fun hv => hC ⟨v, hv⟩
  refine hD ⟨⟨Sum.inl 0⟩, ?_⟩
  rintro (v | e) (v' | e')
  exacts [(hsymm (hC v)).trans (hC v'), e'.elim, e.elim, e.elim]

/-- **Axelrod and Singer's remark.** The integral of a disconnected graph is zero: the forms of the
edges do not see the dilation of one part alone. -/
theorem collapseIntegral_of_not_connected {D : Diagram (Fin (m + 1)) Empty} (hD : ¬ D.Connected)
    (F : W [⋀^Fin 2]→L[ℝ] EuclideanSpace ℝ (Fin 3)) (w : Fin 4 → W) :
    collapseIntegral D F w = 0 := by
  classical
  by_cases hL : D.HasNoLoop
  swap
  · exact collapseIntegral_of_not_hasNoLoop hL F w
  obtain ⟨C, h0, ⟨v₀, hv₀⟩, hC⟩ := exists_part hD
  refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
  set x := anchoredConfiguration u.1 with hx
  have hx0 : x 0 = 0 := rfl
  have hx1 : ∑ v, ‖x v‖ ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq u.1
    rw [norm_eq_of_mem_sphere u, Fintype.sum_prod_type] at h
    rw [Fin.sum_univ_succ, hx0]
    simp [hx, anchoredConfiguration, EuclideanSpace.real_norm_sq_eq, ← h]
  have hne : ∀ v, v ≠ 0 → x v ≠ 0 := fun v hv h => hv (hu (h.trans hx0.symm))
  set s := ∑ v, if v ∈ C then ‖x v‖ ^ 2 else 0 with hs
  have hs0 : s ≠ 0 := (Finset.sum_pos' (fun v _ => by split_ifs <;> positivity)
    ⟨v₀, Finset.mem_univ _, by
      rw [if_pos hv₀]
      exact pow_pos (norm_pos_iff.2 (hne _ fun h => h0 (h ▸ hv₀))) 2⟩).ne'
  -- the dilation of the part `C`, less a dilation of the whole that keeps the norm
  let χ : Fin (m + 1) → ℝ := fun v => (if v ∈ C then 1 else 0) - s
  have hsum : ∑ a : Fin (m + 1) × Fin 3, (χ a.1 * x a.1 a.2) • collapseFrame w x a =
      (0, fun v => χ v • x v) := by
    have h1 : ∀ v, ∑ i, (χ v * x v i) • collapseFrame w x (v, i) =
        ((χ v * ‖x v‖ ^ 2) • w 3, Pi.single v (χ v • x v)) := by
      intro v
      by_cases hv : v = 0
      · subst hv
        simp [hx0]
        rfl
      · refine Prod.ext ?_ (funext fun v' => ?_)
        · rw [Prod.fst_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_smul]
          simp [collapseFrame, hv, smul_smul, pow_two, mul_assoc]
        · rw [Prod.snd_sum, Finset.sum_apply]
          by_cases hv' : v' = v
          · subst hv'
            ext j
            fin_cases j <;> simp [collapseFrame, hv, Fin.sum_univ_three]
          · simp [collapseFrame, hv, hv']
    rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun v _ => h1 v]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, ← Finset.sum_smul]
      simp [χ, sub_mul, ← Finset.mul_sum, hx1, ← hs]
    · rw [Prod.snd_sum]
      exact Finset.univ_sum_single _
  have hkill : ∀ h (Z : W × (Fin (m + 1) → EuclideanSpace ℝ (Fin 3))),
      let β := KKT.flatEdgeForm KKT.anomalyConstant D.slotPair x (curvatureComponent F) h
      β (0, fun v => χ v • x v) Z = 0 ∧ β Z (0, fun v => χ v • x v) = 0 := by
    intro h Z β
    have e : KKT.edgeDifference D.slotPair h (fun v => χ v • x v) =
        χ h.1 • KKT.edgeDifference D.slotPair h x := by
      have e' : χ (D.slotPair h).1 = χ h.1 := by simp only [χ, hC]
      simp [KKT.edgeDifference, e', smul_sub]
    have h1 := KKT.solidBilinear_radial (KKT.edgeDifference D.slotPair h x)
      (KKT.edgeDifference D.slotPair h Z.2)
    simp only [β, KKT.flatEdgeForm_apply, ← KKT.solidBilinear_apply]
    simp [e, h1.1, h1.2]
  refine mul_eq_zero_of_right _ ?_
  simp only [edgeAngularForm_apply]
  rw [← KKT.edgeForm_apply (slotPair_involutive D) (mem_tailSlots_iff D)]
  obtain ⟨i, hi⟩ : ∃ i, x (D.slotPair (0, 0)).1 i ≠ 0 := by
    by_contra! h
    exact hne _ (fun h' => hL (Sum.inl (0, 0))
      ((vertexOf_pair D _).trans (congrArg Sum.inl h'))) (WithLp.ofLp_injective 2 (funext h))
  refine KKT.edgeForm_eq_zero_of_comb _ _ _ _ (fun a => χ a.1 * x a.1 a.2)
    (a := ((D.slotPair (0, 0)).1, i)) (mul_ne_zero ?_ hi) (fun h _ Z => ?_) fun h _ Z => ?_
  · simpa [χ, hC, h0] using hs0
  · rw [hsum]
    exact (hkill h Z).1
  · rw [hsum]
    exact (hkill h Z).2

private theorem isAnomalyCoefficient_graphCoefficient {D : Diagram (Fin (m + 1)) Empty}
    (hD : D.HasNoLoop) :
    IsAnomalyCoefficient D (-(16 * Real.pi ^ 2) * KKT.graphCoefficient D) := by
  intro F e
  rw [collapseIntegral_eq hD]
  have h := Real.pi_ne_zero
  field_simp
  ring

/-- A graph has at most one anomaly coefficient. -/
theorem isAnomalyCoefficient_unique {D : Diagram (Fin (m + 1)) Empty} {r s : ℝ}
    (hr : IsAnomalyCoefficient D r) (hs : IsAnomalyCoefficient D s) : r = s := by
  have h := (hr testCurvature).symm.trans (hs testCurvature)
  simpa [testCurvature_apply, Real.pi_ne_zero] using h

/-- Every graph without loops has exactly one anomaly coefficient. -/
theorem existsUnique_isAnomalyCoefficient {D : Diagram (Fin (m + 1)) Empty} (hD : D.HasNoLoop) :
    ∃! r, IsAnomalyCoefficient D r :=
  ⟨_, isAnomalyCoefficient_graphCoefficient hD, fun _ h =>
    isAnomalyCoefficient_unique h (isAnomalyCoefficient_graphCoefficient hD)⟩

/-- **Kuperberg and Thurston's value.** The coefficient of the theta graph is a quarter: if the
Pontryagin number is four, then the integral is one. -/
theorem isAnomalyCoefficient_theta : IsAnomalyCoefficient Diagram.theta (1 / 4) := by
  have h := isAnomalyCoefficient_graphCoefficient hasNoLoop_theta
  rw [graphCoefficient_theta] at h
  convert h using 1
  have h := Real.pi_ne_zero
  field_simp
  norm_num

/-- Value: the integral of the theta graph for the test curvature. -/
theorem collapseIntegral_theta : collapseIntegral Diagram.theta testCurvature
    (fun i => EuclideanSpace.single i 1) = 1 / (8 * Real.pi ^ 2) := by
  rw [isAnomalyCoefficient_theta testCurvature]
  simp [testCurvature_apply]
  ring

/-- Non-example: zero is no coefficient of the theta graph. -/
theorem not_isAnomalyCoefficient_theta_zero : ¬ IsAnomalyCoefficient Diagram.theta 0 := fun h => by
  simpa using isAnomalyCoefficient_unique h isAnomalyCoefficient_theta

private theorem isAnomalySeries_anomalySeries :
    IsAnomalySeries ((-(16 * Real.pi ^ 2)) • KKT.anomalySeries) := by
  refine ⟨by rw [map_smul, KKT.component_zero_anomalySeries, smul_zero], fun d =>
    ⟨fun D => -(16 * Real.pi ^ 2) * KKT.graphCoefficient D, fun D _ hD =>
      isAnomalyCoefficient_graphCoefficient hD, ?_⟩⟩
  rw [map_smul, KKT.component_anomalySeries, KKT.gradedPart, smul_comm]
  congr 1
  rw [Finset.smul_sum, ← finsum_mem_coe_finset]
  refine finsum_mem_congr (Set.ext fun D => ?_) fun D _ => smul_smul _ _ _
  rw [Finset.mem_coe, KKT.mem_connectedGraphs, and_comm]
  rfl

/-- The conditions determine the series. -/
theorem existsUnique_isAnomalySeries : ∃! A, IsAnomalySeries A := by
  refine ⟨_, isAnomalySeries_anomalySeries, fun A hA => GradedCompletion.ext fun d => ?_⟩
  cases d with
  | zero => rw [hA.1, isAnomalySeries_anomalySeries.1]
  | succ d =>
    obtain ⟨r, hr, h⟩ := hA.2 d
    obtain ⟨s, hs, h'⟩ := isAnomalySeries_anomalySeries.2 d
    rw [h, h']
    congr 1
    exact finsum_mem_congr rfl fun D hD => by
      rw [isAnomalyCoefficient_unique (hr D hD.1 hD.2) (hs D hD.1 hD.2)]

/-- The term of degree one is the theta graph divided by `48 = 4 · 12`, its coefficient divided by
its number of automorphisms. -/
theorem component_one {A : Space.Completed ℝ} (hA : IsAnomalySeries A) :
    GradedCompletion.component (Space.degreePart ℝ) 1 A = (1 / 48 : ℝ) • Diagram.theta.cls ℝ := by
  obtain rfl := existsUnique_isAnomalySeries.unique hA isAnomalySeries_anomalySeries
  have h := ConfigurationSeriesSanity.component_one_framingAnomaly
  rw [KKT.framingAnomaly, show -(64 * Real.pi ^ 2) = 4 * (-(16 * Real.pi ^ 2)) by ring,
    ← smul_smul, map_smul] at h
  rw [← inv_smul_smul₀ (four_ne_zero (α := ℝ)) (GradedCompletion.component _ 1 _), h, smul_smul]
  norm_num

/-- Non-example: the series zero. -/
theorem not_isAnomalySeries_zero : ¬ IsAnomalySeries 0 := fun h => by
  have h1 := component_one h
  rw [map_zero] at h1
  exact smul_ne_zero (by norm_num) (cls_theta_ne_zero ℝ) h1.symm

/-- **Kuperberg and Thurston's correction.** Four times the series is a correction, for framings
with Pontryagin number four, with which the invariant of the three-sphere is one. -/
theorem isKKTValue_threeSphere {A : Space.Completed ℝ} (hA : IsAnomalySeries A) :
    IsKKTValue ((4 : ℝ) • A) KKTInvariantWitnesses.threeSphere 1 := by
  obtain rfl := existsUnique_isAnomalySeries.unique hA isAnomalySeries_anomalySeries
  have h := KKTInvariantSanity.isKKTValue_threeSphere
  rwa [KKT.framingAnomaly, show -(64 * Real.pi ^ 2) = 4 * (-(16 * Real.pi ^ 2)) by ring,
    ← smul_smul] at h

end Published3.CollapseIntegralSanity

end
