import Canon.TangleGeneral.Generation.Proofs.OpenCurve.Reading
import Canon.TangleGeneral.Generation.Proofs.Pair.DataDeform
import Canon.TangleGeneral.Generation.Proofs.Pair.FormCentre

/-!
# The data of a family of curves with the form of a pair are unique

Two pair data with one family of curves agree: their arcs are forms of the family of one
horizontal speed, so equal inside the boxes, and the unit normals of the framing give the sign
and the directions of the turns.

## Main results

* `TangleGeneral.Generation.PairData.tangentLift_toMarked`: the unit normals.
* `TangleGeneral.Generation.PairData.agree_of_toMarked_eq`: uniqueness up to agreement.
-/

open Set Filter Metric HigherBord HigherTangle
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}

/-- Equal families of tangles have equal unit normals. -/
theorem tangentLift_congr {σ τ : TangSimplex 0 k 1 kk l} (h : σ = τ)
    {q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l} (hq : q.1 ∈ fibre σ.M q.2)
    (hq' : q.1 ∈ fibre τ.M q.2) (t : unitInterval) :
    tangentLift σ (⟨q, hq⟩, t) = tangentLift τ (⟨q, hq'⟩, t) := by
  subst h
  rfl

/-- Two nonzero vectors with one direction are positive multiples of each other. -/
theorem exists_pos_smul_of_boxVector {x y : Fin (k + 1) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ‖boxVector x‖⁻¹ • boxVector x = ‖boxVector y‖⁻¹ • boxVector y) :
    ∃ a : ℝ, 0 < a ∧ y = a • x := by
  have hne : ∀ {z : Fin (k + 1) → ℝ}, z ≠ 0 → 0 < ‖boxVector z‖ := fun hz ↦
    norm_pos_iff.2 fun e ↦ hz (funext fun i ↦ congrArg (fun w ↦ w (Sum.inr i)) e)
  refine ⟨‖boxVector y‖ * ‖boxVector x‖⁻¹, by have := hne hx; have := hne hy; positivity,
    funext fun i ↦ ?_⟩
  have e := congrArg (fun w : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ w (Sum.inr i)) h
  simp only [PiLp.smul_apply, boxVector_inr, smul_eq_mul] at e
  rw [Pi.smul_apply, smul_eq_mul, mul_assoc, e, mul_inv_cancel_left₀ (hne hy).ne']

namespace PairData

variable (D : PairData kk c l)

/-- The point of the family at a time in the boxes. -/
theorem mem_toMarked {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.boxedTimes s) :
    ((0, D.arc.path (v, s.1), s) : Total 0 (k + 1) l) ∈ D.toMarked.M :=
  (D.mem_carrier_iff _).2 ⟨hv.2, v, hv.1, rfl⟩

/-- The point of the family at a time in the boxes, as a point of a member. -/
def memberPoint {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.boxedTimes s) :
    MemberPoint D.toMarked.toTangSimplex :=
  ⟨(euclid 0 (k + 1) (0, D.arc.path (v, s.1)), s), euclid_mem_fibre (D.mem_toMarked hv)⟩

/-- **The unit normals at a time in the boxes.** -/
theorem tangentLift_toMarked {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.boxedTimes s)
    (t : unitInterval) :
    (tangentLift D.toMarked.toTangSimplex (D.memberPoint hv, t) :
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) =
      ‖boxVector (shear (D.arc.dir s v) (D.arc.rise s v) t (D.turn (v, s, t)))‖⁻¹ •
        boxVector (shear (D.arc.dir s v) (D.arc.rise s v) t (D.turn (v, s, t))) := by
  refine (D.openCurve.tangentLift_tangle D.isPlaced_openCurve (D.memberPoint hv) t).trans ?_
  have e : D.time (D.arc.path (v, s.1), s) = v := D.time_path hv.1
  change ‖boxVector (shear (D.arc.dir s (D.time (D.arc.path (v, s.1), s)))
      (D.arc.rise s (D.time (D.arc.path (v, s.1), s))) t
      (D.turn (D.time (D.arc.path (v, s.1), s), s, t)))‖⁻¹ •
    boxVector (shear (D.arc.dir s (D.time (D.arc.path (v, s.1), s)))
      (D.arc.rise s (D.time (D.arc.path (v, s.1), s))) t
      (D.turn (D.time (D.arc.path (v, s.1), s), s, t))) = _
  rw [e]

/-- The mark of the family at a time in the boxes. -/
theorem markAt_toMarked {s : ExtSimplex l} {v : ℝ} (hv : v ∈ D.boxedTimes s)
    (h : ((0, D.arc.path (v, s.1), s) : Total 0 (k + 1) l) ∈ D.toMarked.M) :
    D.toMarked.markAt h = D.mark (v, s) := by
  change D.mark (D.time (D.arc.path (v, s.1), s), s) = _
  rw [D.time_path hv.1]

/-- Equal marked families have equal marks at equal points. -/
theorem markAt_congr {σ τ : MarkedSimplex kk l} (h : σ = τ) {x y : Total 0 (k + 1) l}
    (e : x = y) (hx : x ∈ σ.M) (hy : y ∈ τ.M) : σ.markAt hx = τ.markAt hy := by
  subst h
  subst e
  rfl

/-- **Data with one family agree.** -/
theorem agree_of_toMarked_eq {D D' : PairData kk c l} (h : D.toMarked = D'.toMarked) :
    D.Agree D' := by
  have hI : D.I = D'.I := congrArg (fun σ : MarkedSimplex kk l ↦ σ.I) h
  have hA : D.arc.IsFormOf D.toMarked c := D.isFormOf_toMarked
  have hA' : D'.arc.IsFormOf D.toMarked c := h ▸ D'.isFormOf_toMarked
  have hbox : ∀ s, D.arc.boxTimes D.toMarked s = D.boxedTimes s := fun _ ↦ rfl
  have hbox' : ∀ s, D'.arc.boxTimes D.toMarked s = D'.boxedTimes s := fun s ↦ by
    rw [h]
    rfl
  -- the scale is one
  have key : ∀ s, ∀ u ∈ D'.boxedTimes s, u ∈ D.boxedTimes s ∧
      D.arc.path (u, s.1) = D'.arc.path (u, s.1) := fun s u hu ↦ by
    obtain ⟨a, ha, hscale⟩ := hA.exists_scale s hA'
    rw [hbox, hbox'] at hscale
    have h0 := D'.zero_mem_boxedTimes s
    have hd : D'.arc.dir s 0 = a • D.arc.dir s 0 := funext fun i ↦ by
      have h₁ : HasDerivAt (fun w ↦ D.arc.path (w, s.1) i.castSucc)
          (D.arc.velocity s 0 i.castSucc) (a * 0) := by
        rw [mul_zero]
        exact D.arc.hasDerivAt_path (D.arc.zero_mem s) i.castSucc
      have h₂ := (h₁.comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul a)).congr_of_eventuallyEq
        (f₁ := fun w ↦ D'.arc.path (w, s.1) i.castSucc) (eventually_of_mem
          ((D'.isOpen_boxedTimes s).mem_nhds h0) fun w hw ↦
            (congrFun (hscale w hw).2 i.castSucc).symm)
      refine ((D'.arc.hasDerivAt_path h0.1 i.castSucc).unique h₂).trans ?_
      simp [PairArc.dir, mul_comm]
    have e : a * a = 1 := by
      have e := D'.unit s
      rw [hd, smul_dotProduct, dotProduct_smul, D.unit s, smul_eq_mul, smul_eq_mul, mul_one] at e
      exact e
    obtain rfl : a = 1 := by nlinarith
    simpa using hscale u hu
  have key' : ∀ s, D.boxedTimes s = D'.boxedTimes s := fun s ↦
    Subset.antisymm (fun v hv ↦ by
      obtain ⟨a, ha, hscale⟩ := hA'.exists_scale s hA
      rw [hbox, hbox'] at hscale
      -- the point lies on the second arc, and the times are equal by injectivity of the first
      obtain ⟨h₁, h₂⟩ := hscale v hv
      obtain ⟨h₃, h₄⟩ := key s _ h₁
      exact D.arc.injOn_path s h₃.1 hv.1 (h₄.trans h₂) ▸ h₁) fun u hu ↦ (key s u hu).1
  have hpath : ∀ s, ∀ v ∈ D.boxedTimes s, D.arc.path (v, s.1) = D'.arc.path (v, s.1) :=
    fun s v hv ↦ (key s v ((key' s).subset hv)).2
  have hvel : ∀ s, ∀ v ∈ D.boxedTimes s, D.arc.velocity s v = D'.arc.velocity s v :=
    fun s v hv ↦ (eventuallyEq_of_mem ((D.isOpen_boxedTimes s).mem_nhds hv) (hpath s)).deriv_eq
  have hline : ∀ s, ∀ v ∈ D.boxedTimes s, ∀ t : unitInterval, ∃ a : ℝ, 0 < a ∧
      D'.turn (v, s, t) = a • D.turn (v, s, t) := fun s v hv t ↦ by
    have hv' : v ∈ D'.boxedTimes s := (key' s).subset hv
    have e := D'.tangentLift_toMarked hv' t
    have e₀ := D.tangentLift_toMarked hv t
    have hq₀ : (euclid 0 (k + 1) (0, D.arc.path (v, s.1))) ∈ fibre D'.toMarked.M s :=
      h ▸ euclid_mem_fibre (D.mem_toMarked hv)
    have e₁ : (tangentLift D.toMarked.toTangSimplex (D.memberPoint hv, t) :
        EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) =
        tangentLift D'.toMarked.toTangSimplex (D'.memberPoint hv', t) := by
      refine (congrArg Subtype.val (tangentLift_congr (congrArg MarkedSimplex.toTangSimplex h)
        (q := (euclid 0 (k + 1) (0, D.arc.path (v, s.1)), s)) _ hq₀ t)).trans ?_
      refine congrArg (fun p ↦ (tangentLift D'.toMarked.toTangSimplex (p, t) :
        EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))) (Subtype.ext ?_)
      exact congrArg (fun x ↦ (euclid 0 (k + 1) (0, x), s)) (hpath s v hv)
    have hx := shear_ne_zero (D.arc.dir s v) (D.arc.rise s v) t
      (D.turn_ne_zero (v, s, t) hv.1)
    have hy := shear_ne_zero (D'.arc.dir s v) (D'.arc.rise s v) t
      (D'.turn_ne_zero (v, s, t) hv'.1)
    obtain ⟨a, ha, ea⟩ := exists_pos_smul_of_boxVector hx hy (e₀.symm.trans (e₁.trans e))
    refine ⟨a, ha, ?_⟩
    have hd : D'.arc.dir s v = D.arc.dir s v := funext fun i ↦
      (congrFun (hvel s v hv) i.castSucc).symm
    have hr : D'.arc.rise s v = D.arc.rise s v := (congrFun (hvel s v hv) (Fin.last k)).symm
    rw [hd, hr, ← shear_smul] at ea
    rw [← shear_neg_shear (D.arc.dir s v) (D.arc.rise s v) t (D'.turn (v, s, t)), ea,
      shear_neg_shear]
  refine ⟨hI, ?_, key', hpath, fun s v hv ↦ ?_, hline⟩
  · let s : ExtSimplex l := ExtSimplex.vertex 0
    have h0 := D.zero_mem_boxedTimes s
    obtain ⟨a, ha, e⟩ := hline s 0 h0 0
    rw [D.turn_zero s 0 h0.1, D'.turn_zero s 0 ((key' s).subset h0).1,
      show D'.arc.dir s 0 = D.arc.dir s 0 from funext fun i ↦
        (congrFun (hvel s 0 h0) i.castSucc).symm, smul_smul] at e
    have hu : Fin.snoc (α := fun _ ↦ ℝ) (D.arc.dir s 0) 0 ≠ 0 := fun e' ↦ by
      have := D.unit s
      rw [show D.arc.dir s 0 = 0 from funext fun i ↦ by
        simpa using congrFun e' i.castSucc, dotProduct_zero] at this
      exact zero_ne_one this
    have := smul_left_injective ℝ hu e
    cases hb : D.up <;> cases hb' : D'.up <;> simp only [hb, hb', orientation, cond_true,
      cond_false] at this <;> first | rfl | linarith
  · rw [← D.markAt_toMarked hv (D.mem_toMarked hv),
      ← D'.markAt_toMarked ((key' s).subset hv) (D'.mem_toMarked ((key' s).subset hv))]
    exact markAt_congr h (by rw [hpath s v hv]) _ _

end PairData

end TangleGeneral.Generation
