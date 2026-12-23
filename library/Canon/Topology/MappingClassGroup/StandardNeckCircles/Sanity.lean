import Canon.Topology.MappingClassGroup.StandardNeckCircles

/-!
# Tests for the neck circles and end discs

* The inner and the last circle run clockwise about `(1, 1)`, the zeroth anticlockwise about
  `(-1, 1)`; an inner circle lies in both tori of its neck; every point of a core is at distance
  `1/2` from the gluing point and positive height moves to the side of larger x.
* The discs are centred at the two ends and end on the outer circles run backwards.
* For the sphere the only circle is the equator.
-/

noncomputable section

namespace StandardNeckCirclesSanity

open Set Real StandardSurface Manifold

section

/-- A point of `S¹` from its two coordinates. -/
def mkPt (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[a, b], by simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two] using h⟩

/-- The torus before circle `j`, counted from `0`. -/
def prevTorus {g : ℕ} (j : Fin (g + 2)) : Fin (g + 1) := ⟨j.val - 1, by omega⟩

/-- A core point from its angles. -/
theorem eq_mk {g : ℕ} {j : Fin (g + 2)} (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {q : Circle × Circle}
    (e : (Circle.exp (neckAngles (g + 1) j x 0).1, Circle.exp (neckAngles (g + 1) j x 0).2) = q) :
    ∃ h, (neckCircle (g + 1) j).toFun (x, ⟨0, by simp⟩) =
      (Quot.mk _ ⟨((prevTorus j : Fin (g + 1)), q), h⟩ : ChainSpace (g + 1)) := by
  subst e
  exact ⟨neckAngles_mem (g + 1) j (by simp) 0, rfl⟩

/-- Circle `j ≥ 1` starts at angles `(1/2, 0)` of torus `j - 1`, counted from `0`, and after a
quarter turn is at `(0, -1/2)`: it runs clockwise. -/
theorem neckCircle_clockwise (g : ℕ) (j : Fin (g + 2)) (hj : j.val ≠ 0) :
    (∃ h, (neckCircle (g + 1) j).toFun (mkPt 1 0 (by norm_num), ⟨0, by simp⟩) =
      (Quot.mk _ ⟨((prevTorus j : Fin (g + 1)), (Circle.exp (1 / 2), 1)), h⟩ :
        ChainSpace (g + 1))) ∧
    (∃ h, (neckCircle (g + 1) j).toFun (mkPt 0 1 (by norm_num), ⟨0, by simp⟩) =
      (Quot.mk _ ⟨((prevTorus j : Fin (g + 1)), ((1 : Circle), Circle.exp (-(1 / 2)))), h⟩ :
        ChainSpace (g + 1))) := by
  have hn : ¬(0 < g + 1 ∧ j.val = 0) := fun h => hj h.2
  refine ⟨eq_mk (j := j) (mkPt 1 0 (by norm_num)) ?_, eq_mk (j := j) (mkPt 0 1 (by norm_num)) ?_⟩ <;>
    · rw [neckAngles, if_neg hn]
      simp [mkPt]

/-- Circle `0` of a positive genus is, a quarter turn after its start, at angles `(π, 1/2)` of the
first torus: it runs anticlockwise about `(-1, 1)`. -/
theorem neckCircle_zero_anticlockwise (g : ℕ) :
    ∃ h, (neckCircle (g + 1) 0).toFun (mkPt 0 1 (by norm_num), ⟨0, by simp⟩) =
      (Quot.mk _ ⟨(((0 : Fin (g + 1))), (Circle.exp π, Circle.exp (1 / 2))), h⟩ :
        ChainSpace (g + 1)) := by
  refine eq_mk (j := 0) (mkPt 0 1 (by norm_num)) ?_
  rw [neckAngles, if_pos ⟨g.succ_pos, rfl⟩]
  simp [mkPt]

/-- An inner circle is also a circle about `(-1, 1)` of the following torus. -/
theorem neckCircle_next_torus (g : ℕ) (i : Fin g) :
    ∃ h, (neckCircle (g + 1) i.succ.castSucc).toFun (mkPt 1 0 (by norm_num), ⟨0, by simp⟩) =
      (Quot.mk _ ⟨(i.succ, (Circle.exp (π - 1 / 2), (1 : Circle))), h⟩ : ChainSpace (g + 1)) := by
  obtain ⟨⟨h, e⟩, -⟩ := neckCircle_clockwise g i.succ.castSucc (by simp)
  have ha : Complex.arg ((Circle.exp (1 / 2) : Circle) : ℂ) = 1 / 2 :=
    Circle.arg_exp (by linarith [pi_pos]) (by linarith [two_le_pi])
  obtain ⟨d, d'⟩ := TorusChain.NeckCircle.dist_near_negOne (a := -(1 / 2)) (b := 0) (by norm_num)
  rw [← sub_eq_add_neg, Circle.exp_zero] at d d'
  have h' : (Circle.exp (π - 1 / 2), (1 : Circle)) ∈ chainRegion (g + 1) i.succ :=
    ⟨fun _ => by linarith, fun _ => by rw [d]; norm_num⟩
  refine ⟨h', e.trans ((congrArg _ (Subtype.ext (Prod.ext (Fin.ext (by simp)) rfl))).trans
    (Quot.sound (r := Neck (g + 1)) (a := ⟨(i.castSucc, (Circle.exp (1 / 2), 1)), ?_⟩) ?_))⟩
  · constructor <;> intro _
    · simp only [distSqOne, ha, Circle.coe_one, Complex.arg_one]; norm_num
    · have := (TorusChain.NeckCircle.dist_near_one (a := 1 / 2) (b := 0) (by norm_num)).2
      rw [Circle.exp_zero] at this
      linarith
  · refine ⟨by simp, ?_, ?_, ?_⟩ <;>
      simp only [neckMap, distSqOne, ha, Circle.coe_one, Complex.arg_one] <;> norm_num

/-- Every core is at distance `1/2` from its gluing point, and the thickening moves towards larger
x: nearer to `(1, 1)` of the torus before it, or farther from the first end. -/
theorem height_side (g : ℕ) (j : Fin (g + 2)) (x : EuclideanSpace ℝ (Fin 2)) (hx : ‖x‖ = 1)
    (t : ℝ) :
    let θ := neckAngles (g + 1) j x t
    let p := (Circle.exp θ.1, Circle.exp θ.2)
    (j.val = 0 → distSqNegOne p = (1 / 2 + arctan t / 16) ^ 2) ∧
      (j.val ≠ 0 → distSqOne p = (1 / 2 - arctan t / 16) ^ 2) := by
  have hlo : ∀ s : ℝ, s ^ 2 = 1 → (1 / 2 + s * arctan t / 16) ^ 2 < 1 := fun s hs => by
    obtain ⟨a, b⟩ := TorusChain.NeckCircle.radius_mem hs t
    simp only [TorusChain.NeckCircle.radius] at a b
    nlinarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb := hlo 1 (one_pow 2)
    rw [one_mul] at hb
    simp only [neckAngles, if_pos (show 0 < g + 1 ∧ j.val = 0 from ⟨g.succ_pos, h⟩)]
    have he : ((1 / 2 + arctan t / 16) * x 0) ^ 2 + ((1 / 2 + arctan t / 16) * x 1) ^ 2 =
        (1 / 2 + arctan t / 16) ^ 2 := by linear_combination (1 / 2 + arctan t / 16) ^ 2 * hx
    rw [(TorusChain.NeckCircle.dist_near_negOne (he ▸ hb)).1, he]
  · have hb := hlo (-1) (by norm_num)
    rw [neg_one_mul, neg_div, ← sub_eq_add_neg] at hb
    simp only [neckAngles, if_neg (show ¬(0 < g + 1 ∧ j.val = 0) from fun h' => h h'.2)]
    have he : ((1 / 2 - arctan t / 16) * x 0) ^ 2 + (-((1 / 2 - arctan t / 16) * x 1)) ^ 2 =
        (1 / 2 - arctan t / 16) ^ 2 := by linear_combination (1 / 2 - arctan t / 16) ^ 2 * hx
    rw [(TorusChain.NeckCircle.dist_near_one (he ▸ hb)).1, he]

/-- The first disc is centred at `(-1, 1)` of the first torus, the last at `(1, 1)` of the last. -/
theorem discs_centre (g : ℕ) :
    (∃ h, firstDisc (g + 1) ⟨0, by simp⟩ =
      (Quot.mk _ ⟨(((0 : Fin (g + 1))), (Circle.exp π, (1 : Circle))), h⟩ :
        ChainSpace (g + 1))) ∧
    ∃ h, lastDisc (g + 1) ⟨0, by simp⟩ =
      (Quot.mk _ ⟨(Fin.last g, ((1 : Circle), (1 : Circle))), h⟩ : ChainSpace (g + 1)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (lt_irrefl 0)⟩
    have := (TorusChain.NeckCircle.dist_near_negOne (a := 0) (b := 0) (by norm_num)).2
    simp only [add_zero, Circle.exp_zero] at this
    linarith
  · simp only [firstDisc]
    congr 1
    exact Subtype.ext (Prod.ext rfl (by simp))
  · refine ⟨fun h => absurd h (lt_irrefl g), fun _ => ?_⟩
    have := (TorusChain.NeckCircle.dist_near_one (a := 0) (b := 0) (by norm_num)).2
    simp only [Circle.exp_zero] at this
    linarith
  · simp only [lastDisc]
    congr 1
    exact Subtype.ext (Prod.ext rfl (by simp))

/-- On the unit circle the discs are the outer circles run backwards. -/
theorem discs_boundary (g : ℕ) (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    firstDisc (g + 1) ⟨!₂[a, b], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, h]⟩ =
      (neckCircle (g + 1) 0).toFun (mkPt a (-b) (by simpa using h), ⟨0, by simp⟩) ∧
    lastDisc (g + 1) ⟨!₂[a, b], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, h]⟩ =
      (neckCircle (g + 1) (Fin.last (g + 1))).toFun (mkPt a (-b) (by simpa using h), ⟨0, by simp⟩) := by
  constructor
  · simp only [firstDisc, neckCircle, neckPoint]
    congr 1
    refine Subtype.ext (Prod.ext (Fin.ext rfl) ?_)
    simp [neckAngles, mkPt, div_eq_inv_mul]
  · simp only [lastDisc, neckCircle, neckPoint]
    congr 1
    refine Subtype.ext (Prod.ext (Fin.ext (by simp [neckPiece])) ?_)
    simp [neckAngles, mkPt, div_eq_inv_mul]

/-- For the sphere the first disc is centred at `(-1, 1)` of the second piece and the last at
`(1, 1)` of the first, and these two points differ. -/
theorem discs_centre_zero :
    (∃ h, firstDisc 0 ⟨0, by simp⟩ =
      (Quot.mk _ ⟨((⟨1, Nat.one_lt_two⟩ : Fin (chainLength 0)), (Circle.exp π, (1 : Circle))), h⟩ :
        ChainSpace 0)) ∧
    (∃ h, lastDisc 0 ⟨0, by simp⟩ =
      (Quot.mk _ ⟨((⟨0, Nat.two_pos⟩ : Fin (chainLength 0)), ((1 : Circle), (1 : Circle))), h⟩ :
        ChainSpace 0)) ∧
    firstDisc 0 ⟨0, by simp⟩ ≠ lastDisc 0 ⟨0, by simp⟩ := by
  obtain ⟨h1, -⟩ := TorusChain.NeckCircle.dist_near_negOne (a := 0) (b := 0) (by norm_num)
  obtain ⟨h2, -⟩ := TorusChain.NeckCircle.dist_near_one (a := 0) (b := 0) (by norm_num)
  simp only [add_zero, Circle.exp_zero] at h1 h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun e => ?_⟩
  · simp only [chainRegion, Nat.one_ne_zero, ↓reduceIte, mem_ofPred_eq, h1]
    norm_num
  · simp only [firstDisc]
    congr 1
    exact Subtype.ext (Prod.ext rfl (by simp))
  · simp only [chainRegion, ↓reduceIte, mem_ofPred_eq, h2]
    norm_num
  · simp only [lastDisc]
    congr 1
    exact Subtype.ext (Prod.ext rfl (by simp))
  · rcases TorusChain.Topo.mk_eq_mk_iff.1 e with hp | hp | hp
    · exact Nat.one_ne_zero (congrArg (fun a : ChainPiece 0 => a.1.1.val) hp)
    · have := hp.1
      dsimp at this
      omega
    · have h := hp.2.1
      simp [distSqOne] at h
      norm_num at h

/-- Different circles have disjoint cores. -/
theorem cores_disjoint (g : ℕ) {i j : Fin (g + 2)} (hij : i ≠ j)
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (neckCircle (g + 1) i).toFun (x, ⟨0, by simp⟩) ≠ (neckCircle (g + 1) j).toFun (y, ⟨0, by simp⟩) := by
  intro e
  have hd : ∀ (k : Fin (g + 2)) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      let p := (Circle.exp (neckAngles (g + 1) k z 0).1, Circle.exp (neckAngles (g + 1) k z 0).2)
      (k.val = 0 → distSqNegOne p = 1 / 4 ∧ 1 ≤ distSqOne p) ∧
        (k.val ≠ 0 → distSqOne p = 1 / 4 ∧ 1 ≤ distSqNegOne p) := by
    intro k z
    have hz : ‖(z : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    have hq : (1 / 2 * (z : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        (1 / 2 * (z : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hz
      simp only [Real.norm_eq_abs, sq_abs] at hz
      linear_combination (1 / 4 : ℝ) * hz
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · rw [neckAngles, if_pos ⟨g.succ_pos, hk⟩]
      simp only [Real.arctan_zero, zero_div, add_zero]
      obtain ⟨h1, h2⟩ := TorusChain.NeckCircle.dist_near_negOne (by rw [hq]; norm_num)
      exact ⟨h1.trans hq, h2⟩
    · rw [neckAngles, if_neg fun h => hk h.2]
      simp only [Real.arctan_zero, zero_div, sub_zero]
      obtain ⟨h1, h2⟩ := TorusChain.NeckCircle.dist_near_one
        (a := 1 / 2 * (z : EuclideanSpace ℝ (Fin 2)) 0) (b := -(1 / 2 * (z : EuclideanSpace ℝ (Fin 2)) 1))
        (by rw [neg_sq, hq]; norm_num)
      rw [neg_sq, hq] at h1
      exact ⟨h1, h2⟩
  have hpiece : ∀ {i j : Fin (g + 2)} {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1},
      ¬Neck (g + 1)
        ⟨(neckPiece (g + 1) i, _), neckAngles_mem (g + 1) i (mem_sphere_zero_iff_norm.1 x.2) 0⟩
        ⟨(neckPiece (g + 1) j, _), neckAngles_mem (g + 1) j (mem_sphere_zero_iff_norm.1 y.2) 0⟩ := by
    intro i j x y hn
    have hb := (TorusChain.Topo.annNeg_neckMap ⟨hn.2.1, hn.2.2.1⟩).2
    rw [← hn.2.2.2] at hb
    by_cases hj : j.val = 0
    · have := hn.1
      simp [neckPiece, hj] at this
    · linarith [((hd j y).2 hj).2]
  rcases TorusChain.Topo.mk_eq_mk_iff.1 e with h | h | h
  · have hk : i.val - 1 = j.val - 1 := congrArg (fun a : ChainPiece (g + 1) => a.1.1.val) h
    have hp : (Circle.exp (neckAngles (g + 1) i x 0).1, Circle.exp (neckAngles (g + 1) i x 0).2) =
        (Circle.exp (neckAngles (g + 1) j y 0).1, Circle.exp (neckAngles (g + 1) j y 0).2) :=
      congrArg (fun a : ChainPiece (g + 1) => a.1.2) h
    have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i.val = 0
    · have := ((hd i x).1 hi).2
      have h' := ((hd j y).2 (by omega)).1
      rw [hp] at this
      linarith
    · have hj : j.val = 0 := by omega
      have := ((hd j y).1 hj).2
      have h' := ((hd i x).2 hi).1
      rw [← hp] at this
      linarith
  · exact hpiece h
  · exact hpiece h

/-- The two discs are injective. -/
theorem discs_injective (g : ℕ) :
    Function.Injective (firstDisc (g + 1)) ∧ Function.Injective (lastDisc (g + 1)) := by
  have key : ∀ a b : ℝ, |a| < 1 → |b| < 1 → Circle.exp a = Circle.exp b → a = b := by
    intro a b ha hb h
    have := congrArg (fun z : Circle => Complex.arg (z : ℂ)) h
    rwa [show Complex.arg (Circle.exp a : ℂ) = a from Circle.arg_exp
        (by linarith [(abs_lt.1 ha).1, pi_gt_three]) (by linarith [(abs_lt.1 ha).2, pi_gt_three]),
      show Complex.arg (Circle.exp b : ℂ) = b from Circle.arg_exp
        (by linarith [(abs_lt.1 hb).1, pi_gt_three]) (by linarith [(abs_lt.1 hb).2, pi_gt_three])]
      at this
  have small : ∀ (v : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Fin 2),
      |(v : EuclideanSpace ℝ (Fin 2)) i / 2| < 1 := by
    intro v i
    have := (PiLp.norm_apply_le (v : EuclideanSpace ℝ (Fin 2)) i).trans (mem_closedBall_zero_iff.1 v.2)
    rw [Real.norm_eq_abs] at this
    rw [abs_div, abs_two]
    linarith
  constructor <;> intro v w h <;>
    rcases TorusChain.Topo.mk_eq_mk_iff.1 h with hp | hp | hp <;>
    first
      | (exfalso; have := hp.1; dsimp at this; omega)
      | replace hp := congrArg (fun a : ChainPiece (g + 1) => a.1.2) hp <;>
    simp only [Prod.mk.injEq, Circle.exp_neg, inv_inj] at hp <;>
    refine Subtype.ext (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [Circle.exp_add, Circle.exp_add, mul_left_cancel_iff] at hp
    linarith [key _ _ (small v 0) (small w 0) hp.1]
  · linarith [key _ _ (small v 1) (small w 1) hp.2]
  · linarith [key _ _ (small v 0) (small w 0) hp.1]
  · linarith [key _ _ (small v 1) (small w 1) hp.2]

/-- For the sphere both discs end on the only circle, run backwards. -/
theorem discs_boundary_zero (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    firstDisc 0 ⟨!₂[a, b], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, h]⟩ =
      (neckCircle 0 0).toFun (mkPt a (-b) (by simpa using h), ⟨0, by simp⟩) ∧
    lastDisc 0 ⟨!₂[a, b], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, h]⟩ =
      (neckCircle 0 0).toFun (mkPt a (-b) (by simpa using h), ⟨0, by simp⟩) := by
  constructor
  · simp only [firstDisc, neckCircle, neckPoint]
    refine (Quot.sound ?_).symm
    have h2 : (1 / 2 * a) ^ 2 + (1 / 2 * b) ^ 2 = 1 / 4 := by linear_combination (1 / 4 : ℝ) * h
    have ha : Complex.arg ((Circle.exp (1 / 2 * a) : Circle) : ℂ) = 1 / 2 * a :=
      Circle.arg_exp (by nlinarith [pi_gt_three]) (by nlinarith [pi_gt_three])
    have hb : Complex.arg ((Circle.exp (1 / 2 * b) : Circle) : ℂ) = 1 / 2 * b :=
      Circle.arg_exp (by nlinarith [pi_gt_three]) (by nlinarith [pi_gt_three])
    obtain ⟨e1, -⟩ := TorusChain.NeckCircle.dist_near_one (a := 1 / 2 * a) (b := 1 / 2 * b)
      (by rw [h2]; norm_num)
    rw [h2] at e1
    refine ⟨by simp [neckPiece], ?_⟩
    simp only [neckAngles, mkPt, if_neg (show ¬(0 < 0 ∧ ((0 : Fin 1) : ℕ) = 0) by simp),
      WithLp.ofLp_zero, Pi.zero_apply, Real.arctan_zero, zero_div, sub_zero, mul_neg, neg_neg,
      PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by rw [e1]; norm_num, by rw [e1]; norm_num, ?_⟩
    rw [neckMap, e1, ha, hb]
    norm_num [sub_eq_add_neg, div_eq_inv_mul]
  · simp only [lastDisc, neckCircle, neckPoint]
    congr 1
    refine Subtype.ext (Prod.ext rfl ?_)
    simp [neckAngles, mkPt, div_eq_inv_mul]

end

end StandardNeckCirclesSanity

end
