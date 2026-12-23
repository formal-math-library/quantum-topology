import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarModel
import Mathlib.Topology.Homotopy.Contractible

/-!
# Loops round the ends of the plane without the first points of the axis

A small circle round a puncture, tied to the base point by any path, is conjugate to the lasso
round the puncture, and a large circle to the product of all lassos in the order of the axis.

## Main definitions

* `Canon.AxisPunctures.endPt`, `Canon.AxisPunctures.endCircle`: the circles round the ends;
* `Canon.AxisPunctures.endWord`: the element of an end;
* `Canon.AxisPunctures.tie`: a loop tied to the base point by a path.

## Main results

* `Canon.AxisPunctures.prod_lasso`: the product of the lassos;
* `Canon.AxisPunctures.exists_tie_endCircle_eq_conj`: the circles tied to the base point.
-/

noncomputable section

open Set
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon.AxisPunctures

variable {n : ℕ}

/-- A loop tied to a base point by a path to one of its points. -/
def tie {X : Type*} [TopologicalSpace X] {x a : X} (w : Quotient x a) (c : Quotient a a) :
    FundamentalGroup X x :=
  FundamentalGroup.fromPath ((w.trans c).trans w.symm)

/-- Ties by two paths are conjugate. -/
theorem exists_tie_eq_conj {X : Type*} [TopologicalSpace X] {x a b : X} (w : Quotient x a)
    (v : Quotient x b) (s : Quotient a b) {c : Quotient a a} {d : Quotient b b}
    (hs : c.trans s = s.trans d) : ∃ g, tie w c = g * tie v d * g⁻¹ := by
  refine ⟨FundamentalGroup.fromPath ((v.trans s.symm).trans w.symm), ?_⟩
  rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp only [tie, FundamentalGroup.fromPath]
  have hG : Path.Homotopic.Quotient.symm ((v.trans s.symm).trans w.symm) =
      w.trans (s.trans v.symm) := by
    induction w using Path.Homotopic.Quotient.ind with | mk w => ?_
    induction v using Path.Homotopic.Quotient.ind with | mk v => ?_
    induction s using Path.Homotopic.Quotient.ind with | mk s => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      Path.trans_symm, Path.symm_symm]
  have hc : c = (s.trans d).trans s.symm := by
    rw [← hs, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  have hvv : ∀ {y : X} (q : Quotient b y), v.symm.trans (v.trans q) = q := fun q => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  show _ = (Path.Homotopic.Quotient.symm ((v.trans s.symm).trans w.symm)).trans _
  rw [hG, hc]
  simp only [Path.Homotopic.Quotient.trans_assoc, hvv]

/-- The sides of a continuous image of the square compose to the same class. -/
theorem square_trans {X : Type*} [TopologicalSpace X] (F : C(ℝ × ℝ, X)) {a b c d : X}
    (ha : F (0, 0) = a) (hb : F (1, 0) = b) (hc : F (1, 1) = c) (hd : F (0, 1) = d)
    (p₀ : Path a b) (q₁ : Path b c) (q₀ : Path a d) (p₁ : Path d c)
    (hp₀ : ∀ t : I, p₀ t = F (t, 0)) (hq₁ : ∀ t : I, q₁ t = F (1, t))
    (hq₀ : ∀ t : I, q₀ t = F (0, t)) (hp₁ : ∀ t : I, p₁ t = F (t, 1)) :
    (mk p₀).trans (mk q₁) = (mk q₀).trans (mk p₁) := by
  let seg : ∀ (u v : ℝ × ℝ), Path u v := fun u v => Path.segment u v
  have hseg : ∀ (u v : ℝ × ℝ) (t : I), seg u v t = AffineMap.lineMap u v (t : ℝ) := fun _ _ _ => rfl
  have h : (((seg (0, 0) (1, 0)).trans (seg (1, 0) (1, 1))).map F.continuous).Homotopic
      (((seg (0, 0) (0, 1)).trans (seg (0, 1) (1, 1))).map F.continuous) :=
    (SimplyConnectedSpace.paths_homotopic _ _).map F
  have e₀ : p₀ = ((seg (0, 0) (1, 0)).map F.continuous).cast ha.symm hb.symm :=
    Path.ext (funext fun t => (hp₀ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  have e₁ : q₁ = ((seg (1, 0) (1, 1)).map F.continuous).cast hb.symm hc.symm :=
    Path.ext (funext fun t => (hq₁ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  have e₂ : q₀ = ((seg (0, 0) (0, 1)).map F.continuous).cast ha.symm hd.symm :=
    Path.ext (funext fun t => (hq₀ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  have e₃ : p₁ = ((seg (0, 1) (1, 1)).map F.continuous).cast hd.symm hc.symm :=
    Path.ext (funext fun t => (hp₁ t).trans (congrArg F (by
      rw [hseg]; simp [AffineMap.lineMap_apply_module])))
  subst ha hb hc hd
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, e₀, e₁, e₂, e₃]
  refine Path.Homotopic.Quotient.eq.2 ?_
  simpa [Path.map_trans] using h

/-- The product of the lassos is the loop round all punctures. -/
theorem prod_lasso (n : ℕ) : (List.ofFn fun k => lasso n k).prod = span n n 0 := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ n),
      (List.ofFn fun k : Fin m => lasso n ⟨k, k.2.trans_le hm⟩).prod = span n m 0 from h n le_rfl
  intro m hm
  induction m with
  | zero => simp [span_self]
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (by omega)]
    exact span_trans (m + 1) m 0

/-- The point of a circle at `t` turns. -/
def circlePoint (c : ℂ) (ρ t : ℝ) : ℂ :=
  c + ρ * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)

theorem norm_circlePoint_sub (c : ℂ) (ρ t : ℝ) : ‖circlePoint c ρ t - c‖ = |ρ| := by
  rw [circlePoint, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs]

theorem circlePoint_periodic (c : ℂ) (ρ t : ℝ) :
    circlePoint c ρ (t + 1) = circlePoint c ρ t := by
  rw [circlePoint, circlePoint]
  congr 2
  push_cast
  rw [mul_add, mul_one, add_mul, Complex.exp_add, show (2 : ℂ) * Real.pi * Complex.I =
    2 * Real.pi * Complex.I from rfl, Complex.exp_two_pi_mul_I, mul_one]

theorem circlePoint_mem_complement {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ k : Fin n, ‖((k : ℕ) : ℂ) - c‖ ≠ ρ) (t : ℝ) : circlePoint c ρ t ∈ complement n :=
  fun k hk => h k (by rw [← hk, norm_circlePoint_sub, abs_of_nonneg hρ])

/-- A circle in the punctured plane as a loop. -/
def circleLoop {c : ℂ} {ρ : ℝ} (h : ∀ t, circlePoint c ρ t ∈ complement n) :
    Path (⟨_, h 0⟩ : complement n) ⟨_, h 0⟩ where
  toFun t := ⟨circlePoint c ρ t, h t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    simp only [circlePoint]
    fun_prop
  source' := by simp
  target' := Subtype.ext (by simpa using circlePoint_periodic c ρ 0)

/-- The point of an end at angle zero. -/
def endPt (l : Option (Fin n)) {r : ℝ} (hr : 0 < r) (hrn : r * (n + 4) ≤ 1) : complement n :=
  ⟨endPoint l r 0, endPoint_mem_complement l hr hrn 0⟩

theorem endPoint_periodic (l : Option (Fin n)) (r t : ℝ) :
    endPoint l r (t + 1) = endPoint l r t := by
  cases l with
  | some j => exact circlePoint_periodic _ r t
  | none => simpa [circlePoint, endPoint] using circlePoint_periodic 0 r⁻¹ t

/-- The counterclockwise circle at an end. -/
def endCircle (l : Option (Fin n)) {r : ℝ} (hr : 0 < r) (hrn : r * (n + 4) ≤ 1) :
    Path (endPt l hr hrn) (endPt l hr hrn) where
  toFun t := ⟨endPoint l r t, endPoint_mem_complement l hr hrn t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    cases l <;> simp only [endPoint] <;> fun_prop
  source' := Subtype.ext (by simp [endPt])
  target' := Subtype.ext (by simpa [endPt] using endPoint_periodic l r 0)

/-- The element of an end: the lasso of a puncture, the product of all for infinity. -/
def endWord : Option (Fin n) → FundamentalGroup (complement n) (base n)
  | some j => lasso n j
  | none => span n n 0

/-- The circle through two gaps is the loop between them. -/
theorem exists_tie_circleLoop_eq_span {i j : ℕ} (hij : j ≤ i) {c : ℂ} {ρ : ℝ}
    (hc : c = (((i : ℝ) + j - 1) / 2 : ℝ)) (hρ : ρ = ((i : ℝ) - j) / 2)
    (h : ∀ t, circlePoint c ρ t ∈ complement n) :
    ∃ w : Quotient (base n) (⟨_, h 0⟩ : complement n), tie w (mk (circleLoop h)) = span n i j := by
  have hρ0 : 0 ≤ ρ := by
    rw [hρ]
    have : (j : ℝ) ≤ i := by exact_mod_cast hij
    linarith
  have h0 : (⟨_, h 0⟩ : complement n) = gap n i := Subtype.ext (by
    simp [circlePoint, gap, hc, hρ]; ring)
  have h1 : (⟨_, h (1 / 2)⟩ : complement n) = gap n j := Subtype.ext (by
    simp [circlePoint, gap, hc, hρ, show 2 * Real.pi * (2⁻¹ : ℝ) = Real.pi by ring,
      Complex.exp_pi_mul_I]
    ring)
  have him : ∀ t, (circlePoint c ρ t).im = ρ * Real.sin (2 * Real.pi * t) := fun t => by
    have h1 := Complex.exp_ofReal_mul_I_im (2 * Real.pi * t)
    simp [circlePoint, hc] at h1 ⊢
    exact Or.inl h1
  let F : C(ℝ, complement n) := ⟨fun t => ⟨circlePoint c ρ t, h t⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold circlePoint
    fun_prop⟩
  let u : Path (gap n i) (gap n j) :=
    ((Path.segment (0 : ℝ) (1 / 2)).map F.continuous).cast h0.symm h1.symm
  let v : Path (gap n j) (gap n i) := ((Path.segment (1 / 2 : ℝ) 1).map F.continuous).cast h1.symm
    (Subtype.ext (show circlePoint c ρ 1 = (gap n i).1 by
      rw [← h0, show (1 : ℝ) = 0 + 1 by norm_num, circlePoint_periodic])).symm
  have hu : mk u = above n i j := mk_eq_above u fun t => mem_slit_of_im one_ne_zero (by
    show 0 ≤ 1 * (circlePoint c ρ _).im
    rw [one_mul, him, Path.segment_apply]
    refine mul_nonneg hρ0 (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
      simp [AffineMap.lineMap_apply_module] <;> nlinarith [t.2.1, t.2.2, Real.pi_pos])
  have hv : mk v = (below n j).symm.trans (below n i) :=
    mk_eq_symm_trans_below v fun t => mem_slit_of_im (by norm_num) (by
      show 0 ≤ -1 * (circlePoint c ρ _).im
      have hs : Real.sin (2 * Real.pi * AffineMap.lineMap (1 / 2 : ℝ) 1 (t : ℝ)) ≤ 0 := by
        have : Real.sin (2 * Real.pi * AffineMap.lineMap (1 / 2 : ℝ) 1 (t : ℝ)) =
            -Real.sin (Real.pi * (t : ℝ)) := by
          rw [← Real.sin_add_pi]
          congr 1
          simp [AffineMap.lineMap_apply_module]
          ring
        rw [this, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [t.2.1, Real.pi_pos])
          (by nlinarith [t.2.2, Real.pi_pos])
      rw [him, Path.segment_apply]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hρ0 hs])
  have hloop : mk (circleLoop h) = ((mk u).trans (mk v)).cast h0 h0 := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_cast]
    refine Path.Homotopic.Quotient.eq.2 ?_
    have hh := (SimplyConnectedSpace.paths_homotopic (Path.segment (0 : ℝ) 1)
      ((Path.segment (0 : ℝ) (1 / 2)).trans (Path.segment (1 / 2 : ℝ) 1))).map F
    obtain ⟨H⟩ := hh
    refine ⟨(H.pathCast ?_ ?_).cast ?_ ?_⟩
    · rfl
    · exact Subtype.ext (show circlePoint c ρ 0 = circlePoint c ρ 1 by
        simpa using (circlePoint_periodic c ρ 0).symm)
    · exact Path.ext (funext fun t => Subtype.ext (by
        simp [circleLoop, F, AffineMap.lineMap_apply_module]))
    · refine Path.ext (funext fun t => ?_)
      simp only [u, v, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs <;> rfl
  refine ⟨(below n i).cast rfl h0, ?_⟩
  rw [hloop, hu, hv, tie, span]
  congr 1
  have key : ∀ (z : complement n) (e : z = gap n i),
      (((below n i).cast rfl e).trans (((above n i j).trans
        ((below n j).symm.trans (below n i))).cast e e)).trans
          ((below n i).cast rfl e).symm =
        ((below n i).trans (above n i j)).trans (below n j).symm := by
    rintro z rfl
    simp [Path.Homotopic.Quotient.trans_assoc]
  exact key _ h0

/-- A circle at an end tied to the base point is conjugate to the element of the end. -/
theorem exists_tie_endCircle_eq_conj (l : Option (Fin n)) {r : ℝ} (hr : 0 < r)
    (hrn : r * (n + 4) ≤ 1) (w : Quotient (base n) (endPt l hr hrn)) :
    ∃ g, tie w (mk (endCircle l hr hrn)) = g * endWord l * g⁻¹ := by
  -- a family of circles from the given one to one through two gaps
  obtain ⟨i, j, hij, c₀, ρ₀, hend, hspan, hF⟩ : ∃ (i j : ℕ), j ≤ i ∧ ∃ (c₀ : ℂ) (ρ₀ : ℝ),
      (∀ t, endPoint l r t = circlePoint c₀ ρ₀ t) ∧ endWord l = span n i j ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, circlePoint ((1 - u) * c₀ + u * (((i : ℝ) + j - 1) / 2 : ℝ))
        ((1 - u) * ρ₀ + u * (((i : ℝ) - j) / 2)) t ∈ complement n := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    cases l with
    | some k =>
      refine ⟨k + 1, k, Nat.le_succ _, (k : ℕ), r, fun t => rfl, rfl, fun u hu t => ?_⟩
      have hr4 : r ≤ 1 / 4 := by nlinarith
      refine circlePoint_mem_complement ?_ (fun m hm => ?_) t
      · push_cast
        nlinarith [hu.1, hu.2]
      rw [show (1 - (u : ℂ)) * ((k : ℕ) : ℂ) + (u : ℂ) *
          ((((((k : ℕ) + 1 : ℕ) : ℝ) + (k : ℕ) - 1) / 2 : ℝ) : ℂ) = ((k : ℕ) : ℂ) by
          push_cast; ring,
        show ((m : ℕ) : ℂ) - ((k : ℕ) : ℂ) = ((((m : ℕ) : ℤ) - (k : ℕ) : ℤ) : ℂ) by push_cast; rfl,
        Complex.norm_intCast] at hm
      push_cast at hm
      rcases lt_trichotomy ((m : ℕ)) (k : ℕ) with hlt | heq | hlt
      · have : ((m : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlt
        rw [abs_of_nonpos (by linarith)] at hm
        nlinarith [hu.1, hu.2]
      · rw [show ((m : ℕ) : ℝ) = (k : ℕ) by exact_mod_cast heq] at hm
        simp at hm
        nlinarith [hu.1, hu.2]
      · have : ((k : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)] at hm
        nlinarith [hu.1, hu.2]
    | none =>
      refine ⟨n, 0, Nat.zero_le _, 0, r⁻¹, fun t => by simp [endPoint, circlePoint], rfl,
        fun u hu t => ?_⟩
      have hR : (n : ℝ) + 4 ≤ r⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hr, ← one_div, le_div_iff₀ (by positivity)]
        exact hrn
      refine circlePoint_mem_complement (by push_cast; nlinarith [hu.1, hu.2]) (fun m hm => ?_) t
      have hm' : ((m : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast m.2
      rw [show ((m : ℕ) : ℂ) - ((1 - (u : ℂ)) * 0 + (u : ℂ) *
          ((((n : ℝ) + ((0 : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ)) =
          ((((m : ℕ) : ℝ) - u * (((n : ℝ) - 1) / 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs] at hm
      push_cast at hm
      have hm0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
      rcases le_total (((m : ℕ) : ℝ) - u * (((n : ℝ) - 1) / 2)) 0 with h | h
      · rw [abs_of_nonpos h] at hm
        nlinarith [hu.1, hu.2]
      · rw [abs_of_nonneg h] at hm
        nlinarith [hu.1, hu.2]
  set c₁ : ℂ := ((((i : ℝ) + j - 1) / 2 : ℝ) : ℂ) with hc₁
  set ρ₁ : ℝ := ((i : ℝ) - j) / 2 with hρ₁
  have h1 : ∀ t, circlePoint c₁ ρ₁ t ∈ complement n := fun t => by
    simpa using hF 1 ⟨zero_le_one, le_rfl⟩ t
  obtain ⟨v, hv⟩ := exists_tie_circleLoop_eq_span hij rfl rfl h1
  let P : ℝ × ℝ → ℂ := fun x =>
    let u : ℝ := projIcc (0 : ℝ) 1 zero_le_one x.2
    circlePoint ((1 - u) * c₀ + u * c₁) ((1 - u) * ρ₀ + u * ρ₁) x.1
  let F : C(ℝ × ℝ, complement n) := ⟨fun x => ⟨P x, hF _ (projIcc 0 1 zero_le_one x.2).2 x.1⟩, by
    refine Continuous.subtype_mk ?_ _
    simp only [P, circlePoint]
    fun_prop⟩
  have hP0 : ∀ t, P (t, 0) = endPoint l r t := fun t => by simp [P, hend]
  have hP1 : ∀ t, P (t, 1) = circlePoint c₁ ρ₁ t := fun t => by simp [P]
  let s : Path (endPt l hr hrn) (⟨_, h1 0⟩ : complement n) :=
    { toFun := fun u => F (0, u)
      continuous_toFun :=
        F.continuous.comp (Continuous.prodMk_right _ |>.comp continuous_subtype_val)
      source' := Subtype.ext (hP0 0)
      target' := Subtype.ext (hP1 0) }
  have hsq := square_trans F (a := endPt l hr hrn) (b := endPt l hr hrn) (c := ⟨_, h1 0⟩)
    (d := ⟨_, h1 0⟩) (Subtype.ext (hP0 0))
    (Subtype.ext ((hP0 1).trans (by simpa [endPt] using endPoint_periodic l r 0)))
    (Subtype.ext ((hP1 1).trans (by simpa using circlePoint_periodic c₁ ρ₁ 0)))
    (Subtype.ext (hP1 0)) (endCircle l hr hrn) s s (circleLoop h1)
    (fun t => Subtype.ext (hP0 t).symm)
    (fun u => Subtype.ext (by
      show P (0, u) = P (1, u)
      simpa [P] using (circlePoint_periodic _ _ 0).symm))
    (fun u => rfl) (fun t => Subtype.ext (hP1 t).symm)
  obtain ⟨g, hg⟩ := exists_tie_eq_conj w v (mk s) hsq
  exact ⟨g, by rw [hg, hv, hspan]⟩

end Canon.AxisPunctures

end
