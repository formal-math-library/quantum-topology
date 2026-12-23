/-
Splicing a Whitney polygon into another one at a vertex.
-/
import Canon.FloerAnalysis.Juxtaposition
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Splicing of Whitney polygons

Let `p` be a point where two sides of a Whitney polygon meet, and let a second Whitney polygon end
in `p`, between the same two subsets.  Then the second polygon can be put in the place of the point
`p` of the first one.  In this way Whitney disks act on polygons, and two triangles give a
rectangle.

The spliced polygon carries the real diameter of the disk to `p`.  On the lower half of the disk it
is the second polygon, and on the upper half the first one.

## Main definitions

* `Published2.WhitneyPolygon.IsSplice`: the subsets and the points of a spliced polygon.
* `Published2.WhitneyPolygon.splice`: the class of the spliced polygons, for given classes of the
  two polygons.
-/

namespace Published2.WhitneyPolygon

open Complex Metric Set

open scoped Real

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

/-- The vertices of the polygon that arises when a polygon with the vertices `Q` is put in the place
of the vertex of index `i + 1` of a polygon with the vertices `P`.  The other vertices of `P` lie on
the upper half of the circle, and those of `Q`, without the vertex of index `0`, on the lower
half. -/
noncomputable def spliceVertices (P : PolygonVertices m) (i : Fin m) (Q : PolygonVertices (n + 1)) :
    PolygonVertices (m + n) where
  angle k :=
    if hi : (k : ℕ) ≤ i then (P.angle ⟨k, by omega⟩ - P.angle i.succ.castSucc) / 2
    else if hn : (k : ℕ) ≤ i + n + 1 then (Q.angle ⟨k - i, by omega⟩ - Q.angle 0) / 2
    else (P.angle ⟨k - n, by omega⟩ - P.angle i.succ.castSucc) / 2 - π
  strictAnti_angle := by
    refine Fin.strictAnti_iff_succ_lt.2 fun k => ?_
    have hP (a b : Fin (m + 2)) (h : (a : ℕ) < b) := P.strictAnti_angle (Fin.lt_def.2 h)
    have hQ (a b : Fin (n + 1 + 2)) (h : (a : ℕ) < b) := Q.strictAnti_angle (Fin.lt_def.2 h)
    have hi : (i.succ.castSucc : ℕ) = i + 1 := rfl
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs
    all_goals try omega
    · linarith [hP ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Nat.lt_succ_self _)]
    · linarith [hP ⟨k, by omega⟩ i.succ.castSucc (by simp; omega),
        hQ 0 ⟨k + 1 - i, by omega⟩ (by simp; omega)]
    · linarith [hQ ⟨k - i, by omega⟩ ⟨k + 1 - i, by omega⟩ (by simp; omega)]
    · linarith [hP i.succ.castSucc ⟨k + 1 - n, by omega⟩ (by simp; omega), Q.angle_last,
        hQ ⟨k - i, by omega⟩ (Fin.last _) (by simp; omega)]
    · linarith [hP ⟨k - n, by omega⟩ ⟨k + 1 - n, by omega⟩ (by simp; omega)]
  angle_last := by
    simp only [Fin.val_last, Fin.val_zero]
    split_ifs
    all_goals try omega
    have e : (⟨m + n + 1 - n, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
      Fin.ext (by simp; omega)
    rw [e, P.angle_last]
    change (_ : ℝ) = (P.angle 0 - _) / 2 - _
    ring

/-- The map `z ↦ exp (i a) (1 + 2 i (Im z) z)` of the closed disk.  It carries the real diameter to
the point `exp (i a)`, and each of the two open half disks bijectively onto the open disk. -/
noncomputable def pinch (a : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun z := ⟨exp (a * I) * (1 + 2 * I * (z : ℂ).im * z), by
    have e : (1 + 2 * I * (z : ℂ).im * z : ℂ) = -I * (I - 2 * ((z : ℂ).im : ℂ) * z) := by
      linear_combination I_mul_I
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul, e, norm_mul, norm_neg,
      norm_I, one_mul]
    exact FloerAnalysis.norm_lowerHalf_le (mem_closedBall_zero_iff.1 z.2)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- On the circle the map `pinch a` doubles the angles and adds `a`. -/
theorem coe_pinch_of_eq_exp (a : ℝ) {t : ℝ} {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = exp (t * I)) : (pinch a z : ℂ) = exp ((2 * t + a : ℝ) * I) := by
  change exp (a * I) * (1 + 2 * I * (z : ℂ).im * z) = _
  have h : (2 * I * ((z : ℂ).im : ℂ) : ℂ) = exp (t * I) - exp (-(t * I)) := by
    rw [hz, exp_ofReal_mul_I_im, ofReal_sin, Complex.sin]
    ring_nf
    simp
  rw [h, hz, sub_mul, ← exp_add, ← exp_add, neg_add_cancel, exp_zero, add_sub_cancel, ← exp_add]
  push_cast
  ring_nf

/-- The map `pinch a` carries the real diameter to `exp (i a)`. -/
theorem coe_pinch_of_im_eq_zero (a : ℝ) {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ).im = 0) :
    (pinch a z : ℂ) = exp (a * I) := by
  change exp (a * I) * (1 + 2 * I * (z : ℂ).im * z) = _
  simp [hz]

/-- The subsets `U` and the points `z` are those of the polygon that arises when a polygon with the
subsets `S` and the points `w` is put in the place of the point of index `i` of a polygon with the
subsets `T` and the points `x`: the subsets `U` are `T_0, …, T_i = S_0, …, S_{n+1} = T_{i+1}, …,
T_m`, and the points `z` are the points `x` with the list `w` in the place of the point of index
`i`.

See more: ozsvath-szabo-branched-double-covers p.21
Convention: the two edges at which the source cuts a polygon are those of index `i` and `i + n + 1`. -/
structure IsSplice (i : Fin m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (S : Fin (n + 2) → Set X)
    (w : Fin (n + 1) → X) (U : Fin (m + n + 1) → Set X) (z : Fin (m + n) → X) : Prop where
  /-- The sides of the first polygon after that of index `i` move on by `n`. -/
  side_outer : ∀ j : Fin (m + 1),
    T j = U ⟨if j ≤ i.castSucc then j else j + n, by split_ifs <;> omega⟩
  /-- The sides of the second polygon are counted from `i` on. -/
  side_inner : ∀ j : Fin (n + 2), S j = U ⟨i + j, by omega⟩
  /-- The points of the first polygon after that of index `i` move on by `n`. -/
  point_outer : ∀ j : Fin m, j ≠ i →
    x j = z ⟨if j ≤ i then j else j + n, by split_ifs <;> omega⟩
  /-- The points of the second polygon are counted from `i` on. -/
  point_inner : ∀ j : Fin (n + 1), w j = z ⟨i + j, by omega⟩

variable {P : PolygonVertices m} {i : Fin m} {Q : PolygonVertices (n + 1)}
  {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X} {S : Fin (n + 2) → Set X} {w : Fin (n + 1) → X}
  {U : Fin (m + n + 1) → Set X} {z : Fin (m + n) → X}

/-- The disk that is `v` on the lower half and `u` on the upper half, for a Whitney polygon `u` and
a Whitney polygon `v` that ends in its point of index `i`. -/
noncomputable def spliceMap (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon Q S w (x i) v}) :
    C(closedBall (0 : ℂ) 1, X) where
  toFun p := if (p : ℂ).im ≤ 0 then v.1 (pinch (Q.angle 0) p)
    else u.1 (pinch (P.angle i.succ.castSucc) p)
  continuous_toFun := by
    refine Continuous.if_le (v.1.continuous.comp (pinch _).continuous)
      (u.1.continuous.comp (pinch _).continuous) (by fun_prop) continuous_const fun p hp => ?_
    exact (v.2.1 _ (coe_pinch_of_im_eq_zero _ hp)).trans
      (u.2.2.1 i _ (coe_pinch_of_im_eq_zero _ hp)).symm

/-- The values of the spliced polygon on the lower half of the circle. -/
theorem spliceMap_lower (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon Q S w (x i) v}) {s : ℝ}
    (hs : s ∈ Icc (Q.angle 0 - 2 * π) (Q.angle 0)) {p : closedBall (0 : ℂ) 1}
    (hp : (p : ℂ) = exp (((s - Q.angle 0) / 2 : ℝ) * I)) :
    ∃ q : closedBall (0 : ℂ) 1, (q : ℂ) = exp (s * I) ∧ spliceMap u v p = v.1 q := by
  refine ⟨_, (coe_pinch_of_eq_exp (Q.angle 0) hp).trans (by ring_nf), if_pos ?_⟩
  rw [hp, exp_ofReal_mul_I_im]
  exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hs.2]) (by linarith [hs.1])

/-- The values of the spliced polygon on the upper half of the circle. -/
theorem spliceMap_upper (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon Q S w (x i) v}) {s : ℝ}
    (hs : s ∈ Icc (P.angle i.succ.castSucc) (P.angle i.succ.castSucc + 2 * π))
    {p : closedBall (0 : ℂ) 1}
    (hp : (p : ℂ) = exp (((s - P.angle i.succ.castSucc) / 2 : ℝ) * I)) :
    ∃ q : closedBall (0 : ℂ) 1, (q : ℂ) = exp (s * I) ∧ spliceMap u v p = u.1 q := by
  refine ⟨_, (coe_pinch_of_eq_exp (P.angle i.succ.castSucc) hp).trans (by ring_nf), ?_⟩
  have h : 0 ≤ (p : ℂ).im := by
    rw [hp, exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rcases h.eq_or_lt with h | h
  · exact (if_pos h.ge).trans ((v.2.1 _ (coe_pinch_of_im_eq_zero _ h.symm)).trans
      (u.2.2.1 i _ (coe_pinch_of_im_eq_zero _ h.symm)).symm)
  · exact if_neg h.not_ge

/-- A full turn does not change a point of the circle. -/
theorem exp_sub_two_pi (s : ℝ) : exp ((s - 2 * π : ℝ) * I) = exp (s * I) := by
  rw [ofReal_sub, sub_mul, exp_sub]
  simp

/-- The same, for the angles from `-2π` to `-π`. -/
theorem spliceMap_upper' (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon Q S w (x i) v}) {s : ℝ}
    (hs : s ∈ Icc (P.angle i.succ.castSucc - 2 * π) (P.angle i.succ.castSucc))
    {p : closedBall (0 : ℂ) 1}
    (hp : (p : ℂ) = exp (((s - P.angle i.succ.castSucc) / 2 - π : ℝ) * I)) :
    ∃ q : closedBall (0 : ℂ) 1, (q : ℂ) = exp (s * I) ∧ spliceMap u v p = u.1 q := by
  obtain ⟨q, hq, e⟩ := spliceMap_upper u v (s := s + 2 * π) (p := p)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by rw [hp, ← exp_sub_two_pi (_ / 2)]; ring_nf)
  exact ⟨q, by rw [hq, ← exp_sub_two_pi, add_sub_cancel_right], e⟩

/-- The angles of the vertices up to the index `i`. -/
theorem angle_first (k : Fin (m + n + 2)) (hk : (k : ℕ) ≤ i) :
    (spliceVertices P i Q).angle k =
      (P.angle ⟨k, by omega⟩ - P.angle i.succ.castSucc) / 2 :=
  dif_pos hk

/-- The angles of the vertices of the second polygon. -/
theorem angle_middle (k : Fin (m + n + 2)) (hk : i < (k : ℕ)) (hk' : (k : ℕ) ≤ i + n + 1) :
    (spliceVertices P i Q).angle k = (Q.angle ⟨k - i, by omega⟩ - Q.angle 0) / 2 :=
  (dif_neg hk.not_ge).trans (dif_pos hk')

/-- The angles of the vertices after those of the second polygon. -/
theorem angle_end (k : Fin (m + n + 2)) (hk : i + n + 1 < (k : ℕ)) :
    (spliceVertices P i Q).angle k =
      (P.angle ⟨k - n, by omega⟩ - P.angle i.succ.castSucc) / 2 - π :=
  (dif_neg (by omega)).trans (dif_neg (by omega))

/-- The spliced polygon is a Whitney polygon. -/
theorem isWhitneyPolygon_spliceMap (h : IsSplice i T x S w U z)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon Q S w (x i) v}) :
    IsWhitneyPolygon (spliceVertices P i Q) U z y (spliceMap u v) := by
  have hP (a b : Fin (m + 2)) (h : (a : ℕ) ≤ b) := P.strictAnti_angle.antitone (Fin.le_def.2 h)
  have hQ (a b : Fin (n + 1 + 2)) (h : (a : ℕ) ≤ b) := Q.strictAnti_angle.antitone (Fin.le_def.2 h)
  have hi : (i.succ.castSucc : ℕ) = i + 1 := rfl
  have hPl := P.angle_last
  have hQl := Q.angle_last
  have hP1 (k : Fin (m + 2)) (hk : (k : ℕ) ≤ i + 1) :
      P.angle k ∈ Icc (P.angle i.succ.castSucc) (P.angle i.succ.castSucc + 2 * π) :=
    ⟨hP _ _ hk, by
      linarith [hP 0 k (Nat.zero_le _), hP i.succ.castSucc (Fin.last _) (Fin.le_last _)]⟩
  have hP2 (k : Fin (m + 2)) (hk : i + 1 ≤ (k : ℕ)) :
      P.angle k ∈ Icc (P.angle i.succ.castSucc - 2 * π) (P.angle i.succ.castSucc) :=
    ⟨by linarith [hP k (Fin.last _) (Fin.le_last _), hP 0 i.succ.castSucc (Nat.zero_le _)],
      hP _ _ hk⟩
  have hQ1 (k : Fin (n + 1 + 2)) : Q.angle k ∈ Icc (Q.angle 0 - 2 * π) (Q.angle 0) :=
    ⟨by linarith [hQ k (Fin.last _) (Fin.le_last k)], hQ _ _ (Nat.zero_le _)⟩
  refine ⟨fun p hp => ?_, fun j p hp => ?_, fun j t ht p hp => ?_⟩
  · rw [angle_first 0 (Nat.zero_le _)] at hp
    obtain ⟨q, hq, e⟩ := spliceMap_upper u v (hP1 _ (Nat.zero_le _)) hp
    exact e.trans (u.2.1 q hq)
  · rcases le_or_gt (j + 1 : ℕ) i with h₁ | h₁
    · rw [angle_first _ h₁] at hp
      obtain ⟨q, hq, e⟩ := spliceMap_upper u v (hP1 _ (by simp; omega)) hp
      refine e.trans ((u.2.2.1 ⟨j, by omega⟩ q hq).trans ?_)
      rw [h.point_outer _ (by simp [Fin.ext_iff]; omega)]
      exact congrArg z (Fin.ext (if_pos (by simp [Fin.le_def]; omega)))
    rcases le_or_gt (j + 1 : ℕ) (i + n + 1) with h₂ | h₂
    · rw [angle_middle _ h₁ h₂] at hp
      obtain ⟨q, hq, e⟩ := spliceMap_lower u v (hQ1 _) hp
      refine e.trans ((v.2.2.1 ⟨j - i, by omega⟩ q (hq.trans ?_)).trans ?_)
      · congr 4
        exact Fin.ext (by simp; omega)
      · rw [h.point_inner]
        exact congrArg z (Fin.ext (by simp; omega))
    · rw [angle_end _ h₂] at hp
      obtain ⟨q, hq, e⟩ := spliceMap_upper' u v (hP2 _ (by simp; omega)) hp
      refine e.trans ((u.2.2.1 ⟨j - n, by omega⟩ q (hq.trans ?_)).trans ?_)
      · congr 4
        exact Fin.ext (by simp; omega)
      · rw [h.point_outer _ (by simp [Fin.ext_iff]; omega)]
        exact congrArg z (Fin.ext ((if_neg (by simp [Fin.le_def]; omega)).trans (by simp; omega)))
  · -- the point lies on a side of one of the two polygons
    have up {a b : Fin (m + 2)} (ha : (P.angle a - P.angle i.succ.castSucc) / 2 ≤ t)
        (hb : t ≤ (P.angle b - P.angle i.succ.castSucc) / 2) (hab : (a : ℕ) = b + 1)
        (hi' : (b : ℕ) ≤ i) (hj : (b : ℕ) = j) : spliceMap u v p ∈ U j := by
      have hs : 2 * t + P.angle i.succ.castSucc ∈ Icc (P.angle a) (P.angle b) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨q, hq, e⟩ := spliceMap_upper u v (p := p)
        ⟨(hP1 a (by omega)).1.trans hs.1, hs.2.trans (hP1 b (by omega)).2⟩ (by rw [hp]; ring_nf)
      rw [show a = Fin.succ ⟨b, by omega⟩ from Fin.ext hab] at hs
      have hU : T ⟨b, by omega⟩ = U j :=
        (h.side_outer _).trans (congrArg U (Fin.ext ((if_pos hi').trans hj)))
      exact e ▸ hU ▸ u.2.2.2 _ _ hs q hq
    have low {a b : Fin (n + 1 + 2)} (ha : (Q.angle a - Q.angle 0) / 2 ≤ t)
        (hb : t ≤ (Q.angle b - Q.angle 0) / 2) (hab : (a : ℕ) = b + 1) (hj : (i : ℕ) + b = j) :
        spliceMap u v p ∈ U j := by
      have hs : 2 * t + Q.angle 0 ∈ Icc (Q.angle a) (Q.angle b) := ⟨by linarith, by linarith⟩
      obtain ⟨q, hq, e⟩ := spliceMap_lower u v (p := p)
        ⟨(hQ1 a).1.trans hs.1, hs.2.trans (hQ1 b).2⟩ (by rw [hp]; ring_nf)
      rw [show a = Fin.succ ⟨b, by omega⟩ from Fin.ext hab] at hs
      have hU : S ⟨b, by omega⟩ = U j := (h.side_inner _).trans (congrArg U (Fin.ext hj))
      exact e ▸ hU ▸ v.2.2.2 _ _ hs q hq
    have up' {a b : Fin (m + 2)} (ha : (P.angle a - P.angle i.succ.castSucc) / 2 - π ≤ t)
        (hb : t ≤ (P.angle b - P.angle i.succ.castSucc) / 2 - π) (hab : (a : ℕ) = b + 1)
        (hi' : i < (b : ℕ)) (hj : (b : ℕ) + n = j) : spliceMap u v p ∈ U j := by
      have hs : 2 * t + P.angle i.succ.castSucc + 2 * π ∈ Icc (P.angle a) (P.angle b) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨q, hq, e⟩ := spliceMap_upper' u v (p := p)
        ⟨(hP2 a (by omega)).1.trans hs.1, hs.2.trans (hP2 b hi').2⟩ (by rw [hp]; ring_nf)
      rw [show a = Fin.succ ⟨b, by omega⟩ from Fin.ext hab] at hs
      have hU : T ⟨b, by omega⟩ = U j :=
        (h.side_outer _).trans (congrArg U (Fin.ext ((if_neg hi'.not_ge).trans hj)))
      exact e ▸ hU ▸ u.2.2.2 _ _ hs q hq
    obtain ⟨ht₁, ht₂⟩ := ht
    have e₁ : (j.succ : ℕ) = j + 1 := rfl
    have e₂ : (j.castSucc : ℕ) = j := rfl
    rcases le_or_gt (j : ℕ) i with h₁ | h₁
    · rw [angle_first _ h₁] at ht₂
      rcases Nat.lt_or_ge j i with h₂ | h₂
      · rw [angle_first _ (Nat.succ_le_of_lt h₂)] at ht₁
        exact up ht₁ ht₂ rfl h₁ rfl
      · rw [angle_middle _ (by omega) (by omega)] at ht₁
        rcases le_total 0 t with h₃ | h₃
        · exact up (a := i.succ.castSucc) (by linarith) ht₂ (by simp; omega) h₁ rfl
        · exact low (b := 0) ht₁ (by linarith) (by simp; omega) (by simp; omega)
    rcases le_or_gt (j : ℕ) (i + n + 1) with h₂ | h₂
    · rw [angle_middle _ h₁ h₂] at ht₂
      rcases Nat.lt_or_ge j (i + n + 1) with h₃ | h₃
      · rw [angle_middle _ (by omega) (by omega)] at ht₁
        exact low ht₁ ht₂ (by simp; omega) (by simp; omega)
      · rw [angle_end _ (by omega)] at ht₁
        rcases le_total (-π) t with h₄ | h₄
        · exact low (a := Fin.last _) (by linarith) ht₂ (by simp; omega) (by simp; omega)
        · exact up' (b := i.succ.castSucc) ht₁ (by linarith) (by simp; omega) (by simp)
            (by simp; omega)
    · rw [angle_end _ h₂] at ht₂
      rw [angle_end _ (by omega)] at ht₁
      exact up' ht₁ ht₂ (by simp; omega) (by simp; omega) (by simp; omega)

/-- Homotopies of the two polygons through Whitney polygons give one of the spliced polygons. -/
theorem homotopicWith_spliceMap (h : IsSplice i T x S w U z)
    {u u' : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon P T x y u}}
    {v v' : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyPolygon Q S w (x i) v}}
    (hu : ContinuousMap.HomotopicWith u.1 u'.1 (IsWhitneyPolygon P T x y))
    (hv : ContinuousMap.HomotopicWith v.1 v'.1 (IsWhitneyPolygon Q S w (x i))) :
    ContinuousMap.HomotopicWith (spliceMap u v) (spliceMap u' v')
      (IsWhitneyPolygon (spliceVertices P i Q) U z y) := by
  obtain ⟨F⟩ := hu
  obtain ⟨G⟩ := hv
  exact ⟨{
    toFun := fun p => if (p.2 : ℂ).im ≤ 0 then G (p.1, pinch (Q.angle 0) p.2)
      else F (p.1, pinch (P.angle i.succ.castSucc) p.2)
    continuous_toFun := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
        fun p hp => ?_
      exact ((G.prop p.1).1 _ (coe_pinch_of_im_eq_zero _ hp)).trans
        ((F.prop p.1).2.1 i _ (coe_pinch_of_im_eq_zero _ hp)).symm
    map_zero_left := fun p => by simp only [F.apply_zero, G.apply_zero]; rfl
    map_one_left := fun p => by simp only [F.apply_one, G.apply_one]; rfl
    prop' := fun r => isWhitneyPolygon_spliceMap h ⟨_, F.prop r⟩ ⟨_, G.prop r⟩ }⟩

/-- The *splicing* of a class `ψ` of Whitney polygons, which connect the points `x_1, …, x_m` and
`y`, with a class `φ` of Whitney polygons that connect some points `w` and one of the points `x_i`,
for subsets `S` of which the first and the last are those that meet there for `ψ`.  It is the class
of the polygon that is a representative of `φ` on the lower half of the disk and one of `ψ` on the
upper half, the real diameter going to `x_i`.

See more: ozsvath-szabo-holomorphic-disks p.64 ; ozsvath-szabo-branched-double-covers p.21
Convention: any two polygons, as for degenerations in the second source; when `φ` is a class of disks this is the action `ψ + φ` of the first; plain homotopy classes in any space; the spliced polygon has its own vertices on the circle (`spliceVertices`), and other ones give the same classes up to a bijection. -/
noncomputable def splice (h : IsSplice i T x S w U z) (ψ : PolygonClass P T x y)
    (φ : PolygonClass Q S w (x i)) : PolygonClass (spliceVertices P i Q) U z y :=
  Quot.lift₂ (fun u v => Quot.mk _ ⟨spliceMap u v, isWhitneyPolygon_spliceMap h u v⟩)
    (fun u _ _ hv => Quot.sound
      (homotopicWith_spliceMap h (ContinuousMap.HomotopicWith.refl u.1 u.2) hv))
    (fun _ _ v hu => Quot.sound
      (homotopicWith_spliceMap h hu (ContinuousMap.HomotopicWith.refl v.1 v.2)))
    ψ φ

end Published2.WhitneyPolygon
