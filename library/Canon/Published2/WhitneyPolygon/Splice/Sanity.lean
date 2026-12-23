/-
Tests for `Canon.Published2.WhitneyPolygon.Splice`.
-/
import Canon.FloerAnalysis.Juxtaposition.Sanity
import Canon.Lemmas.Links2.WhitneyPolygon.Reparametrize
import Canon.Published2.WhitneyPolygon.Basic.Sanity
import Canon.Published2.WhitneyPolygon.Index
import Canon.Published2.WhitneyPolygon.Splice

/-!
# Tests for the splicing of Whitney polygons

* Two polygons can be spliced whenever the subsets that meet in the common point are the same for
  both, and the subsets and points of the result are determined.
* A rectangle is spliced from two triangles in two ways.
* For Whitney disks splicing is their juxtaposition.
* A disk changes one point of a polygon, and a constant disk changes nothing.
* Multiplicities add.
-/

namespace Published2.WhitneyPolygon.SpliceSanity

noncomputable section

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk FloerAnalysis WhitneyPolygonSanity

open scoped Real

variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

omit [TopologicalSpace X] in
/-- Property. Two polygons can be spliced whenever the subsets that meet in the common point are the
same for both, and the subsets and points of the result are determined. -/
theorem existsUnique_isSplice {i : Fin m} {T : Fin (m + 1) → Set X} (x : Fin m → X)
    {S : Fin (n + 2) → Set X} (w : Fin (n + 1) → X) (h₀ : S 0 = T i.castSucc)
    (h₁ : S (Fin.last (n + 1)) = T i.succ) :
    ∃! p : (Fin (m + n + 1) → Set X) × (Fin (m + n) → X), IsSplice i T x S w p.1 p.2 := by
  refine ⟨⟨fun k => if hi : (k : ℕ) ≤ i then T ⟨k, by omega⟩ else
      if hn : (k : ℕ) ≤ i + n then S ⟨k - i, by omega⟩ else T ⟨k - n, by omega⟩,
    fun k => if hi : (k : ℕ) < i then x ⟨k, by omega⟩ else
      if hn : (k : ℕ) ≤ i + n then w ⟨k - i, by omega⟩ else x ⟨k - n, by omega⟩⟩, ?_, ?_⟩
  · refine ⟨fun j => ?_, fun j => ?_, fun j hj => ?_, fun j => ?_⟩
    · rcases le_or_gt j i.castSucc with h | h
      · have h' : (j : ℕ) ≤ i := h
        simp only [if_pos h, dif_pos h']
      · have h' : (i : ℕ) < j := h
        simp only [if_neg h.not_ge, dif_neg (show ¬ (j : ℕ) + n ≤ i by omega),
          dif_neg (show ¬ (j : ℕ) + n ≤ i + n by omega), Nat.add_sub_cancel]
    · rcases Nat.eq_zero_or_pos j with h | h
      · obtain rfl : j = 0 := Fin.ext h
        simp only [Fin.val_zero, add_zero, le_refl, dif_pos]
        exact h₀
      · rcases le_or_gt (j : ℕ) n with h' | h'
        · simp only [dif_neg (show ¬ (i : ℕ) + j ≤ i by omega),
            dif_pos (show (i : ℕ) + j ≤ i + n by omega), Nat.add_sub_cancel_left]
        · obtain rfl : j = Fin.last (n + 1) := Fin.ext (by simp; omega)
          simp only [dif_neg (show ¬ (i : ℕ) + (Fin.last (n + 1) : ℕ) ≤ i by simp),
            dif_neg (show ¬ (i : ℕ) + (Fin.last (n + 1) : ℕ) ≤ i + n by simp)]
          exact h₁.trans (congrArg T (Fin.ext (by simp; omega)))
    · rcases lt_or_gt_of_ne hj with h | h
      · have h' : (j : ℕ) < i := h
        simp only [if_pos h.le, dif_pos h']
      · have h' : (i : ℕ) < j := h
        simp only [if_neg h.not_ge, dif_neg (show ¬ (j : ℕ) + n < i by omega),
          dif_neg (show ¬ (j : ℕ) + n ≤ i + n by omega), Nat.add_sub_cancel]
    · simp only [dif_neg (show ¬ (i : ℕ) + j < i by omega),
        dif_pos (show (i : ℕ) + j ≤ i + n by omega), Nat.add_sub_cancel_left]
  · rintro ⟨U, z⟩ h
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
    · change U k = if hi : (k : ℕ) ≤ i then _ else _
      split_ifs with h₂ h₃
      · exact ((h.side_outer _).trans (congrArg U (Fin.ext (if_pos h₂)))).symm
      · exact ((h.side_inner _).trans (congrArg U (Fin.ext (by simp; omega)))).symm
      · refine ((h.side_outer _).trans (congrArg U (Fin.ext ((if_neg ?_).trans ?_)))).symm
        · simp [Fin.le_def]; omega
        · simp; omega
    · change z k = if hi : (k : ℕ) < i then _ else _
      split_ifs with h₂ h₃
      · exact ((h.point_outer _ (by simp [Fin.ext_iff]; omega)).trans
          (congrArg z (Fin.ext (if_pos (Fin.le_def.2 h₂.le))))).symm
      · exact ((h.point_inner _).trans (congrArg z (Fin.ext (by simp; omega)))).symm
      · refine ((h.point_outer _ (by simp [Fin.ext_iff]; omega)).trans
          (congrArg z (Fin.ext ((if_neg ?_).trans ?_)))).symm
        · simp [Fin.le_def]; omega
        · simp; omega

omit [TopologicalSpace X] in
/-- Value. The two ways to cut a rectangle into two triangles. -/
theorem isSplice_triangles (Ta Tb Tc Td : Set X) (x y z p q : X) :
    IsSplice (m := 2) (n := 1) 0 ![Ta, Tc, Td] ![p, z] ![Ta, Tb, Tc] ![x, y]
        ![Ta, Tb, Tc, Td] ![x, y, z] ∧
      IsSplice (m := 2) (n := 1) 1 ![Ta, Tb, Td] ![x, q] ![Tb, Tc, Td] ![y, z]
        ![Ta, Tb, Tc, Td] ![x, y, z] := by
  constructor <;> constructor <;> intro j <;> fin_cases j
  all_goals first | rfl | exact fun _ => rfl | exact fun h => absurd rfl h

/-! ### Disks -/

omit [TopologicalSpace X] in
/-- The subsets and points of a disk spliced into a disk. -/
theorem isSplice_disk (Tα Tβ : Set X) (x y : X) :
    IsSplice (m := 1) (n := 0) 0 ![Tα, Tβ] ![y] ![Tα, Tβ] ![x] ![Tα, Tβ] ![x] := by
  constructor <;> intro j <;> fin_cases j
  all_goals first | rfl | exact fun h => absurd rfl h

/-- Value. Two disks with the vertices `i` and `-i` give one with these vertices. -/
theorem spliceVertices_disk : spliceVertices diskVertices 0 diskVertices = diskVertices := by
  have h : (spliceVertices diskVertices 0 diskVertices).angle = diskVertices.angle := by
    funext k
    fin_cases k
    · change (π / 2 - -(π / 2)) / 2 = π / 2
      ring
    · change (-(π / 2) - π / 2) / 2 = -(π / 2)
      ring
    · change (-(3 * π / 2) - -(π / 2)) / 2 - π = -(3 * π / 2)
      ring
  generalize spliceVertices diskVertices 0 diskVertices = P at h
  cases P
  cases h
  rfl

/-- Link. The map `pinch` is the map of the lower half of the disk used in the juxtaposition of
disks, up to a rotation, and also that of the upper half. -/
theorem coe_pinch (a : ℝ) (p : closedBall (0 : ℂ) 1) :
    (pinch a p : ℂ) = Complex.exp ((a - π / 2 : ℝ) * I) * lowerHalf p ∧
      (pinch a p : ℂ) = Complex.exp ((a + π / 2 : ℝ) * I) * upperHalf p := by
  have h : Complex.exp (π / 2 * I) = I := Complex.exp_pi_div_two_mul_I
  rw [coe_lowerHalf, coe_upperHalf]
  push_cast
  rw [sub_mul, add_mul, Complex.exp_sub, Complex.exp_add, h]
  change Complex.exp (a * I) * (1 + 2 * I * (p : ℂ).im * p) = _ ∧
    Complex.exp (a * I) * (1 + 2 * I * (p : ℂ).im * p) = _
  constructor
  · field_simp
    linear_combination (2 * ((p : ℂ).im : ℂ) * p) * I_mul_I
  · linear_combination Complex.exp (a * I) * I_mul_I

/-- Link. For Whitney disks splicing is juxtaposition. -/
theorem splice_disk {Tα Tβ : Set X} {x y z : X}
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) :
    splice (isSplice_disk Tα Tβ x y) (Quot.mk _ ⟨v.1, isWhitneyPolygon_disk_iff.2 v.2⟩)
        (Quot.mk _ ⟨u.1, isWhitneyPolygon_disk_iff.2 u.2⟩) =
      Quot.mk _ ⟨juxtaposeDisk u v, spliceVertices_disk.symm ▸
        isWhitneyPolygon_disk_iff.2 (isWhitneyDisk_juxtaposeDisk u v)⟩ := by
  refine congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun p => ?_))
  have e₁ : pinch (π / 2) p = lowerHalf p := Subtype.ext (by simp [(coe_pinch _ p).1])
  have e₂ : pinch (-(π / 2)) p = upperHalf p := Subtype.ext (by simp [(coe_pinch _ p).2])
  change (if (p : ℂ).im ≤ 0 then u.1 (pinch (π / 2) p) else v.1 (pinch (-(π / 2)) p)) = _
  rw [e₁, e₂]
  rfl

/-! ### The action of disks on polygons -/

omit [TopologicalSpace X] in
/-- The subsets and points when a disk is spliced into a polygon: the subsets stay the same, and one
point is replaced by the starting point of the disk. -/
theorem isSplice_update (i : Fin m) (T : Fin (m + 1) → Set X) (x : Fin m → X) (x' : X) :
    IsSplice (n := 0) i T x ![T i.castSucc, T i.succ] ![x'] T (Function.update x i x') := by
  refine ⟨fun j => congrArg T (Fin.ext (by simp)), fun j => ?_, fun j hj => ?_, fun j => ?_⟩
  · fin_cases j <;> rfl
  · rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hj)]
    exact congrArg x (Fin.ext (by simp))
  · fin_cases j
    exact (Function.update_self i x' x).symm

/-- The map of the disk by which a polygon changes when a constant disk is spliced into it. -/
def collapse (c : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun p := if (p : ℂ).im ≤ 0 then circlePt c else pinch c p
  continuous_toFun := by
    refine Continuous.if_le continuous_const (pinch c).continuous (by fun_prop) continuous_const
      fun p hp => Subtype.ext (coe_pinch_of_im_eq_zero c hp).symm

theorem collapse_of_nonneg (c : ℝ) {p : closedBall (0 : ℂ) 1} (hp : 0 ≤ (p : ℂ).im) :
    collapse c p = pinch c p := by
  rcases hp.eq_or_lt with h | h
  · exact (if_pos h.ge).trans (Subtype.ext (coe_pinch_of_im_eq_zero c h.symm).symm)
  · exact if_neg h.not_ge

/-- This map respects the sides. -/
theorem respectsSides_collapse (P : PolygonVertices m) (i : Fin m) (Q : PolygonVertices 1) :
    RespectsSides (spliceVertices P i Q) P (collapse (P.angle i.succ.castSucc)) fun t =>
      P.angle i.succ.castSucc + 2 * max 0 t + 2 * min 0 (t + π) := by
  have hπ := Real.pi_pos
  set c := P.angle i.succ.castSucc with hc
  have hmono : Monotone fun t : ℝ => c + 2 * max 0 t + 2 * min 0 (t + π) := fun s t h => by
    have h1 : max 0 s ≤ max 0 t := max_le_max le_rfl h
    have h2 : min 0 (s + π) ≤ min 0 (t + π) := min_le_min le_rfl (by linarith)
    change c + 2 * max 0 s + 2 * min 0 (s + π) ≤ c + 2 * max 0 t + 2 * min 0 (t + π)
    linarith
  have hv (k : Fin (m + 2)) :
      c + 2 * max 0 ((spliceVertices P i Q).angle k) +
        2 * min 0 ((spliceVertices P i Q).angle k + π) = P.angle k := by
    have hi : (i.succ.castSucc : ℕ) = i + 1 := rfl
    rcases lt_trichotomy (k : ℕ) (i + 1) with h | h | h
    · have e : (spliceVertices P i Q).angle k = (P.angle k - c) / 2 :=
        angle_first (n := 0) k (Nat.lt_succ_iff.1 h)
      have h1 : c < P.angle k := P.strictAnti_angle (Fin.lt_def.2 h)
      rw [e, max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · have e : (spliceVertices P i Q).angle k = (Q.angle 1 - Q.angle 0) / 2 := by
        refine (angle_middle (n := 0) k (by omega) (by omega)).trans ?_
        congr 3
        exact Fin.ext (by simp; omega)
      have h1 : Q.angle 1 < Q.angle 0 := Q.strictAnti_angle (by decide)
      have h2 : Q.angle (Fin.last 2) < Q.angle 1 := Q.strictAnti_angle (by decide)
      rw [Q.angle_last] at h2
      rw [e, max_eq_left (by linarith), min_eq_left (by linarith), hc,
        show k = i.succ.castSucc from Fin.ext h]
      ring
    · have e : (spliceVertices P i Q).angle k = (P.angle k - c) / 2 - π :=
        angle_end (n := 0) k (by omega)
      have h1 : P.angle k < c := P.strictAnti_angle (Fin.lt_def.2 h)
      rw [e, max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
  refine ⟨by fun_prop, fun t ht p hp => ?_, hv, fun j t ht => ⟨?_, ?_⟩⟩
  · have h0 : (spliceVertices P i Q).angle 0 = (P.angle 0 - c) / 2 :=
      angle_first (n := 0) 0 (Nat.zero_le _)
    have h1 : c < P.angle 0 := P.strictAnti_angle (Fin.lt_def.2 (Nat.succ_pos _))
    have h2 : P.angle (Fin.last (m + 1)) < c := P.strictAnti_angle (Fin.castSucc_lt_last _)
    rw [P.angle_last] at h2
    rw [PolygonVertices.angle_last, sub_add_cancel] at ht
    obtain ⟨ht1, ht2⟩ := ht
    have ht1' : (P.angle 0 - c) / 2 - 2 * π ≤ t := h0 ▸ ht1
    have ht2' : t ≤ (P.angle 0 - c) / 2 := h0 ▸ ht2
    have him : (p : ℂ).im = Real.sin t := by rw [hp, exp_ofReal_mul_I_im]
    rcases le_total 0 t with h3 | h3
    · rw [collapse_of_nonneg c (him ▸ Real.sin_nonneg_of_nonneg_of_le_pi h3 (by linarith)),
        coe_pinch_of_eq_exp c hp, max_eq_right h3, min_eq_left (by linarith)]
      ring_nf
    rcases le_total (-π) t with h4 | h4
    · have h5 : collapse c p = circlePt c :=
        if_pos (him ▸ Real.sin_nonpos_of_nonpos_of_neg_pi_le h3 h4)
      rw [h5, max_eq_left h3, min_eq_left (by linarith)]
      simp [circlePt]
    · have h5 : 0 ≤ Real.sin t := by
        rw [← Real.sin_add_two_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [collapse_of_nonneg c (him ▸ h5), coe_pinch_of_eq_exp c hp, max_eq_left h3,
        min_eq_right (by linarith), ← exp_sub_two_pi (c + 2 * 0 + 2 * (t + π))]
      ring_nf
  · exact (hv j.succ).symm.le.trans (hmono ht.1)
  · exact (hmono ht.2).trans (hv j.castSucc).le

variable {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X}

/-- A constant map is a Whitney disk between the subsets of two adjacent sides. -/
theorem isWhitneyPolygon_const {i : Fin m} (Q : PolygonVertices 1)
    (hi : x i ∈ T i.castSucc ∩ T i.succ) :
    IsWhitneyPolygon Q ![T i.castSucc, T i.succ] ![x i] (x i)
      (ContinuousMap.const (closedBall (0 : ℂ) 1) (x i)) := by
  refine (isWhitneyPolygon_const_iff _).2 ⟨rfl, fun j => ?_, fun j => ?_⟩
  · fin_cases j
    rfl
  · fin_cases j
    exacts [hi.1, hi.2]

/-- Property. Splicing with a constant disk changes nothing but the places of the vertices. -/
theorem splice_const {i : Fin m} (Q : PolygonVertices 1) (hi : x i ∈ T i.castSucc ∩ T i.succ)
    (ψ : PolygonClass P T x y) :
    splice (by simpa using isSplice_update i T x (x i)) ψ
        (Quot.mk _ ⟨_, isWhitneyPolygon_const Q hi⟩) =
      pull (spliceVertices P i Q) P T x y ψ := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  rw [← mk_comp_eq_pull (respectsSides_collapse P i Q) hu]
  refine congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun p => ?_))
  change (if (p : ℂ).im ≤ 0 then x i else u (pinch _ p)) =
    u (if (p : ℂ).im ≤ 0 then circlePt _ else pinch _ p)
  split_ifs
  · exact (hu.2.1 i _ rfl).symm
  · rfl

/-! ### Multiplicities -/

/-- The rotation of the disk by the angle `a`. -/
def rotate (a : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) where
  toFun p := ⟨Complex.exp (a * I) * p, by
    rw [mem_closedBall_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact mem_closedBall_zero_iff.1 p.2⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The multiplicity does not change when the disk is rotated. -/
theorem hasMultiplicity_rotate {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {q : (Fin d → S) → X} {c : S} {u : C(closedBall (0 : ℂ) 1, X)} {k : ℤ}
    (h : HasMultiplicity q c u k) (a : ℝ) : HasMultiplicity q c (u.comp (rotate a)) k := by
  classical
  obtain ⟨Z, ε, hZ, hcr, rfl⟩ := h
  have e (z : ℂ) : Complex.exp (a * I) * (Complex.exp (-(a * I)) * z) = z := by
    rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have e' (z : ℂ) : Complex.exp (-(a * I)) * (Complex.exp (a * I) * z) = z := by
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hn (z : ℂ) : ‖Complex.exp (a * I) * z‖ = ‖z‖ := by
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hext (z : ℂ) (hz : ‖z‖ ≤ 1) :
      diskExtension (u.comp (rotate a)) z = diskExtension u (Complex.exp (a * I) * z) := by
    rw [diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz), diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 ((hn z).trans_le hz))]
    rfl
  refine ⟨Z.image (Complex.exp (-(a * I)) * ·), fun z => ε (Complex.exp (a * I) * z),
    fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    rw [hext z hz, hZ _ (mem_closedBall_zero_iff.2 ((hn z).trans_le hz)), Finset.mem_image]
    exact ⟨fun h => ⟨_, h, e' z⟩, by rintro ⟨w, hw, rfl⟩; rwa [e]⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨h1, h2⟩ := hcr w hw
    have h3 : ‖Complex.exp (-(a * I)) * w‖ < 1 := by rwa [← hn, e]
    refine ⟨h3, ?_⟩
    beta_reduce
    rw [e, ← one_mul (ε w)]
    refine JuxtapositionSanity.isTransverseCrossing_comp (f := fun z => Complex.exp (a * I) * z)
      (by rwa [e]) ?_ ((hasFDerivAt_id (𝕜 := ℝ) _).const_mul _) (Or.inl rfl) ?_
    · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h3)] with z hz
      exact hext z (mem_ball_zero_iff.1 hz).le
    · have h4 := Real.sin_sq_add_cos_sq a
      rw [JuxtapositionSanity.det_eq]
      simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      nlinarith
  · rw [Finset.sum_image fun w _ w' _ h => by simpa [e] using congrArg (Complex.exp (a * I) * ·) h]
    exact Finset.sum_congr rfl fun w _ => by rw [e]

/-- Property. Multiplicities add: at every point of the surface the multiplicity of the spliced
class is the sum of those of the two classes. -/
theorem isPolygonMultiplicity_splice {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {P : PolygonVertices m} {Q : PolygonVertices (n + 1)}
    {i : Fin m} {T : Fin (m + 1) → Set (SymmetricProductSpace S d)}
    {x : Fin m → SymmetricProductSpace S d} {y : SymmetricProductSpace S d}
    {T' : Fin (n + 2) → Set (SymmetricProductSpace S d)}
    {w : Fin (n + 1) → SymmetricProductSpace S d}
    {U : Fin (m + n + 1) → Set (SymmetricProductSpace S d)}
    {z : Fin (m + n) → SymmetricProductSpace S d} (h : IsSplice i T x T' w U z) {p : S}
    {ψ : PolygonClass P T x y} {φ : PolygonClass Q T' w (x i)} {k l : ℤ}
    (hψ : IsPolygonMultiplicity p ψ k) (hφ : IsPolygonMultiplicity p φ l) :
    IsPolygonMultiplicity p (splice h ψ φ) (k + l) := by
  obtain ⟨u, hu, rfl, hk⟩ := hψ
  obtain ⟨v, hv, rfl, hl⟩ := hφ
  refine ⟨_, isWhitneyPolygon_spliceMap h ⟨u, hu⟩ ⟨v, hv⟩, rfl, ?_⟩
  -- as a map the spliced polygon is a juxtaposition of two rotated disks
  have hi : Complex.exp ((π / 2 : ℝ) * I) = I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have hv' : IsWhitneyDisk univ univ ((v.comp (rotate (Q.angle 0 - π / 2))) (circlePt (-(π / 2))))
      (x i) (v.comp (rotate (Q.angle 0 - π / 2))) := by
    refine ⟨fun z hz => congrArg _ (Subtype.ext (hz.trans coe_circlePt_neg_pi_div_two.symm)),
      fun z hz => hv.1 _ ?_, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    change Complex.exp ((Q.angle 0 - π / 2 : ℝ) * I) * z = _
    rw [hz]
    nth_rewrite 2 [← hi]
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add, sub_add_cancel]
  have hu' : IsWhitneyDisk univ univ (x i)
      ((u.comp (rotate (P.angle i.succ.castSucc + π / 2))) (circlePt (π / 2)))
      (u.comp (rotate (P.angle i.succ.castSucc + π / 2))) := by
    refine ⟨fun z hz => hu.2.1 i _ ?_,
      fun z hz => congrArg _ (Subtype.ext (hz.trans coe_circlePt_pi_div_two.symm)),
      fun _ _ _ => trivial, fun _ _ _ => trivial⟩
    change Complex.exp ((P.angle i.succ.castSucc + π / 2 : ℝ) * I) * z = _
    rw [hz, ofReal_add, add_mul, Complex.exp_add, hi, mul_assoc, mul_neg, I_mul_I, neg_neg, mul_one]
  have e : spliceMap ⟨u, hu⟩ ⟨v, hv⟩ = juxtaposeDisk ⟨_, hv'⟩ ⟨_, hu'⟩ := by
    refine ContinuousMap.ext fun z => ?_
    change (if (z : ℂ).im ≤ 0 then _ else _) = if (z : ℂ).im ≤ 0 then _ else _
    split_ifs
    · exact congrArg v (Subtype.ext (coe_pinch _ z).1)
    · exact congrArg u (Subtype.ext (coe_pinch _ z).2)
  rw [e, add_comm k l]
  exact JuxtapositionSanity.hasMultiplicity_juxtaposeDisk _ _ (hasMultiplicity_rotate hl _)
    (hasMultiplicity_rotate hk _)

end

end Published2.WhitneyPolygon.SpliceSanity
