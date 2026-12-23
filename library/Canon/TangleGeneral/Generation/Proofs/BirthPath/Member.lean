import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.TangleGeneral.Generation.Proofs.Members.CellMap
import Canon.TangleGeneral.Generation.Proofs.Members.Jets

/-!
# Births along a line with a given turn

Over a family of turns with smooth starts and with a sign, the standard cubic at a smoothly moving
time, run through along the starts and turned over by the sign, is a family of marked curves in
the cell of an extremum. Over the boxes the parameter stays within the inner walls, so on every
proper face the curves have no horizontal point, and in the cell they have a minimum and a maximum
before the time one half, a birth at it and none after it.

## Main definitions

* `TangleGeneral.Generation.BirthPath.intervals`: the intervals of the cell.
* `TangleGeneral.Generation.BirthPath.Data.marked`, `Data.family`: the marked members, and the
  families in the cell.

## Main results

* `TangleGeneral.Generation.BirthPath.Data.hasPoints_marked`, `Data.hasPoints_family`: their
  horizontal points.
* `TangleGeneral.Generation.BirthPath.Data.hasPoints_noPoint_reindex`: none on the faces.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile hasDerivAt_pairProfile iteratedDeriv_pairProfile)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Generation.BirthPath

variable {k l : ℕ}

/-! ### The intervals -/

/-- The distance of the walls from the origin: two in the last direction, three in the one before
and eight in the others. -/
def wall (i : Fin (k + 1)) : ℝ :=
  if i = Fin.last k then 2 else if (i : ℕ) + 1 = k then 3 else 8

/-- The walls are at distance at least two. -/
theorem two_le_wall (i : Fin (k + 1)) : 2 ≤ wall i := by
  unfold wall
  split_ifs <;> norm_num

/-- In the last direction the walls are at distance two. -/
theorem wall_last : wall (Fin.last k) = 2 :=
  if_pos rfl

/-- In the other directions they are at distance at least three. -/
theorem three_le_wall (i : Fin k) : 3 ≤ wall i.castSucc := by
  unfold wall
  rw [if_neg (Fin.castSucc_lt_last i).ne]
  split_ifs <;> norm_num

/-- The intervals of length one beyond the walls. -/
def intervals (k l : ℕ) (i : Fin (k + 1)) : IntSimplex (cellLengths k i) l where
  a j _ := (2 * wall i + 1) * ((j : ℕ) : ℝ) - wall i - 1
  b j _ := (2 * wall i + 1) * ((j : ℕ) : ℝ) - wall i
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := by linarith
  a_mono _ _ h _ := by
    have := two_le_wall i
    gcongr
    exact h
  b_mono _ _ h _ := by
    have := two_le_wall i
    gcongr
    exact h

/-- An interval lies beyond the wall on one of the two sides. -/
theorem le_a_or_b_le (i : Fin (k + 1)) (j : Fin (cellLengths k i + 1)) (s : ExtSimplex l) :
    wall i ≤ (intervals k l i).a j s ∨ (intervals k l i).b j s ≤ -wall i := by
  have hj : (j : ℕ) < 2 := by simpa [cellLengths_eq] using j.isLt
  obtain h | h : (j : ℕ) = 0 ∨ (j : ℕ) = 1 := by omega
  · exact Or.inr (by simp [intervals, h])
  · refine Or.inl (le_of_eq ?_)
    simp only [intervals, h, Nat.cast_one]
    ring

/-- The ends of the box. -/
theorem outer_ends (i : Fin (k + 1)) (s : ExtSimplex l) :
    (intervals k l i).a 0 s = -wall i - 1 ∧
      (intervals k l i).b (Fin.last _) s = wall i + 1 := by
  constructor
  · simp [intervals]
  · simp [intervals, cellLengths_eq]
    ring

/-! ### The cubic -/

/-- Where the cubic is small its variable is small. -/
theorem abs_lt_three_of_pairProfile {t X : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : |pairProfile t X| < 3) : |X| < 3 := by
  rw [abs_lt] at h ⊢
  simp only [pairProfile] at h
  constructor <;> by_contra hX <;>
    nlinarith [mul_nonneg ht.1 (sq_nonneg X), mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg X), ht.1,
      ht.2, sq_nonneg (X - 3), sq_nonneg (X + 3)]

/-- The critical values of the cubics lie within one. -/
theorem abs_pairProfile_le_one {t X : ℝ} (ht : 0 ≤ t) (h : X ^ 2 = 1 - 2 * t) :
    |pairProfile t X| ≤ 1 := by
  have h1 : X ^ 2 ≤ 1 := by linarith
  have hX := abs_le_one_iff_mul_self_le_one.2 (show X * X ≤ 1 by nlinarith)
  rw [show pairProfile t X = -(X ^ 2 * X) by rw [pairProfile, ← h]; ring, abs_neg, abs_mul,
    abs_of_nonneg (sq_nonneg X)]
  exact mul_le_one₀ h1 (abs_nonneg X) hX

/-! ### The families -/

/-- The data of a path of births over a family: turns with signs whose starts are smooth, and a
smooth time in the unit interval. -/
structure Data (k l : ℕ) where
  /-- The turns and signs. -/
  turns : C(ExtSimplex l, Turn 0 k × Bool)
  /-- The starts of the turns are smooth. -/
  smooth_start : ∀ i : Fin k, ExtSimplex.IsSmooth fun s : ExtSimplex l ↦
    ((Turn.start (turns s).1).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i.castSucc)
  /-- The time. -/
  time : (Fin (l + 1) → ℝ) → ℝ
  /-- The time is smooth. -/
  smooth_time : ContDiff ℝ ∞ time
  /-- It lies in the unit interval. -/
  time_mem : ∀ σ, time σ ∈ Icc (0 : ℝ) 1

namespace Data

variable (D : Data k l)

/-- The sign as a number. -/
def sign : ℝ :=
  if (D.turns (ExtSimplex.vertex 0)).2 then 1 else -1

/-- It squares to one. -/
theorem sign_mul_sign : D.sign * D.sign = 1 := by
  unfold sign
  split_ifs <;> norm_num

/-- It does not vanish. -/
theorem sign_ne_zero : D.sign ≠ 0 := fun e ↦ by simpa [e] using D.sign_mul_sign

/-- The sign is constant. -/
theorem sign_eq (s : ExtSimplex l) : D.sign = if (D.turns s).2 then 1 else -1 := by
  have := ExtSimplex.preconnectedSpace l
  rw [sign, show (D.turns (ExtSimplex.vertex 0)).2 = (D.turns s).2 from
    PreconnectedSpace.constant inferInstance (continuous_snd.comp D.turns.continuous)]

/-- The starts as a smooth function. -/
def dir (σ : Fin (l + 1) → ℝ) (i : Fin k) : ℝ :=
  (D.smooth_start i).choose (Member.flat σ)

/-- It is smooth. -/
theorem contDiff_dir : ContDiff ℝ ∞ D.dir := by
  refine contDiff_pi.2 fun i ↦ (D.smooth_start i).choose_spec.1.comp ?_
  refine contDiff_pi.2 fun j ↦ ?_
  cases j using Fin.cases with
  | zero =>
    simp only [Member.flat, Curve.affineChart, Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun i _ ↦ contDiff_apply ℝ ℝ i.succ)
  | succ j =>
    simp only [Member.flat, Curve.affineChart, Fin.cons_succ]
    exact contDiff_apply ℝ ℝ j.succ

/-- Over the extended simplex it is the start. -/
theorem dir_val (s : ExtSimplex l) (i : Fin k) : D.dir s.1 i =
    ((Turn.start (D.turns s).1).1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))
      (Sum.inr i.castSucc) := by
  rw [dir, show Member.flat s.1 = s.1 from Curve.affineChart_succ s]
  exact (D.smooth_start i).choose_spec.2 s

/-- The horizontal coordinates of the starts are at most one. -/
theorem abs_dir_le (s : ExtSimplex l) (i : Fin k) : |D.dir s.1 i| ≤ 1 := by
  rw [D.dir_val]
  exact (PiLp.norm_apply_le _ _).trans
    (mem_sphere_zero_iff_norm.1 (Turn.start (D.turns s).1).1.2).le

/-- The member of the data. -/
def member : Member k l :=
  Member.ofTurn D.dir D.contDiff_dir (fun q ↦ D.sign * pairProfile (D.time q.2) q.1)
    (contDiff_const.mul (by
      have := D.smooth_time
      unfold pairProfile
      fun_prop))
    ((ContinuousMap.mk Prod.fst continuous_fst).comp D.turns) fun s i ↦ (D.dir_val s i).symm

/-- The slope of the member. -/
theorem slope_member (q : ℝ × (Fin (l + 1) → ℝ)) : D.member.slope q =
    D.sign * (3 * q.1 ^ 2 / 2 - 3 * (1 - 2 * D.time q.2) / 2) := by
  have h₂ : HasDerivAt (fun t ↦ D.member.height (t, q.2))
      (fderiv ℝ D.member.height q (1, 0)) q.1 :=
    HasFDerivAt.comp_hasDerivAt q.1 (f := fun t : ℝ ↦ (t, q.2))
      (D.member.smooth_height.differentiable (by simp) q).hasFDerivAt
      ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h₂.unique ((hasDerivAt_pairProfile (D.time q.2) q.1).const_mul D.sign)

/-- At a horizontal time the square of the variable is one less twice the time of the path. -/
theorem slope_member_eq_zero_iff (τ : ℝ) (σ : Fin (l + 1) → ℝ) :
    D.member.slope (τ, σ) = 0 ↔ τ ^ 2 = 1 - 2 * D.time σ := by
  rw [slope_member, mul_eq_zero, or_iff_right D.sign_ne_zero]
  constructor <;> intro h <;> linarith

/-- The sign has absolute value one. -/
theorem abs_sign : |D.sign| = 1 := by
  unfold sign
  split_ifs <;> simp

/-- A point of the curve in the box has a small variable. -/
theorem abs_lt_three {τ : ℝ} {s : ExtSimplex l}
    (h : (D.member.curve.path (τ, s.1), s) ∈ boxFamily (intervals k l)) : |τ| < 3 := by
  have e := h (Fin.last k)
  simp only [Member.curve_path_last, outer_ends, wall_last] at e
  refine abs_lt_three_of_pairProfile (D.time_mem s.1) ?_
  have he : |D.sign * pairProfile (D.time s.1) τ| < 3 := by
    change |D.member.height (τ, s.1)| < 3
    exact abs_lt.2 ⟨by linarith [e.1], by linarith [e.2]⟩
  rwa [abs_mul, D.abs_sign, one_mul] at he

/-- In the box the horizontal coordinates stay within three. -/
theorem abs_path_lt_three {τ : ℝ} {s : ExtSimplex l}
    (h : (D.member.curve.path (τ, s.1), s) ∈ boxFamily (intervals k l)) (i : Fin k) :
    |τ * D.dir s.1 i| < 3 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg τ) (D.abs_dir_le s i)).trans_lt (D.abs_lt_three h)

/-- The critical values lie within one. -/
theorem abs_height_le_one {τ : ℝ} {s : ExtSimplex l} (h : D.member.slope (τ, s.1) = 0) :
    |D.member.height (τ, s.1)| ≤ 1 := by
  change |D.sign * pairProfile (D.time s.1) τ| ≤ 1
  rw [abs_mul, D.abs_sign, one_mul]
  exact abs_pairProfile_le_one (D.time_mem s.1).1 ((D.slope_member_eq_zero_iff τ s.1).1 h)

/-- The member is placed in the cell. -/
theorem isPlaced : D.member.curve.IsPlaced (intervals k l) := by
  refine Member.isPlaced_curve _ (fun τ s hbox i j ↦ ?_) fun τ s hbox e j ↦ ?_
  · have h := abs_lt.1 (D.abs_path_lt_three hbox i)
    have hw := three_le_wall i
    change τ * D.dir s.1 i < _ ∨ _ < τ * D.dir s.1 i
    rcases le_a_or_b_le (l := l) i.castSucc j s with h' | h'
    · left; linarith
    · right; linarith
  · have h := abs_le.1 (D.abs_height_le_one e)
    rcases le_a_or_b_le (l := l) (Fin.last k) j s with h' | h' <;> rw [wall_last] at h'
    · left; linarith
    · right; linarith

variable {kk : Fin (k + 1) → ℕ} {I : ∀ i, IntSimplex (kk i) l} (hI : D.member.curve.IsPlaced I)

/-- The member as marked curves on intervals where it is placed: the label of a point is the
start with the sign. -/
def marked : MarkedSimplex kk l where
  toTangSimplex := D.member.curve.tangle hI
  mark := ⟨fun q ↦ D.sign • Fin.snoc (α := fun _ ↦ ℝ) (D.dir q.1.2.1) 0, by
    refine continuous_pi fun i ↦ ?_
    cases i using Fin.lastCases with
    | cast i =>
      simp only [Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul]
      exact continuous_const.mul ((continuous_apply i).comp (D.contDiff_dir.continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))))
    | last => simpa using continuous_const⟩

/-- **The marked family** of the cell. -/
def family : MarkedSimplex (cellLengths k) l :=
  D.marked D.isPlaced

/-- Equal intervals give equal marked members. -/
theorem marked_congr {I' : ∀ i, IntSimplex (kk i) l} (e : I = I')
    (hI' : D.member.curve.IsPlaced I') : D.marked hI = D.marked hI' := by
  subst e
  rfl

/-- **Selecting intervals of the marked members.** -/
theorem marked_reindex {kk' : Fin (k + 1) → ℕ} (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1))
    (hI' : D.member.curve.IsPlaced fun i ↦ (I i).reindex (g i)) :
    (D.marked hI).reindex g = D.marked hI' :=
  MarkedSimplex.ext_mark (D.member.curve.tangle_reindex hI g) fun _ _ _ ↦ rfl

/-- At a horizontal point of a marked member the variable is critical and the derivatives of the
height along the curve are those of the cubic with the sign. -/
theorem jets {x : Total 0 (k + 1) l} (hx : x ∈ (D.marked hI).M)
    (hh : IsHorizontal (D.marked hI).M x) :
    ∃ (τ : ℝ) (c : ℝ → Fin (k + 1) → ℝ), x.2.1 = D.member.curve.path (τ, x.2.2.1) ∧
      τ ^ 2 = 1 - 2 * D.time x.2.2.1 ∧ IsCurveAt (D.marked hI).M x c ∧
      heightDeriv c 2 = D.sign * (3 * τ) ∧ heightDeriv c 3 = D.sign * 3 ∧
      ∃ a > 0, (D.marked hI).markAt hx ⬝ᵥ deriv c 0 = D.sign * a := by
  let C := D.member.curve
  let τ := C.coord (x.2.1, x.2.2.1)
  have hv : C.velocity (τ, x.2.2.1) (Fin.last k) = 0 := (C.isHorizontal_iff hI hx).1 hh
  have hd : deriv (C.parameterAt x) 0 = C.velocity (τ, x.2.2.1) := by
    have hg : HasDerivAt (fun t : ℝ ↦ ((τ + t, x.2.2.1) : ℝ × (Fin (l + 1) → ℝ))) (1, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const 0 x.2.2.1)
    rw [← C.fderiv_path τ x.2.2]
    exact ((C.smooth_path.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg
      (by simp)).deriv
  have hj : ∀ j, heightDeriv (C.parameterAt x) j =
      D.sign * iteratedDeriv j (pairProfile (D.time x.2.2.1)) τ := fun j ↦ by
    rw [C.heightDeriv_parameterAt, ← iteratedDeriv_const_mul_field]
    congr 1
    funext t
    exact D.member.curve_path_last (t, x.2.2.1)
  obtain ⟨-, h2, h3⟩ := iteratedDeriv_pairProfile (D.time x.2.2.1) τ
  refine ⟨τ, C.parameterAt x, hx.2, (D.slope_member_eq_zero_iff τ _).1
    ((D.member.curve_velocity_last _).symm.trans hv), C.isCurveAt hI hx,
    by rw [hj, h2], by rw [hj, h3], D.dir x.2.2.1 ⬝ᵥ D.dir x.2.2.1, ?_, ?_⟩
  · exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      (D.member.dotProduct_dir_ne_zero x.2.2).symm
  · rw [hd]
    change (D.sign • Fin.snoc (α := fun _ ↦ ℝ) (D.dir x.2.2.1) 0) ⬝ᵥ _ = _
    simp [C, Member.curve, dotProduct, Fin.sum_univ_castSucc, member, Member.ofTurn, Finset.mul_sum,
      mul_assoc]

/-- **The classes of the horizontal points**: with the sign times the variable positive they are
minima, negative marked maxima, and zero births. -/
theorem hasPoints_marked (P : PointCondition k)
    (h : ∀ (s : ExtSimplex l) (τ : ℝ), (D.member.curve.path (τ, s.1), s) ∈ boxFamily I →
      τ ^ 2 = 1 - 2 * D.time s.1 → ∀ (M : Set (Total 0 (k + 1) l)) x w,
        (0 < D.sign * τ → IsMinimum M x) → (D.sign * τ < 0 → IsMaximum M x w) →
          (D.sign * τ = 0 → IsBirth M x w) → P M x w) :
    (D.marked hI).HasPoints P := fun x hx hh ↦ by
  obtain ⟨τ, c, hp, hτ, hc, h2, h3, a, ha, hw⟩ := D.jets hI hx hh
  refine h x.2.2 τ (hp ▸ hx.1) hτ _ _ _ (fun h' ↦ ?_) (fun h' ↦ ?_) fun h' ↦ ?_
  · exact ⟨hh, c, hc, by rw [h2]; linarith⟩
  · refine ⟨hh, c, hc, by rw [h2]; linarith, ?_⟩
    rw [hw]
    exact mul_ne_zero D.sign_ne_zero ha.ne'
  · refine ⟨hh, c, hc, by rw [h2]; linarith, ?_⟩
    rw [h3, hw]
    nlinarith [D.sign_mul_sign]

/-- **The horizontal points are extrema and births.** -/
theorem hasPoints_family : D.family.HasPoints framedPoint :=
  D.hasPoints_marked D.isPlaced framedPoint fun _ τ _ _ _ _ _ hmin hmax hbirth ↦ by
    rcases lt_trichotomy (D.sign * τ) 0 with h | h | h
    · exact Or.inr (Or.inl (hmax h))
    · exact Or.inr (Or.inr (hbirth h))
    · exact Or.inl (hmin h)

/-- **When the time avoids one half there are only extrema.** -/
theorem hasPoints_extremum (h : ∀ s : ExtSimplex l, D.time s.1 ≠ 1 / 2) :
    D.family.HasPoints extremumPoint := fun x hx hh ↦ by
  obtain ⟨τ, c, -, hτ, hc, h2, -, -⟩ := D.jets D.isPlaced hx hh
  rcases D.hasPoints_family x hx hh with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · refine absurd (h'.pos D.family.toPBordSimplex hx hc).1 ?_
    rw [h2]
    refine mul_ne_zero D.sign_ne_zero (mul_ne_zero (by norm_num) fun e ↦ h x.2.2 ?_)
    rw [e] at hτ
    linarith

/-- After the time one half there is no horizontal point. -/
theorem hasPoints_noPoint (h : ∀ s : ExtSimplex l, 1 / 2 < D.time s.1) :
    D.family.HasPoints noPoint := fun x hx hh ↦ by
  obtain ⟨τ, c, -, hτ, -⟩ := D.jets D.isPlaced hx hh
  nlinarith [h x.2.2, sq_nonneg τ]

/-- **On a face there is no horizontal point.** -/
theorem hasPoints_noPoint_reindex {K : Fin (k + 1) → ℕ}
    (g : ∀ i, Fin (K i + 1) →o Fin (cellLengths k i + 1))
    (hg : ∃ i, ¬ Function.Surjective (g i)) :
    (D.family.reindex g).HasPoints noPoint := fun x hx hh ↦ by
  obtain ⟨i, hi⟩ := hg
  replace hh : IsHorizontal D.family.M x := (isHorizontal_inter_iff _ hx.2).1 hh
  obtain ⟨τ, c, hp, hτ, -⟩ := D.jets D.isPlaced hx.1 hh
  have hbox : (D.member.curve.path (τ, x.2.2.1), x.2.2) ∈ boxFamily (intervals k l) :=
    hp ▸ hx.1.1
  have hface := hx.2 i
  have hconst : g i 0 = g i (Fin.last _) := by
    refine Fin.ext (by_contra fun hne ↦ hi fun y ↦ ?_)
    have h₁ := (g i 0).isLt
    have h₂ := (g i (Fin.last _)).isLt
    have h₃ := y.isLt
    have h₄ : (g i 0 : ℕ) ≤ g i (Fin.last _) := (g i).monotone (Fin.zero_le _)
    have h₅ := cellLengths_eq i
    rcases (show (y : ℕ) = g i 0 ∨ (y : ℕ) = g i (Fin.last _) by omega) with h | h
    exacts [⟨_, Fin.ext h.symm⟩, ⟨_, Fin.ext h.symm⟩]
  replace hface : x.2.1 i ∈ Ioo ((intervals k l i).a (g i 0) x.2.2)
      ((intervals k l i).b (g i (Fin.last _)) x.2.2) := hface
  rw [← hconst] at hface
  suffices hsmall : |x.2.1 i| < wall i by
    rw [abs_lt] at hsmall
    rcases le_a_or_b_le (l := l) i (g i 0) x.2.2 with h' | h'
    · exact absurd hface.1 (by linarith)
    · exact absurd hface.2 (by linarith)
  cases i using Fin.lastCases with
  | cast i =>
    refine lt_of_lt_of_le ?_ (three_le_wall i)
    rw [hp, Member.curve_path_castSucc]
    exact D.abs_path_lt_three hbox i
  | last =>
    rw [wall_last, hp, Member.curve_path_last]
    exact (D.abs_height_le_one ((D.slope_member_eq_zero_iff τ _).2 hτ)).trans_lt one_lt_two

/-- **Over the whole cell a birth at one half stays.** -/
theorem not_hasPoints_extremum_reindex {K : Fin (k + 1) → ℕ}
    (g : ∀ i, Fin (K i + 1) →o Fin (cellLengths k i + 1)) (hg : ∀ i, Function.Surjective (g i))
    {s : ExtSimplex l} (hs : D.time s.1 = 1 / 2) :
    ¬ (D.family.reindex g).HasPoints extremumPoint := fun h ↦ by
  let y : Fin (k + 1) → ℝ := D.member.curve.path (0, s.1)
  have hy : y = 0 := funext fun i ↦ by
    cases i using Fin.lastCases <;>
      simp [y, member, Member.ofTurn, pairProfile]
  have hbox : ∀ {K : Fin (k + 1) → ℕ} (g : ∀ i, Fin (K i + 1) →o Fin (cellLengths k i + 1)),
      (∀ i, Function.Surjective (g i)) →
      (y, s) ∈ boxFamily fun i ↦ (intervals k l i).reindex (g i) := fun g hg i ↦ by
    obtain ⟨p, hp⟩ := hg i 0
    obtain ⟨q, hq⟩ := hg i (Fin.last _)
    have h₀ : g i 0 = 0 := le_antisymm (hp ▸ (g i).monotone (Fin.zero_le p)) (Fin.zero_le _)
    have h₁ : g i (Fin.last _) = Fin.last _ :=
      le_antisymm (Fin.le_last _) (hq ▸ (g i).monotone (Fin.le_last q))
    have := two_le_wall i
    dsimp only [IntSimplex.reindex]
    rw [h₀, h₁, (outer_ends i s).1, (outer_ends i s).2, hy]
    constructor <;> simp only [Pi.zero_apply] <;> linarith
  let x : Total 0 (k + 1) l := (0, y, s)
  have hx : x ∈ D.family.M := D.member.curve.mem_carrier_iff.2
    ⟨hbox (fun _ ↦ OrderHom.id) (fun _ ↦ Function.surjective_id), 0, rfl⟩
  have hcoord : D.member.curve.coord (x.2.1, x.2.2.1) = 0 := D.member.curve.coord_path 0 s
  have hv : D.member.slope (0, s.1) = 0 := (D.slope_member_eq_zero_iff 0 s.1).2 (by
    rw [hs]; norm_num)
  have hh : IsHorizontal D.family.M x := (D.member.curve.isHorizontal_iff D.isPlaced hx).2 (by
    rw [hcoord, Member.curve_velocity_last]; exact hv)
  obtain ⟨τ, c, hp, hτ, hc, h2, h3, a, ha, hw⟩ := D.jets D.isPlaced hx hh
  rw [show τ = 0 by
    rw [hs, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, sq_eq_zero_iff] at hτ
    exact hτ, mul_zero, mul_zero] at h2
  have hc' := (isCurveAt_inter_iff (M := D.family.M)
    (fun i ↦ (intervals k l i).reindex (g i)) (hbox g hg)).2 hc
  rcases h x ⟨hx, hbox g hg⟩ ((isHorizontal_inter_iff _ (hbox g hg)).2 hh) with h' | h'
  · exact absurd (h'.pos (D.family.reindex g).toPBordSimplex ⟨hx, hbox g hg⟩ hc') (by simp [h2])
  · exact absurd (h'.neg (D.family.reindex g).toPBordSimplex ⟨hx, hbox g hg⟩ hc').1
      (by simp [h2])

end Data

end TangleGeneral.Generation.BirthPath
