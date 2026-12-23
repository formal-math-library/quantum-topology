/-
The lifted end of the figure-eight knot complement.
-/
import Canon.Knot.Complement
import Canon.Knot.Framing
import Canon.Lemmas.Knot.TubeTopology
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.FillingMap
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.HighPoints

/-!
# The lifted end of the complement

Let a structure on the complement of a knot have the group of the deformed gauges.  The polar
coordinates of a tube lift to hyperbolic space; deep in the tube the lift is high over infinity,
so the two periods of the coordinates act by lattice shifts, and these exhaust the lattice.

## Main definitions

* `WRT.FigureEightAsymptotics.polarTube`: the polar coordinates, in turns, of a tube.

## Main results

* `WRT.FigureEightAsymptotics.exists_endPeriods`: the lift, its periods and its climbing.
* `WRT.FigureEightAsymptotics.exists_forall_proj_mem_tube`: high points project into small tubes.
* `WRT.FigureEightAsymptotics.surjective_endPeriods`: the periods exhaust the lattice.
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff MatrixGroups

namespace WRT.FigureEightAsymptotics

open Hyperbolic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S₀ : CompleteStructure ↥K.complement}

/-- A point of a tube of a knot off its core, in the complement of the knot. -/
theorem tube_apply_mem_complement (T : Knot.Tube K) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T 0 (t, w) ∈ K.complement := by
  rw [Knot.Link.mem_complement]
  exact fun i s => fun h => T.apply_notMem_range 0 t hw ⟨s, Subsingleton.elim i 0 ▸ h⟩

/-- The polar coordinates of a tube, in turns: `(a, b + i r)` goes to the point with circle
coordinate `2π a` and disc coordinate `exp (2π i (b + i r))`. -/
def polarTube (T : Knot.Tube K) : C(ℝ × ℂ, ↥K.complement) :=
  ⟨fun y => ⟨T 0 (2 * Real.pi * y.1, Complex.exp (2 * Real.pi * Complex.I * y.2)),
    tube_apply_mem_complement T _ (Complex.exp_ne_zero _)⟩,
    Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _⟩

/-- The modulus of the disc coordinate. -/
theorem norm_polarTube (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  simp [Complex.norm_exp]

/-- The disc coordinate is small exactly deep down. -/
theorem norm_polarTube_lt_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ < r ↔ -Real.log r / (2 * Real.pi) < z.im := by
  rw [norm_polarTube, ← Real.lt_log_iff_exp_lt hr, div_lt_iff₀ Real.two_pi_pos]
  constructor <;> intro h <;> linarith

/-- Two points have the same image exactly when they differ by whole turns. -/
theorem polarTube_eq_iff (T : Knot.Tube K) {y y' : ℝ × ℂ} :
    polarTube T y = polarTube T y' ↔ ∃ n k : ℤ, y' = y + ((n : ℝ), (k : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · intro h
    obtain ⟨-, hw, n, hn⟩ := T.apply_eq_iff.1 (congrArg Subtype.val h)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    refine ⟨-n, -k, Prod.ext ?_ ?_⟩
    · push_cast
      show y'.1 = y.1 + -(n : ℝ)
      nlinarith [Real.pi_pos]
    · show y'.2 = y.2 + ((-k : ℤ) : ℂ)
      push_cast
      refine mul_left_cancel₀
        (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) ?_
      linear_combination -hk
  · rintro ⟨n, k, rfl⟩
    refine Subtype.ext (T.apply_eq_iff.2 ⟨rfl, ?_, -n, ?_⟩)
    · refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
      push_cast
      simp
      ring
    · push_cast
      simp
      ring

/-- The projection does not see the group. -/
theorem proj_smul_eq (hΓ : S₀.Γ = complementGroup) (x : complementGroup) (q : UpperHalfSpace) :
    S₀.proj (x • q) = S₀.proj q :=
  S₀.proj_apply_of_mem (by rw [hΓ]; exact x.2) q

/-- Points with one projection differ by an element of the group. -/
theorem exists_smul_eq_of_proj_eq (hΓ : S₀.Γ = complementGroup) {p q : UpperHalfSpace}
    (h : S₀.proj p = S₀.proj q) : ∃ x : complementGroup, x • p = q := by
  obtain ⟨γ, hγ, he⟩ := S₀.proj_eq_iff_exists_mem.1 h
  exact ⟨⟨γ, hΓ ▸ hγ⟩, he⟩

/-- The group acts freely. -/
theorem eq_of_smul_eq (hΓ : S₀.Γ = complementGroup) {x x' : complementGroup} {q : UpperHalfSpace}
    (h : x • q = x' • q) : x = x' := by
  have h1 : (x'⁻¹ * x) • q = q := by rw [mul_smul, h, inv_smul_smul]
  exact (inv_mul_eq_one.1 (Subtype.ext (S₀.free _ (by rw [hΓ]; exact (x'⁻¹ * x).2) q h1))).symm

/-- A compact subset of the complement stays away from the core. -/
theorem exists_radius_le (T : Knot.Tube K) {C : Set ↥K.complement} (hC : IsCompact C) :
    ∃ r > 0, ∀ t w, T 0 (t, w) ∈ Subtype.val '' C → r ≤ ‖w‖ := by
  set B := (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) 1) ∩ T 0 ⁻¹' (Subtype.val '' C)
  have hB : IsCompact B := (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    ((hC.image continuous_subtype_val).isClosed.preimage (T.continuous 0))
  have hpos : ∀ q ∈ B, 0 < ‖q.2‖ := fun q hq => norm_pos_iff.2 fun h0 => by
    obtain ⟨x, -, hx⟩ := hq.2
    have hx' := x.2
    rw [Knot.Link.mem_complement] at hx'
    refine hx' 0 q.1 ?_
    rw [hx, ← T.core 0 q.1, ← h0]
  obtain ⟨r, hr, hr1, hBr⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ q ∈ B, r ≤ ‖q.2‖ := by
    rcases B.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, le_rfl, fun q hq => by simp [he] at hq⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hB.exists_isMinOn hne continuous_snd.norm.continuousOn
      exact ⟨min ‖q₀.2‖ 1, lt_min (hpos q₀ hq₀) one_pos, min_le_right _ _,
        fun q hq => (min_le_left _ _).trans (hmin hq)⟩
  refine ⟨r, hr, fun t w h => ?_⟩
  by_contra hw
  set s := toIcoMod Real.two_pi_pos 0 t
  have hs : s ∈ Icc 0 (2 * Real.pi) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hst : T 0 (t, w) = T 0 (s, w) := T.apply_eq_iff.2 ⟨rfl, rfl, toIcoDiv Real.two_pi_pos 0 t,
    by rw [← zsmul_eq_mul, self_sub_toIcoMod]⟩
  exact hw (hBr (s, w) ⟨⟨hs, mem_closedBall_zero_iff.2 ((not_le.1 hw).le.trans hr1)⟩,
    show T 0 (s, w) ∈ _ by rwa [← hst]⟩)

/-- Deep in the tube every lift has a high translate. -/
theorem exists_forall_exists_lt_t (T : Knot.Tube K) (hΓ : S₀.Γ = complementGroup) {H : ℝ}
    (hH : 0 ≤ H) : ∃ R, ∀ (y : ℝ × ℂ) (q : UpperHalfSpace), R < y.2.im →
      S₀.proj q = polarTube T y → ∃ x : complementGroup, H < (x • q).t := by
  obtain ⟨C, hC, hcov⟩ := exists_compact_core_complementGroup hH
  obtain ⟨r, hr, hCr⟩ := exists_radius_le T
    (hC.image (S₀.proj_isQuotientCoveringMap.isCoveringMap.continuous))
  refine ⟨-Real.log r / (2 * Real.pi), fun y q hy hq => (hcov q).resolve_left ?_⟩
  rintro ⟨x, hx⟩
  refine not_le.2 ((norm_polarTube_lt_iff hr y.2).2 hy)
    (hCr (2 * Real.pi * y.1) _ ⟨_, ⟨x • q, hx, rfl⟩, ?_⟩)
  rw [proj_smul_eq hΓ, hq]
  rfl

/-- The region deep in the tube is connected. -/
theorem isPreconnected_deep (R : ℝ) : IsPreconnected {y : ℝ × ℂ | R < y.2.im} := by
  refine Convex.isPreconnected ?_
  exact (convex_halfSpace_im_gt R).linear_preimage (LinearMap.snd ℝ ℝ ℂ)

/-- **The lifted end**: deep in the tube a lift of the polar coordinates is high, and its periods
are lattice shifts. -/
theorem exists_endPeriods (T : Knot.Tube K) (hΓ : S₀.Γ = complementGroup) :
    ∃ (Q : C(ℝ × ℂ, UpperHalfSpace)) (δ : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ)),
      (∀ y, S₀.proj (Q y) = polarTube T y) ∧
      (∀ H, ∃ R, ∀ y : ℝ × ℂ, R < y.2.im → H < (Q y).t) ∧
      ∀ (n k : ℤ) y, Q (y + ((n : ℝ), (k : ℂ))) =
        latticeShift (δ (Multiplicative.ofAdd (n, k))) • Q y := by
  have hc := S₀.proj_isQuotientCoveringMap.isCoveringMap
  obtain ⟨p₀, hp₀⟩ := S₀.proj_surj (polarTube T 0)
  obtain ⟨Q₀, ⟨-, hQ₀⟩, -⟩ := hc.existsUnique_continuousMap_lifts (polarTube T) 0 p₀ hp₀
  have hQ₀' : ∀ y, S₀.proj (Q₀ y) = polarTube T y := congrFun hQ₀
  obtain ⟨R, hR⟩ := exists_forall_exists_lt_t T hΓ (show (0 : ℝ) ≤ 2 by norm_num)
  set A : ℝ × ℂ := (0, ((R + 1 : ℝ) : ℂ) * Complex.I)
  have hA : R < A.2.im := by simp [A]
  obtain ⟨x₀, hx₀⟩ := hR A (Q₀ A) hA (hQ₀' A)
  -- one translate is high on the whole deep region
  have hhigh : ∀ y : ℝ × ℂ, R < y.2.im → 2 < (x₀ • Q₀ y).t := by
    have hU : ∀ x : complementGroup, IsOpen {y | 2 < (x • Q₀ y).t} := fun x =>
      isOpen_lt continuous_const
        ((continuous_snd.comp UpperHalfSpace.continuous_coords).comp
        (x.1.continuous.comp Q₀.continuous))
    have hsame : ∀ (x x' : complementGroup) y, 2 < (x • Q₀ y).t → 2 < (x' • Q₀ y).t →
        ∀ y', (x' • Q₀ y').t = (x • Q₀ y').t := fun x x' y h h' y' => by
      obtain ⟨v, hv⟩ := exists_latticeShift_of_height (x := x' * x⁻¹) (q := x • Q₀ y)
        (one_lt_two.trans h) (by rw [mul_smul, inv_smul_smul]; exact one_lt_two.trans h')
      rw [show x' • Q₀ y' = (x' * x⁻¹) • x • Q₀ y' by rw [mul_smul, inv_smul_smul], hv,
        latticeShift_smul_t]
    intro y hy
    by_contra hne
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_deep R {y | 2 < (x₀ • Q₀ y).t}
      (⋃ x ∈ {x : complementGroup | ¬ 2 < (x • Q₀ A).t}, {y | 2 < (x • Q₀ y).t}) (hU x₀)
      (isOpen_biUnion fun x _ => hU x)
      (fun z hz => by
        obtain ⟨x, hx⟩ := hR z (Q₀ z) hz (hQ₀' z)
        by_cases hxA : 2 < (x • Q₀ A).t
        · exact .inl (show (2 : ℝ) < _ from hsame x₀ x A hx₀ hxA z ▸ hx)
        · exact .inr (mem_iUnion₂.2 ⟨x, hxA, hx⟩))
      ⟨A, hA, hx₀⟩ ⟨y, hy, by
        obtain ⟨x, hx⟩ := hR y (Q₀ y) hy (hQ₀' y)
        exact mem_iUnion₂.2 ⟨x, fun hxA => hne (hsame x₀ x A hx₀ hxA y ▸ hx), hx⟩⟩
    obtain ⟨x, hxA, hx⟩ := mem_iUnion₂.1 hz2
    exact hxA (lt_of_lt_of_eq hx₀ (hsame x₀ x z hz1 hx A).symm)
  set Q : C(ℝ × ℂ, UpperHalfSpace) :=
    ⟨fun y => x₀ • Q₀ y, x₀.1.continuous.comp Q₀.continuous⟩
  have hQ : ∀ y, S₀.proj (Q y) = polarTube T y := fun y =>
    (proj_smul_eq hΓ x₀ _).trans (hQ₀' y)
  -- climbing
  have hclimb : ∀ H, ∃ R', ∀ y : ℝ × ℂ, R' < y.2.im → H < (Q y).t := fun H => by
    obtain ⟨R', hR'⟩ := exists_forall_exists_lt_t T hΓ
      (show (0 : ℝ) ≤ max H 2 from le_max_of_le_right two_pos.le)
    refine ⟨max R R', fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hR' y (Q y) ((le_max_right _ _).trans_lt hy) (hQ y)
    obtain ⟨v, rfl⟩ := exists_latticeShift_of_height
      (one_lt_two.trans (hhigh y ((le_max_left _ _).trans_lt hy)))
      (one_lt_two.trans ((le_max_right H 2).trans_lt hx))
    rw [latticeShift_smul_t] at hx
    exact (le_max_left H 2).trans_lt hx
  -- the periods
  have hper : ∀ n : ℤ × ℤ, ∃ v, ∀ y,
      Q (y + ((n.1 : ℝ), (n.2 : ℂ))) = latticeShift v • Q y := fun n => by
    set c : ℝ × ℂ := ((n.1 : ℝ), (n.2 : ℂ))
    have hP : ∀ y, polarTube T (y + c) = polarTube T y := fun y =>
      ((polarTube_eq_iff T).2 ⟨n.1, n.2, rfl⟩).symm
    obtain ⟨x, hx⟩ := exists_smul_eq_of_proj_eq hΓ
      (((hQ A).trans (hP A).symm).trans (hQ (A + c)).symm)
    have hAc : R < (A + c).2.im := by simpa [c] using hA
    obtain ⟨v, rfl⟩ := exists_latticeShift_of_height (one_lt_two.trans (hhigh A hA))
      (show 1 < (x • Q A).t from hx.symm ▸ one_lt_two.trans (hhigh (A + c) hAc))
    refine ⟨v, congrFun (hc.eq_of_comp_eq (Q.continuous.comp (continuous_add_const c))
      ((latticeShift v).1.continuous.comp Q.continuous) (funext fun y => ?_) A hx.symm)⟩
    show S₀.proj (Q (y + c)) = S₀.proj (latticeShift v • Q y)
    rw [proj_smul_eq hΓ, hQ, hQ, hP]
  choose e he using hper
  refine ⟨Q, MonoidHom.mk' (fun n : Multiplicative (ℤ × ℤ) => e n.toAdd) fun m m' =>
    latticeShift_injective (eq_of_smul_eq hΓ (q := Q 0) ?_), hQ, hclimb, fun n k y => he (n, k) y⟩
  rw [toAdd_mul, map_mul, mul_smul, ← he, ← he, ← he]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp [add_comm]

/-- High points project into small tubes about the knot. -/
theorem exists_forall_proj_mem_tube (T : Knot.Tube K) (hΓ : S₀.Γ = complementGroup) {ε : ℝ}
    (hε : 0 < ε) : ∃ H, ∀ q : UpperHalfSpace, H < q.t →
      ∃ t w, w ≠ 0 ∧ ‖w‖ < ε ∧ (S₀.proj q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (t, w) := by
  obtain ⟨H, hH⟩ := exists_forall_lt_t_mem_tube T S₀ (one_ne_zero (α := ℂ))
    (m := ⟨(latticeShift (Multiplicative.ofAdd (1, 0))).1, by rw [hΓ]; exact SetLike.coe_mem _⟩)
    (fun p => by
      show (latticeShift (Multiplicative.ofAdd (1, 0))).1 p = _
      rw [coe_latticeShift]
      refine UpperHalfSpace.ext ?_ ?_ <;> simp [translation_apply_z, translation_apply_t,
        UpperHalfSpace.shift, add_comm]) hε
  refine ⟨H, fun q hq => ?_⟩
  obtain ⟨i, t, w, hw, hwε, he⟩ := hH q hq
  exact ⟨t, w, hw, hwε, Subsingleton.elim i 0 ▸ he.symm⟩

/-- **The periods exhaust the lattice.** -/
theorem surjective_endPeriods (T : Knot.Tube K) (hΓ : S₀.Γ = complementGroup)
    {Q : C(ℝ × ℂ, UpperHalfSpace)}
    {δ : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ)}
    (hQ : ∀ y, S₀.proj (Q y) = polarTube T y)
    (hclimb : ∀ H, ∃ R, ∀ y : ℝ × ℂ, R < y.2.im → H < (Q y).t)
    (hper : ∀ (n k : ℤ) y, Q (y + ((n : ℝ), (k : ℂ))) =
      latticeShift (δ (Multiplicative.ofAdd (n, k))) • Q y) : Function.Surjective δ := by
  have hopen : IsOpenMap Q := by
    have hloc := S₀.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
    have hP : IsOpenMap (polarTube T) := by
      have hmk : IsOpenMap fun y : ℝ × ℂ =>
          T 0 (2 * Real.pi * y.1, Complex.exp (2 * Real.pi * Complex.I * y.2)) :=
        (T.isOpenMap 0).comp (IsOpenMap.prodMap
          (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap
          (Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ (2 * Real.pi * Complex.I)
            (by simp [Real.pi_ne_zero])).isOpenMap))
      intro s hs
      rw [isOpen_induced_iff]
      exact ⟨_, hmk s hs, Subset.antisymm (fun x hx => by
        obtain ⟨y, hy, he⟩ := hx
        exact ⟨y, hy, Subtype.ext he⟩) (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩)⟩
    intro s hs
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, hye, he⟩ := hloc (Q y)
    have hopn := hP _ (hs.inter (e.open_source.preimage Q.continuous))
    refine mem_of_superset ((e.open_source.inter
      (hopn.preimage hloc.continuous)).mem_nhds ⟨hye, y, ⟨hy, hye⟩, (hQ y).symm⟩) ?_
    rintro z ⟨hz, y', ⟨hy', hy'e⟩, hz'⟩
    refine ⟨y', hy', e.injOn hy'e hz ?_⟩
    rw [← he]
    exact (hQ y').trans hz'
  obtain ⟨R, hR⟩ := hclimb 2
  obtain ⟨H₁, hH₁⟩ := exists_forall_proj_mem_tube T hΓ (Real.exp_pos (-(2 * Real.pi * R)))
  set H := max H₁ 2
  have hHpos : 0 < H := lt_max_of_lt_right two_pos
  set deep := {y : ℝ × ℂ | R < y.2.im}
  set O : Multiplicative (ℤ × ℤ) → Set UpperHalfSpace := fun v =>
    (fun q => latticeShift v • q) '' (Q '' deep)
  have hO : ∀ v, IsOpen (O v) := fun v =>
    ((latticeShift v).1.toHomeomorph.isOpenMap _ (hopen _
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))))
  have hcov : ∀ q : UpperHalfSpace, H < q.t → ∃ v, q ∈ O v := fun q hq => by
    obtain ⟨t, w, hw, hwε, he⟩ := hH₁ q ((le_max_left _ _).trans_lt hq)
    set y : ℝ × ℂ := (t / (2 * Real.pi), Complex.log w / (2 * Real.pi * Complex.I))
    have hexp : Complex.exp (2 * Real.pi * Complex.I * y.2) = w := by
      rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), Complex.exp_log hw]
    have hy : y ∈ deep := by
      have := (norm_polarTube_lt_iff (Real.exp_pos (-(2 * Real.pi * R))) y.2).1 (hexp ▸ hwε)
      rwa [Real.log_exp, neg_neg, mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at this
    have hproj : S₀.proj (Q y) = S₀.proj q := by
      refine (hQ y).trans (Subtype.ext ?_)
      show T 0 (_, _) = _
      rw [he, hexp, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    obtain ⟨x, hx⟩ := exists_smul_eq_of_proj_eq hΓ hproj
    obtain ⟨v, rfl⟩ := exists_latticeShift_of_height (one_lt_two.trans (hR y hy))
      (hx.symm ▸ one_lt_two.trans ((le_max_right _ _).trans_lt hq))
    exact ⟨v, Q y, ⟨y, hy, rfl⟩, hx⟩
  have hmeet : ∀ v v', (O v ∩ O v').Nonempty → v⁻¹ * v' ∈ δ.range := by
    rintro v v' ⟨_, ⟨_, ⟨a, -, rfl⟩, rfl⟩, _, ⟨b, -, rfl⟩, hb⟩
    have hP : polarTube T a = polarTube T b := by
      have := congrArg S₀.proj hb
      simp only [proj_smul_eq hΓ, hQ] at this
      exact this.symm
    obtain ⟨n, k, rfl⟩ := (polarTube_eq_iff T).1 hP
    simp only [hper, ← mul_smul, ← map_mul] at hb
    refine ⟨(Multiplicative.ofAdd (n, k))⁻¹, ?_⟩
    rw [map_inv, ← latticeShift_injective (eq_of_smul_eq hΓ hb)]
    simp
  intro v
  obtain ⟨R', hR'⟩ := hclimb H
  set A : ℝ × ℂ := (0, ((max R R' + 1 : ℝ) : ℂ) * Complex.I)
  have hA : A ∈ deep := by
    show R < A.2.im
    simp [A]
    linarith [le_max_left R R']
  have hAH : H < (Q A).t := hR' A (by simp [A]; linarith [le_max_right R R'])
  by_contra hv
  obtain ⟨z, -, hz1, hz2⟩ :=
    (show IsPreconnected {q : UpperHalfSpace | H < q.t} by
      simpa using Hyperbolic.isPreconnected_image_smul_setOf_lt_t (1 : SL(2, ℂ))
        hHpos.le) (⋃ w ∈ δ.range, O w)
      (⋃ w ∈ {w | w ∉ δ.range}, O w) (isOpen_biUnion fun w _ => hO w)
      (isOpen_biUnion fun w _ => hO w)
      (fun q hq => by
        obtain ⟨w, hw⟩ := hcov q hq
        by_cases hwr : w ∈ δ.range
        · exact .inl (mem_iUnion₂.2 ⟨w, hwr, hw⟩)
        · exact .inr (mem_iUnion₂.2 ⟨w, hwr, hw⟩))
      ⟨Q A, hAH, mem_iUnion₂.2 ⟨1, δ.range.one_mem, Q A, ⟨A, hA, rfl⟩, by simp⟩⟩
      ⟨latticeShift v • Q A, by rwa [mem_ofPred_eq, latticeShift_smul_t],
        mem_iUnion₂.2 ⟨v, fun h => hv h, Q A, ⟨A, hA, rfl⟩, rfl⟩⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz1
  obtain ⟨w', hw', hzw'⟩ := mem_iUnion₂.1 hz2
  have := δ.range.mul_mem hw (hmeet w w' ⟨z, hzw, hzw'⟩)
  exact hw' (by rwa [mul_inv_cancel_left] at this)

end WRT.FigureEightAsymptotics

end
