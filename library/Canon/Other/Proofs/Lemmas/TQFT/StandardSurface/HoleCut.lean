import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.ArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HalfTurn
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# The standard surface cut through a hole

The vertical plane over the centre of a hole cuts the standard surface in the two curves across
the hole. Each of the two halves is a connected surface bordered by them, and the half turn
exchanges the bands about them.

## Main results

* `Canon.StandardSurface.bandDomain_holeSide`: the halves are bordered by the bands;
* `Canon.StandardSurface.isConnected_holeSide`: they are connected;
* `Canon.StandardSurface.isConnected_compl_arcCore`: neither curve separates;
* `Canon.StandardSurface.exists_orientation_arcBand`: the bands with one orientation.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology unitInterval

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

/-- The half of the surface on a side of the vertical plane over the centre of a hole. -/
def holeSide (g k : ℕ) (τ : Bool) : Set (Surface g) :=
  {p | 0 ≤ sign τ * (incl p 0 - holeAbscissa k)}

/-- The band across a hole on a side of the axis, its height growing into a given half. -/
def sideBand (g k : ℕ) (τ s : Bool) (q : ℝ × ℝ) : Surface g :=
  arcBand g k s (q.1, sign τ * q.2)

/-- The coordinates are continuous. -/
theorem continuous_incl_apply (i : Fin 3) : Continuous fun p : Surface g => incl p i := by
  have := isEmbedding_incl (f := regular g) |>.continuous
  fun_prop

/-- A half is closed. -/
theorem isClosed_holeSide (τ : Bool) : IsClosed (holeSide g k τ) :=
  isClosed_le continuous_const
    (continuous_const.mul ((continuous_incl_apply 0).sub continuous_const))

/-- A point over the centre of a hole is on one of the two curves across it. -/
theorem exists_arcBand_eq (hk : k < g) {p : Surface g} (hp : incl p 0 = holeAbscissa k) :
    ∃ s θ, arcBand g k s (θ, 0) = p := by
  set c := holeAbscissa k
  have hc : arcAbscissa k 0 = c := by simp [arcAbscissa, c]
  have he : holeEdge k c = 1 := by simp [holeEdge, c]
  set y := incl p 1
  set s := decide (0 ≤ y)
  have hsy : sign s * y = |y| := by
    by_cases h : 0 ≤ y
    · simp [s, h, sign, abs_of_nonneg h]
    · simp [s, h, sign, abs_of_neg (not_le.1 h)]
  have h1 : 1 ≤ |y| := by
    have h := factor_incl_nonneg p (some ⟨k, hk⟩)
    simp [factor, hp, c, holeAbscissa] at h
    exact h
  have h2 : |y| ≤ rim g c := by
    have h := factor_incl_nonneg p none
    simp [factor, hp] at h
    rw [rim, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨-, hab, -, -⟩ := holeEdge_lt_rim hk (abs_arcAbscissa (k := k) 0)
  rw [hc, he] at hab
  have hr : 0 < arcRadius g k c := by rw [arcRadius, he]; linarith
  set w := (|y| - arcMiddle g k c) / arcRadius g k c
  have hw : -1 ≤ w ∧ w ≤ 1 := by
    constructor
    · rw [le_div_iff₀ hr, arcRadius, arcMiddle, he]; linarith
    · rw [div_le_iff₀ hr, arcRadius, arcMiddle, he]; linarith
  set b := decide (0 ≤ incl p 2)
  refine ⟨s, sign b * Real.arccos w / (2 * Real.pi), ?_⟩
  set q : ℝ × ℝ := (sign b * Real.arccos w / (2 * Real.pi), 0)
  have hang : 2 * Real.pi * q.1 = sign b * Real.arccos w :=
    mul_div_cancel₀ _ Real.two_pi_pos.ne'
  have hcos : Real.cos (2 * Real.pi * q.1) = w := by
    rw [hang]
    cases b <;> simp [sign, Real.cos_arccos hw.1 hw.2]
  have hplane : plane (arcBand g k s q) = plane p := by
    have hy : arcMiddle g k c + arcRadius g k c * w = |y| := by
      rw [mul_div_cancel₀ _ hr.ne', add_sub_cancel]
    refine Prod.ext ?_ ?_
    · simp [plane, incl_arcBand hk, arcPoint, arcPlane, q, hc, hp]
    · simp only [plane, incl_arcBand hk]
      simp [arcPoint, arcPlane, show q.2 = 0 from rfl, hc, hcos, hy, ← hsy, ← mul_assoc, y]
  have hz : 0 ≤ sign b * incl (arcBand g k s q) 2 := by
    rw [incl_arcBand hk]
    have hsin : 0 ≤ sign b * Real.sin (2 * Real.pi * q.1) := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg w) (Real.arccos_le_pi w)
      rw [hang]
      cases b <;> simp [sign, this]
    obtain ⟨-, -, hR, -⟩ := arcPlane_mem hk q
    simp only [arcPoint, Matrix.cons_val]
    rw [← mul_assoc, mul_left_comm (sign b)]
    exact mul_nonneg (mul_nonneg hR.le hsin) (Real.sqrt_nonneg _)
  have hz' : 0 ≤ sign b * incl p 2 := by
    by_cases h : 0 ≤ incl p 2
    · simp [b, h, sign]
    · simp [b, h, sign]; linarith
  rw [← lift_plane hz, hplane, lift_plane hz']

/-- The curves across a hole are the points over its centre on their sides. -/
theorem range_arcBand_zero (hk : k < g) (s : Bool) :
    (range fun θ : ℝ => arcBand g k s (θ, 0)) =
      {p | incl p 0 = holeAbscissa k ∧ 0 < sign s * incl p 1} := by
  ext p
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨(arcBand_coord hk s (θ, 0)).1.trans (by simp [arcAbscissa]),
      (arcBand_coord hk s (θ, 0)).2⟩
  · rintro ⟨hp, hs⟩
    obtain ⟨s', θ, rfl⟩ := exists_arcBand_eq hk hp
    obtain rfl : s' = s := by
      have := (arcBand_coord hk s' (θ, 0)).2
      cases s <;> cases s' <;> simp [sign] at * <;> linarith
    exact ⟨θ, rfl⟩

/-- The bands across a hole are disjoint. -/
theorem disjoint_range_arcBand (hk : k < g) :
    Disjoint (range (arcBand g k true)) (range (arcBand g k false)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have h1 := (arcBand_coord hk true u).2
  have h2 := (arcBand_coord hk false v).2
  rw [hv] at h2
  simp [sign] at h1 h2
  linarith

/-- Each side band is a band. -/
theorem isAnnularBand_sideBand (hk : k < g) (τ s : Bool) :
    IsAnnularBand (𝓡 2) (sideBand g k τ s) := by
  cases τ
  · have : sideBand g k false s = fun q => arcBand g k s (q.1, -q.2) := by
      funext q; simp [sideBand, sign]
    rw [this]
    exact (isAnnularBand_arcBand hk s).flip
  · have : sideBand g k true s = arcBand g k s := by
      funext q; simp [sideBand, sign]
    rw [this]
    exact isAnnularBand_arcBand hk s

/-- The band of a side enters its half with positive height. -/
theorem sideBand_mem_iff (hk : k < g) (τ s : Bool) (q : ℝ × ℝ) :
    sideBand g k τ s q ∈ holeSide g k τ ↔ 0 ≤ q.2 := by
  show 0 ≤ sign τ * (incl (arcBand g k s _) 0 - holeAbscissa k) ↔ _
  rw [(arcBand_coord hk s _).1, arcAbscissa, add_sub_cancel_left, mul_div_assoc',
    le_div_iff₀ Real.pi_pos, zero_mul]
  cases τ <;> simp [sign, Real.arctan_neg]

/-- A half is bordered by the two bands. -/
theorem bandDomain_holeSide (hk : k < g) (τ : Bool) :
    BandDomain (sideBand g k τ) (holeSide g k τ) where
  isBand := isAnnularBand_sideBand hk τ
  mem_iff := sideBand_mem_iff hk τ
  mem_or p hp := by
    rcases (show 0 ≤ sign τ * (incl p 0 - holeAbscissa k) from hp).eq_or_lt with h | h
    · right
      obtain ⟨s, θ, hs⟩ := exists_arcBand_eq hk (p := p) (by
        cases τ <;> simp [sign] at h <;> linarith)
      exact ⟨s, θ, by simpa [sideBand] using hs⟩
    · left
      exact mem_interior.2 ⟨{q | 0 < sign τ * (incl q 0 - holeAbscissa k)},
        fun q hq => show 0 ≤ sign τ * (incl q 0 - holeAbscissa k) from le_of_lt hq,
        isOpen_lt continuous_const
          (continuous_const.mul ((continuous_incl_apply 0).sub continuous_const)), h⟩

/-- The abscissae of the surface lie in the disc. -/
theorem sq_incl_zero_le (p : Surface g) : incl p 0 ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by
  have h := factor_incl_nonneg p none
  simp [factor] at h
  nlinarith [sq_nonneg (incl p 1)]

/-- A point is joined to the rim by moving away from the axis over the same abscissa. -/
theorem joinedIn_rimPoint {U : Set (Surface g)} {p : Surface g} {s : Bool}
    (hs : 0 ≤ sign s * incl p 1)
    (hU : ∀ q, incl q 0 = incl p 0 → sign s * incl p 1 ≤ sign s * incl q 1 → q ∈ U) :
    JoinedIn U p (rimPoint g s (incl p 0)) := by
  set b := decide (0 ≤ incl p 2)
  have hb : 0 ≤ sign b * incl p 2 := by
    by_cases h : 0 ≤ incl p 2
    · simp [b, h, sign]
    · simp [b, h, sign]; linarith
  set x := incl p 0
  set a := sign s * incl p 1
  have ha : a ≤ rim g x := by
    have h := factor_incl_nonneg p none
    simp [factor] at h
    have : a ^ 2 = incl p 1 ^ 2 := by simp [a, mul_pow]
    rw [rim, ← Real.sqrt_sq hs]
    exact Real.sqrt_le_sqrt (by linarith)
  let f : I → ℝ × ℝ := fun t => (x, sign s * ((1 - (t : ℝ)) * a + t * rim g x))
  have hval : ∀ t : I, a ≤ (1 - (t : ℝ)) * a + t * rim g x ∧
      (1 - (t : ℝ)) * a + t * rim g x ≤ rim g x := fun t => by
    constructor <;> nlinarith [t.2.1, t.2.2]
  have hf : ∀ t, InRegion g (f t) := fun t => by
    obtain ⟨h1, h2⟩ := hval t
    refine inRegion_of_le (w := plane p) (inRegion_plane p) ?_ ?_
    · show |incl p 1| ≤ |sign s * _|
      rw [abs_mul, show |sign s| = 1 by cases s <;> simp [sign], one_mul,
        abs_of_nonneg (hs.trans h1)]
      refine le_trans (le_of_eq ?_) h1
      rw [← abs_of_nonneg hs, abs_mul, show |sign s| = 1 by cases s <;> simp [sign], one_mul]
    · show |sign s * _| ≤ rim g x
      rw [abs_mul, show |sign s| = 1 by cases s <;> simp [sign], one_mul,
        abs_of_nonneg (hs.trans h1)]
      exact h2
  refine ⟨{ toFun := fun t => lift g b (f t)
            continuous_toFun := continuous_lift b (by unfold f; fun_prop) hf
            source' := ?_
            target' := ?_ }, fun t => hU _ ?_ ?_⟩
  · convert lift_plane hb using 2
    simp [f, plane, a, x, ← mul_assoc]
  · have hfac : factor g none !₂[x, sign s * rim g x, 0] = 0 := by
      simp [factor, mul_pow, rim, Real.sq_sqrt (sub_nonneg.2 (sq_incl_zero_le p)), x]
    simp [f, rimPoint, lift, profile_eq_zero hfac]
  · show incl (lift g b (f t)) 0 = x
    simp [incl_lift b (hf t), f]
  · show a ≤ sign s * incl (lift g b (f t)) 1
    simp [incl_lift b (hf t), f, ← mul_assoc]
    simpa using (hval t).1

/-- Two rim points on one side are joined along the rim. -/
theorem joinedIn_rimPoint_rimPoint {U : Set (Surface g)} {s : Bool} {x x' : ℝ}
    (hx : x ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2) (hx' : x' ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2)
    (hU : ∀ q, incl q 0 ∈ uIcc x x' → 0 ≤ sign s * incl q 1 → q ∈ U) :
    JoinedIn U (rimPoint g s x) (rimPoint g s x') := by
  let X : I → ℝ := fun t => (1 - (t : ℝ)) * x + t * x'
  have hX : ∀ t, X t ∈ uIcc x x' := fun t => by
    have := (convex_uIcc x x') left_mem_uIcc right_mem_uIcc
      (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    simpa [X] using this
  have hX2 : ∀ t, X t ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := fun t => by
    rw [sq_le_sq] at hx hx' ⊢
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 3 * g + 2 by positivity)] at hx hx' ⊢
    obtain ⟨a1, a2⟩ := abs_le.1 hx
    obtain ⟨b1, b2⟩ := abs_le.1 hx'
    exact abs_le.2 ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  let f : I → ℝ × ℝ := fun t => (X t, sign s * rim g (X t))
  have hf : ∀ t, InRegion g (f t) := fun t => inRegion_rim (hX2 t)
  refine ⟨{ toFun := fun t => lift g true (f t)
            continuous_toFun := continuous_lift true (by unfold f X rim; fun_prop) hf
            source' := by simp [f, X, rimPoint]
            target' := by simp [f, X, rimPoint] }, fun t => hU _ ?_ ?_⟩
  · show incl (lift g true (f t)) 0 ∈ uIcc x x'
    simp [incl_lift true (hf t), f, hX t]
  · show 0 ≤ sign s * incl (lift g true (f t)) 1
    rw [incl_lift true (hf t)]
    simp [f, ← mul_assoc, rim]

/-- At the two ends the rim points of the two sides agree. -/
theorem rimPoint_end (s s' τ : Bool) :
    rimPoint g s (sign τ * (3 * (g : ℝ) + 2)) = rimPoint g s' (sign τ * (3 * (g : ℝ) + 2)) := by
  simp [rimPoint, rim, mul_pow]

/-- The rim's ends are within the disc. -/
theorem sq_end_le (τ : Bool) :
    (sign τ * (3 * (g : ℝ) + 2)) ^ 2 ≤ (3 * (g : ℝ) + 2) ^ 2 := by
  simp [mul_pow]

/-- The centre of a hole lies between the two ends. -/
theorem holeAbscissa_lt (hk : k < g) :
    -(3 * (g : ℝ) + 2) < holeAbscissa k ∧ holeAbscissa k < 3 * (g : ℝ) + 2 := by
  have : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  constructor <;> simp only [holeAbscissa] <;> linarith [Nat.cast_nonneg (α := ℝ) k]

/-- A half is connected. -/
theorem isConnected_holeSide (hk : k < g) (τ : Bool) : IsConnected (holeSide g k τ) := by
  refine IsPathConnected.isConnected ⟨rimPoint g true (sign τ * (3 * (g : ℝ) + 2)), ?_,
    fun {p} hp => ?_⟩
  · show 0 ≤ sign τ * (incl (lift g true _) 0 - holeAbscissa k)
    rw [incl_lift true (inRegion_rim (sq_end_le τ))]
    obtain ⟨h1, h2⟩ := holeAbscissa_lt hk
    cases τ <;> simp [sign] <;> linarith
  · set s := decide (0 ≤ incl p 1)
    have hs : 0 ≤ sign s * incl p 1 := by
      by_cases h : 0 ≤ incl p 1
      · simp [s, h, sign]
      · simp [s, h, sign]; linarith
    have h1 : JoinedIn (holeSide g k τ) p (rimPoint g s (incl p 0)) :=
      joinedIn_rimPoint hs fun q hq _ => by
        show 0 ≤ sign τ * (incl q 0 - holeAbscissa k)
        rw [hq]
        exact hp
    have h2 : JoinedIn (holeSide g k τ) (rimPoint g s (incl p 0))
        (rimPoint g s (sign τ * (3 * (g : ℝ) + 2))) :=
      joinedIn_rimPoint_rimPoint (sq_incl_zero_le p) (sq_end_le τ) fun q hq _ => by
        show 0 ≤ sign τ * (incl q 0 - holeAbscissa k)
        have hp' : 0 ≤ sign τ * (incl p 0 - holeAbscissa k) := hp
        obtain ⟨e1, e2⟩ := holeAbscissa_lt hk
        obtain ⟨q1, q2⟩ := hq
        cases τ <;> simp [sign] at hp' q1 q2 ⊢
        · rcases q2 with q2 | q2 <;> linarith
        · rcases q1 with q1 | q1 <;> linarith
    exact (rimPoint_end (g := g) true s τ ▸ (h1.trans h2).symm)

/-- Neither curve across a hole separates the surface. -/
theorem isConnected_compl_arcCore (hk : k < g) (s₀ : Bool) :
    IsConnected (range fun θ : ℝ => arcBand g k s₀ (θ, 0))ᶜ := by
  rw [range_arcBand_zero hk]
  set U : Set (Surface g) := {p | incl p 0 = holeAbscissa k ∧ 0 < sign s₀ * incl p 1}ᶜ
  have hmem : ∀ q, q ∈ U ↔ incl q 0 ≠ holeAbscissa k ∨ sign s₀ * incl q 1 ≤ 0 := fun q => by
    simp [U, not_lt, imp_iff_not_or]
  obtain ⟨e1, e2⟩ := holeAbscissa_lt hk
  have hopp : ∀ q : Surface g, 0 ≤ sign (!s₀) * incl q 1 → sign s₀ * incl q 1 ≤ 0 := fun q h => by
    cases s₀ <;> simp [sign] at h ⊢ <;> linarith
  have hends : JoinedIn U (rimPoint g (!s₀) (3 * (g : ℝ) + 2))
      (rimPoint g (!s₀) (-(3 * (g : ℝ) + 2))) :=
    joinedIn_rimPoint_rimPoint le_rfl (by rw [neg_sq]) fun q _ hq => (hmem q).2 (Or.inr (hopp q hq))
  refine IsPathConnected.isConnected ⟨rimPoint g (!s₀) (3 * (g : ℝ) + 2), ?_, fun {p} hp => ?_⟩
  · exact hends.source_mem
  have hend : ∀ s τ, rimPoint g s (sign τ * (3 * (g : ℝ) + 2)) =
      rimPoint g (!s₀) (sign τ * (3 * (g : ℝ) + 2)) := fun s τ => rimPoint_end s _ τ
  by_cases hy : sign s₀ * incl p 1 ≤ 0
  · have hs : 0 ≤ sign (!s₀) * incl p 1 := by
      cases s₀ <;> simp [sign] at hy ⊢ <;> linarith
    exact ((joinedIn_rimPoint hs fun q _ hq => (hmem q).2 (Or.inr (hopp q (hs.trans hq)))).trans
      (joinedIn_rimPoint_rimPoint (sq_incl_zero_le p) le_rfl
        fun q _ hq => (hmem q).2 (Or.inr (hopp q hq)))).symm
  · have hne := ((hmem p).1 hp).resolve_right hy
    have h1 : JoinedIn U p (rimPoint g s₀ (incl p 0)) :=
      joinedIn_rimPoint (le_of_lt (not_le.1 hy)) fun q hq _ => (hmem q).2 (Or.inl (hq ▸ hne))
    set τ := decide (holeAbscissa k ≤ incl p 0)
    have h2 : JoinedIn U (rimPoint g s₀ (incl p 0))
        (rimPoint g s₀ (sign τ * (3 * (g : ℝ) + 2))) :=
      joinedIn_rimPoint_rimPoint (sq_incl_zero_le p) (sq_end_le τ) fun q hq _ =>
        (hmem q).2 (Or.inl fun he => by
          rw [he, mem_uIcc] at hq
          rcases lt_or_gt_of_ne hne with h | h
          · rw [show sign τ = -1 by simp [τ, not_le.2 h, sign]] at hq
            rcases hq with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
          · rw [show sign τ = 1 by simp [τ, h.le, sign]] at hq
            rcases hq with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith)
    rw [hend] at h2
    cases hτ : τ <;> simp [hτ, sign] at h2
    · exact hends.trans ((h1.trans (by simpa using h2)).symm)
    · exact (h1.trans h2).symm

/-- The half turn exchanges the bands about the two curves across a hole, reversing them. -/
theorem halfTurn_arcBand (hk : k < g) (s : Bool) (u : ℝ × ℝ) :
    halfTurn g (arcBand g k s u) = arcBand g k (!s) (-u.1, u.2) := by
  refine isEmbedding_incl.injective ?_
  rw [incl_halfTurn, incl_arcBand hk, incl_arcBand hk, axisTurn_apply]
  cases s <;> simp [arcPoint, arcPlane, sign]

/-- Some orientation of the surface makes the band on the upper side, and the turned over band on
the lower side, positive. -/
theorem exists_orientation_arcBand (hk : k < g) (o₀ : ManifoldOrientation (𝓡 2) (Surface g)) :
    ∃ o : ManifoldOrientation (𝓡 2) (Surface g),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation o (sideBand g k true true) ∧
        IsOrientationPreserving Skein.Torus.planeManifoldOrientation o
          (sideBand g k false false) := by
  have hband := isAnnularBand_arcBand (g := g) hk true
  have h1 : ∀ y, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 (arcBand g k true) y := fun y =>
    (hband.contMDiff.of_le (by simp)) y
  have hb : ∀ y, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (arcBand g k true) y) :=
    hband.bijective_mfderiv
  have key : ∀ o : ManifoldOrientation (𝓡 2) (Surface g),
      PreservesOrientationAt Skein.Torus.planeManifoldOrientation o (arcBand g k true) (0, 0) →
        IsOrientationPreserving Skein.Torus.planeManifoldOrientation o (arcBand g k true) :=
    fun o h y => PreservesOrientationAt.of_isPreconnected isPreconnected_univ (fun z _ => h1 z)
      (fun z _ => hb z) (mem_univ _) h (mem_univ y)
  obtain ⟨o, ho⟩ : ∃ o : ManifoldOrientation (𝓡 2) (Surface g),
      IsOrientationPreserving Skein.Torus.planeManifoldOrientation o (arcBand g k true) :=
    (preservesOrientationAt_or_neg (o := Skein.Torus.planeManifoldOrientation) (o' := o₀)
      (hb (0, 0))).elim (fun h => ⟨o₀, key _ h⟩) fun h => ⟨-o₀, key _ h⟩
  refine ⟨o, ?_, ?_⟩
  · rwa [show sideBand g k true true = arcBand g k true by funext q; simp [sideBand, sign]]
  · let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hL : ∀ q, 0 < LinearMap.det (fderiv ℝ L q).toLinearMap := fun q => by
      rw [L.fderiv, show L.toLinearMap = (-1 : ℝ) • LinearMap.id by ext <;> simp [L],
        LinearMap.det_smul]
      simp
    rw [show sideBand g k false false = halfTurn g ∘ (arcBand g k true ∘ L) by
      funext q
      simp only [sideBand, comp_apply, halfTurn_arcBand hk]
      simp [L, sign]]
    exact (isOrientationPreserving_halfTurn o).comp
      (hband.isOrientationPreserving_comp _ ho L.contDiff hL)
      (contMDiff_halfTurn.mdifferentiable (by simp))
      ((hband.contMDiff.comp L.contDiff.contMDiff).mdifferentiable (n := ∞) (by simp))

end Canon.StandardSurface

end
