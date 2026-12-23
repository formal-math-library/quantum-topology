import Canon.Lemmas.Links3.Braid.ClosedBraidCovering
import Canon.Published3.Braid.ClosedBraid
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests of closed braids

The closed braids on `n` strands are the smooth curves in the solid torus that cover the circle `n`
times.  Points that turn by a fraction of a full turn form a closed braid; points that meet, points
that do not come back, points that turn a corner and infinitely many points form none.  Every smooth
geometric braid has a closure, with the permutation of the braid.  In the closure of an elementary
braid the points turn in the direction that the sign of the crossing tells.
-/

noncomputable section

namespace Published3.ClosedBraid.Tests

open scoped Manifold ContDiff

/-- **The closed braids are the smooth curves in the solid torus that cover the circle.**  A subset
`K` of `S¹ × ℂ` consists of the points of a closed braid on `n` strands if and only if it is a
smooth submanifold of dimension one that the projection to the circle makes a covering of the circle
with `n` sheets, by a local diffeomorphism. -/
theorem exists_range_eq_iff {n : ℕ} {K : Set (Circle × ℂ)} :
    (∃ B : ClosedBraid n,
      (Set.range fun p : Fin n × ℝ => (Circle.exp p.2, B.strand p.1 p.2)) = K) ↔
      (∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) K) (_ : IsManifold (𝓡 1) ∞ K),
        Manifold.IsEmbeddedSubmanifold (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℂ))
          (Subtype.val : K → Circle × ℂ) ∧
        IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ fun p : K => p.1.1) ∧
      IsCoveringMap (fun p : K => p.1.1) ∧ ∀ z, {w | (z, w) ∈ K}.encard = n := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B.exists_isEmbeddedSubmanifold, B.isCoveringMap_fst, B.encard_range_point⟩
  · rintro ⟨⟨_, _, h, hd⟩, hc, hn⟩
    exact exists_range_point_eq h.contMDiff hd hc hn

/-- Infinitely many points that stay where they are, as those over the rational numbers, form no
closed braid. -/
theorem not_exists_range_eq_rat (n : ℕ) : ¬ ∃ B : ClosedBraid n,
    (Set.range fun p : Fin n × ℝ => (Circle.exp p.2, B.strand p.1 p.2)) =
      {p : Circle × ℂ | ∃ q : ℚ, p.2 = q} := by
  rintro ⟨B, h⟩
  have h1 := B.encard_range_point 1
  rw [show Set.range B.point = _ from h] at h1
  refine (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).mono ?_
    (Set.finite_of_encard_eq_coe h1)
  rintro _ ⟨q, rfl⟩
  exact ⟨q, rfl⟩

/-- In every fibre a closed braid on `n` strands has exactly `n` points. -/
theorem ncard_fibre {n : ℕ} (B : ClosedBraid n) (s : ℝ) :
    (Set.range fun k => B.strand k s).ncard = n := by
  rw [Set.ncard_range_of_injective (B.injective_strand s), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The points of a closed braid in the fibre are the same after a turn around the circle. -/
theorem fibre_add_two_pi {n : ℕ} (B : ClosedBraid n) (s : ℝ) :
    (Set.range fun k => B.strand k (s + 2 * Real.pi)) = Set.range fun k => B.strand k s := by
  simp only [B.strand_add_two_pi]
  exact B.perm.surjective.range_comp fun k => B.strand k s

/-- Two points that oscillate on a line in opposite directions meet, so they form no closed
braid. -/
theorem not_exists_strand_meeting :
    ¬ ∃ B : ClosedBraid 2, ∀ s, B.strand 0 s = Real.cos s ∧ B.strand 1 s = -Real.cos s := by
  rintro ⟨B, h⟩
  have := B.injective_strand (Real.pi / 2) (a₁ := 0) (a₂ := 1) (by simp [h])
  exact absurd this (by decide)

/-- A point that moves away at constant speed does not come back, so it forms no closed braid. -/
theorem not_exists_strand_open : ¬ ∃ B : ClosedBraid 1, ∀ s, B.strand 0 s = s := by
  rintro ⟨B, h⟩
  have h1 := B.strand_add_two_pi 0 0
  rw [Subsingleton.elim (B.perm 0) 0, h, h] at h1
  have := Complex.ofReal_injective h1
  linarith [Real.pi_pos]

/-- A point that turns back abruptly forms no closed braid. -/
theorem not_exists_strand_corner : ¬ ∃ B : ClosedBraid 1, ∀ s, B.strand 0 s = |Real.sin s| := by
  rintro ⟨B, h⟩
  have h1 : DifferentiableAt ℝ (fun s => (B.strand 0 s).re) 0 :=
    (Complex.reCLM.contDiff.comp (B.contDiff_strand 0)).differentiable (by simp) 0
  have h2 : DifferentiableAt ℝ (fun x => (B.strand 0 (Real.arcsin x)).re) 0 :=
    DifferentiableAt.comp (f := Real.arcsin) (g := fun s => (B.strand 0 s).re) 0
      (by rwa [Real.arcsin_zero]) (Real.differentiableAt_arcsin.2 (by norm_num))
  refine not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
  rw [h, Complex.ofReal_re, Real.sin_arcsin hx.1.le hx.2.le]

/-- The points of a regular polygon that turns to its next position, counterclockwise, while the
parameter runs once around. -/
def rotation (n : ℕ) : ClosedBraid (n + 1) where
  perm := finRotate (n + 1)
  strand k s := Complex.exp ((s + 2 * Real.pi * (k : ℕ)) / (n + 1) * Complex.I)
  contDiff_strand k := Complex.contDiff_exp.comp
    (((Complex.ofRealCLM.contDiff.add contDiff_const).div_const _).mul contDiff_const)
  injective_strand s k l h := by
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    obtain ⟨i, hi⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have e : ((k : ℕ) : ℂ) = (l : ℕ) + i * (n + 1) := by
      have : 2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) =
          2 * Real.pi * Complex.I * ((l : ℕ) + i * (n + 1)) := by
        field_simp at hi
        linear_combination Complex.I * hi
      exact mul_left_cancel₀ hpi this
    have e' : ((k : ℕ) : ℤ) = (l : ℕ) + i * (n + 1) := by exact_mod_cast e
    have hk := k.isLt
    have hl := l.isLt
    refine Fin.ext ?_
    have : (k : ℕ) % (n + 1) = (l : ℕ) % (n + 1) := by
      zify
      rw [e', Int.add_mul_emod_self_right]
    rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this
  strand_add_two_pi k s := by
    have hn : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [coe_finRotate]
    split_ifs with hk
    · rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨1, ?_⟩
      rw [hk, Fin.val_last]
      push_cast
      field_simp
      ring
    · push_cast
      congr 3
      ring

/-- The points of a regular polygon that turns to its next position are permuted in this
direction. -/
theorem perm_eq_finRotate {n : ℕ} (B : ClosedBraid (n + 1)) (h : ∀ k s, B.strand k s =
    Complex.exp ((s + 2 * Real.pi * (k : ℕ)) / (n + 1) * Complex.I)) :
    B.perm = finRotate (n + 1) := by
  ext1 k
  refine (rotation n).injective_strand 0 ?_
  show (rotation n).strand _ 0 = (rotation n).strand ((rotation n).perm k) 0
  rw [← (rotation n).strand_add_two_pi]
  refine (h _ _).symm.trans ((B.strand_add_two_pi _ _).symm.trans (h _ _))

/-- The permutation of the closure of a braid is that of the braid. -/
theorem perm_eq_of_isClosureOf {n : ℕ} {B : ClosedBraid n} {β : GeometricBraid n}
    (h : B.IsClosureOf β) : B.perm = β.perm := by
  obtain ⟨φ, -, h0, h1, h⟩ := h
  have hz : ∀ k, B.strand k 0 = Complex.equivRealProd.symm (GeometricBraid.basePoint k) :=
    fun k => by simpa [h0] using h k 0
  ext k
  have e := h k 1
  rw [h1, Path.target, Set.Icc.coe_one, mul_one, ← zero_add (2 * Real.pi), B.strand_add_two_pi,
    hz] at e
  have e' : (((B.perm k : Fin n) : ℕ) : ℝ) = ((β.perm k : Fin n) : ℕ) :=
    congrArg Prod.fst (Complex.equivRealProd.symm.injective e)
  exact_mod_cast e'

/-- Strands that are at rest before the time `0` and after the time `1`, when they are where other
strands started, go on smoothly as these strands. -/
theorem contDiff_repeat {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (f : Fin n → ℝ → ℂ)
    (hf : ∀ k, ContDiff ℝ ∞ (f k)) (h0 : ∀ k t, t ≤ 0 → f k t = a k)
    (h1 : ∀ k t, 1 ≤ t → f k t = a (σ k)) (k : Fin n) :
    ContDiff ℝ ∞ fun s : ℝ => f ((σ ^ ⌊s / (2 * Real.pi)⌋) k) (Int.fract (s / (2 * Real.pi))) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [contDiff_iff_contDiffAt]
  intro s₀
  set q : ℤ := ⌊s₀ / (2 * Real.pi)⌋
  have hg : ContDiff ℝ ∞ fun s : ℝ => f ((σ ^ (q - 1)) k) (s / (2 * Real.pi) - (q - 1)) +
      f ((σ ^ q) k) (s / (2 * Real.pi) - q) - a ((σ ^ q) k) :=
    (((hf _).comp ((contDiff_id.div_const _).sub contDiff_const)).add
      ((hf _).comp ((contDiff_id.div_const _).sub contDiff_const))).sub contDiff_const
  refine hg.contDiffAt.congr_of_eventuallyEq ?_
  have hq1 : (q : ℝ) - 1 < s₀ / (2 * Real.pi) := by
    linarith [Int.floor_le (s₀ / (2 * Real.pi))]
  have hq2 : s₀ / (2 * Real.pi) < q + 1 := Int.lt_floor_add_one _
  have hc : Continuous fun s : ℝ => s / (2 * Real.pi) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hq1),
    hc.continuousAt.eventually (gt_mem_nhds hq2)] with s hs1 hs2
  rcases lt_or_ge (s / (2 * Real.pi)) q with hlt | hge
  · have hfl : ⌊s / (2 * Real.pi)⌋ = q - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hs1.le, by linarith⟩
    rw [Int.fract, hfl, h0 ((σ ^ q) k) _ (by linarith)]
    push_cast
    ring
  · have hfl : ⌊s / (2 * Real.pi)⌋ = q := by
      rw [Int.floor_eq_iff]
      exact ⟨hge, hs2⟩
    rw [Int.fract, hfl, h1 ((σ ^ (q - 1)) k) _ (by linarith), ← Equiv.Perm.mul_apply,
      ← zpow_one_add, add_sub_cancel]
    ring

/-- **Every smooth geometric braid has a closure.** -/
theorem exists_isClosureOf {n : ℕ} (β : GeometricBraid n)
    (h : ∀ k, ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧
      ∀ t : unitInterval, Complex.equivRealProd.symm (β.strand k t) = f t) :
    ∃ B : ClosedBraid n, B.IsClosureOf β := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  choose f hf hβ using h
  let φ : C(unitInterval, unitInterval) :=
    ⟨fun t => ⟨Real.smoothTransition t, Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, by fun_prop⟩
  have hab : ∀ k, f k 1 = f (β.perm k) 0 := fun k => by
    have e1 := (β.strand k).target.trans (β.strand (β.perm k)).source.symm
    exact (hβ k 1).symm.trans ((congrArg _ e1).trans (hβ (β.perm k) 0))
  refine ⟨{ perm := β.perm
            strand := fun k s => f ((β.perm ^ ⌊s / (2 * Real.pi)⌋) k)
              (Real.smoothTransition (Int.fract (s / (2 * Real.pi))))
            contDiff_strand := contDiff_repeat β.perm (fun k => f k 0)
              (fun k t => f k (Real.smoothTransition t))
              (fun k => (hf k).comp Real.smoothTransition.contDiff)
              (fun k t ht => by rw [Real.smoothTransition.zero_of_nonpos ht])
              (fun k t ht => by rw [Real.smoothTransition.one_of_one_le ht, hab])
            injective_strand := fun s k l hkl => ?_
            strand_add_two_pi := fun k s => ?_ }, φ, ?_, ?_, ?_, fun k t => ?_⟩
  · refine (β.perm ^ ⌊s / (2 * Real.pi)⌋).injective (β.injective (φ (⟨Int.fract
      (s / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩))
        (Complex.equivRealProd.symm.injective ?_))
    simp only [hβ]
    exact hkl
  · have e : (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1 := by field_simp
    rw [e, Int.floor_add_one, Int.fract_add_one, zpow_add_one, Equiv.Perm.mul_apply]
  · exact fun s t hst => Real.smoothTransition.monotone hst
  · exact Subtype.ext Real.smoothTransition.zero
  · exact Subtype.ext Real.smoothTransition.one
  · rw [hβ]
    have e : 2 * Real.pi * (t : ℝ) / (2 * Real.pi) = t := by field_simp
    simp only [e]
    show _ = f k (Real.smoothTransition t)
    rcases eq_or_lt_of_le t.2.2 with h1 | h1
    · simp [h1, hab]
    · rw [Int.fract_eq_self.2 ⟨t.2.1, h1⟩, Int.floor_eq_zero_iff.2 ⟨t.2.1, h1⟩, zpow_zero,
        Equiv.Perm.one_apply]

/-- An elementary braid on two strands has a closure, in which the two points change places. -/
theorem exists_isClosureOf_generator (b : Bool) : ∃ B : ClosedBraid 2,
    B.IsClosureOf (GeometricBraid.generator 0 b) ∧ B.perm = Equiv.swap 0 1 := by
  obtain ⟨B, hB⟩ := exists_isClosureOf (GeometricBraid.generator (n := 2) 0 b) fun k =>
    ⟨fun t => ((k : ℝ) + t * GeometricBraid.generatorShift 0 k : ℝ) +
      ((if b then -1 else 1) * (t * (1 - t)) * GeometricBraid.generatorShift 0 k : ℝ) * Complex.I,
      by
        refine (Complex.ofRealCLM.contDiff.comp ?_).add
          ((Complex.ofRealCLM.contDiff.comp ?_).mul contDiff_const)
        · exact contDiff_const.add (contDiff_id.mul contDiff_const)
        · exact ((contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))).mul
            contDiff_const),
      fun t => by
        refine (congrArg _ (GeometricBraid.generatorStrand_apply 0 b k t)).trans ?_
        apply Complex.ext <;> simp⟩
  exact ⟨B, hB, perm_eq_of_isClosureOf hB⟩

/-- In a closure of an elementary braid on two strands the points change places by half a turn,
counterclockwise for the positive braid and clockwise for its inverse: half way the first point is
below the second one in the first case, and above it in the second. -/
theorem exists_strand_eq_of_isClosureOf_generator {b : Bool} {B : ClosedBraid 2}
    (h : B.IsClosureOf (GeometricBraid.generator 0 b)) : ∃ s ∈ Set.Icc 0 (2 * Real.pi),
      B.strand 0 s = 1 / 2 - (if b then 1 else -1) * (Complex.I / 4) ∧
        B.strand 1 s = 1 / 2 + (if b then 1 else -1) * (Complex.I / 4) := by
  obtain ⟨φ, -, h0, h1, h⟩ := h
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge φ.continuous
    (c := ⟨1 / 2, by norm_num, by norm_num⟩) ⟨0, h0.trans_le bot_le⟩ ⟨1, le_top.trans h1.ge⟩
  refine ⟨2 * Real.pi * t, ⟨by have := t.2.1; positivity, ?_⟩, ?_, ?_⟩
  · exact mul_le_of_le_one_right (by positivity) t.2.2
  all_goals
    rw [h, ht]
    refine (congrArg _ (GeometricBraid.generatorStrand_apply _ b _ _)).trans ?_
    apply Complex.ext <;> cases b <;> norm_num [GeometricBraid.generatorShift]

/-- **The closure keeps the sign of a crossing.** The elementary braid on two strands and its
inverse have closures in which the first point passes below the second one, and above it. -/
theorem exists_isClosureOf_generator_turn (b : Bool) : ∃ B : ClosedBraid 2,
    B.IsClosureOf (GeometricBraid.generator 0 b) ∧ ∃ s ∈ Set.Icc 0 (2 * Real.pi),
      B.strand 0 s = 1 / 2 - (if b then 1 else -1) * (Complex.I / 4) := by
  obtain ⟨B, hB, -⟩ := exists_isClosureOf_generator b
  obtain ⟨s, hs, h, -⟩ := exists_strand_eq_of_isClosureOf_generator hB
  exact ⟨B, hB, s, hs, h⟩

end Published3.ClosedBraid.Tests

end
