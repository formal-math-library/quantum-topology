/-
Tests for chains of curves.
-/
import Canon.Surface.CurveChain
import Canon.Lemmas.Surface.CrossOnce
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `Surface.IsCurveChain`

* Examples: on the torus a circle `w = s` and a circle `z = t`, and the chain of three made of
  two parallel circles with a circle across them.
* Non-examples: parallel circles as neighbours, three circles any two of which cross, the two axes
  of the plane, which are not closed, two circles meeting in two points, two circles touching in one
  point, and the chain of three
  with its last two members exchanged.
* Properties: the short chains, initial parts and reversal of a chain, and the number of common
  points of two members.
-/

namespace Surface.CurveChainSanity

open Set Topology

/-- The circle `w = s` of the torus. -/
abbrev level (s : Circle) : Set (Circle × Circle) := {x | x.2 = s}

/-- The circle `z = t` of the torus. -/
abbrev upright (t : Circle) : Set (Circle × Circle) := {x | x.1 = t}

/-- The diagonal of the torus. -/
abbrev diagonal : Set (Circle × Circle) := {x | x.1 = x.2}

/-- The circle `w = s` is a simple closed curve. -/
theorem isSimpleClosedCurve_level (s : Circle) : IsSimpleClosedCurve (level s) := by
  refine ⟨fun z => (z, s), isEmbedding_prodMkLeft s, ?_⟩
  ext x
  exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun h => ⟨x.1, Prod.ext rfl (Eq.symm h)⟩⟩

/-- The circle `z = t` is a simple closed curve. -/
theorem isSimpleClosedCurve_upright (t : Circle) : IsSimpleClosedCurve (upright t) := by
  refine ⟨fun z => (t, z), isEmbedding_prodMkRight t, ?_⟩
  ext x
  exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun h => ⟨x.2, Prod.ext (Eq.symm h) rfl⟩⟩

/-- Two different circles `w = s` are disjoint. -/
theorem disjoint_level {s s' : Circle} (hs : s ≠ s') : Disjoint (level s) (level s') :=
  Set.disjoint_left.2 fun _ h1 h2 => hs (Eq.trans (Eq.symm h1) h2)

/-- The circles `w = 1` and `z = 1` cross once. -/
theorem crossOnce_level_upright_one : CrossOnce (level 1) (upright 1) := by
  refine ⟨Prod.map circleArc circleArc,
    isOpenEmbedding_circleArc.prodMap isOpenEmbedding_circleArc, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.map_apply, circleArc_zero]
    exact ⟨fun h => Prod.ext h.2 h.1, by rintro rfl; exact ⟨rfl, rfl⟩⟩
  · ext p
    simp [circleArc_eq_one]
  · ext p
    simp [circleArc_eq_one]

/-- Any circle `w = s` crosses any circle `z = t` once. -/
theorem crossOnce_level_upright (s t : Circle) : CrossOnce (level s) (upright t) := by
  have h := (crossOnce_image_homeomorph (Homeomorph.mulRight ((t, s) : Circle × Circle))).2
    crossOnce_level_upright_one
  rwa [show Homeomorph.mulRight ((t, s) : Circle × Circle) '' level 1 = level s by
      ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; simp_all,
        fun h => ⟨x * (t, s)⁻¹, by simp_all, inv_mul_cancel_right x _⟩⟩,
    show Homeomorph.mulRight ((t, s) : Circle × Circle) '' upright 1 = upright t by
      ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; simp_all,
        fun h => ⟨x * (t, s)⁻¹, by simp_all, inv_mul_cancel_right x _⟩⟩] at h

/-- A circle across two different parallel circles is the middle of a chain of three. -/
theorem isCurveChain_three {s s' : Circle} (hs : s ≠ s') (t : Circle) :
    IsCurveChain ![level s, upright t, level s'] := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · fin_cases i
    exacts [isSimpleClosedCurve_level s, isSimpleClosedCurve_upright t,
      isSimpleClosedCurve_level s']
  · fin_cases i <;> fin_cases j <;> simp_all
    exacts [crossOnce_level_upright s t, (crossOnce_level_upright s' t).symm]
  · fin_cases i <;> fin_cases j <;> simp_all
    exact disjoint_level hs

/-- A circle `w = s` and a circle `z = t` form a chain of two. -/
theorem isCurveChain_two (s t : Circle) : IsCurveChain ![level s, upright t] := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · fin_cases i
    exacts [isSimpleClosedCurve_level s, isSimpleClosedCurve_upright t]
  · fin_cases i <;> fin_cases j <;> simp_all
    exact crossOnce_level_upright s t
  · omega

/-- Two different parallel circles are not neighbours in a chain. -/
theorem not_isCurveChain_parallel {s s' : Circle} (hs : s ≠ s') :
    ¬ IsCurveChain ![level s, level s'] := fun h =>
  not_crossOnce_of_disjoint
    (disjoint_level hs)
    (h.crossOnce 0 1 rfl)

/-- The circles `w = 1`, `z = 1` and the diagonal cross pairwise: they are no chain. -/
theorem not_isCurveChain_triangle : ¬ IsCurveChain ![level 1, upright 1, diagonal] := fun h =>
  Set.disjoint_left.1 (h.disjoint 0 2 (by simp))
    (show ((1, 1) : Circle × Circle) ∈ level 1 from rfl)
    rfl

/-- The order matters: two parallel circles followed by a circle across them are no chain. -/
theorem not_isCurveChain_reordered {s s' : Circle} (hs : s ≠ s') (t : Circle) :
    ¬ IsCurveChain ![level s, level s', upright t] := fun h =>
  not_crossOnce_of_disjoint
    (disjoint_level hs)
    (h.crossOnce 0 1 rfl)

/-- The two axes of the plane cross once but are not a chain: they are not closed curves. -/
theorem not_isCurveChain_axes :
    ¬ IsCurveChain ![{p : ℝ × ℝ | p.2 = 0}, {p : ℝ × ℝ | p.1 = 0}] := fun h => by
  obtain ⟨γ, hγ, hr⟩ := h.isSimpleClosedCurve 0
  have hc : IsCompact {p : ℝ × ℝ | p.2 = 0} := by
    have h0 : range γ = {p : ℝ × ℝ | p.2 = 0} := hr
    exact h0 ▸ isCompact_range hγ.continuous
  obtain ⟨M, hM⟩ := (hc.image continuous_fst).bddAbove
  have := hM ⟨((M + 1, 0) : ℝ × ℝ), rfl, rfl⟩
  linarith

/-- The circles `w = 1` and `w = z²` meet in two points: they are no chain. -/
theorem not_isCurveChain_double :
    ¬ IsCurveChain ![level 1, {x : Circle × Circle | x.2 = x.1 ^ 2}] := fun h => by
  obtain ⟨φ, -, hab, -, -⟩ := h.crossOnce 0 1 rfl
  replace hab : level 1 ∩ {x : Circle × Circle | x.2 = x.1 ^ 2} = {φ (0, 0)} := hab
  have m : ∀ z : Circle, z ^ 2 = 1 → ((z, 1) : Circle × Circle) = φ (0, 0) := fun z hz => by
    have hm : ((z, 1) : Circle × Circle) ∈ level 1 ∩ {x : Circle × Circle | x.2 = x.1 ^ 2} :=
      ⟨rfl, hz.symm⟩
    rw [hab] at hm
    exact hm
  have h1 := m 1 (one_pow 2)
  have h2 := m (Circle.exp Real.pi) (by rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi])
  have h3 : ((Circle.exp Real.pi : Circle) : ℂ) = 1 := by
    rw [show Circle.exp Real.pi = 1 from congrArg Prod.fst (h2.trans h1.symm)]; rfl
  rw [Circle.coe_exp, Complex.exp_pi_mul_I] at h3
  norm_num at h3

/-- The circle of centre `(0, c)` through the origin of the plane, for `c = 1` or `c = -1`. -/
def touchingCircle (c : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - c) ^ 2 = 1}

/-- The two circles are simple closed curves. -/
theorem isSimpleClosedCurve_touchingCircle (c : ℝ) : IsSimpleClosedCurve (touchingCircle c) := by
  refine ⟨fun z : Circle => ((z : ℂ).re, (z : ℂ).im + c),
    (Continuous.isClosedEmbedding (by fun_prop) fun z w h => ?_).isEmbedding, ?_⟩
  · exact Circle.ext (Complex.ext (congrArg Prod.fst h) (by simpa using congrArg Prod.snd h))
  · ext p
    constructor
    · rintro ⟨z, rfl⟩
      have hz := Circle.normSq_coe z
      rw [Complex.normSq_apply] at hz
      show (z : ℂ).re ^ 2 + ((z : ℂ).im + c - c) ^ 2 = 1
      linarith [show (z : ℂ).re ^ 2 + ((z : ℂ).im + c - c) ^ 2 =
        (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im by ring]
    · intro hp
      have hw : Complex.mk p.1 (p.2 - c) ∈ Submonoid.unitSphere ℂ := by
        show Complex.mk p.1 (p.2 - c) ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
        exact hp
      exact ⟨⟨_, hw⟩, by simp⟩

/-- The two circles have only the origin in common. -/
theorem touchingCircle_inter : touchingCircle (-1) ∩ touchingCircle 1 = {((0, 0) : ℝ × ℝ)} := by
  ext p
  simp only [touchingCircle, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : p.2 = 0 := by nlinarith
    have hx : p.1 ^ 2 = 0 := by rw [hy] at h1; linarith
    exact Prod.ext (sq_eq_zero_iff.1 hx) hy
  · rintro rfl
    norm_num

/-- Non-example. Two circles of the plane which touch in one point without crossing are no
chain. -/
theorem not_isCurveChain_tangent :
    ¬ IsCurveChain ![touchingCircle (-1), touchingCircle 1] := fun h => by
  obtain ⟨φ, hφ, hab, ha, hb⟩ := h.crossOnce 0 1 rfl
  change touchingCircle (-1) ∩ touchingCircle 1 = {φ (0, 0)} at hab
  change φ ⁻¹' touchingCircle (-1) = _ at ha
  change φ ⁻¹' touchingCircle 1 = _ at hb
  rw [touchingCircle_inter, singleton_eq_singleton_iff] at hab
  -- the height over the first circle, which is positive on the second off the origin
  let σ : ℝ × ℝ → ℝ := fun q => q.1 ^ 2 + (q.2 + 1) ^ 2 - 1
  have hψ : Continuous fun p => ((0 : ℝ), σ (φ p)) := by
    have := hφ.continuous
    fun_prop
  have ha' : ∀ p : ℝ × ℝ, σ (φ p) = 0 ↔ p.2 = 0 := fun p => by
    rw [← show p ∈ φ ⁻¹' touchingCircle (-1) ↔ p.2 = 0 by rw [ha]; rfl]
    simp [σ, touchingCircle, sub_eq_zero]
  have haxis : ∀ t : ℝ, t ≠ 0 → 0 < σ (φ (0, t)) := fun t ht => by
    have h2 : φ (0, t) ∈ touchingCircle 1 :=
      (hb.symm ▸ (rfl : ((0 : ℝ), t).1 = 0) : ((0 : ℝ), t) ∈ φ ⁻¹' touchingCircle 1)
    simp only [touchingCircle, mem_ofPred_eq] at h2
    have hne : σ (φ (0, t)) ≠ 0 := fun e => ht ((ha' _).1 e)
    refine lt_of_le_of_ne ?_ hne.symm
    have : 0 ≤ (φ (0, t)).2 := by nlinarith
    simp only [σ]
    nlinarith
  have hall : ∀ p : ℝ × ℝ, 0 ≤ σ (φ p) := fun p => by
    rcases lt_trichotomy p.2 0 with hp | hp | hp
    · have hψ' : Continuous fun q : ℝ × ℝ => ((0 : ℝ), σ (φ (q.1, -q.2))) :=
        hψ.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (q.1, -q.2))
      have := snd_pos_of_snd_ne_zero hψ' (fun q hq e => neg_ne_zero.2 hq ((ha' _).1 e))
        (p := (0, 1)) (q := (p.1, -p.2)) one_pos (neg_pos.2 hp)
        (haxis (-1) (by norm_num))
      simpa using this.le
    · exact ((ha' p).2 hp).ge
    · exact (snd_pos_of_snd_ne_zero hψ (fun q hq e => hq ((ha' _).1 e)) (p := (0, 1)) (q := p)
        one_pos hp (haxis 1 one_ne_zero)).le
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hab ▸ hφ.isOpen_range.mem_nhds (mem_range_self (0, 0)) : range φ ∈ 𝓝 ((0, 0) : ℝ × ℝ))
  have hin : ((0, -(min ε 1 / 2)) : ℝ × ℝ) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    have h0 : 0 < min ε 1 := lt_min hε one_pos
    have h1 := min_le_left ε 1
    simp only [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (half_pos h0), max_lt_iff]
    constructor <;> linarith
  obtain ⟨p, hp⟩ := hball hin
  have := hall p
  rw [hp] at this
  have h0 : 0 < min ε 1 := lt_min hε one_pos
  have h1 := min_le_right ε 1
  simp only [σ] at this
  nlinarith

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The empty family is a chain. -/
theorem isCurveChain_zero (c : Fin 0 → Set X) : IsCurveChain c :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A chain of one curve is a simple closed curve. -/
theorem isCurveChain_one_iff (c : Fin 1 → Set X) :
    IsCurveChain c ↔ IsSimpleClosedCurve (c 0) :=
  ⟨fun h => h.isSimpleClosedCurve 0,
    fun h => ⟨fun i => by rwa [Subsingleton.elim i 0], fun i j => by omega, fun i j => by omega⟩⟩

/-- An initial part of a chain is a chain. -/
theorem isCurveChain_castLE {m : ℕ} {c : Fin n → Set X} (h : IsCurveChain c) (hm : m ≤ n) :
    IsCurveChain (c ∘ Fin.castLE hm) :=
  ⟨fun i => h.isSimpleClosedCurve _, fun i j e => h.crossOnce _ _ (by simpa using e),
    fun i j e => h.disjoint _ _ (by simpa using e)⟩

/-- A chain read backwards is a chain. -/
theorem isCurveChain_rev {c : Fin n → Set X} (h : IsCurveChain c) :
    IsCurveChain (c ∘ Fin.rev) :=
  ⟨fun i => h.isSimpleClosedCurve _,
    fun i j e => (h.crossOnce j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm,
    fun i j e => (h.disjoint j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm⟩

/-- Neighbours have one common point and other members none. -/
theorem encard_inter_eq {c : Fin n → Set X} (h : IsCurveChain c) {i j : Fin n} (hij : i < j) :
    (c i ∩ c j).encard = if (j : ℕ) = i + 1 then 1 else 0 := by
  split_ifs with e
  · exact (h.crossOnce i j e).encard_inter
  · rw [(h.disjoint i j (by omega)).inter_eq, encard_empty]

/-- Members of a chain with different labels are different sets. -/
theorem injective_of_isCurveChain {c : Fin n → Set X} (h : IsCurveChain c) :
    Function.Injective c := by
  intro i j e
  by_contra hne
  wlog hij : i < j generalizing i j
  · exact this e.symm (Ne.symm hne) (by omega)
  obtain ⟨γ, hγ, hr⟩ := h.isSimpleClosedCurve j
  rcases Nat.eq_or_lt_of_le (show (i : ℕ) + 1 ≤ j by omega) with h1 | h1
  · exact not_crossOnce_self (c j) (by simpa [e] using h.crossOnce i j h1.symm)
  · have hd := h.disjoint i j (by omega)
    rw [e, disjoint_self] at hd
    exact Set.Nonempty.ne_empty (hr ▸ range_nonempty γ) hd

end Surface.CurveChainSanity
