import Canon.Topology.Knot.ColoredJones.Partition
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section

open scoped PowerSeries
open Polynomial QuantumSl2

universe u

namespace QuantumSl2

variable {𝕜 : Type*} [Field 𝕜]

/-- `P_0'' = P_0 = 1`. -/
theorem habiroPDoublePrime_zero (v : 𝕜ˣ) : habiroPDoublePrime v 0 = 1 := by
  simp [habiroPDoublePrime, habiroP, balancedFallingProd]

/-- `P_1'' = (V₁ - [2]) / ({3}{2})`, the normalisation in Habiro's `J_K(P_1'')`. -/
theorem habiroPDoublePrime_one (v : 𝕜ˣ) : habiroPDoublePrime v 1 =
    C (balancedNum v 3 * balancedNum v 2)⁻¹ * (X - C ((v : 𝕜) + ((v⁻¹ : 𝕜ˣ) : 𝕜))) := by
  simp [habiroPDoublePrime, habiroP, balancedFallingProd, Finset.prod_range_succ]

/-- Agreement of `QuantumSl2.habiroP` with the source's formula
`P_n = ∏_{i=0}^{n-1} (V₁ - v^{2i+1} - v^{-2i-1})`, the negative power written as an integer
power of the unit `v`.
Catalogue: qt-def-the-elements-p-n. -/
theorem habiroP_eq_prod_sub_zpow {A : Type*} [CommRing A] (v : Aˣ) (n : ℕ) :
    habiroP v n = ∏ i ∈ Finset.range n,
      (X - C ((v : A) ^ (2 * i + 1)) - C (((v ^ (-((2 * i + 1 : ℕ) : ℤ)) : Aˣ) : A))) := by
  unfold habiroP
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, C_add, sub_add_eq_sub_sub]

end QuantumSl2

namespace BottomTangle

/-- The endpoints lie in the open bottom face of the cube. -/
theorem endpoint_mem_bottomFace {n k : ℕ} (hk : k < 2 * n) :
    0 < (endpoint n k).1 ∧ (endpoint n k).1 < 1 ∧ (endpoint n k).2 = (1 / 2, 0) := by
  have hk' : (k : ℝ) + 1 ≤ 2 * n := by exact_mod_cast Nat.succ_le_of_lt hk
  refine ⟨?_, ?_, rfl⟩
  · show 0 < ((k : ℝ) + 1) / (2 * n + 1)
    positivity
  · show ((k : ℝ) + 1) / (2 * n + 1) < 1
    rw [div_lt_one (by positivity)]
    linarith

/-- The two ends of a component are distinct points. -/
theorem endpoint_ne (n k : ℕ) : endpoint n (2 * k) ≠ endpoint n (2 * k + 1) := by
  intro h
  have h1 : ((((2 * k : ℕ) : ℝ) + 1) / (2 * n + 1)) = (((2 * k + 1 : ℕ) : ℝ) + 1) / (2 * n + 1) :=
    congrArg Prod.fst h
  rw [div_left_inj' (by positivity)] at h1
  push_cast at h1
  linarith

/-- Distinct components of an embedded bottom tangle are disjoint. -/
theorem Embedded.disjoint_range {n : ℕ} (T : Embedded n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Set.range (T.arc i)) (Set.range (T.arc j)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  exact hij (congrArg Prod.fst (@T.injective (j, t) (i, s) ht)).symm

/-- A component is an arc, not a loop: its two ends differ. -/
theorem Embedded.arc_zero_ne_one {n : ℕ} (T : Embedded n) (i : Fin n) : T.arc i 0 ≠ T.arc i 1 :=
  fun h => absurd (congrArg (fun p : Fin n × unitInterval => (p.2 : ℝ))
    (@T.injective (i, 0) (i, 1) h)) (by norm_num)

/-- Degenerate case: the empty bottom tangle is a boundary bottom tangle. -/
theorem Embedded.isBoundary_of_zero (T : Embedded 0) : T.IsBoundary :=
  ⟨Fin.elim0, by intro i; exact i.elim0, fun i => i.elim0⟩

/-- Each Seifert surface of a boundary bottom tangle is connected and two-sided, and contains its
component together with the bottom segment joining the component's ends (the two make up its
manifold boundary); in particular it is never the component alone. -/
theorem Embedded.IsBoundary.exists_surface_ne_range {n : ℕ} {T : Embedded n}
    (hT : T.IsBoundary) :
    ∃ F : Fin n → Set (ℝ × ℝ × ℝ), ∀ i, IsConnected (F i) ∧
      Set.range (T.arc i) ∪ segment ℝ (endpoint n (2 * (i : ℕ))) (endpoint n (2 * (i : ℕ) + 1))
        ⊆ F i ∧ F i ≠ Set.range (T.arc i) ∧
      ∃ c : F i × Set.Icc (-1 : ℝ) 1 → ℝ × ℝ × ℝ,
        Topology.IsEmbedding c ∧ ∀ x, c (x, ⟨0, by norm_num, by norm_num⟩) = x := by
  obtain ⟨F, -, hF⟩ := hT
  refine ⟨F, fun i => ?_⟩
  obtain ⟨-, -, hconn, _, hb, c, hc, hc0⟩ := hF i
  have hsub : Set.range (T.arc i) ∪
      segment ℝ (endpoint n (2 * (i : ℕ))) (endpoint n (2 * (i : ℕ) + 1)) ⊆ F i := by
    rw [← hb]
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  refine ⟨hconn, hsub, fun heq => ?_, c, hc, hc0⟩
  have hm : (1 / 2 : ℝ) • endpoint n (2 * (i : ℕ)) + (1 / 2 : ℝ) • endpoint n (2 * (i : ℕ) + 1) ∈
      segment ℝ (endpoint n (2 * (i : ℕ))) (endpoint n (2 * (i : ℕ) + 1)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  obtain ⟨t, ht⟩ : _ ∈ Set.range (T.arc i) := heq ▸ hsub (Or.inr hm)
  have hd : (0 : ℝ) < 2 * n + 1 := by positivity
  have key : ∀ k : ℕ, (endpoint n k).1 * (2 * n + 1) = k + 1 := fun k => by
    simp only [endpoint]
    field_simp
  have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1 * (2 * n + 1)) ht
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_mul, mul_assoc, key] at h1
  push_cast at h1
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · rw [show t = 0 from Subtype.ext h0.symm, T.arc_zero, key] at h1
    push_cast at h1
    linarith
  rcases eq_or_lt_of_le t.2.2 with h2 | h2
  · rw [show t = 1 from Subtype.ext h2, T.arc_one, key] at h1
    push_cast at h1
    linarith
  have hint := T.mem_interior i t h0 h2
  rw [ht, Set.Icc_prod_eq, Set.Icc_prod_eq, interior_prod_eq, interior_prod_eq, interior_Icc,
    interior_Icc, interior_Icc] at hint
  have h3 := hint.2.2.1
  simp [endpoint] at h3

/-- The trivial bottom knot: the half-circle of radius `1/6` over the bottom segment, in the plane
`y = 1/2`, from `endpoint 1 1 = (2/3, 1/2, 0)` to `endpoint 1 0 = (1/3, 1/2, 0)`. -/
def Embedded.halfCircle : Embedded 1 where
  arc _ t := (1 / 2 + (1 - 2 * (t : ℝ)) / 6, 1 / 2, Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2) / 6)
  continuous_arc _ := by fun_prop
  injective := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have h1 : (s : ℝ) = t := by
      have := congrArg Prod.fst h
      simp only at this
      linarith
    exact Prod.ext (Subsingleton.elim i j) (Subtype.ext h1)
  mem_interior _ t h0 h1 := by
    have h0' : (0 : ℝ) < t := h0
    have h1' : (t : ℝ) < 1 := h1
    have hpos : 0 < 1 - (1 - 2 * (t : ℝ)) ^ 2 := by nlinarith
    have hle : Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith)
    have hsq := Real.sqrt_pos.2 hpos
    rw [Set.Icc_prod_eq, Set.Icc_prod_eq, interior_prod_eq, interior_prod_eq, interior_Icc,
      interior_Icc, interior_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [Prod.fst_zero, Prod.snd_zero,
      Prod.fst_one, Prod.snd_one] <;> linarith
  arc_zero _ := by
    simp only [endpoint, Set.Icc.coe_zero]
    norm_num
  arc_one _ := by
    simp only [endpoint, Set.Icc.coe_one]
    norm_num

section

open scoped Manifold
open Complex

namespace HalfDisc

/-- The closed half-disc of radius `1/6` about `(1/2, 1/2, 0)` in the plane `y = 1/2`, as the
image of the closed unit disc of `ℂ`, each vertical chord mapped affinely. -/
def toCube (z : ℂ) : ℝ × ℝ × ℝ :=
  (1 / 2 + z.re / 6, 1 / 2, (z.im + Real.sqrt (1 - z.re ^ 2)) / 12)

/-- The inverse of `toCube` on the half-disc. -/
def ofCube (p : ℝ × ℝ × ℝ) : ℂ :=
  ((6 * (p.1 - 1 / 2) : ℝ) : ℂ) +
    ((12 * p.2.2 - Real.sqrt (1 - (6 * (p.1 - 1 / 2)) ^ 2) : ℝ) : ℂ) * I

theorem continuous_toCube : Continuous toCube := by
  unfold toCube; fun_prop

theorem continuous_ofCube : Continuous ofCube := by
  unfold ofCube; fun_prop

theorem ofCube_toCube (z : ℂ) : ofCube (toCube z) = z := by
  have h : 6 * (1 / 2 + z.re / 6 - 1 / 2) = z.re := by ring
  apply Complex.ext
  · simp only [ofCube, toCube, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, h]
    ring
  · simp only [ofCube, toCube, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, h]
    ring

/-- The half-disc. -/
def surface : Set (ℝ × ℝ × ℝ) := toCube '' Metric.closedBall 0 1

theorem mem_closedBall_iff (z : ℂ) : z ∈ Metric.closedBall (0 : ℂ) 1 ↔ normSq z ≤ 1 := by
  rw [mem_closedBall_zero_iff, normSq_eq_norm_sq, sq_le_one_iff₀ (norm_nonneg z)]

theorem re_sq_le (z : ℂ) (hz : normSq z ≤ 1) : z.re ^ 2 ≤ 1 := by
  rw [normSq_apply] at hz; nlinarith

theorem abs_im_le (z : ℂ) (hz : normSq z ≤ 1) : |z.im| ≤ Real.sqrt (1 - z.re ^ 2) :=
  Real.abs_le_sqrt (by rw [normSq_apply] at hz; nlinarith)

theorem surface_subset_Icc : surface ⊆ Set.Icc 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall_iff] at hz
  have h1 := re_sq_le z hz
  have h2 := abs_im_le z hz
  have h3 : Real.sqrt (1 - z.re ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have h4 := abs_le.1 h2
  have h5 : z.re ≤ 1 := by nlinarith
  have h6 : -1 ≤ z.re := by nlinarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp only [toCube, Prod.fst_zero, Prod.snd_zero,
    Prod.fst_one, Prod.snd_one] <;> linarith

theorem isCompact_surface : IsCompact surface :=
  (isCompact_closedBall 0 1).image continuous_toCube

theorem isConnected_surface : IsConnected surface :=
  ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩).image _
    continuous_toCube.continuousOn

theorem snd_fst_of_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ surface) : p.2.1 = 1 / 2 := by
  obtain ⟨z, -, rfl⟩ := hp
  rfl

/-- A point of the closed upper half-plane as a point of `EuclideanHalfSpace 2` (clamped). -/
def toHalf (w : ℂ) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 ![max w.im 0, w.re], by simp⟩

theorem continuous_toHalf : Continuous toHalf := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Complex.continuous_im.max continuous_const
  · exact Complex.continuous_re

/-- A point of `EuclideanHalfSpace 2` as a point of `ℂ`. -/
def ofHalf (y : EuclideanHalfSpace 2) : ℂ := ((y.1 1 : ℝ) : ℂ) + ((y.1 0 : ℝ) : ℂ) * I

theorem continuous_ofHalf : Continuous ofHalf := by
  unfold ofHalf
  have h0 : Continuous fun y : EuclideanHalfSpace 2 => y.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
  have h1 : Continuous fun y : EuclideanHalfSpace 2 => y.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
  fun_prop

/-- The Cayley transform `z ↦ i (s + z) / (s - z)` (`s = ±1`), the closed unit disc minus `s` onto
the closed upper half-plane, unit circle to real line. -/
def cayley (s : ℝ) (z : ℂ) : ℂ := I * (s + z) / (s - z)

/-- Its inverse `w ↦ s (w - i) / (w + i)`. -/
def cayleyInv (s : ℝ) (w : ℂ) : ℂ := s * (w - I) / (w + I)

theorem im_cayley {s : ℝ} (hs : s ^ 2 = 1) (z : ℂ) :
    (cayley s z).im = (1 - normSq z) / normSq ((s : ℂ) - z) := by
  have h : (cayley s z).im = (s ^ 2 - normSq z) / normSq ((s : ℂ) - z) := by
    simp only [cayley, div_im, mul_re, mul_im, I_re, I_im, add_re, add_im, sub_re, sub_im,
      ofReal_re, ofReal_im, normSq_apply]
    ring
  rw [h, hs]

theorem add_I_ne_zero {w : ℂ} (hw : 0 ≤ w.im) : w + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem normSq_cayleyInv_le {s : ℝ} (hs : s ^ 2 = 1) {w : ℂ} (hw : 0 ≤ w.im) :
    normSq (cayleyInv s w) ≤ 1 := by
  have hne := add_I_ne_zero hw
  have hpos : 0 < normSq (w + I) := normSq_pos.2 hne
  rw [cayleyInv, map_div₀, map_mul, normSq_ofReal, div_le_one hpos]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

theorem cayleyInv_ne {s : ℝ} (hs : s ^ 2 = 1) {w : ℂ} (hw : 0 ≤ w.im) : cayleyInv s w ≠ s := by
  have hne := add_I_ne_zero hw
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h
    rw [ofReal_eq_zero] at h
    rw [h] at hs
    norm_num at hs
  intro h
  rw [cayleyInv, div_eq_iff hne] at h
  have : (s : ℂ) * (2 * I) = 0 := by linear_combination -h
  simp [hs0, I_ne_zero] at this

theorem cayleyInv_cayley {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ} (hz : z ≠ s) :
    cayleyInv s (cayley s z) = z := by
  have hd : (s : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h
    rw [h] at hs'
    norm_num at hs'
  have hw : cayley s z + I = 2 * I * s / (s - z) := by
    rw [cayley]
    field_simp
    ring
  rw [cayleyInv, hw, div_div_eq_mul_div, cayley]
  field_simp
  ring

theorem cayley_cayleyInv {s : ℝ} (hs : s ^ 2 = 1) {w : ℂ} (hw : 0 ≤ w.im) :
    cayley s (cayleyInv s w) = w := by
  have hne := add_I_ne_zero hw
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hs0 : (s : ℂ) ≠ 0 := by
    intro h
    rw [h] at hs'
    norm_num at hs'
  have hd : (s : ℂ) - cayleyInv s w = 2 * I * s / (w + I) := by
    rw [cayleyInv]
    field_simp
    ring
  have hd0 : (s : ℂ) - cayleyInv s w ≠ 0 := by
    rw [hd]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs0) hne
  rw [cayley, div_eq_iff hd0, hd, cayleyInv]
  field_simp
  ring

theorem toHalf_ofHalf (y : EuclideanHalfSpace 2) : toHalf (ofHalf y) = y := by
  have hy := y.2
  apply Subtype.ext
  ext i
  fin_cases i
  · simp [toHalf, ofHalf, hy]
  · simp [toHalf, ofHalf]

theorem ofHalf_toHalf {w : ℂ} (hw : 0 ≤ w.im) : ofHalf (toHalf w) = w := by
  apply Complex.ext <;> simp [toHalf, ofHalf, hw]

theorem im_ofHalf_nonneg (y : EuclideanHalfSpace 2) : 0 ≤ (ofHalf y).im := by
  simpa [ofHalf] using y.2

theorem im_cayley_nonneg {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ} (hz : normSq z ≤ 1) :
    0 ≤ (cayley s z).im := by
  rw [im_cayley hs]
  exact div_nonneg (by linarith) (normSq_nonneg _)

theorem ofCube_mem {x : surface} : normSq (ofCube x.1) ≤ 1 := by
  obtain ⟨_, z, hz, rfl⟩ := x
  rw [ofCube_toCube]
  exact (mem_closedBall_iff z).1 hz

/-- The Cayley chart of the half-disc centred away from `s`. -/
def chart (s : ℝ) (hs : s ^ 2 = 1) : OpenPartialHomeomorph surface (EuclideanHalfSpace 2) where
  toFun x := toHalf (cayley s (ofCube x.1))
  invFun y := ⟨toCube (cayleyInv s (ofHalf y)), Set.mem_image_of_mem _
    ((mem_closedBall_iff _).2 (normSq_cayleyInv_le hs (im_ofHalf_nonneg y)))⟩
  source := {x | ofCube x.1 ≠ s}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' y _ := by
    show ofCube (toCube _) ≠ s
    rw [ofCube_toCube]
    exact cayleyInv_ne hs (im_ofHalf_nonneg y)
  left_inv' x hx := by
    obtain ⟨_, z, hz, rfl⟩ := x
    have hx' : z ≠ s := by simpa [ofCube_toCube] using hx
    apply Subtype.ext
    show toCube (cayleyInv s (ofHalf (toHalf (cayley s (ofCube (toCube z)))))) = toCube z
    rw [ofCube_toCube, ofHalf_toHalf (im_cayley_nonneg hs ((mem_closedBall_iff z).1 hz)),
      cayleyInv_cayley hs hx']
  right_inv' y _ := by
    show toHalf (cayley s (ofCube (toCube _))) = y
    rw [ofCube_toCube, cayley_cayleyInv hs (im_ofHalf_nonneg y), toHalf_ofHalf]
  open_source := isOpen_ne_fun (continuous_ofCube.comp continuous_subtype_val) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuous_toHalf.comp_continuousOn ?_
    have h : Continuous fun x : surface => ofCube x.1 :=
      continuous_ofCube.comp continuous_subtype_val
    exact ContinuousOn.div (continuousOn_const.mul (continuousOn_const.add h.continuousOn))
      (continuousOn_const.sub h.continuousOn) fun x hx => sub_ne_zero.2 (Ne.symm hx)
  continuousOn_invFun := by
    refine Continuous.continuousOn (Continuous.subtype_mk (continuous_toCube.comp ?_) _)
    exact Continuous.div (continuous_const.mul (continuous_ofHalf.sub continuous_const))
      (continuous_ofHalf.add continuous_const) fun y => add_I_ne_zero (im_ofHalf_nonneg y)

/-- The two Cayley charts, centred away from `1` and from `-1`. -/
@[instance_reducible]
def chartedSpace : ChartedSpace (EuclideanHalfSpace 2) surface where
  atlas := {chart 1 (by norm_num), chart (-1) (by norm_num)}
  chartAt x := if ofCube x.1 = 1 then chart (-1) (by norm_num) else chart 1 (by norm_num)
  mem_chart_source x := by
    split_ifs with h
    · show ofCube x.1 ≠ ((-1 : ℝ) : ℂ)
      rw [h]
      norm_num
    · exact h
  chart_mem_atlas x := by
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

attribute [local instance] chartedSpace

theorem zero_eq_toHalf_cayley_iff {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ} (hz : normSq z ≤ 1)
    (hzs : z ≠ s) : 0 = (toHalf (cayley s z)).1 0 ↔ normSq z = 1 := by
  have hd : 0 < normSq ((s : ℂ) - z) := normSq_pos.2 (sub_ne_zero.2 (Ne.symm hzs))
  have h := im_cayley_nonneg hs hz
  simp only [toHalf, PiLp.toLp_apply, Matrix.cons_val_zero, max_eq_left h]
  rw [im_cayley hs, eq_comm, div_eq_zero_iff, sub_eq_zero, eq_comm]
  exact ⟨fun h => h.resolve_right hd.ne', Or.inl⟩

theorem mem_boundary_iff (x : surface) :
    x ∈ (𝓡∂ 2).boundary surface ↔ normSq (ofCube x.1) = 1 := by
  show extChartAt (𝓡∂ 2) x x ∈ frontier (Set.range (𝓡∂ 2)) ↔ _
  rw [extChartAt_coe, frontier_range_modelWithCornersEuclideanHalfSpace]
  show 0 = (chartAt (EuclideanHalfSpace 2) x x).1 0 ↔ _
  change 0 = ((if ofCube x.1 = 1 then chart (-1) (by norm_num) else chart 1 (by norm_num)) x).1 0
    ↔ _
  split_ifs with h
  · exact zero_eq_toHalf_cayley_iff (by norm_num) ofCube_mem (by rw [h]; norm_num)
  · exact zero_eq_toHalf_cayley_iff (by norm_num) ofCube_mem h

theorem image_boundary :
    Subtype.val '' (𝓡∂ 2).boundary surface = toCube '' {z | normSq z = 1} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨_, z, hz, rfl⟩ := x
    rw [mem_boundary_iff, ofCube_toCube] at hx
    exact ⟨z, hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hm : toCube z ∈ surface :=
      Set.mem_image_of_mem _ ((mem_closedBall_iff z).2 (le_of_eq hz))
    refine ⟨⟨_, hm⟩, ?_, rfl⟩
    rw [mem_boundary_iff]
    show normSq (ofCube (toCube z)) = 1
    rw [ofCube_toCube, hz]

theorem toCube_circle :
    toCube '' {z | normSq z = 1} = Set.range (Embedded.halfCircle.arc 0) ∪
      segment ℝ (endpoint 1 (2 * ((0 : Fin 1) : ℕ))) (endpoint 1 (2 * ((0 : Fin 1) : ℕ) + 1)) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Set.mem_ofPred_eq, normSq_apply] at hz
    have hre : z.re ^ 2 ≤ 1 := by nlinarith
    have hS : Real.sqrt (1 - z.re ^ 2) = |z.im| := by
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    rcases le_or_gt 0 z.im with him | him
    · rw [abs_of_nonneg him] at hS
      refine Or.inl ⟨⟨(1 - z.re) / 2, by constructor <;> nlinarith⟩, ?_⟩
      have h12 : 1 - 2 * ((1 - z.re) / 2) = z.re := by ring
      simp only [Embedded.halfCircle, toCube, h12, hS]
      congr 2
      ring
    · rw [abs_of_neg him] at hS
      refine Or.inr ⟨(1 - z.re) / 2, (1 + z.re) / 2, by nlinarith, by nlinarith, by ring, ?_⟩
      simp only [endpoint, toCube, hS, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      norm_num
      constructor <;> ring
  · rintro (⟨t, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩)
    · have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hnn : 0 ≤ 1 - (1 - 2 * (t : ℝ)) ^ 2 := by nlinarith
      refine ⟨((1 - 2 * t : ℝ) : ℂ) + ((Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2) : ℝ) : ℂ) * I,
        ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, normSq_apply, add_re, add_im, ofReal_re, ofReal_im, mul_re,
          mul_im, I_re, I_im]
        nlinarith [Real.sq_sqrt hnn]
      · simp only [Embedded.halfCircle, toCube, add_re, add_im, ofReal_re, ofReal_im, mul_re,
          mul_im, I_re, I_im, mul_zero, sub_zero, add_zero, zero_add, mul_one]
        congr 2
        ring
    · have hnn : 0 ≤ 1 - (b - a) ^ 2 := by nlinarith
      refine ⟨((b - a : ℝ) : ℂ) - ((Real.sqrt (1 - (b - a) ^ 2) : ℝ) : ℂ) * I, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq, normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, mul_re,
          mul_im, I_re, I_im]
        nlinarith [Real.sq_sqrt hnn]
      · simp only [endpoint, toCube, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re,
          I_im, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        norm_num
        refine ⟨?_, ?_⟩ <;> linear_combination (-1 / 2 : ℝ) * hab

/-- The bicollar `(x, s) ↦ x + (0, s, 0)` of the half-disc. -/
def collar (p : surface × Set.Icc (-1 : ℝ) 1) : ℝ × ℝ × ℝ := p.1.1 + (0, p.2.1, 0)

theorem isEmbedding_collar : Topology.IsEmbedding collar := by
  have := isCompact_iff_compactSpace.1 isCompact_surface
  refine (Continuous.isClosedEmbedding (by unfold collar; fun_prop) ?_).isEmbedding
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hx := snd_fst_of_mem x.2
  have hy := snd_fst_of_mem y.2
  have h2 : (s : ℝ) = t := by
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    simp only [collar, Prod.snd_add, Prod.fst_add] at this
    linarith
  have h1 : x = y := by
    apply Subtype.ext
    have := h
    simp only [collar, h2] at this
    exact add_right_cancel this
  rw [h1, Subtype.ext h2]

end HalfDisc

end

/-- Test (`n = 1`): the half-circle bottom knot bounds its half-disc. -/
theorem Embedded.isBoundary_trivial : Embedded.halfCircle.IsBoundary := by
  refine ⟨fun _ => HalfDisc.surface, Subsingleton.pairwise, fun i => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  refine ⟨HalfDisc.surface_subset_Icc, HalfDisc.isCompact_surface, HalfDisc.isConnected_surface,
    HalfDisc.chartedSpace, ?_, HalfDisc.collar, HalfDisc.isEmbedding_collar, fun x => ?_⟩
  · rw [HalfDisc.image_boundary, HalfDisc.toCube_circle]
  · simp [HalfDisc.collar]

/-- Example: the trivial 2-component bottom tangle, two half-circles of radius `1/10` over the
bottom segments, in the plane `y = 1/2`: component `i` from
`endpoint 2 (2i+1) = ((2i+2)/5, 1/2, 0)` to `endpoint 2 (2i) = ((2i+1)/5, 1/2, 0)`, centred at
`x = (3 + 4i)/10`. -/
def Embedded.twoHalfCircles : Embedded 2 where
  arc i t := ((3 + 4 * ((i : ℕ) : ℝ)) / 10 + (1 - 2 * (t : ℝ)) / 10, 1 / 2,
    Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2) / 10)
  continuous_arc _ := by fun_prop
  injective := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have h1 := congrArg Prod.fst h
    simp only at h1
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hij1 : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith
    have hij2 : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith
    have hij3 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast hij1
    have hij4 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast hij2
    have hij : (i : ℕ) = (j : ℕ) := by omega
    have hijR : ((i : ℕ) : ℝ) = (j : ℕ) := by exact_mod_cast hij
    have hst : (s : ℝ) = t := by linarith
    exact Prod.ext (Fin.ext hij) (Subtype.ext hst)
  mem_interior i t h0 h1 := by
    have h0' : (0 : ℝ) < t := h0
    have h1' : (t : ℝ) < 1 := h1
    have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hi1 : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have hpos : 0 < 1 - (1 - 2 * (t : ℝ)) ^ 2 := by nlinarith
    have hle : Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2) ≤ 1 :=
      Real.sqrt_le_one.2 (by nlinarith)
    have hsq := Real.sqrt_pos.2 hpos
    rw [Set.Icc_prod_eq, Set.Icc_prod_eq, interior_prod_eq, interior_prod_eq, interior_Icc,
      interior_Icc, interior_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] <;> linarith
  arc_zero i := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [endpoint, Set.Icc.coe_zero]
      push_cast
      ring
    · rfl
    · simp only [Set.Icc.coe_zero]
      norm_num [endpoint]
  arc_one i := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [endpoint, Set.Icc.coe_one]
      push_cast
      ring
    · rfl
    · simp only [Set.Icc.coe_one]
      norm_num [endpoint]

/-- The first component lies strictly left of the plane `x = 1/2`. -/
theorem Embedded.twoHalfCircles_fst_lt (t : unitInterval) :
    (Embedded.twoHalfCircles.arc 0 t).1 < 1 / 2 := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  simp only [Embedded.twoHalfCircles, Fin.val_zero, Nat.cast_zero]
  linarith

/-- The second component lies strictly right of the plane `x = 1/2`; with the previous
statement, the two components are split by a plane (the tangle is the 2-component unlink's). -/
theorem Embedded.lt_twoHalfCircles_fst (t : unitInterval) :
    1 / 2 < (Embedded.twoHalfCircles.arc 1 t).1 := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  simp only [Embedded.twoHalfCircles, Fin.val_one, Nat.cast_one]
  linarith

/-- The two components are different arcs (they are disjoint by
`Embedded.disjoint_range`; here, concretely, they are separated by `x = 1/2`). -/
theorem Embedded.twoHalfCircles_arc_ne :
    Embedded.twoHalfCircles.arc 0 ≠ Embedded.twoHalfCircles.arc 1 := by
  intro h
  have h1 := Embedded.twoHalfCircles_fst_lt 0
  have h2 := Embedded.lt_twoHalfCircles_fst 0
  rw [h] at h1
  linarith

end BottomTangle

namespace YoungDiagram

/-- The first row of `λ(n)` has length `n - |λ|`. -/
theorem mem_complete_zero (μ : YoungDiagram) (n : ℕ) (h : μ.cells.card + μ.rowLen 0 ≤ n)
    (j : ℕ) : (0, j) ∈ μ.complete n h ↔ j < n - μ.cells.card := by
  rw [complete, mem_ofRowLens]
  simp

/-- The rows of `λ(n)` below the first are the rows of `λ`. -/
theorem mem_complete_succ (μ : YoungDiagram) (n : ℕ) (h : μ.cells.card + μ.rowLen 0 ≤ n)
    (i j : ℕ) : (i + 1, j) ∈ μ.complete n h ↔ (i, j) ∈ μ := by
  rw [complete, mem_ofRowLens, mem_iff_lt_rowLen]
  simp only [List.length_cons, List.getElem_cons_succ, get_rowLens, length_rowLens]
  constructor
  · rintro ⟨-, hj⟩
    exact hj
  · intro hj
    have := mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le j) (mem_iff_lt_rowLen.2 hj))
    exact ⟨by omega, hj⟩

theorem youngSymmetrizer_of_oneRow (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.1 = 0) :
    μ.youngSymmetrizer = ∑ σ, MonoidAlgebra.of ℚ (Equiv.Perm μ.cells) σ := by
  have hrow : (Finset.univ.filter fun σ : Equiv.Perm μ.cells => ∀ c, (σ c).1.1 = c.1.1) =
      Finset.univ := Finset.filter_true_of_mem fun σ _ c => (h _ (σ c).2).trans (h _ c.2).symm
  have hcol : (Finset.univ.filter fun σ : Equiv.Perm μ.cells => ∀ c, (σ c).1.2 = c.1.2) = {1} := by
    ext σ
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hσ
      exact Equiv.ext fun c =>
        Subtype.ext (Prod.ext ((h _ (σ c).2).trans (h _ c.2).symm) (hσ.2 c))
    · rintro rfl
      exact ⟨Finset.mem_univ _, fun c => rfl⟩
  rw [youngSymmetrizer, hrow, hcol, Finset.sum_singleton, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_smul, map_one, mul_one]

/-- For a one-row diagram, `c_μ` is fixed by left multiplication by every permutation
(`π_{(n)}` is the trivial representation). -/
theorem of_mul_youngSymmetrizer_of_oneRow (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.1 = 0)
    (τ : Equiv.Perm μ.cells) :
    MonoidAlgebra.of ℚ _ τ * μ.youngSymmetrizer = μ.youngSymmetrizer := by
  rw [youngSymmetrizer_of_oneRow μ h, Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => (map_mul _ τ σ).symm

/-- `dim π_{(n)} = 1`. -/
theorem finrank_spechtModule_of_oneRow (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.1 = 0) :
    Module.finrank ℚ μ.spechtModule = 1 := by
  have hinv : ∀ a : MonoidAlgebra ℚ (Equiv.Perm μ.cells),
      ∃ r : ℚ, a * μ.youngSymmetrizer = r • μ.youngSymmetrizer := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => exact ⟨1, by rw [one_smul, of_mul_youngSymmetrizer_of_oneRow μ h]⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, by rw [add_mul, hr, hs, add_smul]⟩
    | smul r x hx =>
      obtain ⟨s, hs⟩ := hx
      exact ⟨r * s, by rw [smul_mul_assoc, hs, smul_smul]⟩
  have hne : μ.youngSymmetrizer ≠ 0 := by
    intro h0
    have h1 := congrArg (fun x => x.coeff 1) h0
    rw [youngSymmetrizer_of_oneRow μ h, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (1 : Equiv.Perm μ.cells)] at h1
    · have h2 : (MonoidAlgebra.of ℚ (Equiv.Perm μ.cells) 1).coeff 1 = 1 := by
        show (Finsupp.single (1 : Equiv.Perm μ.cells) (1 : ℚ)) 1 = 1
        exact Finsupp.single_eq_same
      exact one_ne_zero (h2.symm.trans h1)
    · intro σ _ hσ
      show (Finsupp.single σ (1 : ℚ)) 1 = 0
      rw [Finsupp.single_apply, if_neg hσ]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  have heq : μ.spechtModule.restrictScalars ℚ = ℚ ∙ μ.youngSymmetrizer := by
    ext x
    rw [Submodule.restrictScalars_mem, spechtModule, Ideal.mem_span_singleton',
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨r, hr⟩ := hinv a
      exact ⟨r, hr.symm⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r • 1, by rw [smul_mul_assoc, one_mul]⟩
  show Module.finrank ℚ (μ.spechtModule.restrictScalars ℚ) = 1
  rw [heq]
  exact finrank_span_singleton hne

/-- `P_∅ = 1`: `∅(n) = (n)`, `π_{(n)}` is trivial. -/
theorem dimensionPolynomial_bot : (⊥ : YoungDiagram).dimensionPolynomial = 1 := by
  have hb : ∀ m, (⊥ : YoungDiagram).cells.card + (⊥ : YoungDiagram).rowLen 0 ≤ m := by
    intro m
    have h1 : (⊥ : YoungDiagram).rowLen 0 = 0 := by
      by_contra hne
      exact notMem_bot _ (mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne))
    rw [cells_bot, Finset.card_empty, h1]
    exact Nat.zero_le m
  have key : ∀ m (hm : (⊥ : YoungDiagram).cells.card + (⊥ : YoungDiagram).rowLen 0 ≤ m),
      Module.finrank ℚ ((⊥ : YoungDiagram).complete m hm).spechtModule = 1 := by
    intro m hm
    refine finrank_spechtModule_of_oneRow _ fun x hx => ?_
    obtain ⟨i, j⟩ := x
    cases i with
    | zero => rfl
    | succ i => exact absurd ((mem_complete_succ ⊥ m hm i j).1 hx) (notMem_bot _)
  have hex : ∃ p : ℚ[X], ∀ᶠ n : ℕ in Filter.atTop,
      ∀ hn : (⊥ : YoungDiagram).cells.card + (⊥ : YoungDiagram).rowLen 0 ≤ n,
        p.eval (n : ℚ) = Module.finrank ℚ ((⊥ : YoungDiagram).complete n hn).spechtModule :=
    ⟨1, Filter.Eventually.of_forall fun n hn => by rw [key, eval_one, Nat.cast_one]⟩
  rw [dimensionPolynomial, dif_pos hex]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hex.choose_spec
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => ((m + N : ℕ) : ℚ)) (fun a b hab => by simpa using hab) fun m => ?_)
  show eval ((m + N : ℕ) : ℚ) hex.choose = eval ((m + N : ℕ) : ℚ) 1
  rw [hN (m + N) (Nat.le_add_left N m) (hb _), key, eval_one, Nat.cast_one]

/-- Characterisation of `P_λ`: a polynomial `p` with `p(n) = dim π_{λ(n)}` for all `n ≫ 0` is
`P_λ` (for `λ = (1)` it forces `P_{(1)} = X - 1`, so `P_λ := 1` and `P_λ` interpolating `dim π_λ`
both fail it). -/
theorem dimensionPolynomial_eq_of_eventually (μ : YoungDiagram) (p : ℚ[X])
    (hp : ∀ᶠ n : ℕ in Filter.atTop, ∀ hn : μ.cells.card + μ.rowLen 0 ≤ n,
      p.eval (n : ℚ) = Module.finrank ℚ (μ.complete n hn).spechtModule) :
    μ.dimensionPolynomial = p := by
  have hex : ∃ p : ℚ[X], ∀ᶠ n : ℕ in Filter.atTop, ∀ hn : μ.cells.card + μ.rowLen 0 ≤ n,
      p.eval (n : ℚ) = Module.finrank ℚ (μ.complete n hn).spechtModule := ⟨p, hp⟩
  rw [dimensionPolynomial, dif_pos hex]
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hex.choose_spec.and hp)
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun m : ℕ => ((m + N + μ.cells.card + μ.rowLen 0 : ℕ) : ℚ))
    (fun a b hab => by simpa using hab) fun m => ?_)
  have hn : μ.cells.card + μ.rowLen 0 ≤ m + N + μ.cells.card + μ.rowLen 0 := by omega
  obtain ⟨h1, h2⟩ := hN (m + N + μ.cells.card + μ.rowLen 0) (by omega)
  show eval _ hex.choose = eval _ p
  rw [h1 hn, h2 hn]

/-- In a one-column diagram only the identity preserves every row. -/
theorem filter_rowPreserving_of_oneCol (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.2 = 0) :
    (Finset.univ.filter fun σ : Equiv.Perm μ.cells => ∀ c, (σ c).1.1 = c.1.1) = {1} := by
  ext σ
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · intro hσ
    exact Equiv.ext fun c =>
      Subtype.ext (Prod.ext (hσ.2 c) ((h _ (σ c).2).trans (h _ c.2).symm))
  · rintro rfl
    exact ⟨Finset.mem_univ _, fun c => rfl⟩

/-- In a one-column diagram every permutation preserves every column. -/
theorem filter_colPreserving_of_oneCol (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.2 = 0) :
    (Finset.univ.filter fun σ : Equiv.Perm μ.cells => ∀ c, (σ c).1.2 = c.1.2) = Finset.univ :=
  Finset.filter_true_of_mem fun σ _ c => (h _ (σ c).2).trans (h _ c.2).symm

/-- For a one-column diagram, the row factor of `c_μ` is `1` and `c_μ = Σ_σ sgn(σ) σ` is the
antisymmetrizer (the column factor is what is left). -/
theorem youngSymmetrizer_of_oneCol (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.2 = 0) :
    μ.youngSymmetrizer =
      ∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℚ) • MonoidAlgebra.of ℚ (Equiv.Perm μ.cells) σ := by
  rw [youngSymmetrizer, filter_rowPreserving_of_oneCol μ h, filter_colPreserving_of_oneCol μ h,
    Finset.sum_singleton, map_one, one_mul]

/-- For a one-column diagram, left multiplication by `τ` scales `c_μ` by `sgn(τ)`
(`π_{(1^n)}` is the sign representation). -/
theorem of_mul_youngSymmetrizer_of_oneCol (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.2 = 0)
    (τ : Equiv.Perm μ.cells) :
    MonoidAlgebra.of ℚ _ τ * μ.youngSymmetrizer =
      ((Equiv.Perm.sign τ : ℤ) : ℚ) • μ.youngSymmetrizer := by
  have hs : ((Equiv.Perm.sign τ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [youngSymmetrizer, filter_rowPreserving_of_oneCol μ h, filter_colPreserving_of_oneCol μ h,
    Finset.sum_singleton, map_one, one_mul, Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  rw [mul_smul_comm, ← map_mul, smul_smul, Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul,
    Int.cast_mul, ← mul_assoc, hs, one_mul]

/-- `dim π_{(1^n)} = 1` (the sign representation; without the column factor `c_μ` would be `1`
and `π_μ` the whole group algebra, of dimension `|μ|!`). -/
theorem finrank_spechtModule_of_oneCol (μ : YoungDiagram) (h : ∀ x ∈ μ.cells, x.2 = 0) :
    Module.finrank ℚ μ.spechtModule = 1 := by
  have hinv : ∀ a : MonoidAlgebra ℚ (Equiv.Perm μ.cells),
      ∃ r : ℚ, a * μ.youngSymmetrizer = r • μ.youngSymmetrizer := by
    intro a
    induction a using MonoidAlgebra.induction_on with
    | of g => exact ⟨_, of_mul_youngSymmetrizer_of_oneCol μ h g⟩
    | add x y hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, by rw [add_mul, hr, hs, add_smul]⟩
    | smul r x hx =>
      obtain ⟨s, hs⟩ := hx
      exact ⟨r * s, by rw [smul_mul_assoc, hs, smul_smul]⟩
  have hne : μ.youngSymmetrizer ≠ 0 := by
    intro h0
    rw [youngSymmetrizer, filter_rowPreserving_of_oneCol μ h, filter_colPreserving_of_oneCol μ h,
      Finset.sum_singleton, map_one, one_mul] at h0
    have h1 := congrArg (fun x => x.coeff 1) h0
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single (1 : Equiv.Perm μ.cells)] at h1
    · simp at h1
    · intro σ _ hσ
      simp [hσ]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  have heq : μ.spechtModule.restrictScalars ℚ = ℚ ∙ μ.youngSymmetrizer := by
    ext x
    rw [Submodule.restrictScalars_mem, spechtModule, Ideal.mem_span_singleton',
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨r, hr⟩ := hinv a
      exact ⟨r, hr.symm⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r • 1, by rw [smul_mul_assoc, one_mul]⟩
  show Module.finrank ℚ (μ.spechtModule.restrictScalars ℚ) = 1
  rw [heq]
  exact finrank_span_singleton hne

/-- Degenerate case: `l^0` is the empty diagram. -/
theorem rectangle_zero_right (l : ℕ) : rectangle l 0 = ⊥ := by
  ext x
  simp [YoungDiagram.rectangle]

/-- Degenerate case: `0^m` is the empty diagram. -/
theorem rectangle_zero_left (m : ℕ) : rectangle 0 m = ⊥ := by
  ext x
  simp [YoungDiagram.rectangle]

/-- `l^m` has `m` rows of length `l`. -/
theorem mem_rectangle (l m i j : ℕ) : (i, j) ∈ rectangle l m ↔ i < m ∧ j < l := by
  show (i, j) ∈ Finset.range m ×ˢ Finset.range l ↔ _
  simp

/-- `3^2` (three columns of two cells) has first row of length `3`. -/
theorem rectangle_rowLen : (rectangle 3 2).rowLen 0 = 3 := by
  refine le_antisymm (not_lt.1 fun h => ?_) (mem_iff_lt_rowLen.1 ((mem_rectangle 3 2 0 2).2
    (by norm_num)))
  exact absurd ((mem_rectangle 3 2 0 3).1 (mem_iff_lt_rowLen.2 h)).2 (by norm_num)

end YoungDiagram

namespace LieAlgebra.SpecialUnitary

theorem diagonal_mem_su {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (hd : ∀ i, star (d i) = -d i) (ht : ∑ i, d i = 0) : Matrix.diagonal d ∈ su n := by
  show star (Matrix.diagonal d) = -Matrix.diagonal d ∧ (Matrix.diagonal d).trace = 0
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_neg,
    Matrix.trace_diagonal, ht]
  exact ⟨congrArg Matrix.diagonal (funext hd), rfl⟩

theorem basicInnerProduct_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ)
    (hd : Matrix.diagonal d ∈ su n) :
    basicInnerProduct n ⟨_, hd⟩ ⟨_, hd⟩ = -((∑ i, d i * d i).re / (8 * Real.pi ^ 2)) := by
  show -((Matrix.diagonal d * Matrix.diagonal d).trace.re / _) = _
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

theorem coroot_two_mem :
    Matrix.diagonal ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I)] ∈
      su (Fin 2) :=
  diagonal_mem_su _ (fun i => by fin_cases i <;> simp)
    (by rw [Fin.sum_univ_two]; simp)

/-- On `su(2)`, the generator `2πi·diag(1, -1)` of `ker(exp)` on the maximal torus has
`{X, X} = 1` (the level-one normalisation; `-tr/(4π²)` would give `2`, the opposite sign `-1`). -/
theorem basicInnerProduct_coroot_two :
    basicInnerProduct (Fin 2) ⟨_, coroot_two_mem⟩ ⟨_, coroot_two_mem⟩ = 1 := by
  rw [basicInnerProduct_diagonal, Fin.sum_univ_two]
  have h : ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I)] 0 *
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I)] 0 +
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I)] 1 *
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I)] 1 =
      ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) := by
    show 2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) +
      -(2 * (Real.pi : ℂ) * Complex.I) * -(2 * (Real.pi : ℂ) * Complex.I) = _
    push_cast
    linear_combination (8 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  rw [h, Complex.ofReal_re, neg_div, neg_neg, div_self (by positivity)]

theorem coroot_three_mem :
    Matrix.diagonal ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I), 0] ∈
      su (Fin 3) :=
  diagonal_mem_su _ (fun i => by fin_cases i <;> simp)
    (by rw [Fin.sum_univ_three]; simp)

/-- The same coroot in `su(3)` also has `{X, X} = 1`: the normalisation does not depend on `n`
(the Killing form `2n·tr` would). -/
theorem basicInnerProduct_coroot_three :
    basicInnerProduct (Fin 3) ⟨_, coroot_three_mem⟩ ⟨_, coroot_three_mem⟩ = 1 := by
  rw [basicInnerProduct_diagonal, Fin.sum_univ_three]
  have h : ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I), 0] 0 *
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I), 0] 0 +
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I), 0] 1 *
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I), 0] 1 +
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I), 0] 2 *
      ![2 * (Real.pi : ℂ) * Complex.I, -(2 * (Real.pi : ℂ) * Complex.I), 0] 2 =
      ((-(8 * Real.pi ^ 2) : ℝ) : ℂ) := by
    show 2 * (Real.pi : ℂ) * Complex.I * (2 * (Real.pi : ℂ) * Complex.I) +
      -(2 * (Real.pi : ℂ) * Complex.I) * -(2 * (Real.pi : ℂ) * Complex.I) + 0 * 0 = _
    push_cast
    linear_combination (8 * (Real.pi : ℂ) ^ 2) * Complex.I_sq
  rw [h, Complex.ofReal_re, neg_div, neg_neg, div_self (by positivity)]

/-- Non-instance: the scalar `i·1 ∈ u(2)` is skew-Hermitian but not in `su(2)`. -/
theorem smul_one_not_mem_su : Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∉ su (Fin 2) := by
  intro h
  have h2 : (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 := (show _ ∧ _ from h).2
  simp at h2

section BilinearForm

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The basic inner product is symmetric. -/
theorem basicInnerProduct_symm {n : Type*} [Fintype n] [DecidableEq n] (A B : su n) :
    basicInnerProduct n A B = basicInnerProduct n B A := by
  show -(((A : Matrix n n ℂ) * B).trace.re / _) = -(((B : Matrix n n ℂ) * A).trace.re / _)
  rw [Matrix.trace_mul_comm]

/-- The basic inner product is invariant under the adjoint action of `su(n)` on itself. -/
theorem basicInnerProduct_lie {n : Type*} [Fintype n] [DecidableEq n] (C A B : su n) :
    basicInnerProduct n ⁅C, A⁆ B + basicInnerProduct n A ⁅C, B⁆ = 0 := by
  show -((((⁅C, A⁆ : su n) : Matrix n n ℂ) * B).trace.re / _) +
    -(((A : Matrix n n ℂ) * ((⁅C, B⁆ : su n) : Matrix n n ℂ)).trace.re / _) = 0
  rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket, Ring.lie_def, Ring.lie_def,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm (C : Matrix n n ℂ) (A * B), Matrix.mul_assoc]
  simp only [Complex.sub_re]
  ring

/-- On `su(n)` the trace form is `tr (A A) = -∑ |a_ij|²`. -/
theorem trace_mul_self_re {n : Type*} [Fintype n] [DecidableEq n] (A : su n) :
    ((A : Matrix n n ℂ) * A).trace.re = -∑ i, ∑ j, Complex.normSq ((A : Matrix n n ℂ) i j) := by
  have hA : star (A : Matrix n n ℂ) = -A := A.2.1
  rw [Matrix.trace, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (A : Matrix n n ℂ) j i = -star ((A : Matrix n n ℂ) i j) := by
    have := congrFun (congrFun hA j) i
    rw [Matrix.star_apply, Matrix.neg_apply] at this
    rw [this, neg_neg]
  rw [h1, mul_neg, Complex.neg_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- The basic inner product is positive definite. -/
theorem basicInnerProduct_pos {n : Type*} [Fintype n] [DecidableEq n] (A : su n) (hA : A ≠ 0) :
    0 < basicInnerProduct n A A := by
  show 0 < -(((A : Matrix n n ℂ) * A).trace.re / (8 * Real.pi ^ 2))
  rw [trace_mul_self_re, neg_div, neg_neg]
  apply div_pos _ (by positivity)
  obtain ⟨i, j, hij⟩ : ∃ i j, (A : Matrix n n ℂ) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hA (Subtype.ext (Matrix.ext h))
  have h1 : 0 < Complex.normSq ((A : Matrix n n ℂ) i j) := Complex.normSq_pos.2 hij
  calc 0 < Complex.normSq ((A : Matrix n n ℂ) i j) := h1
    _ ≤ ∑ j', Complex.normSq ((A : Matrix n n ℂ) i j') :=
      Finset.single_le_sum (f := fun j' => Complex.normSq ((A : Matrix n n ℂ) i j'))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', Complex.normSq ((A : Matrix n n ℂ) i' j') :=
      Finset.single_le_sum (f := fun i' => ∑ j', Complex.normSq ((A : Matrix n n ℂ) i' j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)

/-- The basic inner product on `su(2)` in coordinates: for `A = [[i a, b], [-conj b, -i a]]` one
has `{A, A} = (a² + |b|²) / (4π²)`. The trace condition enters through the lower right entry:
on all skew-Hermitian matrices the formula fails at `diag(i, 0)`. -/
theorem basicInnerProduct_self_fin_two (A : su (Fin 2)) :
    basicInnerProduct (Fin 2) A A =
      (((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im ^ 2 +
        Complex.normSq ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1)) / (4 * Real.pi ^ 2) := by
  have hA : star (A : Matrix (Fin 2) (Fin 2) ℂ) = -A := A.2.1
  have ht : (A : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 := A.2.2
  show -(((A : Matrix (Fin 2) (Fin 2) ℂ) * A).trace.re / (8 * Real.pi ^ 2)) = _
  rw [trace_mul_self_re, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h10 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = -star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 1) := by
    have := congrFun (congrFun hA 1) 0
    rw [Matrix.star_apply, Matrix.neg_apply] at this
    rw [this, neg_neg]
  have h00 : star ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = -(A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    have := congrFun (congrFun hA 0) 0
    rwa [Matrix.star_apply, Matrix.neg_apply] at this
  have h11 : (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    rw [Matrix.trace_fin_two] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have hre : ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 0 := by
    have := congrArg Complex.re h00
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
    linarith
  rw [h10, h11, Complex.normSq_neg, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj,
    Complex.normSq_apply ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0), hre]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end BilinearForm

end LieAlgebra.SpecialUnitary

namespace LieGroup

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

/-- Inhabitant: a commutative Lie group has an adjoint action (the trivial one: conjugation is
the identity, whose derivative is the identity). -/
theorem AdjointAction.nonempty_of_commGroup [CommGroup G] : Nonempty (AdjointAction I G) := by
  refine ⟨⟨1, fun g A => ?_⟩⟩
  have hc : (fun x : G => g * x * g⁻¹) = id :=
    funext fun x => show g * x * g⁻¹ = x by rw [_root_.mul_comm g x, mul_inv_cancel_right]
  rw [hc, mfderiv_id]
  rfl

/-- In `IG`, conjugating `A ∈ 𝔤` by `g ∈ G` is `Ad(g) A = d(x ↦ g x g⁻¹)₁ A`. -/
theorem IG.conj_ofAdd [Group G] (Ad : AdjointAction I G) (g : G) (A : GroupLieAlgebra I G) :
    (⟨1, g⟩ : IG Ad) * ⟨Multiplicative.ofAdd A, 1⟩ * (⟨1, g⟩ : IG Ad)⁻¹ =
      ⟨Multiplicative.ofAdd
        (show GroupLieAlgebra I G from mfderiv I I (fun x => g * x * g⁻¹) 1 A), 1⟩ := by
  ext
  · simp [Ad.apply_ofAdd]
  · simp

/-- For a commutative Lie group, `Ad` is trivial and `IG = 𝔤 × G` is commutative. -/
theorem IG.mul_comm [CommGroup G] (Ad : AdjointAction I G) (a b : IG Ad) : a * b = b * a := by
  have hAd : ∀ g y, Ad.toHom g y = y := by
    intro g y
    have hc : (fun x : G => g * x * g⁻¹) = id :=
      funext fun x => show g * x * g⁻¹ = x by rw [_root_.mul_comm g x, mul_inv_cancel_right]
    have hm : mfderiv I I (fun x : G => g * x * g⁻¹) 1 (Multiplicative.toAdd y) =
        Multiplicative.toAdd y := by
      rw [hc, mfderiv_id]
      rfl
    rw [← ofAdd_toAdd y, Ad.apply_ofAdd]
    exact congrArg Multiplicative.ofAdd hm
  ext
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hAd, hAd, _root_.mul_comm]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, _root_.mul_comm]

end LieGroup

namespace InnerProductSpace.Core

/-- Degenerate case: `1·E = E`. -/
theorem rescale_one_inner {𝕜 F : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
    (cd : InnerProductSpace.Core 𝕜 F) (x y : F) :
    (cd.rescale 1 one_pos).inner x y = cd.inner x y := by
  show ((1 : ℝ) : 𝕜) * cd.inner x y = cd.inner x y
  rw [RCLike.ofReal_one, one_mul]

/-- In `2·ℂ`, `⟪1, i⟫ = 2i` (linear in the second slot, factor `2`, not `4` or `√2`). -/
theorem rescale_two_complex :
    ((InnerProductSpace.toCore : InnerProductSpace.Core ℂ ℂ).rescale 2 two_pos).inner 1
      Complex.I = 2 * Complex.I := by
  show ((2 : ℝ) : ℂ) * (Complex.I * star (1 : ℂ)) = 2 * Complex.I
  simp

end InnerProductSpace.Core

end

noncomputable section

open scoped Manifold

namespace QT.Witnesses.Topology.Knot.ColoredJones.Partition

/-- The adjoint action `Ad : U(1) → Aut(𝔲(1))` of the circle group on its Lie algebra
`T₁ U(1) ≅ ℝ`: trivial, since `x ↦ g x g⁻¹` is the identity of the abelian group `U(1)`.
See more: atiyah-tqft-1988, §3.2 c), p. 185 (`G` a compact Lie group; here `G = U(1)`).
Catalogue: qt-def-the-group-ig. -/
def adU1 : LieGroup.AdjointAction (𝓡 1) Circle where
  toHom := 1
  apply_ofAdd g A := by
    have hc : (fun x : Circle => g * x * g⁻¹) = id :=
      funext fun x => show g * x * g⁻¹ = x by rw [mul_comm g x, mul_inv_cancel_right]
    rw [hc, mfderiv_id]
    rfl

end QT.Witnesses.Topology.Knot.ColoredJones.Partition

end
