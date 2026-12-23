import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Spinors over unoriented frames

A frame of space given by a line and a normal vector is recorded by a complex null vector up to
sign, hence by a symmetric complex matrix of rank one and trace zero. Unit spinors map onto the
normalised such matrices, and the fibres are the orbits of the fourth roots of unity: the monodromy
of this covering tells a frame loop that lifts to spinors from one that does not.
-/

noncomputable section

open Complex

namespace Canon.Skein.FrameParity

/-- Complex `3 × 3` arrays. -/
abbrev Array3 : Type := Fin 3 → Fin 3 → ℂ

/-- The null vector of a spinor. -/
def nullVector (s : ℂ × ℂ) : Fin 3 → ℂ :=
  ![s.1 ^ 2 - s.2 ^ 2, I * (s.1 ^ 2 + s.2 ^ 2), -2 * s.1 * s.2]

/-- The square of a vector, as an array. -/
def quad (z : Fin 3 → ℂ) : Array3 := fun i j => z i * z j

/-- The sum of the squared moduli of the entries. -/
def sqNorm (G : Array3) : ℝ := ∑ i, ∑ j, normSq (G i j)

lemma sqNorm_smul (r : ℝ) (G : Array3) : sqNorm (r • G) = r ^ 2 * sqNorm G := by
  simp only [sqNorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [pow_two]

lemma sqNorm_nonneg (G : Array3) : 0 ≤ sqNorm G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _

lemma sqNorm_eq_zero_iff {G : Array3} : sqNorm G = 0 ↔ G = 0 := by
  rw [sqNorm, Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => normSq_nonneg _]
  simp only [Finset.mem_univ, true_implies,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _, normSq_eq_zero]
  exact ⟨fun h => funext fun i => funext fun j => h i j, fun h i j => by simp [h]⟩

@[fun_prop]
lemma continuous_sqNorm : Continuous sqNorm := by
  unfold sqNorm
  fun_prop

lemma sqNorm_quad_nullVector (s : ℂ × ℂ) :
    sqNorm (quad (nullVector s)) = 4 * (normSq s.1 + normSq s.2) ^ 4 := by
  simp [sqNorm, quad, nullVector, Fin.sum_univ_three, normSq_apply, pow_two]
  ring

/-- The unit spinors. -/
def Spinor : Type := {s : ℂ × ℂ // normSq s.1 + normSq s.2 = 1}

namespace Spinor

instance : TopologicalSpace Spinor :=
  inferInstanceAs (TopologicalSpace {s : ℂ × ℂ // normSq s.1 + normSq s.2 = 1})

instance : T2Space Spinor :=
  inferInstanceAs (T2Space {s : ℂ × ℂ // normSq s.1 + normSq s.2 = 1})

instance : CompactSpace Spinor := by
  refine (isCompact_iff_compactSpace (s := {s : ℂ × ℂ | normSq s.1 + normSq s.2 = 1})).1 ?_
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq (by fun_prop) continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset fun s hs => ?_)
  have h1 := normSq_nonneg s.1
  have h2 := normSq_nonneg s.2
  have hs' : normSq s.1 + normSq s.2 = 1 := hs
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  constructor <;>
    nlinarith [Complex.normSq_eq_norm_sq s.1, Complex.normSq_eq_norm_sq s.2, norm_nonneg s.1,
      norm_nonneg s.2]

/-- The fourth roots of unity act on unit spinors. -/
instance : MulAction (rootsOfUnity 4 ℂ) Spinor where
  smul g s := ⟨(((g : ℂˣ) : ℂ) * s.1.1, ((g : ℂˣ) : ℂ) * s.1.2), by
    have hg : ((g : ℂˣ) : ℂ) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (_root_.mem_rootsOfUnity 4 _).1 g.2, Units.val_one]
    have hn : normSq ((g : ℂˣ) : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_eq_one_of_pow_eq_one hg (by norm_num), one_pow]
    simp only [map_mul, hn, one_mul]
    exact s.2⟩
  one_smul s := Subtype.ext (Prod.ext (one_mul _) (one_mul _))
  mul_smul g h s := Subtype.ext (Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _))

lemma smul_val (g : rootsOfUnity 4 ℂ) (s : Spinor) :
    (g • s).1 = (((g : ℂˣ) : ℂ) * s.1.1, ((g : ℂˣ) : ℂ) * s.1.2) :=
  rfl

instance : ContinuousConstSMul (rootsOfUnity 4 ℂ) Spinor where
  continuous_const_smul g := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun s : Spinor => (g • s).1
    simp only [smul_val]
    have h : Continuous fun s : Spinor => s.1 := continuous_subtype_val
    fun_prop

lemma ne_zero (s : Spinor) : s.1.1 ≠ 0 ∨ s.1.2 ≠ 0 := by
  by_contra! h
  simpa [h.1, h.2] using s.2

instance : IsCancelSMul (rootsOfUnity 4 ℂ) Spinor where
  right_cancel' g h s e := by
    have e1 := congrArg (fun t : Spinor => t.1.1) e
    have e2 := congrArg (fun t : Spinor => t.1.2) e
    simp only [smul_val] at e1 e2
    refine Subtype.ext (Units.ext ?_)
    rcases s.ne_zero with hs | hs
    exacts [mul_right_cancel₀ hs e1, mul_right_cancel₀ hs e2]

lemma nullVector_smul (g : rootsOfUnity 4 ℂ) (s : Spinor) (i : Fin 3) :
    nullVector (g • s).1 i = ((g : ℂˣ) : ℂ) ^ 2 * nullVector s.1 i := by
  rw [smul_val]
  fin_cases i <;> simp [nullVector] <;> ring

/-- The normalised square of the null vector. -/
def frame (s : Spinor) : Array3 := (2 : ℝ)⁻¹ • quad (nullVector s.1)

lemma sqNorm_frame (s : Spinor) : sqNorm s.frame = 1 := by
  rw [frame, sqNorm_smul, sqNorm_quad_nullVector, s.2]
  norm_num

lemma nullVector_ne_zero (s : Spinor) : nullVector s.1 ≠ 0 := fun h => by
  have := s.sqNorm_frame
  rw [frame, show quad (nullVector s.1) = 0 by funext i j; simp [quad, h], smul_zero] at this
  simp [sqNorm] at this

lemma continuous_frame : Continuous frame := by
  have h : Continuous fun s : Spinor => s.1 := continuous_subtype_val
  unfold frame
  refine Continuous.const_smul
    (g := fun s : Spinor => quad (nullVector s.1)) ?_ (2 : ℝ)⁻¹
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [quad, nullVector] <;> fun_prop

/-- Spinors with the same frame differ by a fourth root of unity. -/
theorem frame_eq_iff {s t : Spinor} :
    s.frame = t.frame ↔ s ∈ MulAction.orbit (rootsOfUnity 4 ℂ) t := by
  constructor
  · intro h
    have hq : ∀ i j, nullVector s.1 i * nullVector s.1 j = nullVector t.1 i * nullVector t.1 j :=
      fun i j =>
        congrFun (congrFun (smul_right_injective Array3 (by norm_num : (2 : ℝ)⁻¹ ≠ 0) h) i) j
    obtain ⟨k, hk⟩ := Function.ne_iff.1 t.nullVector_ne_zero
    obtain ⟨ε, hεk⟩ : ∃ ε, ε = nullVector s.1 k / nullVector t.1 k := ⟨_, rfl⟩
    have hε : ε ^ 2 = 1 := by
      rw [hεk, div_pow, pow_two, hq k k, ← pow_two, div_self (pow_ne_zero 2 hk)]
    have hz : ∀ i, nullVector s.1 i = ε * nullVector t.1 i := fun i => by
      have h1 := hq i k
      have hε' : ε * nullVector t.1 k = nullVector s.1 k := hεk ▸ div_mul_cancel₀ _ hk
      refine mul_right_cancel₀ hk ?_
      linear_combination ε * h1 + (nullVector s.1 i * ε) * hε' -
        (nullVector s.1 i * nullVector t.1 k) * hε
    have z0 := hz 0
    have z1 := hz 1
    have z2 := hz 2
    simp [nullVector] at z0 z1 z2
    obtain ⟨s1, s2⟩ := s
    obtain ⟨t1, t2⟩ := t
    simp only at z0 z1 z2 ⊢
    obtain ⟨a, b⟩ := s1
    obtain ⟨c, d⟩ := t1
    simp only at z0 z1 z2
    have e1 : a ^ 2 = ε * c ^ 2 := by
      linear_combination z0 / 2 - I * z1 / 2 + (a ^ 2 + b ^ 2 - ε * (c ^ 2 + d ^ 2)) / 2 * I_mul_I
    have e2 : b ^ 2 = ε * d ^ 2 := by
      linear_combination -z0 / 2 - I * z1 / 2 + (a ^ 2 + b ^ 2 - ε * (c ^ 2 + d ^ 2)) / 2 * I_mul_I
    have e3 : a * b = ε * (c * d) := by linear_combination z2 / 2
    obtain ⟨g, hg2, hga, hgb⟩ : ∃ g : ℂ, g ^ 2 = ε ∧ a = g * c ∧ b = g * d := by
      by_cases hc : c = 0
      · have ha : a = 0 := sq_eq_zero_iff.1 (by rw [e1, hc]; ring)
        have hd : d ≠ 0 := fun hd => by simp [hc, hd] at t2
        exact ⟨b / d, by rw [div_pow, e2, mul_div_assoc, div_self (pow_ne_zero 2 hd), mul_one],
          by simp [ha, hc], (div_mul_cancel₀ b hd).symm⟩
      · have ha : a ≠ 0 := fun ha => by
          rw [ha] at e1
          rcases mul_eq_zero.1 (e1.symm.trans (zero_pow two_ne_zero)) with h | h
          · rw [h] at hε; simp at hε
          · exact hc (sq_eq_zero_iff.1 h)
        refine ⟨a / c, by rw [div_pow, e1, mul_div_assoc, div_self (pow_ne_zero 2 hc), mul_one],
          (div_mul_cancel₀ a hc).symm, mul_left_cancel₀ ha ?_⟩
        rw [e3]
        field_simp
        linear_combination -d * e1
    have hg4 : g ^ 4 = 1 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, hg2, hε]
    let u : ℂˣ := Units.mk0 g fun h => by simp [h] at hg4
    exact ⟨⟨u, (_root_.mem_rootsOfUnity 4 u).2 (Units.ext (by simpa [u] using hg4))⟩,
      Subtype.ext (Prod.ext hga.symm hgb.symm)⟩
  · rintro ⟨g, rfl⟩
    have hg : ((g : ℂˣ) : ℂ) ^ 4 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (_root_.mem_rootsOfUnity 4 _).1 g.2, Units.val_one]
    unfold frame quad
    congr 1
    funext i j
    simp only [nullVector_smul]
    linear_combination nullVector t.1 i * nullVector t.1 j * hg

end Spinor

/-- The normalised frames: the image of the unit spinors. -/
def FrameSpace : Set Array3 := Set.range Spinor.frame

/-- A symmetric array of rank one, trace zero and norm one is a normalised frame. -/
theorem mem_frameSpace {G : Array3} (hsymm : ∀ i j, G i j = G j i)
    (hminor : ∀ i j k l, G i j * G k l = G i l * G k j) (htr : G 0 0 + G 1 1 + G 2 2 = 0)
    (hnorm : sqNorm G = 1) : G ∈ FrameSpace := by
  obtain ⟨m, hm⟩ : ∃ m, G m m ≠ 0 := by
    by_contra! h
    have : G = 0 := funext fun i => funext fun j => by
      have := hminor i j j i
      rw [h i, h j, mul_zero, hsymm j i] at this
      exact mul_self_eq_zero.1 this
    simp [this, sqNorm] at hnorm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (G m m) two_pos
  have hc0 : c ≠ 0 := fun h => hm (by rw [← hc, h]; simp)
  set z : Fin 3 → ℂ := fun i => G i m / c
  have hz : ∀ i j, G i j = z i * z j := fun i j => by
    simp only [z]
    field_simp
    rw [hc, hsymm j m]
    linear_combination hminor i j m m
  have hnull : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := by
    rw [hz 0 0, hz 1 1, hz 2 2] at htr
    linear_combination htr
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((z 0 - I * z 1) / 2) two_pos
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_pow_nat_eq (-(z 0 + I * z 1) / 2) two_pos
  obtain ⟨b, hb, hab⟩ : ∃ b, b ^ 2 = -(z 0 + I * z 1) / 2 ∧ -2 * a * b = z 2 := by
    have : (-2 * a * b₀ - z 2) * (-2 * a * b₀ + z 2) = 0 := by
      linear_combination 4 * b₀ ^ 2 * ha + 2 * (z 0 - I * z 1) * hb₀ - hnull +
        z 1 ^ 2 * I_mul_I
    rcases mul_eq_zero.1 this with h | h
    · exact ⟨b₀, hb₀, sub_eq_zero.1 h⟩
    · exact ⟨-b₀, by rw [neg_sq, hb₀], by linear_combination -h⟩
  have hv : nullVector (a, b) = z := by
    funext i
    fin_cases i
    · show a ^ 2 - b ^ 2 = z 0
      linear_combination ha - hb
    · show I * (a ^ 2 + b ^ 2) = z 1
      linear_combination I * ha + I * hb - z 1 * I_mul_I
    · exact hab
  have hG : G = quad (nullVector (a, b)) := by rw [hv]; exact funext fun i => funext (hz i)
  have hn := sqNorm_quad_nullVector (a, b)
  rw [← hG, hnorm] at hn
  set n := normSq a + normSq b
  have hn0 : 0 ≤ n := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have hn2 : 2 * n ^ 2 = 1 := by nlinarith [sq_nonneg n]
  have hnpos : 0 < n := hn0.lt_of_ne fun h => by simp [← h] at hn2
  set r : ℂ := ((Real.sqrt n : ℝ) : ℂ)
  have hr : r ^ 2 = (n : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn0]
  have hr0 : r ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hr
    exact hnpos.ne' (ofReal_eq_zero.1 hr.symm)
  refine ⟨⟨(a / r, b / r), ?_⟩, ?_⟩
  · simp only [r, map_div₀, normSq_ofReal, ← pow_two, Real.sq_sqrt hn0]
    rw [← add_div]
    exact div_self hnpos.ne'
  · have hnv : nullVector (a / r, b / r) = fun i => nullVector (a, b) i / (n : ℂ) := by
      funext i
      have hnc : (n : ℂ) ≠ 0 := ofReal_ne_zero.2 hnpos.ne'
      fin_cases i
      · simp [nullVector, div_pow, hr]; field_simp
      · simp [nullVector, div_pow, hr]; field_simp
      · show -2 * (a / r) * (b / r) = -2 * a * b / (n : ℂ)
        rw [← hr]
        field_simp
    rw [hG]
    show (2 : ℝ)⁻¹ • quad (nullVector (a / r, b / r)) = _
    rw [hnv]
    funext i j
    have hn2' : (2 : ℂ) * (n : ℂ) ^ 2 = 1 := mod_cast hn2
    have hnc : (n : ℂ) ≠ 0 := ofReal_ne_zero.2 hnpos.ne'
    simp only [quad, Pi.smul_apply, Complex.real_smul]
    push_cast
    field_simp
    linear_combination -(nullVector (a, b) i * nullVector (a, b) j) * hn2'

/-- The frame of a unit spinor, as a point of the normalised frames. -/
def frameMap (s : Spinor) : FrameSpace := ⟨s.frame, s, rfl⟩

theorem isQuotientCoveringMap_frameMap : IsQuotientCoveringMap frameMap (rootsOfUnity 4 ℂ) := by
  have hc : Continuous frameMap := Spinor.continuous_frame.subtype_mk _
  have hs : Function.Surjective frameMap := fun ⟨_, s, hs⟩ => ⟨s, Subtype.ext hs⟩
  have hq : Topology.IsQuotientMap frameMap :=
    hc.isClosedMap.isQuotientMap hc hs
  exact hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    fun {_ _} => Subtype.ext_iff.trans Spinor.frame_eq_iff

end Canon.Skein.FrameParity

end
