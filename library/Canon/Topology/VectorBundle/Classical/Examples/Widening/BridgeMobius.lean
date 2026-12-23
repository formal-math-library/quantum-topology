import Canon.Topology.VectorBundle.Classical.Examples
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

namespace MobiusBridge

open Bundle ComplexConjugate Real

/-- The point `(s, t)` of the strip goes to `t e^{πis}`, a vector of the fibre `mobiusLine` over
`e^{2πis}`.
Catalogue: ht-def-m-bius-bundle. -/
theorem mem_mobiusLine_strip (s t : ℝ) :
    (t : ℂ) * Complex.exp ((π * s : ℝ) * Complex.I) ∈ mobiusLine (Circle.exp (2 * π * s)) := by
  change _ = ((Circle.exp (2 * π * s) : Circle) : ℂ) * conj _
  rw [Circle.coe_exp, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_left_comm,
    ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Every vector `w` of the fibre over `e^{2πis}` is `t e^{πis}` for a real `t`: the segment
`{s} × ℝ` of the strip fills the fibre.
Catalogue: ht-def-m-bius-bundle. -/
theorem exists_real_of_mem_mobiusLine (s : ℝ) (w : ℂ)
    (hw : w ∈ mobiusLine (Circle.exp (2 * π * s))) :
    ∃ t : ℝ, (t : ℂ) * Complex.exp ((π * s : ℝ) * Complex.I) = w := by
  have hw' : w = Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) * conj w := by
    have h : w = ((Circle.exp (2 * π * s) : Circle) : ℂ) * conj w := hw
    rwa [Circle.coe_exp] at h
  set u := w * Complex.exp (-((π * s : ℝ) : ℂ) * Complex.I) with hu
  have hconj : conj (Complex.exp (-((π * s : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((π * s : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have hexp : Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I) *
      Complex.exp (-((π * s : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((π * s : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hreal : conj u = u := by
    rw [hu, map_mul, hconj]
    conv_rhs => rw [hw']
    rw [mul_comm (Complex.exp (((2 * π * s : ℝ) : ℂ) * Complex.I)), mul_assoc, hexp]
  have him : u.im = 0 := Complex.conj_eq_iff_im.1 hreal
  refine ⟨u.re, ?_⟩
  have hre : (u.re : ℂ) = u := Complex.ext (by simp) (by simp [him])
  rw [hre, hu, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Every vector `w` of the fibre over `z` is the image of a point `(s, t)` of `I × ℝ`.
Catalogue: ht-def-m-bius-bundle. -/
theorem exists_strip_of_mem_mobiusLine (z : Circle) (w : ℂ) (hw : w ∈ mobiusLine z) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t : ℝ,
      Circle.exp (2 * π * s) = z ∧ (t : ℂ) * Complex.exp ((π * s : ℝ) * Complex.I) = w := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective z
  set s := Int.fract (θ / (2 * π)) with hs
  have hz : Circle.exp (2 * π * s) = z := by
    rw [← hθ, Circle.exp_eq_exp]
    refine ⟨-⌊θ / (2 * π)⌋, ?_⟩
    rw [hs, Int.fract]
    push_cast
    field_simp
    ring
  rw [← hz] at hw
  obtain ⟨t, ht⟩ := exists_real_of_mem_mobiusLine s w hw
  exact ⟨s, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, t, hz, ht⟩

/-- On the strip `I × ℝ` the map identifies exactly the pairs `(0, t)`, `(1, −t)` (Hatcher's
relation): two points have the same image iff they are equal
or they are `(0, t)` and `(1, −t)` in some order.
Catalogue: ht-def-m-bius-bundle. -/
theorem strip_eq_iff {s s' t t' : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) :
    (Circle.exp (2 * π * s) = Circle.exp (2 * π * s') ∧
      (t : ℂ) * Complex.exp ((π * s : ℝ) * Complex.I) =
        (t' : ℂ) * Complex.exp ((π * s' : ℝ) * Complex.I)) ↔
      (s = s' ∧ t = t') ∨ (s = 0 ∧ s' = 1 ∧ t' = -t) ∨ (s = 1 ∧ s' = 0 ∧ t' = -t) := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  constructor
  · rintro ⟨hc, ht⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hc
    have hm' : s = s' + m := by
      have hpi : (2 * π) ≠ 0 := by positivity
      have := congrArg (· / (2 * π)) hm
      rw [mul_div_cancel_left₀ _ hpi, add_div, mul_div_cancel_left₀ _ hpi,
        mul_div_cancel_right₀ _ hpi] at this
      exact this
    have hmu : (m : ℝ) ≤ 1 := by linarith
    have hml : (-1 : ℝ) ≤ m := by linarith
    have hmu' : m ≤ 1 := by exact_mod_cast hmu
    have hml' : -1 ≤ m := by exact_mod_cast hml
    interval_cases m
    · right; left
      have h1 : s = 0 := by push_cast at hm'; linarith
      have h2 : s' = 1 := by push_cast at hm'; linarith
      subst h1 h2
      refine ⟨rfl, rfl, ?_⟩
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        Complex.exp_pi_mul_I] at ht
      have h : (t' : ℂ) = -(t : ℂ) := by linear_combination ht
      exact_mod_cast h
    · left
      have h1 : s = s' := by push_cast at hm'; linarith
      subst h1
      refine ⟨rfl, ?_⟩
      exact_mod_cast mul_right_cancel₀ (Complex.exp_ne_zero _) ht
    · right; right
      have h1 : s = 1 := by push_cast at hm'; linarith
      have h2 : s' = 0 := by push_cast at hm'; linarith
      subst h1 h2
      refine ⟨rfl, rfl, ?_⟩
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        Complex.exp_pi_mul_I] at ht
      have h : (t' : ℂ) = -(t : ℂ) := by linear_combination -ht
      exact_mod_cast h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · refine ⟨by simp, ?_⟩
      simp [Complex.exp_pi_mul_I]
    · refine ⟨by simp, ?_⟩
      simp [Complex.exp_pi_mul_I]

/-- The fibre over `e^{2πis}` is the real line spanned by `e^{πis}`, the image of `{s} × ℝ`.
Catalogue: ht-def-m-bius-bundle. -/
theorem mobiusLine_eq_span (s : ℝ) :
    mobiusLine (Circle.exp (2 * π * s)) = ℝ ∙ Complex.exp ((π * s : ℝ) * Complex.I) := by
  ext w
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hw
    obtain ⟨t, ht⟩ := exists_real_of_mem_mobiusLine s w hw
    exact ⟨t, by rw [Complex.real_smul]; exact ht⟩
  · rintro ⟨a, rfl⟩
    have h := mem_mobiusLine_strip s a
    rwa [Complex.real_smul]

/-- Each fibre `mobiusLine z` of `Mobius` is a real line: its `finrank` over `ℝ` is `1`.
Catalogue: ht-def-m-bius-bundle. -/
theorem finrank_mobiusLine (z : Circle) : Module.finrank ℝ (mobiusLine z) = 1 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have h : Circle.exp θ = Circle.exp (2 * π * (θ / (2 * π))) := by
    congr 1
    field_simp
  rw [h, mobiusLine_eq_span]
  exact finrank_span_singleton (Complex.exp_ne_zero _)

/-- The map `I × ℝ → E`, `(s, t) ↦ (e^{2πis}, t e^{πis})`, onto the total
space of `Mobius` (the subspace topology of `S¹ × ℂ`) is a quotient map. With `strip_eq_iff` the
total space is the quotient of `I × ℝ` by `(0, t) ∼ (1, −t)`, and its projection is induced by
`I × ℝ → I` followed by `I → S¹`, `s ↦ e^{2πis}`.
Catalogue: ht-def-m-bius-bundle. -/
theorem isQuotientMap_strip :
    Topology.IsQuotientMap (fun p : unitInterval × ℝ =>
      (⟨Circle.exp (2 * π * p.1), (⟨(p.2 : ℂ) * Complex.exp ((π * p.1 : ℝ) * Complex.I),
        mem_mobiusLine_strip p.1 p.2⟩ : mobiusLine (Circle.exp (2 * π * p.1)))⟩ :
        TotalSpace ℂ Mobius)) := by
  set q := (fun p : unitInterval × ℝ =>
      (⟨Circle.exp (2 * π * p.1), (⟨(p.2 : ℂ) * Complex.exp ((π * p.1 : ℝ) * Complex.I),
        mem_mobiusLine_strip p.1 p.2⟩ : mobiusLine (Circle.exp (2 * π * p.1)))⟩ :
        TotalSpace ℂ Mobius)) with hq
  let j : TotalSpace ℂ Mobius → Circle × ℂ := fun x =>
    TotalSpace.toProd Circle ℂ (VectorSubbundle.inclusion x)
  have hj : Topology.IsInducing j :=
    (Bundle.Trivial.isInducing_toProd Circle ℂ).comp (f := VectorSubbundle.inclusion) ⟨rfl⟩
  have hjinj : Function.Injective j := by
    rintro ⟨b, v⟩ ⟨b', v'⟩ h
    have h1 : b = b' := congrArg Prod.fst h
    subst h1
    have h2 : (show mobiusLine b from v).1 = (show mobiusLine b from v').1 := congrArg Prod.snd h
    exact congrArg (TotalSpace.mk b) (Subtype.ext h2)
  have hjq : Continuous (j ∘ q) := by
    change Continuous fun p : unitInterval × ℝ =>
      (Circle.exp (2 * π * p.1), (p.2 : ℂ) * Complex.exp ((π * p.1 : ℝ) * Complex.I))
    fun_prop
  have hproper : IsProperMap (j ∘ q) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hjq, fun K hK => ?_⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := Prod.snd) continuous_snd.continuousOn
    refine (isCompact_univ.prod (isCompact_Icc (a := -C) (b := C))).of_isClosed_subset
      (hK.isClosed.preimage hjq) fun p hp => ⟨Set.mem_univ _, ?_⟩
    have h := hC _ hp
    change ‖(p.2 : ℂ) * Complex.exp ((π * p.1 : ℝ) * Complex.I)‖ ≤ C at h
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h
    exact abs_le.1 h
  have hqsurj : Function.Surjective q := by
    rintro ⟨z, v⟩
    obtain ⟨s, hs, t, hz, ht⟩ :=
      exists_strip_of_mem_mobiusLine z (show mobiusLine z from v).1 (show mobiusLine z from v).2
    subst hz
    exact ⟨(⟨s, hs⟩, t), congrArg (TotalSpace.mk _) (Subtype.ext ht)⟩
  have hqcl : IsClosedMap q := by
    intro S hS
    have hpre : q '' S = j ⁻¹' ((j ∘ q) '' S) := by
      rw [Set.image_comp, hjinj.preimage_image]
    rw [hpre]
    exact (hproper.isClosedMap S hS).preimage hj.continuous
  exact hqcl.isQuotientMap (hj.continuous_iff.2 hjq) hqsurj

end MobiusBridge
