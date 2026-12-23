import Canon.Lemmas.Topology.CompactMoebiusBand
import Canon.Lemmas.Topology.IBundle
import Canon.Published2.MobiusBand
import Canon.Published2.OpenMobiusBand.Sanity
import Canon.Topology.IBundle

/-!
# Tests for the Möbius band

* Two points of the square represent one point of the band exactly when they are equal or are
  `(0, t)` and `(1, 1 - t)`.
* The band is homeomorphic over the circle to the band in `Circle × ℂ` between the square roots, and
  to the part `|t| ≤ 1` of the open Möbius band, with the same core circle.
* The projection is a fibre bundle with fibre `[0, 1]` (`IsIBundle`) and not a product.  It has two
  charts whose change of coordinates is the identity over one arc and a reflection over the other.
* The core circle is a section, a closed embedding, and runs through the midpoints of the fibres.
-/

namespace Published2.MobiusBandSanity

open Bundle Topology
open scoped Real
open MobiusBand (mk core)

/-- The square lies in the strip as the part `|t| ≤ 1`. -/
def toStrip (p : unitInterval × unitInterval) : unitInterval × ℝ := (p.1, 2 * p.2 - 1)

/-- The identifications in the square and in the strip agree. -/
theorem mk_toStrip_eq_iff (p q : unitInterval × unitInterval) :
    OpenMobiusBand.mk (toStrip p) = OpenMobiusBand.mk (toStrip q) ↔
      p = q ∨ (p.1 = 0 ∧ q = (1, unitInterval.symm p.2)) ∨
        (q.1 = 0 ∧ p = (1, unitInterval.symm q.2)) := by
  rw [OpenMobiusBandSanity.mk_eq_mk_iff]
  simp only [toStrip, Prod.ext_iff, Subtype.ext_iff, unitInterval.coe_symm_eq]
  refine or_congr (and_congr_right' ?_) (or_congr (and_congr_right' (and_congr_right' ?_))
    (and_congr_right' (and_congr_right' ?_)))
  all_goals constructor <;> intro h <;> linarith

/-- Two points of the square represent the same point of the Möbius band exactly when they are
equal or are `(0, t)` and `(1, 1 - t)` in some order: nothing else is identified. -/
theorem mk_eq_mk_iff (p q : unitInterval × unitInterval) :
    mk p = mk q ↔ p = q ∨ (p.1 = 0 ∧ q = (1, unitInterval.symm p.2)) ∨
      (q.1 = 0 ∧ p = (1, unitInterval.symm q.2)) := by
  constructor
  · intro h
    refine (mk_toStrip_eq_iff p q).1 ?_
    exact congrArg (Quot.lift (fun p => OpenMobiusBand.mk (toStrip p))
      fun p q h => (mk_toStrip_eq_iff p q).2 (.inr (.inl h))) h
  · rintro (rfl | h | h)
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h : mk q = mk p).symm

/-- The Möbius band is the band of the pairs `(z, v)` in `Circle × ℂ` with `v` on the segment
between the square roots of `z`: the square is wound onto it, over the circle, by
`(s, t) ↦ (exp (2πis), (2t - 1) exp (πis))`. -/
theorem exists_homeomorph_compactMoebiusBand :
    ∃ e : MobiusBand ≃ₜ CompactMoebiusBand, (∀ x, (e x).proj = x.proj) ∧
      ∀ p : unitInterval × unitInterval, e (mk p) = CompactMoebiusBand.mk (Circle.exp (π * p.1))
        (2 * p.2 - 1) (CompactMoebiusBand.two_mul_sub_one_mem p.2) := by
  let f₀ (p : unitInterval × unitInterval) : CompactMoebiusBand :=
    CompactMoebiusBand.mk (Circle.exp (π * p.1)) (2 * p.2 - 1)
      (CompactMoebiusBand.two_mul_sub_one_mem p.2)
  have hsq (x : ℝ) : Circle.exp (π * x) ^ 2 = Circle.exp (2 * π * x) := by
    rw [← Circle.exp_nsmul]
    congr 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hw (p : unitInterval × unitInterval) :
      (f₀ p).1 = OpenMobiusBandSanity.wind (toStrip p) := by
    refine Prod.ext (hsq p.1) ?_
    change ((2 * p.2 - 1 : ℝ) : ℂ) * (Circle.exp (π * p.1) : ℂ) = _
    rw [Circle.coe_exp]
    rfl
  have inj : Function.Injective fun x : CompactMoebiusBand => x.1 := fun _ _ => Subtype.ext
  have hf₀ (p q : unitInterval × unitInterval) : f₀ p = f₀ q ↔ mk p = mk q := by
    refine inj.eq_iff.symm.trans ?_
    rw [hw, hw, OpenMobiusBandSanity.wind_eq_wind_iff, ← OpenMobiusBandSanity.mk_eq_mk_iff,
      mk_toStrip_eq_iff, mk_eq_mk_iff]
  have hc : Continuous f₀ := by
    refine CompactMoebiusBand.isInducing_val.continuous_iff.2
      (Continuous.congr ?_ fun p => (hw p).symm)
    unfold OpenMobiusBandSanity.wind toStrip
    fun_prop
  let f : MobiusBand → CompactMoebiusBand :=
    Quot.lift f₀ fun p q h => (hf₀ p q).2 (Quot.sound h)
  have : CompactSpace MobiusBand := Quot.compactSpace
  have : T2Space CompactMoebiusBand := inferInstanceAs (T2Space {_x : Circle × ℂ // _})
  have hf : IsHomeomorph f := by
    refine isHomeomorph_iff_continuous_bijective.2 ⟨continuous_quot_lift _ hc, ?_, fun x => ?_⟩
    · rintro ⟨p⟩ ⟨q⟩ h
      exact (hf₀ p q).1 h
    · let s : unitInterval := ⟨Int.fract (Complex.arg x.proj / (2 * π)), Int.fract_nonneg _,
        (Int.fract_lt_one _).le⟩
      have hs : Circle.exp (2 * π * s) = x.proj :=
        congrArg Prod.fst (OpenMobiusBandSanity.toProd_core x.proj)
      have hr : Circle.exp (π * s) ^ 2 = x.proj := (hsq s).trans hs
      refine ⟨mk (s, ⟨_, CompactMoebiusBand.half_mem
        (CompactMoebiusBand.coord_mem_and_eq x (Circle.exp (π * s)) hr).1⟩), ?_⟩
      refine (CompactMoebiusBand.mk_congr _ ?_ _ _).trans (CompactMoebiusBand.eq_mk x _ hr).symm
      ring
  refine ⟨hf.homeomorph f, ?_, fun p => rfl⟩
  rintro ⟨p⟩
  exact hsq p.1

/-- The projection of the Möbius band onto the circle is a fibre bundle with fibre `[0, 1]`, and it
is not a product. -/
theorem isIBundle_proj :
    IsIBundle MobiusBand.proj ∧
      ¬ IsHomeomorphicTrivialFiberBundle unitInterval MobiusBand.proj := by
  obtain ⟨e, he, -⟩ := exists_homeomorph_compactMoebiusBand
  have hp : CompactMoebiusBand.proj ∘ e = MobiusBand.proj := funext he
  refine ⟨hp ▸ IsIBundle.comp_homeomorph CompactMoebiusBand.exists_trivialization e, ?_⟩
  rintro ⟨f, hf⟩
  refine CompactMoebiusBand.not_isHomeomorphicTrivialFiberBundle ⟨e.symm.trans f, fun x => ?_⟩
  have h := hf (e.symm x)
  rw [← he, e.apply_symm_apply] at h
  exact h

/-- The square roots that are continuous away from `1` and away from `-1` agree over the upper arc
and are opposite over the lower arc. -/
theorem sqrtAt_neg_one (z : Circle) :
    (0 < (z : ℂ).im → CompactMoebiusBand.sqrtAt (-1) z = CompactMoebiusBand.sqrtAt 1 z) ∧
      ((z : ℂ).im < 0 → CompactMoebiusBand.sqrtAt (-1) z = -CompactMoebiusBand.sqrtAt 1 z) := by
  have h₁ : ((-1 : Circle) : ℂ) = -1 := rfl
  have h₂ : ((z / -1 : Circle) : ℂ) = -z := by
    rw [Circle.coe_div, h₁, div_neg, div_one]
  unfold CompactMoebiusBand.sqrtAt
  rw [h₂, h₁, Complex.arg_neg_one, div_one, Circle.coe_one, Complex.arg_one, zero_div,
    Circle.exp_zero, one_mul, ← Circle.exp_add]
  constructor
  · intro h
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
    congr 1
    ring
  · intro h
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h,
      show π / 2 + (Complex.arg z + π) / 2 = π + Complex.arg z / 2 by ring, Circle.exp_add]
    have h₃ : Circle.exp π = -1 := Circle.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I]; rfl)
    rw [h₃, neg_one_mul]

/-- The Möbius band is the bundle given by two charts, over the circle without `1` and over the
circle without `-1`, whose change of coordinates is the identity over the upper arc and the
reflection of the interval over the lower arc. -/
theorem exists_trivializations :
    ∃ e e' : Trivialization unitInterval MobiusBand.proj,
      e.baseSet = {z | z ≠ 1} ∧ e'.baseSet = {z | z ≠ -1} ∧
      (∀ x, 0 < (x.proj : ℂ).im → (e' x).2 = (e x).2) ∧
      ∀ x, (x.proj : ℂ).im < 0 → (e' x).2 = unitInterval.symm (e x).2 := by
  obtain ⟨f, hf, -⟩ := exists_homeomorph_compactMoebiusBand
  have hp : CompactMoebiusBand.proj ∘ f = MobiusBand.proj := funext hf
  have key (z₀ : Circle) (x : MobiusBand) : ((CompactMoebiusBand.trivAt z₀).compHomeomorph f x).2 =
      Set.projIcc (0 : ℝ) 1 zero_le_one
        ((1 + CompactMoebiusBand.coord (f x) (CompactMoebiusBand.sqrtAt z₀ (f x).proj)) / 2) := rfl
  rw [← hp]
  refine ⟨(CompactMoebiusBand.trivAt (-1)).compHomeomorph f,
    (CompactMoebiusBand.trivAt 1).compHomeomorph f, ?_, rfl, fun x hx => ?_, fun x hx => ?_⟩
  · change {z : Circle | z ≠ - -1} = _
    rw [neg_neg]
  · rw [key, key, (sqrtAt_neg_one (f x).proj).1 hx]
  · have h := (CompactMoebiusBand.coord_mem_and_eq (f x) _
      (CompactMoebiusBand.sqrtAt_sq 1 (f x).proj)).1
    have h' := (CompactMoebiusBand.coord_mem_and_eq (f x) _
      (CompactMoebiusBand.sqrtAt_sq (-1) (f x).proj)).1
    rw [key, key, Set.projIcc_of_mem _ (CompactMoebiusBand.half_mem h),
      Set.projIcc_of_mem _ (CompactMoebiusBand.half_mem h')]
    refine Subtype.ext ?_
    have hn (y : CompactMoebiusBand) (r : Circle) :
        CompactMoebiusBand.coord y (-r) = -CompactMoebiusBand.coord y r := by
      have : ((-r : Circle) : ℂ) = -r := rfl
      rw [CompactMoebiusBand.coord, CompactMoebiusBand.coord, this, div_neg, Complex.neg_re]
    rw [unitInterval.coe_symm_eq]
    change (1 + _) / 2 = 1 - (1 + _) / 2
    rw [(sqrtAt_neg_one (f x).proj).2 hx, hn]
    ring

/-- The inclusion of the Möbius band into the open one, `(s, t) ↦ (s, 2t - 1)`. -/
def toOpen : MobiusBand → OpenMobiusBand :=
  Quot.lift (fun p => OpenMobiusBand.mk (toStrip p))
    fun p q h => (mk_toStrip_eq_iff p q).2 (.inr (.inl h))

/-- The Möbius band lies in the open one as a closed subspace, the part `|t| ≤ 1`, over the circle
and with the same core circle. -/
theorem isClosedEmbedding_toOpen :
    IsClosedEmbedding toOpen ∧
      Set.range toOpen = OpenMobiusBand.mk '' {p | |p.2| ≤ 1} ∧
      (∀ x, (toOpen x).proj = x.proj) ∧
      ∀ z, toOpen (core z) = OpenMobiusBand.core z := by
  have : T2Space OpenMobiusBand := OpenMobiusBandSanity.t2Space
  have : CompactSpace MobiusBand := Quot.compactSpace
  have hc : Continuous toOpen := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    unfold toStrip
    fun_prop
  refine ⟨hc.isClosedEmbedding ?_, Set.ext fun y => ⟨?_, ?_⟩, ?_, fun z => ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    exact (mk_eq_mk_iff p q).2 ((mk_toStrip_eq_iff p q).1 h)
  · rintro ⟨⟨p⟩, rfl⟩
    refine ⟨toStrip p, ?_, rfl⟩
    exact abs_le.2 (CompactMoebiusBand.two_mul_sub_one_mem p.2)
  · rintro ⟨⟨s, t⟩, ht, rfl⟩
    refine ⟨mk (s, ⟨_, CompactMoebiusBand.half_mem (abs_le.1 ht)⟩), ?_⟩
    refine congrArg OpenMobiusBand.mk (Prod.ext rfl ?_)
    change 2 * ((1 + t) / 2) - 1 = t
    ring
  · rintro ⟨p⟩
    rfl
  · refine congrArg OpenMobiusBand.mk (Prod.ext rfl ?_)
    change 2 * (1 / 2) - 1 = (0 : ℝ)
    norm_num

/-- The core circle is a section of the projection. -/
theorem proj_core (z : Circle) : (core z).proj = z := by
  obtain ⟨-, -, h, h'⟩ := isClosedEmbedding_toOpen
  rw [← h, h', OpenMobiusBandSanity.proj_core]

/-- The core circle consists of the classes of the points `(s, 1 / 2)` of the square. -/
theorem core_exp (s : unitInterval) :
    core (Circle.exp (2 * π * s)) = mk (s, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  obtain ⟨h, -, -, h'⟩ := isClosedEmbedding_toOpen
  refine h.injective ?_
  rw [h', OpenMobiusBandSanity.core_exp]
  refine congrArg OpenMobiusBand.mk (Prod.ext rfl ?_)
  change (0 : ℝ) = 2 * (1 / 2) - 1
  norm_num

/-- The core circle is a closed embedding of the circle. -/
theorem isClosedEmbedding_core : IsClosedEmbedding core := by
  obtain ⟨h, -, -, h'⟩ := isClosedEmbedding_toOpen
  rw [← h.of_comp_iff, show toOpen ∘ core = OpenMobiusBand.core from funext h']
  exact OpenMobiusBandSanity.isClosedEmbedding_core

end Published2.MobiusBandSanity
