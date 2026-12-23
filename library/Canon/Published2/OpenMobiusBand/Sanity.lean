import Canon.Lemmas.Topology.CompactMoebiusBand
import Canon.Published2.OpenMobiusBand
import Canon.Topology.VectorBundle.Classical.Examples.Sanity
import Canon.Topology.VectorBundle.Classical.Examples.Widening.BridgeMobius
import Mathlib.Topology.Covering.Quotient

/-!
# Tests for the open Möbius band

* Two points of the strip represent one point of the band exactly when they are equal or are
  `(0, t)` and `(1, -t)`.
* The band embeds in `Circle × ℂ` by `(s, t) ↦ (exp (2πis), t exp (πis))`, with image the total
  space of the library's line bundle `Bundle.Mobius`.
* The projection is a line bundle: it is locally trivial, with charts that are linear on the
  fibres.  It is not trivial: every continuous section meets the core circle.
* The core circle is a section, a closed embedding, and its complement is connected.
* The plane covers the band, and the deck transformations are the powers of the glide reflection.
-/

namespace Published2.OpenMobiusBandSanity

open Bundle Topology
open Real (two_pi_pos)
open scoped Real
open OpenMobiusBand (mk core glide)

/-- The point `(exp (2πis), t exp (πis))` of `Circle × ℂ`. -/
noncomputable def wind (p : unitInterval × ℝ) : Circle × ℂ :=
  (Circle.exp (2 * π * p.1), p.2 * Complex.exp ((π * p.1 : ℝ) * Complex.I))

/-- Two points of the strip have the same image in `Circle × ℂ` exactly when they are equal or are
`(0, t)` and `(1, -t)` in some order. -/
theorem wind_eq_wind_iff (p q : unitInterval × ℝ) :
    wind p = wind q ↔ p = q ∨ (p.1 = 0 ∧ q = (1, -p.2)) ∨ (q.1 = 0 ∧ p = (1, -q.2)) := by
  obtain ⟨s, t⟩ := p
  obtain ⟨s', t'⟩ := q
  rw [wind, wind, Prod.ext_iff]
  refine (MobiusBridge.strip_eq_iff s.2 s'.2).trans ?_
  simp only [Prod.ext_iff, Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one]
  constructor
  · rintro (h | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact .inl h
    · exact .inr (.inl ⟨h₁, h₂, h₃⟩)
    · exact .inr (.inr ⟨h₂, h₁, by rw [h₃, neg_neg]⟩)
  · rintro (h | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩)
    · exact .inl h
    · exact .inr (.inl ⟨h₁, h₂, h₃⟩)
    · exact .inr (.inr ⟨h₂, h₁, by rw [h₃, neg_neg]⟩)

/-- Two points of the strip represent the same point of the open Möbius band exactly when they are
equal or are `(0, t)` and `(1, -t)` in some order: nothing else is identified. -/
theorem mk_eq_mk_iff (p q : unitInterval × ℝ) :
    mk p = mk q ↔ p = q ∨ (p.1 = 0 ∧ q = (1, -p.2)) ∨ (q.1 = 0 ∧ p = (1, -q.2)) := by
  constructor
  · intro h
    refine (wind_eq_wind_iff p q).1 ?_
    exact congrArg (Quot.lift wind fun p q h => (wind_eq_wind_iff p q).2 (.inr (.inl h))) h
  · rintro (rfl | h | h)
    · rfl
    · exact Quot.sound h
    · exact (Quot.sound h : mk q = mk p).symm

/-- The open Möbius band is the total space of the line bundle `Bundle.Mobius` over the circle, by
a homeomorphism over the circle. -/
theorem exists_homeomorph_mobius :
    ∃ e : OpenMobiusBand ≃ₜ TotalSpace ℂ Mobius, (∀ x, (e x).proj = x.proj) ∧
      ∀ p, ((e (mk p)).proj, (show mobiusLine (e (mk p)).proj from (e (mk p)).2).1) = wind p := by
  let strip (p : unitInterval × ℝ) : TotalSpace ℂ Mobius :=
    ⟨Circle.exp (2 * π * p.1), (⟨(p.2 : ℂ) * Complex.exp ((π * p.1 : ℝ) * Complex.I),
      MobiusBridge.mem_mobiusLine_strip p.1 p.2⟩ : mobiusLine (Circle.exp (2 * π * p.1)))⟩
  have inj : Function.Injective fun x : TotalSpace ℂ Mobius =>
      ((x.1, (show mobiusLine x.1 from x.2).1) : Circle × ℂ) := by
    rintro ⟨b, v⟩ ⟨b', v'⟩ h
    obtain rfl : b = b' := congrArg Prod.fst h
    exact congrArg (TotalSpace.mk b) (Subtype.ext (congrArg Prod.snd h))
  have hs (p q : unitInterval × ℝ) : strip p = strip q ↔ mk p = mk q :=
    inj.eq_iff.symm.trans ((wind_eq_wind_iff p q).trans (mk_eq_mk_iff p q).symm)
  let f : OpenMobiusBand → TotalSpace ℂ Mobius :=
    Quot.lift strip fun p q h => (hs p q).2 (Quot.sound h)
  have hf : IsHomeomorph f := by
    refine isHomeomorph_iff_isQuotientMap_injective.2 ⟨?_, ?_⟩
    · exact IsQuotientMap.of_comp_isQuotientMap (f := Quot.mk _) isQuotientMap_quot_mk
        MobiusBridge.isQuotientMap_strip
    · rintro ⟨p⟩ ⟨q⟩ h
      exact (hs p q).1 h
  refine ⟨hf.homeomorph f, ?_, fun p => rfl⟩
  rintro ⟨p⟩
  rfl

/-- The map `(s, t) ↦ (exp (2πis), t exp (πis))` from the open Möbius band to `Circle × ℂ`. -/
noncomputable def toProd : OpenMobiusBand → Circle × ℂ :=
  Quot.lift wind fun p q h => (wind_eq_wind_iff p q).2 (.inr (.inl h))

/-- The map from the open Möbius band to `Circle × ℂ` is an embedding; its image is the family of
lines `mobiusLine z`, of the vectors `w` with `w = z w̄`. -/
theorem isEmbedding_toProd :
    IsEmbedding toProd ∧ Set.range toProd = {x | x.2 ∈ mobiusLine x.1} := by
  obtain ⟨e, -, he⟩ := exists_homeomorph_mobius
  let j : TotalSpace ℂ Mobius → Circle × ℂ := fun x => (x.1, (show mobiusLine x.1 from x.2).1)
  have hj : IsEmbedding j := by
    refine ⟨(Trivial.isInducing_toProd Circle ℂ).comp (f := VectorSubbundle.inclusion) ⟨rfl⟩, ?_⟩
    rintro ⟨b, v⟩ ⟨b', v'⟩ h
    obtain rfl : b = b' := congrArg Prod.fst h
    exact congrArg (TotalSpace.mk b) (Subtype.ext (congrArg Prod.snd h))
  have h : toProd = j ∘ e := by
    ext1 x
    obtain ⟨p⟩ := x
    exact (he p).symm
  rw [h, e.surjective.range_comp]
  refine ⟨hj.comp e.isEmbedding, Set.ext fun x => ⟨?_, fun hx => ⟨⟨x.1, ⟨x.2, hx⟩⟩, rfl⟩⟩⟩
  rintro ⟨y, rfl⟩
  exact (show mobiusLine y.1 from y.2).2

/-- The lines of the family over `r ^ 2` are the real lines spanned by `r`. -/
theorem re_div_mul_of_mem_mobiusLine {r : Circle} {w : ℂ} (hw : w ∈ mobiusLine (r ^ 2)) :
    ((w / r).re : ℂ) * r = w := by
  have hr : (r : ℂ) ≠ 0 := r.coe_ne_zero
  have hw' : w = (r : ℂ) ^ 2 * (starRingEnd ℂ) w := hw
  have h : (starRingEnd ℂ) (w / r) = w / r := by
    rw [map_div₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, div_inv_eq_mul, eq_div_iff hr]
    conv_rhs => rw [hw']
    ring
  rw [Complex.conj_eq_iff_re.1 h, div_mul_cancel₀ _ hr]

/-- The real multiples of `r` are vectors of the line over `r ^ 2`. -/
theorem mul_mem_mobiusLine (r : Circle) (t : ℝ) : (t : ℂ) * r ∈ mobiusLine (r ^ 2) := by
  have hr : (r : ℂ) ≠ 0 := r.coe_ne_zero
  change (t : ℂ) * r = (r : ℂ) ^ 2 * (starRingEnd ℂ) ((t : ℂ) * r)
  rw [map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  field_simp

/-- The projection onto the circle is locally trivial with fibre the real line, and a chart can be
taken to be linear on each fibre. -/
theorem exists_trivialization (z : Circle) :
    ∃ e : Trivialization ℝ OpenMobiusBand.proj, z ∈ e.baseSet ∧
      ∀ s : unitInterval, ∃ c : ℝ, c ≠ 0 ∧ ∀ t, (e (mk (s, t))).2 = c * t := by
  obtain ⟨hj, hr⟩ := isEmbedding_toProd
  have hmem (x : Circle × ℝ) : (x.1, (x.2 : ℂ) * CompactMoebiusBand.sqrtAt z x.1) ∈
      Set.range toProd := by
    rw [hr]
    have := mul_mem_mobiusLine (CompactMoebiusBand.sqrtAt z x.1) x.2
    rwa [CompactMoebiusBand.sqrtAt_sq] at this
  choose inv hinv using hmem
  have hproj (x : OpenMobiusBand) : (toProd x).1 = x.proj := by
    obtain ⟨p⟩ := x
    rfl
  have hline (x : OpenMobiusBand) : (((toProd x).2 / CompactMoebiusBand.sqrtAt z x.proj).re : ℂ) *
      CompactMoebiusBand.sqrtAt z x.proj = (toProd x).2 := by
    refine re_div_mul_of_mem_mobiusLine ?_
    rw [CompactMoebiusBand.sqrtAt_sq, ← hproj x]
    have : toProd x ∈ Set.range toProd := ⟨x, rfl⟩
    rwa [hr] at this
  have hcont := CompactMoebiusBand.continuousOn_sqrtAt z
  have hpc : Continuous OpenMobiusBand.proj := by
    rw [← funext hproj]
    exact continuous_fst.comp hj.continuous
  refine ⟨{
    toFun := fun x => (x.proj, ((toProd x).2 / CompactMoebiusBand.sqrtAt z x.proj).re)
    invFun := inv
    source := OpenMobiusBand.proj ⁻¹' {y | y ≠ -z}
    target := {y | y ≠ -z} ×ˢ Set.univ
    map_source' := fun x hx => ⟨hx, trivial⟩
    map_target' := fun x hx => by
      change (inv x).proj ≠ -z
      rw [← hproj, hinv]
      exact hx.1
    left_inv' := fun x hx => hj.injective <| by
      rw [hinv]
      exact Prod.ext (hproj x).symm (hline x)
    right_inv' := fun x hx => by
      have h₁ : (inv x).proj = x.1 := by rw [← hproj, hinv]
      refine Prod.ext h₁ ?_
      change ((toProd (inv x)).2 / CompactMoebiusBand.sqrtAt z (inv x).proj).re = x.2
      rw [h₁, hinv, mul_div_cancel_right₀ _ (Circle.coe_ne_zero _), Complex.ofReal_re]
    open_source := isOpen_ne.preimage hpc
    open_target := isOpen_ne.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := {y | y ≠ -z}
    open_baseSet := isOpen_ne
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun x hx => rfl }, ?_, fun s => ?_⟩
  · exact hpc.continuousOn.prodMk (Complex.continuous_re.comp_continuousOn
      ((continuous_snd.comp hj.continuous).continuousOn.div
        (continuous_subtype_val.comp_continuousOn (hcont.comp hpc.continuousOn fun x hx => hx))
        fun x _ => Circle.coe_ne_zero _))
  · refine hj.continuousOn_iff.2 (ContinuousOn.congr (f := fun x : Circle × ℝ =>
      (x.1, (x.2 : ℂ) * CompactMoebiusBand.sqrtAt z x.1)) ?_ fun x _ => hinv x)
    exact continuous_fst.continuousOn.prodMk
      ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul
        (continuous_subtype_val.comp_continuousOn
          (hcont.comp continuous_fst.continuousOn fun x hx => hx.1)))
  · exact fun h => Circle.neg_ne_self z h.symm
  · refine ⟨((toProd (mk (s, 1))).2 / CompactMoebiusBand.sqrtAt z (mk (s, 1)).proj).re, fun h => ?_,
      fun t => ?_⟩
    · have h₁ := hline (mk (s, 1))
      rw [h, Complex.ofReal_zero, zero_mul] at h₁
      refine Complex.exp_ne_zero ((π * s : ℝ) * Complex.I) ?_
      have h₂ : (toProd (mk (s, 1))).2 = (1 : ℝ) * Complex.exp ((π * s : ℝ) * Complex.I) := rfl
      rw [← h₁, Complex.ofReal_one, one_mul] at h₂
      exact h₂.symm
    · have h₂ (t : ℝ) : (toProd (mk (s, t))).2 = t * Complex.exp ((π * s : ℝ) * Complex.I) := rfl
      change ((toProd (mk (s, t))).2 / CompactMoebiusBand.sqrtAt z (mk (s, 1)).proj).re = _
      rw [h₂, h₂, Complex.ofReal_one, one_mul, mul_div_assoc, Complex.re_ofReal_mul, mul_comm]

/-- The core circle lies in `Circle × ℂ` as the zero section. -/
theorem toProd_core (z : Circle) : toProd (core z) = (z, 0) := by
  refine Prod.ext ?_ ?_
  · change Circle.exp (2 * π * Int.fract (Complex.arg z / (2 * π))) = z
    have h : 2 * π * Int.fract (Complex.arg z / (2 * π)) =
        Complex.arg z - ⌊Complex.arg z / (2 * π)⌋ * (2 * π) := by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ two_pi_pos.ne', mul_comm (2 * π) (_ : ℝ)]
    rw [h, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one, Circle.exp_arg]
  · change ((0 : ℝ) : ℂ) * _ = 0
    rw [Complex.ofReal_zero, zero_mul]

/-- The core circle is a section of the projection. -/
theorem proj_core (z : Circle) : (core z).proj = z := by
  have h (x : OpenMobiusBand) : (toProd x).1 = x.proj := by
    obtain ⟨p⟩ := x
    rfl
  rw [← h, toProd_core]

/-- The core circle consists of the classes of the points `(s, 0)` of the strip. -/
theorem core_exp (s : unitInterval) : core (Circle.exp (2 * π * s)) = mk (s, 0) := by
  refine isEmbedding_toProd.1.injective ?_
  rw [toProd_core]
  refine Prod.ext rfl ?_
  change 0 = ((0 : ℝ) : ℂ) * _
  rw [Complex.ofReal_zero, zero_mul]

/-- The open Möbius band is a Hausdorff space. -/
theorem t2Space : T2Space OpenMobiusBand := isEmbedding_toProd.1.t2Space

/-- The core circle is a closed embedding of the circle. -/
theorem isClosedEmbedding_core : IsClosedEmbedding core := by
  have := t2Space
  have h : Continuous core := by
    rw [isEmbedding_toProd.1.continuous_iff]
    exact (continuous_id.prodMk continuous_const).congr fun z => (toProd_core z).symm
  exact h.isClosedEmbedding (Function.LeftInverse.injective proj_core)

/-- The Möbius bundle is not trivial: every continuous section meets the core circle. -/
theorem exists_eq_core {f : Circle → OpenMobiusBand} (hf : Continuous f)
    (hp : ∀ z, (f z).proj = z) : ∃ z, f z = core z := by
  by_contra! h
  obtain ⟨hj, hr⟩ := isEmbedding_toProd
  have hfst (x : OpenMobiusBand) : (toProd x).1 = x.proj := by
    obtain ⟨p⟩ := x
    rfl
  refine mobius_not_exists_nonvanishing_section ⟨fun z => (toProd (f z)).2,
    continuous_snd.comp (hj.continuous.comp hf), fun z => ⟨?_, fun h₀ => h z (hj.injective ?_)⟩⟩
  · have : toProd (f z) ∈ Set.range toProd := ⟨_, rfl⟩
    rw [hr] at this
    have h₁ : (toProd (f z)).1 = z := by rw [hfst, hp]
    rw [Set.mem_ofPred_eq, h₁] at this
    exact this
  · rw [toProd_core]
    exact Prod.ext (by rw [hfst, hp]) h₀

/-- The complement of the core circle is connected: the core circle has one side. -/
theorem isConnected_compl_range_core : IsConnected (Set.range core)ᶜ := by
  have hpt : Continuous mk := continuous_quot_mk
  have h (U : Set ℝ) (hU : IsConnected U) : IsConnected (mk '' (Set.univ ×ˢ U)) :=
    (isConnected_univ.prod hU).image _ hpt.continuousOn
  have h₁ := h _ (isConnected_Ioi (a := (0 : ℝ)))
  have h₂ := h _ (isConnected_Iio (a := (0 : ℝ)))
  have h₃ : (mk '' (Set.univ ×ˢ Set.Ioi 0) ∩ mk '' (Set.univ ×ˢ Set.Iio 0)).Nonempty :=
    ⟨mk (0, 1), ⟨_, ⟨trivial, Set.mem_Ioi.2 one_pos⟩, rfl⟩,
      ⟨(1, -1), ⟨trivial, Set.mem_Iio.2 neg_one_lt_zero⟩,
        (mk_eq_mk_iff _ _).2 (.inr (.inr ⟨rfl, rfl⟩))⟩⟩
  convert h₁.union h₃ h₂ using 1
  rw [← Set.image_union, ← Set.prod_union]
  ext x
  obtain ⟨s, t⟩ := x
  constructor
  · intro hx
    refine ⟨(s, t), ⟨trivial, ?_⟩, rfl⟩
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact .inr h
    · exact (hx ⟨_, core_exp s⟩).elim
    · exact .inl h
  · rintro ⟨⟨s', t'⟩, ⟨-, ht⟩, hx⟩ ⟨z, hz⟩
    have h₄ : (toProd (mk (s', t'))).2 = 0 := by
      rw [hx]
      exact congrArg (fun x => (toProd x).2) hz.symm |>.trans (congrArg Prod.snd (toProd_core z))
    change (t' : ℂ) * Complex.exp ((π * s' : ℝ) * Complex.I) = 0 at h₄
    rcases mul_eq_zero.1 h₄ with h₅ | h₅
    · rw [Complex.ofReal_eq_zero] at h₅
      rcases ht with ht | ht
      · exact (Set.mem_Ioi.1 ht).ne' h₅
      · exact (Set.mem_Iio.1 ht).ne h₅
    · exact Complex.exp_ne_zero _ h₅

/-- The powers of the glide reflection. -/
theorem glide_zpow_apply (k : ℤ) (p : ℝ × ℝ) :
    (glide ^ k) p = (p.1 + k, (-1 : ℝ) ^ k * p.2) := by
  induction k using Int.induction_on generalizing p with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, zpow_add_one₀ (by norm_num)]
    refine Prod.ext ?_ ?_
    · change p.1 + 1 + _ = _
      push_cast
      ring
    · change _ * -p.2 = _
      ring
  | pred n ih =>
    rw [zpow_sub_one, Homeomorph.mul_apply, ih, zpow_sub_one₀ (by norm_num)]
    refine Prod.ext ?_ ?_
    · change p.1 + -1 + _ = _
      push_cast
      ring
    · change _ * -p.2 = _
      norm_num

/-- Two points of the plane have the same image `(exp (2πix), y exp (πix))` in `Circle × ℂ` exactly
when a power of the glide reflection carries one to the other. -/
theorem exists_glide_zpow_iff (p q : ℝ × ℝ) :
    (Circle.exp (2 * π * p.1) = Circle.exp (2 * π * q.1) ∧
      (p.2 : ℂ) * Complex.exp ((π * p.1 : ℝ) * Complex.I) =
        q.2 * Complex.exp ((π * q.1 : ℝ) * Complex.I)) ↔
      ∃ k : ℤ, (glide ^ k) q = p := by
  have hexp (x : ℝ) (k : ℤ) : Complex.exp ((π * (x + k) : ℝ) * Complex.I) =
      (-1) ^ k * Complex.exp ((π * x : ℝ) * Complex.I) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₁
    have hx : p.1 = q.1 + k := by
      have := two_pi_pos
      have h : 2 * π * (p.1 - (q.1 + k)) = 0 := by linear_combination hk
      rcases mul_eq_zero.1 h with h | h
      · exact (this.ne' h).elim
      · linarith
    refine ⟨k, ?_⟩
    rw [glide_zpow_apply]
    refine Prod.ext hx.symm ?_
    rw [hx, hexp, ← mul_assoc] at h₂
    have h₃ := mul_right_cancel₀ (Complex.exp_ne_zero _) h₂
    have h₄ : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by
      rw [← mul_zpow]
      norm_num
    have h₅ : p.2 * (-1) ^ k = q.2 := Complex.ofReal_injective (by push_cast; exact h₃)
    change (-1 : ℝ) ^ k * q.2 = p.2
    rw [← h₅]
    linear_combination p.2 * h₄
  · rintro ⟨k, rfl⟩
    rw [glide_zpow_apply]
    refine ⟨Circle.exp_eq_exp.2 ⟨k, by ring⟩, ?_⟩
    change (((-1 : ℝ) ^ k * q.2 : ℝ) : ℂ) * Complex.exp ((π * (q.1 + k) : ℝ) * Complex.I) = _
    have h₃ : (((-1 : ℝ) ^ k * q.2 : ℝ) : ℂ) = (-1) ^ k * q.2 := by push_cast; rfl
    have h₄ : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
      rw [← mul_zpow]
      norm_num
    rw [hexp, h₃]
    linear_combination (q.2 * Complex.exp ((π * q.1 : ℝ) * Complex.I)) * h₄

/-- The plane covers the open Möbius band, by a covering that restricts to the quotient map of the
strip, and its deck transformations are the powers of the glide reflection. -/
theorem exists_covering :
    ∃ q : ℝ × ℝ → OpenMobiusBand, IsCoveringMap q ∧
      (∀ p : unitInterval × ℝ, q (p.1, p.2) = mk p) ∧
      ∀ φ : ℝ × ℝ ≃ₜ ℝ × ℝ,
        (∀ p, q (φ p) = q p) ↔ φ ∈ Subgroup.zpowers glide := by
  obtain ⟨hj, hr⟩ := isEmbedding_toProd
  have hmem (p : ℝ × ℝ) : (Circle.exp (2 * π * p.1),
      (p.2 : ℂ) * Complex.exp ((π * p.1 : ℝ) * Complex.I)) ∈ Set.range toProd := by
    rw [hr]
    exact MobiusBridge.mem_mobiusLine_strip p.1 p.2
  choose q hq using hmem
  have hqs (p : unitInterval × ℝ) : q (p.1, p.2) = mk p := hj.injective (hq _)
  have hqc : Continuous q := by
    rw [hj.continuous_iff]
    refine Continuous.congr ?_ fun p => (hq p).symm
    fun_prop
  have hqq (p p' : ℝ × ℝ) : q p = q p' ↔ ∃ k : ℤ, (glide ^ k) p' = p := by
    rw [← hj.injective.eq_iff, hq, hq, Prod.ext_iff]
    exact exists_glide_zpow_iff p p'
  refine ⟨q, ?_, hqs, fun φ => ⟨fun h => ?_, ?_⟩⟩
  · let _ : AddAction ℤ (ℝ × ℝ) :=
      { vadd := fun k p => (glide ^ k) p
        zero_vadd := fun p => rfl
        add_vadd := fun k l p => by
          change (glide ^ (k + l)) p = _
          rw [zpow_add]
          rfl }
    have h : IsAddQuotientCoveringMap q ℤ :=
      { toIsQuotientMap := IsQuotientMap.of_comp (f := fun p : unitInterval × ℝ => ((p.1 : ℝ), p.2))
          (by fun_prop) hqc (by
            rw [show q ∘ (fun p : unitInterval × ℝ => ((p.1 : ℝ), p.2)) = mk from funext hqs]
            exact isQuotientMap_quot_mk)
        continuous_const_vadd := fun k => (glide ^ k).continuous
        apply_eq_iff_mem_orbit := fun {p p'} => hqq p p'
        disjoint := fun p => by
          refine ⟨{p' | |p'.1 - p.1| < 1 / 2}, ?_, ?_⟩
          · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
          · rintro k ⟨_, ⟨p', hp', rfl⟩, hp''⟩
            have h₁ : |p'.1 - p.1| < 1 / 2 := hp'
            have h₂ : |((glide ^ k) p').1 - p.1| < 1 / 2 := hp''
            rw [glide_zpow_apply] at h₂
            rw [abs_lt] at h₁ h₂
            have h₃ : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h₁.2, h₂.1]
            have h₄ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h₁.1, h₂.2]
            have := Int.cast_lt.1 h₃
            have := Int.cast_lt.1 h₄
            omega }
    exact h.isCoveringMap
  · choose k hk using fun p => (hqq (φ p) p).1 (h p)
    have hkc : Continuous k := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      refine Continuous.congr (f := fun p => (φ p).1 - p.1) (by fun_prop) fun p => ?_
      rw [← hk p, glide_zpow_apply]
      simp
    refine ⟨k 0, Homeomorph.ext fun p => ?_⟩
    rw [PreconnectedSpace.constant inferInstance hkc (x := 0) (y := p)]
    exact hk p
  · rintro ⟨k, rfl⟩ p
    exact (hqq _ _).2 ⟨k, rfl⟩

end Published2.OpenMobiusBandSanity
