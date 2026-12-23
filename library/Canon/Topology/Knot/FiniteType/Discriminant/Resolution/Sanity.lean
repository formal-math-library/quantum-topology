import Canon.Topology.Knot.FiniteType.Discriminant.Resolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

noncomputable section
open Filter Topology
open scoped Manifold ContDiff

namespace TransverseHypersurface

/-- The real axis `ℝ ⊂ ℂ`, a hypersurface without self-intersections. -/
def realLine : TransverseHypersurface ℂ ℝ ℝ where
  toFun := Complex.ofRealCLM
  contMDiff := contMDiff_iff_contDiff.2 Complex.ofRealCLM.contDiff
  injective_mfderiv p := by
    rw [mfderiv_eq_fderiv, Complex.ofRealCLM.fderiv]; exact Complex.ofReal_injective
  finrank_add_one := by rw [Complex.finrank_real_complex, Module.finrank_self]
  isProperMap := by
    have : (⇑Complex.ofRealCLM) = ((↑) : ℝ → ℂ) := funext Complex.ofRealCLM_apply
    rw [this]; exact Complex.isometry_ofReal.isClosedEmbedding.isProperMap
  transverse s w hs _ hw p hp := by
    rwa [Finset.sum_eq_single_of_mem p hp fun q hq hqp =>
      absurd (by simpa using hs q hq p hp) hqp] at hw

/-- The differential of the real axis is the inclusion `ℝ → ℂ`. -/
theorem mfderiv_realLine (p : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) realLine.toFun p = Complex.ofRealCLM := by
  rw [show realLine.toFun = ⇑Complex.ofRealCLM from rfl, mfderiv_eq_fderiv,
    Complex.ofRealCLM.fderiv]

/-- The co-orientation `ν ≡ i` of the real axis. -/
def realLineCoorientation : realLine.Coorientation where
  toFun _ := Complex.I
  continuous := continuous_const
  norm_eq_one _ := by simp
  inner_mfderiv p v := by
    have key : ∀ w : ℝ, @inner ℝ ℂ _ Complex.I (Complex.ofRealCLM w) = 0 := fun w => by
      simp [Complex.inner]
    rw [mfderiv_realLine]; exact key v

/-- The real axis is a hypersurface with transversal self-intersections of `ℂ` (codimension one).
Catalogue: qt-def-co-orientation. -/
theorem exists_realAxis :
    ∃ D : TransverseHypersurface ℂ ℝ ℝ, Set.range D.toFun = Set.range ((↑) : ℝ → ℂ) :=
  ⟨realLine, by ext; simp [realLine]⟩

/-- The real axis is co-orientable.
Catalogue: qt-def-co-orientation. -/
theorem realLine_coorientable : Nonempty realLine.Coorientation := ⟨realLineCoorientation⟩

/-- A co-orientation is normal: no co-orientation of the real axis is the tangent vector `1`.
Catalogue: qt-def-co-orientation. -/
theorem coorientation_ne_one (ν : realLine.Coorientation) (p : ℝ) : ν.toFun p ≠ 1 := by
  intro h1
  have h := ν.inner_mfderiv p (1 : ℝ)
  rw [mfderiv_realLine, h1] at h
  have key : @inner ℝ ℂ _ 1 (Complex.ofRealCLM (1 : ℝ)) = 1 := by simp
  exact one_ne_zero (key.symm.trans h)

/-- A co-orientation is a unit field: no co-orientation of the real axis takes the value `2i`.
Catalogue: qt-def-co-orientation. -/
theorem coorientation_ne_two_I (ν : realLine.Coorientation) (p : ℝ) :
    ν.toFun p ≠ 2 * Complex.I := by
  intro h
  have := ν.norm_eq_one p
  rw [h] at this
  norm_num at this

/-- Codimension zero is excluded: there is no hypersurface of `ℂ` modelled on `ℂ` (the identity of
`ℂ` is not one).
Catalogue: qt-def-co-orientation. -/
theorem isEmpty_codimZero : IsEmpty (TransverseHypersurface ℂ ℂ ℂ) :=
  ⟨fun D => by have h := D.finrank_add_one; rw [Complex.finrank_real_complex] at h; omega⟩

/-- The fibre of the real axis over `0`. -/
theorem preimage_realLine_zero : realLine.toFun ⁻¹' {0} = {0} := by ext t; simp [realLine]

/-- A smooth point of the real axis lies in the open stratum `Σ^(0)`.
Catalogue: qt-def-stratification-of-a-co-oriented-discriminant-by-self-interse. -/
theorem zero_mem_stratum_zero : (0 : ℂ) ∈ realLine.stratum 0 := by
  simp [stratum, preimage_realLine_zero]

/-- A smooth point is not a double point: `0 ∉ Σ^(1)` for the real axis.
Catalogue: qt-def-stratification-of-a-co-oriented-discriminant-by-self-interse. -/
theorem zero_not_mem_stratum_one : (0 : ℂ) ∉ realLine.stratum 1 := by
  simp only [stratum, Set.mem_ofPred_eq, preimage_realLine_zero, Set.encard_singleton]
  norm_num

/-- A point off the discriminant lies in no stratum: `i ∉ Σ^(0)`.
Catalogue: qt-def-stratification-of-a-co-oriented-discriminant-by-self-interse. -/
theorem I_not_mem_stratum_zero : Complex.I ∉ realLine.stratum 0 := by
  have : realLine.toFun ⁻¹' {Complex.I} = ∅ := by ext t; simp [realLine, Complex.ext_iff]
  simp [stratum, this]

/-- A point with nonzero imaginary part is off the real axis. -/
theorem mem_compl_range_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ∈ (Set.range realLine.toFun)ᶜ := by
  rintro ⟨t, rfl⟩
  exact h (by simp [realLine])

/-- The fibre of the real axis over `0` is a point. -/
instance : Unique ↥(realLine.toFun ⁻¹' {(0 : ℂ)}) where
  default := ⟨0, by simp [realLine]⟩
  uniq p := Subtype.ext (show (p : ℝ) = 0 by simpa [realLine] using p.2)

/-- The shift vector for the sign vector `σ` has imaginary part `σ(0)`. -/
theorem im_epsilon_realLine (σ : ↥(realLine.toFun ⁻¹' {(0 : ℂ)}) → ℤˣ) :
    (Classical.epsilon fun w : ℂ => ∀ p : ↥(realLine.toFun ⁻¹' {(0 : ℂ)}),
      @inner ℝ ℂ _ w (realLineCoorientation.toFun p) = ((σ p : ℤ) : ℝ)).im =
      ((σ default : ℤ) : ℝ) := by
  have hp : ∀ w : ℂ, (∀ p : ↥(realLine.toFun ⁻¹' {(0 : ℂ)}),
      @inner ℝ ℂ _ w (realLineCoorientation.toFun p) = ((σ p : ℤ) : ℝ)) ↔
      w.im = ((σ default : ℤ) : ℝ) := by
    intro w; simp [realLineCoorientation, Complex.inner, Unique.forall_iff]
  have hex : ∃ w : ℂ, ∀ p : ↥(realLine.toFun ⁻¹' {(0 : ℂ)}),
      @inner ℝ ℂ _ w (realLineCoorientation.toFun p) = ((σ p : ℤ) : ℝ) :=
    ⟨((σ default : ℤ) : ℝ) • Complex.I,
      (hp _).2 (by rw [Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one])⟩
  exact (hp _).1 (Classical.epsilon_spec hex)

/-- An eventually constant function of `ε` has that eventual value. -/
theorem dite_eventually_eq {R : Type*} [Zero R] (A : ℝ → R) (r : R)
    {_ : Decidable (∃ r, ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε = r)} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε = r) :
    (if h : ∃ r, ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε = r then h.choose else 0) = r := by
  rw [dif_pos ⟨r, h⟩]
  obtain ⟨ε, h1, h2⟩ := ((Exists.choose_spec (⟨r, h⟩ : ∃ r, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    A ε = r)).and h).exists
  exact h1.symm.trans h2

/-- `a` for the sign `+1`, `b` for the sign `-1`. -/
def signVal (a b : ℤ) (u : ℤˣ) : ℤ := if 0 < ((u : ℤ) : ℝ) then a else b

/-- At the smooth point `0` of the real axis, the extension of `f` (`a` above the axis,
`b` below) is the jump `f(x₊) - f(x₋) = a - b`. -/
theorem extend_realLine_zero (f : LocallyConstant (↥(Set.range realLine.toFun)ᶜ) ℤ) (a b : ℤ)
    (hf : ∀ z : ↥(Set.range realLine.toFun)ᶜ, f z = if 0 < (z : ℂ).im then a else b) :
    realLineCoorientation.extend f 0 = a - b := by
  simp only [Coorientation.extend]
  refine dite_eventually_eq _ _ ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Set.mem_Ioi] at hε
  refine (finsum_congr (g := fun σ : ↥(realLine.toFun ⁻¹' {(0 : ℂ)}) → ℤˣ =>
    (σ default : ℤ) • signVal a b (σ default)) fun σ => ?_).trans ?_
  · rw [finprod_unique]
    split
    · rw [hf]
      simp only [zero_add, Complex.smul_im, smul_eq_mul, signVal,
        im_epsilon_realLine, mul_pos_iff_of_pos_left hε]
    · rename_i h
      refine absurd (mem_compl_range_of_im_ne ?_) h
      simp only [zero_add, Complex.smul_im, smul_eq_mul, im_epsilon_realLine]
      exact mul_ne_zero hε.ne' (by simp)
  · rw [show (∑ᶠ σ : ↥(realLine.toFun ⁻¹' {(0 : ℂ)}) → ℤˣ,
        (σ default : ℤ) • signVal a b (σ default)) = ∑ᶠ u : ℤˣ, (u : ℤ) • signVal a b u from
        finsum_comp_equiv (Equiv.funUnique _ ℤˣ) (f := fun u : ℤˣ => (u : ℤ) • signVal a b u),
      finsum_eq_sum_of_fintype, Fintype.sum_eq_add 1 (-1) (by decide)
        (fun u hu => absurd (Int.units_eq_one_or u) (by tauto))]
    simp [signVal, sub_eq_add_neg]

/-- The clopen upper half-plane in `ℂ - ℝ`. -/
theorem isClopen_upper : IsClopen {z : ↥(Set.range realLine.toFun)ᶜ | 0 < (z : ℂ).im} := by
  have hne : ∀ z : ↥(Set.range realLine.toFun)ᶜ, (z : ℂ).im ≠ 0 := fun z h =>
    z.2 ⟨(z : ℂ).re, by simp [realLine, Complex.ext_iff, h]⟩
  refine ⟨?_, isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)⟩
  have : {z : ↥(Set.range realLine.toFun)ᶜ | 0 < (z : ℂ).im} =
      {z : ↥(Set.range realLine.toFun)ᶜ | 0 ≤ (z : ℂ).im} := by
    ext z
    exact ⟨fun h => show 0 ≤ (z : ℂ).im from le_of_lt (show 0 < (z : ℂ).im from h),
      fun h => show 0 < (z : ℂ).im from lt_of_le_of_ne (show 0 ≤ (z : ℂ).im from h) (hne z).symm⟩
  rw [this]; exact isClosed_le continuous_const (Complex.continuous_im.comp continuous_subtype_val)

open Classical in
/-- `f = 0` above and `f = 1` below the real axis, an element of `H⁰(ℂ - ℝ, ℤ)`. -/
def halfPlaneFun : LocallyConstant (↥(Set.range realLine.toFun)ᶜ) ℤ :=
  (LocallyConstant.ofIsClopen isClopen_upper).map fun i : Fin 2 => (i : ℤ)

/-- The values of `halfPlaneFun`. -/
theorem halfPlaneFun_apply (z : ↥(Set.range realLine.toFun)ᶜ) :
    halfPlaneFun z = if 0 < (z : ℂ).im then 0 else 1 := by
  by_cases h : 0 < (z : ℂ).im <;> simp [halfPlaneFun, LocallyConstant.ofIsClopen, h]

/-- The extension at a smooth point is the signed jump `f(x₊) - f(x₋)` along the co-orientation:
for `f = 0` above and `1` below the real axis co-oriented by `i`, it is `-1` at `0`.
Catalogue: qt-con-extension-of-a-locally-constant-function-on-v-to-the-strata. -/
theorem extend_halfPlaneFun : realLineCoorientation.extend halfPlaneFun 0 = -1 := by
  rw [extend_realLine_zero halfPlaneFun 0 1 halfPlaneFun_apply]; norm_num

/-- A constant function has no jump: its extension vanishes at a smooth point.
Catalogue: qt-con-extension-of-a-locally-constant-function-on-v-to-the-strata. -/
theorem extend_const : realLineCoorientation.extend (LocallyConstant.const _ (5 : ℤ)) 0 = 0 := by
  rw [extend_realLine_zero _ 5 5 fun z => by simp]; simp

/-- The vertical sheet `t ↦ t i`. -/
def vertCLM : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ Complex.I

/-- The cross `ℝ ⊕ ℝ → ℂ`, the real axis on the left and the imaginary axis on the right. -/
def crossFun : ℝ ⊕ ℝ → ℂ := Sum.elim Complex.ofRealCLM vertCLM

/-- The cross is smooth. -/
theorem contMDiff_crossFun : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ crossFun :=
  ContMDiff.sumElim (contMDiff_iff_contDiff.2 Complex.ofRealCLM.contDiff)
    (contMDiff_iff_contDiff.2 vertCLM.contDiff)

/-- The differential of the cross on the horizontal sheet. -/
theorem mfderiv_crossFun_inl (p : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) crossFun (Sum.inl p) = Complex.ofRealCLM := by
  have hd := (contMDiff_crossFun (Sum.inl p)).mdifferentiableAt (by simp)
  have h := mfderiv_comp p hd (ContMDiff.inl (I := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞) p
    |>.mdifferentiableAt (by simp))
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (crossFun ∘ Sum.inl) p = Complex.ofRealCLM := by
    rw [show crossFun ∘ Sum.inl = ⇑Complex.ofRealCLM from rfl, mfderiv_eq_fderiv,
      Complex.ofRealCLM.fderiv]
  rw [mfderiv_sumInl (p := Sum.inl p)] at h
  exact ((ContinuousLinearMap.comp_id _).symm.trans h.symm).trans hc

/-- The differential of the cross on the vertical sheet. -/
theorem mfderiv_crossFun_inr (p : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) crossFun (Sum.inr p) = vertCLM := by
  have hd := (contMDiff_crossFun (Sum.inr p)).mdifferentiableAt (by simp)
  have h := mfderiv_comp p hd (ContMDiff.inr (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := ∞) p
    |>.mdifferentiableAt (by simp))
  have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (crossFun ∘ Sum.inr) p = vertCLM := by
    rw [show crossFun ∘ Sum.inr = ⇑vertCLM from rfl, mfderiv_eq_fderiv, vertCLM.fderiv]
  rw [mfderiv_sumInr] at h
  exact ((ContinuousLinearMap.comp_id _).symm.trans h.symm).trans hc

/-- The vertical sheet in coordinates. -/
theorem vertCLM_apply (t : ℝ) : vertCLM t = ⟨0, t⟩ := by
  apply Complex.ext <;> simp [vertCLM, ContinuousLinearMap.toSpanSingleton_apply]

/-- Pairing with the horizontal sheet reads the real part. -/
theorem inner_ofRealCLM (z : ℂ) (t : ℝ) : @inner ℝ ℂ _ z (Complex.ofRealCLM t) = z.re * t := by
  simp [Complex.inner, mul_comm]

/-- Pairing with the vertical sheet reads the imaginary part. -/
theorem inner_vertCLM (z : ℂ) (t : ℝ) : @inner ℝ ℂ _ z (vertCLM t) = z.im * t := by
  simp [Complex.inner, vertCLM_apply, mul_comm]

/-- Values of the cross. -/
@[simp] theorem crossFun_inl (t : ℝ) : crossFun (Sum.inl t) = t := rfl

/-- Values of the cross. -/
@[simp] theorem crossFun_inr (t : ℝ) : crossFun (Sum.inr t) = t * Complex.I := by
  simp [crossFun, vertCLM]

/-- Both sheets are isometric closed embeddings, so the cross is proper. -/
theorem isProperMap_crossFun : IsProperMap crossFun := by
  have h1 : IsProperMap (Complex.ofRealCLM : ℝ → ℂ) :=
    (AddMonoidHomClass.isometry_of_norm Complex.ofRealCLM fun x => by
      simp).isClosedEmbedding.isProperMap
  have h2 : IsProperMap (vertCLM : ℝ → ℂ) :=
    (AddMonoidHomClass.isometry_of_norm vertCLM fun x => by
      simp [vertCLM]).isClosedEmbedding.isProperMap
  have hc : Continuous crossFun :=
    Continuous.sumElim Complex.ofRealCLM.continuous vertCLM.continuous
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  have e : crossFun ⁻¹' K = Sum.inl '' (Complex.ofRealCLM ⁻¹' K) ∪ Sum.inr '' (vertCLM ⁻¹' K) := by
    ext (t | t) <;> simp [crossFun]
  rw [e]
  exact ((h1.isCompact_preimage hK).image continuous_inl).union
    ((h2.isCompact_preimage hK).image continuous_inr)

/-- The coordinate cross `ℝ ∪ iℝ ⊂ ℂ`: two lines meeting transversally at `0`, the local model
`T² × ℝ⁰` of a double point of a discriminant (`k = 1`).
See more: cdm-vassiliev-book, §15.2.4, unnumbered (the local model `T^k × ℝ^(dim V - k)`). -/
def cross : TransverseHypersurface ℂ ℝ (ℝ ⊕ ℝ) where
  toFun := crossFun
  contMDiff := contMDiff_crossFun
  injective_mfderiv
    | .inl p => by rw [mfderiv_crossFun_inl]; exact Complex.ofReal_injective
    | .inr p => by
      rw [mfderiv_crossFun_inr]; intro a b h
      have h' := congrArg Complex.im ((vertCLM_apply a).symm.trans (h.trans (vertCLM_apply b)))
      have h'' : @Eq ℝ a b := by simpa using h'
      exact h''
  finrank_add_one := by rw [Complex.finrank_real_complex, Module.finrank_self]
  isProperMap := isProperMap_crossFun
  transverse s w hs hn hw := by
    have hre : ∀ t, Sum.inl t ∈ s → (w (Sum.inl t)).re = 0 := fun t ht => by
      have h := hn _ ht (1 : ℝ)
      rw [mfderiv_crossFun_inl] at h
      simpa using (inner_ofRealCLM _ 1).symm.trans h
    have him : ∀ t, Sum.inr t ∈ s → (w (Sum.inr t)).im = 0 := fun t ht => by
      have h := hn _ ht (1 : ℝ)
      rw [mfderiv_crossFun_inr] at h
      simpa using (inner_vertCLM _ 1).symm.trans h
    have hre0 := congrArg Complex.re hw
    have him0 := congrArg Complex.im hw
    rw [Complex.re_sum, Complex.zero_re] at hre0
    rw [Complex.im_sum, Complex.zero_im] at him0
    rintro (t | t) ht
    · rw [Finset.sum_eq_single_of_mem _ ht fun q hq hqt => ?_] at him0
      · exact Complex.ext (hre t ht) him0
      rcases q with a | a
      · exact absurd (by simpa using hs _ hq _ ht) hqt
      · exact him a hq
    · rw [Finset.sum_eq_single_of_mem _ ht fun q hq hqt => ?_] at hre0
      · exact Complex.ext hre0 (him t ht)
      rcases q with a | a
      · exact hre a hq
      · exact absurd (by simpa [Complex.ext_iff] using hs _ hq _ ht) hqt

/-- The cross has a genuine double point: `0` lies in the stratum `Σ^(1)` (two sheets meet).
Catalogue: qt-def-stratification-of-a-co-oriented-discriminant-by-self-interse. -/
theorem zero_mem_cross_stratum_one : (0 : ℂ) ∈ cross.stratum 1 := by
  have e : cross.toFun ⁻¹' {0} = {Sum.inl 0, Sum.inr 0} := by
    ext (t | t) <;> simp [cross, Complex.ext_iff]
  show (cross.toFun ⁻¹' {0}).encard = 1 + 1
  rw [e, Set.encard_pair Sum.inl_ne_inr]; rfl

/-- The co-orientation of the cross: `i` along the real axis, `1` along the imaginary axis; at the
double point `0` it is two-valued, as in the source.
See more: cdm-vassiliev-book, §15.2.4, unnumbered. -/
def crossCoorientation : cross.Coorientation where
  toFun := Sum.elim (fun _ => Complex.I) fun _ => 1
  continuous := continuous_const.sumElim continuous_const
  norm_eq_one | .inl _ => by simp | .inr _ => by simp
  inner_mfderiv
    | .inl p, v => by
      rw [show cross.toFun = crossFun from rfl, mfderiv_crossFun_inl]
      exact (inner_ofRealCLM _ v).trans (zero_mul (M₀ := ℝ) v)
    | .inr p, v => by
      rw [show cross.toFun = crossFun from rfl, mfderiv_crossFun_inr]
      exact (inner_vertCLM _ v).trans (zero_mul (M₀ := ℝ) v)

/-- Self-intersections must be transversal: the real axis immersed twice (two coincident sheets
`ℝ ⊕ ℝ → ℂ`) is not a hypersurface with transversal self-intersections.
Catalogue: qt-def-co-orientation. -/
theorem not_exists_doubledLine :
    ¬ ∃ D : TransverseHypersurface ℂ ℝ (ℝ ⊕ ℝ),
      D.toFun = Sum.elim (fun t : ℝ => (t : ℂ)) (fun t : ℝ => (t : ℂ)) := by
  rintro ⟨D, hD⟩
  have hl : ∀ p : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) D.toFun (Sum.inl p) = Complex.ofRealCLM :=
    fun p => by
      have hd := (D.contMDiff (Sum.inl p)).mdifferentiableAt (by simp)
      have h := mfderiv_comp p hd (ContMDiff.inl (I := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞) p
        |>.mdifferentiableAt (by simp))
      have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (D.toFun ∘ Sum.inl) p = Complex.ofRealCLM := by
        rw [show D.toFun ∘ Sum.inl = ⇑Complex.ofRealCLM by
            rw [hD]; funext t; exact (Complex.ofRealCLM_apply t).symm,
          mfderiv_eq_fderiv, Complex.ofRealCLM.fderiv]
      rw [mfderiv_sumInl (p := Sum.inl p)] at h
      exact ((ContinuousLinearMap.comp_id _).symm.trans h.symm).trans hc
  have hr : ∀ p : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) D.toFun (Sum.inr p) = Complex.ofRealCLM :=
    fun p => by
      have hd := (D.contMDiff (Sum.inr p)).mdifferentiableAt (by simp)
      have h := mfderiv_comp p hd (ContMDiff.inr (I := 𝓘(ℝ, ℝ)) (M := ℝ) (n := ∞) p
        |>.mdifferentiableAt (by simp))
      have hc : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (D.toFun ∘ Sum.inr) p = Complex.ofRealCLM := by
        rw [show D.toFun ∘ Sum.inr = ⇑Complex.ofRealCLM by
            rw [hD]; funext t; exact (Complex.ofRealCLM_apply t).symm,
          mfderiv_eq_fderiv, Complex.ofRealCLM.fderiv]
      rw [mfderiv_sumInr] at h
      exact ((ContinuousLinearMap.comp_id _).symm.trans h.symm).trans hc
  have hn : ∀ p v, @inner ℝ ℂ _ Complex.I (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) D.toFun p v) = 0 := by
    rintro (p | p) v
    · rw [hl]; exact (inner_ofRealCLM _ v).trans (zero_mul (M₀ := ℝ) v)
    · rw [hr]; exact (inner_ofRealCLM _ v).trans (zero_mul (M₀ := ℝ) v)
  have := D.transverse {Sum.inl 0, Sum.inr 0}
    (Sum.elim (fun _ => Complex.I) fun _ => -Complex.I)
    (by simp [hD]) (by
      intro p _ v
      rcases p with p | p
      · exact hn _ v
      · exact (fun (u : ℂ) (h : @inner ℝ ℂ _ Complex.I u = 0) =>
          (by rw [inner_neg_left, h, neg_zero] : @inner ℝ ℂ _ (-Complex.I) u = 0)) _
          (hn (Sum.inr p) v))
    (by simp [Finset.sum_pair Sum.inl_ne_inr])
    (Sum.inl 0) (by simp)
  simp at this

end TransverseHypersurface

namespace FilteredDiscriminant

/-- `Σ = {0} ⊂ ℝ` filtered by `Σ_0 = ∅`, `Σ_i = {0}` for `i ≥ 1`. -/
def pointDiscriminant : FilteredDiscriminant ℝ where
  carrier := {0}
  filt i := {x | 1 ≤ i ∧ x = 0}
  isClosed_filt i := by by_cases h : 1 ≤ i <;> simp [h]
  monotone_filt i j hij x hx := ⟨hx.1.trans hij, hx.2⟩
  filt_subset _ _ hx := hx.2

/-- The clopen positive half-line in `ℝ - {0}`. -/
theorem isClopen_pos : IsClopen {x : ↥pointDiscriminant.carrierᶜ | 0 < (x : ℝ)} := by
  have hne : ∀ x : ↥pointDiscriminant.carrierᶜ, (x : ℝ) ≠ 0 := fun x h => x.2 h
  refine ⟨?_, isOpen_lt continuous_const continuous_subtype_val⟩
  have : {x : ↥pointDiscriminant.carrierᶜ | 0 < (x : ℝ)} =
      {x : ↥pointDiscriminant.carrierᶜ | 0 ≤ (x : ℝ)} := by
    ext x
    exact ⟨fun h => show 0 ≤ (x : ℝ) from le_of_lt (show 0 < (x : ℝ) from h),
      fun h => show 0 < (x : ℝ) from lt_of_le_of_ne (show 0 ≤ (x : ℝ) from h) (hne x).symm⟩
  rw [this]; exact isClosed_le continuous_const continuous_subtype_val

open Classical in
/-- `0` on the positive and `1` on the negative half-line, in `H⁰(ℝ - {0}, ℤ)`. -/
def signFun : LocallyConstant (↥pointDiscriminant.carrierᶜ) ℤ :=
  (LocallyConstant.ofIsClopen isClopen_pos).map fun i : Fin 2 => (i : ℤ)

/-- The values of `signFun`. -/
theorem signFun_apply (x : ↥pointDiscriminant.carrierᶜ) :
    signFun x = if 0 < (x : ℝ) then 0 else 1 := by
  by_cases h : 0 < (x : ℝ) <;> simp [signFun, LocallyConstant.ofIsClopen, h]

/-- The jump across `0` is a Vassiliev invariant of degree `1` (it extends over `ℝ - Σ_1`).
Catalogue: qt-def-vassiliev-invariant-2. -/
theorem signFun_degree_one : pointDiscriminant.IsVassilievInvariant 1 signFun :=
  ⟨signFun.comap (⟨fun x => ⟨x.1, fun h => x.2 ⟨le_rfl, h⟩⟩, continuous_subtype_val.subtype_mk _⟩ :
    C(↥(pointDiscriminant.filt 1)ᶜ, ↥pointDiscriminant.carrierᶜ)), fun _ => rfl⟩

/-- The jump across `0` is not of degree `0`: it does not extend over `ℝ - Σ_0 = ℝ`.
Catalogue: qt-def-vassiliev-invariant-2. -/
theorem signFun_not_degree_zero : ¬ pointDiscriminant.IsVassilievInvariant 0 signFun := by
  rintro ⟨g, hg⟩
  have hc := (g.comap (⟨fun x : ℝ => ⟨x, fun h => by simp [pointDiscriminant] at h⟩,
    continuous_id.subtype_mk _⟩ : C(ℝ, ↥(pointDiscriminant.filt 0)ᶜ))).apply_eq_of_preconnectedSpace
    1 (-1)
  have h1 := hg ⟨1, by norm_num [pointDiscriminant]⟩
  have h2 := hg ⟨-1, by norm_num [pointDiscriminant]⟩
  rw [signFun_apply] at h1 h2
  norm_num at h1 h2
  have : (0 : ℤ) = 1 := h1.trans (hc.trans h2.symm)
  norm_num at this

end FilteredDiscriminant

/-- The two vertices `0, 1 ∈ ℝ`. -/
def vertexPair (b : Bool) : ℝ := if b then 1 else 0

/-- Two points over one point resolve to the segment: `(*, 1/2) ∈ Ỹ` for `Bool → Unit`.
Catalogue: qt-def-simplicial-resolution. -/
theorem half_mem_simplicialResolution :
    ((), (1 / 2 : ℝ)) ∈ simplicialResolution (fun _ : Bool => ()) vertexPair := by
  show (1 / 2 : ℝ) ∈ convexHull ℝ (vertexPair '' ((fun _ : Bool => ()) ⁻¹' {()}))
  refine segment_subset_convexHull
    (Set.mem_image_of_mem vertexPair (show false ∈ (fun _ : Bool => ()) ⁻¹' {()} from rfl))
    (Set.mem_image_of_mem vertexPair (show true ∈ (fun _ : Bool => ()) ⁻¹' {()} from rfl)) ?_
  rw [show vertexPair false = 0 from rfl, show vertexPair true = 1 from rfl,
    segment_eq_Icc (by norm_num)]
  norm_num

/-- A fibre is resolved by the hull of that fibre only: for `id : Bool → Bool`, `(true, 1/2) ∉ Ỹ`.
Catalogue: qt-def-simplicial-resolution. -/
theorem half_not_mem_simplicialResolution_id :
    ((true : Bool), (1 / 2 : ℝ)) ∉ simplicialResolution id vertexPair := by
  intro h
  change (1 / 2 : ℝ) ∈ convexHull ℝ (vertexPair '' (id ⁻¹' {true})) at h
  rw [Set.preimage_id, Set.image_singleton, convexHull_singleton] at h
  norm_num [vertexPair] at h

/-- `Ỹ_1` is the set of vertices: the midpoint of the edge is not in `Ỹ_1`.
Catalogue: qt-def-skeletal-filtration-of-a-simplicial-resolution. -/
theorem half_not_mem_skeleton_one :
    ((), (1 / 2 : ℝ)) ∉ simplicialResolutionSkeleton (fun _ : Bool => ()) vertexPair 1 := by
  rintro ⟨s, -, hs, h⟩
  rw [Nat.cast_one, Set.encard_le_one_iff_eq] at hs
  rcases hs with rfl | ⟨b, rfl⟩
  · simp at h
  · rw [Set.image_singleton, convexHull_singleton] at h
    cases b <;> norm_num [vertexPair] at h

/-- `Ỹ_2` contains the edge: the midpoint lies in `Ỹ_2`.
Catalogue: qt-def-skeletal-filtration-of-a-simplicial-resolution. -/
theorem half_mem_skeleton_two :
    ((), (1 / 2 : ℝ)) ∈ simplicialResolutionSkeleton (fun _ : Bool => ()) vertexPair 2 := by
  refine ⟨{false, true}, fun _ _ => rfl, by rw [Set.encard_pair (by decide)]; norm_num, ?_⟩
  refine segment_subset_convexHull
    (Set.mem_image_of_mem vertexPair (show false ∈ ({false, true} : Set Bool) by simp))
    (Set.mem_image_of_mem vertexPair (show true ∈ ({false, true} : Set Bool) by simp)) ?_
  rw [show vertexPair false = 0 from rfl, show vertexPair true = 1 from rfl,
    segment_eq_Icc (by norm_num)]
  norm_num

namespace LongCurve

/-- `t ↦ (t³ + c t) / (1 + t²)`. -/
def nodalFun (c t : ℝ) : ℝ := (t ^ 3 + c * t) / (1 + t ^ 2)

/-- `nodalFun c t - t = (c - 1) t / (1 + t²)`. -/
theorem nodalFun_sub_self (c t : ℝ) : nodalFun c t - t = (c - 1) * t / (1 + t ^ 2) := by
  have h0 : (1 + t ^ 2) ≠ 0 := by positivity
  rw [eq_div_iff h0, sub_mul, nodalFun, div_mul_cancel₀ _ h0]
  ring

/-- `nodalFun c t - t → 0` as `t → ±∞`. -/
theorem tendsto_nodalFun_sub (c : ℝ) :
    Tendsto (fun t => nodalFun c t - t) (cocompact ℝ) (𝓝 0) := by
  have hb : ∀ t : ℝ, ‖nodalFun c t - t‖ ≤ 2 * |c - 1| / (1 + ‖t‖) := by
    intro t
    have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h1 : (0 : ℝ) < 1 + |t| := by positivity
    rw [nodalFun_sub_self, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos h0,
      div_le_div_iff₀ h0 h1]
    have ht : |t| * (1 + |t|) ≤ 2 * (1 + t ^ 2) := by
      nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    calc |c - 1| * |t| * (1 + |t|) = |c - 1| * (|t| * (1 + |t|)) := by ring
      _ ≤ |c - 1| * (2 * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      _ = 2 * |c - 1| * (1 + t ^ 2) := by ring
  have h2 : Tendsto (fun t : ℝ => 1 + ‖t‖) (cocompact ℝ) atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℝ))
  have h3 : Tendsto (fun t : ℝ => 2 * |c - 1| / (1 + ‖t‖)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2
  exact squeeze_zero_norm hb h3

/-- The long curve `t ↦ nodalFun c t • (1, 1, 1)`; `c = -1` has the double points
`f(-1) = f(0) = f(1)`, `c = 0` a cusp at `0`. -/
def nodalCurve (c : ℝ) : LongCurve where
  toFun t := (nodalFun c t, nodalFun c t, nodalFun c t)
  contDiff := by
    have h : ContDiff ℝ ∞ (nodalFun c) := by
      unfold nodalFun
      apply ContDiff.div
      · fun_prop
      · fun_prop
      · intro t; positivity
    exact h.prodMk (h.prodMk h)
  tendsto_diagonal := by
    have h := tendsto_nodalFun_sub c
    exact h.prodMk_nhds (h.prodMk_nhds h)

/-- `nodalCurve c t = (nodalFun c t, nodalFun c t, nodalFun c t)`. -/
theorem nodalCurve_apply (c t : ℝ) :
    nodalCurve c t = (nodalFun c t, nodalFun c t, nodalFun c t) := rfl

/-- `(nodalCurve 0)'(0) = 0`. -/
theorem deriv_nodalCurve_zero : deriv (nodalCurve 0) 0 = 0 := by
  have h : HasDerivAt (nodalFun 0) 0 0 := by
    have h := ((hasDerivAt_pow 3 (0 : ℝ)).add ((hasDerivAt_id' (x := (0 : ℝ))).const_mul 0)).div
      ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1) (by norm_num)
    have e : nodalFun 0 = ((fun x : ℝ => x ^ 3) + fun y => 0 * y) / fun x => 1 + x ^ 2 := by
      funext t; simp [nodalFun]
    rw [e]
    exact h.congr_deriv (by norm_num)
  exact (h.prodMk (h.prodMk h)).deriv

/-- `diagonal' = (1, 1, 1)`. -/
theorem deriv_diagonal (t : ℝ) : deriv (⇑diagonal) t = (1, 1, 1) := by
  rw [show (⇑diagonal) = fun t : ℝ => (t, t, t) from funext diagonal_apply]
  exact ((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))).deriv

/-- A double point `f(x) = f(y)`, `x < y`, gives a point of `Σ̃`: `(f, (-1, 1)) ∈ Σ̃` for
`f = nodalCurve (-1)`.
Catalogue: qt-con-the-incidence-space-tilde-over-the-discriminant. -/
theorem nodal_mem_incidenceSpace :
    (nodalCurve (-1), ((-1 : ℝ), (1 : ℝ))) ∈ incidenceSpace Set.univ :=
  ⟨trivial, by norm_num, Or.inl ⟨by norm_num, by
    show nodalCurve (-1) (-1) = nodalCurve (-1) 1
    rw [nodalCurve_apply, nodalCurve_apply]; norm_num [nodalFun]⟩⟩

/-- Pairs are unordered, recorded as `x ≤ y`: `(f, (1, -1)) ∉ Σ̃`.
Catalogue: qt-con-the-incidence-space-tilde-over-the-discriminant. -/
theorem nodal_swap_not_mem_incidenceSpace :
    (nodalCurve (-1), ((1 : ℝ), (-1 : ℝ))) ∉ incidenceSpace Set.univ := fun h =>
  absurd h.2.1 (by norm_num)

/-- A singular point `f'(x) = 0` gives the diagonal pair: `(nodalCurve 0, (0, 0)) ∈ Σ̃`.
Catalogue: qt-con-the-incidence-space-tilde-over-the-discriminant. -/
theorem cusp_mem_incidenceSpace : (nodalCurve 0, ((0 : ℝ), (0 : ℝ))) ∈ incidenceSpace Set.univ :=
  ⟨trivial, le_rfl, Or.inr ⟨rfl, deriv_nodalCurve_zero⟩⟩

/-- The trivial long knot has no pair at all: `(diagonal, (x, y)) ∉ Σ̃`.
Catalogue: qt-con-the-incidence-space-tilde-over-the-discriminant. -/
theorem diagonal_not_mem_incidenceSpace (x y : ℝ) :
    (diagonal, (x, y)) ∉ incidenceSpace Set.univ := by
  intro h
  simp [incidenceSpace, deriv_diagonal, Prod.ext_iff] at h

/-- A respected pair is a vertex of `σ`: `(f, δ_{(-1,1)}) ∈ σ` for `f = nodalCurve (-1)`.
Catalogue: qt-con-the-simplicial-resolution-of-the-discriminant. -/
theorem mem_discriminantResolution :
    (nodalCurve (-1), Finsupp.single ((-1 : ℝ), (1 : ℝ)) (1 : ℝ)) ∈
      discriminantResolution Set.univ :=
  subset_convexHull ℝ _ ⟨⟨(nodalCurve (-1), (-1, 1)), nodal_mem_incidenceSpace⟩, rfl, rfl⟩

/-- A non-singular curve has empty fibre in `σ`: `(diagonal, τ) ∉ σ`.
Catalogue: qt-con-the-simplicial-resolution-of-the-discriminant. -/
theorem diagonal_not_mem_discriminantResolution (τ : (ℝ × ℝ) →₀ ℝ) :
    (diagonal, τ) ∉ discriminantResolution Set.univ := by
  intro h
  change τ ∈ convexHull ℝ ((fun q : incidenceSpace Set.univ => Finsupp.single q.1.2 (1 : ℝ)) ''
    ((fun q : incidenceSpace Set.univ => q.1.1) ⁻¹' {diagonal})) at h
  have : (fun q : incidenceSpace Set.univ => q.1.1) ⁻¹' {diagonal} = ∅ := by
    ext ⟨⟨g, x, y⟩, hq⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro rfl
    exact diagonal_not_mem_incidenceSpace x y hq
  rw [this, Set.image_empty, convexHull_empty] at h
  exact h

/-- Vertices of `σ` are unordered pairs `x ≤ y`: `(f, δ_{(1,-1)}) ∉ σ`.
Catalogue: qt-con-the-simplicial-resolution-of-the-discriminant. -/
theorem swap_not_mem_discriminantResolution :
    (nodalCurve (-1), Finsupp.single ((1 : ℝ), (-1 : ℝ)) (1 : ℝ)) ∉
      discriminantResolution Set.univ := by
  intro h
  have key : convexHull ℝ ((fun q : incidenceSpace Set.univ => Finsupp.single q.1.2 (1 : ℝ)) ''
      ((fun q : incidenceSpace Set.univ => q.1.1) ⁻¹' {nodalCurve (-1)})) ⊆
      {τ : (ℝ × ℝ) →₀ ℝ | τ ((1 : ℝ), (-1 : ℝ)) = 0} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨⟨⟨g, p, q⟩, hq⟩, -, rfl⟩
      have hpq : p ≤ q := hq.2.1
      have hne : (p, q) ≠ ((1 : ℝ), (-1 : ℝ)) := fun e => by
        simp only [Prod.mk.injEq] at e; linarith [e.1, e.2]
      show Finsupp.single (p, q) (1 : ℝ) ((1 : ℝ), (-1 : ℝ)) = 0
      rw [Finsupp.single_apply, if_neg hne]
    · intro x hx y hy a b _ _ _
      simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hx hy ⊢
      rw [hx, hy]; ring
  have := key h
  simp at this

end LongCurve

namespace PontryaginThomData

/-- `Σ₂ = S ⊆ V₁ = V₂ = ℝ` (`s = 0`, `ε = 1`) with the tautological slice. -/
def idData (S : Set ℝ) : PontryaginThomData ℝ 0 where
  disc := S
  sub := ⊤
  finrank_add := by simp
  normal := 0
  ker_normal := by simp
  ε := 1
  ε_pos := one_pos
  normalChart := id
  slice :=
    { toFun := fun x => (⟨x.1.1, Submodule.mem_top, x.1.2⟩, 0)
      invFun := fun y => ⟨⟨y.1.1, y.1.2.2⟩,
        Metric.self_subset_thickening one_pos _ Submodule.mem_top⟩
      left_inv := fun x => rfl
      right_inv := fun y => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  slice_snd _ := Subsingleton.elim _ _
  slice_symm_zero _ := rfl

/-- For `V₁ = V₂` (`s = 0`) nothing is collapsed: no point of `Σ₂` goes to the base point `∞`.
Catalogue: qt-con-pontrjagin-thom-construction. -/
theorem collapse_idData_ne_infty (S : Set ℝ) (x : S) :
    (idData S).collapse (x : OnePoint S) ≠ OnePoint.infty := by
  show (idData S).collapseFun (x : OnePoint S) ≠ OnePoint.infty
  simp only [collapseFun]
  split
  · exact OnePoint.coe_ne_infty _
  · rename_i h
    exact absurd (Metric.self_subset_thickening one_pos _
      (Submodule.mem_top (x := (x : ℝ)) (R := ℝ))) h

/-- The ambient space `V₂ = ℝ³`, written `(ℝ × ℝ) × ℝ` (sup norm). -/
abbrev V3 := (ℝ × ℝ) × ℝ

/-- The plane `V₁ = {z = 0}`. -/
def planeZ : Submodule ℝ V3 := LinearMap.ker (LinearMap.snd ℝ (ℝ × ℝ) ℝ)

/-- The discriminant `Σ₂ = {x = 0}`. -/
def planeX : Set V3 := {v | v.1.1 = 0}

/-- `V₁` has codimension one. -/
theorem finrank_planeZ : Module.finrank ℝ planeZ + 1 = Module.finrank ℝ V3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd ℝ (ℝ × ℝ) ℝ)
  rw [LinearMap.range_eq_top.2 LinearMap.snd_surjective, finrank_top, Module.finrank_self] at h
  rw [planeZ, ← h]; ring

/-- The `1`-neighbourhood of `V₁` is the slab `|z| < 1`. -/
theorem mem_thickening_planeZ (v : V3) :
    v ∈ Metric.thickening 1 (planeZ : Set V3) ↔ |v.2| < 1 := by
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨w, hw, hd⟩
    have hw2 : w.2 = 0 := hw
    have := (le_max_right _ _).trans_lt ((Prod.dist_eq (x := v) (y := w)).symm ▸ hd)
    rwa [hw2, Real.dist_eq, sub_zero] at this
  · intro h
    refine ⟨(v.1, 0), show (0 : ℝ) = 0 from rfl, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero]
    simpa using h

/-- A homeomorphism `(-1, 1) ≃ₜ ℝ` fixing `0`. -/
def ioo : Set.Ioo (-1 : ℝ) 1 ≃ₜ ℝ :=
  (orderIsoIooNegOneOne ℝ).symm.toHomeomorph.trans
    (Homeomorph.subRight ((orderIsoIooNegOneOne ℝ).symm ⟨0, by norm_num, by norm_num⟩))

/-- `ioo` fixes `0`. -/
theorem ioo_symm_zero : (ioo.symm 0 : ℝ) = 0 := by
  simp [ioo, Homeomorph.symm_trans_apply]

/-- The transversal pair `Σ₁ = {x = z = 0} ⊂ V₁ = {z = 0} ⊂ ℝ³`, `Σ₂ = {x = 0}`, `s = 1`, `ε = 1`:
the slab of `Σ₂` over `|z| < 1` is `Σ₁ × ℝ` through `(0, y, z) ↦ ((0, y, 0), φ z)`, with normal
coordinate `z` and `ψ = φ` (extended by `0` off `(-1, 1)`).
See more: cdm-vassiliev-book, §15.2.3, unnumbered (a hypersurface meeting a plane transversally). -/
def planePair : PontryaginThomData V3 1 where
  disc := planeX
  sub := planeZ
  finrank_add := finrank_planeZ
  normal := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ
  ker_normal := by ext v; simp [planeZ, funext_iff]
  ε := 1
  ε_pos := one_pos
  normalChart u _ := if h : u 0 ∈ Set.Ioo (-1 : ℝ) 1 then ioo ⟨u 0, h⟩ else 0
  slice :=
    { toFun := fun x => (⟨(x.1.1.1, 0), show (0 : ℝ) = 0 from rfl, x.1.2⟩,
        fun _ => ioo ⟨x.1.1.2, abs_lt.1 ((mem_thickening_planeZ _).1 x.2)⟩)
      invFun := fun y => ⟨⟨(y.1.1.1, ioo.symm (y.2 0)), y.1.2.2⟩,
        (mem_thickening_planeZ _).2 (abs_lt.2 (ioo.symm (y.2 0)).2)⟩
      left_inv := fun x => by
        ext <;> simp
      right_inv := fun y => by
        refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
        · exact Prod.ext rfl (y.1.2.1).symm
        · simp only [Subsingleton.elim i 0]; exact ioo.apply_symm_apply _
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  slice_snd x := funext fun _ => by
    split_ifs with h
    · rfl
    · exact absurd (abs_lt.1 ((mem_thickening_planeZ _).1 x.2)) h
  slice_symm_zero x := by
    show ((x.1.1 : ℝ × ℝ), (ioo.symm 0 : ℝ)) = x.1
    rw [ioo_symm_zero]; exact Prod.ext rfl (x.2.1).symm

/-- A point of `Σ₂` outside `V_ε` collapses to the base point: `(0, 0, 5) ↦ ∞` for `planePair`.
Catalogue: qt-con-pontrjagin-thom-construction. -/
theorem collapse_planePair_far :
    planePair.collapse ((⟨((0, 0), 5), rfl⟩ : planePair.disc) : OnePoint planePair.disc) =
      OnePoint.infty := by
  unfold collapse
  simp only [ContinuousMap.coe_mk, collapseFun]
  rw [dif_neg]
  rw [show planePair.ε = 1 from rfl, show (planePair.sub : Set V3) = planeZ from rfl,
    mem_thickening_planeZ]
  norm_num

/-- The ambient space `V₂ = ℝ²`, written `ℝ × ℝ` (sup norm). -/
abbrev V2 := ℝ × ℝ

/-- The line `V₁ = {y = 0}`. -/
def lineY : Submodule ℝ V2 := LinearMap.ker (LinearMap.snd ℝ ℝ ℝ)

/-- For `V₁ = {y = 0} ⊂ ℝ²` (`s = 1`) the slice's `ℝ`-coordinate depends only on the height `y`,
the same on every sheet of `Σ₂`: at `(0, 1/2)` and `(1, 1/2)` (on `Σ₂ = {x = 0} ∪ {x = 1}`, say)
it agrees. A slice flipping the normal direction on the sheet `x = 1` only is excluded.
Catalogue: qt-con-pontrjagin-thom-construction. -/
theorem slice_snd_eq_of_sub_eq_lineY (P : PontryaginThomData V2 1) (hsub : P.sub = lineY)
    (a b : {x : P.disc | x.1 ∈ Metric.thickening P.ε (P.sub : Set V2)})
    (ha : a.1.1 = (0, 1 / 2)) (hb : b.1.1 = (1, 1 / 2)) :
    (P.slice a).2 = (P.slice b).2 := by
  rw [P.slice_snd, P.slice_snd]
  have hk := P.ker_normal
  rw [hsub] at hk
  have h : a.1.1 - b.1.1 ∈ lineY := by
    rw [ha, hb]
    show (1 / 2 : ℝ) - 1 / 2 = 0
    ring
  rw [← hk] at h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
  exact congrArg P.normalChart h

end PontryaginThomData

namespace PontryaginThomData

open CategoryTheory AlgebraicTopology Simplicial in
/-- A map of spaces whose source has a point induces a non-zero map on `H₀(-; ℤ)`: the
class of a point goes to the class of its image, which the augmentation sends to `1`. -/
theorem singularHomology_zero_map_ne_zero {X Y : TopCat.{0}} (f : X ⟶ Y)
    (x : (TopCat.toSSet.obj X) _⦋0⦌) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).map f ≠ 0 := by
  intro h
  have h' : SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) 0 = 0 := h
  have key : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ ℤ)).liftCycles
      ((TopCat.toSSet.obj X).ιChainComplex x) 0 (by simp) (by simp) ≫
      ((TopCat.toSSet.obj X).chainComplex _).homologyπ 0 ≫
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of ℤ ℤ) 0 ≫
      (TopCat.toSSet.obj Y).homology₀ε (ModuleCat.of ℤ ℤ) = 𝟙 _ := by
    simp only [SSet.homologyMap, HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.liftCycles_comp_cyclesMap_assoc, SSet.ι_chainComplexMap_f]
    exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε _ _ _
  simp only [h', Limits.zero_comp, Limits.comp_zero] at key
  have := congrArg (fun g : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ => g.hom (1 : ℤ)) key
  simp at this

/-- The Pontrjagin–Thom map `H₀(Σ₂^•; ℤ) → H₀((Σ₁ × ℝ)^•; ℤ)` of the transversal pair
`planePair` (`s = 1`) is not the zero map (the junk value): the base point `∞` is fixed by the
collapse, so its class survives, and the augmentation sends it to `1`.
Catalogue: qt-con-pontrjagin-thom-construction. -/
theorem homologyMap_planePair_ne_zero : planePair.homologyMap ℤ 0 ≠ 0 :=
  singularHomology_zero_map_ne_zero _
    ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ OnePoint.infty))

end PontryaginThomData
