import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.PantsCharts
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CollarSignsDisc
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.StandardPosition
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TurnBackLevel

/-!
# Diagrams straight near the curves, seen in the chart of a region

In the chart of a region off a pants decomposition a flat link that is straight near the curves and
misses the axes of the region is a slit picture. So it either has a turn back in the region, and
then it has fewer crossings, or joins no two rim points of one block there.

## Main results

* `Canon.PantsChart.exists_isSlitPicture`
* `Canon.PantsChart.mem_crossingSpan_or_blocks`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon

open Skein (thickeningOrientation)

/-- The height of the standard chart of the disc of a point given by this height. -/
private lemma discHeight_div_sqrt {u : ℝ} (hu : u ^ 2 < 1) :
    (√(1 + (u / √(1 - u ^ 2)) ^ 2))⁻¹ * (u / √(1 - u ^ 2)) = u := by
  have h0 : 0 < 1 - u ^ 2 := by linarith
  rw [div_pow, Real.sq_sqrt h0.le, show 1 + u ^ 2 / (1 - u ^ 2) = (1 - u ^ 2)⁻¹ by
    field_simp; ring, Real.sqrt_inv, inv_inv]
  field_simp

namespace PantsChart

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}
  (C : PantsChart P b) {m : Fin P.numComponents → ℕ}
  {x : (i : Fin P.numComponents) → Fin (m i) → ℝ} (hx : ∀ i j, |x i j| < 1 / 8)
  {L : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)} {δ : ℝ}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Below half the width the polar coordinates at an end are band coordinates. -/
theorem exists_bandDepth (l : Fin 3) :
    ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc 0 (C.width / 2)) ∧ InjOn μ (Icc 0 (C.width / 2)) ∧
      (∀ r ∈ Icc 0 (C.width / 2), |μ r| < 1) ∧ ∀ r ∈ Ioc 0 (C.width / 2), ∀ t,
        C.toFun (Complex.slitEnd l r t) = b (C.side l).1 (C.turn l * t, μ r) := by
  have hw := C.width_pos
  set s : ℝ → ℝ := fun r => r / C.width / √(1 - (r / C.width) ^ 2)
  have hu : ∀ r ∈ Icc 0 (C.width / 2), 0 ≤ r / C.width ∧ r / C.width ≤ 1 / 2 ∧
      (r / C.width) ^ 2 < 1 := fun r hr => by
    have h1 : r / C.width ≤ 1 / 2 := by rw [div_le_iff₀ hw]; linarith [hr.2]
    have h0 : 0 ≤ r / C.width := div_nonneg hr.1 hw.le
    exact ⟨h0, h1, by nlinarith⟩
  have hsign : C.sign l * C.sign l = 1 := by rcases C.sign_eq l with h | h <;> simp [h]
  refine ⟨fun r => C.sign l * s r, continuousOn_const.mul (((continuousOn_id.div_const _)).div
    ((continuous_const.sub ((continuous_id.div_const _).pow 2)).sqrt.continuousOn) fun r hr =>
      (Real.sqrt_pos.2 (by linarith [(hu r hr).2.2] : (0 : ℝ) < 1 - (r / C.width) ^ 2)).ne'),
    fun r hr r' hr' h => ?_, fun r hr => ?_, fun r hr t => ?_⟩
  · have h' : s r = s r' := by
      simpa [← mul_assoc, hsign] using congrArg (fun v => C.sign l * v) h
    have h2 := congrArg (fun v => (√(1 + v ^ 2))⁻¹ * v) h'
    simp only [s, discHeight_div_sqrt (hu r hr).2.2, discHeight_div_sqrt (hu r' hr').2.2] at h2
    exact (div_left_inj' hw.ne').1 h2
  · obtain ⟨h0, h1, h2⟩ := hu r hr
    have hroot : 0 < √(1 - (r / C.width) ^ 2) := Real.sqrt_pos.2 (by linarith)
    rw [abs_mul, show |C.sign l| = 1 by rcases C.sign_eq l with h | h <;> simp [h], one_mul,
      abs_of_nonneg (div_nonneg h0 hroot.le), div_lt_one hroot, Real.lt_sqrt h0]
    nlinarith
  · obtain ⟨-, -, h2⟩ := hu r (Ioc_subset_Icc_self hr)
    have hs : 0 < s r := div_pos (div_pos hr.1 hw) (Real.sqrt_pos.2 (by linarith))
    have he := C.apply_end l t (s r) hs
    rw [show (√(1 + s r ^ 2))⁻¹ * s r = r / C.width from discHeight_div_sqrt h2,
      mul_div_cancel₀ _ hw.ne'] at he
    exact he

variable (hst : ∀ i t s, |s| ≤ δ →
  (b i (t, s) ∈ L.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n))
include hx hst

/-- **The picture of a region.** A link straight near the curves that misses the two axes of a
region is a slit picture in its chart, to some depth below half the width. -/
theorem exists_isSlitPicture (hδ : 0 < δ)
    (hxi : ∀ i, Injective (x i))
    (hax : ∀ k : Fin 2, Disjoint L.shadow
      (C.toFun '' {z : ℂ | z.im = 0 ∧ 1 < ![-1, 1] k * z.re})) :
    ∃ ρ ≤ C.width / 2,
      IsSlitPicture C.toFun ρ (fun l j => C.turn l * x (C.side l).1 j) L.shadow := by
  have hw := C.width_pos
  set h : ℝ → ℝ := fun s => (√(1 + s ^ 2))⁻¹ * s
  have hh0 : h 0 = 0 := by simp [h]
  have hhδ : 0 < h δ := by positivity
  refine ⟨min (min (C.width * h δ) (1 / 200)) (C.width / 2), min_le_right _ _,
    lt_min (lt_min (mul_pos hw hhδ) (by norm_num)) (by linarith),
    (min_le_left _ _).trans (min_le_right _ _), L.isCompact_shadow.isClosed,
    fun l j => ?_, fun l j j' e => hxi _ (mul_left_cancel₀ ?_ e), fun z h1 h2 hz => ?_,
    fun l r t hr hrρ => ?_⟩
  · rw [abs_mul, show |C.turn l| = 1 by rcases C.turn_eq l with h | h <;> simp [h], one_mul]
    exact hx _ _
  · rcases C.turn_eq l with h | h <;> simp [h]
  · by_contra hn
    simp only [Complex.mem_doubleSlitPlane, not_or, not_not, not_lt] at hn
    obtain ⟨him, hre⟩ := hn
    obtain ⟨k, hk⟩ : ∃ k : Fin 2, 1 < ![-1, 1] k * z.re := by
      rcases lt_trichotomy z.re 0 with hneg | h0 | hpos
      · rw [abs_of_neg hneg] at hre
        refine ⟨0, ?_⟩
        have : z.re ≠ -1 := fun e => h1 (Complex.ext (by simpa using e) (by simpa using him))
        simp only [Matrix.cons_val_zero, neg_one_mul]
        exact lt_of_le_of_ne hre fun e => this (by linarith)
      · rw [h0, abs_zero] at hre
        linarith
      · rw [abs_of_pos hpos] at hre
        refine ⟨1, ?_⟩
        have : z.re ≠ 1 := fun e => h2 (Complex.ext (by simpa using e) (by simpa using him))
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
        exact lt_of_le_of_ne hre (Ne.symm this)
    exact disjoint_left.1 (hax k) hz ⟨z, ⟨him, hk⟩, rfl⟩
  · have hrδ : r / C.width ≤ h δ := by
      rw [div_le_iff₀ hw, mul_comm]
      exact hrρ.trans ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨s, hs, hsr⟩ := intermediate_value_Icc hδ.le
      (contDiff_discHeight.continuous.continuousOn)
      (show r / C.width ∈ Icc (h 0) (h δ) from ⟨by rw [hh0]; exact (div_pos hr hw).le, hrδ⟩)
    have hs0 : 0 < s := hs.1.lt_of_ne fun e => by
      rw [← e] at hsr
      exact (div_pos hr hw).ne' (hsr.symm.trans hh0)
    have he := C.apply_end l t s hs0
    rw [show (√(1 + s ^ 2))⁻¹ * s = r / C.width from hsr, mul_div_cancel₀ _ hw.ne'] at he
    have hsd : |(bif (C.side l).2 then 1 else -1) * s| ≤ δ := by
      cases (C.side l).2 <;> simp [abs_of_pos hs0, hs.2]
    rw [he, hst _ _ _ hsd]
    refine exists_congr fun j => ?_
    rcases C.turn_eq l with h' | h'
    · simp [h']
    · rw [h']
      exact ⟨fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩,
        fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩⟩

variable [SecondCountableTopology F] {genera : List ℕ} {o : ManifoldOrientation (𝓡 2) F}
  {c : F × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
  {K : Type*} [Field K] {A : Kˣ} {ρ c₀ ε : ℝ}
  {W : FibreWindow (𝓡 2) (thickeningOrientation o) (Prod.fst : F × openUnitInterval → F)}

/-- **A region.** A flat link straight near the curves with a slit picture in the chart of a region
has fewer crossings, or joins no two rim points of one block there. -/
theorem mem_crossingSpan_or_blocks (hA : -(A : K) ^ 2 - (↑A⁻¹ : K) ^ 2 ≠ 0)
    (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
    (hbd : Pairwise (Disjoint on fun i => Set.range (b i))) (hxi : ∀ i, Injective (x i))
    (hL : L.IsFlat) (hδ : 0 < δ) (hρ : ρ ≤ C.width / 2)
    (hS : IsSlitPicture C.toFun ρ (fun l j => C.turn l * x (C.side l).1 j) L.shadow)
    (hR : IsSlitRadius C.toFun ρ (fun l j => C.turn l * x (C.side l).1 j) L.shadow c₀)
    (hW : IsSlitWindow C.toFun c₀ ε W) :
    collarVector hc K A (SkeinModule.mk _ K A L) ∈
        crossingSpan hc K A P (collarSigns c L) (· < m) ∨
      ∀ y ∈ W.rim L, ∀ z ∈ W.rim L, W.IsJoined L y z →
        slitBlock (W.rimPlace y) = slitBlock (W.rimPlace z) → z = y := by
  refine or_iff_not_imp_right.2 fun hn => ?_
  simp only [not_forall, exists_prop] at hn
  obtain ⟨y, hy, z, hz, hyz, hblock, hne⟩ := hn
  obtain ⟨l, j, j', hlt, hgap, y', hy', z', hz', hyz', hyr, hzr⟩ :=
    hW.exists_turn_back hS hR continuous_fst
      (hW.isTransverseToRim hS hR hL.isRegularShadow.immersed)
      (hL.injOn_fst.mono inter_subset_left) hy hz hyz hne hblock
  obtain ⟨μ, hμ, hμi, hμ1, he⟩ := C.exists_bandDepth l
  have hρ0 := hS.pos
  have hsub : Icc (ρ / 4) ρ ⊆ Icc 0 (C.width / 2) := Icc_subset_Icc (by linarith) hρ
  obtain ⟨L', k, k', hL', hval, hout, ⟨r, hr, hdisc⟩, l₀, w, hw, hlw, p, hp, hp8, hlev⟩ :=
    hW.exists_level_of_turn_back (R := K) (A := A) finrank_euclideanSpace_fin
      C.isLocalDiffeomorphAt hL hS hR hlt hgap hy' hz' hyz' hyr hzr (e := b (C.side l).1)
      (C.turn_eq l) (hμ.mono hsub) (hμi.mono hsub) (fun r hr => hμ1 r (hsub hr))
      fun r hr => he r ⟨by linarith [hr.1], hr.2.trans hρ⟩
  have hsame : ∀ u ∉ range (b (C.side l).1), (u ∈ L'.shadow ↔ u ∈ L.shadow) := fun u hu =>
    ⟨fun h => (hout.subset ⟨h, hu⟩).1, fun h => (hout.symm.subset ⟨h, hu⟩).1⟩
  have hstr : ∀ i ≠ (C.side l).1, ∀ t s, |s| ≤ δ →
      (b i (t, s) ∈ L'.shadow ↔ ∃ j, ∃ n : ℤ, t = x i j + n) := fun i hi t s hs => by
    rw [hsame _ fun hr => disjoint_left.1 (hbd hi) (mem_range_self (t, s)) hr]
    exact hst i t s hs
  have hL'mem : collarVector hc K A (SkeinModule.mk _ K A L') ∈
      crossingSpan hc K A P (collarSigns c L) (· < m) := by
    rw [← collarSigns_eq_of_shadow_sdiff_eq hc hL' hL W hr hdisc]
    exact collarVector_mk_mem_crossingSpan_of_level hc (fun i => (hb i).1) (fun i => (hb i).2)
      hbd (fun i q => (hx i q).trans (by norm_num)) hxi hL' hδ hstr hw hlw
      (Nat.sub_lt j.pos two_pos) (fun q => (hp8 q).trans (by norm_num)) hp hlev
  have hmap := congrArg (collarVector hc K A) hval
  simp only [map_smul] at hmap
  refine (Submodule.smul_mem_iff _ (pow_ne_zero k hA)).1 ?_
  rw [hmap]
  exact Submodule.smul_mem _ _ hL'mem

end PantsChart

end Canon

end
