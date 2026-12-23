import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.EndStraightening

/-!
# The developed end of a deformed figure-eight cusp

In the bent coordinate the height of a developed slice tends to infinity as its depth tends to
zero. A continuous injective equivariant map of the high points of small depth, whose height
grows like this and which takes one slice onto a graph, takes the deeper points onto the points
above this graph.

## Main results

* `WRT.FigureEightAsymptotics.exists_lt_endHeight`
* `WRT.FigureEightAsymptotics.image_deepSet`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups
open Canon Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.FigureEight
open Canon.UpperHalfSpace3.FigureEight.Parameters

namespace WRT.FigureEightAsymptotics

open Canon.IdealTetrahedron EisensteinInt

variable {v : Fin 4 → Fin 2 → ℂ} {w : Fin 4 → ℝ} {a : Fin 4}

/-- A combination of null forms with one vector at infinity: the point lies over a bounded part of
the plane and is as high as the other weights are small. -/
theorem le_formPoint_height_sq (ha : v a 1 = 0) (hw : ∀ k, 0 ≤ w k)
    (h11 : 0 < (nullSum v w 1 1).re) (hdet : 0 < (nullSum v w).det.re) :
    ‖(formPoint (nullSum v w)).base‖ ≤ ∑ k, ‖v k 0‖ / ‖v k 1‖ ∧
      w a * Complex.normSq (v a 0) ≤
        (formPoint (nullSum v w)).height ^ 2 * ∑ k, w k * Complex.normSq (v k 1) := by
  set R := ∑ k, ‖v k 0‖ / ‖v k 1‖
  set C := ∑ k, w k * Complex.normSq (v k 1)
  have hC : (nullSum v w 1 1).re = C := by
    simp [C, nullSum_apply, Complex.mul_conj, Complex.re_sum]
  refine ⟨?_, ?_⟩
  · rw [formPoint_base h11 hdet, norm_div, Complex.norm_real, Real.norm_of_nonneg h11.le,
      div_le_iff₀ h11, hC, Finset.mul_sum, nullSum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [_root_.norm_mul, _root_.norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw k),
      RCLike.norm_conj,
      Complex.normSq_eq_norm_sq, mul_left_comm R]
    refine mul_le_mul_of_nonneg_left ?_ (hw k)
    rcases (norm_nonneg (v k 1)).eq_or_lt with h | h
    · simp [← h]
    have hk : ‖v k 0‖ / ‖v k 1‖ ≤ R :=
      Finset.single_le_sum (f := fun l => ‖v l 0‖ / ‖v l 1‖) (fun l _ => by positivity)
        (Finset.mem_univ k)
    rw [div_le_iff₀ h] at hk
    nlinarith
  · rw [formPoint_height h11 hdet, div_pow, Real.sq_sqrt hdet.le, hC, div_mul_eq_mul_div,
      le_div_iff₀ (by rw [← hC]; positivity)]
    have hd := congrArg Complex.re (two_mul_det_nullSum v w)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.ofReal_re] at hd
    set f : Fin 4 → Fin 4 → ℝ := fun k l =>
      w k * w l * Complex.normSq (v k 0 * v l 1 - v k 1 * v l 0) with hf
    have hnn : ∀ k l, 0 ≤ f k l := fun k l =>
      mul_nonneg (mul_nonneg (hw k) (hw l)) (Complex.normSq_nonneg _)
    have h1 : ∀ k, f a k = w a * Complex.normSq (v a 0) * (w k * Complex.normSq (v k 1)) :=
      fun k => by simp [f, ha]; ring
    have h2 : ∀ k, f k a = w a * Complex.normSq (v a 0) * (w k * Complex.normSq (v k 1)) :=
      fun k => by simp [f, ha]; ring
    have hsum : (∑ l, f a l) + ∑ k ∈ Finset.univ.erase a, f k a ≤ ∑ k, ∑ l, f k l := by
      rw [← Finset.add_sum_erase _ (fun k => ∑ l, f k l) (Finset.mem_univ a)]
      refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
      exact Finset.single_le_sum (fun l _ => hnn k l) (Finset.mem_univ a)
    have h0 : f a a = 0 := by simp [f, ha]
    rw [Finset.sum_erase (f := fun k => f k a) _ h0, Finset.sum_congr rfl fun l _ => h1 l,
      Finset.sum_congr rfl fun k _ => h2 k, ← Finset.mul_sum] at hsum
    nlinarith [hd, hsum, hdet, mul_pos h11 h11]

/-- Twisted weights differ from the weights by bounded factors. -/
theorem weightTwist_bounds (d : Fin 4 → Fin 4 → ℝ) {u : Fin 4 → ℝ} (hu : IsWeight u) (k : Fin 4) :
    u k * Real.exp (-2 * ∑ i, ∑ l, |d i l|) ≤ weightTwist d u k ∧
      weightTwist d u k ≤ u k * Real.exp (2 * ∑ i, ∑ l, |d i l|) := by
  set D := ∑ i, ∑ l, |d i l|
  have hb : ∀ i, |∑ l, d i l * u l| ≤ D := fun i => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => ?_).trans
      (Finset.single_le_sum (f := fun i => ∑ l, |d i l|)
        (fun i _ => Finset.sum_nonneg fun l _ => abs_nonneg _) (Finset.mem_univ i)))
    rw [abs_mul, abs_of_nonneg (hu.nonneg l)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (hu.sum_eq_one ▸ Finset.single_le_sum (fun j _ => hu.nonneg j) (Finset.mem_univ l))
  have he : ∀ i, Real.exp (-D) ≤ Real.exp (∑ l, d i l * u l) ∧
      Real.exp (∑ l, d i l * u l) ≤ Real.exp D := fun i => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hb i)
    exact ⟨Real.exp_le_exp.2 h1, Real.exp_le_exp.2 h2⟩
  set S := ∑ j, u j * Real.exp (∑ l, d j l * u l)
  have hS1 : Real.exp (-D) ≤ S := by
    calc Real.exp (-D) = ∑ j, u j * Real.exp (-D) := by
          rw [← Finset.sum_mul, hu.sum_eq_one, one_mul]
      _ ≤ S := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j).1 (hu.nonneg j)
  have hS2 : S ≤ Real.exp D := by
    calc S ≤ ∑ j, u j * Real.exp D :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j).2 (hu.nonneg j)
      _ = Real.exp D := by rw [← Finset.sum_mul, hu.sum_eq_one, one_mul]
  have hS : 0 < S := (Real.exp_pos _).trans_le hS1
  have e1 : Real.exp (-2 * D) * Real.exp D = Real.exp (-D) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * D) * Real.exp (-D) = Real.exp D := by rw [← Real.exp_add]; ring_nf
  constructor
  · rw [weightTwist, le_div_iff₀ hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (he k).1) (hu.nonneg k)
    exact (mul_le_mul_of_nonneg_left hS2 (Real.exp_pos _).le).trans e1.le
  · rw [weightTwist, div_le_iff₀ hS, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((he k).2.trans ?_) (hu.nonneg k)
    exact e2.ge.trans (mul_le_mul_of_nonneg_left hS1 (Real.exp_pos _).le)

/-- A corner whose weight is nearly one is developed high over a bounded part of the plane. -/
theorem eventually_lt_cornerPoint_height {P : Parameters} (hP : P.IsRiley) (i : Fin 2)
    (a : Fin 4) (M : ℝ) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ u, IsWeight u → 1 / 2 < u a → 1 - u a = e →
      M * (1 + ‖P.eigen - P.eigen⁻¹‖ *
          ‖(cornerWord P.pairing i a • P.cellPoint i u).base‖) <
        (cornerWord P.pairing i a • P.cellPoint i u).height := by
  set g := cornerWord P.pairing i a
  set v : Fin 4 → Fin 2 → ℂ := fun k => (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ P.cusp i k with hv
  obtain ⟨c, hc, hca⟩ := hP.exists_cornerWord_mulVec i a
  have hva : v a 0 = c ∧ v a 1 = 0 := by simp [hv, g, hca]
  set R := ∑ k, ‖v k 0‖ / ‖v k 1‖
  set D := ∑ k, ∑ l, |P.shift i k l|
  set C := ∑ k, Complex.normSq (v k 1)
  set M' := max M 0 * (1 + ‖P.eigen - P.eigen⁻¹‖ * R) with hM'
  set κ := 1 / 2 * Real.exp (-2 * D) * Complex.normSq c
  have hκ : 0 < κ := by have := Complex.normSq_pos.2 hc; positivity
  have hlim : ∀ᶠ e in 𝓝 (0 : ℝ), M' ^ 2 * (Real.exp (2 * D) * C) * e < κ :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt_const (by simpa using hκ)
  filter_upwards [hlim] with e he u hu hua hue
  set w := weightTwist (P.shift i) u
  have hw1 := isWeight_weightTwist (P.shift i) hu
  obtain ⟨h11, hdet⟩ := nullSum_weight_pos hP i hw1
  have hform : g • P.cellPoint i u = formPoint (nullSum v w) := by
    rw [Parameters.cellPoint, ← formPoint_congr g (isHermitian_nullSum _ _) h11 hdet,
      ← nullSum_mulVec]
  have hpos : 0 < (nullSum v w 1 1).re ∧ 0 < (nullSum v w).det.re := by
    obtain ⟨k, hk, hkpos⟩ : ∃ k, k ≠ a ∧ 0 < w k := by
      by_contra h
      push Not at h
      exact hw1.ne_one a ((Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun k _ hk =>
        le_antisymm (h k hk) (hw1.nonneg k)).symm.trans hw1.sum_eq_one)
    refine nullSum_pos hw1.nonneg ((weightTwist_bounds _ hu a).1.trans_lt' (by positivity)) hkpos ?_
    intro h
    refine hP.cusp_independent i hk.symm ?_
    have hdg := g.det_coe
    rw [Matrix.det_fin_two] at hdg
    simp [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
    linear_combination h +
      (P.cusp i a 1 * P.cusp i k 0 - P.cusp i a 0 * P.cusp i k 1) * hdg
  obtain ⟨hb, hh⟩ := le_formPoint_height_sq hva.2 hw1.nonneg hpos.1 hpos.2
  rw [← hform] at hb hh
  set q := g • P.cellPoint i u
  have hC : ∑ k, w k * Complex.normSq (v k 1) ≤ Real.exp (2 * D) * C * e := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases eq_or_ne k a with rfl | hk
    · simp [hva.2]
    rw [show Real.exp (2 * D) * Complex.normSq (v k 1) * e =
      e * Real.exp (2 * D) * Complex.normSq (v k 1) by ring]
    refine mul_le_mul_of_nonneg_right ((weightTwist_bounds _ hu k).2.trans ?_)
      (Complex.normSq_nonneg _)
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h := Finset.add_le_sum (f := u) (fun l _ => hu.nonneg l) (Finset.mem_univ k)
      (Finset.mem_univ a) hk
    rw [hu.sum_eq_one] at h
    linarith
  have hlow : κ ≤ w a * Complex.normSq (v a 0) := by
    rw [hva.1]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (weightTwist_bounds _ hu a).1)
      (Complex.normSq_nonneg _)
    exact mul_le_mul_of_nonneg_right hua.le (Real.exp_pos _).le
  have hlt : M' < q.height := by
    by_contra h
    push Not at h
    nlinarith [pow_le_pow_left₀ q.height_pos.le h 2, hlow.trans hh,
      mul_le_mul_of_nonneg_left hC (sq_nonneg q.height),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.height_pos.le h 2)
        (show 0 ≤ Real.exp (2 * D) * C * e from
          (Finset.sum_nonneg fun k _ => mul_nonneg (hw1.nonneg k) (Complex.normSq_nonneg _)).trans
            hC)]
  refine lt_of_le_of_lt ?_ hlt
  rw [hM']
  exact mul_le_mul (le_max_left _ _) (by gcongr) (by positivity) (le_max_right _ _)

variable {Q : ℝ → Parameters} {u w' : ℝ → ℂ} {K : ℝ × ℝ × ℂ → ℂ} {T : ℝ → ℂ}
  (hQ : IsEndPath Q u w') (hK : IsEndCoordinate Q u w' K T)
include hQ hK

/-- The height in the bent coordinate is invariant under the lattice of the cusp. -/
theorem endHeight_add_lattice {e : ℝ} (he : e ∈ Ioo 0 sliceBound) (z : ℂ) (n j : ℤ) :
    endHeight Q u K (1, e, z + (n * 1 + j * toComplex longitude)) =
      endHeight Q u K (1, e, z) := by
  have h1 : Function.Periodic (fun z => endHeight Q u K (1, e, z)) 1 := fun z =>
    (hK.endHeight_add hQ 1 he z).1
  have h2 : Function.Periodic (fun z => endHeight Q u K (1, e, z)) (toComplex longitude) :=
    fun z => (hK.endHeight_add hQ 1 he z).2
  rw [← add_assoc]
  exact ((h2.int_mul j) (z + n * 1)).trans ((h1.int_mul n) z)

/-- **The developed slices go to the axis as their depth tends to zero.** -/
theorem exists_lt_endHeight (M : ℝ) :
    ∃ δ > 0, ∀ e ∈ Ioo 0 sliceBound, e < δ → ∀ z, M < endHeight Q u K (1, e, z) := by
  set P := Q 1
  have hP : P.IsRiley := (hQ.isPositive 1).toIsRiley
  have hc := norm_pos_iff.2 (hQ.endScale_ne_zero 1)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun i : Fin 2 =>
    eventually_all.2 fun a : Fin 4 =>
      eventually_lt_cornerPoint_height hP i a (M / ‖endScale (u 1)‖))
  refine ⟨δ, hδ, fun e he hed z => ?_⟩
  obtain ⟨h3, hbase, hdep⟩ := slicePoint_spec he z
  obtain ⟨n, j, i, a, w₀, hw, hwa, hd, -, hx⟩ := exists_heavyCorner (p := slicePoint e z)
    (by linarith)
  rw [hdep] at hd
  set x := cornerWord groupPairing i a • develop i w₀ with hxdef
  rw [mul_smul, toGroup_cuspShift_smul] at hx
  have hxh : 2 < x.height := by
    have := congrArg UpperHalfSpace3.height hx
    rw [translationMatrix_smul_height] at this
    linarith
  have hxd : depth x = e := by rw [depth_eq_of_half_lt _ i hw hwa, hd]
  have hxs : slicePoint e x.base = x := by
    have := slicePoint_eq hxh (hxd ▸ he.2)
    rwa [hxd] at this
  have hz : z = x.base + (n * 1 + j * toComplex longitude) := by
    rw [← hbase, hx, translationMatrix_smul_base]
  have hdev : sliceImage Q 1 e x.base = cornerWord P.pairing i a • P.cellPoint i w₀ := by
    rw [sliceImage, hxs, hxdef, developing_smul_develop hP _ i hw, hP.holonomy_cornerWord]
    rfl
  have hq := hball (show dist e 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos he.1]; exact hed)
    i a w₀ hw hwa hd.symm
  rw [← hdev] at hq
  rw [hz, endHeight_add_lattice hQ hK he]
  set q := sliceImage Q 1 e x.base
  have hbend := hK.bendBase_eq 1 e he x.base
  have hexp : Complex.exp (u 1 * K (1, e, x.base)) = P.endFactor q.base := by
    have h := LatticeCusp.mul_bendBase (u 1) (K (1, e, x.base))
    rw [hbend, scaledBase, ← mul_assoc, mul_endScale, neg_div, Complex.exp_neg, ← hQ.eigen_eq]
      at h
    rw [endFactor]
    linear_combination -h
  simp only [endHeight]
  rw [lt_div_iff₀ (Real.exp_pos _), ← Complex.norm_exp, hexp]
  rcases le_or_gt M 0 with hM | hM
  · exact (mul_nonpos_of_nonpos_of_nonneg hM (norm_nonneg _)).trans_lt
      (mul_pos hc q.height_pos)
  have hb : ‖P.endFactor q.base‖ ≤ 1 + ‖P.eigen - P.eigen⁻¹‖ * ‖q.base‖ := by
    rw [endFactor]
    exact (norm_add_le _ _).trans_eq (by rw [norm_one, _root_.norm_mul])
  calc M * ‖P.endFactor q.base‖
      ≤ ‖endScale (u 1)‖ * (M / ‖endScale (u 1)‖ *
          (1 + ‖P.eigen - P.eigen⁻¹‖ * ‖q.base‖)) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hc.ne']
        exact mul_le_mul_of_nonneg_left hb hM.le
    _ < ‖endScale (u 1)‖ * q.height := mul_lt_mul_of_pos_left hq hc

omit hQ hK

/-- The points of the cusp of depth less than `e`. -/
def deepSet (e : ℝ) : Set UpperHalfSpace3 := {p ∈ cuspSet | depth p < e}

/-- The slice points of depths in a set make up the points of the cusp of these depths. -/
theorem image_slicePoint {s : Set ℝ} (hs : s ⊆ Ioo 0 sliceBound) :
    (fun x : ℝ × ℂ => slicePoint x.1 x.2) '' (s ×ˢ univ) = {p ∈ cuspSet | depth p ∈ s} := by
  ext p
  constructor
  · rintro ⟨⟨e, z⟩, ⟨he, -⟩, rfl⟩
    obtain ⟨h3, -, hd⟩ := slicePoint_spec (hs he) z
    exact ⟨⟨by linarith, hd ▸ (hs he).2⟩, by rwa [hd]⟩
  · rintro ⟨hp, hd⟩
    exact ⟨(depth p, p.base), ⟨hd, trivial⟩, slicePoint_eq hp.1 hp.2⟩

/-- The deep points of the cusp are connected. -/
theorem isPreconnected_deepSet {e : ℝ} (he : e ≤ sliceBound) : IsPreconnected (deepSet e) := by
  have hsub : Ioo 0 e ⊆ Ioo 0 sliceBound := Ioo_subset_Ioo_right he
  have h : deepSet e = {p ∈ cuspSet | depth p ∈ Ioo 0 e} := by
    ext p
    simp [deepSet, depth_pos p]
  rw [h, ← image_slicePoint hsub]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _
    (continuousOn_slicePoint.mono (prod_mono hsub subset_rfl))

/-- **The image of the deep points.** A continuous injective equivariant map of the cusp whose
height grows without bound as the depth tends to zero, and which takes the slice of depth `e`
onto a bounded graph, takes the deeper points onto the points above the graph. -/
theorem image_deepSet {F : UpperHalfSpace3 → UpperHalfSpace3} {τ : ℂ} (hτ : τ.im ≠ 0)
    {g : ℂ → ℝ} (hg : Continuous g) (hg0 : ∀ ζ, 0 < g ζ) {G : ℝ} (hgG : ∀ ζ, g ζ ≤ G) {e : ℝ}
    (he : e ∈ Ioo 0 sliceBound) (hc : ContinuousOn F cuspSet) (hi : InjOn F cuspSet)
    (hequiv : ∀ p ∈ cuspSet, ∀ n j : ℤ,
      F (toGroup (cuspShift n j) • p) = translationMatrix (n * 1 + j * τ) • F p)
    (hgrow : ∀ M, ∃ δ > 0, ∀ p ∈ cuspSet, depth p < δ → M < (F p).height)
    (hslice : F '' {p ∈ cuspSet | depth p = e} = {q | q.height = g q.base}) :
    F '' deepSet e = {q | g q.base < q.height} := by
  set S := F '' deepSet e
  set A : Set UpperHalfSpace3 := {q | g q.base < q.height} with hA
  have hAo : IsOpen A := isOpen_lt (hg.comp continuous_base) continuous_height
  have hsubset : deepSet e ⊆ cuspSet := fun p hp => hp.1
  have hdo : IsOpen (deepSet e) :=
    isOpen_cuspSet.inter (isOpen_lt continuous_depth continuous_const)
  -- invariance of domain
  have hSo : IsOpen S := by
    have hloc := isLocalHomeomorph_of_locallyInjective
      (isOpenEmbedding_toEuclidean.comp hdo.isOpenEmbedding_subtypeVal)
      isOpenEmbedding_toEuclidean
      (f := fun p : deepSet e => F p) ((hc.mono hsubset).domRestrict)
      fun p => ⟨univ, univ_mem, fun a _ b _ h => Subtype.ext (hi a.2.1 b.2.1 h)⟩
    have := hloc.isOpenMap _ isOpen_univ
    rwa [image_univ, ← image_eq_range] at this
  have hmiss : ∀ q ∈ S, q.height ≠ g q.base := by
    rintro _ ⟨p, hp, rfl⟩ h
    obtain ⟨p', ⟨hp', hd⟩, hpp⟩ := hslice.ge h
    exact hp.2.ne (hi hp' hp.1 hpp ▸ hd)
  -- a point high above the graph
  obtain ⟨δ, hδ, hδF⟩ := hgrow G
  have hnon : (S ∩ A).Nonempty := by
    obtain ⟨d, hd0, hdlt⟩ := exists_between (lt_min hδ he.1)
    obtain ⟨hdδ, hde⟩ := lt_min_iff.1 hdlt
    obtain ⟨h3, -, hdep⟩ := slicePoint_spec (e := d) ⟨hd0, hde.trans he.2⟩ 0
    have hmem : slicePoint d 0 ∈ cuspSet := ⟨by linarith, by rw [hdep]; exact hde.trans he.2⟩
    exact ⟨_, ⟨_, ⟨hmem, by rw [hdep]; exact hde⟩, rfl⟩,
      (hgG _).trans_lt (hδF _ hmem (by rw [hdep]; exact hdδ))⟩
  have hSA : S ⊆ A := by
    have hBo : IsOpen {q : UpperHalfSpace3 | q.height < g q.base} :=
      isOpen_lt continuous_height (hg.comp continuous_base)
    refine ((isPreconnected_deepSet he.2.le).image F (hc.mono hsubset)).subset_left_of_subset_union
      hAo hBo (disjoint_left.2 fun q h h' => lt_asymm (show g q.base < q.height from h) h')
      (fun q hq => (hmiss q hq).lt_or_gt.symm) hnon
  -- the image is closed in the points above the graph
  have hclosed : ∀ q ∈ A, q ∈ closure S → q ∈ S := by
    intro q hq hcl
    obtain ⟨δ, hδ, hδF⟩ := hgrow (q.height + 1)
    obtain ⟨d, hd0, hdlt⟩ := exists_between (lt_min hδ he.1)
    have hde : d < e ∧ d < δ := (lt_min_iff.1 hdlt).symm
    obtain ⟨B, hB, hcov⟩ := exists_compact_fundamental
    set C : Set UpperHalfSpace3 := (fun x : ℝ × ℂ => slicePoint x.1 x.2) '' (Icc d e ×ˢ B)
    have hIcc : Icc d e ⊆ Ioo 0 sliceBound := fun x hx => ⟨hd0.trans_le hx.1, hx.2.trans_lt he.2⟩
    have hCsub : C ⊆ {p ∈ cuspSet | depth p ∈ Icc d e} :=
      (image_mono (prod_mono subset_rfl (subset_univ B))).trans (image_slicePoint hIcc).le
    have hFC : IsCompact (F '' C) :=
      ((isCompact_Icc.prod hB).image_of_continuousOn
        (continuousOn_slicePoint.mono (prod_mono hIcc (subset_univ B)))).image_of_continuousOn
          (hc.mono fun p hp => (hCsub hp).1)
    obtain ⟨R, hR⟩ := (hFC.image continuous_base).isBounded.exists_norm_le
    set R' := R + ‖q.base‖ + 1
    set J : Set (ℤ × ℤ) := {x | ‖(x.1 : ℂ) * 1 + x.2 * τ‖ ≤ R'}
    have hJ : J.Finite := by
      obtain ⟨N, hN⟩ := exists_nat_ge (R' / |τ.im|)
      obtain ⟨N', hN'⟩ := exists_nat_ge (R' + N * |τ.re|)
      refine ((finite_Icc (-(N' : ℤ)) N').prod (finite_Icc (-(N : ℤ)) N)).subset fun x hx => ?_
      have hx' : ‖(x.1 : ℂ) * 1 + x.2 * τ‖ ≤ R' := hx
      have him := (Complex.abs_im_le_norm _).trans hx'
      have hre := (Complex.abs_re_le_norm _).trans hx'
      simp at him hre
      have hj : |(x.2 : ℝ)| ≤ N :=
        ((le_div_iff₀ (abs_pos.2 hτ)).2 him).trans hN
      have hn : |(x.1 : ℝ)| ≤ N' := by
        have h1 := abs_sub_le ((x.1 : ℝ) + x.2 * τ.re) 0 (x.2 * τ.re)
        have h2 : |(x.2 : ℝ) * τ.re| ≤ N * |τ.re| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hj (abs_nonneg _)
        simp at h1
        rw [abs_mul] at h2
        linarith
      rw [← Int.cast_abs] at hj hn
      exact ⟨abs_le.1 (by exact_mod_cast hn), abs_le.1 (by exact_mod_cast hj)⟩
    set U : Set UpperHalfSpace3 := {x | x.height < q.height + 1 ∧ dist x.base q.base < 1}
    have hU : IsOpen U := (isOpen_lt continuous_height continuous_const).inter
      (isOpen_lt (continuous_base.dist continuous_const) continuous_const)
    set W := ⋃ x ∈ J, (fun r => translationMatrix ((x.1 : ℂ) * 1 + x.2 * τ) • r) '' (F '' C)
    have hW : IsClosed W := hJ.isClosed_biUnion fun x _ =>
      (hFC.image (continuous_const_smul _)).isClosed
    have hsub : S ∩ U ⊆ W := by
      rintro _ ⟨⟨p, hp, rfl⟩, hh, hb⟩
      obtain ⟨y, hy, n, j, hpb⟩ := hcov p.base
      have hdp : depth p ∈ Icc d e :=
        ⟨not_lt.1 fun h => by linarith [hδF p hp.1 (h.trans hde.2)], hp.2.le⟩
      set r := slicePoint (depth p) y
      have hrC : r ∈ C := ⟨(depth p, y), ⟨hdp, hy⟩, rfl⟩
      have hpr : toGroup (cuspShift n j) • r = p := by
        rw [toGroup_cuspShift_smul, ← slicePoint_add ⟨depth_pos p, hp.1.2⟩, ← hpb,
          slicePoint_eq hp.1.1 hp.1.2]
      have hFp := hequiv r (hCsub hrC).1 n j
      rw [hpr] at hFp
      refine mem_biUnion (x := (n, j)) ?_ ⟨F r, mem_image_of_mem F hrC, hFp.symm⟩
      show ‖(n : ℂ) * 1 + j * τ‖ ≤ R'
      have h1 := hR _ (mem_image_of_mem _ (mem_image_of_mem F hrC))
      rw [show (n : ℂ) * 1 + j * τ = ((F p).base - q.base) + (q.base - (F r).base) by
        rw [hFp, translationMatrix_smul_base]; ring]
      refine (norm_add_le _ _).trans ?_
      rw [dist_eq_norm] at hb
      linarith [norm_sub_le q.base (F r).base]
    have hqU : q ∈ U := ⟨by linarith, by simp⟩
    have hqW : q ∈ W := hW.closure_subset_iff.2 ((inter_comm U S).trans_subset hsub)
      (hU.inter_closure ⟨hqU, hcl⟩)
    obtain ⟨x, -, _, ⟨r, hr, rfl⟩, hrq⟩ := mem_iUnion₂.1 hqW
    obtain ⟨hrc, hrd⟩ := hCsub hr
    have hFr := hequiv r hrc x.1 x.2
    simp only at hrq
    rw [hrq] at hFr
    have hmem : toGroup (cuspShift x.1 x.2) • r ∈ cuspSet :=
      ⟨by rw [toGroup_cuspShift_smul, translationMatrix_smul_height]; exact hrc.1,
        by rw [depth_smul]; exact hrc.2⟩
    rcases hrd.2.eq_or_lt with h | h
    · exact absurd (hslice.le ⟨_, ⟨hmem, by rw [depth_smul, h]⟩, hFr⟩) hq.ne'
    · exact ⟨_, ⟨hmem, by rw [depth_smul]; exact h⟩, hFr⟩
  refine Subset.antisymm hSA ?_
  have hpre : IsPreconnected A := by
    have hA' : A = (fun x : ℂ × ℝ => (⟨x.1, g x.1 + max x.2 0,
        add_pos_of_pos_of_nonneg (hg0 x.1) (le_max_right _ _)⟩ : UpperHalfSpace3)) ''
          (univ ×ˢ Ioi 0) := by
      ext q
      constructor
      · intro hq
        have hq' : g q.base < q.height := hq
        exact ⟨(q.base, q.height - g q.base), ⟨trivial, sub_pos.2 hq'⟩,
          UpperHalfSpace3.ext rfl (by simp [max_eq_left (sub_nonneg.2 hq'.le)])⟩
      · rintro ⟨x, ⟨-, hx⟩, rfl⟩
        show g x.1 < g x.1 + max x.2 0
        linarith [le_max_left x.2 0, show (0 : ℝ) < x.2 from hx]
    rw [hA']
    exact (isPreconnected_univ.prod isPreconnected_Ioi).image _
      (continuous_mk continuous_fst (by fun_prop) _).continuousOn
  refine hpre.subset_left_of_subset_union hSo isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun q hq => ?_) ?_
  · by_cases h : q ∈ closure S
    exacts [.inl (hclosed q hq h), .inr h]
  · rwa [inter_comm]

end WRT.FigureEightAsymptotics

end
