import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.SelfLinking
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The integral along a graph outside a closed set

The integral of a field of covectors along the strands of a graph outside a closed set, weighted
by the degrees of the colours, depends only on the decorated points of the graph there.

## Main statements

* `Canon.Skein.RibbonLinking.outerFlux_eq`.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLinking

open ChainLinking RibbonTangle GaussIntegral

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The integral of covectors along the strands outside a set, weighted by degree. -/
def outerFlux (T : Tangle κ Coupon) (deg : κ → ℤ) (B : Set V) (F : V → V →L[ℝ] ℝ) : ℝ :=
  ∑ e : T.Strand, (deg (T.strandColour e) : ℝ) *
    ∫ t in Icc (0 : ℝ) 1 ∩ T.curve e ⁻¹' Bᶜ, F (T.curve e t) (speed T e t)

/-- The points of the strands. -/
def strandPoints (T : Tangle κ Coupon) : Set V := ⋃ e, T.curve e '' Icc (0 : ℝ) 1

variable {T S : Tangle κ Coupon} {B : Set V}

/-- The interval of one period lies among the parameters of a strand. -/
lemma Icc_subset_domain (T : Tangle κ Coupon) (e : T.Strand) : Icc (0 : ℝ) 1 ⊆ T.domain e := by
  rcases e with i | i
  exacts [subset_univ _, subset_rfl]

/-- A point inside the interval is no other point of the interval on the same strands. -/
lemma eq_of_curve_eq {e e' : T.Strand} {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : T.curve e t = T.curve e' t') : e = e' ∧ t = t' := by
  obtain ⟨he, hk⟩ := sameParam_of_curve_eq T (a := (e, t)) (b := (e', t'))
    (Icc_subset_domain T e (Ioo_subset_Icc_self ht)) (Icc_subset_domain T e' ht') h
  refine ⟨he, hk.elim id ?_⟩
  rintro ⟨i, -, k, hk⟩
  dsimp only at hk ⊢
  have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.2, ht'.1]
  have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1, ht'.2]
  rw [Int.cast_lt] at h1 h2
  obtain rfl : k = 0 := by omega
  simpa using hk.symm

/-- The curves of a graph are continuous on the interval. -/
lemma continuousOn_curve_Icc (T : Tangle κ Coupon) (e : T.Strand) :
    ContinuousOn (T.curve e) (Icc 0 1) :=
  (contDiffOn_curve T e).continuousOn.mono (Icc_subset_domain T e)

/-- The parameters inside the interval at which a strand of `T` runs off `B` on a strand of `S`. -/
def commonTimes (T S : Tangle κ Coupon) (B : Set V) (e : T.Strand) (e' : S.Strand) : Set ℝ :=
  Ioo (0 : ℝ) 1 ∩ T.curve e ⁻¹' Bᶜ ∩ T.curve e ⁻¹' (S.curve e' '' Ioo (0 : ℝ) 1)

/-- These parameters form a measurable set. -/
lemma measurableSet_commonTimes (hB : IsClosed B) (e : T.Strand) (e' : S.Strand) :
    MeasurableSet (commonTimes T S B e e') := by
  have hc := continuousOn_curve_Icc T e
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ T.curve e ⁻¹' Bᶜ) :=
    (hc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo hB.isOpen_compl
  have hcl : ∀ C : Set V, IsClosed C → MeasurableSet (Icc (0 : ℝ) 1 ∩ T.curve e ⁻¹' C) :=
    fun C hC => (hc.preimage_isClosed_of_isClosed isClosed_Icc hC).measurableSet
  have key : commonTimes T S B e e' = (Ioo (0 : ℝ) 1 ∩ T.curve e ⁻¹' Bᶜ) ∩
      ((Icc (0 : ℝ) 1 ∩ T.curve e ⁻¹' (S.curve e' '' Icc (0 : ℝ) 1)) \
        (Icc (0 : ℝ) 1 ∩ T.curve e ⁻¹' {S.curve e' 0, S.curve e' 1})) := by
    ext t
    constructor
    · rintro ⟨h, x, hx, e1⟩
      refine ⟨h, ⟨Ioo_subset_Icc_self h.1, x, Ioo_subset_Icc_self hx, e1⟩, fun h2 => ?_⟩
      rcases h2.2 with h2 | h2
      · exact hx.1.ne' (eq_of_curve_eq hx (left_mem_Icc.2 zero_le_one) (e1.trans h2)).2
      · exact hx.2.ne (eq_of_curve_eq hx (right_mem_Icc.2 zero_le_one) (e1.trans h2)).2
    · rintro ⟨h, ⟨ht, x, hx, e1⟩, h2⟩
      exact ⟨h, x, ⟨hx.1.lt_of_ne fun h0 => h2 ⟨ht, .inl (by rw [h0]; exact e1.symm)⟩,
        hx.2.lt_of_ne fun h1 => h2 ⟨ht, .inr (by rw [← h1]; exact e1.symm)⟩⟩, e1⟩
  rw [key]
  exact hopen.measurableSet.inter ((hcl _ (isCompact_Icc.image_of_continuousOn
    (continuousOn_curve_Icc S e')).isClosed).diff (hcl _ (Set.toFinite _).isClosed))

/-- Where the decorated points agree, strands through one point have one colour and their
velocities are positive multiples. -/
lemma exists_speed_smul (h : ∀ d : RibbonPoint κ (𝓡 3) V, d.framed.proj ∉ B →
      (d ∈ (RibbonPicture.ofGraph T).ribbons ↔ d ∈ (RibbonPicture.ofGraph S).ribbons))
    {e : T.Strand} {e' : S.Strand} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (he : T.curve e t = S.curve e' t') (hB : T.curve e t ∉ B) :
    T.strandColour e = S.strandColour e' ∧
      ∃ r : ℝ, 0 < r ∧ speed T e t = r • speed S e' t' := by
  obtain ⟨f, s, hs, r, hr, hd⟩ := (h (T.band e t,
    ⟨T.curve e t, (1 : ℝ) • T.velocity e t⟩, T.strandColour e) hB).1
      ⟨e, t, Icc_subset_domain T e ht, 1, one_pos, rfl⟩
  have hc : S.curve f s = T.curve e t :=
    (congrArg (fun d : RibbonPoint κ (𝓡 3) V => d.framed.proj) hd).symm
  have hv : speed T e t = r • speed S f s := by
    have := congrArg (fun d : RibbonPoint κ (𝓡 3) V => (d.direction.2 : V)) hd
    simpa [speed] using this
  obtain ⟨hf, hk⟩ := sameParam_of_curve_eq S (a := (f, s)) (b := (e', t')) hs
    (Icc_subset_domain S e' ht') (hc.trans he)
  obtain rfl : f = e' := hf
  refine ⟨congrArg (fun d : RibbonPoint κ (𝓡 3) V => d.colour) hd, r, hr, hv.trans ?_⟩
  rcases hk with hk | ⟨i, hi, k, hk⟩
  · exact congrArg (fun x => r • speed S f x) hk
  · dsimp only at hi hk
    subst hi
    have hp := (periodic_speed S i).int_mul k s
    rw [mul_one, ← hk] at hp
    rw [hp]

/-- The integral along a strand of `T` where it runs off `B` on a strand of `S` is that along the
strand of `S` where it runs on the one of `T`. -/
lemma setIntegral_commonTimes (hB : IsClosed B) (h : ∀ d : RibbonPoint κ (𝓡 3) V,
      d.framed.proj ∉ B →
      (d ∈ (RibbonPicture.ofGraph T).ribbons ↔ d ∈ (RibbonPicture.ofGraph S).ribbons))
    (F : V → V →L[ℝ] ℝ) (e : T.Strand) (e' : S.Strand) :
    ∫ t in commonTimes T S B e e', F (T.curve e t) (speed T e t) =
      ∫ t in commonTimes S T B e' e, F (S.curve e' t) (speed S e' t) := by
  set s := commonTimes T S B e e'
  set u : ℝ → ℝ := fun t => Function.invFunOn (S.curve e') (Ioo (0 : ℝ) 1) (T.curve e t)
  have hu : ∀ t ∈ s, u t ∈ Ioo (0 : ℝ) 1 ∧ S.curve e' (u t) = T.curve e t := fun t ht =>
    Function.invFunOn_pos ht.2
  choose! r hr0 hr using fun t (ht : t ∈ s) => (exists_speed_smul h
    (Ioo_subset_Icc_self ht.1.1) (Ioo_subset_Icc_self (hu t ht).1) (hu t ht).2.symm ht.1.2).2
  have hcont : ∀ t ∈ s, ContinuousWithinAt u s t := by
    intro t ht
    rw [ContinuousWithinAt, tendsto_nhds]
    intro U hU hut
    have hK : IsClosed (S.curve e' '' (Icc (0 : ℝ) 1 \ U)) :=
      ((isCompact_Icc.diff hU).image_of_continuousOn
        ((continuousOn_curve_Icc S e').mono sdiff_subset)).isClosed
    have hn : T.curve e t ∉ S.curve e' '' (Icc (0 : ℝ) 1 \ U) := by
      rintro ⟨p, hp, hpe⟩
      exact hp.2 ((eq_of_curve_eq (hu t ht).1 hp.1 ((hu t ht).2.trans hpe.symm)).2 ▸ hut)
    have hev := ((continuousOn_curve_Icc T e).mono
      (fun y (hy : y ∈ s) => Ioo_subset_Icc_self hy.1.1) t ht).eventually
      (hK.isOpen_compl.mem_nhds hn)
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hys
    by_contra hyU
    exact hy ⟨u y, ⟨Ioo_subset_Icc_self (hu y hys).1, hyU⟩, (hu y hys).2⟩
  have hderiv : ∀ t ∈ s, HasDerivWithinAt u (r t) s t := by
    intro t ht
    obtain ⟨j, hj⟩ : ∃ j, speed S e' (u t) j ≠ 0 := by
      by_contra hall
      push Not at hall
      refine ((independent S e'
        (Icc_subset_domain S e' (Ioo_subset_Icc_self (hu t ht).1))).ne_zero 0) ?_
      ext j
      simpa using hall j
    have hnhds : S.domain e' ∈ 𝓝 (u t) := mem_of_superset (Icc_mem_nhds (hu t ht).1.1
      (hu t ht).1.2) (Icc_subset_domain S e')
    have hstrict : HasStrictDerivAt (fun x => S.curve e' x j) (speed S e' (u t) j) (u t) := by
      have hC : ContDiffAt ℝ ∞ (fun x => S.curve e' x j) (u t) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp _
          ((contDiffOn_curve S e').contDiffAt hnhds)
      exact hC.hasStrictDerivAt' ((hasDerivWithinAt_coord S e' j
        (mem_of_mem_nhds hnhds)).hasDerivAt hnhds) (by simp)
    have hg : HasDerivWithinAt (fun y => T.curve e y j) (r t * speed S e' (u t) j) s t := by
      have := (hasDerivWithinAt_coord T e j
        (Icc_subset_domain T e (Ioo_subset_Icc_self ht.1.1))).mono
        fun y (hy : y ∈ s) => Icc_subset_domain T e (Ioo_subset_Icc_self hy.1.1)
      rwa [hr t ht] at this
    set L := hstrict.localInverse (fun x => S.curve e' x j) (speed S e' (u t) j) (u t) hj
    have hev : ∀ᶠ y in 𝓝[s] t, L (T.curve e y j) = u y := by
      filter_upwards [(hcont t ht).eventually
        (hstrict.hasStrictFDerivAt_equiv hj).eventually_left_inverse, self_mem_nhdsWithin]
        with y hy hys
      rw [← (hu y hys).2]
      exact hy
    have hL : HasDerivAt L (speed S e' (u t) j)⁻¹ (T.curve e t j) := by
      have := (hstrict.to_localInverse (hf' := hj)).hasDerivAt
      rwa [(hu t ht).2] at this
    exact ((hL.comp_hasDerivWithinAt t hg).congr_of_eventuallyEq
      (hev.mono fun y hy => hy.symm) (hev.self_of_nhdsWithin ht).symm).congr_deriv
      (by field_simp)
  have hinj : InjOn u s := fun x hx y hy hxy => by
    have := (hu x hx).2.symm.trans ((congrArg (S.curve e') hxy).trans (hu y hy).2)
    exact (eq_of_curve_eq hx.1.1 (Ioo_subset_Icc_self hy.1.1) this).2
  have himage : u '' s = commonTimes S T B e' e := by
    ext t'
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨(hu t ht).1, ?_⟩, t, ht.1.1, (hu t ht).2.symm⟩
      show S.curve e' (u t) ∈ Bᶜ
      rw [(hu t ht).2]
      exact ht.1.2
    · rintro ⟨⟨ht', hB'⟩, t, ht, hte⟩
      have hts : t ∈ s := ⟨⟨ht, by show T.curve e t ∈ Bᶜ; rw [hte]; exact hB'⟩, t', ht', hte.symm⟩
      exact ⟨t, hts, (eq_of_curve_eq (hu t hts).1 (Ioo_subset_Icc_self ht')
        ((hu t hts).2.trans hte)).2⟩
  rw [← himage, integral_image_eq_integral_abs_deriv_smul (measurableSet_commonTimes hB e e')
    hderiv hinj]
  refine setIntegral_congr_fun (measurableSet_commonTimes hB e e') fun t ht => ?_
  simp only [smul_eq_mul, (hu t ht).2, hr t ht, map_smul, abs_of_pos (hr0 t ht)]

/-- Outside `B` the interval of a strand of `T` is cut by the strands of `S`, up to finitely many
parameters. -/
lemma setIntegral_split (hB : IsClosed B) (h : ∀ d : RibbonPoint κ (𝓡 3) V, d.framed.proj ∉ B →
      (d ∈ (RibbonPicture.ofGraph T).ribbons ↔ d ∈ (RibbonPicture.ofGraph S).ribbons))
    {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F (strandPoints T)) (e : T.Strand) :
    ∫ t in Icc (0 : ℝ) 1 ∩ T.curve e ⁻¹' Bᶜ, F (T.curve e t) (speed T e t) =
      ∑ e' : S.Strand, ∫ t in commonTimes T S B e e', F (T.curve e t) (speed T e t) := by
  set X := Icc (0 : ℝ) 1 ∩ T.curve e ⁻¹' Bᶜ
  have hsub : (⋃ e', commonTimes T S B e e') ⊆ X :=
    iUnion_subset fun e' t ht => ⟨Ioo_subset_Icc_self ht.1.1, ht.1.2⟩
  set Ends : Set V := range fun p : S.Strand × Fin 2 => S.curve p.1 ((p.2 : ℕ) : ℝ)
  have hfin : (X \ ⋃ e', commonTimes T S B e e').Finite := by
    refine Finite.subset (((Set.toFinite ({0, 1} : Set ℝ)).union
      (Finite.of_finite_image (f := T.curve e) (s := Ioo (0 : ℝ) 1 ∩ T.curve e ⁻¹' Ends) ?_ ?_)))
      ?_
    · exact (Set.finite_range _).subset (image_subset_iff.2 inter_subset_right)
    · exact fun x hx y hy hxy => (eq_of_curve_eq hx.1 (Ioo_subset_Icc_self hy.1) hxy).2
    rintro t ⟨⟨⟨h0, h1⟩, hBt⟩, hn⟩
    rcases h0.eq_or_lt with h0 | h0
    · exact .inl (.inl h0.symm)
    rcases h1.eq_or_lt with h1 | h1
    · exact .inl (.inr h1)
    obtain ⟨f, x, hx, r, -, hd⟩ := (h (T.band e t,
      ⟨T.curve e t, (1 : ℝ) • T.velocity e t⟩, T.strandColour e) hBt).1
        ⟨e, t, Icc_subset_domain T e ⟨h0.le, h1.le⟩, 1, one_pos, rfl⟩
    have hc : S.curve f x = T.curve e t :=
      (congrArg (fun d : RibbonPoint κ (𝓡 3) V => d.framed.proj) hd).symm
    obtain ⟨y, hy, hye⟩ : ∃ y ∈ Icc (0 : ℝ) 1, S.curve f y = T.curve e t := by
      rcases f with i | i
      · refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
        have hp := (periodic_curve S i).int_mul ⌊x⌋ (Int.fract x)
        rw [mul_one, Int.fract_add_floor] at hp
        exact hp.symm.trans hc
      · exact ⟨x, hx, hc⟩
    rcases hy.1.eq_or_lt with hy0 | hy0
    · exact .inr ⟨⟨h0, h1⟩, (f, 0), by subst hy0; simpa using hye⟩
    rcases hy.2.eq_or_lt with hy1 | hy1
    · exact .inr ⟨⟨h0, h1⟩, (f, 1), by subst hy1; simpa using hye⟩
    exact (hn (mem_iUnion.2 ⟨f, ⟨⟨h0, h1⟩, hBt⟩, y, ⟨hy0, hy1⟩, hye⟩)).elim
  have hae : X =ᵐ[volume] ⋃ e', commonTimes T S B e e' :=
    (ae_eq_set.2 ⟨hfin.measure_zero _, by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩)
  rw [setIntegral_congr_set hae]
  refine integral_iUnion_fintype (fun e' => measurableSet_commonTimes hB e e') ?_ fun e' => ?_
  · intro f g hfg
    refine Set.disjoint_left.2 ?_
    rintro t ⟨-, x, hx, hxe⟩ ⟨-, y, hy, hye⟩
    exact hfg (eq_of_curve_eq hx (Ioo_subset_Icc_self hy) (hxe.trans hye.symm)).1
  · have hc : ContinuousOn (fun t => F (T.curve e t) (speed T e t)) (Icc 0 1) :=
      (hF.comp (continuousOn_curve_Icc T e)
        fun t ht => mem_iUnion.2 ⟨e, t, ht, rfl⟩).clm_apply
        ((continuousOn_speed T e).mono (Icc_subset_domain T e))
    exact hc.integrableOn_Icc.mono_set fun t ht => Ioo_subset_Icc_self ht.1.1

/-- Graphs with the same decorated points outside a closed set have one integral there. -/
theorem outerFlux_eq {T S : Tangle κ Coupon} (deg : κ → ℤ) {B : Set V} (hB : IsClosed B)
    (h : ∀ d : RibbonPoint κ (𝓡 3) V, d.framed.proj ∉ B →
      (d ∈ (RibbonPicture.ofGraph T).ribbons ↔ d ∈ (RibbonPicture.ofGraph S).ribbons))
    {F : V → V →L[ℝ] ℝ} (hF : ContinuousOn F (strandPoints T ∪ strandPoints S)) :
    outerFlux T deg B F = outerFlux S deg B F := by
  rw [outerFlux, outerFlux]
  simp only [setIntegral_split hB h (hF.mono subset_union_left),
    setIntegral_split hB (fun d hd => (h d hd).symm) (hF.mono subset_union_right), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => ?_
  rw [setIntegral_commonTimes hB h F e e']
  rcases (commonTimes S T B e' e).eq_empty_or_nonempty with h0 | ⟨t', ⟨ht', hBt'⟩, t, ht, hte⟩
  · simp [h0]
  · rw [(exists_speed_smul h (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') hte
      (by rw [hte]; exact hBt')).1]

end Canon.Skein.RibbonLinking
