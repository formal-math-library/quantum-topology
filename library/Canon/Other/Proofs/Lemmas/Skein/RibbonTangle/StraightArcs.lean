import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonLinking.Placement
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PictureCores
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# Straight rows of a graph are arcs

Where a closed graph shows a straight row, its framing is a smooth field along the segments, as
the height is a parameter of the strands there. So the row is a picture of arcs, and its cores
are the segments with their directions.

## Main results

* `Canon.Skein.IsStraightRow.isOfArcs`, `Canon.Skein.IsStraightRow.isOfArcs_of_framing`
* `Canon.Skein.IsStraightRow.cores_eq`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The sign of the vertical direction of an end. -/
def rowSign (e : TangleEnd κ) : ℝ := bif e.2 then 1 else -1

lemma abs_rowSign (e : TangleEnd κ) : |rowSign e| = 1 := by
  rcases e with ⟨_, _ | _⟩ <;> simp [rowSign]

lemma rowSign_mul_self (e : TangleEnd κ) : rowSign e * rowSign e = 1 := by
  rcases e with ⟨_, _ | _⟩ <;> simp [rowSign]

namespace IsStraightRow

/-- A part of a straight row is a straight row. -/
lemma mono {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)} {x : Fin s.length → ℝ}
    {a b a' b' : ℝ} (h : IsStraightRow P s x a b) (ha : a ≤ a') (hb : b' ≤ b) :
    IsStraightRow P s x a' b' where
  strictMono := h.strictMono
  abs_lt := h.abs_lt
  coupons := eq_empty_of_forall_notMem fun _ ⟨hc, p, hp⟩ =>
    h.coupons.subset ⟨hc, p, columnBox_subset ha hb hp⟩
  covered j v hv := h.covered j v ⟨ha.trans hv.1, hv.2.trans hb⟩
  straight d hd hm := h.straight d hd (columnBox_subset ha hb hm)

/-- A straight row whose decorated points carry along each segment a smooth framing field is a
picture of arcs. -/
theorem isOfArcs_of_framing {P : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {a b : ℝ} (h : IsStraightRow P s x a b) (hab : a < b)
    {F : Fin s.length → ℝ → TangentBundle (𝓡 3) E3}
    (hs : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (F j) (Icc a b))
    (hp : ∀ j, ∀ y ∈ Icc a b, (F j y).proj = !₂[x j, y, 0])
    (hmem' : ∀ d, d ∈ (P.restrict (columnBox a b)).ribbons ↔
      ∃ j, ∃ y ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ d = (F j y,
        ⟨!₂[x j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩, (s.get j).1)) :
    (P.restrict (columnBox a b)).IsOfArcs := by
  set lin : Fin s.length → ℝ → ℝ := fun j t =>
    (a + b) / 2 + rowSign (s.get j) * ((b - a) / 2) * (2 * t - 1) with hlin
  have hmem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, lin j t ∈ Icc a b := fun j t ht => by
    rcases hb : (s.get j).2 <;> simp only [lin, rowSign, hb, cond_true, cond_false] <;>
      constructor <;> nlinarith [ht.1, ht.2]
  have hinv : ∀ j, ∀ y ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, lin j t = y := fun j y hy => by
    refine ⟨(rowSign (s.get j) * (2 * y - a - b) / (b - a) + 1) / 2, ?_, ?_⟩
    · have hbd : |rowSign (s.get j) * (2 * y - a - b) / (b - a)| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos (sub_pos.2 hab), div_le_one (sub_pos.2 hab),
          abs_rowSign,
          one_mul, abs_le]
        constructor <;> linarith [hy.1, hy.2]
      constructor <;> linarith [(abs_le.1 hbd).1, (abs_le.1 hbd).2]
    · have := (sub_pos.2 hab).ne'
      simp only [lin]
      field_simp
      linear_combination (2 * y - a - b) * rowSign_mul_self (s.get j)
  refine RibbonPicture.isOfArcs_of_finite (b := fun j => F j ∘ lin j)
    (x := fun j => (s.get j).1) (fun j => ?_) (fun i j t ht t' ht' e => ?_) ?_
  · exact (hs j).comp (by
      have : ContDiff ℝ ∞ (lin j) := by simp only [hlin]; fun_prop
      exact this.contMDiff.contMDiffOn) (hmem j)
  · rw [Function.comp_apply, Function.comp_apply, hp i _ (hmem i t ht),
      hp j _ (hmem j t' ht')] at e
    have e0 : x i = x j := by simpa using congrArg (fun z : E3 => z 0) e
    have e1 : lin i t = lin j t' := by simpa using congrArg (fun z : E3 => z 1) e
    obtain rfl := h.strictMono.injective e0
    exact congrArg (F i) e1
  · have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => ((F j ∘ lin j) u).proj) (Icc 0 1) t (1 : ℝ) : E3) =
          (b - a) • !₂[0, rowSign (s.get j), 0] := fun j t ht => by
      have hl : HasDerivAt (lin j) (rowSign (s.get j) * (b - a)) t :=
        ((((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1).const_mul
          (rowSign (s.get j) * ((b - a) / 2)) |>.const_add ((a + b) / 2)).congr_deriv (by ring)
      have he : (fun u => (!₂[x j, lin j u, 0] : E3)) =
          fun u => !₂[x j, 0, 0] + lin j u • !₂[0, 1, 0] := funext fun u => by
        ext k; fin_cases k <;> simp
      have hd : HasDerivWithinAt (fun u => (!₂[x j, lin j u, 0] : E3))
          ((b - a) • !₂[0, rowSign (s.get j), 0] : E3) (Icc 0 1) t := by
        rw [he]
        refine (hl.smul_const _).hasDerivWithinAt.const_add _ |>.congr_deriv ?_
        ext k; fin_cases k <;> simp
        ring
      rw [mfderivWithin_eq_fderivWithin]
      refine (DFunLike.congr_fun (fderivWithin_congr (fun u hu => hp j _ (hmem j u hu))
        (hp j _ (hmem j t ht))) (1 : ℝ)).trans ?_
      rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact one_smul ℝ _
    ext d
    rw [hmem' d, mem_iUnion]
    refine exists_congr fun j => ⟨?_, ?_⟩
    · rintro ⟨y, hy, r, hr, rfl⟩
      obtain ⟨t, ht, rfl⟩ := hinv j y hy
      refine ⟨t, ht, r / (b - a), div_pos hr (sub_pos.2 hab),
        Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext (hp j _ hy).symm (heq_of_eq ?_)) rfl)⟩
      dsimp only [tangentMapWithin]
      erw [hvel j t ht, smul_smul, div_mul_cancel₀ _ (sub_pos.2 hab).ne']
      rfl
    · rintro ⟨t, ht, r, hr, rfl⟩
      refine ⟨lin j t, hmem j t ht, r * (b - a), mul_pos hr (sub_pos.2 hab),
        Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext (hp j _ (hmem j t ht)) (heq_of_eq ?_)) rfl)⟩
      dsimp only [tangentMapWithin]
      erw [hvel j t ht, smul_smul]
      rfl

variable {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) E3} {s : List (TangleEnd κ)}
  {x : Fin s.length → ℝ} {a b : ℝ}
  (h : IsStraightRow (RibbonPicture.ofGraph T.1) s x a b)

include h

/-- A point of the graph on a segment of the row lies inside its strand, runs there along the
segment, and its colour is that of the segment. -/
lemma strand_of_mem {j : Fin s.length} {y : ℝ} (hy : y ∈ Icc a b) {e : T.1.Strand} {u : ℝ}
    (hu : u ∈ T.1.domain e) (he : T.1.curve e u = !₂[x j, y, 0]) :
    u ∈ interior (T.1.domain e) ∧ T.1.strandColour e = (s.get j).1 ∧
      0 < rowSign (s.get j) * T.1.velocity e u 1 ∧ T.1.velocity e u 0 = 0 ∧
      T.1.velocity e u 2 = 0 := by
  have hcol := h.mem_columnBox j hy
  have hint : u ∈ interior (T.1.domain e) := by
    rcases e with i | i
    · show u ∈ interior univ
      simp
    · change u ∈ Icc (0 : ℝ) 1 at hu
      show u ∈ interior (Icc (0 : ℝ) 1)
      rw [interior_Icc]
      by_contra hn
      obtain ⟨k, rfl⟩ : ∃ k : Fin 2, ((k : ℕ) : ℝ) = u := by
        rcases hu.1.eq_or_lt with h' | h'
        · exact ⟨0, by simpa using h'⟩
        · exact ⟨1, by simpa using
            (hu.2.eq_or_lt.resolve_right fun h'' => hn ⟨h', h''⟩).symm⟩
      rcases hk : T.1.endpoint (i, k) with ⟨c, p⟩ | m
      · have hp : T.1.coupon c ((T.1.label c).portPoint p) = !₂[x j, y, 0] :=
          ((T.1.attached i k c p hk).2.2.1).symm.trans he
        exact (h.coupons.subset ⟨⟨c, rfl⟩, ⟨_, RibbonLinking.portPoint_mem _ p⟩,
          (congrArg (· ∈ columnBox a b) hp).mpr hcol⟩).elim
      · exact (Fin.cast T.2 m).elim0
  obtain ⟨i, h0, -, -, hend, hd0, hd2⟩ := h.straight
    (T.1.band e u, ⟨T.1.curve e u, (1 : ℝ) • T.1.velocity e u⟩, T.1.strandColour e)
    ⟨e, u, hu, 1, one_pos, rfl⟩ (he ▸ hcol :)
  obtain rfl : i = j := h.strictMono.injective (h0.symm.trans (by
    show T.1.curve e u 0 = _
    simp [he]))
  obtain ⟨hc, hsgn⟩ := hend
  refine ⟨hint, hc, ?_, by simpa [coord] using hd0, by simpa [coord] using hd2⟩
  revert hsgn
  generalize s.get i = k
  rcases k with ⟨_, _ | _⟩ <;> simp [coord, rowSign]

/-- Along each segment the framing is given by a smooth field of the height. -/
theorem exists_band (j : Fin s.length) :
    ∃ F : ℝ → TangentBundle (𝓡 3) E3, ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ F (Icc a b) ∧
      (∀ y ∈ Icc a b, (F y).proj = !₂[x j, y, 0]) ∧
      ∀ e, ∀ u ∈ T.1.domain e, ∀ y ∈ Icc a b, T.1.curve e u = !₂[x j, y, 0] →
        T.1.band e u = F y := by
  have hex : ∀ y ∈ Icc a b, ∃ e : T.1.Strand, ∃ u ∈ T.1.domain e,
      T.1.curve e u = !₂[x j, y, 0] := fun y hy => by
    obtain ⟨d, ⟨e, u, hu, r, -, rfl⟩, hd⟩ := h.covered j y hy
    exact ⟨e, u, hu, hd⟩
  classical
  choose e₀ u₀ hu₀ he₀ using hex
  have huniq : ∀ e, ∀ u ∈ T.1.domain e, ∀ e', ∀ u' ∈ T.1.domain e',
      T.1.curve e u = T.1.curve e' u' → T.1.band e u = T.1.band e' u' := by
    intro e u hu e' u' hu' hp
    obtain ⟨n, β, c, -, hβ, hr⟩ := RibbonPicture.isOfArcs_ofGraph T.1
    have key : ∀ e, ∀ u ∈ T.1.domain e, ∃ i, ∃ v ∈ Icc (0 : ℝ) 1, T.1.band e u = β i v :=
      fun e u hu => by
        obtain ⟨i, v, hv, q, -, hq⟩ := mem_iUnion.1 (hr.subset
          (show ((T.1.band e u, ⟨T.1.curve e u, (1 : ℝ) • T.1.velocity e u⟩,
            T.1.strandColour e) : RibbonPoint κ (𝓡 3) E3) ∈ _ from
              ⟨e, u, hu, 1, one_pos, rfl⟩))
        exact ⟨i, v, hv, congrArg (fun d : RibbonPoint κ (𝓡 3) E3 => d.framed) hq⟩
    obtain ⟨i, v, hv, h1⟩ := key e u hu
    obtain ⟨i', v', hv', h2⟩ := key e' u' hu'
    rw [h1, h2]
    exact hβ i i' v hv v' hv' (by rw [← h1, ← h2]; exact hp)
  refine ⟨fun y => if hy : y ∈ Icc a b then T.1.band (e₀ y hy) (u₀ y hy) else ⟨0, 0⟩, ?_,
    fun y hy => ?_, fun e u hu y hy hp => ?_⟩
  rotate_left
  · simp only [dif_pos hy]
    exact he₀ y hy
  · simp only [dif_pos hy]
    exact huniq e u hu _ _ (hu₀ y hy) (hp.trans (he₀ y hy).symm)
  intro y hy
  set e := e₀ y hy
  set u := u₀ y hy
  obtain ⟨hint, -, hv, -, -⟩ := h.strand_of_mem hy (hu₀ y hy) (he₀ y hy)
  have hD : T.1.domain e ∈ 𝓝 u := mem_interior_iff_mem_nhds.1 hint
  have hband : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ (T.1.band e) u :=
    (T.1.contMDiffOn_band e).contMDiffAt hD
  have hcur : ContDiffAt ℝ ∞ (T.1.curve e) u :=
    contMDiffAt_iff_contDiffAt.1 (((Bundle.contMDiff_proj (IB := 𝓡 3)
      (TangentSpace (𝓡 3) : E3 → Type _)) _).comp u hband)
  set p : E3 →L[ℝ] ℝ := EuclideanSpace.proj 1
  set f : ℝ → ℝ := fun t => T.1.curve e t 1
  have hf : ContDiffAt ℝ ∞ f u := p.contDiff.contDiffAt.comp u hcur
  set v := T.1.velocity e u 1
  have hv0 : v ≠ 0 := fun h0 => by simp [v] at hv; simp [v] at h0; simp [h0] at hv
  have hvel : HasDerivAt f v u := by
    have hc := (hcur.differentiableAt (by simp)).hasDerivAt
    have e1 : (T.1.velocity e u : E3) = deriv (T.1.curve e) u := by
      show (mfderivWithin 𝓘(ℝ) (𝓡 3) (T.1.curve e) (T.1.domain e) u (1 : ℝ) : E3) = _
      rw [mfderivWithin_of_mem_nhds hD, mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := T.1.curve e) (x := u)
    rw [← e1] at hc
    exact p.hasFDerivAt.comp_hasDerivAt u hc
  have hfe : HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 v hv0) :
      ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) u := by
    refine hvel.hasFDerivAt.congr_fderiv ?_
    ext; simp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hfe hn
  have hfy : f u = y := by simp [f, e, u, he₀ y hy]
  have hg : ContDiffAt ℝ ∞ g y := hfy ▸ hf.to_localInverse hfe hn
  have hgy : g y = u := hfy ▸ hf.localInverse_apply_image hfe hn
  have hgr : ∀ᶠ w in 𝓝 y, f (g w) = w :=
    hfy ▸ (hf.hasStrictFDerivAt' hfe hn).eventually_right_inverse
  refine ContMDiffWithinAt.congr_of_eventuallyEq_of_mem ((hgy.symm ▸ hband).comp y
    (contMDiffAt_iff_contDiffAt.2 hg)).contMDiffWithinAt ?_ hy
  -- near the height the graph runs along the segment
  have hgt : Tendsto g (𝓝 y) (𝓝 u) := by simpa only [hgy] using hg.continuousAt.tendsto
  have hct : Tendsto (fun w => T.1.curve e (g w)) (𝓝 y) (𝓝 !₂[x j, y, 0]) :=
    (he₀ y hy) ▸ hcur.continuousAt.tendsto.comp hgt
  have hO : {z : E3 | |z 0| < 1 ∧ |z 2| < 1 ∧ ∀ i, i ≠ j → z 0 ≠ x i} ∈
      𝓝 (!₂[x j, y, 0] : E3) := by
    refine IsOpen.mem_nhds ?_ ⟨by simpa using h.abs_lt j, by simp, fun i hi => ?_⟩
    · simp only [ofPred_and]
      refine (isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter ?_)
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => by
        rcases eq_or_ne i j with rfl | hi
        · simp
        · simpa [hi] using isOpen_ne_fun (f := fun z : E3 => z 0) (by fun_prop) continuous_const
    · simpa using fun e => hi (h.strictMono.injective e).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgr, nhdsWithin_le_nhds (hct hO),
    nhdsWithin_le_nhds (hgt hD)] with w hw h1 h2 h3
  obtain ⟨z0, z2, z0'⟩ := h2
  obtain ⟨i, hi0, hi2, -⟩ := h.straight
    (T.1.band e (g w), ⟨T.1.curve e (g w), (1 : ℝ) • T.1.velocity e (g w)⟩, T.1.strandColour e)
    ⟨e, g w, h3, 1, one_pos, rfl⟩ ⟨z0.le, z2.le, (congrArg (· ∈ Icc a b) h1).mpr hw⟩
  obtain rfl : i = j := by_contra fun hne => z0' i hne hi0
  simp only [dif_pos hw]
  refine huniq _ _ (hu₀ w hw) _ _ h3 ((he₀ w hw).trans ?_)
  ext k
  fin_cases k
  exacts [hi0.symm.trans rfl, h1.symm, hi2.symm.trans rfl]

/-- The decorated points of the row are the points of the segments with a direction along them,
the framing of the height and the colour of the segment. -/
theorem mem_restrict_iff {F : Fin s.length → ℝ → TangentBundle (𝓡 3) E3}
    (hp : ∀ j, ∀ y ∈ Icc a b, (F j y).proj = !₂[x j, y, 0])
    (hF : ∀ j e, ∀ u ∈ T.1.domain e, ∀ y ∈ Icc a b, T.1.curve e u = !₂[x j, y, 0] →
      T.1.band e u = F j y) (d : RibbonPoint κ (𝓡 3) E3) :
    d ∈ ((RibbonPicture.ofGraph T.1).restrict (columnBox a b)).ribbons ↔
      ∃ j, ∃ y ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ d = (F j y,
        ⟨!₂[x j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩, (s.get j).1) := by
  constructor
  · rintro ⟨⟨e, u, hu, r, hr, rfl⟩, hcol⟩
    have hy : T.1.curve e u 1 ∈ Icc a b := hcol.2.2
    obtain ⟨j, hj⟩ := h.exists_place ⟨_, ⟨e, u, hu, r, hr, rfl⟩, rfl⟩ hcol
    obtain ⟨-, hc, hv, h0, h2⟩ := h.strand_of_mem hy hu hj
    refine ⟨j, _, hy, r * (rowSign (s.get j) * T.1.velocity e u 1), mul_pos hr hv,
      Prod.ext (hF j e u hu _ hy hj) (Prod.ext (Bundle.TotalSpace.ext hj (heq_of_eq ?_)) hc)⟩
    refine (?_ : r • (T.1.velocity e u : E3) = _)
    ext k
    fin_cases k
    · simp [h0]
    · simp
      linear_combination -(r * T.1.velocity e u 1) * rowSign_mul_self (s.get j)
    · simp [h2]
  · rintro ⟨j, y, hy, r, hr, rfl⟩
    obtain ⟨d, ⟨e, u, hu, q, -, rfl⟩, hd⟩ := h.covered j y hy
    change T.1.curve e u = _ at hd
    obtain ⟨-, hc, hv, h0, h2⟩ := h.strand_of_mem hy hu hd
    refine ⟨⟨e, u, hu, r / (rowSign (s.get j) * T.1.velocity e u 1), div_pos hr hv,
      Prod.ext (hF j e u hu y hy hd).symm (Prod.ext (Bundle.TotalSpace.ext hd.symm
        (heq_of_eq ?_)) hc.symm)⟩, ?_⟩
    · refine (?_ : r • (!₂[0, rowSign (s.get j), 0] : E3) =
        (r / (rowSign (s.get j) * T.1.velocity e u 1)) • (T.1.velocity e u : E3))
      ext k
      fin_cases k
      · simp [h0]
      · simp
        have hne := hv.ne'
        simp at hne
        field_simp [hne.1, hne.2]
        linear_combination rowSign_mul_self (s.get j)
      · simp [h2]
    · show (F j y).proj ∈ _
      rw [hp j y hy]
      exact h.mem_columnBox j hy

/-- **A straight row of a graph is a picture of arcs.** -/
theorem isOfArcs (hab : a < b) :
    ((RibbonPicture.ofGraph T.1).restrict (columnBox a b)).IsOfArcs := by
  choose F hs hp hF using h.exists_band
  exact isOfArcs_of_framing h hab hs hp (h.mem_restrict_iff hp hF)

/-- The cores of the row are the segments with their directions and colours. -/
theorem cores_eq : ((RibbonPicture.ofGraph T.1).restrict (columnBox a b)).cores =
    {q | ∃ j, ∃ y ∈ Icc a b, ∃ r : ℝ, 0 < r ∧ q = (!₂[x j, y, 0],
      ⟨!₂[x j, y, 0], r • !₂[0, rowSign (s.get j), 0]⟩, (s.get j).1)} := by
  choose F _ hp hF using h.exists_band
  ext q
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨j, y, hy, r, hr, rfl⟩ := (h.mem_restrict_iff hp hF d).1 hd
    exact ⟨j, y, hy, r, hr, Prod.ext (hp j y hy) rfl⟩
  · rintro ⟨j, y, hy, r, hr, rfl⟩
    exact ⟨_, (h.mem_restrict_iff hp hF _).2 ⟨j, y, hy, r, hr, rfl⟩, Prod.ext (hp j y hy) rfl⟩

end IsStraightRow

end Canon.Skein

end
