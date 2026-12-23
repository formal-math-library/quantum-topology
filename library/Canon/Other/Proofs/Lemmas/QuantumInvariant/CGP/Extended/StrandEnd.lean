import Canon.Other.Proofs.Lemmas.Knot.Tangle.RealisationFlattening
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Replace
import Canon.Other.Proofs.Manifold.PlacedStrand

/-!
# Where a straight strand leaves the box

A closed graph that runs through the box over `[0, 3]` of height `2` as one straight strand goes
on beside the face at the height `z₀` as the graph of two functions of the height, and after a
horizontal shear by a third its framing is parallel to the plane.

## Main definitions

* `Canon.Skein.IsStraightenable`

## Main results

* `Canon.Skein.exists_isStraightenable`
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.Skein

open SlicedTangle RibbonExamples

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The preimage of the cube under the affine map of a box of height `2`. -/
lemma mem_preimage_flatten {p : Space} :
    p ∈ flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1} ↔
      p 0 ∈ Icc (0 : ℝ) 3 ∧ p 1 ∈ Icc (-2 : ℝ) 2 ∧ p 2 ∈ Icc (0 : ℝ) 2 := by
  simp only [mem_preimage, mem_ofPred_eq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, flatten_zero, flatten_one, flatten_two, abs_le,
    mem_Icc]
  constructor
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Near the height `z₀` and within `ε` of the box the picture is one rising strand of colour `k`:
at the height `z` it is at `(1 + a z, b z)`, and the shear by `c` makes its framing plane, pointing
left. -/
structure IsStraightenable (P : SpacePicture κ Coupon) (k : κ) (z₀ ε : ℝ) (a b c : ℝ → ℝ) :
    Prop where
  /-- The width is positive. -/
  pos : 0 < ε
  /-- The three functions are smooth. -/
  smooth : ∀ g ∈ ({a, b, c} : Set (ℝ → ℝ)), ContDiffOn ℝ ∞ g (Ioo (z₀ - ε) (z₀ + ε))
  /-- They vanish in the box. -/
  zero : ∀ z ∈ Ioo (z₀ - ε) (z₀ + ε), z ∈ Icc (0 : ℝ) 2 → a z = 0 ∧ b z = 0 ∧ c z = 0
  /-- No coupon comes near. -/
  coupons : ∀ q ∈ P.coupons, ∀ p, q.1 p 0 ∈ Icc (-ε) (3 + ε) → q.1 p 1 ∈ Icc (-2 - ε) (2 + ε) →
    q.1 p 2 ∉ Ioo (z₀ - ε) (z₀ + ε)
  /-- The strand is there. -/
  covered : ∀ z ∈ Ioo (z₀ - ε) (z₀ + ε), !₂[1 + a z, b z, z] ∈ P.ribbonSet
  /-- The direction of a ribbon point is a vector at it. -/
  proj_eq : ∀ d ∈ P.ribbons, d.direction.proj = d.framed.proj
  /-- Nothing else is there. -/
  strand : ∀ d ∈ P.ribbons, d.framed.proj 0 ∈ Icc (-ε) (3 + ε) →
    d.framed.proj 1 ∈ Icc (-2 - ε) (2 + ε) → d.framed.proj 2 ∈ Ioo (z₀ - ε) (z₀ + ε) →
    d.framed.proj 0 = 1 + a (d.framed.proj 2) ∧ d.framed.proj 1 = b (d.framed.proj 2) ∧
      d.colour = k ∧ 0 < coord 2 d.direction ∧
      coord 0 d.direction = deriv a (d.framed.proj 2) * coord 2 d.direction ∧
      coord 1 d.direction = deriv b (d.framed.proj 2) * coord 2 d.direction ∧
      coord 0 d.framed - deriv a (d.framed.proj 2) * coord 2 d.framed < 0 ∧
      coord 1 d.framed - deriv b (d.framed.proj 2) * coord 2 d.framed =
        c (d.framed.proj 2) * (coord 0 d.framed - deriv a (d.framed.proj 2) * coord 2 d.framed)

/-- **The strand goes on beside a face.** A closed graph that shows in the box one straight strand
and no coupon is straightenable at the heights `0` and `2`. -/
theorem exists_isStraightenable {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    (hT : T.numEnds = 0) {k : κ}
    (hs : T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) =
      placeStrand _root_.id '' {q | ∃ z ∈ Icc (0 : ℝ) 2, q = (k, !₂[1, 0, z], !₂[0, 0, 1])})
    (hc : ∀ i, Disjoint (T.coupon i '' Icc 0 1) (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}))
    {z₀ : ℝ} (hz₀ : z₀ ∈ Icc (0 : ℝ) 2) :
    ∃ ε a b c, IsStraightenable (RibbonPicture.ofGraph T) k z₀ ε a b c := by
  classical
  have hid : ∀ (x v : Space), differential (𝓡 3) (𝓡 3) (_root_.id : Space → Space) x v = v :=
    fun x v => by rw [differential, mfderiv_id]; rfl
  -- what is seen in the box
  have hbox : ∀ e, ∀ t ∈ T.domain e, T.curve e t ∈ flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1} →
      T.strandColour e = k ∧ T.curve e t 0 = 1 ∧ T.curve e t 1 = 0 ∧
        RibbonTangle.framing T e t = !₂[-1, 0, 0] ∧
        ∃ s : ℝ, 0 < s ∧ RibbonTangle.speed T e t = s • !₂[0, 0, 1] := by
    intro e t ht hU
    have hm : (T.strandColour e, (⟨T.curve e t, differential (𝓡 3) (𝓡 3) _root_.id (T.curve e t)
        (T.band e t).2⟩ : TangentBundle (𝓡 3) Space), (fun a : ℝ => a • differential (𝓡 3) (𝓡 3)
          _root_.id (T.curve e t) (T.velocity e t)) '' Ioi 0) ∈
        T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) :=
      ⟨e, t, ht, hU, rfl⟩
    rw [hs] at hm
    obtain ⟨_, ⟨z, hz, rfl⟩, e'⟩ := hm
    simp only [placeStrand, Prod.mk.injEq] at e'
    obtain ⟨hc', hp, hr⟩ := e'
    have hpt : (!₂[1, 0, z] : Space) = T.curve e t :=
      congrArg (fun p : TangentBundle (𝓡 3) Space => p.proj) hp
    have hfr : planeFraming (!₂[0, 0, 1] : Space) = RibbonTangle.framing T e t :=
      (hid _ _).symm.trans
        ((congrArg (fun p : TangentBundle (𝓡 3) Space => (p.2 : Space)) hp).trans (hid _ _))
    have hv : T.velocity e t ∈ (fun a : ℝ => a • differential (𝓡 3) (𝓡 3) _root_.id
        (!₂[1, 0, z] : Space) !₂[0, 0, 1]) '' Ioi 0 := by
      rw [hr]
      exact ⟨1, mem_Ioi.2 one_pos, by simp [hid]⟩
    obtain ⟨s, hs', hv⟩ := hv
    refine ⟨hc'.symm, by simp [← hpt], by simp [← hpt], hfr.symm.trans ?_, s, hs', ?_⟩
    · ext i
      fin_cases i <;> simp [planeFraming]
    · exact hv.symm.trans (by simp [hid])
  -- the parameter at the height `z₀`
  have hm₀ : placeStrand (_root_.id : Space → Space) (k, !₂[1, 0, z₀], !₂[0, 0, 1]) ∈
      T.strandsAlong (𝓡 3) _root_.id (flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1}) := by
    rw [hs]
    exact mem_image_of_mem _ ⟨z₀, hz₀, rfl⟩
  obtain ⟨e, t₀, ht₀, -, e₀⟩ := hm₀
  have hp₀ : T.curve e t₀ = !₂[1, 0, z₀] :=
    (congrArg (fun q : κ × TangentBundle (𝓡 3) Space × Set Space => q.2.1.proj) e₀).symm
  have hU₀ : (!₂[1, 0, z₀] : Space) ∈ flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1} :=
    mem_preimage_flatten.2 ⟨by simp, by simp, by simpa using hz₀⟩
  have hint : t₀ ∈ interior (T.domain e) := by
    rcases e with i | i
    · simp [EmbeddedRibbonGraph.domain]
    · rw [show T.domain (Sum.inr i) = Icc 0 1 from rfl, interior_Icc]
      have key : ∀ b : Fin 2, t₀ ≠ ((b : ℕ) : ℝ) := fun b hb => by
        rcases hq : T.endpoint (i, b) with ⟨c, p⟩ | n
        · exact disjoint_left.1 (hc c)
            ⟨(T.label c).portPoint p, CouponLabel.portPoint_mem _ _, rfl⟩
            (by rw [← (T.attached i b c p hq).2.2.1, ← hb]; exact (congrArg (· ∈ _) hp₀).mpr hU₀)
        · exact (hT ▸ n).elim0
      exact ⟨lt_of_le_of_ne ht₀.1 fun h => key 0 (by simpa using h.symm),
        lt_of_le_of_ne ht₀.2 fun h => key 1 (by simpa using h)⟩
  -- coordinates along the strand
  have hγ : ContDiffOn ℝ ∞ (T.curve e) (interior (T.domain e)) :=
    (RibbonTangle.contDiffOn_curve T e).mono interior_subset
  have hγd : ∀ t ∈ interior (T.domain e), HasDerivAt (T.curve e) (RibbonTangle.speed T e t) t :=
    fun t ht => by
      rw [RibbonTangle.speed_eq_derivWithin, derivWithin_of_mem_nhds
        (mem_interior_iff_mem_nhds.1 ht)]
      exact ((hγ.contDiffAt (isOpen_interior.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hco : ∀ (i : Fin 3), ∀ t ∈ interior (T.domain e),
      HasDerivAt (fun t => T.curve e t i) (RibbonTangle.speed T e t i) t := fun i t ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t (hγd t ht)
  have hcs : ∀ (i : Fin 3), ContDiffOn ℝ ∞ (fun t => T.curve e t i) (interior (T.domain e)) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hγ
  obtain ⟨-, -, -, hw₀, s₀, hs₀, hv₀⟩ := hbox e t₀ ht₀ (hp₀ ▸ hU₀)
  have hf₀ : RibbonTangle.speed T e t₀ 2 = s₀ := by simp [hv₀]
  set f : ℝ → ℝ := fun t => T.curve e t 2
  have hstrict : HasStrictDerivAt f s₀ t₀ :=
    ((hcs 2).contDiffAt (isOpen_interior.mem_nhds hint)).hasStrictDerivAt' (hf₀ ▸ hco 2 t₀ hint)
      (by simp)
  set h₀ := (hstrict.hasStrictFDerivAt_equiv hs₀.ne').toOpenPartialHomeomorph f
  -- the parameters used
  have hspc : ContinuousOn (fun t => RibbonTangle.speed T e t) (interior (T.domain e)) :=
    (RibbonTangle.continuousOn_speed T e).mono interior_subset
  have hwc : ContinuousOn (fun t => RibbonTangle.framing T e t) (interior (T.domain e)) :=
    (RibbonTangle.contDiffOn_framing T e).continuousOn.mono interior_subset
  obtain ⟨J, hJsub, hJo, ht₀J⟩ := _root_.mem_nhds_iff.1 (show {t | t ∈ interior (T.domain e) ∧
      T.curve e t 0 ∈ Ioo (0 : ℝ) 2 ∧ T.curve e t 1 ∈ Ioo (-1 : ℝ) 1 ∧
      0 < RibbonTangle.speed T e t 2 ∧
      RibbonTangle.framing T e t 0 * RibbonTangle.speed T e t 2 -
        RibbonTangle.speed T e t 0 * RibbonTangle.framing T e t 2 < 0} ∈ 𝓝 t₀ by
    have hn := isOpen_interior.mem_nhds hint
    have c0 : ∀ i, ContinuousAt (fun t => T.curve e t i) t₀ := fun i =>
      ((hcs i).continuousOn.continuousAt hn)
    have c1 : ∀ i, ContinuousAt (fun t => RibbonTangle.speed T e t i) t₀ := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hspc).continuousAt hn
    have c2 : ∀ i, ContinuousAt (fun t => RibbonTangle.framing T e t i) t₀ := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hwc).continuousAt hn
    refine Filter.inter_mem hn ?_
    filter_upwards [(c0 0).eventually_mem (Ioo_mem_nhds (a := (0 : ℝ)) (b := 2)
        (by simp [hp₀]) (by simp [hp₀])), (c0 1).eventually_mem (Ioo_mem_nhds (a := (-1 : ℝ))
        (b := 1) (by simp [hp₀]) (by simp [hp₀])),
      (c1 2).eventually (lt_mem_nhds (show (0 : ℝ) < RibbonTangle.speed T e t₀ 2 from hf₀ ▸ hs₀)),
      (((c2 0).mul (c1 2)).sub ((c1 0).mul (c2 2))).eventually
        (gt_mem_nhds (show RibbonTangle.framing T e t₀ 0 * RibbonTangle.speed T e t₀ 2 -
          RibbonTangle.speed T e t₀ 0 * RibbonTangle.framing T e t₀ 2 < 0 by
            simp [hv₀, hw₀, hs₀]))] with t a b c d
    exact ⟨a, b, c, d⟩)
  set h := h₀.restrOpen J hJo
  have hsrc : ∀ {t}, t ∈ h.source → t ∈ J := fun ht => ht.2
  have hz : z₀ ∈ h.target := by
    have := h.map_source (show t₀ ∈ h.source from
      ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, ht₀J⟩)
    rwa [show h t₀ = z₀ from show T.curve e t₀ 2 = z₀ by simp [hp₀]] at this
  have hright : ∀ z ∈ h.target, T.curve e (h.symm z) 2 = z := fun z hz => h.right_inv hz
  have hJi : ∀ z ∈ h.target, h.symm z ∈ interior (T.domain e) := fun z hz =>
    (hJsub (hsrc (h.map_target hz))).1
  have hsm : ContDiffOn ℝ ∞ h.symm h.target := fun z hz =>
    (h.contDiffAt_symm_deriv (hJsub (hsrc (h.map_target hz))).2.2.2.1.ne' hz
      (hco 2 _ (hJi z hz))
      ((hcs 2).contDiffAt (isOpen_interior.mem_nhds (hJi z hz)))).contDiffWithinAt
  -- the three functions
  let a : ℝ → ℝ := fun z => T.curve e (h.symm z) 0 - 1
  let b : ℝ → ℝ := fun z => T.curve e (h.symm z) 1
  let w : Fin 3 → ℝ → ℝ := fun i z => RibbonTangle.framing T e (h.symm z) i
  let c : ℝ → ℝ := fun z => (w 1 z - deriv b z * w 2 z) / (w 0 z - deriv a z * w 2 z)
  have hab : ∀ (i : Fin 3), ContDiffOn ℝ ∞ (fun z => T.curve e (h.symm z) i) h.target := fun i =>
    (hcs i).comp hsm hJi
  have has : ContDiffOn ℝ ∞ a h.target := (hab 0).sub contDiffOn_const
  have hd : ∀ t ∈ h.source, RibbonTangle.speed T e t 0 =
      deriv a (f t) * RibbonTangle.speed T e t 2 ∧ RibbonTangle.speed T e t 1 =
      deriv b (f t) * RibbonTangle.speed T e t 2 := by
    intro t ht
    have ho := h.open_source.mem_nhds ht
    have hi := (hJsub (hsrc ht)).1
    have hft : f t ∈ h.target := h.map_source ht
    refine ⟨?_, ?_⟩
    · refine ((hco 0 t hi).sub_const 1).unique
        ((((has.contDiffAt (h.open_target.mem_nhds hft)).differentiableAt
          (by simp)).hasDerivAt.comp t (hco 2 t hi)).congr_of_eventuallyEq ?_)
      filter_upwards [ho] with u hu
      exact (congrArg (fun u => T.curve e u 0 - 1) (h.left_inv hu)).symm
    · refine (hco 1 t hi).unique
        (((((hab 1).contDiffAt (h.open_target.mem_nhds hft)).differentiableAt
          (by simp)).hasDerivAt.comp t (hco 2 t hi)).congr_of_eventuallyEq ?_)
      filter_upwards [ho] with u hu
      exact (congrArg (fun u => T.curve e u 1) (h.left_inv hu)).symm
  have hden : ∀ z ∈ h.target, w 0 z - deriv a z * w 2 z < 0 := fun z hz => by
    obtain ⟨-, -, -, hv, hneg⟩ := hJsub (hsrc (h.map_target hz))
    have hd0 := (hd _ (h.map_target hz)).1
    rw [show f (h.symm z) = z from hright z hz] at hd0
    rw [hd0] at hneg
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hn hv.le]
  have hcs' : ContDiffOn ℝ ∞ c h.target := by
    have hw : ∀ i, ContDiffOn ℝ ∞ (w i) h.target := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        ((RibbonTangle.contDiffOn_framing T e).comp hsm fun z hz => interior_subset (hJi z hz))
    exact ((hw 1).sub (((hab 1).deriv_of_isOpen h.open_target (by simp)).mul (hw 2))).div
      ((hw 0).sub ((has.deriv_of_isOpen h.open_target (by simp)).mul (hw 2)))
      fun z hz => (hden z hz).ne
  -- every other point of the graph stays away
  let Dom : T.Strand → Set ℝ :=
    Sum.elim (fun _ => Icc (t₀ - 1 / 2) (t₀ + 1 / 2)) fun _ => Icc 0 1
  have hDom : ∀ e' : T.Strand, Dom e' ⊆ T.domain e' := fun e' => by
    rcases e' with i | i
    exacts [fun _ _ => mem_univ _, Subset.rfl]
  let S : T.Strand → Set ℝ := fun e' => if e' = e then Dom e' \ h.source else Dom e'
  have hS : ∀ e', S e' ⊆ Dom e' := fun e' => by
    simp only [S]; split_ifs <;> simp
  have hScp : ∀ e', IsCompact (S e') := fun e' => by
    have hD : IsCompact (Dom e') := by rcases e' with i | i <;> exact isCompact_Icc
    simp only [S]
    split_ifs
    exacts [hD.diff h.open_source, hD]
  let Far : Set Space :=
    (⋃ e', T.curve e' '' S e') ∪ ⋃ i, T.coupon i '' Icc (0 : ℝ × ℝ) 1
  have hFar : IsCompact Far :=
    (isCompact_iUnion fun e' => (hScp e').image_of_continuousOn
      ((T.contMDiffOn_curve e').continuousOn.mono ((hS e').trans (hDom e')))).union
      (isCompact_iUnion fun i => isCompact_Icc.image (T.smooth_coupon i).continuous)
  let Face : Set Space :=
    (fun p : ℝ × ℝ => (!₂[p.1, p.2, z₀] : Space)) '' (Icc 0 3 ×ˢ Icc (-2) 2)
  have ht₀s : t₀ ∈ h.source := ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, ht₀J⟩
  have hFace : Face ⊆ Farᶜ := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ hm
    have hU : (!₂[x, y, z₀] : Space) ∈ flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1} :=
      mem_preimage_flatten.2 ⟨by simpa using hx, by simpa using hy, by simpa using hz₀⟩
    rcases hm with hm | hm
    · obtain ⟨e', t, ht, he⟩ := mem_iUnion.1 hm
      obtain ⟨-, h0, h1, -⟩ := hbox e' t (hDom _ (hS _ ht)) (he ▸ hU)
      have heq : T.curve e' t = T.curve e t₀ := by
        rw [hp₀]
        ext i
        fin_cases i <;> simp [h0, h1]
        rw [he]
        simp
      obtain ⟨rfl, m, hm, hm0, -⟩ := T.exists_shift_of_curve_eq (hDom _ (hS _ ht)) ht₀ heq
      simp only [S, if_true] at ht
      refine ht.2 ?_
      have hm' : m = 0 := by
        rcases e' with i | i
        · obtain ⟨hlo, hhi⟩ := ht.1
          have h1 : (-1 : ℝ) < m := by linarith
          have h2 : (m : ℝ) < 1 := by linarith
          have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
          have h2' : m < 1 := by exact_mod_cast h2
          omega
        · exact hm0 i rfl
      rw [hm'] at hm
      simp at hm
      rw [← hm]
      exact ht₀s
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hc i) hi hU
  have hFacec : IsCompact Face := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨η, hη, hηF⟩ := hFacec.exists_thickening_subset_open hFar.isClosed.isOpen_compl hFace
  obtain ⟨η', hη', hball⟩ := Metric.isOpen_iff.1 h.open_target z₀ hz
  let ε := min (η / 4) η'
  have hε : 0 < ε := lt_min (by linarith) hη'
  have hI : Ioo (z₀ - ε) (z₀ + ε) ⊆ h.target := fun z hz => hball (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have : ε ≤ η' := min_le_right _ _
    constructor <;> linarith [hz.1, hz.2])
  have hfar : ∀ p : Space, p 0 ∈ Icc (-ε) (3 + ε) → p 1 ∈ Icc (-2 - ε) (2 + ε) →
      p 2 ∈ Ioo (z₀ - ε) (z₀ + ε) → p ∉ Far := by
    intro p h0 h1 h2
    refine hηF (mem_thickening_iff.2 ⟨!₂[max 0 (min 3 (p 0)), max (-2) (min 2 (p 1)), z₀],
      ⟨(max 0 (min 3 (p 0)), max (-2) (min 2 (p 1))), ⟨⟨le_max_left _ _, max_le (by norm_num)
        (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, rfl⟩, ?_⟩)
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hη, Fin.sum_univ_three]
    have hε' : ε ≤ η / 4 := min_le_left _ _
    have key : ∀ {x lo hi : ℝ}, lo ≤ hi → x ∈ Icc (lo - ε) (hi + ε) →
        |x - max lo (min hi x)| ≤ η / 4 := fun {x lo hi} hlh hx => by
      rw [abs_le]
      rcases le_total hi x with h | h
      · rw [min_eq_left h, max_eq_right hlh]; constructor <;> linarith [hx.2]
      · rw [min_eq_right h]
        rcases le_total lo x with h' | h'
        · rw [max_eq_right h']; constructor <;> linarith
        · rw [max_eq_left h']; constructor <;> linarith [hx.1]
    have k0 := key (x := p 0) (lo := 0) (hi := 3) (by norm_num) (by simpa using h0)
    have k1 := key (x := p 1) (lo := -2) (hi := 2) (by norm_num) h1
    have k2 : |p 2 - z₀| ≤ η / 4 := by
      rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
    simp [Real.dist_eq]
    nlinarith [abs_le.1 k0, abs_le.1 k1, abs_le.1 k2]
  refine ⟨ε, a, b, c, hε, ?_, fun z hz h02 => ?_, ?_, fun z hz => ?_,
    fun _ ⟨_, _, _, _, _, hd⟩ => hd ▸ rfl, ?_⟩
  · rintro g (rfl | rfl | rfl)
    exacts [has.mono hI, (hab 1).mono hI, hcs'.mono hI]
  · obtain ⟨hi, h0, h1, hv, -⟩ := hJsub (hsrc (h.map_target (hI hz)))
    have hU : T.curve e (h.symm z) ∈ flatten 3 2 ⁻¹' {z | ∀ k, |z k| ≤ 1} :=
      mem_preimage_flatten.2 ⟨⟨h0.1.le, by linarith [h0.2]⟩,
        ⟨by linarith [h1.1], by linarith [h1.2]⟩, by rw [hright z (hI hz)]; exact h02⟩
    obtain ⟨-, x0, x1, hw, s, hs', hv'⟩ := hbox e _ (interior_subset hi) hU
    obtain ⟨hd0, hd1⟩ := hd _ (h.map_target (hI hz))
    rw [show f (h.symm z) = z from hright z (hI hz)] at hd0 hd1
    have hb' : deriv b z = 0 := by simpa [hv', hs'.ne'] using hd1
    exact ⟨by simp [a, x0], x1, by simp [c, w, hw, hb']⟩
  · rintro _ ⟨i, rfl⟩ p h0 h1 h2
    exact hfar _ h0 h1 h2 (.inr (mem_iUnion.2 ⟨i, _, p.2, rfl⟩))
  · refine ⟨_, ⟨e, h.symm z, interior_subset (hJi z (hI hz)), 1, one_pos, rfl⟩, ?_⟩
    show T.curve e (h.symm z) = _
    ext i
    fin_cases i <;> simp [a, b, hright z (hI hz)]
  · rintro _ ⟨e', t, ht, s, hs', rfl⟩ h0 h1 h2
    have hin : T.curve e' t ∉ Far := hfar _ h0 h1 h2
    -- the parameter in the range used
    obtain ⟨t', ht', he⟩ : ∃ t' ∈ Dom e', T.curve e' t = T.curve e' t' := by
      rcases e' with i | i
      · refine ⟨t₀ - 1 / 2 + Int.fract (t - (t₀ - 1 / 2)),
          ⟨by linarith [Int.fract_nonneg (t - (t₀ - 1 / 2))],
            by linarith [Int.fract_lt_one (t - (t₀ - 1 / 2))]⟩, ?_⟩
        refine congrArg Bundle.TotalSpace.proj ?_
        rw [show t₀ - 1 / 2 + Int.fract (t - (t₀ - 1 / 2)) =
          t + ((-⌊t - (t₀ - 1 / 2)⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
          T.band_inl_add_int]
      · exact ⟨t, ht, rfl⟩
    have hkey : e' = e ∧ t' ∈ h.source := by
      by_contra hn
      refine hin (he ▸ Or.inl (mem_iUnion.2 ⟨e', t', ?_, rfl⟩))
      simp only [S]
      split_ifs with hee
      exacts [⟨ht', fun hs => hn ⟨hee, hs⟩⟩, ht']
    obtain ⟨rfl, hts⟩ := hkey
    have hti := (hJsub (hsrc hts)).1
    have hband : T.band e' t = T.band e' t' := T.band_eq_of_curve_eq ht (interior_subset hti) he
    have hvel : T.velocity e' t = RibbonTangle.speed T e' t' :=
      T.velocity_eq_of_curve_eq ht (interior_subset hti) he
    have hf : (T.band e' t).proj 2 = f t' := congrArg (fun p : Space => p 2) he
    have hsym : h.symm (f t') = t' := h.left_inv hts
    obtain ⟨hd0, hd1⟩ := hd t' hts
    obtain ⟨-, -, -, hv, -⟩ := hJsub (hsrc hts)
    have hdir : ∀ i, coord i (⟨T.curve e' t, s • T.velocity e' t⟩ :
        TangentBundle (𝓡 3) Space) = s * RibbonTangle.speed T e' t' i := fun i => by
      show (s • (T.velocity e' t : Space) : Space) i = _
      rw [hvel]
      simp
    have hfrm : ∀ i, coord i (T.band e' t) = w i (f t') := fun i => by
      simp only [w, hsym, hband]
      rfl
    show (T.band e' t).proj 0 = 1 + a ((T.band e' t).proj 2) ∧ _
    simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour]
    rw [hf, hdir, hdir, hdir, hfrm, hfrm, hfrm, hd0, hd1]
    have hc0 : ∀ i : Fin 3, (T.band e' t).proj i = T.curve e' t' i := fun i =>
      congrArg (fun p : Space => p i) he
    refine ⟨by rw [hc0]; simp [a, hsym], by rw [hc0]; simp [b, hsym], ?_, mul_pos hs' hv,
      by ring, by ring, hden _ (h.map_source hts),
      (div_mul_cancel₀ _ (hden _ (h.map_source hts)).ne).symm⟩
    exact (hbox e' t₀ ht₀ (hp₀ ▸ hU₀)).1

end Canon.Skein

end
