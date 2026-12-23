import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightArcs

/-!
# The framing along straight rows shown in a chart

Where the picture of a graph in a part of a chart is a straight row and has no free end, its
framing, read in the chart, is a smooth field of the height, which extends to the whole line with
values in the middle plane. So the row is a picture of arcs.

## Main results

* `Canon.Skein.IsStraightRow.exists_framing`
* `Canon.Skein.IsStraightRow.isOfArcs_of_map`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (IsEnd)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace IsStraightRow

variable {φ : Space → M} {G : EmbeddedRibbonGraph κ Coupon I M} {P : SpacePicture κ Coupon}
  {l : List (TangleEnd κ)} {y : Fin l.length → ℝ} {b c : ℝ} {U : Set Space}
  (hrow : IsStraightRow P l y b c) (hφ : IsPositiveEmbedding o φ)
  (hR : (RibbonPicture.ofGraph G).restrict (φ '' U) = P.map φ) (hU : columnBox b c ⊆ U)
  (hend : ∀ i k m, G.endpoint (i, k) = Sum.inr m →
    G.curve (Sum.inr i) ((k : ℕ) : ℝ) ∉ φ '' U)

include hrow hφ hR hU hend

/-- A parameter of the graph on a row is inside its strand. -/
theorem mem_interior_of_row {j : Fin l.length} {w : ℝ} (hw : w ∈ Icc b c) {e : G.Strand}
    {u : ℝ} (hu : u ∈ G.domain e) (he : G.curve e u = φ !₂[y j, w, 0]) :
    u ∈ interior (G.domain e) := by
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
    have hz : !₂[y j, w, 0] ∈ columnBox b c := hrow.mem_columnBox j hw
    rcases hk : G.endpoint (i, k) with ⟨q, p⟩ | m
    · obtain ⟨v, hv, hv'⟩ : φ !₂[y j, w, 0] ∈ G.coupon q '' Icc 0 1 :=
        ⟨_, RibbonLinking.portPoint_mem _ p, ((G.attached i k q p hk).2.2.1).symm.trans he⟩
      obtain ⟨c', hc', e'⟩ := (congrArg RibbonPicture.coupons hR).subset
        (show ((fun q' : Icc (0 : ℝ × ℝ) 1 => G.coupon q q'), G.label q) ∈ _ from
          ⟨⟨q, rfl⟩, ⟨v, hv⟩, (hv'.symm ▸ mem_image_of_mem φ (hU hz) :)⟩)
      have hv'' : c'.1 ⟨v, hv⟩ = !₂[y j, w, 0] :=
        hφ.1.injective ((congrFun (congrArg Prod.fst e') ⟨v, hv⟩).trans hv')
      exact (hrow.coupons.subset ⟨hc', ⟨v, hv⟩, hv''.symm ▸ hz⟩).elim
    · exact hend i k m hk (he ▸ mem_image_of_mem φ (hU hz))

/-- **The framing along a row is a smooth field of the height**, in the middle plane and to the
left of the direction of the end. -/
theorem exists_framing (hbc : b < c) :
    ∃ W : Fin l.length → ℝ → Space, (∀ j, ContDiff ℝ ∞ (W j)) ∧ (∀ j w, W j w 2 = 0) ∧
      (∀ j, ∀ w ∈ Icc b c, rowSign (l.get j) * W j w 0 < 0) ∧
      ∀ j, ∀ w ∈ Icc b c, ∀ p ∈ P.ribbons, p.framed.proj = !₂[y j, w, 0] →
        p.framed.2 = W j w := by
  have hinj := hφ.1.injective
  have hd : ∀ z, MDifferentiableAt (𝓡 3) I φ z := fun z => hφ.2.1.mdifferentiableAt (by simp)
  have hpin : ∀ p ∈ P.ribbons, ∃ e, ∃ u ∈ G.domain e, ∃ r : ℝ, 0 < r ∧
      tangentMap (𝓡 3) I φ p.framed = G.band e u ∧ G.curve e u = φ p.framed.proj ∧
      tangentMap (𝓡 3) I φ p.direction = ⟨G.curve e u, r • G.velocity e u⟩ := fun p hp => by
    obtain ⟨⟨e, u, hu, r, hr, hq⟩, -⟩ := (congrArg RibbonPicture.ribbons hR).symm.subset
      (mem_image_of_mem _ hp)
    have h1 := congrArg Prod.fst hq
    exact ⟨e, u, hu, r, hr, h1, (congrArg (fun v : TangentBundle I M => v.proj) h1).symm,
      congrArg (fun q => q.2.1) hq⟩
  have huniq : ∀ p ∈ P.ribbons, ∀ q ∈ P.ribbons, p.framed.proj = q.framed.proj →
      (p.framed.2 : Space) = q.framed.2 := by
    intro p hp q hq hpq
    obtain ⟨e, u, hu, -, -, h1, h2, -⟩ := hpin p hp
    obtain ⟨e', u', hu', -, -, h1', h2', -⟩ := hpin q hq
    have he := h1.trans ((G.band_eq_of_curve_eq hu hu' (by rw [h2, h2', hpq])).trans h1'.symm)
    have he' : (mfderiv (𝓡 3) I φ p.framed.proj p.framed.2 : E) =
        mfderiv (𝓡 3) I φ q.framed.proj q.framed.2 :=
      congrArg (fun v : TangentBundle I M => (v.2 : E)) he
    rw [← hpq] at he'
    exact (hφ.bijective_mfderiv _).1 he'
  choose p hp hpz' using fun j (w : Icc b c) => hrow.covered j w w.2
  have hpz : ∀ j w, (p j w).framed.proj = !₂[y j, (w : ℝ), 0] := hpz'
  set W₀ : Fin l.length → ℝ → Space := fun j => IccExtend hbc.le fun w => (p j w).framed.2
  have hW₀ : ∀ j, ∀ w ∈ Icc b c, ∀ q ∈ P.ribbons, q.framed.proj = !₂[y j, w, 0] →
      (q.framed.2 : Space) = W₀ j w := fun j w hw q hq he => by
    rw [show W₀ j w = (p j ⟨w, hw⟩).framed.2 from IccExtend_of_mem _ _ hw]
    exact huniq q hq _ (hp _ _) (he.trans (hpz j ⟨w, hw⟩).symm)
  suffices key : ∀ j, ContDiffOn ℝ ∞ (W₀ j) (Icc b c) by
    choose g hg hgW using fun j => exists_contDiff_eqOn_Icc hbc (key j)
    have hleft : ∀ j, ∀ w ∈ Icc b c, W₀ j w 2 = 0 ∧ rowSign (l.get j) * W₀ j w 0 < 0 := by
      intro j w hw
      rw [show W₀ j w = (p j ⟨w, hw⟩).framed.2 from IccExtend_of_mem _ _ hw]
      obtain ⟨i, h0, -, hl, ⟨-, hs⟩, hd0, -⟩ := hrow.straight _ (hp j ⟨w, hw⟩)
        ((hpz j ⟨w, hw⟩).symm ▸ hrow.mem_columnBox j hw)
      obtain rfl : j = i := hrow.strictMono.injective (by simpa [hpz j ⟨w, hw⟩] using h0)
      refine ⟨hl.1, ?_⟩
      have hl2 := hl.2
      rw [hd0, zero_mul, zero_sub] at hl2
      show rowSign _ * coord 0 (p j ⟨w, hw⟩).framed < 0
      revert hs
      generalize l.get j = k
      rcases k with ⟨_, _ | _⟩ <;> simp only [rowSign, cond_true, cond_false] <;> intro hs <;>
        nlinarith
    refine ⟨fun j w => g j w - g j w 2 • EuclideanSpace.single 2 1, fun j => ?_, fun j w => ?_,
      fun j w hw => ?_, fun j w hw q hq he => ?_⟩
    · exact (hg j).sub (((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.comp
        (hg j)).smul contDiff_const)
    · simp
    · simpa [hgW j hw] using (hleft j w hw).2
    · refine (hW₀ j w hw q hq he).trans ?_
      simp [hgW j hw, (hleft j w hw).1]
      rfl
  intro j w hw
  obtain ⟨e, u, hu, r, hr, hband, hcur, hdir⟩ := hpin _ (hp j ⟨w, hw⟩)
  rw [hpz] at hcur
  have hint := hrow.mem_interior_of_row hφ hR hU hend hw hu hcur
  have hD : G.domain e ∈ 𝓝 u := mem_interior_iff_mem_nhds.1 hint
  set z : Space := !₂[y j, w, 0]
  set η := invFun φ
  have hηz : ∀ q, η (φ q) = q := leftInverse_invFun hinj
  have hη : ContMDiffOn I (𝓡 3) ∞ η (range φ) := by
    rintro _ ⟨q, rfl⟩
    exact (contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv q)).contMDiffWithinAt
  have hηd : ∀ q, MDifferentiableAt I (𝓡 3) η (φ q) := fun q =>
    (hη.contMDiffAt (hφ.1.isOpen_range.mem_nhds ⟨q, rfl⟩)).mdifferentiableAt (by simp)
  have hid : ∀ v, tangentMap I (𝓡 3) η (tangentMap (𝓡 3) I φ v) = v := fun v => by
    rw [← tangentMap_comp_at v (hηd _) (hd _), show η ∘ φ = id from funext hηz]
    exact congrFun tangentMap_id v
  have hb' : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (G.band e) u := (G.contMDiffOn_band e).contMDiffAt hD
  have hrange : range φ ∈ 𝓝 (G.curve e u) := hφ.1.isOpen_range.mem_nhds ⟨z, hcur.symm⟩
  set F : ℝ → Space := fun r => (tangentMap I (𝓡 3) η (G.band e r)).2
  have hF : ContDiffAt ℝ ∞ F u := by
    have hU : IsOpen (Bundle.TotalSpace.proj ⁻¹' range φ : Set (TangentBundle I M)) :=
      hφ.1.isOpen_range.preimage (Bundle.contMDiff_proj (IB := I) (n := ∞)
        (TangentSpace I : M → Type _)).continuous
    have ht : ContMDiffAt I.tangent (𝓡 3).tangent ∞ (tangentMap I (𝓡 3) η) (G.band e u) :=
      ((hη.contMDiffOn_tangentMapWithin (m := ∞) (n := ∞) le_rfl
          hφ.1.isOpen_range.uniqueMDiffOn).congr fun v hv =>
        (tangentMapWithin_eq_tangentMap (hφ.1.isOpen_range.uniqueMDiffOn _ hv)
          (by obtain ⟨q, hq⟩ := hv; exact hq ▸ hηd q)).symm).contMDiffAt
        (hU.mem_nhds (mem_of_mem_nhds hrange :))
    exact contMDiffAt_iff_contDiffAt.1
      (((contMDiff_snd_tangentBundle_modelSpace Space (𝓡 3)) _).comp u (ht.comp u hb'))
  set cur : ℝ → Space := η ∘ G.curve e
  have hcurM : ContMDiffAt 𝓘(ℝ) I ∞ (G.curve e) u := (G.contMDiffOn_curve e).contMDiffAt hD
  have hcs : ContDiffAt ℝ ∞ cur u :=
    contMDiffAt_iff_contDiffAt.1 ((hη.contMDiffAt hrange).comp u hcurM)
  have hcu : cur u = z := (congrArg η hcur).trans (hηz z)
  set v := deriv cur u with hvdef
  have hdz : (tangentMap I (𝓡 3) η (tangentMap (𝓡 3) I φ (p j ⟨w, hw⟩).direction)).2 =
      r • v := by
    rw [hdir]
    refine ((mfderiv I (𝓡 3) η (G.curve e u)).map_smul r (G.velocity e u)).trans
      (congrArg (fun q : Space => r • q) ?_)
    rw [hvdef, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
      mfderiv_comp u ((hη.contMDiffAt hrange).mdifferentiableAt (by simp))
        (hcurM.mdifferentiableAt (by simp))]
    show _ = mfderiv I (𝓡 3) η (G.curve e u) (mfderiv 𝓘(ℝ) I (G.curve e) u (1 : ℝ))
    rw [← mfderivWithin_of_mem_nhds hD]
    rfl
  rw [hid] at hdz
  have hv0 : v 1 ≠ 0 := by
    obtain ⟨i, -, -, -, ⟨-, hs⟩, -⟩ := hrow.straight _ (hp j ⟨w, hw⟩)
      ((hpz j ⟨w, hw⟩).symm ▸ hrow.mem_columnBox j hw)
    intro h0
    have : coord 1 (p j ⟨w, hw⟩).direction = 0 := by
      show (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ) _ = 0
      simp [hdz, h0]
    revert hs
    generalize l.get i = k
    rcases k with ⟨_, _ | _⟩ <;> simp [this]
  set f : ℝ → ℝ := fun r => cur r 1
  have hf : ContDiffAt ℝ ∞ f u :=
    (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt.comp u hcs
  have hvel : HasDerivAt f (v 1) u :=
    (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
      (hcs.differentiableAt (by simp)).hasDerivAt
  have hfe : HasFDerivAt f ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (v 1) hv0) :
      ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) u :=
    hvel.hasFDerivAt.congr_fderiv (by ext; simp)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hfe hn
  have hfw : f u = w := by simp [f, hcu, z]
  have hg : ContDiffAt ℝ ∞ g w := hfw ▸ hf.to_localInverse hfe hn
  have hgw : g w = u := hfw ▸ hf.localInverse_apply_image hfe hn
  have hgr : ∀ᶠ r in 𝓝 w, f (g r) = r :=
    hfw ▸ (hf.hasStrictFDerivAt' hfe hn).eventually_right_inverse
  refine ContDiffWithinAt.congr_of_eventuallyEq_of_mem
    ((hgw.symm ▸ hF).comp w hg).contDiffWithinAt ?_ hw
  have hgt : Tendsto g (𝓝 w) (𝓝 u) := by simpa only [hgw] using hg.continuousAt.tendsto
  have hO : {q : Space | |q 0| < 1 ∧ |q 2| < 1 ∧ ∀ i, i ≠ j → q 0 ≠ y i} ∈ 𝓝 z := by
    refine IsOpen.mem_nhds ?_
      ⟨by simpa [z] using hrow.abs_lt j, by simp [z], fun i hi => ?_⟩
    · simp only [ofPred_and]
      refine (isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt (by fun_prop) continuous_const).inter ?_)
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => by
        rcases eq_or_ne i j with rfl | hi
        · simp
        · simpa [hi] using isOpen_ne_fun (f := fun q : Space => q 0) (by fun_prop)
            continuous_const
    · simpa [z] using fun e => hi (hrow.strictMono.injective e).symm
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hgr,
    nhdsWithin_le_nhds ((hcu ▸ hcs.continuousAt.tendsto).comp hgt hO),
    nhdsWithin_le_nhds (hgt hD), nhdsWithin_le_nhds (hgt (hcurM.continuousAt hrange))]
    with r hr' h1 h2 h3 ⟨q, hq⟩
  obtain ⟨q0, q2, q0'⟩ := h2
  have hcq : cur (g r) = q := (congrArg η hq.symm).trans (hηz q)
  simp only [Function.comp_apply, hcq] at q0 q2 q0'
  have hq1 : q 1 = r := (congrArg (fun q : Space => q 1) hcq).symm.trans h1
  have hqcol : q ∈ columnBox b c := ⟨q0.le, q2.le, hq1.symm ▸ hr'⟩
  obtain ⟨q', hq', he'⟩ := (congrArg RibbonPicture.ribbons hR).subset
    (show ((G.band e (g r), ⟨G.curve e (g r), (1 : ℝ) • G.velocity e (g r)⟩, G.strandColour e) :
        RibbonPoint κ I M) ∈ _ from ⟨⟨e, g r, h3, 1, one_pos, rfl⟩,
      (hq.symm ▸ mem_image_of_mem φ (hU hqcol) :)⟩)
  have he1 : tangentMap (𝓡 3) I φ q'.framed = G.band e (g r) := congrArg Prod.fst he'
  have hq'z : q'.framed.proj = q :=
    hinj ((congrArg (fun v : TangentBundle I M => v.proj) he1).trans hq.symm)
  obtain ⟨i, hi⟩ := hrow.exists_place ⟨q', hq', hq'z⟩ hqcol
  obtain rfl : i = j := by_contra fun hne => q0' i hne ((congrArg (fun q : Space => q 0) hi).trans
    (by simp))
  show W₀ i r = F (g r)
  rw [← hW₀ i r hr' q' hq' (hq'z.trans (hi.trans (by rw [hq1])))]
  exact congrArg (fun v : TangentBundle (𝓡 3) Space => (v.2 : Space))
    ((hid _).symm.trans (congrArg (tangentMap I (𝓡 3) η) he1))

/-- **A straight row shown in a chart is a picture of arcs.** -/
theorem isOfArcs_of_map (hbc : b < c) : (P.restrict (columnBox b c)).IsOfArcs := by
  obtain ⟨W, hW, -, -, hWP⟩ := hrow.exists_framing hφ hR hU hend hbc
  have hinj := hφ.1.injective
  have hdir : ∀ p ∈ P.ribbons, p.direction.proj = p.framed.proj := fun p hp =>
    hinj (RibbonPicture.proj_direction_ofGraph G _
      ((congrArg RibbonPicture.ribbons hR).superset (mem_image_of_mem _ hp)).1 :)
  refine hrow.isOfArcs_of_framing hbc
    (F := fun j w => RibbonExamples.framedPoint !₂[y j, w, 0] (W j w))
    (fun j => (RibbonExamples.contMDiff_framedPoint (contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp <;> fun_prop) (hW j)).contMDiffOn)
    (fun j w _ => rfl) fun p => ⟨fun ⟨hp, hbox⟩ => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hrow.exists_place ⟨p, hp, rfl⟩ hbox
    obtain ⟨i, h0, -, -, ⟨hcol, hs⟩, hd0, hd2⟩ := hrow.straight p hp hbox
    obtain rfl : i = j :=
      hrow.strictMono.injective (h0.symm.trans ((congrArg (fun q : Space => q 0) hj).trans
        (by simp)))
    refine ⟨i, p.framed.proj 1, hbox.2.2, rowSign (l.get i) * coord 1 p.direction, ?_,
      Prod.ext (Bundle.TotalSpace.ext hj (heq_of_eq (hWP i _ hbox.2.2 p hp hj)))
      (Prod.ext (Bundle.TotalSpace.ext ((hdir p hp).trans hj) (heq_of_eq ?_)) hcol)⟩
    · revert hs
      generalize l.get i = k
      rcases k with ⟨_, _ | _⟩ <;> simp [rowSign]
    · refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [coord] at hd0 hd2 ⊢
      · exact hd0
      · show coord 1 p.direction = rowSign (l.get i) * coord 1 p.direction * rowSign (l.get i)
        rw [mul_right_comm, rowSign_mul_self, one_mul]
      · exact hd2
  · rintro ⟨j, w, hw, r, hr, rfl⟩
    obtain ⟨p, hp, hpw⟩ := hrow.covered j w hw
    change p.framed.proj = _ at hpw
    obtain ⟨i, h0, -, -, ⟨hcol, hs⟩, hd0, hd2⟩ :=
      hrow.straight p hp (hpw.symm ▸ hrow.mem_columnBox j hw)
    obtain rfl : i = j := hrow.strictMono.injective (h0.symm.trans (by simp [hpw]))
    set v := rowSign (l.get i) * coord 1 p.direction
    have hv : 0 < v := by
      simp only [v]
      revert hs
      generalize l.get i = k
      rcases k with ⟨_, _ | _⟩ <;> simp [rowSign]
    -- the picture holds the positive multiples of the direction
    obtain ⟨q, hq, e⟩ : ((tangentMap (𝓡 3) I φ p.framed),
        (⟨(tangentMap (𝓡 3) I φ p.direction).proj,
          (r / v) • ((tangentMap (𝓡 3) I φ p.direction).2 : E)⟩ : TangentBundle I M),
        p.colour) ∈ (P.map φ).ribbons := by
      have hm := (congrArg RibbonPicture.ribbons hR).superset
        (mem_image_of_mem (fun d : RibbonPoint κ (𝓡 3) Space => (tangentMap (𝓡 3) I φ d.framed,
          tangentMap (𝓡 3) I φ d.direction, d.colour)) hp)
      rw [← hR]
      exact ⟨G.smul_direction_mem hm.1 (div_pos hr hv), hm.2⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    have ht := injective_tangentMap (I := 𝓡 3) (J := I) hinj
      fun z => (hφ.bijective_mfderiv z).1
    refine ⟨?_, hrow.mem_columnBox i hw⟩
    convert hq using 1
    refine Prod.ext (Eq.trans ?_ (ht e1).symm) (Prod.ext (ht (e2.symm ▸ ?_)) ?_)
    · exact Bundle.TotalSpace.ext hpw.symm (heq_of_eq (hWP i w hw p hp hpw).symm)
    · refine Bundle.TotalSpace.ext (congrArg φ (((hdir p hp).trans hpw).symm)) (heq_of_eq ?_)
      show mfderiv (𝓡 3) I φ !₂[y i, w, 0] _ = (r / v) • mfderiv (𝓡 3) I φ _ p.direction.2
      rw [← map_smul, (hdir p hp).trans hpw]
      refine congrArg _ (PiLp.ext fun k => ?_)
      fin_cases k
      · show (r • (!₂[0, rowSign (l.get i), 0] : Space)) 0 = r / v * coord 0 p.direction
        simp [hd0]
      · show (r • (!₂[0, rowSign (l.get i), 0] : Space)) 1 = r / v * coord 1 p.direction
        have hc' : coord 1 p.direction = v * rowSign (l.get i) := by
          rw [mul_right_comm, rowSign_mul_self, one_mul]
        rw [hc', ← mul_assoc, div_mul_cancel₀ _ hv.ne']
        simp
      · show (r • (!₂[0, rowSign (l.get i), 0] : Space)) 2 = r / v * coord 2 p.direction
        simp [hd2]
    · exact hcol.symm.trans e3.symm

end IsStraightRow

end Canon.Skein

end
