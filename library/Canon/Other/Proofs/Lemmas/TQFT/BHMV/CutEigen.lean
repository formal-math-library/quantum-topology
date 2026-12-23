import Canon.Other.Proofs.Lemmas.Skein.Encircling.Stack
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutBox
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutSign
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A meridian at a cut acts by a scalar modulo fewer crossings

An operator that adds meridians of a hole keeps the spans of links with at most `n` points on the
cut, as the meridian may be pushed off the cut. On a link that crosses the cut transversally in
`n` points it is `-A ^ (2n + 2) - A ^ -(2n + 2)` up to links with two crossings fewer and the same
parity: the crossings are straight lines in a box and the meridian is a loop round them.

## Main results

* `Canon.BHMVPlanar.map_fewerSpan_le_cutSpan`
* `Canon.BHMVPlanar.map_cutSpan_le`
* `Canon.BHMVPlanar.apply_sub_smul_mem_cutSpan`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

open Skein (LoopShape)
open Skein.Encircling (HoldsInBox lineSet fewerSpan axisMeridian graphPt polarPt exists_hoop
  mk_stack_sub_smul_mem graphPt_polarPt_mem)
open Skein.LineKink (Space framed)

variable {genera : List ℕ} {R : Type*} [CommRing R] {A : Rˣ} {q : Hole genera}
  {S : Finset (Hole genera)}

/-- Compact sets of space apart are separated by a smooth function with compact support. -/
lemma exists_separating {K₁ K₂ : Set Space} (h₁ : IsCompact K₁) (h₂ : IsClosed K₂)
    (hd : Disjoint K₁ K₂) : ∃ F : Space → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x, F x ∈ Icc 0 1) ∧ (∀ x ∈ K₁, F x = 1) ∧ ∀ x ∈ K₂, F x = 0 := by
  obtain ⟨f, hf0, hf1, hf⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) h₂ h₁.isClosed hd.symm
  obtain ⟨r, hr⟩ := h₁.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : Space) := ⟨max r 1, max r 1 + 1, by positivity, by linarith⟩
  refine ⟨fun x => f x * χ x, (contMDiff_iff_contDiff.1 f.contMDiff).mul χ.contDiff,
    χ.hasCompactSupport.mul_left,
    fun x => ⟨mul_nonneg (hf x).1 χ.nonneg, mul_le_one₀ (hf x).2 χ.nonneg χ.le_one⟩,
    fun x hx => ?_, fun x hx => by simp [hf0 hx]⟩
  show f x * χ x = 1
  rw [hf1 hx, χ.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall (le_max_left r 1) (hr hx))]
  simp

/-- A link is translated along the first axis by a small amount. -/
lemma exists_translated (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (a : ℝ)
    (h : ∀ x ∈ (inSpace L).image, ∀ u : ℝ, |u| ≤ |a| →
      x + u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ standardHandlebodyUnion genera) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera), L.IsIsotopic L' ∧
      (inSpace L').image =
        (fun x => x + a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) '' (inSpace L).image := by
  set e₀ : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let g : ℝ → Space → Space := fun s x => x + (Real.smoothTransition s * a) • e₀
  have hg : IsEmbeddingFamily g := by
    refine ⟨contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).smul contDiff_const), fun s => add_left_injective _, fun s x => ?_, ?_⟩
    · rw [fderiv_add_const, fderiv_fun_id]; exact injective_id
    · funext x; simp [g, Real.smoothTransition.zero_of_nonpos le_rfl]
  obtain ⟨L', hL', hiso⟩ := exists_moved L hg fun s => by
    rintro _ ⟨x, hx, rfl⟩
    refine h x hx _ ?_
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one s)
  refine ⟨L', hiso, ?_⟩
  rw [hL', FramedLink.image_map]
  exact image_congr fun x _ => by simp [g]

/-- The vectors of links that are as a given one outside a box across a cut and meet some level of
the box in fewer points are in the span of fewer crossings of the cut. -/
theorem map_fewerSpan_le_cutSpan (B : CutBox q S)
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)}
    {C : Set (TangentBundle (𝓡 3) (standardHandlebodyUnion genera))} {Q : Set (Space × Space)}
    (hC : HoldsInBox B.chart C Q L)
    (hnear : ∀ x ∈ (inSpace L).image, |x 0 - holeX q.1 q.2| < B.ε → 0 ≤ x 1 →
      x 2 - 2 * (q.1 : ℝ) ∈ Icc (0 : ℝ) 1 → x ∈ B.spaceChart '' Skein.modelBox)
    (hmargin : ∀ x ∈ (inSpace L).image, ∀ y, dist y x ≤ B.ε →
      y ∈ standardHandlebodyUnion genera ∧ ∀ p ∈ S, y ∉ cutPlane p.1 p.2) (n : ℕ) :
    (fewerSpan (standardHandlebodyOrientation genera) R A B.chart C n).map
        (Submodule.mkQ _ : _ →ₗ[R] bhmvStateSpace R A genera) ≤
      cutSpan q R A S (n - 2) (L.windingSign (holeAngle q)) := by
  rw [fewerSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨M, ⟨hMout, c, hc, hcard⟩, rfl⟩, rfl⟩
  set e₀ : Space := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have himg : M.image \ B.chart '' Skein.modelBox = L.image \ B.chart '' Skein.modelBox := by
    have key : ∀ N : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
        {z ∈ N.support | z.proj ∉ B.chart '' Skein.modelBox} = C →
          N.image \ B.chart '' Skein.modelBox = TotalSpace.proj '' C := fun N hN => by
      rw [← hN]
      ext x
      simp only [FramedLink.image, mem_sdiff, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩; exact ⟨z, ⟨hz, hx⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hx⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, hx⟩
    rw [key M hMout, key L hC.support_outside]
  -- where the points of the link may go
  have hout : ∀ x ∈ (inSpace M).image, x ∈ B.spaceChart '' Skein.modelBox ∨
      x ∈ (inSpace L).image ∧ x ∉ B.spaceChart '' Skein.modelBox := by
    rw [inSpace, inSpace, FramedLink.image_map, FramedLink.image_map]
    rintro _ ⟨x, hx, rfl⟩
    by_cases h : x ∈ B.chart '' Skein.modelBox
    · obtain ⟨p, hp, rfl⟩ := h
      exact .inl ⟨p, hp, rfl⟩
    · refine .inr ⟨mem_image_of_mem _ (himg.subset ⟨hx, h⟩).1, ?_⟩
      rintro ⟨p, hp, e⟩
      exact h ⟨p, hp, Subtype.ext e⟩
  have hroom : ∀ x ∈ (inSpace M).image, ∀ u : ℝ, |u| ≤ B.ε →
      x + u • e₀ ∈ standardHandlebodyUnion genera ∧ ∀ p ∈ S, x + u • e₀ ∉ cutPlane p.1 p.2 := by
    intro x hx u hu
    rcases hout x hx with ⟨p, hp, rfl⟩ | ⟨hxL, -⟩
    · have hco : B.spaceChart p + u • e₀ =
          !₂[holeX q.1 q.2 + B.ε * p 1 + u, B.mid - B.a * p 0, B.zm + B.b * p 2] := by
        rw [show B.spaceChart p = _ from cutChart_of_mem q B.mid B.a B.zm B.b B.ε hp]
        ext i; fin_cases i <;> simp [e₀]
      have hp' := fun i => abs_lt.1 (hp i)
      obtain ⟨hu1, hu2⟩ := abs_le.1 hu
      rw [hco]
      refine B.room _ ?_ ?_ ?_
      · show |holeX q.1 q.2 + B.ε * p 1 + u - holeX q.1 q.2| ≤ 4 * B.ε
        rw [abs_le]; constructor <;> nlinarith [(hp' 1).1, (hp' 1).2, B.ε_pos]
      · show |B.mid - B.a * p 0 - B.mid| ≤ 4 * B.a
        rw [abs_le]; constructor <;> nlinarith [(hp' 0).1, (hp' 0).2, B.a_pos]
      · show |B.zm + B.b * p 2 - B.zm| ≤ 4 * B.b
        rw [abs_le]; constructor <;> nlinarith [(hp' 2).1, (hp' 2).2, B.b_pos]
    · exact hmargin x hxL _ (by simpa [dist_eq_norm, norm_smul, he₀] using hu)
  have hεc : |-(B.ε * c)| ≤ B.ε := by
    rw [abs_neg, abs_mul, abs_of_pos B.ε_pos]
    exact mul_le_of_le_one_right B.ε_pos.le hc.le
  obtain ⟨M', hiso, hM'⟩ := exists_translated M (-(B.ε * c)) fun x hx u hu =>
    (hroom x hx u (hu.trans hεc)).1
  refine Submodule.subset_span ⟨M', ⟨fun p hp => ?_, ?_, ?_⟩, congrArg Submodule.Quotient.mk
    (SkeinModule.mk_eq_mk_of_isIsotopic (.symm _ _ hiso))⟩
  · rw [hM', disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hroom x hx _ hεc).2 p hp
  · have hsub : (inSpace M').image ∩ cutPlane q.1 q.2 ⊆
        (fun p => B.spaceChart p + (-(B.ε * c)) • e₀) ''
          {p ∈ Skein.modelBox | p 1 = c ∧ B.chart p ∈ M.image} := by
      rw [hM']
      rintro _ ⟨⟨x, hx, rfl⟩, h0, h1, h2⟩
      simp at h0 h1 h2
      rcases hout x hx with ⟨p, hp, rfl⟩ | ⟨hxL, hxB⟩
      · refine ⟨p, ⟨hp, ?_, ?_⟩, rfl⟩
        · rw [show B.spaceChart p = _ from cutChart_of_mem q B.mid B.a B.zm B.b B.ε hp] at h0
          simp at h0
          exact mul_left_cancel₀ B.ε_pos.ne' (by linarith)
        · rw [inSpace, FramedLink.image_map] at hx
          obtain ⟨y, hy, e⟩ := hx
          exact (show B.chart p = y from Subtype.ext e.symm) ▸ hy
      · refine absurd (hnear x hxL ?_ (by linarith) ⟨by linarith [h2.1], h2.2.le⟩) hxB
        rw [show x 0 - holeX q.1 q.2 = B.ε * c by linarith, abs_mul, abs_of_pos B.ε_pos]
        exact mul_lt_of_lt_one_right B.ε_pos hc
    refine ((encard_le_encard hsub).trans (encard_image_le _ _)).trans ?_
    generalize ({p ∈ Skein.modelBox | p 1 = c ∧ B.chart p ∈ M.image} : Set Space).encard = m
      at hcard ⊢
    induction m using ENat.recTopCoe with
    | top => simp at hcard
    | coe m =>
      norm_cast at hcard ⊢
      omega
  · rw [← FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso]
    exact FramedLink.windingSign_eq_of_sdiff_eq B.isPositiveEmbedding_chart
      (mdifferentiable_holeAngle q) himg

/-- A link in the cut through a hole has winding sign one round it. -/
lemma windingSign_of_subset_cutPlane (N : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (h : (inSpace N).image ⊆ cutPlane q.1 q.2) : N.windingSign (holeAngle q) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  have e : (fun t => holeAngle q (N.curve i t)) = fun _ => upPoint := funext fun t =>
    (holeAngle_eq_upPoint_iff q _).2 (h (by
      rw [inSpace, FramedLink.image_map]
      exact mem_image_of_mem _ (N.proj_band_mem_image i t)))
  rw [e, loopSign_eq_negOnePow (hasLogShift_of_angle (θ := fun _ => Complex.arg upPoint) (k := 0)
    continuous_const (fun _ => Circle.exp_arg _) fun _ => by simp)]
  exact Int.negOnePow_zero

/-- An operator that adds meridians keeps the spans of few crossings of its cut. -/
theorem map_cutSpan_le (hq : q ∉ S) {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : (meridianKind q.1 q.2).Adds T) (n : ℕ) (s : ℤˣ) :
    (cutSpan q R A S n s).map T ≤ cutSpan q R A S n s := by
  rw [cutSpan, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨L, ⟨hS, hn, hs⟩, rfl⟩, rfl⟩
  obtain ⟨S₀, hS₀, hav⟩ := (meridianKind q.1 q.2).exists_avoids
    (FramedLink.isCompact_image (inSpace L)) (image_inSpace_subset L)
  obtain ⟨L₁, hL₁, hTL⟩ := hT L S₀ hS₀ hav
  obtain ⟨G, hG⟩ := exists_inSpace_eq (genera := genera)
    (K := (meridianKind q.1 q.2).link S₀) (by
      rw [LoopKind.image_link]; exact (meridianKind q.1 q.2).image_subset hS₀)
  set loop := turnAxes '' S₀.curve
  have hloop : loop ⊆ cutPlane q.1 q.2 := fun x hx => (mem_union_of_cut hS₀ hx).2
  have hdl : Disjoint loop (inSpace L).image := (meridianKind q.1 q.2).disjoint hS₀ hav
  have himg₁ : (inSpace L₁).image = loop ∪ (inSpace L).image := by
    rw [FramedLink.image, hL₁, image_union, LoopKind.proj_support]
    rfl
  have hGL : Disjoint G.image L.image := by
    rw [← disjoint_image_iff Subtype.val_injective]
    have eG : Subtype.val '' G.image = (inSpace G).image := by rw [inSpace, FramedLink.image_map]
    have eL : Subtype.val '' L.image = (inSpace L).image := by rw [inSpace, FramedLink.image_map]
    rw [eG, eL, hG, LoopKind.image_link]
    exact hdl
  have hiso₁ : L₁.IsIsotopic (G.union L hGL) := FramedLink.isIsotopic_of_support_eq
    ((injective_tangentMap Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation
        genera).injective_mfderiv).image_injective (by
          rw [FramedLink.support_union, image_union]
          have hG' : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion genera → Space)
              '' G.support = (meridianKind q.1 q.2).support S₀ := by
            rw [← LoopKind.support_link, ← hG, inSpace, FramedLink.support_map]
          rw [hG']
          rw [inSpace, FramedLink.support_map, inSpace, FramedLink.support_map] at hL₁
          exact hL₁))
  have hS₁ : MissesCuts S (inSpace L₁) := fun p hp => by
    rw [himg₁, disjoint_union_left]
    refine ⟨disjoint_left.2 fun x hx hxp => ?_, hS p hp⟩
    exact notMem_nearHole_of_mem_cutPlane (k := q.1) (j := q.2)
      (fun e => hq (by rwa [show p = q from e] at hp)) hxp
      ⟨by rw [(hloop hx).1, sub_self, abs_zero]; norm_num, (hloop hx).2.2⟩
  obtain ⟨δ, hδ, hmar⟩ := exists_displacement_margin L₁ hS₁
  have hloopc : IsCompact loop := by
    show IsCompact ((meridianKind q.1 q.2).toFun '' S₀.curve)
    rw [← LoopKind.image_link]
    exact FramedLink.isCompact_image _
  obtain ⟨F, hF, hFc, -, hF1, hF0⟩ :=
    exists_separating hloopc (FramedLink.isCompact_image (inSpace L)).isClosed hdl
  obtain ⟨ε, g, hε, hg, hd, hg1⟩ := exists_shiftFamily hF hFc hδ
  obtain ⟨L₂, hL₂, hiso₂⟩ := exists_moved L₁ hg fun s => by
    rintro _ ⟨x, hx, rfl⟩; exact (hmar x hx _ (hd s x)).1
  refine Submodule.subset_span ⟨L₂, ⟨fun p hp => ?_, ?_, ?_⟩, ?_⟩
  · rw [hL₂, FramedLink.image_map, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hmar x hx _ (hd 1 x)).2 p hp
  · refine (encard_le_encard ?_).trans hn
    rw [hL₂, FramedLink.image_map, himg₁]
    rintro _ ⟨⟨x, hx | hx, rfl⟩, hmem⟩
    · have := hmem.1
      change g 1 x 0 = _ at this
      exfalso
      have e := (hloop hx).1
      rw [show g 1 x = _ from hg1 x, hF1 x hx] at this
      simp at this
      linarith
    · have e : g 1 x = x := by rw [hg1, hF0 x hx]; simp
      change g 1 x ∈ (inSpace L).image ∩ _
      change g 1 x ∈ _ at hmem
      exact ⟨e.symm ▸ hx, hmem⟩
  · rw [← FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso₂,
      FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso₁,
      FramedLink.windingSign_union, hs, windingSign_of_subset_cutPlane, one_mul]
    rw [hG, LoopKind.image_link]
    exact hloop
  · rw [hTL]
    exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic (.symm _ _ hiso₂))

/-- The shape of the meridian round the lines of a box. -/
def CutBox.meridianShape (B : CutBox q S) : LoopShape where
  fst u := B.mid + 3 * B.a / 4 * u
  snd u := B.zm + 3 * B.b / 4 * u
  height := holeX q.1 q.2
  contDiff_fst := contDiff_const.add (contDiff_const.mul contDiff_id)
  contDiff_snd := contDiff_const.add (contDiff_const.mul contDiff_id)
  deriv_fst_pos x := by simp [B.a_pos]
  deriv_snd_pos x := by simp [B.b_pos]

lemma CutBox.isCutShape_meridianShape (B : CutBox q S) :
    IsCutShape q.1 q.2 B.meridianShape := by
  refine ⟨rfl, fun t ht => ?_⟩
  have ha := B.a_pos
  have hb := B.b_pos
  have h1 : 1 < B.mid + 3 * B.a / 4 * t := by nlinarith [ht.1, B.lo]
  have hband : B.zm + 3 * B.b / 4 * t - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [ht.1, B.band.1.1], by nlinarith [ht.2, B.band.2.2]⟩
  refine ⟨h1, ?_, hband⟩
  obtain ⟨hU, -⟩ := B.room !₂[holeX q.1 q.2, B.mid + 3 * B.a / 4 * t, B.zm + 3 * B.b / 4 * t]
    (by simp [B.ε_pos.le])
    (by rw [abs_le]; simp; constructor <;> nlinarith [ht.1, ht.2])
    (by rw [abs_le]; simp; constructor <;> nlinarith [ht.1, ht.2])
  obtain ⟨k', hR, -, hz⟩ := mem_standardHandlebodyUnion.1 hU
  have hk : k' = q.1 := by
    simp at hz
    have e1 : ((k' : ℕ) : ℝ) < (q.1 : ℕ) + 1 := by linarith [hz.1, hband.2]
    have e2 : ((q.1 : ℕ) : ℝ) < (k' : ℕ) + 1 := by linarith [hz.2, hband.1]
    exact Fin.ext (by norm_cast at e1 e2; omega)
  subst hk
  rw [planeCoord_apply, Complex.norm_eq_sqrt_sq_add_sq] at hR
  have := (Real.sqrt_lt' (by positivity)).1 hR
  simpa [CutBox.meridianShape] using this

lemma CutBox.image_meridianShape (B : CutBox q S) :
    turnAxes '' B.meridianShape.curve =
      range fun t => B.spaceChart (graphPt (polarPt (3 / 4) t) 0) := by
  have key : ∀ t, B.spaceChart (graphPt (polarPt (3 / 4) t) 0) =
      !₂[holeX q.1 q.2, B.mid - B.a * (3 / 4 * Real.cos t),
        B.zm + B.b * -(3 / 4 * Real.sin t)] := fun t => by
    rw [show B.spaceChart = cutChart q B.mid B.a B.zm B.b B.ε from rfl,
      cutChart_of_mem q B.mid B.a B.zm B.b B.ε (graphPt_polarPt_mem (by norm_num) t)]
    simp [graphPt, polarPt]
  ext x
  constructor
  · rintro ⟨p, ⟨u, v, huv, p0, p1, p2⟩, rfl⟩
    set z : ℂ := ⟨-u, -v⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]; simpa [z] using huv
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    refine ⟨Complex.arg z, ?_⟩
    show B.spaceChart _ = _
    rw [key, Complex.cos_arg hz0, Complex.sin_arg, hz]
    ext i
    fin_cases i <;> simp [z, p0, p1, p2, CutBox.meridianShape] <;> ring
  · rintro ⟨t, rfl⟩
    refine ⟨!₂[B.mid + 3 * B.a / 4 * -Real.cos t, B.zm + 3 * B.b / 4 * -Real.sin t,
      holeX q.1 q.2], ⟨-Real.cos t, -Real.sin t, by rw [neg_sq, neg_sq, Real.cos_sq_add_sin_sq],
        by simp [CutBox.meridianShape], by simp [CutBox.meridianShape],
        by simp [CutBox.meridianShape]⟩, ?_⟩
    show _ = B.spaceChart _
    rw [key]
    ext i
    fin_cases i <;> simp <;> ring

/-- An operator that adds meridians is a scalar on a link that crosses the cut in `n` points, up
to links with two crossings fewer of the same parity. -/
theorem apply_sub_smul_mem_cutSpan {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : (meridianKind q.1 q.2).Adds T) (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (hS : MissesCuts S (inSpace L)) (ht : IsTransversalAt q (inSpace L)) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : ((inSpace L).image ∩ cutPlane q.1 q.2).encard = n) :
    T (bhmvStateSpace.vector R A L) -
        (-(A : R) ^ (2 * n + 2) - ((A⁻¹ : Rˣ) : R) ^ (2 * n + 2)) •
          bhmvStateSpace.vector R A L ∈
      cutSpan q R A S (n - 2) (L.windingSign (holeAngle q)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set X : Finset ℝ := (Finset.range m).image fun i : ℕ => -(((i : ℝ) + 1) / (2 * ((m : ℝ) + 1)))
  have hX : ∀ x ∈ X, x ∈ Ioo (-(1 / 2) : ℝ) 0 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have hi' : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hi
    have hpos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
    refine ⟨?_, neg_lt_zero.2 (by positivity)⟩
    rw [neg_lt_neg_iff, div_lt_iff₀ hpos]
    linarith
  have hXc : X.card = m := by
    rw [Finset.card_image_of_injective _ fun i j e => ?_, Finset.card_range]
    have : (i : ℝ) = j := by
      have hne : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
      field_simp at e
      linarith
    exact_mod_cast this
  obtain ⟨L', B, C, hiso, hS', hC, hnear, hmargin⟩ :=
    exists_cutBox L hS ht hX (by rw [hn, hXc]; rfl)
  have hvec : bhmvStateSpace.vector R A L = bhmvStateSpace.vector R A L' :=
    congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hiso)
  rw [hvec, FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso]
  have hav : Encloses q.1 q.2 B.meridianShape (inSpace L').image := by
    intro x hx h0 h1 h2
    obtain ⟨p, hp, rfl⟩ := hnear x hx (by rw [h0, sub_self, abs_zero]; exact B.ε_pos)
      (by linarith) (Ioo_subset_Icc_self h2)
    rw [inSpace, FramedLink.image_map] at hx
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := hx
    obtain ⟨v, ⟨hp0, hp2, -⟩, -⟩ :=
      hC.mem_of_proj B.isPositiveEmbedding_chart.1.injective hz hp (Subtype.ext e)
    have hr : p 0 ∈ Ioc (-(1 / 2) : ℝ) 0 := by
      rcases Finset.mem_insert.1 hp0 with e' | e'
      · rw [e']; norm_num
      · exact Ioo_subset_Ioc_self (hX _ e')
    have ha := B.a_pos
    have hb := B.b_pos
    rw [show B.spaceChart p = _ from cutChart_of_mem q B.mid B.a B.zm B.b B.ε hp]
    simp only [CutBox.meridianShape]
    simp
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hr.1, hr.2]
  obtain ⟨L₁, hL₁, hTL⟩ := hT L' B.meridianShape B.isCutShape_meridianShape hav
  have hcirc : ∀ t, graphPt (polarPt (3 / 4) t) 0 ∉ Prod.fst '' lineSet (insert 0 X) := by
    rintro t ⟨v, ⟨h0, h2, -⟩, e⟩
    rw [e] at h0 h2
    simp [graphPt, polarPt] at h0 h2
    rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with hc | hc <;> rw [hc] at h0 <;>
      rcases h0 with h0 | h0 <;>
      first | linarith | linarith [(hX _ h0).1, (hX _ h0).2]
  have hφ := B.isPositiveEmbedding_chart
  obtain ⟨La, -, hLa, -, -⟩ := exists_hoop hφ.2.1 hφ.1.injective
    (fun p => (hφ.bijective_mfderiv p).injective) hC (by norm_num : |(0 : ℝ)| < 1) hcirc
  have hmain := mk_stack_sub_smul_mem (R := R) (L := La) hφ A hX (T := {(0 : ℝ)})
    (fun τ hτ => by rw [Finset.mem_singleton.1 hτ]; norm_num) (by simpa using hLa) hC
    (n := m + 1) (by rw [hXc])
  rw [Finset.card_singleton, pow_one] at hmain
  -- the loop of the operator is the axially framed loop of the box with another length of framing
  set loop := turnAxes '' B.meridianShape.curve
  obtain ⟨F, hF, -, hF01, hF1, hF0⟩ := exists_separating
    (show IsCompact ((meridianKind q.1 q.2).toFun '' B.meridianShape.curve) by
      rw [← LoopKind.image_link]
      exact FramedLink.isCompact_image _)
    (FramedLink.isCompact_image (inSpace L')).isClosed
    ((meridianKind q.1 q.2).disjoint B.isCutShape_meridianShape hav)
  have hρ : ∀ x, 0 < 1 + (B.ε⁻¹ - 1) * F x := fun x => by
    obtain ⟨h0, h1⟩ := hF01 x
    have hi : 0 < B.ε⁻¹ := inv_pos.2 B.ε_pos
    rcases h1.eq_or_lt with e | e
    · rw [e]; linarith
    · nlinarith
  set val' : TangentBundle (𝓡 3) (standardHandlebodyUnion genera) → TangentBundle (𝓡 3) Space :=
    tangentMap (𝓡 3) (𝓡 3) Subtype.val
  obtain ⟨Ls, hisos, hLs⟩ := La.exists_isIsotopic_scale
    (ρ := fun z => 1 + (B.ε⁻¹ - 1) * F (z.proj : Space))
    (fun i => contDiff_const.add (contDiff_const.mul
      (hF.comp ((inSpace La).contMDiff_curve i).contDiff)))
    fun z _ => hρ _
  have hval := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3) Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv
  have hloopF : ∀ t, (val' (framed (𝓡 3) B.chart (graphPt (polarPt (3 / 4) t) 0, graphPt 0 1))) =
      (⟨B.spaceChart (graphPt (polarPt (3 / 4) t) 0), !₂[B.ε, 0, 0]⟩ :
        TangentBundle (𝓡 3) Space) := fun t => by
    rw [show val' _ = _ from B.tangentMap_val_framed _]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (cutChart q B.mid B.a B.zm B.b B.ε)
      (graphPt (polarPt (3 / 4) t) 0) (graphPt 0 1) = _
    rw [mfderiv_eq_fderiv]
    refine (fderiv_cutChart q B.mid B.a B.zm B.b B.ε _ _).trans ?_
    ext i
    fin_cases i <;> simp [graphPt, Skein.Torus.deriv_squash_eq_one]
  have hκ : (meridianKind q.1 q.2).support B.meridianShape =
      (fun x => (⟨x, !₂[1, 0, 0]⟩ : TangentBundle (𝓡 3) Space)) '' loop := by
    rw [LoopKind.support, image_image, image_image]
    refine image_congr fun x _ => TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) turnAxes x _ = _
    rw [mfderiv_eq_fderiv, turnAxes.fderiv]
    show turnAxes _ = _
    ext i
    fin_cases i <;> simp [Skein.Closure.lift]
  have himg : loop = range fun t => B.spaceChart (graphPt (polarPt (3 / 4) t) 0) :=
    B.image_meridianShape
  have hsame : L₁.IsIsotopic Ls := by
    refine FramedLink.isIsotopic_of_support_eq (hval.image_injective ?_)
    rw [inSpace, FramedLink.support_map, inSpace, FramedLink.support_map] at hL₁
    show val' '' L₁.support = val' '' Ls.support
    rw [hL₁, hLs, image_image, hLa.2, image_union, hC.2, image_union, hκ]
    have hz : ∀ z ∈ C ∪ framed (𝓡 3) B.chart '' Skein.Encircling.inBox (lineSet (insert 0 X)),
        val' ⟨z.proj, (1 + (B.ε⁻¹ - 1) * F (z.proj : Space)) • z.2⟩ = val' z := fun z hz => by
      rw [hF0 _ (by
        rw [inSpace, FramedLink.image_map]
        exact mem_image_of_mem _ (mem_image_of_mem _ (hC.2.superset hz)))]
      simp
    have hbox : Skein.Encircling.inBox (lineSet (insert 0 X) ∪ axisMeridian 0) =
        Skein.Encircling.inBox (lineSet (insert 0 X)) ∪ axisMeridian 0 := by
      ext v
      refine ⟨fun ⟨h, hb⟩ => h.imp (⟨·, hb⟩) id, fun h => h.elim (fun h => ⟨.inl h.1, h.2⟩) ?_⟩
      rintro ⟨t, rfl⟩
      exact ⟨.inr ⟨t, rfl⟩, graphPt_polarPt_mem (by norm_num) t⟩
    rw [hbox, image_union, image_union]
    refine (union_comm _ _).trans ?_
    rw [← union_assoc]
    refine congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (image_congr fun z h => (hz z (.inl h)).symm)
      (image_congr fun z h => (hz z (.inr h)).symm)) ?_
    rw [axisMeridian, himg, ← range_comp, ← range_comp, ← range_comp]
    refine congrArg range ?_
    funext t
    have e := hloopF t
    show _ = val' _
    have hF' : F ((framed (𝓡 3) B.chart
        (graphPt (polarPt (3 / 4) t) 0, graphPt 0 1)).proj : Space) = 1 :=
      hF1 _ (himg.superset ⟨t, rfl⟩)
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show (!₂[1, 0, 0] : Space) = mfderiv (𝓡 3) (𝓡 3) Subtype.val _
      ((1 + (B.ε⁻¹ - 1) * F _) • (framed (𝓡 3) B.chart
        (graphPt (polarPt (3 / 4) t) 0, graphPt 0 1)).2)
    rw [map_smul]
    have e2 : (val' (framed (𝓡 3) B.chart
        (graphPt (polarPt (3 / 4) t) 0, graphPt 0 1))).2 = (!₂[B.ε, 0, 0] : Space) := by rw [e]
    refine Eq.trans ?_ (congrArg₂ (fun (r : ℝ) (v : Space) => (1 + (B.ε⁻¹ - 1) * r) • v)
      hF'.symm e2.symm)
    ext i
    fin_cases i <;> simp [B.ε_pos.ne']
  have hTv : T (bhmvStateSpace.vector R A L') = bhmvStateSpace.vector R A La := by
    rw [hTL]
    exact congrArg Submodule.Quotient.mk
      (SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _ hsame (.symm _ _ hisos)))
  rw [hTv]
  exact map_fewerSpan_le_cutSpan B hC hnear hmargin (m + 1)
    ⟨_, hmain, by simp [bhmvStateSpace.vector]⟩

end Canon.BHMVPlanar
