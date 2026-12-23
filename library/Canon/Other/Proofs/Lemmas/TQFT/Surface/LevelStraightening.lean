import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleSegments
import Canon.Other.Proofs.Lemmas.TQFT.Surface.LevelPreserving

/-!
# Straightening a family of arcs in a product

A smooth family `A (·, s)` of arcs in a one-manifold, starting from a positive arc `A (·, 0)`, is
for small `s` obtained from that arc by a family of diffeomorphisms of the manifold which are the
identity outside a slightly longer piece of the arc. Together they form a positive diffeomorphism
of the product with a short interval preserving the second coordinate.

## Main results

* `exists_reparam`: the family of changes of parameter;
* `exists_levelStraightening`: the diffeomorphism of the product.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon.TQFT

/-- A family of changes of parameter starting at the identity, cut off to be the identity near the
ends of `[-R, R]` and unchanged on `[-b, b]`: for small values they are increasing bijections. -/
theorem exists_reparam {O : Set (ℝ × ℝ)} (hO : IsOpen O) {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v O) (hv0 : ∀ u, (u, 0) ∈ O → v (u, 0) = u) {b R : ℝ} (hb : 0 ≤ b)
    (hbR : b < R) (hsub : ∀ u ∈ Icc (-R) R, (u, (0 : ℝ)) ∈ O) :
    ∃ η > 0, ∃ b' : ℝ, b < b' ∧ b' < R ∧ Icc (-R) R ×ˢ Ioo (-η) η ⊆ O ∧ ∃ w : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ w O ∧ (∀ p, |p.1| ≤ b → w p = v p) ∧ (∀ p, b' ≤ |p.1| → w p = p.1) ∧
      ∀ s ∈ Ioo (-η) η, BijOn (fun u => w (u, s)) (Ioo (-R) R) (Ioo (-R) R) ∧
        ∀ u ∈ Icc (-R) R, 0 < deriv (fun u => w (u, s)) u := by
  obtain ⟨b', hbb', hb'R⟩ := exists_between hbR
  obtain ⟨ν, hν, -, hν0, hν1⟩ := exists_smooth_step hbb'
  set χ : ℝ → ℝ := fun u => (1 - ν u) * (1 - ν (-u))
  have hχ : ContDiff ℝ ∞ χ :=
    (contDiff_const.sub hν).mul (contDiff_const.sub (hν.comp contDiff_neg))
  set w : ℝ × ℝ → ℝ := fun p => p.1 + χ p.1 * (v p - p.1)
  have hw : ContDiffOn ℝ ∞ w O :=
    contDiff_fst.contDiffOn.add
      ((hχ.comp contDiff_fst).contDiffOn.mul (hv.sub contDiff_fst.contDiffOn))
  have hwb : ∀ p : ℝ × ℝ, |p.1| ≤ b → w p = v p := fun p hp => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 hp
    simp [w, χ, hν0 p.1 h₂, hν0 (-p.1) (by linarith)]
  have hwb' : ∀ p : ℝ × ℝ, b' ≤ |p.1| → w p = p.1 := fun p hp => by
    rcases le_abs'.1 hp with h | h
    · simp [w, χ, hν1 (-p.1) (by linarith)]
    · simp [w, χ, hν1 p.1 h]
  have hderiv : ∀ p ∈ O,
      HasDerivAt (fun u => w (u, p.2)) (fderiv ℝ w p (1, 0)) p.1 := fun p hp => by
    have hl : HasDerivAt (fun u : ℝ => (u, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hw.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun u : ℝ => (u, p.2)) p.1 hl
  set G := O ∩ (fun p => fderiv ℝ w p (1, 0)) ⁻¹' Ioi 0
  have hG : IsOpen G :=
    ((hw.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply
      continuousOn_const).isOpen_inter_preimage hO isOpen_Ioi
  have hsubG : Icc (-R) R ×ˢ ({0} : Set ℝ) ⊆ G := by
    rintro ⟨u, s⟩ ⟨hu, rfl : s = 0⟩
    refine ⟨hsub u hu, ?_⟩
    have he : (fun x => w (x, (0 : ℝ))) =ᶠ[𝓝 u] id := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hO.mem_nhds (hsub u hu))] with x hx
      simp [w, hv0 x hx]
    show 0 < fderiv ℝ w (u, 0) (1, 0)
    rw [← (hderiv _ (hsub u hu)).deriv, he.deriv_eq, deriv_id]
    exact one_pos
  obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hG hsubG
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
  have hbox : ∀ s ∈ Ioo (-η) η, ∀ u ∈ Icc (-R) R, (u, s) ∈ G := fun s hs u hu =>
    hUV ⟨hU hu, hball (by rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact abs_lt.2 hs)⟩
  refine ⟨η, hη, b', hbb', hb'R, fun p hp => (hbox p.2 hp.2 p.1 hp.1).1, w, hw, hwb, hwb',
    fun s hs => ?_⟩
  have hd : ∀ u ∈ Icc (-R) R, 0 < deriv (fun u => w (u, s)) u := fun u hu => by
    rw [(hderiv (u, s) (hbox s hs u hu).1).deriv]
    exact (hbox s hs u hu).2
  have hc : ContinuousOn (fun u => w (u, s)) (Icc (-R) R) :=
    hw.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun u hu => (hbox s hs u hu).1
  have hmono : StrictMonoOn (fun u => w (u, s)) (Icc (-R) R) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun u hu => hd u (interior_subset hu)
  have hR : -R ≤ R := by linarith
  have hl : w (-R, s) = -R := hwb' _ (by simp [abs_of_pos (hb.trans_lt hbR), hb'R.le])
  have hr : w (R, s) = R := hwb' _ (by simp [abs_of_pos (hb.trans_lt hbR), hb'R.le])
  refine ⟨⟨fun u hu => ⟨?_, ?_⟩, hmono.injOn.mono Ioo_subset_Icc_self, fun y hy => ?_⟩, hd⟩
  · rw [← hl]
    exact hmono (left_mem_Icc.2 hR) (Ioo_subset_Icc_self hu) hu.1
  · conv_rhs => rw [← hr]
    exact hmono (Ioo_subset_Icc_self hu) (right_mem_Icc.2 hR) hu.2
  · exact intermediate_value_Ioo hR hc (by rw [hl, hr]; exact hy)

/-- For small values a smooth family of arcs is straightened onto its member at zero by a positive
diffeomorphism of the product with the interval of values which preserves the value and is the
identity outside a longer piece of that arc. -/
theorem exists_levelStraightening {L : ClosedOrientedManifold 1} {R₀ η₀ : ℝ}
    {A : ℝ × ℝ → L.carrier}
    (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞ A (Ioo (-R₀) R₀ ×ˢ Ioo (-η₀) η₀))
    (hη₀ : 0 < η₀) (hJ : IsSegment L R₀ fun u => A (u, 0)) {b R : ℝ} (hb : 0 ≤ b) (hbR : b < R)
    (hR : R < R₀) :
    ∃ η > 0, η ≤ η₀ ∧ ∃ Θ : L.carrier × ℝ → L.carrier × ℝ,
      BijOn Θ (univ ×ˢ Ioo (-η) η) (univ ×ˢ Ioo (-η) η) ∧
      (∀ p, (Θ p).2 = p.2) ∧
      (∀ p ∈ univ ×ˢ Ioo (-η) η,
        IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Θ p ∧
        PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real)
          (L.orientation.prod ManifoldOrientation.real) Θ p) ∧
      (∀ p : L.carrier × ℝ, p.1 ∉ (fun u => A (u, 0)) '' Ioo (-R) R → Θ p = p) ∧
      (∀ p : L.carrier × ℝ, p.1 ∈ (fun u => A (u, 0)) '' Ioo (-R) R → p.2 ∈ Ioo (-η) η →
        (Θ p).1 ∈ (fun u => A (u, 0)) '' Ioo (-R) R) ∧
      ∀ u s, |u| ≤ b → s ∈ Ioo (-η) η → Θ (A (u, 0), s) = (A (u, s), s) := by
  set J : ℝ → L.carrier := fun u => A (u, 0)
  set I₀ : Set ℝ := Ioo (-R₀) R₀
  set D : Set (ℝ × ℝ) := I₀ ×ˢ Ioo (-η₀) η₀
  set S : Set L.carrier := J '' Ioo (-R) R
  have hne : Nonempty L.carrier := ⟨A 0⟩
  have hsubR : Icc (-R) R ⊆ I₀ := Icc_subset_Ioo (by linarith) hR
  have hsubR' : Ioo (-R) R ⊆ I₀ := Ioo_subset_Icc_self.trans hsubR
  have hpres : ∀ u ∈ I₀,
      PreservesOrientationAt ManifoldOrientation.real L.orientation J u := hJ.preserves
  have hinv : ∀ u ∈ I₀, map J (𝓝 u) = 𝓝 (J u) ∧
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (invFunOn J I₀) (J u) := fun u hu =>
    map_nhds_and_contMDiffAt_invFunOn isOpen_Ioo hJ.contMDiffOn hJ.injOn hu
      (hpres u hu).bijective
  set K := invFunOn J I₀
  have hK : ∀ u ∈ I₀, K (J u) = u := fun u hu => hJ.injOn.leftInvOn_invFunOn hu
  have hopen : ∀ T ⊆ I₀, IsOpen T → IsOpen (J '' T) := fun T hT hTo => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨u, hu, rfl⟩
    rw [← (hinv u (hT hu)).1]
    exact image_mem_map (hTo.mem_nhds hu)
  set O := D ∩ A ⁻¹' (J '' I₀)
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hO : IsOpen O :=
    hA.continuousOn.isOpen_inter_preimage hD (hopen I₀ subset_rfl isOpen_Ioo)
  have hv : ContDiffOn ℝ ∞ (K ∘ A) O := fun p hp => by
    obtain ⟨u, hu, hue⟩ := hp.2
    have h₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (K ∘ A) p :=
      (hue ▸ (hinv u hu).2).comp p (hA.contMDiffAt (hD.mem_nhds hp.1))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h₁
    exact (contMDiffAt_iff_contDiffAt.1 h₁).contDiffWithinAt
  obtain ⟨η₁, hη₁, b', hbb', hb'R, hbox, w, hw, hwb, hwb', hws⟩ :=
    exists_reparam hO hv (fun u hu => hK u hu.1.1) hb hbR
      fun u hu => ⟨⟨hsubR hu, by simpa using hη₀⟩, u, hsubR hu, rfl⟩
  set η := min η₁ η₀
  have hη : Ioo (-η) η ⊆ Ioo (-η₁) η₁ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  classical
  set h : L.carrier × ℝ → L.carrier := fun p =>
    if p.1 ∈ S then J (w (K p.1, p.2)) else p.1
  set Θ : L.carrier × ℝ → L.carrier × ℝ := fun p => (h p, p.2)
  have hin : ∀ u ∈ Ioo (-R) R, ∀ s, h (J u, s) = J (w (u, s)) := fun u hu s => by
    simp only [h, hK u (hsubR' hu)]
    exact if_pos (mem_image_of_mem J hu)
  have hid : ∀ p : L.carrier × ℝ, p.1 ∉ J '' Icc (-b') b' → h p = p.1 := fun p hp => by
    by_cases hS : p.1 ∈ S
    · obtain ⟨u, hu, hue⟩ := hS
      obtain ⟨l, s⟩ := p
      obtain rfl : J u = l := hue
      have hu' : b' ≤ |u| := by
        by_contra! hlt
        exact hp ⟨u, abs_le.1 hlt.le, rfl⟩
      rw [hin u hu s, hwb' (u, s) hu']
    · simp only [h, if_neg hS]
  have hclosed : IsClosed (J '' Icc (-b') b') :=
    ((isCompact_Icc).image_of_continuousOn (hJ.contMDiffOn.continuousOn.mono
      ((Icc_subset_Icc (neg_le_neg hb'R.le) hb'R.le).trans hsubR))).isClosed
  have hclosed_sub : J '' Icc (-b') b' ⊆ S :=
    image_mono (Icc_subset_Ioo (by linarith) hb'R)
  have hSo : IsOpen S := hopen _ hsubR' isOpen_Ioo
  have hout : ∀ p : L.carrier × ℝ, p.1 ∉ S → Θ =ᶠ[𝓝 p] id := fun p hp => by
    filter_upwards [(hclosed.isOpen_compl.preimage continuous_fst).mem_nhds
      (fun hc => hp (hclosed_sub hc))] with q hq
    exact Prod.ext (hid q hq) rfl
  have hmaps : ∀ p : L.carrier × ℝ, p.1 ∈ S → p.2 ∈ Ioo (-η) η → h p ∈ S := by
    rintro ⟨_, s⟩ ⟨u, hu, rfl⟩ hs
    rw [hin u hu s]
    exact mem_image_of_mem J ((hws s (hη hs)).1.mapsTo hu)
  have hbij : BijOn Θ (univ ×ˢ Ioo (-η) η) (univ ×ˢ Ioo (-η) η) := by
    refine ⟨fun p hp => ⟨trivial, hp.2⟩, fun p hp q hq he => ?_, fun q hq => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
      obtain ⟨l, s⟩ := p
      obtain ⟨m, t⟩ := q
      obtain rfl : s = t := h₂
      refine Prod.ext ?_ rfl
      show l = m
      by_cases hl : l ∈ S <;> by_cases hm : m ∈ S
      · obtain ⟨u, hu, rfl⟩ := hl
        obtain ⟨u', hu', rfl⟩ := hm
        simp only [Θ, hin u hu, hin u' hu'] at h₁
        have hmap := (hws s (hη hp.2)).1
        rw [hmap.injOn hu hu'
          (hJ.injOn (hsubR' (hmap.mapsTo hu)) (hsubR' (hmap.mapsTo hu')) h₁)]
      · have := hmaps (l, s) hl hp.2
        simp only [Θ, h, if_neg hm] at h₁ this
        exact absurd (h₁ ▸ this) hm
      · have := hmaps (m, s) hm hp.2
        simp only [Θ, h, if_neg hl] at h₁ this
        exact absurd (h₁ ▸ this) hl
      · simpa [Θ, h, if_neg hl, if_neg hm] using h₁
    · obtain ⟨l, s⟩ := q
      by_cases hl : l ∈ S
      · obtain ⟨v, hv', rfl⟩ := hl
        obtain ⟨u, hu, hue⟩ := (hws s (hη hq.2)).1.surjOn hv'
        exact ⟨(J u, s), ⟨trivial, hq.2⟩, Prod.ext ((hin u hu s).trans (congrArg J hue)) rfl⟩
      · exact ⟨(l, s), ⟨trivial, hq.2⟩, Prod.ext (by simp only [Θ, h, if_neg hl]) rfl⟩
  have hlocal : ∀ p ∈ (univ : Set L.carrier) ×ˢ Ioo (-η) η,
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ Θ p ∧
      PreservesOrientationAt L.orientation L.orientation (fun y => (Θ (y, p.2)).1) p.1 := by
    rintro ⟨l, s⟩ hp
    by_cases hl : l ∈ S
    · obtain ⟨u, hu, rfl⟩ := hl
      have hs := hη hp.2
      have hwu : w (u, s) ∈ I₀ := hsubR' ((hws s hs).1.mapsTo hu)
      have huO : (u, s) ∈ O := hbox ⟨Ioo_subset_Icc_self hu, hs⟩
      have hKu : K (J u) = u := hK u (hsubR' hu)
      constructor
      · have h₀ : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
            (fun q : L.carrier × ℝ => (K q.1, q.2)) (J u, s) :=
          ((hinv u (hsubR' hu)).2.comp (J u, s) contMDiffAt_fst).prodMk contMDiffAt_snd
        have h₁ : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w (u, s) := by
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact (hw.contDiffAt (hO.mem_nhds huO)).contMDiffAt
        have h₂ : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun q : L.carrier × ℝ => w (K q.1, q.2)) (J u, s) :=
          ContMDiffAt.comp (g := w) (f := fun q : L.carrier × ℝ => (K q.1, q.2)) (J u, s)
            (by rw [hKu]; exact h₁) h₀
        have h₃ : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
            (fun q : L.carrier × ℝ => J (w (K q.1, q.2))) (J u, s) :=
          ContMDiffAt.comp (g := J) (f := fun q : L.carrier × ℝ => w (K q.1, q.2)) (J u, s)
            (by rw [hKu]; exact hJ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hwu)) h₂
        refine (h₃.prodMk contMDiffAt_snd).congr_of_eventuallyEq ?_
        filter_upwards [(hSo.preimage continuous_fst).mem_nhds (mem_image_of_mem J hu)] with q hq
        exact Prod.ext (by simp only [Θ, h, if_pos (show q.1 ∈ S from hq)]) rfl
      · have hev : (fun y => (Θ (y, s)).1) =ᶠ[𝓝 (J u)] J ∘ (fun x => w (x, s)) ∘ K := by
          filter_upwards [hSo.mem_nhds (mem_image_of_mem J hu)] with y hy
          simp only [Θ, h, if_pos hy, Function.comp_apply]
        have hJs : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ J (w (u, s)) :=
          hJ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds hwu)
        have hwd : DifferentiableAt ℝ (fun x => w (x, s)) u :=
          differentiableAt_of_deriv_ne_zero ((hws s hs).2 u (Ioo_subset_Icc_self hu)).ne'
        have hJw : PreservesOrientationAt ManifoldOrientation.real L.orientation
            (J ∘ fun x => w (x, s)) u :=
          PreservesOrientationAt.comp (f := fun x => w (x, s)) (g := J) (hpres _ hwu)
            (preservesOrientationAt_line_of_deriv_pos ((hws s hs).2 u (Ioo_subset_Icc_self hu)))
            (hJs.mdifferentiableAt (by simp)) hwd.mdifferentiableAt
        have hKp : PreservesOrientationAt L.orientation ManifoldOrientation.real K (J u) :=
          (hpres u (hsubR' hu)).of_comp_right
            ((preservesOrientationAt_id _).congr (eventually_of_mem
              (isOpen_Ioo.mem_nhds (hsubR' hu)) fun x hx => hK x hx))
            ((hinv u (hsubR' hu)).2.mdifferentiableAt (by simp))
            ((hJ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds (hsubR' hu))).mdifferentiableAt
              (by simp))
        refine PreservesOrientationAt.congr ?_ hev
        refine PreservesOrientationAt.comp (f := K) (g := J ∘ fun x => w (x, s)) (hKu.symm ▸ hJw)
          hKp ?_ ((hinv u (hsubR' hu)).2.mdifferentiableAt (by simp))
        rw [hKu]
        exact (hJs.mdifferentiableAt (by simp)).comp u hwd.mdifferentiableAt
    · refine ⟨contMDiffAt_id.congr_of_eventuallyEq (hout (l, s) hl), ?_⟩
      refine (preservesOrientationAt_id l).congr ?_
      exact ((continuous_id.prodMk continuous_const).continuousAt (x := l)).eventually
        ((hout (l, s) hl).mono fun q hq => congrArg Prod.fst hq)
  have hor : ∀ p ∈ (univ : Set L.carrier) ×ˢ Ioo (-η) η,
      PreservesOrientationAt (L.orientation.prod ManifoldOrientation.real)
        (L.orientation.prod ManifoldOrientation.real) Θ p := fun p hp =>
    (preservesOrientationAt_levelPreserving_iff rfl
      ((hlocal p hp).1.mdifferentiableAt (by simp)) (χ := id)
      (Eventually.of_forall fun q => rfl) (by simp)).2 (hlocal p hp).2
  refine ⟨η, lt_min hη₁ hη₀, min_le_right _ _, Θ, hbij, fun p => rfl,
    fun p hp => ⟨isLocalDiffeomorphAt_of_injOn (isOpen_univ.prod isOpen_Ioo)
      (fun q hq => (hlocal q hq).1.contMDiffWithinAt) hbij.injOn
      (fun q hq => (hor q hq).bijective) hp, hor p hp⟩,
    fun p hp => Prod.ext (by simp only [Θ, h, if_neg hp]) rfl, hmaps, fun u s hu hs => ?_⟩
  have huR : u ∈ Ioo (-R) R := abs_lt.1 (hu.trans_lt hbR)
  refine Prod.ext ?_ rfl
  show h (J u, s) = A (u, s)
  rw [hin u huR s, hwb (u, s) hu]
  obtain ⟨v, hv', hve⟩ :=
    (hbox (show (u, s) ∈ _ from ⟨Ioo_subset_Icc_self huR, hη hs⟩)).2
  show J (K (A (u, s))) = A (u, s)
  rw [← hve, hK v hv']

end Canon.TQFT
