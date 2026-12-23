import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.BandCoord
import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.OpenFace
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CrosscutPush

/-!
# Moving an innermost returning arc across an edge

An arc in a face with both ends on one side, such that a given closed set meets the part of the
side between them at most in these ends and reaches the frontier of the face without meeting the
arc, is moved across the edge by an ambient isotopy: first toward the side inside the face, then
down in a band along the edge. The isotopy makes no new intersection with any edge.

## Main results

* `Canon.IdealTriangulation.exists_family_move_across`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- A face carries open subsets of the open triangle to open sets. -/
lemma isOpen_face_image (f : Fin T.numFaces) {U : Set EuclideanPlane} (hU : IsOpen U)
    (hUi : U ⊆ stdTriangleInterior) : IsOpen (T.face f '' U) := by
  have hK : IsClosed (T.face f '' (stdTriangle \ U)) :=
    ((isCompact_stdTriangle.diff hU).image_of_continuousOn
      ((T.face_continuousOn f).mono sdiff_subset)).isClosed
  convert (T.isOpen_openFace f).sdiff hK using 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, hUi hz, rfl⟩, ?_⟩
    rintro ⟨w, ⟨hw, hwU⟩, e⟩
    exact hwU ((T.eq_of_face_eq_interior hw (hUi hz) e).2 ▸ hz)
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    by_contra hn
    exact h ⟨z, ⟨stdTriangleInterior_subset hz, fun hzU => hn ⟨z, hzU, rfl⟩⟩, rfl⟩

/-- The inverse of a face is continuous on the open face. -/
lemma continuousOn_invFunOn_face (f : Fin T.numFaces) :
    ContinuousOn (invFunOn (T.face f) stdTriangleInterior) (T.openFace f) := by
  refine (continuousOn_open_iff (T.isOpen_openFace f)).2 fun U hU => ?_
  have e : T.openFace f ∩ invFunOn (T.face f) stdTriangleInterior ⁻¹' U =
      T.face f '' (stdTriangleInterior ∩ U) := by
    ext x
    constructor
    · rintro ⟨hx, hxU⟩
      exact ⟨_, ⟨invFunOn_mem hx, hxU⟩, invFunOn_eq hx⟩
    · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hz,
        by rwa [mem_preimage, (T.face_injOn f).leftInvOn_invFunOn hz]⟩
  rw [e]
  exact T.isOpen_face_image f (SmoothDisc.isOpen_stdTriangleInterior.inter hU) inter_subset_left

/-- A smooth plane in the open triangle in `ℂ` gives one in the open face. -/
lemma exists_plane_in_face (f : Fin T.numFaces) {ψ : ℝ × ℝ → ℂ} (ho : IsOpenEmbedding ψ)
    (hs : ContDiff ℝ ∞ ψ) (hd : ∀ p, Bijective (fderiv ℝ ψ p))
    (hr : range ψ ⊆ complexTriangleInterior) :
    ∃ Ψ : ℝ × ℝ → S.punctured, IsOpenEmbedding Ψ ∧ ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ ∧
      (∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ p)) ∧
      ∀ p, (Ψ p : S.carrier) = T.face f (planeToComplex.symm (ψ p)) := by
  set χ : ℝ × ℝ → EuclideanPlane := fun p => planeToComplex.symm (ψ p)
  have hint : ∀ p, χ p ∈ stdTriangleInterior := fun p => by
    obtain ⟨z, hz, e⟩ := hr (mem_range_self p)
    show planeToComplex.symm (ψ p) ∈ stdTriangleInterior
    rwa [← e, planeToComplex.symm_apply_apply]
  have hχs : ContDiff ℝ ∞ χ := planeToComplex.symm.contDiff.comp hs
  have hχo : IsOpenEmbedding χ := planeToComplex.symm.toHomeomorph.isOpenEmbedding.comp ho
  have hFs : ∀ p, ContMDiffAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ (T.face f) (χ p) := fun p =>
    (T.face_contMDiffOn f).contMDiffAt
      (SmoothDisc.isOpen_stdTriangleInterior.mem_nhds (hint p))
  set Ψ : ℝ × ℝ → S.punctured := fun p => ⟨T.face f (χ p), T.notMem_marked f _ (hint p)⟩
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ fun p => T.face f (χ p) := fun p =>
    (hFs p).comp p (hχs.contMDiff p)
  have hΨs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ Ψ := fun p =>
    (ContMDiffAt.subtypeVal_comp_iff _ _ p).1 (hv p)
  refine ⟨Ψ, .of_comp _ S.punctured.isOpen.isOpenEmbedding_subtypeVal ?_, hΨs, fun p => ?_,
    fun p => rfl⟩
  · refine .of_continuous_injective_isOpenMap hv.continuous (fun p q h => hχo.injective
      (T.face_injOn f (hint p) (hint q) h)) fun U hU => ?_
    have e : (fun p => T.face f (χ p)) '' U = T.face f '' (χ '' U) := (image_image _ _ _).symm
    have h := T.isOpen_face_image f (hχo.isOpenMap U hU) (image_subset_iff.2 fun p _ => hint p)
    rw [← e] at h
    exact h
  · set D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) Ψ p
    set M : EuclideanPlane →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (T.face f) (χ p)
    have hM : Injective M := MarkedSurface.injective_of_isPositiveFrame (A := M.toLinearMap)
      (u := EuclideanSpace.single 0 1) (v := EuclideanSpace.single 1 1)
      (fun w => ⟨w 0, w 1, by ext i; fin_cases i <;> simp⟩) (T.face_positive f _ (hint p))
    have hc : HasFDerivAt χ (planeToComplex.symm.toContinuousLinearMap.comp (fderiv ℝ ψ p)) p :=
      planeToComplex.symm.hasFDerivAt.comp p ((hs.differentiable (by simp)) p).hasFDerivAt
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => T.face f (χ q)) p
        (M.comp (planeToComplex.symm.toContinuousLinearMap.comp (fderiv ℝ ψ p))) :=
      ((hFs p).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hc.hasMFDerivAt
    have h2 := mfderiv_comp p (g := (Subtype.val : S.punctured → S.carrier))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hΨs p).mdifferentiableAt (by simp))
    rw [show (Subtype.val : S.punctured → S.carrier) ∘ Ψ = fun q => T.face f (χ q) from rfl,
      h1.mfderiv] at h2
    have hD : Injective D := fun v w h => by
      refine (hd p).1 (planeToComplex.symm.injective (hM ?_))
      have e := fun u => DFunLike.congr_fun h2 u
      refine (e v).trans (Eq.trans ?_ (e w).symm)
      exact congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : S.punctured → S.carrier) (Ψ p)) h
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp)).1 hD⟩

/-- In the triangle the coordinates of the points near a side put them in the sector along it. -/
lemma exists_isOpen_inter_interior_subset_sector {k : Fin 3} {z : EuclideanPlane}
    (hz : z ∈ stdTriangleSide k) :
    ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ stdTriangleInterior ⊆ stdTriangleSector k := by
  refine ⟨{w | stdTriangleCoord (k + 2) w < stdTriangleCoord k w ∧
      stdTriangleCoord (k + 2) w < stdTriangleCoord (k + 1) w},
    (isOpen_lt (continuous_stdTriangleCoord _) (continuous_stdTriangleCoord _)).inter
      (isOpen_lt (continuous_stdTriangleCoord _) (continuous_stdTriangleCoord _)), ?_,
    fun w hw => ⟨hw.2, hw.1⟩⟩
  obtain ⟨θ, ⟨h₀, h₁⟩, rfl⟩ := (sidePath_image k).symm.subset hz
  simp only [mem_ofPred_eq, stdTriangleCoord_sidePath]
  fin_cases k <;> simp [Fin.add_def] <;> constructor <;> linarith

/-- An arc in a face with both ends on one side is moved across the edge by an ambient isotopy,
if a closed set `X` off the arc meets the part of the side between the ends at most in them, from
below, and each of its points in the open face is joined in it to a point outside. The moved arc
and the moved set then meet the edges only in fixed points of `X` other than the ends, near which
the isotopy ends at the identity, and all points outside the face and the band stay still. -/
theorem exists_family_move_across {p : Fin T.numFaces × Fin 3} (B : T.SideBand p)
    {a : ℝ → S.punctured} (ha : ContinuousOn a (Icc 0 1)) (hai : InjOn a (Icc 0 1)) {sP sQ : ℝ}
    (h0 : a 0 = B.toPunctured (sP, 0)) (h1 : a 1 = B.toPunctured (sQ, 0))
    (hin : MapsTo (fun t => (a t : S.carrier)) (Ioo 0 1) (T.openFace p.1))
    (h0' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ w : ℝ × ℝ, 0 < w.2 ∧ a t = B.toPunctured w)
    (h1' : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∃ w : ℝ × ℝ, 0 < w.2 ∧ a t = B.toPunctured w)
    {X : Set S.punctured} (hX : IsClosed X) (hXa : Disjoint X (a '' Ioo 0 1))
    (hseg : ∀ s ∈ uIcc sP sQ, B.toPunctured (s, 0) ∈ X → s = sP ∨ s = sQ)
    (hends : ∀ s ∈ ({sP, sQ} : Set ℝ), ∀ᶠ w in 𝓝 (s, (0 : ℝ)),
      B.toPunctured w ∈ X → w = (s, 0) ∨ w.2 < 0)
    (hreach : ∀ x ∈ X, (x : S.carrier) ∈ T.openFace p.1 → ∃ c : ℝ → S.punctured,
      ContinuousOn c (Icc 0 1) ∧ MapsTo c (Icc 0 1) X ∧ c 0 = x ∧
        (c 1 : S.carrier) ∉ T.openFace p.1) :
    ∃ Φ : ℝ → S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured,
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun q : ℝ × S.punctured => Φ q.1 q.2) ∧
      (∀ x, Φ 0 x = x) ∧
      (∀ x : S.punctured, (x : S.carrier) ∉ T.openFace p.1 ∪ range B.toFun →
        ∀ᶠ y in 𝓝 x, ∀ s, Φ s y = y) ∧
      ∀ x ∈ a '' Icc 0 1 ∪ X, (Φ 1 x : S.carrier) ∈ (T.edge (T.side p.1 p.2)).inner →
        x ∈ X ∧ x ≠ a 0 ∧ x ≠ a 1 ∧ ∀ᶠ y in 𝓝 x, Φ 1 y = y := by
  classical
  set f := p.1
  set e := T.side p.1 p.2
  set h := B.toHalfBand
  set L := planeToComplex
  set π : ℂ → S.carrier := fun z => T.face f (L.symm z)
  have hπv : ∀ y, π (L y) = T.face f y := fun y =>
    congrArg (T.face f) (L.symm_apply_apply y)
  have hedge : ∀ {x : S.carrier}, x ∈ (T.edge e).inner → x ∉ T.openFace f := fun hx hxf =>
    disjoint_left.1 (T.edge_face_disjoint e f) hx hxf
  have hlow : ∀ {w : ℝ × ℝ} {z : EuclideanPlane}, z ∈ stdTriangleSector p.2 →
      T.face f z = B.toFun w → 0 < w.2 := fun {w z} hz he => by
    rcases lt_trichotomy w.2 0 with h' | h' | h'
    · obtain ⟨q, hq, -, hqw⟩ := B.lower w h'
      exact absurd (T.eq_of_mem_image_sector hqw ⟨z, hz, he⟩) hq
    · exact absurd (⟨z, hz.1, he⟩ : B.toFun w ∈ T.openFace f) (hedge ((B.mem_inner_iff w).2 h'))
    · exact h'
  -- the arc in the triangle
  set δ : ℝ → ℂ := fun t => L (if t = 0 then h.lift (sP, 0) else if t = 1 then h.lift (sQ, 0)
    else invFunOn (T.face f) stdTriangleInterior (a t)) with hδ
  have hδ0 : δ 0 = L (h.lift (sP, 0)) := by simp [hδ]
  have hδ1 : δ 1 = L (h.lift (sQ, 0)) := by simp [hδ]
  have hδt : ∀ t ∈ Ioo (0 : ℝ) 1, δ t = L (invFunOn (T.face f) stdTriangleInterior (a t)) :=
    fun t ht => by simp [hδ, ht.1.ne', ht.2.ne]
  have hπδ : ∀ t ∈ Icc (0 : ℝ) 1, π (δ t) = (a t : S.carrier) := fun t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rw [hδ0, hπv, h.face_lift (z := (sP, 0)) le_rfl, h0]
      rfl
    · rw [hδ1, hπv, h.face_lift (z := (sQ, 0)) le_rfl, h1]
      rfl
    · rw [hδt t ht', hπv]
      exact invFunOn_eq (hin ht')
  have hδm : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ complexTriangleInterior := fun t ht =>
    hδt t ht ▸ mem_image_of_mem L (invFunOn_mem (hin ht))
  have hav : ContinuousOn (fun t => (a t : S.carrier)) (Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn ha
  have hlim : ∀ {t₀ : ℝ} {l : Filter ℝ} {s : ℝ}, t₀ ∈ Icc (0 : ℝ) 1 → l ≤ 𝓝[Icc 0 1] t₀ →
      (∀ᶠ t in l, t ∈ Ioo (0 : ℝ) 1) → a t₀ = B.toPunctured (s, 0) →
      (∀ᶠ t in l, ∃ w : ℝ × ℝ, 0 < w.2 ∧ a t = B.toPunctured w) →
      Tendsto δ l (𝓝 (L (h.lift (s, 0)))) := by
    intro t₀ l s ht₀ hl hlI hat hev
    have hw : Tendsto (fun t => B.coord (a t)) l (𝓝[{w | 0 ≤ w.2}] (s, 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun t ⟨w, hw, hwt⟩ => ?_⟩
      · have hc := (B.contMDiffAt_coord (x := (a t₀ : S.carrier))
          (hat ▸ mem_range_self _)).continuousAt.tendsto.comp ((hav t₀ ht₀).tendsto.mono_left hl)
        rwa [hat, show (B.toPunctured (s, 0) : S.carrier) = B.toFun (s, 0) from rfl,
          B.coord_toFun] at hc
      · show 0 ≤ (B.coord (a t : S.carrier)).2
        rw [hwt, show (B.toPunctured w : S.carrier) = B.toFun w from rfl, B.coord_toFun]
        exact hw.le
    refine ((L.continuous.tendsto _).comp ((h.continuousOn_lift (s, 0)
        (show (0 : ℝ) ≤ ((s, 0) : ℝ × ℝ).2 from le_rfl)).tendsto.comp hw)
      ).congr' ?_
    filter_upwards [hev, hlI] with t ⟨w, hw, hwt⟩ ht
    have hval : (a t : S.carrier) = B.toFun w := congrArg Subtype.val hwt
    show L (h.lift (B.coord (a t))) = δ t
    rw [hδt t ht, hval, B.coord_toFun]
    have hm : B.toFun w ∈ T.openFace f := hval ▸ hin ht
    refine congrArg L ((T.face_injOn f) (h.lift_mem_sector hw).1 (invFunOn_mem hm) ?_)
    rw [h.face_lift hw.le, invFunOn_eq hm]
    rfl
  have hδc : ContinuousOn δ (Icc 0 1) := by
    intro t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hδ0]
      have hl : 𝓝[Icc 0 1 \ {0}] (0 : ℝ) ≤ 𝓝[>] 0 :=
        nhdsWithin_mono _ fun u hu => hu.1.1.lt_of_ne' hu.2
      refine hlim ht (nhdsWithin_mono _ sdiff_subset) ?_ h0 (hl h0')
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with u hu hu1
      exact ⟨hu.1.1.lt_of_ne' hu.2, hu1⟩
    · rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, hδ1]
      have hl : 𝓝[Icc 0 1 \ {1}] (1 : ℝ) ≤ 𝓝[<] 1 :=
        nhdsWithin_mono _ fun u hu => hu.1.2.lt_of_ne hu.2
      refine hlim ht (nhdsWithin_mono _ sdiff_subset) ?_ h1 (hl h1')
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with u hu hu1
      exact ⟨hu1, hu.1.2.lt_of_ne hu.2⟩
    · have hc : ContinuousAt (fun u => L (invFunOn (T.face f) stdTriangleInterior (a u))) t :=
        L.continuous.continuousAt.comp (((T.continuousOn_invFunOn_face f).continuousAt
          ((T.isOpen_openFace f).mem_nhds (hin ht'))).comp (f := fun u => (a u : S.carrier))
            (hav.continuousAt (Icc_mem_nhds ht'.1 ht'.2)))
      exact (hc.congr (eventually_of_mem (Ioo_mem_nhds ht'.1 ht'.2) fun u hu =>
        (hδt u hu).symm)).continuousWithinAt
  have hδi : InjOn δ (Icc 0 1) := fun t ht u hu e' =>
    hai ht hu (Subtype.ext ((hπδ t ht).symm.trans ((congrArg π e').trans (hπδ u hu))))
  -- the side between the ends
  have hlc : Continuous fun s : ℝ => L (h.lift (s, 0)) := L.continuous.comp
    (h.continuousOn_lift.comp_continuous (by fun_prop) fun s => (le_refl (0 : ℝ) :))
  set A : Set ℂ := (fun s => L (h.lift (s, 0))) '' uIcc sP sQ
  obtain ⟨Hd, hHb, hHcb, hHs⟩ := exists_homeomorph_complexTriangle
  have hside : ∀ s, L (h.lift (s, 0)) ∈ complexTriangle \ complexTriangleInterior := fun s => by
    obtain ⟨h2, h3⟩ := stdTriangleSide_subset_boundary _ (h.lift_mem_side s)
    exact ⟨mem_image_of_mem L h2, fun ⟨z, hz, hze⟩ => h3 (L.injective hze ▸ hz)⟩
  have hAconn' : IsPreconnected (A \ {δ 0, δ 1}) := by
    have hi : Injective fun s => L (h.lift (s, 0)) := fun s u e' =>
      congrArg Prod.fst (h.injOn_lift (show (0 : ℝ) ≤ ((s, 0) : ℝ × ℝ).2 from le_rfl)
        (show (0 : ℝ) ≤ ((u, 0) : ℝ × ℝ).2 from le_rfl) (L.injective e'))
    rw [hδ0, hδ1, show ({L (h.lift (sP, 0)), L (h.lift (sQ, 0))} : Set ℂ) =
      (fun s => L (h.lift (s, 0))) '' {sP, sQ} by rw [image_pair], ← image_sdiff hi,
      show uIcc sP sQ \ {sP, sQ} = uIoo sP sQ by
        rcases le_total sP sQ with hle | hle
        · rw [uIcc_of_le hle, uIoo_of_le hle, Icc_sdiff_both]
        · rw [uIcc_of_ge hle, uIoo_of_ge hle, pair_comm, Icc_sdiff_both]]
    exact isPreconnected_Ioo.image _ hlc.continuousOn
  -- the set in the triangle
  set X' : Set S.carrier := Subtype.val '' X
  set X₀ : Set EuclideanPlane := stdTriangleInterior ∩ T.face f ⁻¹' X'
  set Xc : Set ℂ := closure (L '' X₀)
  have hXtri : Xc ⊆ complexTriangle := closure_minimal
    (image_mono (inter_subset_left.trans stdTriangleInterior_subset))
    (isCompact_stdTriangle.image L.continuous).isClosed
  have hXmem : ∀ z ∈ Xc, π z ∈ X' ∨ π z ∈ S.marked := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hXtri hz
    have hy₀ : y ∈ closure X₀ := by
      have hh := hz
      rw [show Xc = L '' closure X₀ from (L.toHomeomorph.image_closure _).symm] at hh
      obtain ⟨u, hu, hue⟩ := hh
      exact L.injective hue ▸ hu
    have hc : T.face f y ∈ closure X' :=
      (((T.face_continuousOn f) y hy).mono
        (inter_subset_left.trans stdTriangleInterior_subset)).mem_closure_image hy₀ |>
        closure_mono (image_subset_iff.2 inter_subset_right)
    rw [hπv]
    by_cases hm : T.face f y ∈ S.marked
    · exact .inr hm
    · exact .inl ⟨⟨_, hm⟩, hX.closure_subset (closure_subtype.2 hc), rfl⟩
  have hXA : Disjoint Xc A := by
    rw [disjoint_left]
    rintro _ hz ⟨s, hs, rfl⟩
    have hπs : π (L (h.lift (s, 0))) = B.toFun (s, 0) := by
      rw [hπv, h.face_lift (z := (s, 0)) le_rfl]
      rfl
    rcases hXmem _ hz with ⟨x, hx, hxe⟩ | hm
    swap
    · exact B.notMem_marked _ (hπs ▸ hm)
    have hxs : x = B.toPunctured (s, 0) := Subtype.ext (hxe.trans hπs)
    obtain ⟨U, hU, hUo, hUs⟩ := _root_.mem_nhds_iff.1 (hends s (by
      rcases hseg s hs (hxs ▸ hx) with rfl | rfl
      exacts [.inl rfl, .inr rfl]))
    obtain ⟨O, hO, hzO, hOsec⟩ := exists_isOpen_inter_interior_subset_sector (h.lift_mem_side s)
    obtain ⟨O', hO', hOeq⟩ := continuousOn_iff'.1 (T.face_continuousOn f) _
      (B.isOpenEmbedding.isOpenMap U hUo)
    have hzO' : h.lift (s, 0) ∈ O' := (hOeq.subset
      ⟨⟨(s, 0), hUs, (h.face_lift (z := (s, 0)) le_rfl).symm⟩,
        stdTriangleSide_subset _ (h.lift_mem_side s)⟩).1
    obtain ⟨_, ⟨w, ⟨hwO, hwO'⟩, rfl⟩, y, hy, hyw⟩ := mem_closure_iff.1 hz (L '' (O ∩ O'))
      (L.toHomeomorph.isOpenMap _ (hO.inter hO')) (mem_image_of_mem L ⟨hzO, hzO'⟩)
    obtain rfl := L.injective hyw
    obtain ⟨v, hvU, hv⟩ :=
      (hOeq.symm.subset ⟨hwO', stdTriangleInterior_subset hy.1⟩).1
    have hpos := hlow (hOsec ⟨hwO, hy.1⟩) hv.symm
    obtain ⟨x', hx', hx'e⟩ := hy.2
    have hvx : B.toPunctured v ∈ X := by
      rwa [show B.toPunctured v = x' from Subtype.ext (hv.trans hx'e.symm)]
    rcases hU hvU hvx with hh | hh
    · rw [hh] at hpos; exact lt_irrefl _ hpos
    · exact lt_asymm hpos hh
  have hXδ : Disjoint Xc (δ '' Ioo 0 1) := by
    rw [disjoint_left]
    rintro _ hz ⟨t, ht, rfl⟩
    have hat := hπδ t (Ioo_subset_Icc_self ht)
    rcases hXmem _ hz with ⟨x, hx, hxe⟩ | hm
    · exact disjoint_left.1 hXa hx ⟨t, ht, Subtype.ext (hat.symm.trans hxe.symm)⟩
    · exact (a t).2 (hat ▸ hm)
  have hπint : ∀ z ∈ complexTriangleInterior, π z ∈ T.openFace f := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hπv y).symm⟩
  have hXreach : ∀ z ∈ Xc, z ∈ Hd '' ball 0 1 →
      ∃ C ⊆ Xc, IsPreconnected C ∧ z ∈ C ∧ ∃ y ∈ C, y ∈ Hd '' sphere 0 1 := by
    intro z hz hzi
    rw [hHb] at hzi
    obtain ⟨y, hy, rfl⟩ := hzi
    rcases hXmem _ hz with ⟨x, hx, hxe⟩ | hm
    swap
    · exact absurd (hπv y ▸ hm) (T.notMem_marked f y hy)
    have hxy : (x : S.carrier) = T.face f y := hxe.trans (hπv y)
    obtain ⟨c, hc, hcX, hc0, hc1⟩ := hreach x hx (hxy ▸ ⟨y, hy, rfl⟩)
    have hcv : ContinuousOn (fun u => (c u : S.carrier)) (Icc 0 1) :=
      continuous_subtype_val.comp_continuousOn hc
    set E := Icc (0 : ℝ) 1 ∩ (fun u => (c u : S.carrier)) ⁻¹' (T.openFace f)ᶜ
    have hE : IsClosed E := hcv.preimage_isClosed_of_isClosed isClosed_Icc
      (T.isOpen_openFace f).isClosed_compl
    have hEne : E.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, hc1⟩
    have hEb : BddBelow E := ⟨0, fun u hu => hu.1.1⟩
    set τ := sInf E
    obtain ⟨hτI, hτn⟩ : τ ∈ E := hE.csInf_mem hEne hEb
    have hτ0 : 0 < τ := hτI.1.lt_of_ne fun e' => hτn (by
      show (c τ : S.carrier) ∈ T.openFace f
      rw [← e', hc0, hxy]
      exact ⟨y, hy, rfl⟩)
    have hsub : Ico (0 : ℝ) τ ⊆ Icc 0 1 := fun u hu => ⟨hu.1, hu.2.le.trans hτI.2⟩
    have hlt : ∀ u ∈ Ico (0 : ℝ) τ, (c u : S.carrier) ∈ T.openFace f := fun u hu =>
      by_contra fun hn => not_le.2 hu.2 (csInf_le hEb ⟨hsub hu, hn⟩)
    set γ : ℝ → ℂ := fun u => L (invFunOn (T.face f) stdTriangleInterior (c u))
    have hγc : ContinuousOn γ (Ico 0 τ) := L.continuous.comp_continuousOn
      ((T.continuousOn_invFunOn_face f).comp (hcv.mono hsub) hlt)
    have hγX : γ '' Ico 0 τ ⊆ L '' X₀ := by
      rintro _ ⟨u, hu, rfl⟩
      exact mem_image_of_mem L ⟨invFunOn_mem (hlt u hu), by
        rw [mem_preimage, invFunOn_eq (hlt u hu)]
        exact mem_image_of_mem _ (hcX (hsub hu))⟩
    refine ⟨closure (γ '' Ico 0 τ), closure_mono hγX,
      (isPreconnected_Ico.image γ hγc).closure, subset_closure ⟨0, ⟨le_rfl, hτ0⟩, ?_⟩, ?_⟩
    · show L _ = L y
      rw [hc0, hxy, (T.face_injOn f).leftInvOn_invFunOn hy]
    · by_contra! hn
      have hcl : closure (γ '' Ico 0 τ) ⊆ complexTriangleInterior := fun w hw => by
        by_contra hwi
        exact hn w hw (hHs ▸ ⟨hXtri (closure_mono hγX hw), hwi⟩)
      have hcpt : IsCompact (closure (γ '' Ico 0 τ)) :=
        (isCompact_stdTriangle.image L.continuous).of_isClosed_subset isClosed_closure
          fun w hw => hXtri (closure_mono hγX hw)
      have himg : IsClosed (π '' closure (γ '' Ico 0 τ)) := by
        refine (hcpt.image_of_continuousOn ?_).isClosed
        refine ((T.face_continuousOn f).comp L.symm.continuous.continuousOn ?_).mono
          fun w hw => hXtri (closure_mono hγX hw)
        rintro _ ⟨u, hu, rfl⟩
        simpa [L] using hu
      have hmem : (c τ : S.carrier) ∈ π '' closure (γ '' Ico 0 τ) := by
        refine himg.closure_subset_iff.2 ?_ (((hcv τ hτI).mono hsub).mem_closure_image
          (by rw [closure_Ico hτ0.ne]; exact right_mem_Icc.2 hτ0.le))
        rintro _ ⟨u, hu, rfl⟩
        exact ⟨γ u, subset_closure (mem_image_of_mem γ hu),
          by rw [hπv, invFunOn_eq (hlt u hu)]⟩
      obtain ⟨w, hw, hwe⟩ := hmem
      exact hτn (show (c τ : S.carrier) ∈ T.openFace f from hwe ▸ hπint w (hcl hw))
  -- a box about the part of the side in which the set lies below
  set m := min sP sQ
  set M := max sP sQ
  have huI : uIcc sP sQ = Icc m M := rfl
  have htube : ∀ w ∈ uIcc sP sQ ×ˢ ({0} : Set ℝ), ∀ᶠ v in 𝓝 w,
      B.toPunctured v ∈ X → v = (sP, 0) ∨ v = (sQ, 0) ∨ v.2 < 0 := by
    rintro ⟨s, r⟩ ⟨hs, rfl : r = 0⟩
    by_cases hsX : B.toPunctured (s, 0) ∈ X
    · rcases hseg s hs hsX with rfl | rfl
      · exact (hends _ (.inl rfl)).mono fun v hv hvX => (hv hvX).elim .inl (.inr ∘ .inr)
      · exact (hends _ (.inr rfl)).mono fun v hv hvX =>
          (hv hvX).elim (.inr ∘ .inl) (.inr ∘ .inr)
    · exact Filter.Eventually.mono
        ((hX.isOpen_compl.preimage B.isOpenEmbedding_toPunctured.continuous).eventually_mem hsX)
        fun v hv hvX => absurd hvX hv
  obtain ⟨ρ, hρ, hρX⟩ := (isCompact_uIcc.prod isCompact_singleton).exists_cthickening_subset_open
    isOpen_interior fun w hw => mem_interior_iff_mem_nhds.2 (htube w hw)
  have hbox : ∀ v : ℝ × ℝ, v.1 ∈ Icc (m - ρ) (M + ρ) → v.2 ∈ Icc (-ρ) ρ →
      B.toPunctured v ∈ X → v = (sP, 0) ∨ v = (sQ, 0) ∨ v.2 < 0 := by
    intro v hv1 hv2
    have hmM : m ≤ M := min_le_max
    refine interior_subset (hρX (mem_cthickening_of_dist_le v (max m (min M v.1), 0) ρ _
      ⟨huI ▸ ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩, rfl⟩ ?_)) 
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, hv2.1, hv2.2⟩ <;> rcases max_cases m (min M v.1) with ⟨e', _⟩ | ⟨e', _⟩ <;>
      rcases min_cases M v.1 with ⟨e'', _⟩ | ⟨e'', _⟩ <;> linarith [hv1.1, hv1.2]
  obtain ⟨δ₀, hδ₀, hδρ, hshift⟩ := LevelShift.exists_shift_near hρ
  obtain ⟨σ, hσ0, hσl, hσu⟩ := hshift δ₀ (by rw [abs_of_pos hδ₀])
  have hσneg : ∀ r < δ₀, σ.toFun r < 0 := fun r hr => hσ0 ▸ σ.strictMono hr
  -- the push toward the side
  set W : Set S.carrier := B.toFun '' (Ioo (m - ρ / 2) (M + ρ / 2) ×ˢ Ioo (-δ₀) δ₀)
  obtain ⟨O, hO, hOW⟩ := continuousOn_iff'.1 (T.face_continuousOn f) W
    (B.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  obtain ⟨ψ, g, C, hψo, hψs, hψd, hψr, hψX, hψδ, hg, hgb, hgd, hC, hgC, hg0, hpush⟩ :=
    exists_push_crosscut Hd hδc hδi
      (by rw [hHs, hδ0]; exact hside sP) (by rw [hHs, hδ1]; exact hside sQ)
      (fun t ht => by rw [hHb]; exact hδm t ht) (A := A)
      (by rw [hHs]; rintro _ ⟨s, -, rfl⟩; exact hside s)
      (isCompact_uIcc.image hlc).isClosed
      (isConnected_Icc min_le_max |>.image _ hlc.continuousOn)
      ⟨sP, left_mem_uIcc, hδ0.symm⟩ ⟨sQ, right_mem_uIcc, hδ1.symm⟩ hAconn' (X := Xc)
      isClosed_closure (hHcb.symm ▸ hXtri) hXA hXδ hXreach (N := L '' O)
      (L.toHomeomorph.isOpenMap O hO) (by
        rintro _ ⟨s, hs, rfl⟩
        refine mem_image_of_mem L (hOW.subset ⟨⟨(s, 0), ⟨?_, ?_⟩, ?_⟩,
          stdTriangleSide_subset _ (h.lift_mem_side s)⟩).1
        · rw [huI] at hs
          constructor <;> linarith [hs.1, hs.2]
        · constructor <;> linarith
        · exact (h.face_lift (z := (s, 0)) le_rfl).symm)
  rw [hHb] at hψr
  obtain ⟨Ψ, hΨo, hΨs, hΨd, hΨv⟩ := T.exists_plane_in_face f hψo hψs hψd hψr
  obtain ⟨Φ₁, hΦ₁, hΦ₁Ψ, hΦ₁0, hΦ₁out⟩ := exists_diffeomorph_extend hΨo hΨs hΨd (g := g)
    (hg.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)) hgb
    (fun s q => by rw [mfderiv_eq_fderiv]; exact hgd s q) hC fun s q hq => hgC s q hq
  -- the shift down in the band
  set φ : ℝ → ℝ := fun s => intervalStep (m * (2 / ρ) - 1) (M * (2 / ρ) + 1) (s * (2 / ρ))
  have hφ : ContDiff ℝ ∞ φ :=
    (contDiff_intervalStep _ _).comp (contDiff_id.mul contDiff_const)
  have hφI : ∀ t, φ t ∈ Icc (0 : ℝ) 1 := fun t => intervalStep_mem _ _ _
  set g₂ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => (blendShift σ φ s q.swap).swap
  have hswap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  have hdswap : ∀ q, Bijective (fderiv ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) q) := fun q => by
    rw [show (Prod.swap : ℝ × ℝ → ℝ × ℝ) = ContinuousLinearEquiv.prodComm ℝ ℝ ℝ from rfl,
      ContinuousLinearEquiv.fderiv]
    exact (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).bijective
  have hb := contDiff_blendShift hφ σ
  have hg₂ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => g₂ z.1 z.2 :=
    hswap.comp (hb.comp (contDiff_fst.prodMk (hswap.comp contDiff_snd)))
  have hg₂d : ∀ s q, Bijective (fderiv ℝ (g₂ s) q) := fun s q => by
    have hbs : ∀ v, DifferentiableAt ℝ (blendShift σ φ s) v := fun v =>
      ((hb.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) v
    have hsw : ∀ v, DifferentiableAt ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) v :=
      hswap.differentiable (by simp)
    rw [show g₂ s = Prod.swap ∘ blendShift σ φ s ∘ Prod.swap from rfl,
      fderiv_comp q (hsw _) ((hbs _).comp q (hsw q)), fderiv_comp q (hbs _) (hsw q)]
    exact (hdswap _).comp ((bijective_fderiv_blendShift hφ hφI s _).comp (hdswap q))
  have hg₂out : ∀ s, ∀ q ∉ Icc (m - ρ) (M + ρ) ×ˢ Icc (-ρ) ρ, g₂ s q = q := fun s q hq => by
    rw [mem_prod, not_and_or] at hq
    refine Prod.ext rfl ?_
    show (1 - _ * φ q.1) * q.2 + _ * φ q.1 * σ.toFun q.2 = q.2
    rcases hq with hh | hh
    · rw [show φ q.1 = 0 from intervalStep_eq_zero fun hm => hh ?_]
      · ring
      · obtain ⟨hm1, hm2⟩ := hm
        have h2ρ : 0 < 2 / ρ := by positivity
        have e2 : ρ * (2 / ρ) = 2 := by field_simp
        constructor <;> refine le_of_mul_le_mul_right ?_ h2ρ
        · rw [sub_mul, e2]; linarith
        · rw [add_mul, e2]; linarith
    · rw [σ.eq_self q.2 fun hm => hh ⟨hσl.trans hm.1, hm.2.trans hσu⟩]
      ring
  obtain ⟨Φ₂, hΦ₂, hΦ₂B, hΦ₂0, hΦ₂out⟩ := exists_diffeomorph_extend B.isOpenEmbedding_toPunctured
    B.contMDiff_toPunctured B.bijective_mfderiv_toPunctured (g := g₂)
    (hg₂.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun s => (Prod.swap_bijective.comp (bijective_blendShift hφI s)).comp Prod.swap_bijective)
    (fun s q => by rw [mfderiv_eq_fderiv]; exact hg₂d s q)
    ((isCompact_Icc (a := m - ρ) (b := M + ρ)).prod (isCompact_Icc (a := -ρ) (b := ρ)))
    fun s q hq => hg₂out s q hq
  set K₁ := Ψ '' C
  set K₂ := B.toPunctured '' (Icc (m - ρ) (M + ρ) ×ˢ Icc (-ρ) ρ)
  have hK₁ : IsClosed K₁ := (hC.image hΨo.continuous).isClosed
  have hK₂ : IsClosed K₂ := ((isCompact_Icc.prod isCompact_Icc).image
    B.isOpenEmbedding_toPunctured.continuous).isClosed
  have hout : ∀ y, y ∉ K₁ ∪ K₂ → ∀ s, Φ₂ s (Φ₁ s y) = y := fun y hy s => by
    rw [hΦ₁out s y fun hh => hy (.inl hh), hΦ₂out s y fun hh => hy (.inr hh)]
  have hΨface : ∀ q, (Ψ q : S.carrier) ∈ T.openFace f := fun q => by
    rw [hΨv]
    exact hπint _ (hψr (mem_range_self q))
  refine ⟨fun s => (Φ₁ s).trans (Φ₂ s), hΦ₂.comp (contMDiff_fst.prodMk hΦ₁), fun x => ?_,
    fun x hx => ?_, fun x hx hxe => ?_⟩
  · show Φ₂ 0 (Φ₁ 0 x) = x
    rw [hΦ₁0 0 hg0, hΦ₂0 0]
    funext q
    simp [g₂, blendShift, Real.smoothTransition.zero]
  · refine eventually_of_mem ((hK₁.union hK₂).isOpen_compl.mem_nhds ?_) fun y hy => hout y hy
    rintro (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩)
    · exact hx (.inl (hΨface q))
    · exact hx (.inr (mem_range_self q))
  change (Φ₂ 1 (Φ₁ 1 x) : S.carrier) ∈ _ at hxe
  -- points of the band near the segment end up below it
  have hdown : ∀ v : ℝ × ℝ, v.1 ∈ Icc (m - ρ / 2) (M + ρ / 2) → v.2 < δ₀ →
      (Φ₂ 1 (B.toPunctured v) : S.carrier) ∉ (T.edge e).inner := fun v hv1 hv2 he => by
    rw [hΦ₂B, show (B.toPunctured (g₂ 1 v) : S.carrier) = B.toFun (g₂ 1 v) from rfl,
      B.mem_inner_iff] at he
    have h1φ : φ v.1 = 1 := intervalStep_eq_one (by
      have h2ρ : 0 < 2 / ρ := by positivity
      have e2 : ρ / 2 * (2 / ρ) = 1 := by field_simp
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hv1.1 h2ρ.le,
        mul_le_mul_of_nonneg_right hv1.2 h2ρ.le])
    change (1 - Real.smoothTransition 1 * φ v.1) * v.2 +
      Real.smoothTransition 1 * φ v.1 * σ.toFun v.2 = 0 at he
    rw [Real.smoothTransition.one, h1φ] at he
    linarith [hσneg v.2 hv2]
  have hinW : ∀ {y : S.punctured}, (y : S.carrier) ∈ W →
      (Φ₂ 1 y : S.carrier) ∉ (T.edge e).inner := fun {y} ⟨v, ⟨hv1, hv2⟩, hv⟩ => by
    rw [show y = B.toPunctured v from Subtype.ext hv.symm]
    exact hdown v (Ioo_subset_Icc_self hv1) hv2.2
  have hP : ∀ s ∈ ({sP, sQ} : Set ℝ),
      (Φ₂ 1 (Φ₁ 1 (B.toPunctured (s, 0))) : S.carrier) ∉ (T.edge e).inner := fun s hs => by
    rw [hΦ₁out 1 _ fun ⟨q, _, hq⟩ => hedge ((B.mem_inner_iff (s, 0)).2 rfl)
      (by
        have := hΨface q
        rwa [hq] at this)]
    refine hdown _ ?_ hδ₀
    rcases hs with hs | hs <;> rw [hs] <;> constructor <;>
      linarith [min_le_left sP sQ, min_le_right sP sQ, le_max_left sP sQ, le_max_right sP sQ]
  rcases hx with ⟨t, ht, rfl⟩ | hxX
  · exfalso
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact hP sP (.inl rfl) (h0 ▸ hxe)
    · exact hP sQ (.inr rfl) (h1 ▸ hxe)
    obtain ⟨q, hq⟩ := hψδ (mem_image_of_mem δ ht')
    have hqa : a t = Ψ q := Subtype.ext (by rw [hΨv, hq]; exact (hπδ t ht).symm)
    rw [hqa, hΦ₁Ψ] at hxe
    obtain ⟨z, hzO, hz⟩ := hpush q (hq ▸ mem_image_of_mem δ ht)
    refine hinW ?_ hxe
    rw [hΨv, ← hz, L.symm_apply_apply]
    refine (hOW.symm.subset ⟨hzO, ?_⟩).1
    obtain ⟨y, hy, hy'⟩ := hψr (mem_range_self (g 1 q))
    exact L.injective (hy'.trans hz.symm) ▸ stdTriangleInterior_subset hy
  · have hxΨ : x ∉ range Ψ := by
      rintro ⟨q, rfl⟩
      obtain ⟨y, hy, hy'⟩ := hψr (mem_range_self q)
      refine disjoint_left.1 hψX (mem_range_self q) (hy' ▸ subset_closure (mem_image_of_mem L
        ⟨hy, ⟨Ψ q, hxX, ?_⟩⟩))
      rw [hΨv, ← hy', L.symm_apply_apply]
    rw [hΦ₁out 1 x fun hh => hxΨ (image_subset_range _ _ hh)] at hxe
    have hxK : x ∉ K₂ := by
      rintro ⟨v, ⟨hv1, hv2⟩, rfl⟩
      rcases hbox v hv1 hv2 hxX with rfl | rfl | hneg
      · exact hP sP (.inl rfl) (by
          rw [hΦ₁out 1 _ fun hh => hxΨ (image_subset_range _ _ hh)]; exact hxe)
      · exact hP sQ (.inr rfl) (by
          rw [hΦ₁out 1 _ fun hh => hxΨ (image_subset_range _ _ hh)]; exact hxe)
      · rw [hΦ₂B, show (B.toPunctured (g₂ 1 v) : S.carrier) = B.toFun (g₂ 1 v) from rfl,
          B.mem_inner_iff] at hxe
        change (1 - Real.smoothTransition 1 * φ v.1) * v.2 +
          Real.smoothTransition 1 * φ v.1 * σ.toFun v.2 = 0 at hxe
        rw [Real.smoothTransition.one, one_mul] at hxe
        have h2 := hσneg v.2 (hneg.trans hδ₀)
        rcases (hφI v.1).1.eq_or_lt with h' | h'
        · rw [← h'] at hxe; linarith
        · nlinarith [mul_pos h' (neg_pos.2 h2), (hφI v.1).2]
    rw [hΦ₂out 1 x hxK] at hxe
    have hxK₁ : x ∉ K₁ := fun hh => hxΨ (image_subset_range _ _ hh)
    refine ⟨hxX, fun hh => hP sP (.inl rfl) ?_, fun hh => hP sQ (.inr rfl) ?_,
      eventually_of_mem ((hK₁.union hK₂).isOpen_compl.mem_nhds fun hm => hm.elim hxK₁ hxK)
        fun y hy => hout y hy 1⟩
    · rwa [← h0, ← hh, hout x (fun hm => hm.elim hxK₁ hxK)]
    · rwa [← h1, ← hh, hout x (fun hm => hm.elim hxK₁ hxK)]

end Canon.IdealTriangulation
