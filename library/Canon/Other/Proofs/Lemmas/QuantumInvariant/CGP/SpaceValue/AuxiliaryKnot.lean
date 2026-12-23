import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.KnotLoop
import Canon.Other.Proofs.Lemmas.Topology.CurveComplementGroup

/-!
# A knot linking every component of a link

In a path connected open set of space that each component of a link meets at its base point, a
loop off the link is homologous to a knot off the link that links each component: meridians at
these points bound discs in the set, and each of them changes one linking number only.

## Main results

* `Canon.Link.isPathConnected_sdiff_image`
* `Canon.exists_knot_linking_ne_zero`
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {O : Set E3}

/-- A path connected open set of space stays path connected when a link is removed. -/
theorem Link.isPathConnected_sdiff_image (M : Link) (hO : IsOpen O) (hc : IsPathConnected O) :
    IsPathConnected (O \ M.image) := by
  have him : curveUnion M.curve = M.image := iUnion_congr fun i => by
    simpa using (M.periodic i).image_Icc one_pos 0
  have hball : ∀ (z : E3) (r : ℝ), 0 < r → IsPathConnected (Metric.ball z r \ M.image) :=
    fun z r hr => him ▸ isPathConnected_sdiff_curves (fun i => (M.smooth i).of_le (by simp))
      (convex_ball z r) (by rw [Metric.isOpen_ball.interior_eq]; exact Metric.nonempty_ball.2 hr)
  obtain ⟨o, ho⟩ := hc.nonempty
  obtain ⟨r₀, hr₀, hb₀⟩ := Metric.isOpen_iff.1 hO o ho
  obtain ⟨x, hx⟩ := (hball o r₀ hr₀).nonempty
  have hxO : x ∈ O \ M.image := ⟨hb₀ hx.1, hx.2⟩
  set S : Set E3 := {z | ∀ᶠ v in 𝓝 z, v ∉ M.image → JoinedIn (O \ M.image) x v}
  have hfull : ∀ z ∈ O, ∀ r, 0 < r → Metric.ball z r ⊆ O →
      (∃ z' ∈ Metric.ball z r, z' ∈ S) → Metric.ball z r ⊆ S := by
    rintro z - r hr hsub ⟨z', hz', hz'S⟩ z'' hz''
    obtain ⟨ρ, hρ, hρS⟩ := Metric.eventually_nhds_iff_ball.1
      (hz'S.and (Metric.isOpen_ball.mem_nhds hz'))
    obtain ⟨v, hv⟩ := (hball z' ρ hρ).nonempty
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz'') fun w hw hwM => ?_
    exact ((hρS v hv.1).1 hv.2).trans
      (((hball z r hr).joinedIn v ⟨(hρS v hv.1).2, hv.2⟩ w ⟨hw, hwM⟩).mono
        fun p hp => ⟨hsub hp.1, hp.2⟩)
  have hxS : x ∈ S := by
    obtain ⟨ρ, hρ, hρx⟩ := Metric.isOpen_iff.1 hO x hxO.1
    exact Filter.mem_of_superset (Metric.ball_mem_nhds x hρ) fun w hw hwM =>
      ((hball x ρ hρ).joinedIn x ⟨Metric.mem_ball_self hρ, hx.2⟩ w ⟨hw, hwM⟩).mono
        fun p hp => ⟨hρx hp.1, hp.2⟩
  have hOS : O ⊆ S := by
    refine hc.isConnected.isPreconnected.subset_left_of_subset_union
      isOpen_setOfPred_eventually_nhds
      (v := interior Sᶜ) isOpen_interior (disjoint_compl_right.mono_right interior_subset)
      (fun z hz => ?_) ⟨x, hxO.1, hxS⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z hz
    by_cases h : ∃ z' ∈ Metric.ball z r, z' ∈ S
    · exact .inl (hfull z hz r hr hsub h (Metric.mem_ball_self hr))
    · exact .inr (interior_maximal (fun z' hz' hS => h ⟨z', hz', hS⟩) Metric.isOpen_ball
        (Metric.mem_ball_self hr))
  exact ⟨x, hxO, fun w hw => (hOS hw.1).self_of_nhds hw.2⟩

/-- In a path connected open set that contains the base points of a link a loop off the link is
homologous to a knot off the link whose linking numbers with the components are all non-zero. -/
theorem exists_knot_linking_ne_zero {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hc : IsPathConnected O) (M : Link) (hM : ∀ i, M.curve i 0 ∈ O) (y : C(Circle, ↥O))
    (hy : ∀ w, (y w : EuclideanSpace ℝ (Fin 3)) ∉ M.image) :
    ∃ U : SpatialFramedLink, U.numComponents = 1 ∧ U.toLink.image ⊆ O \ M.image ∧
      ∀ j, (∀ i, ∃ h : AreDisjointLoops (U.curve j) (M.curve i), linkingNumber h ≠ 0) ∧
        ∀ γ : C(Circle, ↥O), (∀ t : ℝ, (γ (Circle.exp (2 * Real.pi * t)) :
            EuclideanSpace ℝ (Fin 3)) = U.curve j t) →
          loopHomologyClass γ = loopHomologyClass y := by
  classical
  let W : TopologicalSpace.Opens E3 := ⟨O \ M.image, hO.sdiff M.isCompact_image.isClosed⟩
  have : PathConnectedSpace W :=
    isPathConnected_iff_pathConnectedSpace.1 (M.isPathConnected_sdiff_image hO hc)
  let ιO : C(W, ↥O) := ⟨fun z => ⟨z, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let ιM : C(W, ↥M.complement) := ⟨fun z => ⟨z, z.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let ιS : C(W, ↥(M.sphereImage)ᶜ) := M.complementMap.comp ιM
  let yW : C(Circle, W) :=
    ⟨fun w => ⟨y w, (y w).2, hy w⟩, (continuous_subtype_val.comp y.continuous).subtype_mk _⟩
  let x₀ : W := yW 1
  -- the linking numbers of a based loop
  have hlink : ∀ {z : W} (c : Path x₀ z) (l : Path z z) {f : ℝ → E3}
      (hf : ∀ i, AreDisjointLoops f (M.curve i)), (∀ t : unitInterval, (l t : E3) = f t) →
      ∀ i, (M.angleHom (ιS x₀) (FundamentalGroup.map ιS x₀ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))))).toAdd i =
        linkingNumber (hf i) := by
    intro z c l f hf hlf i
    have e : ((c.trans l).trans c.symm).map ιS.continuous =
        ((c.map ιS.continuous).trans (l.map ιS.continuous)).trans (c.map ιS.continuous).symm := by
      rw [Path.map_trans, Path.map_trans, Path.map_symm]
    show (M.angleHom (ιS x₀) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((c.trans l).trans c.symm).map ιS.continuous)))).toAdd i = _
    rw [e, angleHom_trans_conj]
    exact M.isLinkingHom_angleHom (ιM z) f hf (l.map ιM.continuous) hlf i
  -- meridians bound discs in the open set
  choose u hu using fun k => exists_forall_ne_smul_deriv (M.smooth k)
  obtain ⟨τ₀, hτ₀⟩ := SpatialFramedLink.exists_hasTubeFramings
    { toLink := M
      framing := fun k _ => u k
      isFraming := fun k => ⟨contDiff_const, fun _ => rfl, fun t c => hu k t c⟩ }
  choose δ hδ hthin using fun i => Metric.eventually_nhds_iff.1
    ((((hτ₀.1.smooth i).continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
      (x := (0 : ℂ))).preimage_mem_nhds (hO.mem_nhds
        (show τ₀ i (0, 0) ∈ O by rw [hτ₀.1.core]; exact hM i)))
  set τ : Fin M.numComponents → ℝ × ℂ → E3 := fun i p => τ₀ i (p.1, squeeze (δ i) p.2)
  have hτ : M.IsOpenTubeFamily τ := hτ₀.1.shrink hδ
  have hτO : ∀ i z, τ i (0, z) ∈ O := fun i z =>
    hthin i (by rw [dist_zero_right]; exact norm_squeeze_lt (hδ i) z)
  have hmer : ∀ i, ∃ μ : FundamentalGroup W x₀,
      (∀ j, (M.angleHom (ιS x₀) (FundamentalGroup.map ιS x₀ μ)).toAdd j =
        if j = i then 1 else 0) ∧
      FundamentalGroup.map ιO x₀ μ = 1 := by
    intro i
    obtain ⟨ε, γ, -, hγ, hw⟩ := hτ.exists_isMeridianLoop_tube i
    let γW : C(Circle, W) :=
      ⟨fun w => ⟨γ w, hw w ▸ hτO i _, (γ w).2⟩,
        (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
    let l : Path (γW 1) (γW 1) := circlePath.map γW.continuous
    let c := PathConnectedSpace.somePath x₀ (γW 1)
    refine ⟨FundamentalGroup.fromPath (.mk ((c.trans l).trans c.symm)), fun j => ?_, ?_⟩
    · have hd := M.areDisjointLoops_of_isMeridianLoop hγ
      rw [hlink c l hd (fun t => rfl) j, Link.linkingNumber_isMeridianLoop hγ j (hd j)]
    · -- the loop runs in the disc of the tube
      let disc : C(ℂ, ↥O) :=
        ⟨fun z => ⟨τ i (0, ⟨z.re, ε * z.im⟩), hτO i _⟩,
          ((hτ.smooth i).continuous.comp (continuous_const.prodMk
            (Complex.equivRealProdCLM.symm.continuous.comp
              (Complex.continuous_re.prodMk (continuous_const.mul Complex.continuous_im))))
            ).subtype_mk _⟩
      let lc : Path ((1 : Circle) : ℂ) ((1 : Circle) : ℂ) :=
        circlePath.map continuous_subtype_val
      have hstart : disc ((1 : Circle) : ℂ) = ιO (γW 1) := Subtype.ext (hw 1).symm
      have hl : l.map ιO.continuous = (lc.map disc.continuous).cast hstart.symm hstart.symm :=
        Path.ext (funext fun t => Subtype.ext (hw _))
      have hnull : (lc.map disc.continuous).Homotopic (Path.refl _) := by
        obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic lc (Path.refl _)
        exact ⟨(F.map disc).cast rfl (Path.ext rfl)⟩
      have hnull' : (l.map ιO.continuous).Homotopic (Path.refl _) := by
        obtain ⟨F⟩ := hnull
        rw [hl]
        exact ⟨{
          toFun := F
          continuous_toFun := F.continuous
          map_zero_left := F.map_zero_left
          map_one_left := fun t => (F.map_one_left t).trans hstart
          prop' := F.prop' }⟩
      show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((c.trans l).trans c.symm).map ιO.continuous)) = 1
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hnull',
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
      rfl
  choose μ hμ hμ' using hmer
  -- the class with non-zero linking numbers
  have key : ∀ s : Finset (Fin M.numComponents), ∃ g : FundamentalGroup W x₀,
      FundamentalGroup.map ιO x₀ g =
        FundamentalGroup.fromPath (.mk (circlePath.map y.continuous)) ∧
      ∀ i ∈ s, (M.angleHom (ιS x₀) (FundamentalGroup.map ιS x₀ g)).toAdd i ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨FundamentalGroup.fromPath (.mk (circlePath.map yW.continuous)),
        congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
          (Path.ext rfl), by simp⟩
    | insert j s hj ih =>
      obtain ⟨g, hg, hs⟩ := ih
      by_cases h : (M.angleHom (ιS x₀) (FundamentalGroup.map ιS x₀ g)).toAdd j = 0
      · refine ⟨g * μ j, by rw [map_mul, hμ', mul_one, hg], fun i hi => ?_⟩
        rw [map_mul, map_mul, toAdd_mul, Pi.add_apply, hμ]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [if_pos rfl, h]
          norm_num
        · rw [if_neg (fun e => hj (by simpa [e] using hi)), add_zero]
          exact hs i hi
      · refine ⟨g, hg, fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        exacts [h, hs i hi]
  obtain ⟨g, hg, hne⟩ := key Finset.univ
  -- a knot of that class
  obtain ⟨K, hK, hKg⟩ := Skein.exists_knot_loopRepresents (I := 𝓡 3) finrank_euclideanSpace_fin x₀ g
  have hsm : ∀ k, ContDiff ℝ ∞ fun t => (K.curve k t : E3) := fun k =>
    contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp (K.contMDiff_curve k))
  have hder : ∀ k t, deriv (fun t => (K.curve k t : E3)) t ≠ 0 := fun k t h => by
    have h0 : curveVelocity (𝓡 3) (K.curve k) t ≠ 0 :=
      (K.isFramedLinkBand.independent k t).ne_zero 0
    refine h0 ?_
    have hcomp : mfderiv 𝓘(ℝ) (𝓡 3) (Subtype.val ∘ K.curve k) t =
        mfderiv 𝓘(ℝ) (𝓡 3) (K.curve k) t := by
      rw [mfderiv_comp t (contMDiff_subtype_val (n := ∞) |>.mdifferentiable (by simp) _)
        ((K.contMDiff_curve k).mdifferentiable (by simp) t), mfderiv_subtypeVal_opens]
      rfl
    show mfderiv 𝓘(ℝ) (𝓡 3) (K.curve k) t (1 : ℝ) = 0
    rw [← hcomp, mfderiv_eq_fderiv]
    show fderiv ℝ (fun t => (K.curve k t : E3)) t 1 = (0 : E3)
    rw [fderiv_apply_one_eq_deriv, h]
  choose v hv using fun k => exists_forall_ne_smul_deriv (hsm k)
  let U : SpatialFramedLink :=
    { numComponents := K.numComponents
      curve := fun k t => K.curve k t
      smooth := hsm
      periodic := fun k t => congrArg Subtype.val (K.periodic_curve k t)
      deriv_ne_zero := hder
      eq_imp := fun k l s t e => K.isFramedLinkBand.injective k l s t (Subtype.ext e)
      framing := fun k _ => v k
      isFraming := fun k => ⟨contDiff_const, fun _ => rfl, fun t c => hv k t c⟩ }
  refine ⟨U, hK, iUnion_subset fun k => range_subset_iff.2 fun t => (K.curve k t).2,
    fun k => ?_⟩
  obtain ⟨ℓ, p, hℓ, hgp⟩ := hKg k
  have hd : ∀ i, AreDisjointLoops (U.curve k) (M.curve i) := fun i =>
    ⟨(hsm k).of_le (by simp), (M.smooth i).of_le (by simp), U.periodic k, M.periodic i,
      fun s t e => (K.curve k s).2.2 (mem_iUnion.2 ⟨i, t, e.symm⟩)⟩
  refine ⟨fun i => ⟨hd i, ?_⟩, fun γ hγ => ?_⟩
  · have h := hne i (Finset.mem_univ i)
    rwa [hgp, hlink p ℓ hd (fun t => congrArg Subtype.val (hℓ t)) i] at h
  · have h1 : γ 1 = ιO (K.curve k 0) := Subtype.ext <| Eq.trans (by simp) (hγ 0)
    have hl : ℓ.map ιO.continuous = (circlePath.map γ.continuous).cast h1.symm h1.symm :=
      Path.ext (funext fun t => Subtype.ext ((congrArg Subtype.val (hℓ t)).trans (hγ t).symm))
    have hcl : ∀ {a : ↥O} (e : γ 1 = a),
        hurewiczHom a (abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((circlePath.map γ.continuous).cast e.symm e.symm)))) = loopHomologyClass γ := by
      rintro a rfl
      rfl
    rw [← hcl h1, ← hl, ← hurewiczHom_conj (p.map ιO.continuous) (ℓ.map ιO.continuous)]
    refine Eq.trans ?_ (congrArg (fun a => hurewiczHom (y 1) (abelianizedClass a)) hg)
    rw [hgp]
    refine congrArg (fun r => hurewiczHom _ (abelianizedClass (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk r)))) ?_
    show _ = ((p.trans ℓ).trans p.symm).map ιO.continuous
    rw [Path.map_trans, Path.map_trans, Path.map_symm]

end Canon

end
