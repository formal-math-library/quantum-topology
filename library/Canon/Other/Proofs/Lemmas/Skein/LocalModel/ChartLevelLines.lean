import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Core
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FramingScale
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.CoreShift
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.LevelLines
import Canon.Other.Proofs.Lemmas.Skein.LineKink.Splice
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.LocalModels

/-!
# Links straightened across a level in a chart

Let a function of a three-manifold be affine in the first coordinate of a positive chart over its
box, and let a link cross one of its levels transversally, only in the middle square of the chart.
Then an isotopy carries the link to one which, for the nearby values of the function, consists of
straight lines through given points of the square, framed by the unit vector along the first axis
of the square.

## Main results

* `Canon.Skein.Level.exists_chart_straight_lines`
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Level

open LineKink (Space framed)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : ManifoldOrientation (𝓡 3) M} {T : Space → M}
  {L : FramedLink (𝓡 3) M}

omit [T2Space M] in
/-- Framed points over the range of a chart are read in it. -/
lemma framed_invFun (hT : IsPositiveEmbedding o T) {z : TangentBundle (𝓡 3) M}
    (hz : z.proj ∈ range T) :
    framed (𝓡 3) T (invFun T z.proj, (tangentMap (𝓡 3) (𝓡 3) (invFun T) z).2) = z := by
  have hψ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun T) z.proj := by
    obtain ⟨q, hq⟩ := hz
    rw [← hq]
    exact contMDiffAt_invFun hT.2.1 hT.1 (hT.bijective_mfderiv q)
  show tangentMap (𝓡 3) (𝓡 3) T (tangentMap (𝓡 3) (𝓡 3) (invFun T) z) = z
  rw [← tangentMap_comp_at z (hT.2.1.mdifferentiableAt (by simp))
    (hψ.mdifferentiableAt (by simp))]
  have he : T ∘ invFun T =ᶠ[𝓝 z.proj] id :=
    eventually_of_mem (hT.1.isOpen_range.mem_nhds hz) fun y hy => invFun_eq hy
  rw [tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
  rfl

omit [T2Space M] in
/-- The point and the vector of the framed points of a component, read in a chart, depend smoothly
on the parameter while the component is in the range of the chart. -/
lemma contDiffAt_chart_band (hT : IsPositiveEmbedding o T) (i : Fin L.numComponents) {u : ℝ}
    (hu : L.curve i u ∈ range T) :
    ContDiffAt ℝ ∞ (fun t => invFun T (L.curve i t)) u ∧
      ContDiffAt ℝ ∞ (fun t => (tangentMap (𝓡 3) (𝓡 3) (invFun T) (L.band i t)).2) u := by
  have hr := hT.1.isOpen_range
  have hψ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFun T) (range T) := fun y hy => by
    obtain ⟨q, rfl⟩ := hy
    exact (contMDiffAt_invFun hT.2.1 hT.1 (hT.bijective_mfderiv q)).contMDiffWithinAt
  have ht : ContMDiffOn (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) (invFun T))
      (TotalSpace.proj ⁻¹' range T) :=
    (hψ.contMDiffOn_tangentMapWithin le_rfl hr.uniqueMDiffOn).congr fun b hb =>
      (tangentMapWithin_eq_tangentMap (hr.uniqueMDiffWithinAt hb)
        (((hψ _ hb).contMDiffAt (hr.mem_nhds hb)).mdifferentiableAt (by simp))).symm
  have h := ((ht.contMDiffAt ((hr.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
    (show (L.band i u).proj ∈ range T from hu))).comp u (L.isFramedLinkBand.smooth i u))
  exact ⟨contMDiffAt_iff_contDiffAt.1
      ((Bundle.contMDiff_proj (IB := 𝓡 3) _).contMDiffAt.comp u h :),
    contMDiffAt_iff_contDiffAt.1
      ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 3)).contMDiffAt.comp u h :)⟩

omit [T2Space M] in
/-- Near a transverse crossing of the middle level of a chart a link is a framed graph over the
levels inside the box of the chart. -/
lemma exists_chart_graph (hT : IsPositiveEmbedding o T) (i : Fin L.numComponents) {t₀ : ℝ}
    {p : Space} (hp : L.curve i t₀ = T p) (hp0 : p 0 = 0) (hpb : p ∈ modelBox)
    (hd : deriv (fun u => invFun T (L.curve i u) 0) t₀ ≠ 0) :
    ∃ (δ : ℝ) (c : ℝ → Plane) (F : ℝ → Space) (U : Set ℝ),
      0 < δ ∧ IsOpen U ∧ t₀ ∈ U ∧ ContDiffOn ℝ ∞ c (Ioo (-δ) δ) ∧
      ContDiffOn ℝ ∞ F (Ioo (-δ) δ) ∧ c 0 = across p ∧
      LinearIndependent ℝ ![join 1 (deriv c 0), F 0] ∧
      (∀ r ∈ Ioo (-δ) δ, join r (c r) ∈ modelBox ∧
        framed (𝓡 3) T (join r (c r), F r) ∈ L.support) ∧
      ∀ u ∈ U, ∃ q ∈ modelBox, L.curve i u = T q ∧
        (q 0 ∈ Ioo (-δ) δ → L.band i u = framed (𝓡 3) T (join (q 0) (c (q 0)), F (q 0))) := by
  set γ : ℝ → Space := fun u => invFun T (L.curve i u) with hγdef
  set W : ℝ → Space := fun u => (tangentMap (𝓡 3) (𝓡 3) (invFun T) (L.band i u)).2
  have hcont : Continuous (L.curve i) := (L.contMDiff_curve i).continuous
  set O : Set ℝ := L.curve i ⁻¹' (T '' modelBox)
  have hOo : IsOpen O := (hT.1.isOpenMap _ isOpen_modelBox).preimage hcont
  have hsm : ∀ u ∈ O, ContDiffAt ℝ ∞ γ u ∧ ContDiffAt ℝ ∞ W u := fun u hu =>
    contDiffAt_chart_band hT i (image_subset_range _ _ hu)
  have hγO : ∀ u ∈ O, T (γ u) = L.curve i u ∧ γ u ∈ modelBox := fun u ⟨q, hq, e⟩ => by
    have e' : γ u = q := by
      show invFun T (L.curve i u) = q
      rw [← e]; exact leftInverse_invFun hT.1.injective q
    exact ⟨e' ▸ e, e' ▸ hq⟩
  have hband : ∀ u ∈ O, L.band i u = framed (𝓡 3) T (γ u, W u) := fun u hu =>
    (framed_invFun hT (z := L.band i u) (image_subset_range _ _ hu)).symm
  have ht₀ : t₀ ∈ O := ⟨p, hpb, hp.symm⟩
  have hγ₀ : γ t₀ = p := by
    show invFun T (L.curve i t₀) = p
    rw [hp]; exact leftInverse_invFun hT.1.injective p
  set f : ℝ → ℝ := fun u => γ u 0
  have hf : ∀ u ∈ O, ContDiffAt ℝ ∞ f u := fun u hu =>
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt.comp u (hsm u hu).1
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hft := hf t₀ ht₀
  have h0 : f t₀ = 0 := by simp [f, hγ₀, hp0]
  let Le : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd)
  have hL : HasFDerivAt f (Le : ℝ →L[ℝ] ℝ) t₀ :=
    (hft.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv hd
  set h := hft.localInverse hL hn
  have hh0 : h 0 = t₀ := by
    rw [← h0]
    exact hft.localInverse_apply_image hL hn
  have hhc : ContDiffAt ℝ ∞ h 0 := h0 ▸ hft.to_localInverse hL hn
  have hhev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ h r ∧ f (h r) = r ∧ h r ∈ O := by
    let e := hft.toOpenPartialHomeomorph f hL hn
    have hne : ∀ᶠ u in 𝓝 t₀, deriv f u ≠ 0 ∧ u ∈ O := by
      have hfO : ContDiffOn ℝ ∞ f O := fun x hx => (hf x hx).contDiffWithinAt
      exact ((hfO.continuousOn_deriv_of_isOpen hOo (by simp)).continuousAt
        (hOo.mem_nhds ht₀) |>.eventually_ne hd).and (hOo.mem_nhds ht₀)
    have hright : ∀ᶠ r in 𝓝 (0 : ℝ), f (h r) = r :=
      h0 ▸ (hft.hasStrictFDerivAt' hL hn).eventually_right_inverse
    have htar : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ e.target := e.open_target.mem_nhds
      (h0 ▸ hft.image_mem_toOpenPartialHomeomorph_target hL hn)
    filter_upwards [hright, htar, hhc.continuousAt.eventually (hh0.symm ▸ hne)] with r h1 h2 h3
    exact ⟨e.contDiffAt_symm_deriv h3.1 h2 ((hf _ h3.2).differentiableAt hn).hasDerivAt
      (hf _ h3.2), h1, h3.2⟩
  obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff.1 hhev
  have hJ' : ∀ r ∈ Ioo (-δ) δ, ContDiffAt ℝ ∞ h r ∧ f (h r) = r ∧ h r ∈ O := fun r hr =>
    hJ (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hr)
  obtain ⟨U, hU, hUo, htU⟩ :=
    eventually_nhds_iff.1 (hft.hasStrictFDerivAt' hL hn).eventually_left_inverse
  have hgraph : ∀ r ∈ Ioo (-δ) δ, join r (across (γ (h r))) = γ (h r) := fun r hr => by
    conv_rhs => rw [← join_across (γ (h r))]
    rw [show γ (h r) 0 = r from (hJ' r hr).2.1]
  refine ⟨δ, fun r => across (γ (h r)), fun r => W (h r), U ∩ O, hδ, hUo.inter hOo, ⟨htU, ht₀⟩,
    fun r hr => ?_, fun r hr => ?_, by simp only [hh0, hγ₀], ?_, fun r hr => ?_, fun u hu => ?_⟩
  · exact (across.contDiff.contDiffAt.comp r
      ((hsm _ (hJ' r hr).2.2).1.comp r (hJ' r hr).1)).contDiffWithinAt
  · exact ((hsm _ (hJ' r hr).2.2).2.comp r (hJ' r hr).1).contDiffWithinAt
  · have h0' : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
    have hco : HasDerivAt (γ ∘ h) (deriv h 0 • deriv γ t₀) 0 :=
      ((hsm t₀ ht₀).1.differentiableAt hn).hasDerivAt.scomp_of_eq 0
        ((hJ' 0 h0').1.differentiableAt hn).hasDerivAt hh0.symm
    have hlev : deriv h 0 * deriv γ t₀ 0 = 1 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hco).unique
        ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds h0'] with r hr
          exact (hJ' r hr).2.1)) :)
    have hjoin : join 1 (deriv (fun r => across (γ (h r))) 0) = deriv h 0 • deriv γ t₀ := by
      rw [(show HasDerivAt (fun r => across (γ (h r))) (across (deriv h 0 • deriv γ t₀)) 0 from
        across.hasFDerivAt.comp_hasDerivAt 0 hco).deriv]
      conv_rhs => rw [← join_across (deriv h 0 • deriv γ t₀)]
      rw [PiLp.smul_apply, smul_eq_mul, hlev]
    have hind := L.isFramedLinkBand.independent i t₀
    have hv : curveVelocity (𝓡 3) (L.curve i) t₀ =
        mfderiv (𝓡 3) (𝓡 3) T (γ t₀) (deriv γ t₀ : Space) := by
      have he : L.curve i =ᶠ[𝓝 t₀] T ∘ γ :=
        eventually_of_mem (hOo.mem_nhds ht₀) fun x hx => (hγO x hx).1.symm
      rw [curveVelocity, he.mfderiv_eq, mfderiv_comp t₀ (hT.2.1.mdifferentiableAt (by simp))
        ((contMDiffAt_iff_contDiffAt.2 (hsm t₀ ht₀).1).mdifferentiableAt (by simp)),
        mfderiv_eq_fderiv]
      rfl
    have hb : (L.band i t₀).2 = mfderiv (𝓡 3) (𝓡 3) T (γ t₀) (W t₀) :=
      congrArg (fun z : TangentBundle (𝓡 3) M => (z.2 : Space)) (hband t₀ ht₀)
    have hind' : LinearIndependent ℝ ![deriv γ t₀, W t₀] := by
      refine LinearIndependent.of_comp (show Space →ₗ[ℝ] Space from
        (mfderiv (𝓡 3) (𝓡 3) T (γ t₀)).toLinearMap) ?_
      have hind₁ : LinearIndependent ℝ (M := Space)
          ![curveVelocity (𝓡 3) (L.curve i) t₀, (L.band i t₀).2] := hind
      rw [hv, hb] at hind₁
      convert hind₁ using 1
      funext k
      fin_cases k <;> rfl
    rw [hjoin]
    simp only [hh0]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hind' (x * deriv h 0) y
      (by rwa [← smul_smul])
    exact ⟨(mul_eq_zero.1 hx).resolve_right fun h' => by simp [h'] at hlev, hy⟩
  · rw [hgraph r hr]
    exact ⟨(hγO _ (hJ' r hr).2.2).2,
      mem_iUnion.2 ⟨i, h r, hband _ (hJ' r hr).2.2⟩⟩
  · refine ⟨γ u, (hγO u hu.2).2, (hγO u hu.2).1.symm, fun hq => ?_⟩
    simp only [show h (γ u 0) = u from hU u hu.1]
    rw [show join (γ u 0) (across (γ u)) = γ u from join_across _]
    exact hband u hu.2

variable {Lev : M → ℝ} {s ε : ℝ}

omit [T2Space M] in
/-- A link that crosses a level transversally, only in the middle square of a chart in which the
levels are affine in the first coordinate, consists for nearby values of finitely many framed
graphs over the levels, one through each crossing. -/
theorem exists_chart_level_graphs (hT : IsPositiveEmbedding o T) (hLev : Continuous Lev)
    (hε : 0 < ε) (haff : ∀ q ∈ modelBox, Lev (T q) = s + ε * q 0) {n : ℕ}
    (hn : (L.image ∩ Lev ⁻¹' {s}).encard = n)
    (hsq : L.image ∩ Lev ⁻¹' {s} ⊆ T '' {q | q 0 = 0 ∧ across q ∈ square})
    (hd : ∀ i t, Lev (L.curve i t) = s → deriv (fun u => Lev (L.curve i u)) t ≠ 0) :
    ∃ (δ : ℝ) (c : Fin n → ℝ → Plane) (F : Fin n → ℝ → Space),
      0 < δ ∧ δ ≤ 1 ∧ (∀ m, ContDiffOn ℝ ∞ (c m) (Ioo (-δ) δ)) ∧
      (∀ m, ContDiffOn ℝ ∞ (F m) (Ioo (-δ) δ)) ∧ Injective (fun m => c m 0) ∧
      (∀ m, c m 0 ∈ square) ∧ (∀ m, LinearIndependent ℝ ![join 1 (deriv (c m) 0), F m 0]) ∧
      (∀ m, ∀ r ∈ Ioo (-δ) δ, join r (c m r) ∈ modelBox ∧
        framed (𝓡 3) T (join r (c m r), F m r) ∈ L.support) ∧
      ∀ z ∈ L.support, |Lev z.proj - s| < ε * δ →
        ∃ m, ∃ r ∈ Ioo (-δ) δ, z = framed (𝓡 3) T (join r (c m r), F m r) := by
  set P := L.image ∩ Lev ⁻¹' {s}
  have hfin : P.Finite := finite_of_encard_eq_coe hn
  have := hfin.fintype
  let eP : P ≃ Fin n := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard, hn]; rfl)
  let pt : Fin n → P := eP.symm
  have hrep : ∀ m, ∃ i t q, L.curve i t = (pt m : M) ∧ T q = (pt m : M) ∧ q 0 = 0 ∧
      across q ∈ square := fun m => by
    obtain ⟨i, t, h⟩ := FramedLink.mem_image.1 (pt m).2.1
    obtain ⟨q, ⟨h0, h1⟩, e⟩ := hsq (pt m).2
    exact ⟨i, t, q, h, e, h0, h1⟩
  choose i t q ht hq hq0 hq1 using hrep
  have hqb : ∀ m, q m ∈ modelBox := fun m k => by
    obtain ⟨h1, h2⟩ := (hq1 m : |across (q m) 0| < 1 ∧ |across (q m) 1| < 1)
    fin_cases k
    · simp [hq0 m]
    · simpa [across_apply] using h1
    · simpa [across_apply] using h2
  have hgr := fun m => exists_chart_graph (L := L) hT (i m) (t₀ := t m)
    ((ht m).trans (hq m).symm) (hq0 m) (hqb m) (by
      have h := hd (i m) (t m) (by rw [ht m]; exact (pt m).2.2)
      intro h0
      refine h ?_
      have hev : (fun u => Lev (L.curve (i m) u)) =ᶠ[𝓝 (t m)]
          fun u => s + ε * invFun T (L.curve (i m) u) 0 := by
        have hopen : IsOpen (L.curve (i m) ⁻¹' (T '' modelBox)) :=
          (hT.1.isOpenMap _ isOpen_modelBox).preimage (L.contMDiff_curve (i m)).continuous
        filter_upwards [hopen.mem_nhds
          (show L.curve (i m) (t m) ∈ T '' modelBox from ⟨q m, hqb m, (hq m).trans (ht m).symm⟩)]
          with u ⟨v, hv, e⟩
        rw [← e, haff v hv, leftInverse_invFun hT.1.injective v]
      rw [hev.deriv_eq]
      simp [h0])
  choose d c F U hdpos hUo htU hc hF hc0 hli hin hU using hgr
  set O : Fin L.numComponents → Set ℝ := fun j => {u | ∃ m, i m = j ∧ ∃ k : ℤ, u - k ∈ U m}
  have hO : ∀ j, IsOpen (O j) := fun j => by
    have : O j = ⋃ m, ⋃ (_ : i m = j), ⋃ k : ℤ, (fun u : ℝ => u - k) ⁻¹' U m := by
      ext u; simp [O]
    rw [this]
    exact isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_iUnion fun k =>
      (hUo m).preimage (by fun_prop)
  set Q : Set M := ⋃ j, L.curve j '' (Icc 0 1 \ O j)
  have hQ : IsCompact Q := isCompact_iUnion fun j =>
    (isCompact_Icc.diff (hO j)).image (L.contMDiff_curve j).continuous
  have hsQ : s ∉ Lev '' Q := by
    rintro ⟨x, hx, hxs⟩
    obtain ⟨j, u, ⟨-, hu⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm⟩ : ∃ m, pt m = ⟨L.curve j u, L.proj_band_mem_image j u, hxs⟩ :=
      ⟨eP _, eP.symm_apply_apply _⟩
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective (i m) j (t m) u
      (show L.curve (i m) (t m) = L.curve j u by rw [ht m, hm])
    exact hu ⟨m, rfl, k, by rw [hk, add_sub_cancel_right]; exact htU m⟩
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.isOpen_iff.1 (hQ.image hLev).isClosed.isOpen_compl s hsQ
  obtain ⟨δ, ⟨⟨hδρ, hδd⟩, hδ1⟩, hδ⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (s := Ioi (0 : ℝ)) (((eventually_lt_nhds (show (0 : ℝ) < ρ / ε from div_pos hρ hε)).and
      (eventually_all.2 fun m => eventually_le_nhds (hdpos m))).and
        (eventually_le_nhds one_pos))).and self_mem_nhdsWithin).exists
  have hsub : ∀ m, Ioo (-δ) δ ⊆ Ioo (-d m) (d m) := fun m =>
    Ioo_subset_Ioo (neg_le_neg (hδd m)) (hδd m)
  refine ⟨δ, c, F, hδ, hδ1, fun m => (hc m).mono (hsub m), fun m => (hF m).mono (hsub m),
    fun m m' h => ?_, fun m => ?_, hli, fun m r hr => hin m r (hsub m hr), fun z hz hzs => ?_⟩
  · refine eP.symm.injective (Subtype.ext ?_)
    show (pt m : M) = pt m'
    rw [← hq m, ← hq m', ← join_across (q m), ← join_across (q m'), hq0, hq0, ← hc0, ← hc0]
    exact congrArg (fun x => T (join 0 x)) h
  · rw [hc0 m]; exact hq1 m
  · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hz
    have hfr : L.band j (Int.fract u) = L.band j u := by
      rw [Int.fract]
      simpa using (L.isFramedLinkBand.periodic j).sub_int_mul_eq (x := u) ⌊u⌋
    by_cases hu : Int.fract u ∈ O j
    · obtain ⟨m, rfl, k, hk⟩ := hu
      have hb : L.band (i m) (Int.fract u - k) = L.band (i m) u := by
        rw [← hfr]
        simpa using (L.isFramedLinkBand.periodic (i m)).sub_int_mul_eq (x := Int.fract u) k
      obtain ⟨v, hv, hcv, hband⟩ := hU m _ hk
      have hlev : Lev (L.band (i m) u).proj = s + ε * v 0 := by
        rw [← haff v hv, ← hcv]
        exact congrArg Lev (congrArg TotalSpace.proj hb).symm
      rw [hlev, add_sub_cancel_left, abs_mul, abs_of_pos hε, mul_lt_mul_iff_right₀ hε] at hzs
      exact ⟨m, v 0, abs_lt.1 hzs, hb ▸ hband (hsub m (abs_lt.1 hzs))⟩
    · refine absurd ?_ (hρQ (show Lev (L.band j u).proj ∈ Metric.ball s ρ by
        rw [Metric.mem_ball, Real.dist_eq]
        exact hzs.trans_le (by rw [lt_div_iff₀ hε] at hδρ; linarith)))
      exact mem_image_of_mem _ (mem_iUnion.2 ⟨j, Int.fract u,
        ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hu⟩, congrArg TotalSpace.proj hfr⟩)

/-- A link that crosses a level transversally, only in the middle square of a chart in which the
levels are affine in the first coordinate, is isotopic to one that for nearby values consists of
straight lines through given points of the square, framed by the first unit vector of the
square. -/
theorem exists_chart_straight_lines (hT : IsPositiveEmbedding o T) (hLev : Continuous Lev)
    (hε : 0 < ε) (haff : ∀ q ∈ modelBox, Lev (T q) = s + ε * q 0) {n : ℕ}
    (hn : (L.image ∩ Lev ⁻¹' {s}).encard = n)
    (hsq : L.image ∩ Lev ⁻¹' {s} ⊆ T '' {q | q 0 = 0 ∧ across q ∈ square})
    (hd : ∀ i t, Lev (L.curve i t) = s → deriv (fun u => Lev (L.curve i u)) t ≠ 0)
    {b : Fin n → Plane} (hb : Injective b) (hbS : ∀ m j, |b m j| ≤ 1 / 2) :
    ∃ (L' : FramedLink (𝓡 3) M) (δ : ℝ), L.IsIsotopic L' ∧ 0 < δ ∧ δ < 1 ∧
      (∀ m r, |r| ≤ δ → framed (𝓡 3) T (join r (b m), !₂[0, 1, 0]) ∈ L'.support) ∧
      ∀ z ∈ L'.support, |Lev z.proj - s| ≤ ε * δ →
        ∃ m r, |r| ≤ δ ∧ z = framed (𝓡 3) T (join r (b m), !₂[0, 1, 0]) := by
  obtain ⟨δ₁, c, F, hδ₁, hδ₁1, hc, hF, hcinj, hcS, hli, hin, hgraph⟩ :=
    exists_chart_level_graphs hT hLev hε haff hn hsq hd
  set δ₀ := δ₁ / 2 with hδ₀def
  have hδ₀ : 0 < δ₀ := half_pos hδ₁
  have hsub : Ioo (0 - δ₀) (0 + δ₀) ⊆ Ioo (-δ₁) δ₁ := by
    rw [zero_sub, zero_add]
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  have hbS' : ∀ m, b m ∈ square := fun m =>
    ⟨(hbS m 0).trans_lt (by norm_num), (hbS m 1).trans_lt (by norm_num)⟩
  obtain ⟨g, D, δ, hδ, hδ₀', hD, hDS, hgs, hgC, hg0, hgi, hgd, hglev, hgline⟩ :=
    exists_framed_straightening (t := 0) hδ₀ (fun m => (hc m).mono hsub) hcinj hcS hb hbS'
      (fun m => (hF m).mono hsub) hli (σ := fun _ => 1) fun _ => .inl rfl
  set C := columns (0 - δ₀) (0 + δ₀) D
  have hCb : C ⊆ modelBox := fun p hp k => by
    obtain ⟨h0, h1⟩ := mem_columns.1 hp
    obtain ⟨h2, h3⟩ := (hDS h1 : |across p 0| < 1 ∧ |across p 1| < 1)
    fin_cases k
    · show |p 0| < 1
      exact abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩
    · simpa [across_apply] using h2
    · simpa [across_apply] using h3
  obtain ⟨h, hh, hhC, hhout⟩ := GraphModel.exists_isIsotopicToIdIn_pieces (o := o) (ι := Unit)
    (φ := fun _ => T) (fun _ => hT) (g := fun _ => g) (fun _ => hgs) (C := fun _ => C)
    (fun _ => isCompact_columns _ _ hD) (fun _ => hgC) (fun _ => hg0) (fun _ => hgi)
    (fun _ => hgd) (fun a b hne => absurd (Subsingleton.elim a b) hne) (U := univ)
    (fun _ => subset_univ _)
  have hact : h ∘ T = T ∘ g 1 := funext fun p => by
    by_cases hp : p ∈ C
    · exact hhC () p hp
    · rw [comp_apply, comp_apply, hgC 1 p hp, hhout _ fun _ ⟨p', hp', e⟩ =>
        hp (hT.1.injective e ▸ hp')]
  obtain ⟨e, he⟩ := hh.exists_diffeomorph
  have hhm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x) := fun x => by
    rw [← he]; exact (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  set L₁ := L.map hh.contMDiff hh.injective hhm
  have hg1 : ContDiff ℝ ∞ (g 1) := hgs.comp (contDiff_const.prodMk contDiff_id)
  have hpush : ∀ v : Space × Space, tangentMap (𝓡 3) (𝓡 3) h (framed (𝓡 3) T v) =
      framed (𝓡 3) T (g 1 v.1, fderiv ℝ (g 1) v.1 v.2) := fun v => by
    rw [framed, ← tangentMap_comp_at _ (hh.contMDiff.mdifferentiableAt (by simp))
      (hT.2.1.mdifferentiableAt (by simp)), hact, tangentMap_comp_at _
      (hT.2.1.mdifferentiableAt (by simp)) (hg1.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    refine congrArg (tangentMap (𝓡 3) (𝓡 3) T) (TotalSpace.ext rfl (heq_of_eq ?_))
    show mfderiv (𝓡 3) (𝓡 3) (g 1) v.1 v.2 = _
    rw [mfderiv_eq_fderiv]
    rfl
  have hline : ∀ m r, |r| ≤ δ → ∃ a > 0, tangentMap (𝓡 3) (𝓡 3) h
      (framed (𝓡 3) T (join r (c m r), F m r)) =
        framed (𝓡 3) T (join r (b m), !₂[0, a, 0]) := fun m r hr => by
    obtain ⟨hl, hf⟩ := hgline m
    obtain ⟨a, ha, e⟩ := hf r (by rwa [sub_zero])
    refine ⟨a, by simpa using ha, ?_⟩
    rw [hpush, hl r (by rw [sub_zero]; linarith), e]
  have hsupp : L₁.support = tangentMap (𝓡 3) (𝓡 3) h '' L.support := FramedLink.support_map _ _ _ _
  have hmem : ∀ m r, |r| ≤ δ →
      ∃ a > 0, framed (𝓡 3) T (join r (b m), !₂[0, a, 0]) ∈ L₁.support := fun m r hr => by
    obtain ⟨a, ha, e⟩ := hline m r hr
    exact ⟨a, ha, hsupp.superset ⟨_, (hin m r (abs_lt.1 (by linarith [abs_nonneg r]))).2, e⟩⟩
  have honly : ∀ z ∈ L₁.support, |Lev z.proj - s| ≤ ε * δ →
      ∃ m r, |r| ≤ δ ∧ ∃ a > 0, z = framed (𝓡 3) T (join r (b m), !₂[0, a, 0]) := by
    intro z hz hzs
    obtain ⟨z₀, hz₀, rfl⟩ := hsupp.subset hz
    have hproj : (tangentMap (𝓡 3) (𝓡 3) h z₀).proj = h z₀.proj := rfl
    rw [hproj] at hzs
    have hnear : |Lev z₀.proj - s| < ε * δ₁ := by
      by_cases hC : z₀.proj ∈ T '' C
      · obtain ⟨p, hp, ep⟩ := hC
        rw [← ep, haff p (hCb hp), add_sub_cancel_left, abs_mul, abs_of_pos hε,
          mul_lt_mul_iff_right₀ hε]
        obtain ⟨h0, -⟩ := mem_columns.1 hp
        exact abs_lt.2 ⟨by linarith [h0.1], by linarith [h0.2]⟩
      · rw [hhout _ fun _ => hC] at hzs
        exact hzs.trans_lt ((mul_lt_mul_iff_right₀ hε).2 (by linarith))
    obtain ⟨m, r, hr, rfl⟩ := hgraph z₀ hz₀ hnear
    have hbox : g 1 (join r (c m r)) ∈ modelBox := by
      by_cases hC : g 1 (join r (c m r)) ∈ C
      · exact hCb hC
      · rw [hgi 1 (hgC 1 _ hC)]; exact (hin m r hr).1
    have hz' : |g 1 (join r (c m r)) 0| ≤ δ := by
      rw [show (framed (𝓡 3) T (join r (c m r), F m r)).proj = T (join r (c m r)) from rfl,
        show h (T (join r (c m r))) = T (g 1 (join r (c m r))) from congrFun hact _,
        haff _ hbox, add_sub_cancel_left, abs_mul, abs_of_pos hε,
        mul_le_mul_iff_of_pos_left hε] at hzs
      exact hzs
    have hr2 : |r| ≤ 2 * δ := by
      simpa [join_zero] using hglev (join r (c m r)) (by simpa using hz')
    rw [(hgline m).1 r (by rwa [sub_zero]), join_zero] at hz'
    obtain ⟨a, ha, e⟩ := hline m r hz'
    exact ⟨m, r, hz', a, ha, e⟩
  -- the framings become unit vectors
  let β : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  let β' : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  let χ : Space → ℝ := fun p => β (p 0) * β' (p 1) * β' (p 2)
  have hχ : ContDiff ℝ ∞ χ := by
    have := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)
    exact ((β.contDiff.comp (this 0)).mul (β'.contDiff.comp (this 1))).mul
      (β'.contDiff.comp (this 2))
  have hχ01 : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1 := fun p =>
    ⟨mul_nonneg (mul_nonneg β.nonneg β'.nonneg) β'.nonneg,
      mul_le_one₀ (mul_le_one₀ β.le_one β'.nonneg β'.le_one) β'.nonneg β'.le_one⟩
  have hχsupp : ∀ p, χ p ≠ 0 → |p 0| < δ ∧ |p 1| < 3 / 4 ∧ |p 2| < 3 / 4 := fun p hp => by
    simp only [χ, mul_ne_zero_iff] at hp
    refine ⟨?_, ?_, ?_⟩ <;> by_contra hc
    · exact hp.1.1 (β.zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.1 hc))
    · exact hp.1.2 (β'.zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.1 hc))
    · exact hp.2 (β'.zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.1 hc))
  set S : Set Space := {p | |p 0| ≤ δ ∧ |p 1| ≤ 3 / 4 ∧ |p 2| ≤ 3 / 4}
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · simp only [S, ofPred_and]
      exact (isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 3)).subset fun p hp => ?_
      obtain ⟨h0, h1, h2⟩ := hp
      rw [mem_closedBall_zero_iff]
      have h := EuclideanSpace.norm_sq_eq p
      rw [Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs] at h
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), norm_nonneg p]
  classical
  let κ : TangentBundle (𝓡 3) M → ℝ := fun z =>
    if z.proj ∈ range T then
      χ (invFun T z.proj) * ((show Space from (tangentMap (𝓡 3) (𝓡 3) (invFun T) z).2) 1 - 1)
    else 0
  have hκ : ∀ (q v : Space), κ (framed (𝓡 3) T (q, v)) = χ q * (v 1 - 1) := fun q v => by
    have e := framed_invFun hT (z := framed (𝓡 3) T (q, v)) ⟨q, rfl⟩
    have hq : invFun T (framed (𝓡 3) T (q, v)).proj = q := leftInverse_invFun hT.1.injective q
    rw [show κ (framed (𝓡 3) T (q, v)) = _ from if_pos ⟨q, rfl⟩, hq]
    rw [hq] at e
    have e2 : ((tangentMap (𝓡 3) (𝓡 3) (invFun T) (framed (𝓡 3) T (q, v))).2 : Space) = v :=
      (hT.bijective_mfderiv q).injective (eq_of_heq (TotalSpace.mk.inj e).2)
    rw [e2]
  have hpos : ∀ z ∈ L₁.support, 0 < 1 + κ z := fun z hz => by
    by_cases hne : z.proj ∈ range T ∧ χ (invFun T z.proj) ≠ 0
    · obtain ⟨⟨q, hq⟩, hχ0⟩ := hne
      rw [← hq, leftInverse_invFun hT.1.injective q] at hχ0
      obtain ⟨h0, h1, h2⟩ := hχsupp q hχ0
      have hqb : q ∈ modelBox := fun k => by
        fin_cases k
        · show |q 0| < 1
          linarith
        · show |q 1| < 1
          linarith
        · show |q 2| < 1
          linarith
      obtain ⟨m, r, -, a, ha, rfl⟩ := honly z hz (by
        rw [← hq, haff q hqb, add_sub_cancel_left, abs_mul, abs_of_pos hε]
        exact (mul_le_mul_iff_of_pos_left hε).2 h0.le)
      rw [hκ]
      simp
      obtain ⟨hc0, hc1⟩ := hχ01 (join r (b m))
      rcases hc0.eq_or_lt with hc | hc
      · rw [← hc]; norm_num
      · nlinarith [mul_pos hc ha]
    · simp only [κ]
      split_ifs with hr
      · rw [not_not.1 fun h' => hne ⟨hr, h'⟩]; norm_num
      · norm_num
  have hκs : ∀ i u, ContDiffAt ℝ ∞ (fun t => κ (L₁.band i t)) u := fun i u => by
    by_cases hu : L₁.curve i u ∈ range T
    · obtain ⟨h1, h2⟩ := contDiffAt_chart_band (L := L₁) hT i hu
      refine ((hχ.contDiffAt.comp u h1).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt.comp u h2).sub
          (contDiffAt_const (c := (1 : ℝ))))).congr_of_eventuallyEq ?_
      filter_upwards [(hT.1.isOpen_range.preimage
        (L₁.contMDiff_curve i).continuous).mem_nhds hu] with t ht
      exact if_pos ht
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hcl : IsClosed (T '' S) := (hSc.image hT.1.continuous).isClosed
      filter_upwards [(hcl.isOpen_compl.preimage (L₁.contMDiff_curve i).continuous).mem_nhds
        fun hS => hu (image_subset_range _ _ hS)] with t ht
      show κ (L₁.band i t) = 0
      simp only [κ]
      split_ifs with hr
      · refine mul_eq_zero_of_left (not_not.1 fun hne => ht ⟨_, ?_, invFun_eq hr⟩) _
        obtain ⟨h0, h1, h2⟩ := hχsupp _ hne
        exact ⟨h0.le, h1.le, h2.le⟩
      · rfl
  obtain ⟨L₂, hiso₂, hsupp₂⟩ := L₁.exists_isIsotopic_scale (ρ := fun z => (1 + κ z)⁻¹)
    (fun i => contDiff_iff_contDiffAt.2 fun u =>
      (contDiffAt_const.add (hκs i u)).inv (hpos _ (mem_iUnion.2 ⟨i, u, rfl⟩)).ne')
    fun z hz => inv_pos.2 (hpos z hz)
  have hfix : ∀ m r (a : ℝ), |r| ≤ δ / 2 → 0 < a →
      (⟨_, (1 + κ (framed (𝓡 3) T (join r (b m), !₂[0, a, 0])))⁻¹ •
        (framed (𝓡 3) T (join r (b m), !₂[0, a, 0])).2⟩ : TangentBundle (𝓡 3) M) =
        framed (𝓡 3) T (join r (b m), !₂[0, 1, 0]) := fun m r a hr ha => by
    have e1 : join r (b m) 1 = b m 0 := by simp [join]
    have e2 : join r (b m) 2 = b m 1 := by simp [join]
    have hone : χ (join r (b m)) = 1 := by
      simp only [χ, e1, e2]
      rw [β.one_of_mem_closedBall (by simpa [Real.dist_eq] using hr),
        β'.one_of_mem_closedBall (by simpa [Real.dist_eq, β'] using hbS m 0),
        β'.one_of_mem_closedBall (by simpa [Real.dist_eq, β'] using hbS m 1)]
      norm_num
    rw [hκ, hone]
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    refine ((mfderiv (𝓡 3) (𝓡 3) T (join r (b m))).map_smul _ _).symm.trans
      (congrArg (mfderiv (𝓡 3) (𝓡 3) T (join r (b m))) ?_)
    show (1 + 1 * ((!₂[0, a, 0] : Space) 1 - 1))⁻¹ • (!₂[0, a, 0] : Space) = !₂[0, 1, 0]
    ext k; fin_cases k <;> simp [ha.ne']
  refine ⟨L₂, δ / 2, .trans _ _ _ (hh.isIsotopic_map L hhm) hiso₂, half_pos hδ, by linarith,
    fun m r hr => ?_, fun z hz hzs => ?_⟩
  · obtain ⟨a, ha, hm⟩ := hmem m r (by linarith)
    exact hsupp₂.superset ⟨_, hm, hfix m r a hr ha⟩
  · obtain ⟨z₁, hz₁, rfl⟩ := hsupp₂.subset hz
    obtain ⟨m, r, hr, a, ha, rfl⟩ := honly z₁ hz₁
      (hzs.trans ((mul_le_mul_iff_of_pos_left hε).2 (by linarith)))
    have hbox : join r (b m) ∈ modelBox := fun k => by
      fin_cases k
      · show |join r (b m) 0| < 1
        rw [join_zero]; linarith
      · show |join r (b m) 1| < 1
        rw [show join r (b m) 1 = b m 0 by simp [join]]; linarith [hbS m 0]
      · show |join r (b m) 2| < 1
        rw [show join r (b m) 2 = b m 1 by simp [join]]; linarith [hbS m 1]
    have hr' : |r| ≤ δ / 2 := by
      change |Lev (T (join r (b m))) - s| ≤ _ at hzs
      rw [haff _ hbox, add_sub_cancel_left, abs_mul, abs_of_pos hε,
        mul_le_mul_iff_of_pos_left hε, join_zero] at hzs
      exact hzs
    exact ⟨m, r, hr', hfix m r a hr' ha⟩

end Canon.Skein.Level
