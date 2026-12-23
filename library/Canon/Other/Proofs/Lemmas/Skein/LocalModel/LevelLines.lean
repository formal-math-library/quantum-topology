import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.HorizontalFraming
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Links of space straightened across a level

Near a level which a link of space crosses transversally over a closed part of the plane the link
consists of finitely many framed graphs over the levels. A motion supported near them carries
these to straight lines through given points, framed along the first plane axis.

## Main results

* `Canon.Skein.Level.exists_level_graphs`
* `Canon.Skein.Level.exists_straight_lines`
-/

noncomputable section

open Set Filter Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Level

variable {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- Near a transverse crossing of the level zero a link is a framed graph over the levels. -/
lemma exists_graph (i : Fin K.numComponents) {t₀ : ℝ} (h0 : K.curve i t₀ 0 = 0)
    (hd : deriv (fun u => K.curve i u 0) t₀ ≠ 0) :
    ∃ (δ : ℝ) (c : ℝ → Plane) (F : ℝ → EuclideanSpace ℝ (Fin 3)) (U : Set ℝ),
      0 < δ ∧ IsOpen U ∧ t₀ ∈ U ∧ ContDiffOn ℝ ∞ c (Ioo (-δ) δ) ∧
      ContDiffOn ℝ ∞ F (Ioo (-δ) δ) ∧ c 0 = across (K.curve i t₀) ∧
      LinearIndependent ℝ ![join 1 (deriv c 0), F 0] ∧
      (∀ r ∈ Ioo (-δ) δ, (⟨join r (c r), F r⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∈ K.support) ∧
      ∀ u ∈ U, K.curve i u 0 ∈ Ioo (-δ) δ →
        K.band i u = ⟨join (K.curve i u 0) (c (K.curve i u 0)), F (K.curve i u 0)⟩ := by
  set γ := K.curve i
  set W : ℝ → EuclideanSpace ℝ (Fin 3) := fun u => (K.band i u).2
  have hγ : ContDiff ℝ ∞ γ := (K.contMDiff_curve i).contDiff
  have hW : ContDiff ℝ ∞ W :=
    ((contMDiff_snd_tangentBundle_modelSpace _ (𝓡 3)).comp (K.isFramedLinkBand.smooth i)).contDiff
  set f : ℝ → ℝ := fun u => γ u 0
  have hf : ContDiff ℝ ∞ f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hγ
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hft : ContDiffAt ℝ ∞ f t₀ := hf.contDiffAt
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd)
  have hL : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) t₀ :=
    (hft.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv hd
  set h := hft.localInverse hL hn
  have hh0 : h 0 = t₀ := by
    rw [← h0]
    exact hft.localInverse_apply_image hL hn
  have hhc : ContDiffAt ℝ ∞ h 0 := h0 ▸ hft.to_localInverse hL hn
  have hhev : ∀ᶠ r in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ h r ∧ f (h r) = r := by
    let e := hft.toOpenPartialHomeomorph f hL hn
    have hne : ∀ᶠ u in 𝓝 t₀, deriv f u ≠ 0 :=
      (hf.continuous_deriv (by simp)).continuousAt.eventually_ne hd
    have hright : ∀ᶠ r in 𝓝 (0 : ℝ), f (h r) = r :=
      h0 ▸ (hft.hasStrictFDerivAt' hL hn).eventually_right_inverse
    have htar : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ e.target := e.open_target.mem_nhds
      (h0 ▸ hft.image_mem_toOpenPartialHomeomorph_target hL hn)
    have hder : ∀ᶠ r in 𝓝 (0 : ℝ), deriv f (h r) ≠ 0 :=
      hhc.continuousAt.eventually (hh0.symm ▸ hne)
    filter_upwards [hright, htar, hder] with r h1 h2 h3
    exact ⟨e.contDiffAt_symm_deriv h3 h2 (hf.contDiffAt.differentiableAt hn).hasDerivAt
      hf.contDiffAt, h1⟩
  obtain ⟨δ, hδ, hJ⟩ := Metric.eventually_nhds_iff.1 hhev
  have hJ' : ∀ r ∈ Ioo (-δ) δ, ContDiffAt ℝ ∞ h r ∧ f (h r) = r := fun r hr =>
    hJ (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hr)
  obtain ⟨U, hU, hUo, htU⟩ :=
    eventually_nhds_iff.1 (hft.hasStrictFDerivAt' hL hn).eventually_left_inverse
  refine ⟨δ, fun r => across (γ (h r)), fun r => W (h r), U, hδ, hUo, htU, fun r hr => ?_,
    fun r hr => ?_, by simp only [hh0], ?_, fun r hr => ?_, fun u hu hr => ?_⟩
  · exact (across.contDiff.contDiffAt.comp r
      (hγ.contDiffAt.comp r (hJ' r hr).1)).contDiffWithinAt
  · exact (hW.contDiffAt.comp r (hJ' r hr).1).contDiffWithinAt
  · have h0' : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
    have hco : HasDerivAt (γ ∘ h) (deriv h 0 • deriv γ t₀) 0 :=
      ((hγ.differentiable hn t₀).hasDerivAt).scomp_of_eq 0
        ((hJ' 0 h0').1.differentiableAt hn).hasDerivAt hh0.symm
    have hlev : deriv h 0 * deriv γ t₀ 0 = 1 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hco).unique
        ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds h0'] with r hr
          exact (hJ' r hr).2)) :)
    have hjoin : join 1 (deriv (fun r => across (γ (h r))) 0) = deriv h 0 • deriv γ t₀ := by
      rw [(show HasDerivAt (fun r => across (γ (h r))) (across (deriv h 0 • deriv γ t₀)) 0 from
        across.hasFDerivAt.comp_hasDerivAt 0 hco).deriv]
      conv_rhs => rw [← join_across (deriv h 0 • deriv γ t₀)]
      rw [PiLp.smul_apply, smul_eq_mul, hlev]
    have hind : LinearIndependent ℝ ![deriv γ t₀, W t₀] := by
      rw [← curveVelocity_eq_deriv]
      exact K.isFramedLinkBand.independent i t₀
    rw [hjoin]
    simp only [hh0]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1 hind (x * deriv h 0) y
      (by rwa [← smul_smul])
    exact ⟨(mul_eq_zero.1 hx).resolve_right fun h' => by simp [h'] at hlev, hy⟩
  · refine mem_iUnion.2 ⟨i, h r, TotalSpace.ext ?_ HEq.rfl⟩
    show γ (h r) = join r (across (γ (h r)))
    conv_lhs => rw [← join_across (γ (h r))]
    rw [show γ (h r) 0 = r from (hJ' r hr).2]
  · have e : h (γ u 0) = u := hU u hu
    refine TotalSpace.ext ?_ ?_
    · show γ u = join (γ u 0) (across (γ (h (γ u 0))))
      rw [e, join_across]
    · show HEq (K.band i u).2 (W (h (γ u 0)))
      rw [e]
      exact HEq.rfl

/-- A link of space that crosses the level zero transversally over a closed part of the plane, and
only over the open square, consists near the level, over that part, of finitely many framed graphs
over the levels, one through each crossing. -/
theorem exists_level_graphs {Z : Set Plane} (hZ : IsClosed Z)
    (hfin : {x ∈ K.image | x 0 = 0 ∧ across x ∈ Z}.Finite)
    (hsq : ∀ x ∈ K.image, x 0 = 0 → across x ∈ Z → across x ∈ square)
    (hd : ∀ i t, K.curve i t 0 = 0 → across (K.curve i t) ∈ Z →
      deriv (fun u => K.curve i u 0) t ≠ 0) :
    ∃ (δ : ℝ) (c : Fin {x ∈ K.image | x 0 = 0 ∧ across x ∈ Z}.ncard → ℝ → Plane)
      (F : Fin {x ∈ K.image | x 0 = 0 ∧ across x ∈ Z}.ncard → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ (∀ m, ContDiffOn ℝ ∞ (c m) (Ioo (-δ) δ)) ∧
      (∀ m, ContDiffOn ℝ ∞ (F m) (Ioo (-δ) δ)) ∧ Injective (fun m => c m 0) ∧
      (∀ m, c m 0 ∈ square) ∧ (∀ m, LinearIndependent ℝ ![join 1 (deriv (c m) 0), F m 0]) ∧
      (∀ m, ∀ r ∈ Ioo (-δ) δ, (⟨join r (c m r), F m r⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∈ K.support) ∧
      ∀ z ∈ K.support, |z.proj 0| < δ → across z.proj ∈ Z →
        ∃ m, z = ⟨join (z.proj 0) (c m (z.proj 0)), F m (z.proj 0)⟩ := by
  set P := {x ∈ K.image | x 0 = 0 ∧ across x ∈ Z}
  have := hfin.fintype
  let eP : P ≃ Fin P.ncard :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  let pt : Fin P.ncard → P := eP.symm
  have hrep : ∀ m, ∃ i t, K.curve i t = (pt m : EuclideanSpace ℝ (Fin 3)) := fun m =>
    FramedLink.mem_image.1 (pt m).2.1
  choose i t ht using hrep
  have hgr := fun m => exists_graph (K := K) (i m) (t₀ := t m)
    (by rw [ht m]; exact (pt m).2.2.1)
    (hd _ _ (by rw [ht m]; exact (pt m).2.2.1) (by rw [ht m]; exact (pt m).2.2.2))
  choose d c F U hdpos hUo htU hc hF hc0 hli hin hU using hgr
  set O : Fin K.numComponents → Set ℝ := fun j =>
    {u | ∃ m, i m = j ∧ ∃ k : ℤ, u - k ∈ U m}
  have hO : ∀ j, IsOpen (O j) := fun j => by
    have : O j = ⋃ m, ⋃ (_ : i m = j), ⋃ k : ℤ, (fun u : ℝ => u - k) ⁻¹' U m := by
      ext u; simp [O]
    rw [this]
    exact isOpen_iUnion fun m => isOpen_iUnion fun _ => isOpen_iUnion fun k =>
      (hUo m).preimage (by fun_prop)
  set Q : Set (EuclideanSpace ℝ (Fin 3)) :=
    (⋃ j, K.curve j '' (Icc 0 1 \ O j)) ∩ across ⁻¹' Z
  have hQ : IsCompact Q := (isCompact_iUnion fun j =>
    (isCompact_Icc.diff (hO j)).image (K.contMDiff_curve j).continuous).inter_right
      (hZ.preimage across.continuous)
  have h0Q : (0 : ℝ) ∉ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) '' Q := by
    rintro ⟨x, ⟨hx, hxZ⟩, hx0⟩
    obtain ⟨j, u, ⟨-, hu⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨m, hm⟩ : ∃ m, pt m = ⟨K.curve j u, K.proj_band_mem_image j u, hx0, hxZ⟩ :=
      ⟨eP _, eP.symm_apply_apply _⟩
    obtain ⟨rfl, k, hk⟩ := K.isFramedLinkBand.injective (i m) j (t m) u
      (show K.curve (i m) (t m) = K.curve j u by rw [ht m, hm])
    exact hu ⟨m, rfl, k, by rw [hk, add_sub_cancel_right]; exact htU m⟩
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.isOpen_iff.1
    (hQ.image (PiLp.continuous_apply 2 _ 0)).isClosed.isOpen_compl 0 h0Q
  obtain ⟨δ, ⟨hδρ, hδd⟩, hδ⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
    ((eventually_le_nhds hρ).and (eventually_all.2 fun m => eventually_le_nhds (hdpos m)))).and
      self_mem_nhdsWithin).exists
  have hsub : ∀ m, Ioo (-δ) δ ⊆ Ioo (-d m) (d m) := fun m =>
    Ioo_subset_Ioo (neg_le_neg (hδd m)) (hδd m)
  have hc0' : ∀ m, join 0 (c m 0) = (pt m : EuclideanSpace ℝ (Fin 3)) := fun m => by
    rw [hc0 m, ht m]
    conv_rhs => rw [← join_across (pt m : EuclideanSpace ℝ (Fin 3)), (pt m).2.2.1]
  refine ⟨δ, c, F, hδ, fun m => (hc m).mono (hsub m), fun m => (hF m).mono (hsub m),
    fun m m' h => ?_, fun m => ?_, hli, fun m r hr => hin m r (hsub m hr), fun z hz hz0 hzZ => ?_⟩
  · refine eP.symm.injective (Subtype.ext ?_)
    show (pt m : EuclideanSpace ℝ (Fin 3)) = pt m'
    rw [← hc0' m, ← hc0' m', show c m 0 = c m' 0 from h]
  · rw [hc0 m, ht m]
    exact hsq _ (pt m).2.1 (pt m).2.2.1 (pt m).2.2.2
  · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hz
    have hfr : K.band j (Int.fract u) = K.band j u := by
      rw [Int.fract]
      simpa using (K.isFramedLinkBand.periodic j).sub_int_mul_eq (x := u) ⌊u⌋
    by_cases hu : Int.fract u ∈ O j
    · obtain ⟨m, rfl, k, hk⟩ := hu
      have hb : K.band (i m) (Int.fract u - k) = K.band (i m) u := by
        rw [← hfr]
        simpa using (K.isFramedLinkBand.periodic (i m)).sub_int_mul_eq (x := Int.fract u) k
      refine ⟨m, ?_⟩
      have e := hU m _ hk (by
        show (K.band (i m) (Int.fract u - k)).proj 0 ∈ _
        rw [hb]
        exact hsub m (abs_lt.1 hz0))
      rw [show K.curve (i m) (Int.fract u - k) = (K.band (i m) u).proj from
        congrArg TotalSpace.proj hb, hb] at e
      exact e
    · refine absurd ?_ (hρQ (show (K.band j u).proj 0 ∈ Metric.ball (0 : ℝ) ρ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith))
      exact mem_image_of_mem _ ⟨mem_iUnion.2 ⟨j, Int.fract u,
        ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hu⟩, congrArg TotalSpace.proj hfr⟩, hzZ⟩

/-- A link of space that crosses the level zero transversally over a closed neighbourhood of the
square, and only over the square, is carried by a motion supported over short intervals of levels
and the square to one which is, near the level over that part, straight lines through given
points, framed by positive multiples of the first plane axis. -/
theorem exists_straight_lines {Z : Set Plane} (hZ : IsClosed Z) (hsqZ : square ⊆ Z)
    (hfin : {x ∈ K.image | x 0 = 0 ∧ across x ∈ Z}.Finite)
    (hsq : ∀ x ∈ K.image, x 0 = 0 → across x ∈ Z → across x ∈ square)
    (hd : ∀ i t, K.curve i t 0 = 0 → across (K.curve i t) ∈ Z →
      deriv (fun u => K.curve i u 0) t ≠ 0)
    {n : ℕ} (hn : {x ∈ K.image | x 0 = 0 ∧ across x ∈ Z}.ncard = n) {b : Fin n → Plane}
    (hb : Injective b) (hbS : ∀ m, b m ∈ square) {η : ℝ} (hη : 0 < η) :
    ∃ (g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      IsEmbeddingFamily g ∧ 0 < δ ∧ δ ≤ η ∧
      (∀ s x, g s x = x ∨ |x 0| ≤ η ∧ across x ∈ square) ∧
      (∀ m r, |r| ≤ δ → ∃ a > 0, (⟨join r (b m), !₂[0, a, 0]⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) ∈
          tangentMap (𝓡 3) (𝓡 3) (g 1) '' K.support) ∧
      ∀ z ∈ K.support, |g 1 z.proj 0| ≤ δ → across (g 1 z.proj) ∈ Z →
        ∃ m, g 1 z.proj = join (g 1 z.proj 0) (b m) ∧
          ∃ a > 0, (tangentMap (𝓡 3) (𝓡 3) (g 1) z).2 = !₂[0, a, 0] := by
  subst hn
  obtain ⟨δ₁, c, F, hδ₁, hc, hF, hcinj, hcS, hli, hin, hgraph⟩ :=
    exists_level_graphs hZ hfin hsq hd
  set δ₀ := min δ₁ η
  have hsub : Ioo (0 - δ₀) (0 + δ₀) ⊆ Ioo (-δ₁) δ₁ := by
    rw [zero_sub, zero_add]
    exact Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  obtain ⟨g, D, δ, hδ, hδ₀, -, hDS, hgs, hgC, hg0, hgi, hgd, hglev, hgline⟩ :=
    exists_framed_straightening (t := 0) (show 0 < δ₀ from lt_min hδ₁ hη)
      (fun m => (hc m).mono hsub) hcinj hcS hb hbS (fun m => (hF m).mono hsub) hli
      (σ := fun _ => 1) fun _ => .inl rfl
  have hg : IsEmbeddingFamily g := ⟨hgs, hgi, hgd, funext hg0⟩
  have hT : ∀ (x v : EuclideanSpace ℝ (Fin 3)), tangentMap (𝓡 3) (𝓡 3) (g 1)
      (⟨x, v⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
        ⟨g 1 x, fderiv ℝ (g 1) x v⟩ := fun x v => by
    rw [tangentMap, mfderiv_eq_fderiv]
    rfl
  have hpush : ∀ m r, |r| ≤ δ → ∃ a > 0, tangentMap (𝓡 3) (𝓡 3) (g 1)
      (⟨join r (c m r), F m r⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
        ⟨join r (b m), !₂[0, a, 0]⟩ := fun m r hr => by
    obtain ⟨hl, hf⟩ := hgline m
    obtain ⟨a, ha, e⟩ := hf r (by rwa [sub_zero])
    refine ⟨a, by simpa using ha, ?_⟩
    rw [hT, hl r (by rw [sub_zero]; linarith), e]
  have hδ₁' : 2 * δ < δ₁ := hδ₀.trans_le (min_le_left _ _)
  have hδη : δ ≤ η := by linarith [min_le_right δ₁ η]
  have hout : ∀ s x, g s x = x ∨ |x 0| ≤ η ∧ across x ∈ D := fun s x => by
    by_cases hx : x ∈ columns (0 - δ₀) (0 + δ₀) D
    · obtain ⟨h1, h2⟩ := mem_columns.1 hx
      exact .inr ⟨(abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩).trans (min_le_right δ₁ η),
        h2⟩
    · exact .inl (hgC s x hx)
  refine ⟨g, δ, hg, hδ, hδη, fun s x => (hout s x).imp id (And.imp_right (hDS ·)),
    fun m r hr => ?_, fun z hz h0 hZz => ?_⟩
  · obtain ⟨a, ha, e⟩ := hpush m r hr
    exact ⟨a, ha, _, hin m r (abs_lt.1 (by linarith [abs_nonneg r])), e⟩
  have hz0 : |z.proj 0| ≤ 2 * δ := by
    simpa using hglev z.proj (by simpa using h0)
  have hzZ : across z.proj ∈ Z := by
    rcases hout 1 z.proj with h | h
    · rwa [h] at hZz
    · exact hsqZ (hDS h.2)
  obtain ⟨m, hm⟩ := hgraph z hz (lt_of_le_of_lt hz0 hδ₁') hzZ
  have hl := (hgline m).1 (z.proj 0) (by rwa [sub_zero])
  have he : g 1 z.proj = join (z.proj 0) (b m) := by rw [congrArg TotalSpace.proj hm]; exact hl
  have hlev : g 1 z.proj 0 = z.proj 0 := by rw [he, join_zero]
  obtain ⟨a, ha, e⟩ := hpush m (z.proj 0) (hlev ▸ h0)
  refine ⟨m, by rw [hlev, he], a, ha, ?_⟩
  rw [hm, e]

end Canon.Skein.Level
