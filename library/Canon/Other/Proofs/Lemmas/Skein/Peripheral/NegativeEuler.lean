import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Link.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PuncturedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surface.TwoDiscs
import Canon.Other.Proofs.Manifold.Surface
import Mathlib.Analysis.Complex.Isometry

/-!
# Round loops around the punctures of a surface of negative Euler characteristic

On a closed surface of genus `g` less `n ≥ 1` points with `2 - 2g - n < 0`, a round loop around a
puncture bounds no disc and is isotopic to no round loop around another puncture: either would
split the surface into two discs, so that `g = 0` and `n ≤ 2`. Around each puncture there are
round loops avoiding every compact set and each other.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Metric Module TopologicalSpace

namespace Canon.Skein.IsPunctureChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  {U : Opens S} {e : ℂ → S} {v : S}

/-- Every compact set of the punctured surface misses `N` disjoint round loops at a puncture. -/
theorem exists_disjoint_loops (h : IsPunctureChart I U e v) {K : Set U} (hK : IsCompact K)
    (N : ℕ) :
    ∃ (r : Fin N → ℝ) (hr : ∀ a, 0 < r a),
      (Pairwise fun a b => Disjoint (h.loop (hr a)).range (h.loop (hr b)).range) ∧
      ∀ a, Disjoint (h.loop (hr a)).range K := by
  have hv : v ∈ (Subtype.val '' K)ᶜ := fun ⟨x, _, hx⟩ => h.notMem (hx ▸ x.2)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (h.contMDiff.continuous.continuousAt.preimage_mem_nhds
    ((hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
      (h.apply_zero.symm ▸ hv : e 0 ∈ (Subtype.val '' K)ᶜ)))
  let r : Fin N → ℝ := fun a => ε * ((a : ℝ) + 1) / ((N : ℝ) + 1)
  have hr : ∀ a, 0 < r a := fun a => by positivity
  have hmem : ∀ a (x : U), x ∈ (h.loop (hr a)).range → (x : S) ∈ e '' sphere 0 (r a) :=
    fun a x hx => (h.image_range_loop (hr a)).subset ⟨x, hx, rfl⟩
  refine ⟨r, hr, fun a b hab => ?_, fun a => ?_⟩
  · show Disjoint _ _
    rw [Set.disjoint_left]
    intro x hxa hxb
    obtain ⟨z, hz, hzx⟩ := hmem a x hxa
    obtain ⟨w, hw, hwx⟩ := hmem b x hxb
    obtain rfl := h.isOpenEmbedding.injective (hzx.trans hwx.symm)
    have e₁ : r a = r b := (mem_sphere.1 hz).symm.trans (mem_sphere.1 hw)
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    exact hab (Fin.ext (Nat.cast_injective (R := ℝ) (by
      simpa [r, hN, hε.ne', div_left_inj'] using e₁)))
  · rw [Set.disjoint_left]
    intro x hxa hxK
    obtain ⟨z, hz, hzx⟩ := hmem a x hxa
    refine hball (a := z) ?_ ⟨x, hxK, hzx.symm⟩
    rw [mem_ball, mem_sphere.1 hz, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by simp) hε

end Canon.Skein.IsPunctureChart

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  {U : Opens S} {e : ℂ → S} {v : S} {g : ℕ} {V : Finset S}

/-- A surface of genus `g` with a round circle bordering a further disc that holds all but one
puncture of a set of size at most two has nonnegative Euler characteristic. -/
private theorem eulerChar_nonneg_of_disc (hg : IsSurfaceOfType g 0 S) {r : ℝ} (hr : 0 < r)
    (he : Topology.IsOpenEmbedding e) {B : Set S} (hB : IsOpen B) [ContractibleSpace B]
    (hBC : Disjoint B (e '' sphere 0 r)) (hcl : closure B ⊆ B ∪ e '' sphere 0 r) (h0 : e 0 ∉ B)
    {W : Finset S} (hW : W.card ≤ 2) (hK : ∀ x ∈ V, x ∈ e '' closedBall 0 r → x ∈ W)
    (hBW : ∀ x ∈ V, x ∈ B → x ∈ W) : 0 ≤ surfaceEulerChar g V.card := by
  classical
  have := hg.connectedSpace
  have hne : B.Nonempty := nonempty_coe_sort.1 PathConnectedSpace.nonempty
  obtain ⟨hu, hi⟩ := union_eq_univ_of_circle_border he hr hB
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) hne hBC hcl h0
  have hVW : V ⊆ W := fun x hx =>
    (hu.symm ▸ mem_univ x : x ∈ e '' closedBall 0 r ∪ B).elim (hK x hx) (hBW x hx)
  have : PathConnectedSpace S := by
    refine pathConnectedSpace_iff_univ.2 ?_
    rw [← eq_univ_of_univ_subset
      (hu.symm.subset.trans (union_subset_union_left _ (image_subset_range e _)))]
    refine (isPathConnected_range he.continuous).union
      (isPathConnected_iff_pathConnectedSpace.2 inferInstance) ?_
    rw [hi]
    refine ⟨_, ((r + 1 : ℝ) : ℂ), ?_, rfl⟩
    show r < ‖((r + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact lt_add_one r
  have hs := subsingleton_firstHomology_of_circle_border he hr hB hBC hcl h0 (e 0)
  obtain ⟨φ⟩ := hg.firstHomology (e 0)
  have h2 : 2 * g + (0 - 1) = 0 := by
    by_contra hne
    have := φ.symm.injective (Subsingleton.elim (φ.symm 0) (φ.symm fun _ => 1))
    exact zero_ne_one (congrFun this ⟨0, Nat.pos_of_ne_zero hne⟩)
  have := (Finset.card_le_card hVW).trans hW
  simp only [surfaceEulerChar]
  omega

/-- With negative Euler characteristic a round loop around a puncture bounds no disc. -/
theorem IsPunctureChart.not_boundsDisc_loop (hg : IsSurfaceOfType g 0 S)
    (hχ : surfaceEulerChar g V.card < 0) (hU : (U : Set S) = (V : Set S)ᶜ)
    (h : IsPunctureChart I U e v) {r : ℝ} (hr : 0 < r) : ¬(h.loop hr).BoundsDisc := by
  classical
  rintro ⟨f, hf, hfb⟩
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let F : EuclideanSpace ℝ (Fin 2) → S := fun y =>
    if hy : L.symm y ∈ closedBall (0 : ℂ) 1 then (f ⟨_, hy⟩ : S) else v
  have hFy : ∀ (y) (hy : L.symm y ∈ closedBall (0 : ℂ) 1), F y = f ⟨_, hy⟩ := fun y hy => dif_pos hy
  have hFL : ∀ (z) (hz : z ∈ closedBall (0 : ℂ) 1), F (L z) = f ⟨z, hz⟩ := fun z hz => by
    rw [hFy (L z) (by rwa [L.symm_apply_apply])]
    simp
  let b : ball (0 : ℂ) 1 → S := fun z => (f ⟨z, ball_subset_closedBall z.2⟩ : S)
  have hbF : range b = F '' (L '' ball 0 1) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨L z, ⟨z, z.2, rfl⟩, hFL z _⟩
    · rintro ⟨-, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, hz⟩, (hFL z _).symm⟩
  have hball : L '' ball 0 1 ⊆ {y | L.symm y ∈ closedBall (0 : ℂ) 1} := by
    rintro _ ⟨z, hz, rfl⟩
    simpa using (mem_ball_zero_iff.1 hz).le
  have hFc : ContinuousOn F (L '' ball 0 1) := by
    refine ContinuousOn.mono ?_ hball
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hf.continuous.comp
      ((L.symm.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2))).congr fun y => ?_
    exact (hFy y.1 y.2).symm
  have hFi : InjOn F (L '' ball 0 1) := fun y hy y' hy' hyy => by
    have e₁ := hFy y (hball hy)
    have e₂ := hFy y' (hball hy')
    rw [e₁, e₂] at hyy
    exact L.symm.injective (congrArg Subtype.val (hf.injective (Subtype.ext hyy)))
  have hopen : IsOpen (range b) := hbF ▸ (isOpen_image_and_subset_manifoldInterior hg.orientable.1
    (L.toHomeomorph.isOpenMap _ isOpen_ball) hFc hFi).1
  have hbe : Topology.IsEmbedding b := (Topology.IsEmbedding.subtypeVal.comp hf).comp
    (Topology.IsEmbedding.inclusion ball_subset_closedBall)
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace (range b) := hbe.toHomeomorph.symm.contractibleSpace
  have hC : e '' sphere 0 r = (fun z => (f z : S)) '' {z | ‖(z : ℂ)‖ = 1} := by
    rw [← h.image_range_loop hr, ← hfb, image_image]
  have hrU : ∀ x ∈ range b, x ∈ U := by
    rintro _ ⟨z, rfl⟩
    exact Subtype.prop _
  refine absurd (eulerChar_nonneg_of_disc hg hr h.isOpenEmbedding hopen ?_ ?_ ?_ (W := {v})
    (by simp) ?_ ?_) (not_le.2 hχ)
  · rw [Set.disjoint_left, hC]
    rintro _ ⟨z, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hf.injective (Subtype.ext hwz)
    exact (mem_ball_zero_iff.1 z.2).ne hw
  · refine (closure_minimal (t := range fun z => (f z : S)) ?_ ?_).trans ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨_, rfl⟩
    · exact (isCompact_range (continuous_subtype_val.comp hf.continuous)).isClosed
    · rintro _ ⟨z, rfl⟩
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
      · exact .inl ⟨⟨z, mem_ball_zero_iff.2 hz⟩, rfl⟩
      · exact .inr (hC ▸ ⟨z, hz, rfl⟩)
  · exact h.apply_zero.symm ▸ fun hv => h.notMem (hrU v hv)
  · intro x hx hxe
    obtain ⟨z, -, rfl⟩ := hxe
    have := h.range_diff.subset ⟨mem_range_self z, fun hU' => (hU ▸ hU' : e z ∈ (V : Set S)ᶜ) hx⟩
    exact Finset.mem_singleton.2 this
  · exact fun x hx hxb => absurd (hU ▸ hrU x hxb : x ∈ (V : Set S)ᶜ) fun hn => hn hx

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S]

/-- With negative Euler characteristic round loops around different punctures are not isotopic. -/
theorem IsPunctureChart.not_isIsotopic_loop (hE : finrank ℝ E = 2) (hg : IsSurfaceOfType g 0 S)
    (hχ : surfaceEulerChar g V.card < 0) (hU : (U : Set S) = (V : Set S)ᶜ)
    (h : IsPunctureChart I U e v) {e' : ℂ → S} {w : S} (h' : IsPunctureChart I U e' w)
    (hvw : v ≠ w) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    ¬(h.loop hr).IsIsotopic (h'.loop hr') := by
  classical
  rintro ⟨Φ, hΦ, h0, h1⟩
  let G : ℝ × ℝ → U := fun q => Φ q.1 q.2
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ G :=
    hΦ.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff)
  have hfam : ∀ u, IsProperLinkFamily I (fun (_ : Fin 1) t => G (u, t))
      (fun (i : Fin 0) (_ : ℝ) => (i.elim0 : U)) := fun u =>
    { toIsProperImmersionFamily := ⟨fun _ => (Φ u).contMDiff_toFun, fun _ => (Φ u).periodic,
        fun _ t => (Φ u).immersion t, fun _ t => by
          have hi : I.IsInteriorPoint ((G (u, t) : U) : S) :=
            BoundarylessManifold.isInteriorPoint (I := I)
          rw [ModelWithCorners.IsInteriorPoint] at hi ⊢
          exact hi, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
      circle_injective := fun _ _ s t hst =>
        ⟨Subsingleton.elim _ _, (Φ u).injective_mod s t hst⟩
      arc_injective := fun i => i.elim0
      disjoint := fun _ j => j.elim0 }
  obtain ⟨T, hT, -⟩ := ProperLink.exists_motion_of_family (Φ := fun _ : Fin 1 => G)
    (Ψ := fun (i : Fin 0) (_ : ℝ × ℝ) => (i.elim0 : U)) (fun _ => hG) (fun i => i.elim0) hfam
    one_pos (fun i => i.elim0) 0 1
  have hfin : ((U : Set S)ᶜ).Finite := by rw [hU, compl_compl]; exact V.finite_toSet
  obtain ⟨φ, hφU, hφV⟩ := exists_homeomorph_extend (I := I) (S := S) (U := U)
    (fun x hx => exists_isPunctureChart (I := I) hE hfin hx) T.contMDiff_toFun.continuous
    T.contMDiff_invFun.continuous T.left_inv T.right_inv T.zero
  -- the image of the inner disc at `v` and the disc at `w` have one boundary circle
  have hcurve : φ '' (e '' sphere 0 r) = e' '' sphere 0 r' := by
    rw [← h.image_range_loop hr, ← h'.image_range_loop hr', ← h1]
    simp only [SimpleClosedCurve.range, ← range_comp]
    refine congrArg range (funext fun t => ?_)
    show φ ((h.loop hr t : U) : S) = ((Φ 1 t : U) : S)
    rw [hφU, ← congrFun h0 t]
    exact congrArg Subtype.val (hT 0 t)
  have hmarked : ∀ x ∈ V, φ x = x := fun x hx => hφV x fun hxU => by
    have : x ∈ (V : Set S)ᶜ := hU ▸ hxU
    exact this hx
  have hv : φ v = v := hφV v h.notMem
  have hball : Topology.IsEmbedding fun z : ball (0 : ℂ) r => φ (e z) :=
    (φ.isEmbedding.comp h.isOpenEmbedding.isEmbedding).comp Topology.IsEmbedding.subtypeVal
  have hr0 : (range fun z : ball (0 : ℂ) r => φ (e z)) = φ '' (e '' ball 0 r) := by
    rw [image_image, image_eq_range]
  have : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
  have : ContractibleSpace (φ '' (e '' ball 0 r)) :=
    hr0 ▸ hball.toHomeomorph.symm.contractibleSpace
  refine absurd (eulerChar_nonneg_of_disc hg hr' h'.isOpenEmbedding
    (B := φ '' (e '' ball 0 r))
    (φ.isOpenMap _ (h.isOpenEmbedding.isOpenMap _ isOpen_ball)) ?_ ?_ ?_ (W := {v, w})
    Finset.card_le_two ?_ ?_) (not_le.2 hχ)
  · rw [← hcurve, disjoint_image_iff φ.injective, disjoint_image_iff h.isOpenEmbedding.injective]
    exact Set.disjoint_left.2 fun z hz hz' => (mem_ball.1 hz).ne (mem_sphere.1 hz')
  · rw [← hcurve, ← image_union, ← image_union, ball_union_sphere]
    exact closure_minimal (image_mono (image_mono ball_subset_closedBall))
      (((isCompact_closedBall _ _).image h.contMDiff.continuous).image φ.continuous).isClosed
  · rintro ⟨_, ⟨z, hz, rfl⟩, hzw⟩
    rw [h'.apply_zero, ← hφV w h'.notMem] at hzw
    have hzw' : e z = w := φ.injective hzw
    have := h.range_diff.subset ⟨mem_range_self z, hzw' ▸ h'.notMem⟩
    exact hvw ((mem_singleton_iff.1 this).symm.trans hzw')
  · rintro x hx ⟨z, -, rfl⟩
    have := h'.range_diff.subset
      ⟨mem_range_self z, fun hU' => (hU ▸ hU' : e' z ∈ (V : Set S)ᶜ) hx⟩
    exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)
  · rintro x hx ⟨_, ⟨z, -, rfl⟩, hzx⟩
    have hzV : e z = x := φ.injective (hzx.trans (hmarked x hx).symm)
    subst hzV
    have := h.range_diff.subset
      ⟨mem_range_self z, fun hU' => (hU ▸ hU' : e z ∈ (V : Set S)ᶜ) hx⟩
    rw [mem_singleton_iff.1 this]
    exact Finset.mem_insert_self _ _

end Canon.Skein

end
