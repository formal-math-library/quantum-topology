import Canon.Other.Proofs.Lemmas.Skein.Homotopy.BandPath
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam

/-!
# Isotopies carried to a link in space

Let a link in space and a link in a manifold be the same over an open set of space embedded in
the manifold. An isotopy of the latter that moves its points only inside a closed part of that
set gives an isotopy of the former that is the same over the set and rests outside it.
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {φ : V → M}

omit [FiniteDimensional ℝ V] in
/-- A path of framed points whose image under an immersion is a band is a band. -/
lemma IsBandAt.of_tangentMap (hφ : ContMDiff 𝓘(ℝ, V) J ∞ φ) {P : ℝ → TangentBundle 𝓘(ℝ, V) V}
    {t : ℝ} (hP : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ, V)).tangent ∞ P t)
    (h : IsBandAt (fun u => tangentMap 𝓘(ℝ, V) J φ (P u)) t) : IsBandAt P t := by
  refine ⟨hP, ?_⟩
  have hv : curveVelocity J (fun u => φ (P u).proj) t =
      mfderiv 𝓘(ℝ, V) J φ (P t).proj (curveVelocity 𝓘(ℝ, V) (fun u => (P u).proj) t) :=
    DFunLike.congr_fun (mfderiv_comp t (hφ.mdifferentiable (by simp) _)
      ((((Bundle.contMDiff_proj (IB := 𝓘(ℝ, V)) (TangentSpace 𝓘(ℝ, V) : V → Type _)) _).comp t
        hP).mdifferentiableAt (n := ∞) (by simp))) (1 : ℝ)
  refine LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 h.independent a b ?_
  have he := congrArg (mfderiv 𝓘(ℝ, V) J φ (P t).proj) hab
  rw [map_add, map_smul, map_smul, map_zero, ← hv] at he
  exact he

variable [T2Space M] (hφ : ContMDiff 𝓘(ℝ, V) J ∞ φ) (hemb : IsOpenEmbedding φ)
  (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, V) J φ q))
include hφ hemb hbij

omit [T2Space M] [IsManifold J ∞ M] in
/-- The inverse of an embedding undoes its tangent map. -/
lemma tangentMap_invFun_right {z : TangentBundle J M} (hz : z.proj ∈ range φ) :
    tangentMap 𝓘(ℝ, V) J φ (tangentMap J 𝓘(ℝ, V) (invFun φ) z) = z := by
  obtain ⟨q, hq⟩ := hz
  have hinv : ContMDiffAt J 𝓘(ℝ, V) ∞ (invFun φ) z.proj :=
    hq ▸ contMDiffAt_invFun hφ hemb (hbij q)
  have he : φ ∘ invFun φ =ᶠ[𝓝 z.proj] id := by
    filter_upwards [hemb.isOpen_range.mem_nhds ⟨q, hq⟩] with y hy
    exact invFun_eq hy
  rw [← tangentMap_comp_at z (hφ.mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp)),
    tangentMap, he.mfderiv_eq, he.self_of_nhds, mfderiv_id]
  rfl

omit [T2Space M] [IsManifold J ∞ M] in
/-- The tangent map of an embedding is undone by that of its inverse. -/
lemma tangentMap_invFun_left (z : TangentBundle 𝓘(ℝ, V) V) :
    tangentMap J 𝓘(ℝ, V) (invFun φ) (tangentMap 𝓘(ℝ, V) J φ z) = z := by
  rw [← tangentMap_comp_at z
    ((contMDiffAt_invFun hφ hemb (hbij z.proj)).mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))]
  rw [(leftInverse_invFun hemb.injective).id, tangentMap_id, id]

omit [T2Space M] in
/-- The tangent map of the inverse is smooth over the range. -/
lemma contMDiffAt_tangentMap_invFun {z : TangentBundle J M} (hz : z.proj ∈ range φ) :
    ContMDiffAt J.tangent (𝓘(ℝ, V)).tangent ∞ (tangentMap J 𝓘(ℝ, V) (invFun φ)) z := by
  have hs : ContMDiffOn J 𝓘(ℝ, V) ∞ (invFun φ) (range φ) := fun y hy => by
    obtain ⟨q, rfl⟩ := hy
    exact (contMDiffAt_invFun hφ hemb (hbij q)).contMDiffWithinAt
  have hV : IsOpen (TotalSpace.proj ⁻¹' range φ : Set (TangentBundle J M)) :=
    hemb.isOpen_range.preimage (FiberBundle.continuous_proj E (TangentSpace J : M → Type _))
  refine ((hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    hemb.isOpen_range.uniqueMDiffOn).contMDiffAt (hV.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz] with y hy
  simp only [tangentMap, tangentMapWithin, mfderivWithin_of_isOpen hemb.isOpen_range hy]

/-- An isotopy of a link in a manifold that moves points only in a closed part of the image of an
open set of space is carried to any link in space that is the same over that set. -/
theorem FramedLink.exists_transferred_isotopy {L : FramedLink J M} {C : FramedLink 𝓘(ℝ, V) V}
    {U : Set V} (hU : IsOpen U) {K : Set M} (hK : IsClosed K) (hKU : K ⊆ φ '' U)
    (hCL : tangentMap 𝓘(ℝ, V) J φ '' (C.support ∩ TotalSpace.proj ⁻¹' U) =
      L.support ∩ TotalSpace.proj ⁻¹' (φ '' U))
    {Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M} (hΦ : IsSmoothFamily Φ)
    (h0 : ∀ i t, Φ i (0, t) = L.band i t)
    (hstay : ∀ i t, (∀ a, Φ i (a, t) = L.band i t) ∨ ∀ a, (Φ i (a, t)).proj ∈ K) :
    ∃ C' : FramedLink 𝓘(ℝ, V) V, C.IsIsotopic C' ∧
      tangentMap 𝓘(ℝ, V) J φ '' (C'.support ∩ TotalSpace.proj ⁻¹' U) =
        (hΦ.member 1).support ∩ TotalSpace.proj ⁻¹' (φ '' U) ∧
      C'.support \ TotalSpace.proj ⁻¹' U = C.support \ TotalSpace.proj ⁻¹' U := by
  classical
  let move : M → ℝ → TangentBundle J M := fun y a =>
    if h : ∃ e : Fin L.numComponents × ℝ, L.curve e.1 e.2 = y then Φ h.choose.1 (a, h.choose.2)
    else ⟨y, 0⟩
  have hmove : ∀ j v a, move (L.curve j v) a = Φ j (a, v) := by
    intro j v a
    have h : ∃ e : Fin L.numComponents × ℝ, L.curve e.1 e.2 = L.curve j v := ⟨(j, v), rfl⟩
    simp only [move, dif_pos h]
    generalize hg : h.choose = g
    have hspec : L.curve g.1 g.2 = L.curve j v := hg ▸ h.choose_spec
    obtain ⟨rfl, k, hk⟩ := L.isFramedLinkBand.injective g.1 j g.2 v hspec
    have := ((hΦ.2 a).periodic g.1).int_mul k g.2
    simpa [hk] using this.symm
  have hin : ∀ j v a, L.curve j v ∈ φ '' U → (Φ j (a, v)).proj ∈ φ '' U := fun j v a h => by
    rcases hstay j v with hrest | hK'
    · rw [hrest a]; exact h
    · exact hKU (hK' a)
  -- a point of the link in space over the set is a point of the other
  have hfwd : ∀ k u, C.curve k u ∈ U → ∃ j v, L.band j v = tangentMap 𝓘(ℝ, V) J φ (C.band k u) := by
    intro k u hu
    obtain ⟨hm, -⟩ := hCL.subset (mem_image_of_mem _ ⟨mem_iUnion.2 ⟨k, u, rfl⟩, hu⟩)
    obtain ⟨j, v, e⟩ := mem_iUnion.1 hm
    exact ⟨j, v, e⟩
  let Ψ : Fin C.numComponents → ℝ × ℝ → TangentBundle 𝓘(ℝ, V) V := fun k q =>
    if C.curve k q.2 ∈ U then tangentMap J 𝓘(ℝ, V) (invFun φ) (move (φ (C.curve k q.2)) q.1)
    else C.band k q.2
  have hΨ0 : ∀ k u, Ψ k (0, u) = C.band k u := fun k u => by
    by_cases hu : C.curve k u ∈ U
    · obtain ⟨j, v, e⟩ := hfwd k u hu
      have hc : L.curve j v = φ (C.curve k u) := congrArg TotalSpace.proj e
      simp only [Ψ, if_pos hu, ← hc, hmove, h0, e]
      exact tangentMap_invFun_left hφ hemb hbij _
    · simp only [Ψ, if_neg hu]
  have hΨmem : ∀ k a u, C.curve k u ∈ U → ∃ j v, L.curve j v = φ (C.curve k u) ∧
      tangentMap 𝓘(ℝ, V) J φ (Ψ k (a, u)) = Φ j (a, v) ∧ (Ψ k (a, u)).proj ∈ U := by
    intro k a u hu
    obtain ⟨j, v, e⟩ := hfwd k u hu
    have hc : L.curve j v = φ (C.curve k u) := congrArg TotalSpace.proj e
    have he : tangentMap 𝓘(ℝ, V) J φ (Ψ k (a, u)) = Φ j (a, v) := by
      simp only [Ψ, if_pos hu, ← hc, hmove]
      exact tangentMap_invFun_right hφ hemb hbij
        (image_subset_range _ _ (hin j v a (hc ▸ mem_image_of_mem φ hu)))
    refine ⟨j, v, hc, he, hemb.injective.mem_set_image.1 ?_⟩
    have hp : φ (Ψ k (a, u)).proj = (Φ j (a, v)).proj := congrArg TotalSpace.proj he
    exact hp ▸ hin j v a (hc ▸ mem_image_of_mem φ hu)
  have hΨneg : ∀ k a u, C.curve k u ∉ U → Ψ k (a, u) = C.band k u := fun k a u hu => if_neg hu
  -- near the parameters outside the set everything rests
  have hrest : ∀ k u, C.curve k u ∉ U → ∀ᶠ w in 𝓝 u, ∀ a, Ψ k (a, w) = C.band k w := by
    intro k u hu
    have hopen : IsOpen (φ ⁻¹' K)ᶜ := (hK.preimage hemb.continuous).isOpen_compl
    have hnot : C.curve k u ∈ (φ ⁻¹' K)ᶜ := fun h => hu (hemb.injective.mem_set_image.1 (hKU h))
    filter_upwards [(C.continuous_curve k).continuousAt.eventually_mem (hopen.mem_nhds hnot)]
      with w hw a
    by_cases hwU : C.curve k w ∈ U
    · obtain ⟨j, v, e⟩ := hfwd k w hwU
      have hc : L.curve j v = φ (C.curve k w) := congrArg TotalSpace.proj e
      rcases hstay j v with hr | hr
      · simp only [Ψ, if_pos hwU, ← hc, hmove, hr, e]
        exact tangentMap_invFun_left hφ hemb hbij _
      · refine absurd ?_ hw
        show φ (C.curve k w) ∈ K
        have := hr 0
        rw [h0] at this
        exact hc ▸ this
    · simp only [Ψ, if_neg hwU]
  -- near the parameters over the set it follows a local reparametrisation
  have hlocal : ∀ k u, C.curve k u ∈ U → ∃ j v, ContDiffAt ℝ ∞ v u ∧ deriv v u ≠ 0 ∧
      ∀ᶠ w in 𝓝 u, C.curve k w ∈ U ∧ L.curve j (v w) = φ (C.curve k w) := by
    intro k u hu
    have hev : ∀ᶠ w in 𝓝 u, C.curve k w ∈ U :=
      (C.continuous_curve k).continuousAt.eventually_mem (hU.mem_nhds hu)
    have hne : curveVelocity J (φ ∘ C.curve k) u ≠ 0 := by
      have := mfderiv_comp u (hφ.mdifferentiable (by simp) (C.curve k u))
        (((C.contMDiff_curve k) u).mdifferentiableAt (by simp))
      rw [curveVelocity, this]
      exact fun h => C.curveVelocity_ne_zero k u
        ((hbij _).1 (h.trans (map_zero (mfderiv 𝓘(ℝ, V) J φ (C.curve k u))).symm))
    obtain ⟨j, v, hv, hv', he⟩ := L.exists_local_reparam
      ((hφ.comp (C.contMDiff_curve k)) u) hne (hev.mono fun w hw => by
        obtain ⟨j, v, e⟩ := hfwd k w hw
        exact FramedLink.mem_image.2 ⟨j, v, congrArg TotalSpace.proj e⟩)
    exact ⟨j, v, hv, hv', hev.and he⟩
  have hsmooth : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, V)).tangent ∞ (Ψ k) := by
    rintro k ⟨a, u⟩
    by_cases hu : C.curve k u ∈ U
    · obtain ⟨j, v, hv, -, he⟩ := hlocal k u hu
      have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (fun q : ℝ × ℝ => Φ j (q.1, v q.2)) (a, u) :=
        (hΦ.1 j _).comp (a, u)
          (contDiffAt_fst.prodMk (hv.comp (a, u) contDiffAt_snd)).contMDiffAt
      have hr : (Φ j (a, v u)).proj ∈ range φ := image_subset_range _ _
        (hin j (v u) a (he.self_of_nhds.2 ▸ mem_image_of_mem φ hu))
      refine ((contMDiffAt_tangentMap_invFun hφ hemb hbij hr).comp (a, u) hG).congr_of_eventuallyEq
        ((continuousAt_snd.eventually he).mono fun q hq => ?_)
      simp only [Ψ, if_pos hq.1, comp_apply, ← hq.2, hmove]
    · exact (((C.isFramedLinkBand.smooth k) u).comp (a, u)
        contDiffAt_snd.contMDiffAt).congr_of_eventuallyEq
        ((continuousAt_snd.eventually (hrest k u hu)).mono fun q hq => hq q.1)
  have hfam : IsSmoothFamily Ψ := by
    refine ⟨hsmooth, fun a => ⟨fun k => (hsmooth k).comp
      (contDiff_const.prodMk contDiff_id).contMDiff, fun k u => ?_, fun k l u w h => ?_,
      fun k u => ?_⟩⟩
    · have hc : C.curve k (u + 1) = C.curve k u := C.periodic_curve k u
      simp only [Ψ, hc, C.isFramedLinkBand.periodic k u]
    · have key : ∀ k u, ((Ψ k (a, u)).proj ∈ U ↔ C.curve k u ∈ U) := fun k u => by
        by_cases hu : C.curve k u ∈ U
        · obtain ⟨j, v, -, -, hm⟩ := hΨmem k a u hu
          exact iff_of_true hm hu
        · rw [hΨneg k a u hu]; rfl
      refine C.isFramedLinkBand.injective k l u w ?_
      have h' : (Ψ k (a, u)).proj = (Ψ l (a, w)).proj := h
      by_cases hu : C.curve k u ∈ U
      · have hw := (key l w).1 (h' ▸ (key k u).2 hu)
        obtain ⟨j, v, hv, e, -⟩ := hΨmem k a u hu
        obtain ⟨j', v', hv', e', -⟩ := hΨmem l a w hw
        have hΦeq : (Φ j (a, v)).proj = (Φ j' (a, v')).proj := by
          rw [← e, ← e']; exact congrArg φ h'
        obtain ⟨rfl, n, hn⟩ := (hΦ.2 a).injective j j' v v' hΦeq
        refine hemb.injective ?_
        show φ (C.curve k u) = φ (C.curve l w)
        rw [← hv, ← hv', hn]
        simpa using ((L.periodic_curve j).int_mul n v).symm
      · have hw : C.curve l w ∉ U := fun hw => hu ((key k u).1 (h'.symm ▸ (key l w).2 hw))
        rwa [hΨneg k a u hu, hΨneg l a w hw] at h'
    · have hb : IsBandAt (fun w => Ψ k (a, w)) u := by
        by_cases hu : C.curve k u ∈ U
        · refine IsBandAt.of_tangentMap hφ
            (((hsmooth k).comp (contDiff_const.prodMk contDiff_id).contMDiff) u) ?_
          obtain ⟨j, v, hv, hv', he⟩ := hlocal k u hu
          refine (((hΦ.2 a).isBandAt j (v u)).comp hv hv').congr (he.mono fun w hw => ?_)
          simp only [Ψ, if_pos hw.1, comp_apply, ← hw.2, hmove]
          exact tangentMap_invFun_right hφ hemb hbij (image_subset_range _ _
            (hin j (v w) a (hw.2 ▸ mem_image_of_mem φ hw.1)))
        · exact (C.isFramedLinkBand.isBandAt k u).congr ((hrest k u hu).mono fun w hw => hw a)
      exact hb.independent
  refine ⟨hfam.member 1, .trans _ (hfam.member 0) _ (isIsotopic_of_band_eq (Equiv.refl _) fun k =>
    funext (hΨ0 k)) hfam.isIsotopic, Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hz
    have hu : C.curve k u ∈ U := by
      by_contra hu
      refine hu ?_
      have : Ψ k (1, u) ∈ TotalSpace.proj ⁻¹' U := hzU
      rwa [hΨneg k 1 u hu] at this
    obtain ⟨j, v, -, e, -⟩ := hΨmem k 1 u hu
    exact ⟨mem_iUnion.2 ⟨j, v, e.symm⟩, ⟨_, hzU, rfl⟩⟩
  · rintro z ⟨hz, hzU⟩
    obtain ⟨(j : Fin L.numComponents), v, rfl⟩ := mem_iUnion.1 hz
    have hv : L.curve j v ∈ φ '' U := by
      rcases hstay j v with hr | hr
      · have := hr 1
        simp only [FramedLink.IsSmoothFamily.member, mem_preimage] at hzU
        rwa [this] at hzU
      · have := hr 0
        rw [h0] at this
        exact hKU this
    obtain ⟨z, ⟨hz, hzU'⟩, e⟩ := hCL.symm.subset
      ⟨mem_iUnion.2 ⟨j, v, rfl⟩, hv⟩
    obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨j', v', hv', e', hU'⟩ := hΨmem k 1 u hzU'
    refine ⟨Ψ k (1, u), ⟨mem_iUnion.2 ⟨k, u, rfl⟩, hU'⟩, e'.trans ?_⟩
    have hp : L.curve j v = L.curve j' v' := (congrArg TotalSpace.proj e).symm.trans hv'.symm
    rw [← hmove j' v', ← hp, hmove]
    rfl
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hz, hzU⟩
      obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hz
      have hu : C.curve k u ∉ U := fun hu => hzU (hΨmem k 1 u hu).choose_spec.choose_spec.2.2
      exact ⟨mem_iUnion.2 ⟨k, u, ((hrest k u hu).self_of_nhds 1).symm⟩, hzU⟩
    · rintro _ ⟨hz, hzU⟩
      obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hz
      exact ⟨mem_iUnion.2 ⟨k, u, (hrest k u hzU).self_of_nhds 1⟩, hzU⟩

end Canon
