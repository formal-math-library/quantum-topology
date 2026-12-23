import Canon.Other.Proofs.Lemmas.Manifold.EmbeddingNearCompact
import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Embeddings from maps given near a core

Let `K` be a compact set of an oriented manifold such that the manifold can be squeezed into every
neighbourhood of `K` by a smooth family of orientation preserving injective maps that starts at
the identity and keeps `K`. A map given near `K`, injective on it and orientation preserving at
its points, then yields an orientation preserving embedding of the whole manifold: first squeeze,
then apply the map. The embedding carries every framed link in `K` to its image under the given
map, up to isotopy and also beside a link kept away from it.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function

namespace Canon

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] {f : M → N} {W : Set M}

/-- The tangent map of a map smooth on an open set is smooth over that set. -/
lemma contMDiffAt_tangentMap (hW : IsOpen W) (hf : ContMDiffOn I J ∞ f W)
    {p : TangentBundle I M} (hp : p.proj ∈ W) :
    ContMDiffAt I.tangent J.tangent ∞ (tangentMap I J f) p := by
  have hpre : IsOpen (Bundle.TotalSpace.proj ⁻¹' W : Set (TangentBundle I M)) :=
    hW.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  refine ((hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hW.uniqueMDiffOn).congr
    fun q hq => ?_).contMDiffAt (hpre.mem_nhds hp)
  exact (tangentMapWithin_eq_tangentMap (hW.uniqueMDiffOn _ hq)
    ((hf.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))).symm

/-- A map that is smooth, injective and immersive on an open set carries the bands of a framed
link in that set to bands of a framed link. -/
lemma isFramedLinkBand_mapOn {n : ℕ} {band : Fin n → ℝ → TangentBundle I M}
    (h : IsFramedLinkBand band) (hW : IsOpen W) (hf : ContMDiffOn I J ∞ f W)
    (hinj : InjOn f W) (himm : ∀ x ∈ W, Injective (mfderiv I J f x))
    (hband : ∀ i t, (band i t).proj ∈ W) :
    IsFramedLinkBand fun i t => tangentMap I J f (band i t) := by
  refine ⟨fun i t => (contMDiffAt_tangentMap hW hf (hband i t)).comp t (h.smooth i t),
    fun i t => congrArg (tangentMap I J f) (h.periodic i t),
    fun i j s t hst => h.injective i j s t (hinj (hband i s) (hband j t) hst), fun i t => ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ) I (fun u => (band i u).proj) t :=
    (h.contMDiff_proj i).mdifferentiableAt (by simp)
  set D := mfderiv I J f (band i t).proj
  have hv : curveVelocity J (f ∘ fun u => (band i u).proj) t =
      D (curveVelocity I (fun u => (band i u).proj) t) := by
    rw [curveVelocity,
      mfderiv_comp t ((hf.contMDiffAt (hW.mem_nhds (hband i t))).mdifferentiableAt (by simp)) hd]
    rfl
  have hli := (h.independent i t).map' D.toLinearMap
    (LinearMap.ker_eq_bot.2 (himm _ (hband i t)))
  show LinearIndependent ℝ (M := TangentSpace J (f (band i t).proj))
    ![curveVelocity J (f ∘ fun u => (band i u).proj) t, D (band i t).2]
  rw [hv]
  have e : (![D (curveVelocity I (fun u => (band i u).proj) t), D (band i t).2] :
      Fin 2 → TangentSpace J (f (band i t).proj)) =
      D.toLinearMap ∘ ![curveVelocity I (fun u => (band i u).proj) t, (band i t).2] := by
    funext j
    fin_cases j <;> rfl
  rw [e]
  exact hli

end Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J ∞ X]
  {oX : ManifoldOrientation J X}

/-- **Transport from a core.** Suppose `X` can be squeezed into every neighbourhood of the compact
set `K`, keeping `K`. Let `Φ₀` be smooth near `K`, injective on it, orientation preserving at its
points and map it into the open set `N`. Then there is an orientation preserving embedding `Φ` of
`X` into `N` such that, for every link `L` in `K`, a smooth family of links in `N` with the
numbering of `L` runs from `Φ₀(L)` to `Φ(L)`. -/
theorem exists_embedding_family_of_squeeze {K : Set X} (hK : IsCompact K)
    (hsqueeze : ∀ W : Set X, IsOpen W → K ⊆ W → ∃ S : ℝ → X → X,
      ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × X => S p.1 p.2) ∧ (∀ x, S 0 x = x) ∧
      (∀ s, Injective (S s)) ∧ (∀ s, IsOrientationPreserving oX oX (S s)) ∧
      (∀ x, S 1 x ∈ W) ∧ ∀ s, MapsTo (S s) K K)
    {Φ₀ : X → M} {O : Set X} (hO : IsOpen O) (hKO : K ⊆ O)
    (hsmooth : ContMDiffOn J I ∞ Φ₀ O) (hinj : InjOn Φ₀ K)
    (hpos : ∀ x ∈ K, PreservesOrientationAt oX o Φ₀ x)
    {N : Set M} (hN : IsOpen N) (hKN : MapsTo Φ₀ K N) :
    ∃ (Φ : X → M) (hΦ : ContMDiff J I ∞ Φ) (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving oX o Φ),
      range Φ ⊆ N ∧
      ∀ L : FramedLink J X, L.image ⊆ K →
        ∃ Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M,
          FramedLink.IsSmoothFamily Ψ ∧ (∀ i p, (Ψ i p).proj ∈ N) ∧
          (∀ i t, Ψ i (0, t) = tangentMap J I Φ₀ (L.band i t)) ∧
          ∀ i t, Ψ i (1, t) = (L.map hΦ hΦinj hΦo.injective_mfderiv).band i t := by
  obtain ⟨W₁, hW₁, hKW₁, hW₁O, hW₁inj, hW₁pos⟩ := exists_isOpen_injOn_preservesOrientationAt
    hK hO hKO (hsmooth.of_le (by simp)) hinj hpos
  set W := W₁ ∩ (O ∩ Φ₀ ⁻¹' N) with hWdef
  have hW : IsOpen W := hW₁.inter (hsmooth.continuousOn.isOpen_inter_preimage hO hN)
  have hKW : K ⊆ W := fun x hx => ⟨hKW₁ hx, hKO hx, hKN hx⟩
  have hfW : ContMDiffOn J I ∞ Φ₀ W := hsmooth.mono fun x hx => hx.2.1
  have hinjW : InjOn Φ₀ W := hW₁inj.mono fun x hx => hx.1
  have himmW : ∀ x ∈ W, Injective (mfderiv J I Φ₀ x) := fun x hx =>
    (hW₁pos x hx.1).bijective.injective
  obtain ⟨S, hS, hS0, hSinj, hSo, hS1, hSK⟩ := hsqueeze W hW hKW
  have hSs : ∀ s, ContMDiff J J ∞ (S s) := fun s =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ : ContMDiff J I ∞ (Φ₀ ∘ S 1) := fun x =>
    (hfW.contMDiffAt (hW.mem_nhds (hS1 x))).comp x (hSs 1 x)
  have hΦo : IsOrientationPreserving oX o (Φ₀ ∘ S 1) :=
    fun x => PreservesOrientationAt.comp (hW₁pos _ (hS1 x).1) (hSo 1 x)
      ((hfW.contMDiffAt (hW.mem_nhds (hS1 x))).mdifferentiableAt (by simp))
      ((hSs 1).mdifferentiableAt (by simp))
  refine ⟨Φ₀ ∘ S 1, hΦ, fun x y h => hSinj 1 (hinjW (hS1 x) (hS1 y) h), hΦo,
    range_subset_iff.2 fun x => (hS1 x).2.2, fun L hL => ?_⟩
  -- the points of `L` stay in the core during the squeeze
  have hW' : ∀ s i t, (tangentMap J J (S s) (L.band i t)).proj ∈ W :=
    fun s i t => hKW (hSK s (hL (L.proj_band_mem_image i t)))
  refine ⟨fun i p => tangentMap J I Φ₀ (tangentMap J J (S p.1) (L.band i p.2)),
    ⟨fun i => ?_, fun s => isFramedLinkBand_mapOn (L.isFramedLinkBand_tangentMap (hSs s) (hSinj s)
      (hSo s).injective_mfderiv) hW hfW hinjW himmW (hW' s)⟩,
    fun i p => (hW' p.1 i p.2).2.2, fun i t => ?_, fun i t => ?_⟩
  · exact fun p => (contMDiffAt_tangentMap hW hfW (hW' p.1 i p.2)).comp p
      ((contMDiff_tangentMap_family hS).comp ((contDiff_fst.contMDiff).prodMk
        ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)) p)
  · simp only [show S 0 = id from funext hS0, tangentMap_id, id]
  · exact (tangentMap_comp_at _ ((hfW.contMDiffAt (hW.mem_nhds (hW' 1 i t))).mdifferentiableAt
      (by simp)) ((hSs 1).mdifferentiableAt (by simp))).symm

/-- Transport from a core up to isotopy: `Φ(L) ∪ C` is isotopic to any link with the framed
points of `Φ₀(L)` and of `C`, for `L` in the core and `C` outside `N`. -/
theorem exists_embedding_of_squeeze {K : Set X} (hK : IsCompact K)
    (hsqueeze : ∀ W : Set X, IsOpen W → K ⊆ W → ∃ S : ℝ → X → X,
      ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × X => S p.1 p.2) ∧ (∀ x, S 0 x = x) ∧
      (∀ s, Injective (S s)) ∧ (∀ s, IsOrientationPreserving oX oX (S s)) ∧
      (∀ x, S 1 x ∈ W) ∧ ∀ s, MapsTo (S s) K K)
    {Φ₀ : X → M} {O : Set X} (hO : IsOpen O) (hKO : K ⊆ O)
    (hsmooth : ContMDiffOn J I ∞ Φ₀ O) (hinj : InjOn Φ₀ K)
    (hpos : ∀ x ∈ K, PreservesOrientationAt oX o Φ₀ x)
    {N : Set M} (hN : IsOpen N) (hKN : MapsTo Φ₀ K N) :
    ∃ (Φ : X → M) (hΦ : ContMDiff J I ∞ Φ) (hΦinj : Injective Φ)
      (hΦo : IsOrientationPreserving oX o Φ),
      range Φ ⊆ N ∧
      ∀ L : FramedLink J X, L.image ⊆ K →
        ∀ (C L' : FramedLink I M)
          (hd : Disjoint (L.map hΦ hΦinj hΦo.injective_mfderiv).image C.image),
          Disjoint C.image N → L'.support = tangentMap J I Φ₀ '' L.support ∪ C.support →
          ((L.map hΦ hΦinj hΦo.injective_mfderiv).union C hd).IsIsotopic L' := by
  obtain ⟨Φ, hΦ, hΦinj, hΦo, hrange, hfam⟩ :=
    exists_embedding_family_of_squeeze hK hsqueeze hO hKO hsmooth hinj hpos hN hKN
  refine ⟨Φ, hΦ, hΦinj, hΦo, hrange, fun L hL C L' hd hCN hL' => ?_⟩
  obtain ⟨Ψ, hΨ, hΨN, h0, h1⟩ := hfam L hL
  have hdisj : ∀ s, Disjoint (hΨ.member s).image
      ((FramedLink.isSmoothFamily_const C).member s).image := fun s =>
          disjoint_left.2 fun x hx hxC => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hCN.notMem_of_mem_left hxC (hΨN i (s, t))
  have h := hΨ.append (FramedLink.isSmoothFamily_const C) hdisj
  have e0 : (h.member 0).support = L'.support := by
    rw [hL']
    show (⋃ i, range fun t => Fin.append Ψ (fun k (p : ℝ × ℝ) => C.band k p.2) i (0, t)) = _
    simp only [FramedLink.support, image_iUnion, ← range_comp]
    ext x
    simp only [mem_iUnion, mem_union, mem_range, Function.comp_apply]
    constructor
    · rintro ⟨i, t, rfl⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, t, by simp [h0]⟩
      | right i => exact .inr ⟨i, t, by simp⟩
    · rintro (⟨i, t, rfl⟩ | ⟨i, t, rfl⟩)
      · exact ⟨Fin.castAdd _ i, t, by simp [h0]⟩
      · exact ⟨Fin.natAdd _ i, t, by simp⟩
  refine .trans _ _ _ (FramedLink.isIsotopic_of_band_eq (L' := h.member 1) (Equiv.refl _)
    fun i => ?_)
    (.trans _ _ _ (.symm _ _ h.isIsotopic) (FramedLink.isIsotopic_of_support_eq e0))
  funext t
  induction i using Fin.addCases with
  | left i =>
    show Fin.append Ψ (fun k (p : ℝ × ℝ) => C.band k p.2) (Fin.castAdd _ i) (1, t) = _
    refine (congrFun (Fin.append_left Ψ (fun k (p : ℝ × ℝ) => C.band k p.2) i) (1, t)).trans ?_
    refine (h1 i t).trans ?_
    exact (congrFun (Fin.append_left (L.map hΦ hΦinj hΦo.injective_mfderiv).band C.band i) t).symm
  | right i =>
    show Fin.append Ψ (fun k (p : ℝ × ℝ) => C.band k p.2) (Fin.natAdd _ i) (1, t) = _
    refine (congrFun (Fin.append_right Ψ (fun k (p : ℝ × ℝ) => C.band k p.2) i) (1, t)).trans ?_
    exact (congrFun (Fin.append_right (L.map hΦ hΦinj hΦo.injective_mfderiv).band C.band i) t).symm

end Canon

end
