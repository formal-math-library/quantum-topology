import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece
import Canon.Other.Proofs.Manifold.StandardOrientation
import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Uniqueness
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Threading and embeddings

Parallel copies are carried to parallel copies by embeddings, so threading commutes with the maps
of skein modules that embeddings induce. Two embeddings with disjoint ranges turn threading into
the bilinear union of skein modules: this is how a threaded link is computed piece by piece.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {f : M → N} {g : M₂ → N}

omit [IsManifold I ∞ M] in
/-- A band narrower than an embedded band is embedded. -/
lemma IsSmoothBand.mono {e : ℝ × ℝ → M} {δ ε : ℝ} (h : IsSmoothBand I e δ) (hε : 0 < ε)
    (hle : ε ≤ δ) : IsSmoothBand I e ε :=
  ⟨hε, h.smooth, h.periodic, fun t t' s s' hs hs' => h.injective t t' s s' (hs.trans hle)
    (hs'.trans hle), fun t s hs => h.immersion t s (hs.trans hle)⟩

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- An injective immersion carries an embedded band to an embedded band. -/
lemma IsSmoothBand.map {e : ℝ × ℝ → M} {δ : ℝ} (h : IsSmoothBand I e δ) (hf : ContMDiff I J ∞ f)
    (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x)) :
    IsSmoothBand J (f ∘ e) δ := by
  refine ⟨h.width_pos, hf.comp h.smooth, fun s t => congrArg f (h.periodic s t),
    fun t t' s s' hs hs' heq => h.injective t t' s s' hs hs' (hinj heq), fun t s hs => ?_⟩
  rw [mfderiv_comp (t, s) (hf.mdifferentiableAt (by simp)) (h.smooth.mdifferentiableAt (by simp))]
  exact (himm _).comp (h.immersion t s hs)

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The longitudes of the image of a band are the images of its longitudes. -/
lemma bandLongitude_map {e : ℝ × ℝ → M} (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e)
    (hf : ContMDiff I J ∞ f) (s t : ℝ) :
    bandLongitude J (f ∘ e) s t = tangentMap I J f (bandLongitude I e s t) := by
  rw [bandLongitude, mfderiv_comp (t, s) (hf.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))]
  rfl

namespace FramedLink

/-- Parallel copies may be chosen inside an arbitrarily narrow part of given bands. -/
lemma IsParallelCopies.exists_width_le {K L : FramedLink I M} {i : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies i L) :
    ∃ (e : Fin K.numComponents → ℝ × ℝ → M) (δ : ℝ), 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ →
      (∀ c, IsSmoothBand I (e c) ε) ∧
      (∀ c c' t t' s s', |s| ≤ ε → |s'| ≤ ε → e c (t, s) = e c' (t', s') → c = c') ∧
      (∀ c t, K.band c t = bandLongitude I (e c) 0 t) ∧
      ∃ (L' : FramedLink I M) (f : Fin L'.numComponents ≃ (c : Fin K.numComponents) × Fin (i c))
        (s : Fin L'.numComponents → ℝ),
        K.IsParallelCopies i L' ∧ (∀ j j', (f j).1 = (f j').1 → s j = s j' → j = j') ∧
        (∀ j, |s j| < ε) ∧ ∀ j t, L'.band j t = bandLongitude I (e (f j).1) (s j) t := by
  obtain ⟨e, δ, he, hd, hK, f, s, hs, hsδ, -⟩ := h
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = if K.numComponents = 0 then 1 else δ := ⟨_, rfl⟩
  have hpos : 0 < δ' := by
    split_ifs at hδ' with h0
    · exact hδ' ▸ one_pos
    · exact hδ' ▸ (he ⟨0, Nat.pos_of_ne_zero h0⟩).width_pos
  have hδc : ∀ c : Fin K.numComponents, δ' = δ := fun c => by
    rw [hδ', if_neg (Nat.ne_of_gt c.pos)]
  refine ⟨e, δ', hpos, fun ε hε hle => ?_⟩
  have he' : ∀ c, IsSmoothBand I (e c) ε := fun c => (he c).mono hε (hle.trans (hδc c).le)
  have hd' : ∀ c c' t t' s s', |s| ≤ ε → |s'| ≤ ε → e c (t, s) = e c' (t', s') → c = c' :=
    fun c c' t t' a a' ha ha' => hd c c' t t' a a' (ha.trans (hle.trans (hδc c).le))
      (ha'.trans (hle.trans (hδc c).le))
  have hx : ∀ j j', (f j).1 = (f j').1 → ε / δ * s j = ε / δ * s j' → j = j' := fun j j' hc h' =>
    hs j j' hc (mul_left_cancel₀ (div_ne_zero hε.ne' (he (f j).1).width_pos.ne') h')
  have hlt : ∀ j, |ε / δ * s j| < ε := fun j => by
    have hδp := (he (f j).1).width_pos
    rw [abs_mul, abs_of_pos (div_pos hε hδp), div_mul_eq_mul_div, div_lt_iff₀ hδp]
    exact mul_lt_mul_of_pos_left (hsδ j) hε
  exact ⟨he', hd', hK, ⟨L.numComponents, fun j t => bandLongitude I (e (f j).1) (ε / δ * s j) t,
    isFramedLinkBand_bandLongitude he' hd' hx hlt⟩, f, fun j => ε / δ * s j,
    ⟨e, ε, he', hd', hK, f, _, hx, hlt, fun _ _ => rfl⟩, hx, hlt, fun _ _ => rfl⟩

/-- Parallel copies are carried to parallel copies by an injective immersion. -/
lemma IsParallelCopies.map {K L : FramedLink I M} {i : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies i L) (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) :
    (K.map hf hinj himm).IsParallelCopies i (L.map hf hinj himm) := by
  obtain ⟨e, δ, he, hd, hK, σ, s, hs, hsδ, hL⟩ := h
  refine ⟨fun c => f ∘ e c, δ, fun c => (he c).map hf hinj himm,
    fun c c' t t' a a' ha ha' h' => hd c c' t t' a a' ha ha' (hinj h'), fun c t => ?_,
    σ, s, hs, hsδ, fun j t => ?_⟩
  · exact (congrArg (tangentMap I J f) (hK c t)).trans (bandLongitude_map (he c).smooth hf 0 t).symm
  · exact (congrArg (tangentMap I J f) (hL j t)).trans
      (bandLongitude_map (he _).smooth hf (s j) t).symm

variable [T2Space M] [T2Space M₂]

/-- Parallel copies of two links, moved by embeddings with disjoint ranges, form up to isotopy
parallel copies of the union of the moved links. -/
lemma IsParallelCopies.exists_union {K L : FramedLink I M} {K' L' : FramedLink I₂ M₂}
    {i : Fin K.numComponents → ℕ} {i' : Fin K'.numComponents → ℕ}
    (h : K.IsParallelCopies i L) (h' : K'.IsParallelCopies i' L')
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    (hg : ContMDiff I₂ J ∞ g) (hginj : Injective g) (hgimm : ∀ x, Injective (mfderiv I₂ J g x))
    (hfg : Disjoint (range f) (range g)) (hd) :
    ∃ (P : FramedLink I M) (P' : FramedLink I₂ M₂) (hP : _),
      L.IsIsotopic P ∧ L'.IsIsotopic P' ∧
      ((K.map hf hinj himm).union (K'.map hg hginj hgimm) hd).IsParallelCopies
        (Fin.append i i') ((P.map hf hinj himm).union (P'.map hg hginj hgimm) hP) := by
  obtain ⟨e, δ, hδ, he⟩ := h.exists_width_le
  obtain ⟨e', δ', hδ', he'⟩ := h'.exists_width_le
  obtain ⟨eb, ed, eK, P, σ, x, hP₀, hx, hxε, hP⟩ := he _ (lt_min hδ hδ') (min_le_left _ _)
  obtain ⟨eb', ed', eK', P', σ', x', hP₀', hx', hxε', hP'⟩ :=
    he' _ (lt_min hδ hδ') (min_le_right _ _)
  have hP₁₂ : Disjoint (P.map hf hinj himm).image (P'.map hg hginj hgimm).image :=
    P.disjoint_image_map hf hinj himm
      (hfg.symm.mono_left (by rw [FramedLink.image_map]; exact image_subset_range _ _))
  let eu : Fin (K.numComponents + K'.numComponents) → ℝ × ℝ → N :=
    Fin.append (fun c => f ∘ e c) fun c => g ∘ e' c
  -- the numbering of the components of the union of copies
  let ν : Fin (P.numComponents + P'.numComponents) ≃
      (c : Fin (K.numComponents + K'.numComponents)) × Fin (Fin.append i i' c) :=
    finSumFinEquiv.symm.trans (((σ.trans (Equiv.sigmaCongrRight fun c =>
        finCongr (Fin.append_left i i' c).symm)).sumCongr (σ'.trans (Equiv.sigmaCongrRight fun c =>
        finCongr (Fin.append_right i i' c).symm))).trans
      ((Equiv.sumSigmaDistrib fun c => Fin (Fin.append i i' (finSumFinEquiv c))).symm.trans
        (Equiv.sigmaCongrLeft (β := fun c => Fin (Fin.append i i' c)) finSumFinEquiv)))
  have hνl : ∀ j, (ν (Fin.castAdd _ j)).1 = Fin.castAdd _ (σ j).1 :=
      fun j => by simp [ν, Equiv.sumSigmaDistrib]
  have hνr : ∀ j, (ν (Fin.natAdd _ j)).1 = Fin.natAdd _ (σ' j).1 :=
      fun j => by simp [ν, Equiv.sumSigmaDistrib]
  refine ⟨P, P', hP₁₂, h.isIsotopic hP₀, h'.isIsotopic hP₀', eu, min δ δ', ?_, ?_, ?_, ν,
    Fin.append x x', ?_, ?_, ?_⟩
  · intro (c : Fin (K.numComponents + K'.numComponents))
    induction c using Fin.addCases with
    | left c => simpa [eu] using (eb c).map hf hinj himm
    | right c => simpa [eu] using (eb' c).map hg hginj hgimm
  · intro (c : Fin (K.numComponents + K'.numComponents))
      (c' : Fin (K.numComponents + K'.numComponents)) t t' a a' ha ha' h''
    induction c using Fin.addCases with
    | left c => induction c' using Fin.addCases with
      | left c' =>
        simp only [eu, Fin.append_left, Function.comp_apply] at h''
        rw [ed c c' t t' a a' ha ha' (hinj h'')]
      | right c' =>
        simp only [eu, Fin.append_left, Fin.append_right, Function.comp_apply] at h''
        exact absurd h'' (hfg.ne_of_mem (mem_range_self _) (mem_range_self _))
    | right c => induction c' using Fin.addCases with
      | left c' =>
        simp only [eu, Fin.append_left, Fin.append_right, Function.comp_apply] at h''
        exact absurd h''.symm (hfg.ne_of_mem (mem_range_self _) (mem_range_self _))
      | right c' =>
        simp only [eu, Fin.append_right, Function.comp_apply] at h''
        rw [ed' c c' t t' a a' ha ha' (hginj h'')]
  · intro (c : Fin (K.numComponents + K'.numComponents)) t
    show Fin.append (fun c t => tangentMap I J f (K.band c t))
      (fun c t => tangentMap I₂ J g (K'.band c t)) c t = bandLongitude J (eu c) 0 t
    induction c using Fin.addCases with
    | left c => simp [eu, eK, bandLongitude_map (eb c).smooth hf]
    | right c => simp [eu, eK', bandLongitude_map (eb' c).smooth hg]
  · intro (j : Fin (P.numComponents + P'.numComponents))
      (j' : Fin (P.numComponents + P'.numComponents)) hc hjj
    induction j using Fin.addCases with
    | left j => induction j' using Fin.addCases with
      | left j' =>
        have hc : Fin.castAdd _ (σ j).1 = Fin.castAdd _ (σ j').1 :=
          (hνl j).symm.trans (hc.trans (hνl j'))
        have hjj : x j = x j' :=
          (Fin.append_left x x' j).symm.trans (hjj.trans (Fin.append_left x x' j'))
        exact congrArg _ (hx j j' (Fin.castAdd_injective _ _ hc) hjj)
      | right j' =>
        have hc := congrArg Fin.val ((hνl j).symm.trans (hc.trans (hνr j')))
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hc
        omega
    | right j => induction j' using Fin.addCases with
      | left j' =>
        have hc := congrArg Fin.val ((hνr j).symm.trans (hc.trans (hνl j')))
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hc
        omega
      | right j' =>
        have hc : Fin.natAdd _ (σ' j).1 = Fin.natAdd _ (σ' j').1 :=
          (hνr j).symm.trans (hc.trans (hνr j'))
        have hjj : x' j = x' j' :=
          (Fin.append_right x x' j).symm.trans (hjj.trans (Fin.append_right x x' j'))
        exact congrArg _ (hx' j j' (Fin.natAdd_injective _ _ hc) hjj)
  · intro (j : Fin (P.numComponents + P'.numComponents))
    induction j using Fin.addCases with
    | left j => exact (congrArg abs (Fin.append_left x x' j)).trans_lt (hxε j)
    | right j => exact (congrArg abs (Fin.append_right x x' j)).trans_lt (hxε' j)
  · intro (j : Fin (P.numComponents + P'.numComponents)) t
    show Fin.append (fun j t => tangentMap I J f (P.band j t))
      (fun j t => tangentMap I₂ J g (P'.band j t)) j t =
        bandLongitude J (eu (ν j).1) (Fin.append x x' j) t
    induction j using Fin.addCases with
    | left j => simp [eu, hνl, hP, bandLongitude_map (eb (σ j).1).smooth hf]
    | right j => simp [eu, hνr, hP', bandLongitude_map (eb' (σ' j).1).smooth hg]

omit [T2Space M] [T2Space M₂] in
/-- A link inside an open piece of a manifold is the image of a link of that piece. -/
theorem exists_map_subtypeVal_eq (L : FramedLink I M) (U : TopologicalSpace.Opens M)
    (h : L.image ⊆ U) :
    ∃ L₀ : FramedLink I U, ∀ hinj himm,
      L₀.map (contMDiff_subtype_val (n := ∞)) hinj himm = L := by
  classical
  rcases isEmpty_or_nonempty (Fin L.numComponents) with hL | ⟨⟨i₀⟩⟩
  · refine ⟨⟨L.numComponents, isEmptyElim, ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩⟩,
      fun _ _ => ?_⟩
    obtain ⟨n, b, hb⟩ := L
    simp only [FramedLink.map, FramedLink.mk.injEq, true_and]
    exact heq_of_eq (funext isEmptyElim)
  let r : M → U := fun x =>
    if hx : x ∈ U then ⟨x, hx⟩ else ⟨_, h (L.proj_band_mem_image i₀ 0)⟩
  have hval : ∀ x ∈ U, (r x : M) = x := fun x hx => by simp [r, hx]
  have hr : ContMDiffOn I I ∞ r U := fun x hx => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ x).1
    (contMDiffWithinAt_id.congr (fun y hy => hval y hy) (hval x hx))
  have hinj : Injective (Subtype.val : U → M) := Subtype.val_injective
  have himm : ∀ x, Injective (mfderiv I I (Subtype.val : U → M) x) := fun x =>
    ((U.isLocalDiffeomorph_val (I := I) (n := ∞) x).mfderivToContinuousLinearEquiv
      (by simp)).injective
  have hpt : ∀ i t, (L.band i t).proj ∈ U := fun i t => h (L.proj_band_mem_image i t)
  have hband : ∀ i t, tangentMap I I (Subtype.val : U → M) (tangentMap I I r (L.band i t)) =
      L.band i t := fun i t => by
    have hd : MDifferentiableAt I I r (L.band i t).proj :=
      (hr.contMDiffAt (U.isOpen.mem_nhds (hpt i t))).mdifferentiableAt (by simp)
    rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hd]
    have hev : (Subtype.val : U → M) ∘ r =ᶠ[𝓝 (L.band i t).proj] id :=
      Filter.eventually_of_mem (U.isOpen.mem_nhds (hpt i t)) hval
    refine Bundle.TotalSpace.ext hev.eq_of_nhds (heq_of_eq ?_)
    show mfderiv I I ((Subtype.val : U → M) ∘ r) _ _ = _
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  have hsmooth : ∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞ fun t => tangentMap I I r (L.band i t) := by
    intro i t
    have ho : IsOpen (Bundle.TotalSpace.proj ⁻¹' (U : Set M) : Set (TangentBundle I M)) :=
      U.isOpen.preimage (Bundle.contMDiff_proj (IB := I) (n := ∞)
        (TangentSpace I : M → Type _)).continuous
    have hT : ContMDiffAt I.tangent I.tangent ∞ (tangentMap I I r) (L.band i t) := by
      refine ((hr.contMDiffOn_tangentMapWithin (by simp) U.isOpen.uniqueMDiffOn).contMDiffAt
        (ho.mem_nhds (hpt i t))).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds (hpt i t)] with p hp
      rw [tangentMap, tangentMapWithin, mfderivWithin_of_isOpen U.isOpen hp]
    exact hT.comp t (L.isFramedLinkBand.smooth i t)
  have hb := IsFramedLinkBand.of_map hsmooth contMDiff_subtype_val hinj himm (by
    simpa only [hband] using L.isFramedLinkBand)
  refine ⟨⟨L.numComponents, _, hb⟩, fun hinj' himm' => ?_⟩
  obtain ⟨n, b, hb'⟩ := L
  simp only [FramedLink.map, FramedLink.mk.injEq, true_and, heq_eq_eq]
  funext i t
  exact hband i t

end FramedLink

namespace SkeinModule

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ E₂]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N} {o₂ : ManifoldOrientation I₂ M₂}
  {R : Type*} [CommRing R] {A : Rˣ} {P : Polynomial R}

/-- Threading any polynomial along a link without components gives the class of that link. -/
lemma isThreading_of_numComponents_eq_zero {K : FramedLink I M} (hK : K.numComponents = 0) :
    IsThreading o A P K (mk o R A K) := by
  have : IsEmpty (Fin K.numComponents) := hK ▸ Fin.isEmpty'
  refine ⟨fun _ => K, fun i => ⟨isEmptyElim, 1, isEmptyElim, isEmptyElim, isEmptyElim,
    Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, ?_⟩
  simp [Fintype.piFinset]

/-- Threading commutes with the map of skein modules induced by an embedding. -/
theorem IsThreading.map {K : FramedLink I M} {x : SkeinModule o R A}
    (hx : IsThreading o A P K x) (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) :
    IsThreading o' A P (K.map hf hinj ho.injective_mfderiv) (map R A hf hinj ho x) := by
  obtain ⟨L, hL, rfl⟩ := hx
  refine ⟨fun i => (L i).map hf hinj ho.injective_mfderiv,
    fun i => (hL i).map hf hinj ho.injective_mfderiv, ?_⟩
  simp only [map_sum, map_smul, map_mk]
  rfl

/-- Parallel copies of two pieces moved by embeddings with disjoint ranges combine to parallel
copies of their union whose weighted sum is the union of the weighted sums. -/
theorem exists_parallelCopies_union₂ [T2Space M] [T2Space M₂] {K : FramedLink I M}
    {K' : FramedLink I₂ M₂} (P : Fin K.numComponents → Polynomial R)
    (Q : Fin K'.numComponents → Polynomial R) {L : (Fin K.numComponents → ℕ) → FramedLink I M}
    (hL : ∀ i, K.IsParallelCopies i (L i))
    {L' : (Fin K'.numComponents → ℕ) → FramedLink I₂ M₂}
    (hL' : ∀ i, K'.IsParallelCopies i (L' i)) (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (ho : IsOrientationPreserving o o' f) (hg : ContMDiff I₂ J ∞ g) (hginj : Injective g)
    (hgo : IsOrientationPreserving o₂ o' g) (hfg : Disjoint (range f) (range g)) (hd) :
    ∃ L'' : (Fin (K.numComponents + K'.numComponents) → ℕ) → FramedLink J N,
      (∀ i, ((K.map hf hinj ho.injective_mfderiv).union (K'.map hg hginj hgo.injective_mfderiv)
        hd).IsParallelCopies i (L'' i)) ∧
      (∑ i ∈ Fintype.piFinset fun c => (Fin.append P Q c).support,
          (∏ c, (Fin.append P Q c).coeff (i c)) • mk o' R A (L'' i)) =
        union₂ R A hf hinj ho hg hginj hgo hfg
          (∑ i ∈ Fintype.piFinset fun c => (P c).support,
            (∏ c, (P c).coeff (i c)) • mk o R A (L i))
          (∑ i ∈ Fintype.piFinset fun c => (Q c).support,
            (∏ c, (Q c).coeff (i c)) • mk o₂ R A (L' i)) := by
  set K'' := (K.map hf hinj ho.injective_mfderiv).union (K'.map hg hginj hgo.injective_mfderiv) hd
    with hK''
  have hcop : ∀ i : Fin (K.numComponents + K'.numComponents) → ℕ, ∃ L'', K''.IsParallelCopies
      i L'' ∧
      mk o' R A L'' = union₂ R A hf hinj ho hg hginj hgo hfg
        (mk o R A (L fun c => i (Fin.castAdd _ c)))
            (mk o₂ R A (L' fun c => i (Fin.natAdd _ c))) := by
    intro i
    obtain ⟨P₁, P₂, hP, h₁, h₂, h₁₂⟩ := (hL fun c => i (Fin.castAdd _ c)).exists_union
      (hL' fun c => i (Fin.natAdd _ c)) hf hinj ho.injective_mfderiv hg hginj
      hgo.injective_mfderiv hfg hd
    have happ : Fin.append (fun c => i (Fin.castAdd _ c)) (fun c => i (Fin.natAdd _ c)) = i :=
      Fin.append_castAdd_natAdd
    exact ⟨_, happ ▸ h₁₂, by rw [mk_eq_mk_of_isIsotopic h₁, mk_eq_mk_of_isIsotopic h₂, union₂_mk]⟩
  choose L'' hL'' hmk using hcop
  refine ⟨L'', hL'', ?_⟩
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, hmk]
  rw [Finset.sum_comm, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => Fin.append p.1 p.2)
    (fun i => (fun c => i (Fin.castAdd _ c), fun c => i (Fin.natAdd _ c))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    refine Fintype.mem_piFinset.2 fun c => ?_
    induction c using Fin.addCases with
    | left c => simpa using hp.1 c
    | right c => simpa using hp.2 c
  · intro i hi
    simp only [Fintype.mem_piFinset] at hi
    exact Finset.mem_product.2
      ⟨Fintype.mem_piFinset.2 fun c => by simpa using hi (Fin.castAdd _ c),
        Fintype.mem_piFinset.2 fun c => by simpa using hi (Fin.natAdd _ c)⟩
  · intro p _
    simp
  · intro i _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp [Fin.prod_univ_add, mul_comm]

/-- Threading a union of two pieces moved by embeddings with disjoint ranges gives the union of
the threaded pieces. -/
theorem IsThreading.union [T2Space M] [T2Space M₂] {K : FramedLink I M} {K' : FramedLink I₂ M₂}
    {x : SkeinModule o R A} {y : SkeinModule o₂ R A}
    (hx : IsThreading o A P K x) (hy : IsThreading o₂ A P K' y)
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (ho : IsOrientationPreserving o o' f)
    (hg : ContMDiff I₂ J ∞ g) (hginj : Injective g) (hgo : IsOrientationPreserving o₂ o' g)
    (hfg : Disjoint (range f) (range g)) (hd) :
    IsThreading o' A P
      ((K.map hf hinj ho.injective_mfderiv).union (K'.map hg hginj hgo.injective_mfderiv) hd)
      (union₂ R A hf hinj ho hg hginj hgo hfg x y) := by
  obtain ⟨L, hL, rfl⟩ := hx
  obtain ⟨L', hL', rfl⟩ := hy
  obtain ⟨L'', hL'', h⟩ := exists_parallelCopies_union₂ (A := A) (fun _ => P) (fun _ => P) hL hL' hf
    hinj ho hg hginj hgo hfg hd
  refine ⟨L'', hL'', h.symm.trans ?_⟩
  have e : Fin.append (fun _ : Fin K.numComponents => P) (fun _ : Fin K'.numComponents => P) =
      fun _ => P := funext fun c => by induction c using Fin.addCases <;> simp
  simp only [e]
  rfl

end SkeinModule

end Canon

end
