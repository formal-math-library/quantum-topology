import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Uniqueness
import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Family
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Radius

/-!
# Bands along framed links and their families

Every framed link in a manifold without boundary has disjoint embedded bands with any multiplicity
of parallel copies in them, and a smooth family of framed links has a smooth family of bands, so
that parallel copies of isotopic links are isotopic.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The derivative of a band followed backwards. -/
lemma hasMFDerivAt_band_neg {e : ℝ × ℝ → M} (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e) (t s : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => e (-q.1, q.2)) (t, s)
      ((differential 𝓘(ℝ, ℝ × ℝ) I e (-t, s)).comp
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) :=
  (he.mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, s)
    (((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
      ).hasMFDerivAt

omit [IsManifold I ∞ M] in
/-- A band that follows a framed curve backwards has the longitudes of the band, backwards. -/
lemma bandLongitude_neg {e : ℝ × ℝ → M} (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e) (s t : ℝ) :
    bandLongitude I (fun q : ℝ × ℝ => e (-q.1, q.2)) s t = bandLongitude I e s (-t) := by
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  rw [(hasMFDerivAt_band_neg he t s).mfderiv]
  refine congrArg (differential 𝓘(ℝ, ℝ × ℝ) I e (-t, s)) ?_
  show ((-0 : ℝ), (1 : ℝ)) = (0, 1)
  rw [neg_zero]

omit [IsManifold I ∞ M] in
/-- An embedded band may be followed backwards. -/
lemma IsSmoothBand.neg {e : ℝ × ℝ → M} {δ : ℝ} (he : IsSmoothBand I e δ) :
    IsSmoothBand I (fun q : ℝ × ℝ => e (-q.1, q.2)) δ := by
  refine ⟨he.width_pos, he.smooth.comp (contDiff_fst.neg.prodMk contDiff_snd).contMDiff,
    fun s t => ?_, fun t t' s s' hs hs' h => ?_, fun t s hs => ?_⟩
  · have h := (he.periodic s) (-(t + 1))
    dsimp only at h
    rw [show -(t + 1) + 1 = -t by ring] at h
    exact h.symm
  · obtain ⟨h₁, k, hk⟩ := he.injective (-t) (-t') s s' hs hs' h
    exact ⟨h₁, -k, by push_cast; linarith⟩
  · rw [(hasMFDerivAt_band_neg he.smooth t s).mfderiv]
    intro v w hvw
    have h := he.immersion (-t) s hs hvw
    have h₁ : -v.1 = -w.1 := congrArg Prod.fst h
    exact Prod.ext (neg_inj.1 h₁) (congrArg Prod.snd h :)

namespace FramedLink

/-- Parallel copies of a link, followed in the other numbering and directions, are parallel copies
of the renumbered link. -/
theorem IsParallelCopies.reindex {K K' L : FramedLink I M} {i : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies i L) (e : Fin K.numComponents ≃ Fin K'.numComponents)
    (r : Fin K.numComponents → Bool)
    (hK : ∀ c t, K'.band (e c) (if r c then -t else t) = K.band c t) :
    ∃ L' : FramedLink I M, K'.IsParallelCopies (i ∘ e.symm) L' ∧ L.IsIsotopic L' := by
  obtain ⟨b, δ, hb, hd, hKb, f, x, hx, hxδ, hL⟩ := h
  let b' : Fin K'.numComponents → ℝ × ℝ → M := fun c q =>
    b (e.symm c) (if r (e.symm c) then -q.1 else q.1, q.2)
  have hb' : ∀ c, IsSmoothBand I (b' c) δ := fun c => by
    cases hr : r (e.symm c)
    · simpa [b', hr] using hb (e.symm c)
    · simpa [b', hr] using (hb (e.symm c)).neg
  have hlong : ∀ c s t, bandLongitude I (b' c) s t =
      bandLongitude I (b (e.symm c)) s (if r (e.symm c) then -t else t) := fun c s t => by
    cases hr : r (e.symm c)
    · simp [b', hr]
    · simpa [b', hr] using bandLongitude_neg (hb (e.symm c)).smooth s t
  let f' : Fin L.numComponents ≃ (c : Fin K'.numComponents) × Fin (i (e.symm c)) :=
    f.trans (Equiv.sigmaCongrLeft e.symm).symm
  have hf' : ∀ j, e.symm (f' j).1 = (f j).1 := fun j =>
    congrArg Sigma.fst (Equiv.apply_symm_apply (Equiv.sigmaCongrLeft e.symm) (f j))
  have hband : IsFramedLinkBand fun j t => bandLongitude I (b' (f' j).1) (x j) t :=
    isFramedLinkBand_bandLongitude hb' (fun c c' t t' s s' hs hs' h =>
      e.symm.injective (hd _ _ _ _ s s' hs hs' h)) (κ := fun j => (f' j).1)
      (fun j j' h₁ h₂ => hx j j' (by rw [← hf' j, ← hf' j', h₁]) h₂) hxδ
  refine ⟨⟨L.numComponents, _, hband⟩, ⟨b', δ, hb', fun c c' t t' s s' hs hs' h =>
      e.symm.injective (hd _ _ _ _ s s' hs hs' h), fun c t => ?_, f', x,
      fun j j' h₁ h₂ => hx j j' (by rw [← hf' j, ← hf' j', h₁]) h₂, hxδ, fun _ _ => rfl⟩,
    .rel _ _ (.of_band_eq (Equiv.refl _) (fun j => r (f j).1) fun j t => ?_)⟩
  · rw [hlong]
    have h := hK (e.symm c) (if r (e.symm c) then -t else t)
    rw [Equiv.apply_symm_apply, hKb] at h
    cases hr : r (e.symm c) <;> simpa [hr] using h
  · show bandLongitude I (b' (f' j).1) (x j) _ = _
    rw [hlong, hf', hL]
    cases hr : r (f j).1 <;> simp

end FramedLink

variable [I.Boundaryless] [T2Space M]

/-- A smooth family of framed links has a smooth family of disjoint embedded bands. -/
theorem exists_bandFamily {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hb : ∀ u, IsFramedLinkBand fun i t => Φ i (u, t)) :
    ∃ (G : Fin n → ℝ × ℝ × ℝ → M) (ε : ℝ), (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (G i)) ∧
      (∀ i u t, bandLongitude I (fun q : ℝ × ℝ => G i (u, q)) 0 t =
        Φ i (Real.smoothTransition u, t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (∀ i, IsSmoothBand I (fun q : ℝ × ℝ => G i (u, q)) ε) ∧
        ∀ i j t t' s s', |s| ≤ ε → |s'| ≤ ε → G i (u, t, s) = G j (u, t', s') → i = j := by
  have hper : ∀ i p, Φ i (p + ((0, 1) : ℝ × ℝ)) = Φ i p := fun i p => by
    have h : Φ i (p.1, p.2 + 1) = Φ i p := (hb p.1).periodic i p.2
    rwa [show p + ((0, 1) : ℝ × ℝ) = (p.1, p.2 + 1) from Prod.ext (add_zero _) rfl]
  have hproj : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p => (Φ i p).proj := fun i =>
    (Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp (hs i)
  have hG₀ : ∀ i, ∃ G : (ℝ × ℝ) × (Fin 1 → ℝ) → M,
      ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (Fin 1 → ℝ)) I ∞ G ∧ (∀ p w, G (p + (0, 1), w) = G (p, w)) ∧
      (∀ u t, G ((u, t), 0) = (Φ i (Real.smoothTransition u, t)).proj) ∧
      ∀ u t w, differential 𝓘(ℝ, Fin 1 → ℝ) I (fun w => G ((u, t), w)) 0 w =
        w 0 • ((Φ i (Real.smoothTransition u, t)).2 : E) := by
    intro i
    obtain ⟨G, hG, hGp, hGm, hGd, -⟩ := Skein.exists_add_linear_family (ι := Fin 1) isOpen_univ
      (fun p => mem_univ _) (((hproj i).comp contDiff_fst.contMDiff).contMDiffOn
        : ContMDiffOn _ I ∞ (fun z : (ℝ × ℝ) × (Fin 1 → ℝ) => (Φ i z.1).proj) univ)
      (fun p w => congrArg Bundle.TotalSpace.proj (hper i p)) (R := fun _ => Φ i) (fun _ => hs i)
      (fun _ => hper i) (fun _ p => rfl)
    refine ⟨G, hG, hGp, hGm, fun u t w => ?_⟩
    rw [hGd, show differential 𝓘(ℝ, Fin 1 → ℝ) I (fun w : Fin 1 → ℝ =>
      ((fun p => (Φ i p).proj) ∘ Prod.fst) (((Real.smoothTransition u, t) : ℝ × ℝ), w))
        (0 : Fin 1 → ℝ) = 0 from
      mfderiv_const (I := 𝓘(ℝ, Fin 1 → ℝ)) (c := (Φ i (Real.smoothTransition u, t)).proj)]
    simp only [zero_apply, zero_add, Finset.univ_unique, Fin.default_eq_zero]
    exact Finset.sum_singleton _ _
  choose G hG hGp hGm hGd using hG₀
  have hτ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hvel : ∀ i u t, differential 𝓘(ℝ) I (fun t => G i ((u, t), 0)) t 1 =
      (curveVelocity I (fun t => (Φ i (Real.smoothTransition u, t)).proj) t : E) := fun i u t => by
    rw [show (fun t => G i ((u, t), (0 : Fin 1 → ℝ))) =
      fun t => (Φ i (Real.smoothTransition u, t)).proj from funext (hGm i u)]
    rfl
  have himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, Injective (differential 𝓘(ℝ, ℝ × (Fin 1 → ℝ)) I
      (fun q => G i ((u, q.1), q.2)) (t, 0)) := by
    intro u _ i t
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [Skein.differential_member_middle (hG i), hvel, hGd] at hv
    have hli : LinearIndependent ℝ (M := E)
        ![(curveVelocity I (fun t => (Φ i (Real.smoothTransition u, t)).proj) t : E),
          (Φ i (Real.smoothTransition u, t)).2] := (hb _).independent i t
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 hli _ _ hv
    exact Prod.ext h₁ (funext fun j => by rw [Subsingleton.elim j 0]; exact h₂)
  obtain ⟨ε, hε, hεp⟩ := Skein.exists_radius hG hGp (fun u _ i j s t h => by
    rw [hGm, hGm] at h
    exact (hb _).injective i j s t h) himm
  let c : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ
  have hc : ∀ s, ‖c s‖ = |s| := fun s => (pi_norm_const s).trans (Real.norm_eq_abs s)
  set B : Fin n → ℝ × ℝ × ℝ → M := fun i z => G i ((z.1, z.2.1), c z.2.2) with hB
  have hBs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (B i) := fun i =>
    (hG i).comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (c.contDiff.comp (contDiff_snd.comp contDiff_snd))).contMDiff
  have hmem : ∀ i u, ContMDiff 𝓘(ℝ, ℝ × (Fin 1 → ℝ)) I ∞
      fun q : ℝ × (Fin 1 → ℝ) => G i ((u, q.1), q.2) :=
    fun i u => (hG i).comp (f := fun q : ℝ × (Fin 1 → ℝ) => ((u, q.1), q.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contMDiff
  have hder : ∀ i u t s, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => B i (u, q)) (t, s)
      ((differential 𝓘(ℝ, ℝ × (Fin 1 → ℝ)) I (fun q => G i ((u, q.1), q.2)) (t, c s)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) :=
    fun i u t s => ((hmem i u).mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, s)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
        ).hasFDerivAt).hasMFDerivAt
  refine ⟨B, ε, hBs, fun i u t => ?_, fun u hu => ?_⟩
  · refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show G i ((u, t), c 0) = _
      rw [map_zero, hGm]
    · show (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => B i (u, q)) (t, 0) ((0, 1) : ℝ × ℝ) : E) = _
      rw [(hder i u t 0).mfderiv, map_zero]
      show differential 𝓘(ℝ, ℝ × (Fin 1 → ℝ)) I (fun q => G i ((u, q.1), q.2)) (t, 0)
        ((0 : ℝ), c 1) = _
      rw [Skein.differential_member_middle (hG i), zero_smul, zero_add, hGd]
      simp [c]
      rfl
  · obtain ⟨hI, hJ⟩ := hεp u hu
    refine ⟨fun i => ⟨hε, (hBs i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
      fun s t => by simpa [hB] using hGp i (u, t) (c s), fun t t' s s' hs hs' h => ?_,
      fun t s hs => ?_⟩, fun i j t t' s s' hs hs' h => ?_⟩
    · obtain ⟨-, hww, hk⟩ := hJ i i t t' (c s) (c s') (by rw [hc]; exact hs)
        (by rw [hc]; exact hs') h
      exact ⟨congrFun hww 0, hk⟩
    · rw [(hder i u t s).mfderiv]
      intro v w hvw
      have h := hI i t (c s) (by rw [hc]; exact hs) hvw
      exact Prod.ext (congrArg Prod.fst h :) (congrFun (congrArg Prod.snd h) 0 :)
    · exact (hJ i j t t' (c s) (c s') (by rw [hc]; exact hs) (by rw [hc]; exact hs') h).1

namespace FramedLink

/-- Every framed link has disjoint embedded bands around its components. -/
theorem exists_bands (K : FramedLink I M) : ∃ (e : Fin K.numComponents → ℝ × ℝ → M) (δ : ℝ),
    0 < δ ∧ (∀ c, IsSmoothBand I (e c) δ) ∧
      (∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c') ∧
      ∀ c t, K.band c t = bandLongitude I (e c) 0 t := by
  obtain ⟨G, ε, -, hmid, hG⟩ := exists_bandFamily (Φ := fun i p => K.band i p.2)
    (fun i => (K.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff)
    (fun _ => K.isFramedLinkBand)
  obtain ⟨hb, hd⟩ := hG 0 (left_mem_Icc.2 zero_le_one)
  rcases Nat.eq_zero_or_pos K.numComponents with h | h
  · have : IsEmpty (Fin K.numComponents) := h ▸ Fin.isEmpty'
    exact ⟨isEmptyElim, 1, one_pos, isEmptyElim, isEmptyElim, isEmptyElim⟩
  · exact ⟨_, ε, (hb ⟨0, h⟩).width_pos, hb, hd, fun c t => (hmid c 0 t).symm⟩

omit [I.Boundaryless] [T2Space M] in
/-- Any number of distinct small heights on disjoint bands, any number of times each. -/
theorem exists_heights {n : ℕ} (i : Fin n → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (f : Fin N ≃ (c : Fin n) × Fin (i c)) (x : Fin N → ℝ),
      (∀ j j', (f j).1 = (f j').1 → x j = x j' → j = j') ∧ ∀ j, |x j| < δ := by
  refine ⟨∑ c, i c, finSigmaFinEquiv.symm, fun j => δ / (2 + (j : ℕ)), fun j j' _ h => ?_,
    fun j => ?_⟩
  · rw [div_eq_div_iff (by positivity) (by positivity)] at h
    exact Fin.ext (Nat.cast_injective (R := ℝ) (by
      have := mul_left_cancel₀ hδ.ne' h
      linarith))
  · rw [abs_of_pos (by positivity)]
    exact div_lt_self hδ (by have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _; linarith)

/-- Every framed link has parallel copies of every multiplicity. -/
theorem exists_isParallelCopies (K : FramedLink I M) (i : Fin K.numComponents → ℕ) :
    ∃ L, K.IsParallelCopies i L := by
  obtain ⟨e, δ, hδ, he, hd, hK⟩ := K.exists_bands
  obtain ⟨N, f, x, hx, hxδ⟩ := exists_heights i hδ
  exact ⟨⟨N, _, isFramedLinkBand_bandLongitude he hd hx hxδ⟩, e, δ, he, hd, hK, f, x, hx, hxδ,
    fun _ _ => rfl⟩

/-- Parallel copies of two links joined by a smooth family, with multiplicities that correspond
along it, are isotopic. -/
theorem IsParallelCopies.isIsotopic_of_family {K K' : FramedLink I M}
    (e : Fin K.numComponents ≃ Fin K'.numComponents) (r : Fin K.numComponents → Bool)
    {Φ : Fin K.numComponents → ℝ × ℝ → TangentBundle I M}
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hb : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t)) (h₀ : ∀ i t, Φ i (0, t) = K.band i t)
    (h₁ : ∀ i t, Φ i (1, t) = K'.band (e i) (if r i then -t else t))
    {i : Fin K.numComponents → ℕ} {L L' : FramedLink I M} (hL : K.IsParallelCopies i L)
    (hL' : K'.IsParallelCopies (i ∘ e.symm) L') : L.IsIsotopic L' := by
  obtain ⟨G, ε, hG, hmid, hGb⟩ := exists_bandFamily hs hb
  obtain ⟨hb₀, hd₀⟩ := hGb 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hb₁, hd₁⟩ := hGb 1 (right_mem_Icc.2 zero_le_one)
  rcases Nat.eq_zero_or_pos K.numComponents with h | h
  · have : IsEmpty (Fin K.numComponents) := h ▸ Fin.isEmpty'
    obtain ⟨L'', hL'', hiso⟩ := hL.reindex e isEmptyElim isEmptyElim
    exact hiso.trans _ _ _ (hL''.isIsotopic hL')
  obtain ⟨N, f, x, hx, hxε⟩ := exists_heights i (hb₀ ⟨0, h⟩).width_pos
  have hτ : ∀ a, Real.smoothTransition a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨Real.smoothTransition.nonneg a, Real.smoothTransition.le_one a⟩
  let J : ℝ → Fin N → ℝ → TangentBundle I M := fun u j t =>
    bandLongitude I (fun q : ℝ × ℝ => G (f j).1 (u, q)) (x j) t
  have hJ : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedLinkBand (J u) := fun u hu =>
    isFramedLinkBand_bandLongitude (hGb u hu).1 (hGb u hu).2 hx hxε
  let J₀ : FramedLink I M := ⟨N, J 0, hJ 0 (left_mem_Icc.2 zero_le_one)⟩
  let J₁ : FramedLink I M := ⟨N, J 1, hJ 1 (right_mem_Icc.2 zero_le_one)⟩
  let K₁ : FramedLink I M := ⟨_, _, hb 1⟩
  have hJ₀ : K.IsParallelCopies i J₀ := ⟨_, ε, hb₀, hd₀, fun c t => by
    rw [hmid, Real.smoothTransition.zero, h₀], f, x, hx, hxε, fun _ _ => rfl⟩
  have hJ₁ : K₁.IsParallelCopies i J₁ := ⟨_, ε, hb₁, hd₁, fun c t => by
    rw [hmid, Real.smoothTransition.one], f, x, hx, hxε, fun _ _ => rfl⟩
  obtain ⟨J₁', hJ₁', hiso⟩ := hJ₁.reindex (K' := K') e r fun c t => (h₁ c t).symm
  refine (hL.isIsotopic hJ₀).trans _ _ _ (Relation.EqvGen.trans _ J₁ _ (.rel _ _ ⟨Equiv.refl _,
    fun _ => false, fun j p => bandLongitude I
      (fun q : ℝ × ℝ => G (f j).1 (Real.smoothTransition p.1, q)) (x j) p.2, fun j => ?_,
    fun a => hJ _ (hτ a), fun j t => by simp [J₀, J], fun j t => by simp [J₁, J]⟩)
    (hiso.trans _ _ _ (hJ₁'.isIsotopic hL')))
  have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
      fun p : ℝ × ℝ × ℝ => (⟨p, ((0, 0, 1) : ℝ × ℝ × ℝ)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2, x j) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk contDiff_const)).contMDiff
  refine ((((hG (f j).1).contMDiff_tangentMap (m := ∞) le_rfl).comp hV).comp hp).congr fun p => ?_
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  have hc := ((hG (f j).1).mdifferentiableAt (by simp)).hasMFDerivAt.comp (p.2, x j)
    ((hasFDerivAt_const (Real.smoothTransition p.1) (p.2, x j)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (p.2, x j))).hasMFDerivAt
  rw [show (fun q : ℝ × ℝ => G (f j).1 (Real.smoothTransition p.1, q)) =
    G (f j).1 ∘ fun q => (Real.smoothTransition p.1, id q) from rfl, hc.mfderiv]
  rfl

/-- Parallel copies of links joined by one step of isotopy, of the same multiplicities, are
isotopic. -/
theorem IsotopyStep.parallelCopies {K K' : FramedLink I M} (h : IsotopyStep K K') :
    ∃ e : Fin K.numComponents ≃ Fin K'.numComponents, ∀ (i : Fin K.numComponents → ℕ) L L',
      K.IsParallelCopies i L → K'.IsParallelCopies (i ∘ e.symm) L' → L.IsIsotopic L' := by
  obtain ⟨e, r, Φ, hs, hb, h₀, h₁⟩ := h
  exact ⟨e, fun i L L' => IsParallelCopies.isIsotopic_of_family e r hs hb h₀ h₁⟩

end FramedLink

end Canon

end
