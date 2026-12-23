import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkMapAt
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorPush

/-!
# Isotopies of links pushed forward by maps that are local diffeomorphisms in the interior

Pushing forward is functorial, and an isotopy of links in the interior can be pushed forward along
an injective map that is a local diffeomorphism at interior points. Isotopic links inside two
disjoint regions have isotopic unions.
-/

noncomputable section

open Set Bundle Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  [IsManifold K ∞ P]

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Links of the interior that are isotopic are joined by one smooth family in the interior. -/
theorem IsIsotopic.exists_interior_family {L L' : FramedLink I M} (h : L.IsIsotopic L')
    (hL : ∀ i t, I.IsInteriorPoint (L.band i t).proj)
    (hL' : ∀ i t, I.IsInteriorPoint (L'.band i t).proj) :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
      (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M),
      IsSmoothFamily Φ ∧ (∀ i t, Φ i (0, t) = L.band i t) ∧
      (∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) ∧
      ∀ i p, I.IsInteriorPoint (Φ i p).proj := by
  obtain ⟨e, r, Φ, hs, hb, h0, h1⟩ := isIsotopic_iff_isotopyStep.1 h
  obtain ⟨Ψ, hΨ, g0, g1, hi⟩ := IsSmoothFamily.exists_interior (Φ := Φ) ⟨hs, hb⟩
    (fun i t => by rw [h0]; exact hL i t) fun i t => by rw [h1]; exact hL' _ _
  exact ⟨e, r, Ψ, hΨ, fun i t => (g0 i t).trans (h0 i t), fun i t => (g1 i t).trans (h1 i t), hi⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A family of links in the interior is pushed forward to a family of links by an injective map
that is a local diffeomorphism at interior points. -/
theorem IsSmoothFamily.map_at {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (h : IsSmoothFamily Φ) (hi : ∀ i p, I.IsInteriorPoint (Φ i p).proj) {f : M → N}
    (hinj : Injective f) (hf : ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ f x) :
    IsSmoothFamily fun i p => tangentMap I J f (Φ i p) := by
  refine ⟨fun i p => ?_, fun s => (h.2 s).map_at hinj fun i t => hf _ (hi i (s, t))⟩
  obtain ⟨Ψ, hΨ, hfΨ⟩ := hf _ (hi i p)
  have hT : ContMDiffOn I.tangent J.tangent ∞ (tangentMapWithin I J f Ψ.source)
      (Bundle.TotalSpace.proj ⁻¹' Ψ.source) :=
    (Ψ.contMDiffOn_toFun.congr hfΨ).contMDiffOn_tangentMapWithin (by simp)
      Ψ.open_source.uniqueMDiffOn
  have ho : IsOpen (Bundle.TotalSpace.proj ⁻¹' Ψ.source : Set (TangentBundle I M)) :=
    Ψ.open_source.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  suffices hg : ContMDiffAt I.tangent J.tangent ∞ (tangentMap I J f) (Φ i p) from
    hg.comp p (h.1 i p)
  refine (hT.contMDiffAt (ho.mem_nhds hΨ)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hΨ] with q hq
  rw [tangentMapWithin_eq_tangentMap (Ψ.open_source.uniqueMDiffWithinAt hq)
    ((Ψ.contMDiffOn_toFun.congr hfΨ).contMDiffAt
      (Ψ.open_source.mem_nhds hq) |>.mdifferentiableAt (by simp))]

/-- Isotopic links of the interior stay isotopic when pushed forward along an injective map that
is a local diffeomorphism at interior points. -/
theorem IsIsotopic.mapAt {L L' : FramedLink I M} (h : L.IsIsotopic L') {f : M → N}
    (hinj : Injective f) (hf : ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ f x)
    (hL : ∀ i t, I.IsInteriorPoint (L.band i t).proj)
    (hL' : ∀ i t, I.IsInteriorPoint (L'.band i t).proj) :
    (L.mapAt hinj fun i t => hf _ (hL i t)).IsIsotopic
      (L'.mapAt hinj fun i t => hf _ (hL' i t)) := by
  obtain ⟨e, r, Φ, hΦ, h0, h1, hi⟩ := h.exists_interior_family hL hL'
  exact .rel _ _ ⟨e, r, fun i p => tangentMap I J f (Φ i p), (hΦ.map_at hi hinj hf).1,
    (hΦ.map_at hi hinj hf).2, fun i t => congrArg (tangentMap I J f) (h0 i t),
    fun i t => congrArg (tangentMap I J f) (h1 i t)⟩

omit [FiniteDimensional ℝ E] [T2Space M]

/-- Disjoint links that move in two disjoint sets have isotopic unions. -/
theorem isIsotopic_union {L₁ L₁' L₂ L₂' : FramedLink I M} {A B : Set M} (hAB : Disjoint A B)
    {e₁ : Fin L₁.numComponents ≃ Fin L₁'.numComponents} {r₁ : Fin L₁.numComponents → Bool}
    {Φ : Fin L₁.numComponents → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ)
    (hΦ0 : ∀ i t, Φ i (0, t) = L₁.band i t)
    (hΦ1 : ∀ i t, Φ i (1, t) = L₁'.band (e₁ i) (if r₁ i then -t else t))
    (hA : ∀ i p, (Φ i p).proj ∈ A)
    {e₂ : Fin L₂.numComponents ≃ Fin L₂'.numComponents} {r₂ : Fin L₂.numComponents → Bool}
    {Ψ : Fin L₂.numComponents → ℝ × ℝ → TangentBundle I M} (hΨ : IsSmoothFamily Ψ)
    (hΨ0 : ∀ i t, Ψ i (0, t) = L₂.band i t)
    (hΨ1 : ∀ i t, Ψ i (1, t) = L₂'.band (e₂ i) (if r₂ i then -t else t))
    (hB : ∀ i p, (Ψ i p).proj ∈ B)
    (h : Disjoint L₁.image L₂.image) (h' : Disjoint L₁'.image L₂'.image) :
    (L₁.union L₂ h).IsIsotopic (L₁'.union L₂' h') := by
  have hd : ∀ s, Disjoint (hΦ.member s).image (hΨ.member s).image := fun s =>
    Set.disjoint_left.2 fun x hx hx' => by
      obtain ⟨i, t, rfl⟩ := mem_image.1 hx
      obtain ⟨j, t', hj⟩ := mem_image.1 hx'
      exact disjoint_left.1 hAB (hA i (s, t)) (hj ▸ hB j (s, t'))
  let ε : Fin (L₁.numComponents + L₂.numComponents) ≃ Fin (L₁'.numComponents + L₂'.numComponents) :=
    finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans finSumFinEquiv)
  have hl : ∀ i, ε (Fin.castAdd L₂.numComponents i) = Fin.castAdd L₂'.numComponents (e₁ i) :=
    fun i => by simp [ε]
  have hr : ∀ i, ε (Fin.natAdd L₁.numComponents i) = Fin.natAdd L₁'.numComponents (e₂ i) :=
    fun i => by simp [ε]
  refine .rel _ _ ⟨ε, Fin.append r₁ r₂, Fin.append Φ Ψ, (hΦ.append hΨ hd).1, (hΦ.append hΨ hd).2,
    fun i t => ?_, fun i t => ?_⟩
  · change Fin.append Φ Ψ i (0, t) = Fin.append L₁.band L₂.band i t
    induction i using Fin.addCases with
    | left i => simp [hΦ0]
    | right i => simp [hΨ0]
  · change Fin.append Φ Ψ i (1, t) = Fin.append L₁'.band L₂'.band (ε i) _
    induction i using Fin.addCases with
    | left i => rw [hl]; simp [hΦ1]
    | right i => rw [hr]; simp [hΨ1]

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*}
  [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [FiniteDimensional ℝ E] [T2Space M]

/-- Pushed into disjoint parts of one manifold, pairwise isotopic links of two interiors have
isotopic unions. -/
theorem IsIsotopic.union_mapAt {L L' : FramedLink I M} {K K' : FramedLink I₂ M₂}
    (h : L.IsIsotopic L') (h₂ : K.IsIsotopic K') {f : M → N} (hinj : Injective f)
    (hf : ∀ x, I.IsInteriorPoint x → IsLocalDiffeomorphAt I J ∞ f x)
    (hL : ∀ i t, I.IsInteriorPoint (L.band i t).proj)
    (hL' : ∀ i t, I.IsInteriorPoint (L'.band i t).proj)
    {g : M₂ → N} (ginj : Injective g)
    (hg : ∀ x, I₂.IsInteriorPoint x → IsLocalDiffeomorphAt I₂ J ∞ g x)
    (hK : ∀ i t, I₂.IsInteriorPoint (K.band i t).proj)
    (hK' : ∀ i t, I₂.IsInteriorPoint (K'.band i t).proj)
    (hd : Disjoint (f '' {x | I.IsInteriorPoint x}) (g '' {x | I₂.IsInteriorPoint x}))
    (h₀ : Disjoint (L.mapAt hinj fun i t => hf _ (hL i t)).image
      (K.mapAt ginj fun i t => hg _ (hK i t)).image)
    (h₁ : Disjoint (L'.mapAt hinj fun i t => hf _ (hL' i t)).image
      (K'.mapAt ginj fun i t => hg _ (hK' i t)).image) :
    ((L.mapAt hinj fun i t => hf _ (hL i t)).union
        (K.mapAt ginj fun i t => hg _ (hK i t)) h₀).IsIsotopic
      ((L'.mapAt hinj fun i t => hf _ (hL' i t)).union
        (K'.mapAt ginj fun i t => hg _ (hK' i t)) h₁) := by
  obtain ⟨e, r, Φ, hΦ, a0, a1, hi⟩ := h.exists_interior_family hL hL'
  obtain ⟨e₂, r₂, Ψ, hΨ, b0, b1, hj⟩ := h₂.exists_interior_family hK hK'
  exact isIsotopic_union hd (hΦ.map_at hi hinj hf) (fun i t => congrArg (tangentMap I J f) (a0 i t))
    (fun i t => congrArg (tangentMap I J f) (a1 i t)) (fun i p => ⟨_, hi i p, rfl⟩)
    (hΨ.map_at hj ginj hg) (fun i t => congrArg (tangentMap I₂ J g) (b0 i t))
    (fun i t => congrArg (tangentMap I₂ J g) (b1 i t)) (fun i p => ⟨_, hj i p, rfl⟩) h₀ h₁

end Canon.FramedLink

end
