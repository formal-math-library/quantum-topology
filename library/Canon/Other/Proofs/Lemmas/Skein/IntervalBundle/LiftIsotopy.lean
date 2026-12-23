import Canon.Other.Proofs.Lemmas.Skein.Homotopy.MemberClass
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Skein.IntervalBundle

/-!
# Framed lifts of isotopic diagrams

An isotopy invariant of framed links that forgets framings takes the same value on all framed
lifts of all diagrams in one isotopy class.
-/

noncomputable section

open Set Function Bundle Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] [T2Space M]

/-- A link with the same points as `L` has the framed points of a link with the same parametrised
curves as `L`. -/
theorem FramedLink.exists_support_eq_curve_eq {L L' : FramedLink J M} (h : L.image = L'.image) :
    ∃ (K : FramedLink J M) (e : Fin L.numComponents ≃ Fin K.numComponents),
      K.support = L'.support ∧ ∀ i t, K.curve (e i) t = L.curve i t := by
  choose σ hσ using exists_component_of_image_subset h.subset
  choose u d hu hsm hd hshift using fun i => L.exists_reparam i (σ i) (hσ i)
  have hinj : Injective σ := fun i j e => by
    have hsurj : ∀ i, range (L.curve i) = range (L'.curve (σ i)) := fun i => by
      refine subset_antisymm (hσ i) ?_
      obtain ⟨l, hl⟩ := exists_component_of_image_subset h.symm.subset (σ i)
      obtain ⟨t, ht⟩ := hl (hσ i ⟨0, rfl⟩)
      exact ((L.isFramedLinkBand.injective l i t 0 ht).1) ▸ hl
    obtain ⟨t, ht⟩ := (hsurj j ▸ e ▸ (hsurj i).subset) ⟨0, rfl⟩
    exact ((L.isFramedLinkBand.injective j i t 0 ht).1).symm
  let K : FramedLink J M := ⟨L.numComponents, fun i t => L'.band (σ i) (u i t),
    L'.isFramedLinkBand.reparam hinj hsm
      (fun i t => by rcases hd i with ⟨-, h⟩ | ⟨-, h⟩ <;> [exact (h t).ne'; exact (h t).ne])
      (fun i => (hd i).imp And.left And.left) hshift⟩
  refine ⟨K, Equiv.refl _, subset_antisymm ?_ ?_, hu⟩
  · exact iUnion_subset fun i => range_subset_iff.2 fun t =>
      mem_iUnion.2 ⟨σ i, mem_range_self _⟩
  · refine iUnion_subset fun j => range_subset_iff.2 fun w => ?_
    obtain ⟨i, t, ht⟩ := mem_image.1 (h ▸ L'.proj_band_mem_image j w)
    refine mem_iUnion.2 ⟨i, t, ?_⟩
    obtain ⟨rfl, q, hq⟩ := L'.isFramedLinkBand.injective (σ i) j (u i t) w ((hu i t).trans ht)
    show L'.band (σ i) (u i t) = L'.band (σ i) w
    rw [hq]
    simpa using ((L'.isFramedLinkBand.periodic (σ i)).int_mul q (u i t)).symm

/-- A link with the same points as `L` may be isotoped through changes of parameter to one with
the same parametrised curves. -/
theorem FramedLink.exists_isIsotopic_curve_eq {L L' : FramedLink J M} (h : L.image = L'.image) :
    ∃ (K : FramedLink J M) (e : Fin L.numComponents ≃ Fin K.numComponents),
      K.IsIsotopic L' ∧ ∀ i t, K.curve (e i) t = L.curve i t :=
  let ⟨K, e, hK, he⟩ := exists_support_eq_curve_eq h
  ⟨K, e, isIsotopic_of_support_eq hK, he⟩

omit [IsManifold J ∞ M] [T2Space M] in
/-- Zero vectors along a periodic curve are periodic. -/
private lemma periodic_zero_band {c : ℝ → M} (h : Periodic c 1) :
    Periodic (fun t => (⟨c t, 0⟩ : TangentBundle J M)) 1 :=
  fun t => congrArg (fun x : M => (⟨x, 0⟩ : TangentBundle J M)) (h t)

/-- An isotopy invariant of framed links that forgets the framing is the same on framed lifts of
isotopic diagrams. -/
theorem SimpleDiagram.IsIsotopic.invariant_lift_eq [FiniteDimensional ℝ E'] {α : Type*}
    {f : FramedLink J M → α} (hiso : ∀ L L' : FramedLink J M, L.IsIsotopic L' → f L = f L')
    (hfree : ∀ (L L' : FramedLink J M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
      (∀ i t, L'.curve (e i) t = L.curve i t) → f L = f L')
    (hE : finrank ℝ E' = 3) {D D' : SimpleDiagram I F} (h : D.IsIsotopic D') {s : F → M}
    {L L' : FramedLink J M} (hL : D.IsFramedLift s L) (hL' : D'.IsFramedLift s L') :
    f L = f L' := by
  obtain ⟨Φ, hΦ, hd, h0, h1⟩ := h
  obtain ⟨⟨p, hp, hs, hps, -⟩, e, he⟩ := hL
  obtain ⟨-, e', he'⟩ := hL'
  have hsi : Injective s := LeftInverse.injective hps
  -- the family of curves in the zero section
  let Ψ : Fin D.numComponents → ℝ × ℝ → TangentBundle J M := fun i q => ⟨s (Φ i q.1 q.2), 0⟩
  have hΨ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J.tangent ∞ (Ψ i) := fun i =>
    (contMDiff_zeroSection ℝ (TangentSpace J : M → Type _)).comp
      (hs.comp ((hΦ i).comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff)))
  have hper : ∀ i r, Periodic (fun t => Ψ i (r, t)) 1 := fun i r =>
    periodic_zero_band (fun t => congrArg s ((Φ i r).periodic t))
  have hemb : ∀ r, ∀ i t, Skein.IsEmbeddedAt J Ψ (i, r, t) := fun r i t => by
    refine ⟨fun h0' => (Φ i r).immersion t ?_, fun j u eq => ?_⟩
    · have hc := mfderiv_comp (I := 𝓘(ℝ)) (I' := J) (I'' := I) (f := fun v => s (Φ i r v))
        (g := p) t (hp.mdifferentiableAt (by simp))
        ((hs.comp (Φ i r).contMDiff_toFun).mdifferentiableAt (by simp))
      rw [show p ∘ (fun v => s (Φ i r v)) = (Φ i r).toFun from funext fun v => hps _] at hc
      exact (congrArg (fun l => l (1 : ℝ)) hc).trans
        ((congrArg (mfderiv J I p _) h0').trans (map_zero _))
    · have e' : Φ i r t = Φ j r u := hsi eq
      obtain rfl : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 (hd r hij) ⟨t, rfl⟩ ⟨u, e'.symm⟩
      exact ⟨rfl, (Φ i r).injective_mod t u e'⟩
  have hL0 : Skein.IsMemberAt Ψ 0 L := ⟨e.symm, fun i t => by
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [he, Equiv.symm_apply_apply]
    exact (congrArg (fun c : ℝ → F => s (c t)) (h0 i)).symm⟩
  obtain ⟨L₁, hL₁⟩ := Skein.exists_isMemberAt hE hΨ hper (s := 1) (hemb 1)
  rw [Skein.invariant_eq_of_forall_isEmbeddedAt hiso hfree hE hΨ hper (fun r _ => hemb r) hL0 hL₁]
  -- the last member has the points of `L'`
  obtain ⟨e₁, he₁⟩ := hL₁
  have himg : L₁.image = L'.image := Set.ext fun x => by
    rw [FramedLink.mem_image, FramedLink.mem_image]
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain ⟨j, w, hw⟩ := mem_iUnion.1 (h1.subset (mem_iUnion.2 ⟨e₁ i, t, rfl⟩))
      exact ⟨e' j, w, ((he' j w).trans (congrArg s hw)).trans (he₁ i t).symm⟩
    · rintro ⟨j, w, rfl⟩
      obtain ⟨j, rfl⟩ := e'.surjective j
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 (h1.symm.subset (mem_iUnion.2 ⟨j, w, rfl⟩))
      refine ⟨e₁.symm i, t, (he₁ _ t).trans ?_⟩
      rw [Equiv.apply_symm_apply]
      exact (congrArg s ht).trans (he' j w).symm
  obtain ⟨K, e₂, hK, hKc⟩ := FramedLink.exists_isIsotopic_curve_eq himg
  exact (hfree L₁ K e₂ hKc).trans (hiso K L' hK)

end Canon
