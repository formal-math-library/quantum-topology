import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Product
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Resolution
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.VerticalReframing
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Resolving all crossings away from given levels

Let a closed set of the surface miss the crossings of a regular shadow. Resolving the crossings
in small boxes off this set writes the link as a combination of links with embedded shadows which
have the same points as the link over the set, and each of these is a multiple of the product of
the simple closed curves below it. So counts of the points over a system of levels do not grow.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff Topology

namespace Canon.SkeinAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- A link with regular shadow and no crossing is a multiple of the product of the disjoint simple
closed curves under its components. -/
theorem exists_mk_eq_smul_prod_of_crossingless (hE : finrank ℝ E = 2)
    {L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hr : L.IsRegularShadow I (Prod.fst : F × openUnitInterval → F))
    (h0 : L.shadowCrossings (Prod.fst : F × openUnitInterval → F) = ∅) :
    ∃ (r : R) (n : ℕ) (e : Fin n ≃ Fin L.numComponents) (c : Fin n → SimpleClosedCurve I F),
      (∀ i t, c i t = (L.curve (e i) t).1) ∧
      (Pairwise fun i j => Disjoint (c i).range (c j).range) ∧
      mk o R A L = r • (List.ofFn fun i => mk o R A (c i).flatLift).prod := by
  have hinj : ∀ i j s t, (L.curve i s).1 = (L.curve j t).1 → i = j ∧ ∃ m : ℤ, t = s + m := by
    intro i j s t hst
    refine L.isFramedLinkBand.injective i j s t ?_
    by_contra hne
    exact eq_empty_iff_forall_notMem.1 h0 _ ⟨_, L.proj_band_mem_image i s, _,
      L.proj_band_mem_image j t, hne, rfl, hst.symm⟩
  obtain ⟨L', e, r, hv, hc, h⟩ :=
    exists_mk_eq_smul_isVerticallyFramed o R A hE L fun i t => hr.immersed i t
  let c : Fin L.numComponents → SimpleClosedCurve I F := fun i =>
    { toFun := fun t => (L.curve i t).1
      contMDiff_toFun := contMDiff_fst.comp (L.contMDiff_curve i)
      periodic := fun t => congrArg Prod.fst (L.periodic_curve i t)
      injective_mod := fun s t e => (hinj i i s t e).2
      immersion := fun t => hr.immersed i t }
  have hd : Pairwise fun i j => Disjoint (c i).range (c j).range := fun i j hij =>
    disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ => hij (hinj i j s t (hs.trans ht.symm)).1
  have hd' : Pairwise fun i j => Disjoint (c (e.symm i)).range (c (e.symm j)).range :=
    fun i j hij => hd fun h => hij (e.symm.injective h)
  refine ⟨r, _, e.symm, fun i => c (e.symm i), fun i t => rfl, hd', ?_⟩
  rw [h, mk_eq_prod_of_isVerticallyFramed o R A hv (fun i => c (e.symm i))
    (fun i t => by show (L.curve _ t).1 = _; rw [← hc, e.apply_symm_apply]) hd']

/-- A link whose crossings avoid a closed set is a combination of links without crossings and with
the same points over that set. -/
theorem mk_mem_span_crossingless (hE : finrank ℝ E = 2) {D : Set F} (hD : IsClosed D)
    (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (hr : L.IsRegularShadow I (Prod.fst : F × openUnitInterval → F))
    (hLD : Disjoint D (L.shadowCrossings (Prod.fst : F × openUnitInterval → F))) :
    mk o R A L ∈ Submodule.span R (mk o R A ''
      {L' | L'.IsRegularShadow I (Prod.fst : F × openUnitInterval → F) ∧
        L'.shadowCrossings (Prod.fst : F × openUnitInterval → F) = ∅ ∧
        L'.image ∩ Prod.fst ⁻¹' D = L.image ∩ Prod.fst ⁻¹' D}) := by
  induction hn : (L.shadowCrossings (Prod.fst : F × openUnitInterval → F)).ncard
    using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    subst hn
    have hfin := FramedLink.finite_shadowCrossings contMDiff_fst hE hr
    rcases eq_empty_or_nonempty (L.shadowCrossings (Prod.fst : F × openUnitInterval → F)) with
      h0 | ⟨x, hx⟩
    · exact Submodule.subset_span ⟨L, ⟨hr, h0, rfl⟩, rfl⟩
    obtain ⟨L₁, LA, LB, hiso, htriple, ⟨hA, hAs, hAD⟩, hB, hBs, hBD⟩ :=
      FramedLink.exists_resolution_within hE (Skein.thickeningOrientation o)
        (isIntervalBundleWithZeroSection_prod I F) hr hx
        (hD.isOpen_compl.mem_nhds (hLD.notMem_of_mem_right hx))
    rw [compl_compl] at hAD hBD
    have step : ∀ {L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)},
        L'.IsRegularShadow I (Prod.fst : F × openUnitInterval → F) →
        L'.shadowCrossings Prod.fst ⊆ L.shadowCrossings Prod.fst \ {x} →
        L'.image ∩ Prod.fst ⁻¹' D = L.image ∩ Prod.fst ⁻¹' D →
        mk o R A L' ∈ Submodule.span R (mk o R A ''
          {L'' | L''.IsRegularShadow I (Prod.fst : F × openUnitInterval → F) ∧
            L''.shadowCrossings (Prod.fst : F × openUnitInterval → F) = ∅ ∧
            L''.image ∩ Prod.fst ⁻¹' D = L.image ∩ Prod.fst ⁻¹' D}) := fun {L'} h hs he =>
      he ▸ ih _ ((ncard_le_ncard hs (hfin.subset sdiff_subset)).trans_lt
        (ncard_sdiff_singleton_lt_of_mem hx hfin)) L' h
        (hLD.mono_right (hs.trans sdiff_subset)) rfl
    have h : mk o R A L = (A : R) • mk o R A LA + (↑A⁻¹ : R) • mk o R A LB :=
      (mk_eq_of_isIsotopic o R A hiso).trans (SkeinModule.mk_kauffmanTriple htriple)
    rw [h]
    exact add_mem (Submodule.smul_mem _ _ (step hA hAs hAD))
      (Submodule.smul_mem _ _ (step hB hBs hBD))

end Canon.SkeinAlgebra

end
