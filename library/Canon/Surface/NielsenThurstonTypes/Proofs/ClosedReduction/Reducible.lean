/-
A permuted family of curves of a closed surface, not all contractible, reduces.
-/
import Canon.Surface.NielsenThurstonTypes
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.Isotopy

/-!
# Permuted families of curves reduce

Let `φ` be a homeomorphism of a closed oriented smooth surface which carries each of finitely many
disjoint simple closed curves to a curve freely homotopic to one of them.  If one of the curves is
not contractible, then the curves which are not, one for each free homotopy class, form an
essential multicurve which `φ` carries to an isotopic one: this is how a class reducible off
finitely many points passes to the closed surface when some of its curves survive.

## Main results

* `Surface.exists_essentialMulticurve_of_curveHomotopic`: the multicurve.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Surface

/-- A curve isotopic to `C` along an isotopy of the space, as an isotopy of subsets. -/
theorem isotopicB_image_of_isotopy {X : Type*} [TopologicalSpace X] {G : I → X ≃ₜ X}
    (hG : Continuous fun p : I × X => G p.1 p.2) (h0 : G 0 = Homeomorph.refl X) (C : Set X) :
    IsotopicB C (G 1 '' C) := by
  refine ⟨fun p => G p.1 p.2, hG.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd)),
    fun t => (G t).isEmbedding.comp IsEmbedding.subtypeVal, fun x => by simp [h0], ?_⟩
  exact (range_comp (G 1) Subtype.val).trans (by rw [Subtype.range_coe])

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]

/-- **A permuted family of curves, not all contractible, reduces**: some essential multicurve is
carried to an isotopic one. -/
theorem exists_essentialMulticurve_of_curveHomotopic (o : Manifold.Orientation (𝓡 2) M)
    (φ : M ≃ₜ M) {𝒞 : Set (Set M)} (hfin : 𝒞.Finite) (hscc : ∀ C ∈ 𝒞, IsSimpleClosedCurve C)
    (hd : 𝒞.Pairwise Disjoint) (hperm : ∀ C ∈ 𝒞, ∃ D ∈ 𝒞, CurveHomotopic (φ '' C) D)
    (hne : ∃ C ∈ 𝒞, ¬ IsContractibleCurve C) :
    ∃ 𝒟 : Set (Set M), IsEssentialMulticurve 𝒟 ∧ IsotopicB (φ '' ⋃₀ 𝒟) (⋃₀ 𝒟) := by
  classical
  -- the curves which are not contractible, up to free homotopy
  let 𝒩 : Set (Set M) := {C ∈ 𝒞 | ¬ IsContractibleCurve C}
  have : Finite 𝒩 := (hfin.subset fun C hC => hC.1).to_subtype
  let s : Setoid 𝒩 := ⟨fun C D => CurveHomotopic C.1 D.1,
    fun C => .refl (hscc _ C.2.1), fun h => h.symm, fun h h' => h.trans h'⟩
  have hτ : ∀ q : Quotient s, ∃ q' : Quotient s, CurveHomotopic (φ '' q.out.1) q'.out.1 := by
    intro q
    obtain ⟨D, hD, hCD⟩ := hperm _ q.out.2.1
    have hDn : ¬ IsContractibleCurve D := fun h =>
      q.out.2.2 ((isContractibleCurve_image_homeomorph φ q.out.1).1
        (hCD.symm.isContractibleCurve h))
    exact ⟨⟦⟨D, hD, hDn⟩⟧, hCD.trans (Quotient.mk_out (s := s) ⟨D, hD, hDn⟩).symm⟩
  choose τ hτ using hτ
  have hinj : Injective τ := by
    intro q q' h
    have h1 : CurveHomotopic (φ '' q.out.1) (φ '' q'.out.1) := (hτ q).trans (h ▸ (hτ q').symm)
    have h2 := h1.image φ.symm.isEmbedding
    simp only [← image_comp, Homeomorph.symm_comp_self, image_id] at h2
    rw [← q.out_eq, ← q'.out_eq]
    exact Quotient.sound h2
  have : Nonempty (Quotient s) := by
    obtain ⟨C, hC, hCn⟩ := hne
    exact ⟨⟦⟨C, hC, hCn⟩⟧⟩
  have hdj : ∀ {q q' : Quotient s}, q ≠ q' →
      Disjoint q.out.1 q'.out.1 ∧ ¬ IsotopicB q.out.1 q'.out.1 := fun {q q'} hqq' => by
    refine ⟨hd q.out.2.1 q'.out.2.1 fun h => hqq' ?_, fun h => hqq' ?_⟩
    · rw [← q.out_eq, ← q'.out_eq, Subtype.ext h]
    · rw [← q.out_eq, ← q'.out_eq]
      exact Quotient.sound (CurveHomotopic.of_isotopicB (hscc _ q.out.2.1) h)
  refine ⟨range fun q : Quotient s => q.out.1, ⟨range_nonempty _, finite_range _, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨hscc _ q.out.2.1, fun h => q.out.2.2 h.isContractibleCurve,
      not_isPeripheralLoop_of_compactSpace _⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ hqq'
    exact hdj fun h => hqq' (h ▸ rfl)
  -- the two families are homotopic curve by curve, hence isotopic
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  let j : M ≃ₜ ↥((∅ : Set M)ᶜ) :=
    (Homeomorph.Set.univ M).symm.trans (Homeomorph.setCongr compl_empty.symm)
  have hj : ∀ C : Set M, ((↑) ⁻¹' C : Set ↥((∅ : Set M)ᶜ)) = j '' C := fun C => by
    ext z
    exact ⟨fun hz => ⟨z.1, hz, Subtype.ext rfl⟩, fun ⟨w, hw, hwz⟩ => hwz ▸ hw⟩
  obtain ⟨G, hG, g0, -, g1⟩ := exists_isotopy_image_iUnion_of_curveHomotopic o
    (finite_empty (α := M)) (C := fun i => φ '' (e.symm i).out.1)
    (D := fun i => (τ (e.symm i)).out.1)
    (fun i k hik => (disjoint_image_iff φ.injective).2 (hdj (e.symm.injective.ne hik)).1)
    (fun i k hik => (hdj (hinj.ne (e.symm.injective.ne hik))).1)
    (fun i => by simp) (fun i => by simp)
    (fun i h => (e.symm i).out.2.2 <| by
      rw [hj, ← image_comp] at h
      exact (isContractibleCurve_image_homeomorph (φ.trans j) _).1 h)
    (fun i => by
      rw [hj, hj]
      exact (hτ _).image j.isEmbedding)
  have hbij : Bijective τ := Finite.injective_iff_bijective.1 hinj
  have hsrc : φ '' ⋃₀ range (fun q : Quotient s => q.out.1) = ⋃ i, φ '' (e.symm i).out.1 := by
    rw [sUnion_range, image_iUnion]
    exact (e.symm.surjective.iUnion_comp fun q => φ '' q.out.1).symm
  have htgt : ⋃₀ range (fun q : Quotient s => q.out.1) = ⋃ i, (τ (e.symm i)).out.1 := by
    rw [sUnion_range]
    exact ((hbij.surjective.comp e.symm.surjective).iUnion_comp fun q => q.out.1).symm
  rw [hsrc, htgt, ← g1]
  exact isotopicB_image_of_isotopy hG g0 _

end Surface
