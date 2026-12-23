/-
A sutured manifold whose components are products is a product.
-/
import Canon.Lemmas.FloerApplications.Sutured.Components
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Products of components

The components of a compact sutured manifold are finitely many open and closed parts.  If each is
a product, the homeomorphisms from their upper halves times the interval make one of the whole.

## Main results

* `FarFloer.Sutured.annuli_restrictPart`
* `FarFloer.Sutured.isProduct_of_components`
-/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- The annuli of an open and closed part are the trace of the annuli. -/
theorem annuli_restrictPart {U : Opens M} [CompactSpace U] (hU : IsClosed (U : Set M)) :
    (restrictPart γ U hU).annuli = Subtype.val ⁻¹' γ.annuli := by
  ext ⟨x, hx⟩
  simp only [Sutured.SuturedManifold.annuli, mem_iUnion, mem_image, mem_preimage]
  constructor
  · rintro ⟨k, p, hp, hpx⟩
    exact ⟨_, p, hp, congrArg Subtype.val hpx⟩
  · rintro ⟨i, p, hp, rfl⟩
    obtain ⟨k, rfl⟩ := exists_partIndex_eq γ hU (show γ.collar i p ∈ U from hx)
    exact ⟨k, p, hp, rfl⟩

/-- **Products of components.** A sutured manifold without tori all whose components are products
is a product. -/
theorem isProduct_of_components (hT : γ.tori = ∅)
    (H : ∀ (x : M) (U : Opens M) [CompactSpace U] (hU : IsClosed (U : Set M)),
      (U : Set M) = connectedComponent x → (restrictPart γ U hU).IsProduct) :
    γ.IsProduct := by
  classical
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  let U : ConnectedComponents M → Opens M := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hU : ∀ c, IsClosed (U c : Set M) := fun c =>
    IsClosed.preimage ConnectedComponents.continuous_coe (isClosed_discrete {c})
  have : ∀ c, CompactSpace (U c) := fun c => isCompact_iff_compactSpace.1 (hU c).isCompact
  have hprod : ∀ c, (restrictPart γ (U c) (hU c)).IsProduct := fun c => by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
    exact H x (U c) (hU c) (hx ▸ connectedComponents_preimage_singleton)
  choose hreach f hf using fun c => (hprod c).2
  let S := Σ c, ↥(restrictPart γ (U c) (hU c)).rPlus × Icc (-1 : ℝ) 1
  have : ∀ c, CompactSpace ↥(restrictPart γ (U c) (hU c)).rPlus := fun c =>
    isCompact_iff_compactSpace.1 (restrictPart γ (U c) (hU c)).isClosed_rPlus.isCompact
  let φ : S → ↥γ.rPlus × Icc (-1 : ℝ) 1 := fun σ => (⟨σ.2.1.1.1, σ.2.1.2⟩, σ.2.2)
  let ψ : S → M := fun σ => (f σ.1 σ.2 : U σ.1)
  have hφc : Continuous φ := continuous_sigma fun c => by
    refine Continuous.prodMk ?_ continuous_snd
    exact Continuous.subtype_mk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst)) _
  have hψc : Continuous ψ := continuous_sigma fun c => continuous_subtype_val.comp (f c).continuous
  have hφ : Bijective φ := by
    refine ⟨?_, fun q => ⟨⟨ConnectedComponents.mk q.1.1,
      ⟨⟨q.1.1, rfl⟩, q.1.2⟩, q.2⟩, rfl⟩⟩
    rintro ⟨c, ⟨⟨x, hx⟩, hxp⟩, t⟩ ⟨d, ⟨⟨y, hy⟩, hyp⟩, u⟩ he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    obtain rfl : x = y := congrArg Subtype.val h1
    obtain rfl : t = u := h2
    obtain rfl : c = d := (hx : ConnectedComponents.mk x = c).symm.trans hy
    rfl
  have hψ : Bijective ψ := by
    refine ⟨?_, fun y => ⟨⟨_, (f (ConnectedComponents.mk y)).symm ⟨y, rfl⟩⟩,
      congrArg Subtype.val ((f _).apply_symm_apply _)⟩⟩
    rintro ⟨c, p⟩ ⟨d, q⟩ he
    obtain rfl : c = d :=
      ((f c p).2 : ConnectedComponents.mk (f c p : M) = c).symm.trans
        ((congrArg ConnectedComponents.mk he).trans (f d q).2)
    exact congrArg (Sigma.mk c) ((f c).injective (Subtype.ext he))
  let F : S ≃ₜ ↥γ.rPlus × Icc (-1 : ℝ) 1 :=
    (show Continuous (Equiv.ofBijective φ hφ) from hφc).homeoOfEquivCompactToT2
  let G : S ≃ₜ M := (show Continuous (Equiv.ofBijective ψ hψ) from hψc).homeoOfEquivCompactToT2
  have hFG : ∀ σ, F.symm.trans G (φ σ) = ψ σ := fun σ =>
    congrArg G (F.symm_apply_apply σ)
  refine ⟨hT, fun x hx => ?_, F.symm.trans G, fun x => ?_, ?_, ?_⟩
  · have hxU : x ∈ U (ConnectedComponents.mk x) := rfl
    obtain ⟨z, hz, hza⟩ := hreach (ConnectedComponents.mk x) ⟨x, hxU⟩ hx
    refine ⟨(z : M), ?_, (annuli_restrictPart (hU _)).le hza⟩
    have hmem : (⟨x, hxU⟩ : U (ConnectedComponents.mk x)) ∈
        (restrictPart γ (U (ConnectedComponents.mk x)) (hU _)).rPlus := hx
    exact ((isPreconnected_connectedComponentIn (x := (⟨x, hxU⟩ : U (ConnectedComponents.mk x)))
      (F := (restrictPart γ (U (ConnectedComponents.mk x)) (hU _)).rPlus)).image Subtype.val
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem Subtype.val (mem_connectedComponentIn hmem))
      ((image_mono (connectedComponentIn_subset _ _)).trans (image_preimage_subset _ _))
      (mem_image_of_mem Subtype.val hz)
  · obtain ⟨σ, hσ⟩ := hφ.2 (x, ⟨1, by norm_num⟩)
    rw [← hσ, hFG]
    obtain ⟨c, p, t⟩ := σ
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hσ
    obtain rfl : t = ⟨1, by norm_num⟩ := h2
    exact (congrArg Subtype.val ((hf c).1 p)).trans (congrArg Subtype.val h1)
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨⟨c, p⟩, rfl⟩ := hφ.2 q
      rw [hFG]
      exact (hf c).2.1.le ⟨p, hq, rfl⟩
    · intro hy
      obtain ⟨p, hp, hpy⟩ := (hf (ConnectedComponents.mk y)).2.1.ge
        (show (⟨y, rfl⟩ : U (ConnectedComponents.mk y)) ∈ Subtype.val ⁻¹' γ.rMinus from hy)
      exact ⟨φ ⟨_, p⟩, hp, (hFG _).trans (congrArg Subtype.val hpy)⟩
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨⟨c, p⟩, rfl⟩ := hφ.2 q
      rw [hFG]
      exact (annuli_restrictPart (hU c)).le
        ((hf c).2.2.le ⟨p, (annuli_restrictPart (hU c)).ge hq, rfl⟩)
    · intro hy
      obtain ⟨p, hp, hpy⟩ := (hf (ConnectedComponents.mk y)).2.2.ge ((annuli_restrictPart (hU _)).ge
        (show (⟨y, rfl⟩ : U (ConnectedComponents.mk y)) ∈ Subtype.val ⁻¹' γ.annuli from hy))
      exact ⟨φ ⟨_, p⟩, (annuli_restrictPart (hU _)).le hp, (hFG _).trans (congrArg Subtype.val hpy)⟩

end FarFloer.Sutured

end
