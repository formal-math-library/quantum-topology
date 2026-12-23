/-
Baer's theorem for punctured surfaces: homotopic homeomorphisms have one mapping class.
-/
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Extend
import Canon.Surface.NielsenThurstonTypes.Proofs.Baer.Fixed
import Canon.Surface.NielsenThurstonTypes.Proofs.SmallTypes.StageOrientation
import Canon.Surface.Punctured

/-!
# Homotopy and isotopy on punctured surfaces

On a closed surface less finitely many points, the sphere with at most two punctures excepted, a
homeomorphism which acts on the fundamental group as an inner automorphism is isotopic to the
identity.  So a homeomorphism homotopic to one of the group of orientation-preserving
homeomorphisms belongs to it and has the same mapping class.

Route: the homeomorphism is extended over the punctures, fixes them and preserves orientation
(`Surface.ClosedOriented.apply_eq_self_of_inner`,
`Surface.ClosedOriented.homeomorphPreserves_of_inner`), and the punctures are filled one at a time
(`Surface.isotopicThrough_one_of_finite_compl`).

## Main results

* `Surface.IsPuncturedSurface.isotopicThrough_one_of_induces`: an inner action gives an isotopy.
* `Surface.exists_mem_homeoGroup_mk_eq_of_homotopic`: homotopic homeomorphisms give one class.
-/

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
open Homeomorph (IsotopicThrough)

noncomputable section

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- A punctured surface is the standard closed surface of its genus less as many points. -/
theorem IsPuncturedSurface.exists_homeomorph_opens_ncard (hS : IsPuncturedSurface ι g n) :
    ∃ U : Opens (standard g), ((U : Set (standard g))ᶜ).Finite ∧
      ((U : Set (standard g))ᶜ).ncard = n ∧ Nonempty (S ≃ₜ U) := by
  obtain ⟨h⟩ := hS.1.nonempty_homeomorph_standard
  have hc : (range (h ∘ ι))ᶜ = h '' (range ι)ᶜ := by
    rw [range_comp, image_compl_eq h.bijective]
  refine ⟨⟨range (h ∘ ι), (h.isOpenEmbedding.comp hS.2.1).isOpen_range⟩, ?_, ?_,
    ⟨(h.isOpenEmbedding.comp hS.2.1).toHomeomorph⟩⟩
  · show ((range (h ∘ ι))ᶜ).Finite
    rw [hc]
    exact hS.2.2.1.image h
  · show ((range (h ∘ ι))ᶜ).ncard = n
    rw [hc, ncard_image_of_injective _ h.injective, hS.2.2.2]

/-- **Baer's theorem for punctured surfaces.** A homeomorphism of a punctured surface, the sphere
with at most two punctures excepted, which acts on the fundamental group as an inner
automorphism is isotopic to the identity. -/
theorem IsPuncturedSurface.isotopicThrough_one_of_induces (hS : IsPuncturedSurface ι g n)
    (hgn : g = 0 → 3 ≤ n) {η : S ≃ₜ S} {x : S}
    (hη : η.Induces (MonoidHom.id (FundamentalGroup S x)) 1) : IsotopicThrough ⊤ η 1 := by
  obtain ⟨U, hU, hUn, ⟨d⟩⟩ := hS.exists_homeomorph_opens_ncard
  let Sg : ClosedOriented (standard g) g :=
    ⟨standardOrientation g, isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  let fU : U ≃ₜ U := (d.symm.trans η).trans d
  have hd : ∀ a, fU (d a) = d (η a) := fun a => by simp [fU]
  obtain ⟨f, hf⟩ := exists_homeomorph_extension hU fU
  have hfU : ∀ a : U, (fU a : standard g) = f a := fun a => (hf a).symm
  have : PathConnectedSpace U := (Sg.isOfType.of_finite_compl U hU).pathConnectedSpace
  have hinner : ∀ a, fU.Induces (MonoidHom.id (FundamentalGroup U a)) 1 := fun a =>
    (hη.push_surjective (k := (d : C(S, U))) hd
      (FundamentalGroup.map_homeomorph_bijective d x).2).change_base
      (PathConnectedSpace.somePath _ _)
  have hgn' : g = 0 → 3 ≤ ((U : Set (standard g))ᶜ).ncard := hUn.symm ▸ hgn
  have h := isotopicThrough_one_of_finite_compl Sg
    (Sg.homeomorphPreserves_of_inner U hU hgn' fU hfU hinner) U hU
    (fun q hq => Sg.apply_eq_self_of_inner U hU hgn' fU hfU hinner hq) fU hfU hinner
  exact h.transfer d hd

/-- A homeomorphism of a punctured surface of negative Euler characteristic that is homotopic to
an orientation-preserving one preserves orientation and has its mapping class. -/
theorem exists_mem_homeoGroup_mk_eq_of_homotopic [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} (hS : IsPuncturedSurface ι g n)
    (hgn : 2 < 2 * g + n) {φ : homeoGroup o (∅ : Set S)} {ψ : S ≃ₜ S}
    (h : ContinuousMap.Homotopic (ψ : C(S, S)) (φ.1 : C(S, S))) :
    ∃ hψ : ψ ∈ homeoGroup o (∅ : Set S),
      (QuotientGroup.mk ⟨ψ, hψ⟩ : HomeoMod o (∅ : Set S)) = QuotientGroup.mk φ := by
  obtain ⟨U, hU, -, ⟨d⟩⟩ := hS.exists_homeomorph_opens_ncard
  have hT : IsOfType (standard g) g 0 0 :=
    isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))
  have := hT.t2Space
  have := (hT.of_finite_compl U hU).connectedSpace
  have : ConnectedSpace S := d.symm.surjective.connectedSpace d.symm.continuous
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  let η : S ≃ₜ S := ψ.trans φ.1.symm
  have hη : ContinuousMap.Homotopic (η : C(S, S)) (ContinuousMap.id S) := by
    have := (ContinuousMap.Homotopic.refl (φ.1.symm : C(S, S))).comp h
    rwa [show (φ.1.symm : C(S, S)).comp (φ.1 : C(S, S)) = ContinuousMap.id S from
      ContinuousMap.ext φ.1.symm_apply_apply] at this
  obtain ⟨K, hK0, hK1, hK⟩ := Homeomorph.isotopicThrough_iff.1
    (hS.isotopicThrough_one_of_induces (by omega) (x := x)
      (Homeomorph.induces_id_one_of_homotopic hη)).symm
  exact exists_mem_homeoGroup_of_isotopic φ (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => φ.1 (K p), by fun_prop⟩, fun y => by simp [hK0],
      fun y => by simp [hK1, η], fun t => (hK t).elim fun k hk =>
        ⟨k.trans φ.1, trivial, fun y => congrArg φ.1 (hk.2 y)⟩⟩)

end Surface
