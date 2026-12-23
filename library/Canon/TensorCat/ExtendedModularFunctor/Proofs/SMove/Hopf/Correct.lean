/-
A homeomorphism of a bordism which corrects an identification at an end.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Model.DiscDiffeomorph
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Absorb

/-!
# Correcting a representative at an end

A diffeomorphism representing a homeomorphism of surfaces differs from it by a homeomorphism of
the surface which is isotopic to the identity relative to a neighbourhood of the marked points.
It extends from an end of a manifold to a homeomorphism which moves nothing near a closed set
meeting the end only in marked points.

## Main results

* `BordismPresentation.ModularFunctor.exists_homeomorph_correct`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Manifold Set Filter
open scoped unitInterval

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- **The correction of a representative.** -/
theorem exists_homeomorph_correct {T T' : ParametrizedSurface} {e : T.index ≃ T'.index}
    {Y : SmoothModel T} {Y' : SmoothModel T'} {h : DiscHomeo e}
    {d : Y.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y'.surface.carrier} (hd : Y.Represents Y' h d)
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {c : EuclideanHalfSpace 1 × Y.surface.carrier → X} (hc : Topology.IsOpenEmbedding c)
    {K : Set X} (hK : IsClosed K) (hKc : ∀ y, c (halfLineMk 0, y) ∈ K → ∃ i, y = Y.disc i 0) :
    ∃ φ : X ≃ₜ X, (∀ y, φ (c (halfLineMk 0, y)) =
        c (halfLineMk 0, Y.homeo (h.1.symm (Y'.homeo.symm (d y))))) ∧
      ∀ k ∈ K, φ =ᶠ[𝓝 k] id := by
  obtain ⟨H₀, hb, h0, h1, hfix⟩ := hd
  let H : C(I × Y.surface.carrier, Y.surface.carrier) :=
    ⟨fun p => Y.homeo (h.1.symm (Y'.homeo.symm (H₀ (unitInterval.symm p.1, p.2)))),
      Y.homeo.continuous.comp (h.1.symm.continuous.comp (Y'.homeo.symm.continuous.comp
        (H₀.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          continuous_snd))))⟩
  have hH1 : ∀ y, H (1, y) = y := fun y => by
    show Y.homeo (h.1.symm (Y'.homeo.symm (H₀ (unitInterval.symm 1, y)))) = y
    rw [unitInterval.symm_one, h0, Y'.homeo.symm_apply_apply, h.1.symm_apply_apply,
      Y.homeo.apply_symm_apply]
  choose W hW hWo hWi using fun i => (_root_.eventually_nhds_iff.1 (hfix i))
  obtain ⟨φ, ⟨ε, hε, hφ⟩, hφK⟩ := exists_homeomorph_eq_collar hc hc (Homeomorph.refl X) H
    (fun s => Y.homeo.bijective.comp (h.1.symm.bijective.comp
      (Y'.homeo.symm.bijective.comp (hb (unitInterval.symm s)))))
    (fun y => by rw [Homeomorph.refl_apply, hH1]; rfl) hK
    (U := ⋃ i, W i) (isOpen_iUnion hWo)
    (fun y hy => by
      obtain ⟨i, rfl⟩ := hKc y hy
      exact mem_iUnion.2 ⟨i, hWi i⟩)
    (fun s y hy => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      show Y.homeo (h.1.symm (Y'.homeo.symm (H₀ (unitInterval.symm s, y)))) =
        Y.homeo (h.1.symm (Y'.homeo.symm (H₀ (unitInterval.symm 1, y))))
      rw [hW i y hi (unitInterval.symm s), hW i y hi (unitInterval.symm 1)])
    one_pos (fun p _ _ => by rw [Homeomorph.refl_apply, hH1]; rfl)
  refine ⟨φ, fun y => ?_, fun k hk => (hφK k hk)⟩
  refine (hφ (halfLineMk 0, y) (by rwa [halfLineCoord_mk_of_nonneg le_rfl])).trans ?_
  show c (halfLineMk 0, Y.homeo (h.1.symm (Y'.homeo.symm (H₀ (unitInterval.symm 0, y))))) = _
  rw [unitInterval.symm_zero, h1]

end BordismPresentation.ModularFunctor

end
