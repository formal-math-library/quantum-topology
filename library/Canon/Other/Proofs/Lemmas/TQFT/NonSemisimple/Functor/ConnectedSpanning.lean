import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Spanning
import Canon.Other.Proofs.Manifold.SingularHomology
import Canon.Other.Proofs.TQFT.NonSemisimple.GradingSphere

/-!
# Spanning a connected surface by grading spheres

The states of a connected surface are spanned from those of one surface with a point whose colour
has no integral degree, then, compressing as long as the surface is not simply connected, from
surfaces that are, and then from grading spheres.

The three steps, and existence, uniqueness and associativity of composites and existence and
uniqueness of the values, are hypotheses here.

## Main results

* `Canon.IsStatePairing.exists_isSpanningFamily_gradingSphere`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedSurface

/-- A connected surface with a point whose colour has no integral degree. -/
structure IsNonIntegralConnected (S : DecoratedSurface r) : Prop where
  numComponents_eq : S.numComponents = 1
  exists_point : ∃ j, ∀ d, UnrolledWeightModule.weightDegree d (S.colour j) →
    ∀ n : ℤ, d ≠ QuotientAddGroup.mk (n : ℂ)

end DecoratedSurface

namespace IsStatePairing

variable {P : StatePairing r} (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hfinger : ∀ S : DecoratedSurface r, S.numComponents = 1 → ∃ (T : DecoratedSurface r)
    (G : DecoratedCobordism T S), T.IsNonIntegralConnected ∧
      IsSpanningStateFamily P fun _ : Unit ↦ G)
  (hcompress : ∀ T : DecoratedSurface r, T.IsNonIntegralConnected →
    ¬ SimplyConnectedSpace T.surface.carrier →
      ∃ (ι : Type) (_ : Fintype ι) (R : ι → DecoratedSurface r)
        (G : ∀ j, DecoratedCobordism (R j) T), IsSpanningStateFamily P G ∧
          ∀ j, (R j).IsNonIntegralConnected ∧
            finrank ℝ (RealFirstCohomology (R j).surface.carrier) <
              finrank ℝ (RealFirstCohomology T.surface.carrier))
  (hsphere : ∀ T : DecoratedSurface r, T.IsNonIntegralConnected →
    SimplyConnectedSpace T.surface.carrier →
      ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ)
        (G : ∀ j, DecoratedCobordism (gradingSphere r (n j)) T), IsSpanningStateFamily P G)

include hP hZ hC hU hA hcompress hsphere in
/-- A connected surface with a point of no integral degree is spanned by grading spheres. -/
theorem exists_isSpanningFamily_of_isNonIntegralConnected (T : DecoratedSurface r)
    (hT : T.IsNonIntegralConnected) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ)
      (G : ∀ j, DecoratedCobordism (gradingSphere r (n j)) T), IsSpanningStateFamily P G := by
  induction h : finrank ℝ (RealFirstCohomology T.surface.carrier) using Nat.strong_induction_on
    generalizing T with
  | _ m ih =>
    by_cases hs : SimplyConnectedSpace T.surface.carrier
    · exact hsphere T hT hs
    obtain ⟨ι, _, R, G, hG, hR⟩ := hcompress T hT hs
    choose κ hκ n H hH using fun j ↦ ih _ (h ▸ (hR j).2) (R j) (hR j).1 rfl
    choose K hK using fun k : Σ j, κ j ↦ hC (H k.1 k.2) (G k.1)
    refine ⟨Σ j, κ j, inferInstance, fun k ↦ n k.1 k.2, K,
      hG.comp hP hZ hC hU hA (p := Sigma.fst) (H := fun k : Σ j, κ j ↦ H k.1 k.2)
        (fun j ↦ ?_) hK⟩
    intro B
    rw [eq_top_iff, ← hH j B]
    refine Submodule.span_mono ?_
    rintro x ⟨i, W, X, hx⟩
    exact ⟨⟨⟨j, i⟩, rfl⟩, W, X, hx⟩

include hP hZ hC hU hA hfinger hcompress hsphere in
/-- Every connected surface is spanned by finitely many cobordisms out of grading spheres. -/
theorem exists_isSpanningFamily_gradingSphere (S : DecoratedSurface r)
    (hS : S.numComponents = 1) :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ)
      (G : ∀ j, DecoratedCobordism (gradingSphere r (n j)) S), IsSpanningStateFamily P G := by
  obtain ⟨T, C, hT, hC'⟩ := hfinger S hS
  obtain ⟨ι, hι, n, G, hG⟩ := exists_isSpanningFamily_of_isNonIntegralConnected hP hZ hC hU hA
    hcompress hsphere T hT
  choose K hK using fun j ↦ hC (G j) C
  exact ⟨ι, hι, n, K, hC'.comp hP hZ hC hU hA (p := fun _ : ι ↦ ()) (H := G)
    (fun _ ↦ hG.reindex (e := fun k : {_k : ι // () = ()} ↦ k.1) fun j ↦ ⟨⟨j, rfl⟩, rfl⟩) hK⟩

end IsStatePairing

end Canon

end
