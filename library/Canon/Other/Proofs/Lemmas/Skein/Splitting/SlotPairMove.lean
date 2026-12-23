import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlideIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPair

/-!
# Moving the curves in one slot of a pair

When the curves in one slot are replaced along a linear family of configurations, the filling
moves by an isotopy and the value stays.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff TensorProduct

namespace Canon.Skein.Splitting

open Bigon (StripCurve)

variable {κ : Type*} [DecidableEq κ] {M : κ → Type*} [∀ k, TopologicalSpace (M k)]
  [∀ k, ChartedSpace (EuclideanHalfSpace 2) (M k)] [∀ k, IsManifold (𝓡∂ 2) ∞ (M k)]
  [∀ k, T2Space (M k)] {o : ∀ k, ManifoldOrientation (𝓡∂ 2) (M k)} {D : SlotPair o}
  {R : Type*} [CommRing R] {u : Rˣ} {P : Bool → Part} {T : ∀ k, StatedTangle (M k)} {s : Bool}
  {n m : ℕ} {loop loop' : Fin n → StripCurve} {arc arc' : Fin m → StripCurve}
  {ν μ : Fin m → ℤˣ}

namespace SlotPair

/-- Moving the curves in one slot leaves the value. -/
theorem IsFilled.exists_move (hT : D.IsFilled P T) (hs : P s = Part.of loop arc ν μ)
    (hm : IsMove loop arc loop' arc')
    (hmix : ∀ p ∈ Ioo (0 : ℝ) 1, IsSlotPart (fun i => StripCurve.mix p (loop i) (loop' i))
      fun i => StripCurve.mix p (arc i) (arc' i)) :
    (∃ T', D.IsFilled (Function.update P s (Part.of loop' arc' ν μ)) T') ∧
      (D.value u P : ⨂[R] k, StatedSkeinAlgebra (o k) u) =
        D.value u (Function.update P s (Part.of loop' arc' ν μ)) := by
  obtain ⟨T', hT', hi⟩ := (hT.outlet hs).exists_isotopic hm hmix
  refine ⟨⟨_, hT.update hT'⟩, ?_⟩
  have h := value_smul (a := (1 : R)) (u := u) hT hT'
    ((StatedSkeinAlgebra.mk_congr hi).trans (one_smul R _).symm)
  rwa [one_smul] at h

end SlotPair

end Canon.Skein.Splitting

end
