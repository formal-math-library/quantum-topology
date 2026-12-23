import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ClosedLinks
import Canon.Other.Proofs.Lemmas.Skein.StatedClosed.Equiv
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.LoopSplit

/-!
# Removing a loop from a diagram on a marked surface

Stacking is the product of the skein algebra of a marked surface. So a loop of an embedded diagram
whose link is a scalar in the skein algebra of the surface can be removed up to that scalar.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Canon.Skein

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R] {A : Rˣ}

/-- Stacking two links gives a link. -/
lemma IsLink.stack {γ β : StatedTangle S.punctured} (hγ : S.IsLink γ) (hβ : S.IsLink β) :
    S.IsLink (γ.stack β) := by
  refine ⟨fun p => ?_, fun p => ?_⟩ <;> obtain ⟨q, c⟩ := p <;>
    induction q using Fin.addCases with
    | left q =>
      simp only [Tangle.endPoint, Fin.append_left]
      first
        | exact hγ.1 (q, c)
        | exact hγ.2 (q, c)
    | right q =>
      simp only [Tangle.endPoint, Fin.append_right]
      first
        | exact hβ.1 (q, c)
        | exact hβ.2 (q, c)

namespace MarkedSkeinAlgebra

/-- A product is a stack with the second factor on top. -/
lemma mk_mul_mk {γ β : StatedTangle S.punctured} (hγ : S.IsLink γ) (hβ : S.IsLink β) :
    mk R A β hβ * mk R A γ hγ = mk R A (γ.stack β) (hγ.stack hβ) := by
  simp only [mk, linkVector]
  refine (map_mul (RingQuot.mkAlgHom R _) _ _).symm.trans (congrArg _ ?_)
  rw [MonoidAlgebra.single_mul_single, mul_one]
  exact congrArg (fun x => MonoidAlgebra.single x (1 : R))
    (congrArg MulOpposite.op (Subtype.ext (TangleClass.mk_mul_mk γ β)))

end MarkedSkeinAlgebra

/-- A loop of an embedded diagram whose link is the scalar `c` in the skein algebra of the surface
is removed at the cost of the factor `c`. -/
theorem exists_loopRemoval {α : StatedTangle S.punctured} (hα : S.IsLink α)
    (hd : α.toTangle.IsEmbeddedDiagram) (i : Fin α.numLoops) (c : R)
    (hc : ∀ (γ : StatedTangle S.punctured) (k : Fin γ.numLoops), γ.numArcs = 0 →
      γ.numLoops = 1 → γ.toTangle.IsEmbeddedDiagram → γ.loop k = α.loop i →
        SkeinAlgebra.mk S.puncturedOrientation R A γ.toTangle.loopsLink = c • 1) :
    ∃ (β : StatedTangle S.punctured) (hβ : S.IsLink β), β.toTangle.IsEmbeddedDiagram ∧
      β.numLoops < α.numLoops ∧ β.statedEnds = α.statedEnds ∧ β.image ⊆ α.image ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj ∈ β.image) ∧
        MarkedSkeinAlgebra.mk R A α hα = c • MarkedSkeinAlgebra.mk R A β hβ := by
  obtain ⟨γ, β, k, hγ0, hγ1, hγd, hk, hβd, hlt, hends, hsub, harcs, hiso⟩ := exists_loopSplit hd i
  obtain ⟨θ, hθ⟩ := exists_algHom_skeinAlgebra (S := S) R A
  have hβ : S.IsLink β := hα.of_statedEnds_eq hends
  have hγ : S.IsLink γ := isLink_of_numArcs_eq_zero hγ0
  have h := hθ _ γ (Tangle.isClosedLinkOf_loopsLink hγ0)
  rw [hc γ k hγ0 hγ1 hγd hk, map_smul, map_one] at h
  have hval : MarkedSkeinAlgebra.mk R A γ hγ = c • 1 := (congrArg MulOpposite.unop h).symm
  refine ⟨β, hβ, hβd, hlt, hends, hsub, harcs, ?_⟩
  rw [MarkedSkeinAlgebra.mk_eq_of_isIsotopic hα (hγ.stack hβ) hiso,
    ← MarkedSkeinAlgebra.mk_mul_mk hγ hβ, hval, mul_smul_comm, mul_one]

end Canon.MarkedSurface

end
