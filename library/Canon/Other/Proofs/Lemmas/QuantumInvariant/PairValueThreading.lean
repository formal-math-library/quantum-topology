import Canon.Other.Proofs.Lemmas.QuantumInvariant.PairValueUniv
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge

/-!
# The pair invariant of a surgery link as a threaded bracket

With every component of a diagram marked, `⟨M, ∅⟩` is the bracket of the framed link in space
threaded by the Kirby colour of level `p`, times `η ^ (1 + n) κ ^ (-σ)`.

## Main results

* `Canon.LinkDiagram.RepresentsFramed.pairValue_univ_eq_threadEach`
-/

noncomputable section

open Finset Polynomial
open scoped Manifold

namespace Canon.LinkDiagram

open Skein.SpaceBracket

/-- The multi-bracket with every component marked is the bracket in space of the framed link
threaded by the Kirby colour. -/
theorem RepresentsFramed.bracketEval_pairBracket_univ {D : LinkDiagram} {F : SpatialFramedLink}
    (hD : D.RepresentsFramed F) (p : ℕ) (a : ℂˣ) :
    bracketEval a (D.pairBracket p Finset.univ) =
      spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a F.toFramedLink
        fun _ => Skein.levelKirbyColour a p) := by
  obtain ⟨κ, -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq a
  simp only [Skein.levelKirbyColour_eq_sum, Finset.sum_range]
  rw [SkeinModule.threadEach_sum (o := standardOrientation 3) (A := a) F.toFramedLink
    (fun _ (i : Fin ((p - 1) / 2)) => bracketEval a (unknotColourValue (bhmvColour p i)))
    fun _ (i : Fin ((p - 1) / 2)) => Chebyshev.S ℂ (bhmvColour p i : ℤ), map_sum, pairBracket,
    map_sum]
  let e : (Finset.univ : Finset D.Component) ≃ Fin F.numComponents :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).trans κ
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl (Fin ((p - 1) / 2)))) _ _ fun f => ?_
  rw [map_smul, map_mul, map_prod, smul_eq_mul, spaceBracket_threadEach]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv e _ _ fun x => by simp) ?_
  refine Eq.trans ?_ (hκ fun c => (bhmvColour p (f (e.symm c)) : ℤ))
  refine congrArg _ (congrArg D.coloredBracket (funext fun x => ?_))
  rw [dif_pos (Finset.mem_univ x)]
  simp [e]

/-- The invariant with every component marked as a threaded bracket. -/
theorem RepresentsFramed.pairValue_univ_eq_threadEach {D : LinkDiagram} {F : SpatialFramedLink}
    (hD : D.RepresentsFramed F) (p : ℕ) (a : ℂˣ) :
    D.pairValue p a Finset.univ = so3Eta p a ^ (1 + F.numComponents) *
      bhmvKappa p a ^ (-(IntegralForm.signature F.linkingMatrix)) *
        spaceBracket a (SkeinModule.threadEach (standardOrientation 3) a F.toFramedLink
          fun _ => Skein.levelKirbyColour a p) := by
  obtain ⟨h₁, h₂⟩ := hD.indices_eq_inertia
  rw [pairValue, subSignature_univ_eq, h₁, h₂, hD.bracketEval_pairBracket_univ p a,
    Finset.card_univ, UnorientedDiagram.card_component_eq_numComponents,
    hD.represents.numComponents_eq, IntegralForm.signature]

end Canon.LinkDiagram

end
