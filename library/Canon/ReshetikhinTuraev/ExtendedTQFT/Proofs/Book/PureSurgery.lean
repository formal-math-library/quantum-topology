/-
Every closed connected oriented 3-manifold as surgery on a framed pure braid.
-/
import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.LMO.SurgeryExistence
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Alexander
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PureBraid

/-!
# Surgery on the closures of framed pure braids

Every closed connected oriented 3-manifold is the result of surgery on a framed link in the
3-sphere that is the closure of a pure braid.  The framings are any integers, one for each strand:
the blackboard framings of a pure braid are all zero.

## Main results

* `PureSurgery.exists_pure_presented`: every closed connected oriented 3-manifold is presented by
  a framed pure braid on at least one strand.
* `PureSurgery.exists_isSurgery_of_mem_presented`: for each word of the pure braid the manifold is
  the result of surgery on the closure of the word.
-/

open Braid
open Canon.BraidGroup (ofWord toPerm)
open Export.ClosureSurgery (presented)
open scoped Manifold ContDiff

namespace FurtherProofs.PureSurgery

variable (X : BordismB.ClosedOrientedManifold 3) [ConnectedSpace X.carrier]

/-- **Every closed connected oriented 3-manifold is presented by a framed pure braid.** -/
theorem exists_pure_presented :
    ∃ (n : ℕ) (γ : Canon.BraidGroup (n + 1)) (ψ : Fin (n + 1) → ℤ),
      toPerm γ = 1 ∧ X.toOther ∈ presented γ ψ := by
  have : ConnectedSpace X.toOther.carrier := ‹ConnectedSpace X.carrier›
  obtain ⟨N, hN, g, -, -, hg, -⟩ := Canon.exists_isSurgeryEquivalent_orientedSphereThree X.toOther
  obtain ⟨F, hF⟩ := hN.exists_isSurgeryPresentation
  obtain ⟨n, β, f, hf⟩ := Canon.BraidGroup.exists_isLabelledClosure F
  have hFX : X.toOther.IsPresentedBy F := ⟨N, hF, Canon.AreOrientedHomeomorphic.symm ⟨g, hg⟩⟩
  exact exists_pure (β := β) (φ := fun p => F.framingNumber (f p))
    ⟨F.toLink, F.framing, F.isFraming, F.framing, F.isFraming, f, hf, fun _ => rfl, hFX⟩

variable {X}

/-- **A manifold presented by a framed pure braid is the result of surgery on the closure of each
word of the braid.** -/
theorem exists_isSurgery_of_mem_presented {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : strandPerm w = 1) {ψ : Fin n → ℤ} (h : X.toOther ∈ presented (ofWord w) ψ) :
    ∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      IsClosedBraidFrom w id L₀ ∧ Kirby.IsSurgery ⟨L₀.toSphere, ψ⟩ X.carrier X.orientation := by
  have hone : ∀ {a b : Fin n}, (strandPerm w).SameCycle a b → a = b := fun {a b} hab => by
    rw [hw] at hab
    obtain ⟨i, hi⟩ := hab
    rwa [one_zpow, Equiv.Perm.one_apply] at hi
  have hf : ∀ k : Fin n, ∃! c : Fin n, (strandPerm w).SameCycle (id c) k := fun k =>
    ⟨k, Equiv.Perm.SameCycle.refl _ _, fun c hc => hone hc⟩
  have hB := ClosedBraid.isClosedBraidFrom_closedBraid w id hf
  set L₀ := ClosedBraid.closedBraid w id hf
  obtain ⟨v, hv, g, hg, hl, -⟩ := hB.exists_isLabelledClosure
  obtain ⟨v', hv', hn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply L₀.toPeriodOne ψ
  obtain ⟨N, hN, hNX⟩ := Export.ClosureSurgery.isPresentedBy_of_mem (v := v') (hv := hv') h hl
    fun p => (hn (g p)).trans (congrArg ψ (hone (hg p)))
  obtain ⟨N', hN', hS⟩ := Kirby.exists_isSurgeryPresentation_and_isSurgery
    (L := Knot.IntFramedLink.mk L₀ ψ) (F := ⟨L₀.toPeriodOne, v', hv'⟩) (e := Equiv.refl (Fin n))
    (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm fun c => (hn c).symm
  have : ConnectedSpace X.toOther.carrier := ‹ConnectedSpace X.carrier›
  obtain ⟨φ, hφ⟩ := ((hN'.areOrientedHomeomorphic hN).trans hNX).exists_diffeomorph
  exact ⟨L₀, hB, hS.of_diffeomorphic
    ⟨φ, (Manifold.Orientation.preserves_ofOther_iff _ _ φ).2 hφ⟩⟩

end FurtherProofs.PureSurgery
