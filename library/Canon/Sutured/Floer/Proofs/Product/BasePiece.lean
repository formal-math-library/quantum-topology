/-
Taut pieces without stages and without two odd parts have their germs onto.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.KnotFloer.Proofs.Fibred.BallGerms
import Canon.KnotFloer.Proofs.Fibred.PairSheets
import Canon.KnotFloer.Proofs.Fibred.ProductStep
import Canon.KnotFloer.Proofs.Fibred.Skeleton
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.NoChain
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.SphereBase
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.TwoPartsTransfer
import Canon.Sutured.Floer.Proofs.Product.EmbeddedGerms

/-!
# The base of the induction for germs

A taut piece without stages in a closed oriented manifold embeds in the three-sphere.  There the
hierarchy makes the germs along both parts of the edge onto unless there are two odd parts, and
both pull back along the embedding.

## Main results

* `FarFloer.Sutured.isGermOnto_sphereThree`
* `FarFloer.Sutured.isGermOnto_of_noChain`
-/

noncomputable section

open Set Filter Topology
open Canon Canon.Sutured Canon.Chartwise FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FarFloer.Sutured

/-- A taut piece of the three-sphere with connected edge, a suture, nothing to fill and no two odd
parts has its germs onto. -/
theorem isGermOnto_sphereThree {o : Manifold.Orientation (𝓡 3) SphereThree} {P : Piece SphereThree}
    (ht : P.IsTaut) (hE : IsConnected P.edge) (hs : P.sutures.Nonempty) (hf : P.filled = ∅)
    (hno : ¬ HasTwoParts o P.height P.sign) : IsGermOnto P.height P.sign := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  exact (property_of_not_hasTwoParts (C := fun R => IsGermOnto R.height R.sign) ht hE hs hf
    (fun R φ ε hR ht hf _ hg hp _ hε H => isGermOnto_of_productSheet ht
      (hR.isConnected_edge hE) (hR.sutures_nonempty hs) hf hg hp hε fun R' h => (H R' h).2)
    (fun R φ ψ ε η hR ht hf hno hg hg' hr _ _ _ hnull hε hη H H' =>
      isGermOnto_of_pair ht (hR.isConnected_edge hE) (hR.sutures_nonempty hs) hf hno
        hg hg' hr hnull hε hη H fun R' h => (H' R' h).2)
    (fun R _ hR he hc => isGermOnto_of_ball R hR he hc) hno).2

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **The base.** A taut piece without stages and without two odd parts, into which discs retreat
from the closed manifold and with sutures on every component of its edge, has its germs onto. -/
theorem isGermOnto_of_noChain (o : Manifold.Orientation (𝓡 3) N) (P : Piece N) (hP : P.IsTaut)
    (hES : P.HasEdgeSutures) (hne : P.side ≠ univ) (hr : DiscsRetreat univ P.side)
    (hno : ∀ n, ¬ P.HasChain n) (h2 : ¬ HasTwoParts o P.height P.sign) :
    IsGermOnto P.height P.sign := by
  obtain ⟨hemb, hE⟩ := TautFlow.embedsInSphereThree_of_noChain o.toOther hP hne hr hno
  obtain ⟨z, hz⟩ := hE.nonempty
  obtain ⟨t, -, ht⟩ := hES z hz
  obtain ⟨o', Q, F, U, hU, hinj, hd, hPU, hside, hnear, hQt, hQE, hQs, hQf⟩ :=
    TautFlow.exists_piece_sphereThree o P hP hemb hE ⟨t, ht⟩
  exact IsGermOnto.of_embedding hU hinj (fun x hx => (hd x hx).1) hPU hside
    (fun x hx => hnear.self_of_nhdsSet x hx) (isGermOnto_sphereThree hQt hQE hQs hQf fun H =>
      h2 (TautFlow.hasTwoParts_of_embedding P.isCompactSide.contMDiff.continuous hU hinj
        (fun x hx => (hd x hx).1) (fun x hx => (hd x hx).2) hPU hside hnear H))

end FarFloer.Sutured

end
