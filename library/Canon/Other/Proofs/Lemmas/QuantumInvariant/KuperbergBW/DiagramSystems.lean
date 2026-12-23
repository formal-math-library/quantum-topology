import Canon.Other.Proofs.Lemmas.Manifold.Surface.Type
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Diagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.ReadOff
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SurfaceType

/-!
# The cut systems of a diagram with one base point

With one base point the circles of either family do not disconnect the Heegaard surface, and as
many as the genus cannot be extended. So the circles are two transverse maximal cut systems, and a
Kuperberg invariant is their contraction, divided by the power of the dimension.

## Main results

* `IsCutSystem.maximal_of_isSurfaceOfType`: `g` curves of a surface of genus `g` are maximal;
* `IsKuperbergInvariant.exists_systems`: the systems and the contraction of an invariant.
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff

namespace Canon

open Floer.Heegaard Kuperberg

universe u v

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A cut system of as many curves as the genus cannot be extended. -/
theorem IsCutSystem.maximal_of_isSurfaceOfType {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {g : ℕ} {x : Fin g → SimpleClosedCurve (𝓡 2) S.carrier}
    (hx : IsCutSystem x) (hg : IsSurfaceOfType g 0 S.carrier)
    (γ : SimpleClosedCurve (𝓡 2) S.carrier) (hγ : ∀ i, Disjoint (x i).range γ.range) :
    ¬IsPreconnected ((⋃ i, (x i).range)ᶜ \ γ.range) :=
  hx.not_isPreconnected_compl_sdiff
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph
      (StandardSurface.exists_diffeomorph_of_isSurfaceOfType S hg).choose.toHomeomorph.symm) γ hγ

namespace Floer.Heegaard.PointedHeegaardDiagram

/-- The surface of a diagram as a closed oriented surface. -/
@[reducible]
def toClosedSurface (Hd : PointedHeegaardDiagram) : ClosedOrientedManifold 2 where
  carrier := Hd.surface
  orientation := Hd.orientation

instance (Hd : PointedHeegaardDiagram) : ConnectedSpace Hd.toClosedSurface.carrier :=
  Hd.isSurfaceOfGenus.connectedSpace

variable {Hd : PointedHeegaardDiagram} (h1 : Hd.numBasepoints = 1) {g : ℕ}
  (hg : Hd.genus + Hd.numBasepoints - 1 = g)
  {f : Fin (Hd.genus + Hd.numBasepoints - 1) → Circle → Hd.surface}
  (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (f i))

include h1 in
/-- Circles round which a single base point sees the whole complement are a maximal cut
system. -/
theorem exists_cutVertex {w : Hd.surface}
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hw : w ∈ (⋃ i, range (f i))ᶜ)
    (hc : ∀ z ∈ (⋃ i, range (f i))ᶜ, w ∈ connectedComponentIn (⋃ i, range (f i))ᶜ z) :
    ∃ x : CutVertex g Hd.toClosedSurface.carrier,
      ∀ i, x.curve i = SimpleClosedCurve.ofCircle (f (Fin.cast hg.symm i)) (hf _) := by
  have hU : (⋃ i : Fin g,
      (SimpleClosedCurve.ofCircle (f (Fin.cast hg.symm i)) (hf _)).range) = ⋃ i, range (f i) := by
    subst hg
    simp
  have hconn : IsConnected (⋃ i, range (f i))ᶜ := by
    refine ⟨⟨w, hw⟩, isPreconnected_of_forall w fun z hz => ?_⟩
    exact ⟨connectedComponentIn (⋃ i, range (f i))ᶜ z, connectedComponentIn_subset _ _, hc z hz,
      mem_connectedComponentIn hz, isPreconnected_connectedComponentIn⟩
  have hcut : IsCutSystem fun i : Fin g =>
      (SimpleClosedCurve.ofCircle (f (Fin.cast hg.symm i)) (hf _) :
        SimpleClosedCurve (𝓡 2) Hd.toClosedSurface.carrier) := by
    refine ⟨fun i j hij => ?_, by rw [hU]; exact hconn⟩
    simpa using hd fun h => hij (Fin.cast_injective _ h)
  have htype : IsSurfaceOfType g 0 Hd.toClosedSurface.carrier := by
    have : Hd.genus = g := by omega
    exact this ▸ Hd.isSurfaceOfGenus
  exact ⟨⟨_, hcut, hcut.maximal_of_isSurfaceOfType htype⟩, fun _ => rfl⟩

end Floer.Heegaard.PointedHeegaardDiagram

/-- An invariant is the contraction of the two transverse maximal cut systems of an oriented
diagram with one base point, divided by the power of the dimension. -/
theorem IsKuperbergInvariant.exists_systems {k : Type u} [Field k] {H : Type v} [Ring H]
    [HopfAlgebra k H] [Module.Finite k H] [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]
    {M : ClosedOrientedManifold 3} {x : k} (h : IsKuperbergInvariant k H M x) :
    ∃ (Hd : PointedHeegaardDiagram) (ι : Hd.surface → M.carrier) (U V : Set M.carrier) (g : ℕ)
      (a b : CutVertex g Hd.toClosedSurface.carrier) (z : k),
      Hd.IsOrientedEmbedding M ι U V ∧ Hd.genus = g ∧
        (∀ i j, (a.curve i).IsTransverse (b.curve j)) ∧
        BoundsDiscSystem U (U ∩ V) (fun i => ι '' (a.curve i).range) ∧
        BoundsDiscSystem V (U ∩ V) (fun i => ι '' (b.curve i).range) ∧
        (codeValue k H).IsCurveValue Hd.toClosedSurface.orientation a.curve b.curve z ∧
        x = ((finrank k H : k) ^ g)⁻¹ * z := by
  obtain ⟨Hd, ⟨ι, U, V, hι⟩, h1, n, upper, lower, s,
    ⟨point, B, A, θ, φ, hro⟩, hx⟩ := h
  obtain ⟨hB, hA, -⟩ := id hro
  have hAU : (⋃ i, range (A i)) = Hd.curves.alphaUnion := iUnion_congr fun i => (hA i).2
  have hBU : (⋃ i, range (B i)) = Hd.curves.betaUnion := iUnion_congr fun i => (hB i).2
  have hw := Hd.base_mem_complement ⟨0, by omega⟩
  have hsub : ∀ i, i = (⟨0, by omega⟩ : Fin Hd.numBasepoints) := fun i => Fin.ext (by omega)
  obtain ⟨a, ha⟩ := PointedHeegaardDiagram.exists_cutVertex h1 rfl (fun i => (hA i).1)
    (w := Hd.curves.base ⟨0, by omega⟩)
    (fun i j hij => by
      show Disjoint (range (A i)) (range (A j))
      rw [(hA i).2, (hA j).2]; exact Hd.alpha_disjoint hij)
    (by rw [hAU]; exact fun h => hw (Or.inl h))
    (fun z hz => by
      rw [hAU] at hz ⊢
      obtain ⟨i, hi, -⟩ := Hd.existsUnique_base_alpha z hz
      rwa [← hsub i])
  obtain ⟨b, hb⟩ := PointedHeegaardDiagram.exists_cutVertex h1 rfl (fun i => (hB i).1)
    (w := Hd.curves.base ⟨0, by omega⟩)
    (fun i j hij => by
      show Disjoint (range (B i)) (range (B j))
      rw [(hB i).2, (hB j).2]; exact Hd.beta_disjoint hij)
    (by rw [hBU]; exact fun h => hw (Or.inr h))
    (fun z hz => by
      rw [hBU] at hz ⊢
      obtain ⟨i, hi, -⟩ := Hd.existsUnique_base_beta z hz
      rwa [← hsub i])
  simp only [Fin.cast_eq_self] at ha hb
  have har : ∀ i, (a.curve i).range = Hd.curves.alpha i := fun i => by
    rw [ha, SimpleClosedCurve.range_ofCircle, (hA i).2]
  have hbr : ∀ i, (b.curve i).range = Hd.curves.beta i := fun i => by
    rw [hb, SimpleClosedCurve.range_ofCircle, (hB i).2]
  refine ⟨Hd, ι, U, V, _, a, b, circleContraction k H (Module.finBasis k H) upper lower s, hι,
    by omega, fun i j => isTransverse_of_crossingChart Hd.isTransverse _ _
      (har i ▸ subset_iUnion _ i) (hbr j ▸ subset_iUnion _ j),
    by simpa only [har] using hι.2.2.2.1, by simpa only [hbr] using hι.2.2.2.2.1,
    ⟨n, upper, lower, s, fun p => φ p / (2 * Real.pi), fun p => θ p / (2 * Real.pi), ?_, rfl⟩,
    ?_⟩
  · rw [show a.curve = _ from funext ha, show b.curve = _ from funext hb]
    exact hro.isCrossingCode
  · rw [← hx, kuperbergValue_eq_circleContraction]

end Canon

end
