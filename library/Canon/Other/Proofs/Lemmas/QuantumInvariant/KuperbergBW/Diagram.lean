import Canon.Other.Proofs.Lemmas.Floer.Heegaard.CutDiagram
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.OrientedCollar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CurveValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.Moves.CodeValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.ReadOff

/-!
# Diagrams from cut systems on a collared splitting surface

A closed surface with two transverse maximal cut systems, embedded as the zero level of a collar
between the sides of a Heegaard splitting in which they bound disc systems, is a diagram of the
oriented manifold. So the contraction of the two systems, divided by the power of the dimension,
is a Kuperberg invariant.

## Main results

* `CutVertex.exists_orientedDiagram`: the diagram, with one base point;
* `Kuperberg.isKuperbergInvariant_of_isCurveValue`: the number.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon

open Floer.Heegaard

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

variable {g : ℕ} {F : ClosedOrientedManifold 2} [ConnectedSpace F.carrier]
  {M : ClosedOrientedManifold 3}

/-- A surface with transverse maximal cut systems, bounding disc systems on the two sides of a
splitting with a collar from the first side to the second, is a diagram of the oriented manifold
with one base point and these circles. -/
theorem CutVertex.exists_orientedDiagram (a b : CutVertex g F.carrier)
    (hab : ∀ i j, (a.curve i).IsTransverse (b.curve j)) {C : F.carrier × ℝ → M.carrier}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hor : ∀ p, PreservesOrientation
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)).toLinearMap
      (prodOrientation (F.orientation.orient p) realOrientation)
      (M.orientation.orient (C (p, 0))))
    {U V : Set M.carrier} (hs : IsHeegaardSplitting g U V)
    (hr : (range fun p => C (p, 0)) = U ∩ V) (hneg : ∀ p, ∀ t < 0, C (p, t) ∈ U)
    (hpos : ∀ p, ∀ t > 0, C (p, t) ∈ V)
    (hU : BoundsDiscSystem U (U ∩ V) fun i => (fun p => C (p, 0)) '' (a.curve i).range)
    (hV : BoundsDiscSystem V (U ∩ V) fun i => (fun p => C (p, 0)) '' (b.curve i).range) :
    ∃ Hd : PointedHeegaardDiagram, Hd.IsOrientedDiagramFor M ∧ Hd.numBasepoints = 1 ∧
      ∀ {n : ℕ} {upper lower : Fin g → List (Fin n)} {s : Fin n → Bool} {tA tB : Fin n → ℝ},
        Kuperberg.IsCrossingCode F.orientation a.curve b.curve upper lower s tA tB →
          ∃ hg : Hd.genus + Hd.numBasepoints - 1 = g,
            IsKuperbergCode Hd (fun i => upper (Fin.cast hg i)) (fun i => lower (Fin.cast hg i))
              s := by
  obtain ⟨w, hwa, hwb⟩ := a.exists_notMem b
  choose fa hfa hfat using fun i => (a.curve i).exists_isSmoothEmbedding_circle F.orientation
  choose fb hfb hfbt using fun i => (b.curve i).exists_isSmoothEmbedding_circle F.orientation
  have hcirc : ∀ {γ : SimpleClosedCurve (𝓡 2) F.carrier} {f : Circle → F.carrier}
      (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f),
      (∀ t, f (Circle.exp (2 * Real.pi * t)) = γ t) →
        SimpleClosedCurve.ofCircle f hf = γ ∧ range f = γ.range := fun {γ f} hf h => by
    have hγ : SimpleClosedCurve.ofCircle f hf = γ := SimpleClosedCurve.ext_toFun (funext h)
    exact ⟨hγ, by rw [← hγ, SimpleClosedCurve.range_ofCircle]⟩
  let Hd : PointedHeegaardDiagram := a.diagram b hab w hwa hwb
  refine ⟨Hd, ⟨_, U, V, Hd.isOrientedEmbedding_of_collar hC hinj hor hs hr hneg hpos hU hV⟩, rfl,
    fun {n upper lower s tA tB} h => ⟨rfl, ?_⟩⟩
  refine Kuperberg.IsCrossingCode.isKuperbergCode (Hd := Hd) (a := fa) (b := fb) hfa hfb
    (fun i => (hcirc (hfa i) (hfat i)).2) (fun i => (hcirc (hfb i) (hfbt i)).2) (tA := tA)
    (tB := tB) ?_
  have e1 : (fun i => SimpleClosedCurve.ofCircle (fa i) (hfa i)) = a.curve :=
    funext fun i => (hcirc (hfa i) (hfat i)).1
  have e2 : (fun i => SimpleClosedCurve.ofCircle (fb i) (hfb i)) = b.curve :=
    funext fun i => (hcirc (hfb i) (hfbt i)).1
  exact e1 ▸ e2 ▸ h

namespace Kuperberg

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  [IsInvolutoryHopf k H] [NeZero (finrank k H : k)]

/-- The contraction of the two systems, divided by the power of the dimension, is an invariant of
the manifold. -/
theorem isKuperbergInvariant_of_isCurveValue {a b : CutVertex g F.carrier} {z : k}
    (hz : (codeValue k H).IsCurveValue F.orientation a.curve b.curve z)
    (hab : ∀ i j, (a.curve i).IsTransverse (b.curve j)) {C : F.carrier × ℝ → M.carrier}
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    (hor : ∀ p, PreservesOrientation
      (differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)).toLinearMap
      (prodOrientation (F.orientation.orient p) realOrientation)
      (M.orientation.orient (C (p, 0))))
    {U V : Set M.carrier} (hs : IsHeegaardSplitting g U V)
    (hr : (range fun p => C (p, 0)) = U ∩ V) (hneg : ∀ p, ∀ t < 0, C (p, t) ∈ U)
    (hpos : ∀ p, ∀ t > 0, C (p, t) ∈ V)
    (hU : BoundsDiscSystem U (U ∩ V) fun i => (fun p => C (p, 0)) '' (a.curve i).range)
    (hV : BoundsDiscSystem V (U ∩ V) fun i => (fun p => C (p, 0)) '' (b.curve i).range) :
    IsKuperbergInvariant k H M (((finrank k H : k) ^ g)⁻¹ * z) := by
  obtain ⟨n, upper, lower, s, tA, tB, hcode, hval⟩ := hz
  obtain ⟨Hd, hM, h1, hk⟩ := a.exists_orientedDiagram b hab hC hinj hor hs hr hneg hpos hU hV
  obtain ⟨hg, hk⟩ := hk hcode
  refine ⟨Hd, hM, h1, n, _, _, s, hk, ?_⟩
  subst hg
  rw [kuperbergValue_eq_circleContraction, ← hval]
  rfl

end Kuperberg

end Canon

end
