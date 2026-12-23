import Canon.Other.Proofs.Skein.MarkedSkeinAlgebra
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Multicurves on a marked surface

A multicurve on a marked surface is a link that lies flat: a crossing-free diagram without
contractible loops. Multicurves up to isotopy index a basis of the skein module of the marked
surface.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A tangle lies flat: its framing points upwards, its projection to the surface has no double
points and no contractible loop, and along each boundary edge later ends are higher. -/
def IsFlat (T : Skein.Tangle S.punctured) : Prop :=
  T.IsEmbeddedDiagram ∧ (∀ i, ¬T.IsTrivialLoop i) ∧ T.IsPositivelyOrdered

variable (S) in
/-- A multicurve on a marked surface, given by the link it represents: a link lying flat, that is
a crossing-free diagram without contractible loops, the empty one included.


-/
structure FlatMulticurve where
  /-- The link. -/
  link : Skein.StatedTangle S.punctured
  /-- It is a link of the marked surface. -/
  isLink : S.IsLink link
  /-- It lies flat. -/
  isFlat : IsFlat link.toTangle

namespace FlatMulticurve

/-- Isotopy within the multicurves: a smooth family of flat tangles starts at `C` and ends at one
with the same framed points as `C'`.


-/
def IsIsotopic (C C' : S.FlatMulticurve) : Prop :=
  ∃ (Φ : Fin C.link.numLoops → ℝ × ℝ → Skein.FramedPoint S.punctured)
    (Ψ : Fin C.link.numArcs → ℝ × ℝ → Skein.FramedPoint S.punctured)
    (h : ∀ s, Skein.IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t)),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) Skein.thickeningModel.tangent ∞ (Φ i)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Skein.thickeningModel.tangent ∞ (Ψ i)
      (univ ×ˢ Icc 0 1)) ∧
    (∀ s, IsFlat ⟨_, _, _, _, h s⟩) ∧
    (∀ i t, Φ i (0, t) = C.link.loop i t) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = C.link.arc i t) ∧
    Skein.Tangle.support ⟨_, _, _, _, h 1⟩ = C'.link.support

end FlatMulticurve

end Canon.MarkedSurface
