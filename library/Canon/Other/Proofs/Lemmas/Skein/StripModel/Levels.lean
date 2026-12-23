import Canon.Other.Proofs.Lemmas.Skein.StripModel.SquareCut
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# Levels of a tangle and properties closed under the diagonal cut

A level is a cut level of a tangle when the tangle crosses it transversally, upright and at
different heights. A tangle is generic when the level has finitely many critical points along it,
all nondegenerate, with moving place and height there, upright near their levels and with
different heights on them. A pair of properties, of tangles of the triangle and of tangles of the
square, is closed under the cut when it respects isotopy and stacking, holds of corner arcs, passes
from the inverse images in the triangles to the square and, past a collar, back to the triangle.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StripModel

open Bigon (Spot dom jetAt jetSet)

variable {b : Bool} {n m : ℕ} (c : Fin n ⊕ Fin m → ℝ → Spot × Spot)

/-- A vector points vertically upwards. -/
def IsUpVec (v : Spot) : Prop := ∃ r > (0 : ℝ), v = (0, 0, r)

/-- The framing points vertically upwards everywhere. -/
def IsUprightBand : Prop := ∀ k, ∀ t ∈ dom k, IsUpVec (c k t).2

/-- The times at which the level is critical along the component. -/
def critTimes (k : Fin n ⊕ Fin m) : Set ℝ :=
  {t ∈ dom k | (derivWithin (fun u => (c k u).1) (dom k) t).1 = 0}

/-- The points at which the level is critical along the tangle. -/
def critPoints : Set Spot := ⋃ k, (fun t => (c k t).1) '' critTimes c k

/-- The tangle crosses the level transversally, upright and at different heights. -/
structure IsCutLevel (a : ℝ) : Prop where
  transverse : ∀ k, ∀ t ∈ dom k, (c k t).1.1 = a →
    (derivWithin (fun u => (c k u).1) (dom k) t).1 ≠ 0
  upright : ∀ k, ∀ t ∈ dom k, (c k t).1.1 = a → IsUpVec (c k t).2
  heights : ∀ k, ∀ t ∈ dom k, ∀ l, ∀ s ∈ dom l, (c k t).1.1 = a → (c l s).1.1 = a →
    (c k t).1.2.2 = (c l s).1.2.2 → (c k t).1 = (c l s).1

/-- The critical points of the level are finite, nondegenerate, with moving place and height; near
their levels the framing is upright and on them different points have different heights. -/
structure IsGeneric : Prop where
  finite : (critPoints c).Finite
  nondegenerate : ∀ k, ∀ t ∈ critTimes c k,
    derivWithin (fun r => (derivWithin (fun u => (c k u).1) (dom k) r).1) (dom k) t ≠ 0
  moving : ∀ k, ∀ t ∈ critTimes c k,
    (derivWithin (fun u => (c k u).1) (dom k) t).2.1 ≠ 0 ∧
      (derivWithin (fun u => (c k u).1) (dom k) t).2.2 ≠ 0
  upright : ∀ p ∈ critPoints c, ∃ δ > (0 : ℝ), ∀ k, ∀ t ∈ dom k,
    |(c k t).1.1 - p.1| < δ → IsUpVec (c k t).2
  heights : ∀ p ∈ critPoints c, ∀ k, ∀ t ∈ dom k, ∀ l, ∀ s ∈ dom l, (c k t).1.1 = p.1 →
    (c l s).1.1 = p.1 → (c k t).1.2.2 = (c l s).1.2.2 → (c k t).1 = (c l s).1

/-- The tangle consists of straight upright strands across the levels. -/
def IsFan (T : Tangle (surface false).punctured) : Prop :=
  ∃ (N : ℕ) (y z : Fin N → ℝ) (hB : IsBand false (n := 0) (m := N)
      (Sum.elim Fin.elim0 fun i t => ((t, y i, z i), ((0 : ℝ), (0 : ℝ), (1 : ℝ))))),
    Function.Injective z ∧ T.IsIsotopic hB.tangle

/-- A pair of properties of tangles of the triangle and of the square that is closed under the
diagonal cut. -/
structure CutClosed (P : Tangle (surface false).punctured → Prop)
    (Q : Tangle (surface true).punctured → Prop) : Prop where
  congr : ∀ {T T'}, T.IsIsotopic T' → P T → P T'
  congr_square : ∀ {T T'}, T.IsIsotopic T' → Q T → Q T'
  empty : P (Tangle.empty _)
  stack : ∀ α β : StatedTangle (surface false).punctured,
    P α.toTangle → P β.toTangle → P (β.stack α).toTangle
  corner : ∀ T : Tangle (surface false).punctured, T.IsVerticalArc →
    (∀ p q : T.End, p ≠ q → ¬SameBoundaryEdge (T.endPoint p).proj.1 (T.endPoint q).proj.1) → P T
  glue : ∀ γ (β : Fin 2 → Tangle (surface false).punctured), squareGluing.IsPreimage γ β →
    (∀ k, P (β k)) → Q γ
  collar : ∀ γ (β : Fin 2 → Tangle (surface false).punctured), squareGluing.IsPreimage γ β →
    Q γ → IsFan (β 1) → P (β 0)

end Canon.Skein.StripModel
