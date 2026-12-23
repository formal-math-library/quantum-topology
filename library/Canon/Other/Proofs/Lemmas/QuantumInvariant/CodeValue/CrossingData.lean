import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Basic
import Canon.Other.Proofs.Manifold.Orientation
import Canon.Other.Proofs.Skein.Curves

/-!
# The crossings of two families of curves on a surface

Two families of simple closed curves on an oriented surface that cross transversely give lists,
times and signs of crossings, hence a crossing code. The families may have different sizes: this
allows redundant circles, as in the diagram of a triangulation.

## Main definitions

* `Kuperberg.IsCrossingCode`: lists, times and signs of the crossings of two families of curves.

## Main results

* `Kuperberg.IsCrossingCode.isSimple`: they are a simple code.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Kuperberg

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- The lists, times in `[0, 1)` and signs of the crossings of the lower family `a` and the upper
family `b`: every common point is numbered once, each list follows its curve, and a crossing is
positive when the lower velocity followed by the upper one is a positive frame. -/
structure IsCrossingCode (o : ManifoldOrientation (𝓡 2) F) {m m' n : ℕ}
    (a : Fin m → SimpleClosedCurve (𝓡 2) F) (b : Fin m' → SimpleClosedCurve (𝓡 2) F)
    (upper : Fin m' → List (Fin n)) (lower : Fin m → List (Fin n)) (isPositive : Fin n → Bool)
    (lowerTime upperTime : Fin n → ℝ) : Prop where
  /-- The times lie in one period. -/
  mem_Ico : ∀ p, lowerTime p ∈ Ico (0 : ℝ) 1 ∧ upperTime p ∈ Ico (0 : ℝ) 1
  /-- Each crossing lies on one upper curve. -/
  existsUnique_upper : ∀ p, ∃! i, p ∈ upper i
  /-- Each crossing lies on one lower curve. -/
  existsUnique_lower : ∀ p, ∃! j, p ∈ lower j
  /-- The upper lists follow the curves. -/
  pairwise_upper : ∀ i, (upper i).Pairwise fun p q => upperTime p < upperTime q
  /-- The lower lists follow the curves. -/
  pairwise_lower : ∀ j, (lower j).Pairwise fun p q => lowerTime p < lowerTime q
  /-- A crossing is a common point. -/
  eq_point : ∀ i j p, p ∈ upper i → p ∈ lower j → b i (upperTime p) = a j (lowerTime p)
  /-- Every common point is a crossing, numbered once. -/
  existsUnique_crossing : ∀ i j, ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, b i s = a j t →
    ∃! p, p ∈ upper i ∧ p ∈ lower j ∧ upperTime p = s ∧ lowerTime p = t
  /-- The signs. -/
  isPositive_iff : ∀ i j p, p ∈ upper i → p ∈ lower j →
    (isPositive p ↔ IsPositiveFrame (o.orient (a j (lowerTime p)))
      (![(a j).velocity (lowerTime p), (b i).velocity (upperTime p)] ∘
        Fin.cast finrank_euclideanSpace_fin))

/-- The crossings of two families are a simple code. -/
theorem IsCrossingCode.isSimple {o : ManifoldOrientation (𝓡 2) F} {m m' n : ℕ}
    {a : Fin m → SimpleClosedCurve (𝓡 2) F} {b : Fin m' → SimpleClosedCurve (𝓡 2) F}
    {c : CrossingCode m' m n} {tA tB : Fin n → ℝ}
    (h : IsCrossingCode o a b c.upper c.lower c.isPositive tA tB) : c.IsSimple where
  nodup_upper i := (h.pairwise_upper i).imp fun hlt he => hlt.ne (congrArg tB he)
  nodup_lower j := (h.pairwise_lower j).imp fun hlt he => hlt.ne (congrArg tA he)
  existsUnique_upper := h.existsUnique_upper
  existsUnique_lower := h.existsUnique_lower

end Canon.Kuperberg

end
