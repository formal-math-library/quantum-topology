import Canon.Other.Proofs.LinkHomology.Spectrum.Box
import Canon.Other.Proofs.LinkHomology.Spectrum.CubeFunctor
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Spatial refinements of cube functors

A spatial refinement replaces each span of a functor from the cube to the Burnside category by
little boxes, with coherent homotopies between composites indexed by chains of vertices.
-/

namespace Canon

namespace LinkHomology

/-- `c` lists the intermediate vertices of a strictly decreasing chain
`u > c 0 > ⋯ > c (m - 1) > w`. -/
def IsChainBetween {P : Type*} [LT P] (u : P) {m : ℕ} (c : Fin m → P) (w : P) : Prop :=
  w < u ∧ (∀ i, c i < u) ∧ (∀ i, w < c i) ∧ ∀ i j, i < j → c j < c i

namespace IsChainBetween

variable {P : Type*} [LT P] {u w : P} {m : ℕ}

/-- Omitting an intermediate vertex leaves a chain. -/
theorem removeNth {c : Fin (m + 1) → P} (hc : IsChainBetween u c w) (i : Fin (m + 1)) :
    IsChainBetween u (c ∘ i.succAbove) w :=
  ⟨hc.1, fun _ => hc.2.1 _, fun _ => hc.2.2.1 _, fun _ _ hjk =>
    hc.2.2.2 _ _ (Fin.strictMono_succAbove i hjk)⟩

/-- The part of a chain above its intermediate vertex number `i`. -/
theorem before {c : Fin m → P} (hc : IsChainBetween u c w) (i : Fin m) :
    IsChainBetween u (c ∘ Fin.castLE i.isLt.le) (c i) :=
  ⟨hc.2.1 i, fun _ => hc.2.1 _, fun j => hc.2.2.2 _ _ j.isLt, fun _ _ hjk =>
    hc.2.2.2 _ _ hjk⟩

/-- The part of a chain below its intermediate vertex number `i`. -/
theorem after {c : Fin m → P} (hc : IsChainBetween u c w) (i : Fin m) :
    IsChainBetween (c i) (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩) w :=
  ⟨hc.2.2.1 i, fun j => hc.2.2.2 _ _ (by simp only [Fin.lt_def]; omega), fun _ => hc.2.2.1 _,
    fun _ _ hjk => hc.2.2.2 _ _ (by simp only [Fin.lt_def] at hjk ⊢; omega)⟩

end IsChainBetween

open scoped unitInterval

/-- A `k`-dimensional spatial refinement of a functor `F` from the cube to the Burnside
category. To each chain `u > v₁ > ⋯ > v_m > w` it assigns a continuous family, over
`t ∈ [0, 1]^m`, of disjoint sub-boxes of one unit box for each element of `F.obj u`, labelled
by the span of `w < u`; the box of a label lies in the unit box of its source. Where `tᵢ = 1`
the family is that of the chain without `vᵢ`, and where `tᵢ = 0` it is the composite of the
families of the two halves of the chain at `vᵢ`, with labels transported by `F.comp`.



-/
structure SpatialRefinement {n : ℕ} (F : BurnsideCubeFunctor n) (k : ℕ) where
  /-- The family of boxes of a chain. -/
  boxes : ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n}
    (hc : IsChainBetween u c w),
    C(Fin m → I, BoxSpace k (F.src : F.hom _ _ hc.1 → F.obj u))
  boxes_one : ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin (m + 1) → CubeVertex n}
    (hc : IsChainBetween u c w) (i : Fin (m + 1)) (t : Fin (m + 1) → I) (_ : t i = 1)
    (a : F.hom _ _ hc.1),
    (boxes hc t).box a = (boxes (hc.removeNth i) (t ∘ i.succAbove)).box a
  boxes_zero : ∀ {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n}
    (hc : IsChainBetween u c w) (i : Fin m) (t : Fin m → I) (_ : t i = 0)
    (a : F.hom _ _ (hc.before i).1) (b : F.hom _ _ (hc.after i).1) (hab : F.src b = F.tgt a),
    (boxes hc t).box (F.comp (hc.before i).1 (hc.after i).1 ⟨(b, a), hab⟩) =
      ((boxes (hc.before i) (t ∘ Fin.castLE i.isLt.le)).box a).comp
        ((boxes (hc.after i) fun j => t ⟨i + 1 + j, by omega⟩).box b)

end LinkHomology

end Canon
