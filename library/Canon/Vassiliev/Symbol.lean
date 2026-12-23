/-
Positive resolutions of singular links in Euclidean 3-space, chord diagrams of singular links,
and symbols of Vassiliev invariants.
-/
import Canon.Knot.FiniteType
import Canon.Knot.TripleProduct
import Canon.ChordDiagram.Endpoints
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Symbols of Vassiliev invariants

In Euclidean 3-space a double point of a singular link is resolved in two ways that can be told
apart: the positive and the negative crossing. A complete resolution of a singular link that puts
the positive crossing where the index is true is a positive resolution, and the alternating sum
of a link invariant over it is the value on the singular link of the extension of the invariant by
the Vassiliev skein relation.

The chord diagram of a singular link records the pairs of points of the circles that are mapped
to the double points. The symbol of a Vassiliev invariant of order at most `d` assigns to a chord diagram
with `d` chords the value of the extended invariant on the singular links with that chord diagram;
it is presented here as a relation between the invariant, a diagram and a value, so that nothing
is chosen.

## Main definitions

* `Knot.MarkedSingularLink.IsPositiveResolution`: positive complete resolutions of a singular link
  in `ℝ³`.
* `Knot.MarkedSingularLink.chordDiagram`: the chord diagram of a singular link.
* `Vassiliev.IsSymbolAt`, `Vassiliev.IsSymbol`: the values of the symbol of a link invariant.
* `Vassiliev.invariantsOfOrderLE`: the module of Vassiliev invariants of order at most `d`.
-/

open scoped Manifold

namespace Knot

variable {n k : ℕ}

namespace MarkedSingularLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A family `T` of `2 ^ k` links is a *positive* complete resolution of the singular link `K`
with `k` double points in `ℝ³`: it is a complete resolution
(`Knot.MarkedSingularLink.IsUnsignedResolution`), given by a family of curves `F u` unfolding `K`,
such that wherever `u j = 0` the velocities `a`, `b` of the two branches of `F u` through the `j`-th
double point and the velocity `w` at which the first branch moves away from the second one as `u j`
increases form a positively oriented basis `(a, b, w)` of `ℝ³`. Then for `u j > 0` the two branches
form a positive crossing and for `u j < 0` a negative one, so `T ε` is `K` with the `j`-th double
point replaced by a positive crossing if `ε j` is true and by a negative crossing if `ε j` is false.

See more: cdm-vassiliev-book p.72
See more: cdm-vassiliev-book p.73
See more: bar-natan-vassiliev-invariants p.3
Convention: positive crossing: the velocities of the upper and the lower branch and a vector from the lower to the upper branch form a positively oriented basis, whichever branch is upper; the marking of `K` only numbers the double points to index the links, which are those of the curves up to that numbering. -/
def IsPositiveResolution
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    (T : (Fin k → Bool) →
      Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ F : (Fin k → ℝ) → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
    K.IsUnfolding F ∧
    (∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j true).1) (K.branch j true).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (F u (K.branch j false).1) (K.branch j false).2)
      (velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) 0 -
        velocity 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) 0)) ∧
    ∀ ε i t, T ε i t = F (fun j => if ε j then 1 else -1) i t

/-- The chord diagram of a singular link with `n` components and `k` double points: the diagram
on `n` circles with `k` chords, the `j`-th chord joining the two points of the circles that are
mapped to the `j`-th double point. A point of the circle `ℝ / 2πℤ` is placed by its parameter
in `[0, 2π)`.

See more: cdm-vassiliev-book p.80
Convention: the marking of `K` only indexes the chords, the diagram depends on the curves alone. -/
noncomputable def chordDiagram (K : MarkedSingularLink I M n k) : ChordDiagram.OnCircles n :=
  ChordDiagram.ofEndpoints fun j b =>
    ((K.branch j b).1, toIcoMod Real.two_pi_pos 0 (K.branch j b).2)

end MarkedSingularLink

end Knot

namespace Vassiliev

open Knot

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- `r` is the value `α_d(v)(D)`, where `d` is the order of the chord diagram `D`: the link
invariant `v` is a Vassiliev invariant of order at most `d`, and on every singular link in `ℝ³`
with chord diagram `D` the extension of `v` by the Vassiliev skein relation takes the value `r`.
That is, for every singular link `K` with chord diagram `D` and every positive complete resolution
`T` of `K`, the alternating sum of the values `v (T ε)`, with the sign `(-1) ^ m` for a sequence
`ε` with `m` entries false, is `r`. When `d` is the order of `v`, this is the value at `D` of the
symbol of `v`.

This is a relation: for an invariant of order at most the order of `D` there is exactly one such
`r`, which is a theorem about the relation and is not part of it.

See more: cdm-vassiliev-book p.81
See more: cdm-vassiliev-book p.73
Convention: links with any number `n` of components and values in any abelian group, the source's case being knots, `n = 1`, with values in a ring; as for the map `α_d`, the invariant may have order below `d`, and then the value is `0`. -/
def IsSymbolAt (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A)
    (D : ChordDiagram.OnCircles n) (r : A) : Prop :=
  Link.IsVassilievOfOrderLE D.order v ∧
  ∀ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k)
    (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
    K.chordDiagram = D → K.IsPositiveResolution T →
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = r

/-- The function `f` on the chord diagrams of order `d` on `n` circles is the image `α_d(v)` of
the Vassiliev invariant `v` of order at most `d`: its value at every such diagram `D` is the value
of the extension of `v` on the singular links with chord diagram `D` (`Vassiliev.IsSymbolAt`).
When `d` is the order of `v`, that is, when the order of `v` is not at most `d - 1`, `f` is the
symbol of `v`; otherwise `f` is zero.

See more: cdm-vassiliev-book p.81
Convention: links with any number `n` of components, the source's case being knots, `n = 1`; the symbol is taken in every order `d` from the order of `v` upwards, as the map `α_d` on all of `V_d`, so that it is linear in `v` and is the zero function above the order of `v`. -/
def IsSymbol (d : ℕ) (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A)
    (f : {D : ChordDiagram.OnCircles n // D.order = d} → A) : Prop :=
  ∀ D : {D : ChordDiagram.OnCircles n // D.order = d}, IsSymbolAt v D.1 (f D)

/-- The module `V_d` of the Vassiliev invariants of order at most `d`, with values in the
commutative ring `R`, of links with `n` components in `ℝ³` (`Knot.Link.IsVassilievOfOrderLE`):
a submodule of the module of all `R`-valued functions on parametrized links. For knots, `n = 1`.

See more: cdm-vassiliev-book p.73 -/
def invariantsOfOrderLE (R : Type*) [CommRing R] (n d : ℕ) :
    Submodule R (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → R) where
  carrier := {v | Link.IsVassilievOfOrderLE d v}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => by simp⟩
  add_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨fun L L' h => ?_, fun k K T hk hT => ?_⟩
    · simp only [Pi.add_apply, hv L L' h, hw L L' h]
    · simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hv' k K T hk hT,
        hw' k K T hk hT, add_zero]
  smul_mem' := by
    rintro c v ⟨hv, hv'⟩
    refine ⟨fun L L' h => ?_, fun k K T hk hT => ?_⟩
    · simp only [Pi.smul_apply, hv L L' h]
    · have h := congrArg (fun x => c • x) (hv' k K T hk hT)
      simp only [Finset.smul_sum, smul_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun ε _ => ?_
      simp only [Pi.smul_apply]
      rw [smul_comm]

end Vassiliev
