/-
Critical points of the time on link cobordisms.
-/
import Canon.Knot.Cobordism
import Canon.Manifold.Morse

/-!
# Critical points of the time on link cobordisms

The last coordinate of `ℝ³ × [0, 1]` is the time.  The level sets of the time on a link cobordism
are links, apart from those through its critical points: at a minimum a circle is born, at a
saddle two arcs are cut and joined the other way, and at a maximum a circle dies.

## Main definitions

* `Published3.LinkCobordism.IsCriticalPoint`: a critical point of the time on a link cobordism.
* `Published3.LinkCobordism.HasMorseIndex`: a non-degenerate critical point of a given index.
-/

open scoped Manifold

namespace Published3.LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The point `p` of `ℝ³ × ℝ` is a critical point of the time on the link cobordism `S`: it lies
on the surface, and in a parametrization of the surface near `p` the derivative of the time
vanishes at `p`.  That is, the tangent plane of the surface at `p` is horizontal.

See more: jmz-knot-cobordisms-bridge p.5
Convention: the parametrization is a positive one; any other parametrization gives the same critical points. -/
def IsCriticalPoint (S : Knot.LinkCobordism L₀ L₁) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : Prop :=
  ∃ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ ∧ ∃ q ∈ V, φ q = p ∧
    Manifold.IsCriticalPoint 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q

/-- The point `p` of `ℝ³ × ℝ` is a non-degenerate critical point of index `k` of the time on the
link cobordism `S`: a minimum if `k = 0`, a saddle if `k = 1`, a maximum if `k = 2`.  As the time
passes it, a handle of index `k` is added to the part of the surface up to that time.

See more: jmz-knot-cobordisms-bridge p.5 ; rasmussen-slice-genus p.9
Convention: the second derivative is taken in a positive parametrization of the surface near `p`; any other one gives the same index. -/
def HasMorseIndex (S : Knot.LinkCobordism L₀ L₁) (p : EuclideanSpace ℝ (Fin 3) × ℝ) (k : ℕ) :
    Prop :=
  ∃ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ ∧ ∃ q ∈ V, φ q = p ∧
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q ∧
    Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q = k

end Published3.LinkCobordism
