import Canon.Other.Proofs.Subfactor.MarkovTower
import Canon.Other.Proofs.Subfactor.PointedGraph
import Canon.Other.Proofs.Lemmas.Subfactor.Corner

/-!
# The principal graph of a sequence of algebras

For a tracial Markov tower, such as the higher relative commutants `N′ ∩ M_{k-1}` of a subfactor
or a row of a λ-lattice, the principal graph is the Bratteli diagram with the reflected part
removed: its vertices are the classes of minimal projections outside the basic ideals. The
construction itself needs only algebras and projections and is `principalPart`.

## Main definitions

* `Canon.Subfactor.IsMinimalProjection`
* `Canon.Subfactor.basicIdeal`
* `Canon.Subfactor.principalPart`, `Canon.Subfactor.principalGraph`
-/

noncomputable section

namespace Canon.Subfactor

universe u

/-- A minimal projection: a non-zero projection whose only subprojections are itself and zero.

-/
def IsMinimalProjection {A : Type u} [Ring A] [StarRing A] (p : A) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ ∀ q, IsStarProjection q → q * p = q → q = 0 ∨ q = p

variable {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]

/-- The basic ideal of `A k`: zero for `k ≤ 1`, and the span of the products `a e_{k-1} b` in
`A k` for `k ≥ 2`; here `e k ∈ A (k + 2)` is the projection `e_{k+1}`.

-/
def basicIdeal (e : ∀ k, A (k + 2)) : ∀ k, Submodule ℂ (A k)
  | 0 => ⊥
  | 1 => ⊥
  | k + 2 => Submodule.span ℂ (Set.range fun ab : A (k + 2) × A (k + 2) => ab.1 * e k * ab.2)

variable (e : ∀ k, A (k + 2))

/-- The minimal projections of `A k` outside its basic ideal. -/
abbrev NewProjection (k : ℕ) : Type u :=
  {p : A k // IsMinimalProjection p ∧ p ∉ basicIdeal e k}

/-- Murray–von Neumann equivalence of minimal projections. -/
def equivalenceSetoid (k : ℕ) : Setoid (NewProjection e k) where
  r p q := ∃ v : A k, star v * v = p.1 ∧ v * star v = q.1
  iseqv := by
    refine ⟨fun p => ⟨p.1, ?_, ?_⟩, fun ⟨v, h, h'⟩ => ⟨star v, by simp [h'], by simp [h]⟩,
      fun {p q r} ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ => ?_⟩
    · rw [p.2.1.1.isSelfAdjoint.star_eq, p.2.1.1.isIdempotentElem.eq]
    · rw [p.2.1.1.isSelfAdjoint.star_eq, p.2.1.1.isIdempotentElem.eq]
    · refine ⟨w * v, ?_, ?_⟩
      · rw [star_mul, show star v * star w * (w * v) = star v * (star w * w) * v by noncomm_ring,
          hw, ← hv', show star v * (v * star v) * v = (star v * v) * (star v * v) by noncomm_ring,
          hv, p.2.1.1.isIdempotentElem.eq]
      · rw [star_mul, show w * v * (star v * star w) = w * (v * star v) * star w by noncomm_ring,
          hv', ← hw, show w * (star w * w) * star w = (w * star w) * (w * star w) by noncomm_ring,
          hw', r.2.1.1.isIdempotentElem.eq]

variable (ι : ∀ k, A k →⋆ₐ[ℂ] A (k + 1))

/-- The number of edges between a vertex at level `k` and one at level `k + 1`: the dimension
of `p A q`, for representatives `p` in `A k` and `q` in `A = A (k + 1)`. -/
def edgeCount (k : ℕ) : Quotient (equivalenceSetoid e k) →
    Quotient (equivalenceSetoid e (k + 1)) → ℕ :=
  Quotient.lift₂ (fun p q => Module.finrank ℂ (cornerSubspace (ι k p.1) q.1))
    fun p q p' q' ⟨v, hv, hv'⟩ ⟨w, hw, hw'⟩ =>
      finrank_cornerSubspace_eq (p.2.1.1.map (ι k)) (p'.2.1.1.map (ι k)) q.2.1.1 q'.2.1.1
        (v := ι k v) (by rw [← map_star, ← map_mul, hv])
        (by rw [← map_star, ← map_mul, hv']) hw hw'

/-- The edges going up from the first vertex to the second, if the second is one level higher. -/
def upEdges (x y : Σ k, Quotient (equivalenceSetoid e k)) : ℕ :=
  if h : y.1 = x.1 + 1 then edgeCount e ι x.1 x.2 (h ▸ y.2) else 0

/-- The Bratteli diagram of `A 0 → A 1 → ⋯` without the basic ideals of `e`: a vertex at level `k`
is a class of minimal projections of `A k` outside the basic ideal, there are `dim p A q` edges
between `p` at level `k` and `q` at level `k + 1`, where `A = A (k + 1)`, and none between other
levels. The base point is the unit of `A 0`. -/
def principalPart (h₀ : IsMinimalProjection (1 : A 0)) : PointedGraph.{u} where
  V := Σ k, Quotient (equivalenceSetoid e k)
  mult x y := upEdges e ι x y + upEdges e ι y x
  mult_comm _ _ := add_comm _ _
  base := ⟨0, Quotient.mk _ ⟨1, h₀, fun h => h₀.2.1 ((Submodule.mem_bot ℂ).1 h)⟩⟩

/-- The principal graph of a tracial Markov tower `A 0 ⊆ A 1 ⊆ ⋯` with Jones projections `e`: the
part of its Bratteli diagram made of the new stuff, pointed at the unit of `A 0`.



-/
def principalGraph [∀ k, StarModule ℂ (A k)] (h₀ : IsMinimalProjection (1 : A 0))
    {φ : ∀ k, A k →ₗ[ℂ] ℂ} {τ : ℝ} (_ : IsTracialMarkovTower e ι φ τ) : PointedGraph.{u} :=
  principalPart e ι h₀

end Canon.Subfactor

end
