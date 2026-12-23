/-
The second cohomology index of a symmetric split state of a lattice system.
-/
import Canon.Quantum.Lattice.SplitState
import Mathlib.Analysis.Complex.Circle
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The index of a symmetric split state

On an irreducible representation of the algebra of a region that is quasi-equivalent to the GNS
representation of a symmetric state, the symmetry is implemented by a projective unitary
representation. The class of its cocycle is the index of the state.

## Main definitions

* `Representation.HasProjectiveClass u κ`: `u` is, up to a phase, a projective unitary
  representation of class `κ`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.Implements`: unitaries implementing the symmetry.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsSymmetryIndex`: the class is the index of the state.
-/

open groupCohomology

universe u

/-- A function `σ : G → G → U(1)` with the cocycle identity
`σ g h * σ (g h) k = σ h k * σ g (h k)`, as a cocycle for the trivial action. -/
def Representation.circleCocycle {G : Type} [Group G] (σ : G → G → Circle)
    (hσ : ∀ g h k : G, σ g h * σ (g * h) k = σ h k * σ g (h * k)) :
    cocycles₂ (Rep.trivial ℤ G (Additive Circle)) :=
  ⟨fun p => Additive.ofMul (σ p.1 p.2),
    (mem_cocycles₂_iff (A := Rep.trivial ℤ G (Additive Circle)) _).2 fun g h k => by
      show Additive.ofMul (σ (g * h) k) + Additive.ofMul (σ g h) =
        Additive.ofMul (σ h k) + Additive.ofMul (σ g (h * k))
      rw [← ofMul_mul, ← ofMul_mul, mul_comm (σ (g * h) k), hσ]⟩

/-- `κ` is the class of the projective unitary representation `u`: for a phase `z` the rephased
family `g ↦ z • u g` is a projective unitary representation of `G` whose 2-cocycle `σ`, with
values in `U(1)` and `σ g 1 = σ 1 g = 1`, has class `κ`. Implementers are fixed up to a phase in
each element and need not have `u 1 = 1`, so `u` itself is not asked to have a normalised
multiplier; when `u 1 = 1` in a nonzero algebra, `z = 1` and `u` is a representation in Ogata's
sense.

See more: ogata-classification-pure-states p.5; ogata-classification-pure-states p.4
See more: egno-tensor-categories p.153
Convention: `u 1` may be a phase, which `z` cancels, so the class is that of any multiplier of `u` in group cohomology (Ogata has `u 1 = 1`); the Hilbert space is widened to any star algebra over `ℂ`, in whose zero algebra every class qualifies; `U(1)` is written additively in `H²`. -/
def Representation.HasProjectiveClass {G : Type} [Group G] {R : Type*} [Semiring R] [StarRing R]
    [Algebra ℂ R] [StarModule ℂ R] (u : G → unitary R)
    (κ : H2 (Rep.trivial ℤ G (Additive Circle))) : Prop :=
  ∃ (σ : G → G → Circle) (hσ : ∀ g h k : G, σ g h * σ (g * h) k = σ h k * σ g (h * k)) (z : Circle),
    (∀ g : G, σ g 1 = 1 ∧ σ 1 g = 1) ∧
      (∀ g h : G, ((z : ℂ) • (u g : R)) * ((z : ℂ) • (u h : R)) =
        (σ g h : ℂ) • ((z : ℂ) • (u (g * h) : R))) ∧
      H2π (Rep.trivial ℤ G (Additive Circle)) (Representation.circleCocycle σ hσ) = κ

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- The unitaries `u` implement the automorphisms `β` in the representation `ρ` of the algebra of
`Γ`: `ρ (β g a) = u g * ρ a * (u g)*`.

See more: ogata-classification-pure-states p.6
Convention: meant for automorphisms that map the algebra of `Γ` into itself; elements that `β g` moves out of it are not constrained. -/
def Implements {G : Type*} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) (β : G → A ≃⋆ₐ[ℂ] A)
    (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)) (u : G → unitary (K →L[ℂ] K)) : Prop :=
  ∀ (g : G) (a b : hι.regionAlgebra Γ), (b : A) = β g a →
    ρ b = (u g : K →L[ℂ] K) * ρ a * star (u g : K →L[ℂ] K)

/-- `κ` is the index of the state `ω` for the symmetry `β` and the region `Γ`: on some irreducible
representation of the algebra of `Γ` that is quasi-equivalent to a GNS representation of the
restricted state, the symmetry is implemented by unitaries of class `κ`.

See more: ogata-classification-pure-states p.7
Convention: for a pure symmetric split state that exactly one class qualifies is a theorem about pure symmetric split states; for other states there may be none or several. -/
def IsSymmetryIndex {G : Type} [Group G] (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V)
    (β : G → A ≃⋆ₐ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) (κ : H2 (Rep.trivial ℤ G (Additive Circle))) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
    (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
    (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)) (u : G → unitary (K →L[ℂ] K)),
    π.IsGNSTriple (hι.restrictRegion Γ ω) Ω ∧ ρ.IsIrreducibleRep ∧ ρ.IsQuasiEquivalent π ∧
      hι.Implements Γ β ρ u ∧ Representation.HasProjectiveClass u κ

end Quantum.Lattice.IsQuasiLocalAlgebra
