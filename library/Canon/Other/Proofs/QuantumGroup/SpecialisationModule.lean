import Canon.Other.Proofs.QuantumGroup.LusztigForm
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weight spaces of modules over the Lusztig quantum group

Weights at a root of unity are read off from the `K i` together with the binomial elements
`[K i; 0; t]`. A weight is written by its values on the simple coroots.
-/

noncomputable section

namespace Canon

/-- The Gaussian binomial `[m, t]` with an integer upper entry: for `m < 0` it is
`(-1)^t [t - m - 1, t]`.


-/
def qChoose {R : Type*} [CommRing R] (q : Rˣ) (m : ℤ) (t : ℕ) : R :=
  if 0 ≤ m then qBinom q m.toNat t else (-1) ^ t * qBinom q (((t : ℤ) - m - 1).toNat) t

namespace LusztigSpecialisation

variable {I : Type*} (D : CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)
  (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The weight space of `μ`: vectors on which every `K i` is `ζ_i ^ μ i` and every `[K i; 0; t]`
is the Gaussian binomial `[μ i, t]` at `ζ_i = ζ ^ d i`.


-/
def weightSpace (μ : I → ℤ) : Submodule k V :=
  (⨅ i, Module.End.eigenspace
      (Algebra.lsmul k k V (ofForm D ζ (lusztigForm.K D (Finsupp.single i 1))))
      (((ζ ^ D.d i) ^ μ i : kˣ) : k)) ⊓
    ⨅ i, ⨅ t, Module.End.eigenspace
      (Algebra.lsmul k k V (ofForm D ζ (lusztigForm.kBinom D i 0 t)))
      (qChoose (ζ ^ D.d i) (μ i) t)

variable {D ζ V} in
lemma mem_weightSpace {μ : I → ℤ} {v : V} :
    v ∈ weightSpace D ζ V μ ↔
      (∀ i, ofForm D ζ (lusztigForm.K D (Finsupp.single i 1)) • v =
        (((ζ ^ D.d i) ^ μ i : kˣ) : k) • v) ∧
      ∀ i t, ofForm D ζ (lusztigForm.kBinom D i 0 t) • v =
        qChoose (ζ ^ D.d i) (μ i) t • v := by
  simp [weightSpace]

/-- A module of type 1: one that is spanned by its weight vectors.


-/
def IsTypeOne : Prop := ⨆ μ, weightSpace D ζ V μ = ⊤

/-- For a datum of finite type, `λ` is the greatest weight of `V`: it is a weight of `V`, and every
weight `μ` of `V` is below it in the dominance order, that is `λ - μ` is a sum of simple roots.
Nothing is said of generation by a vector of this weight. -/
def IsGreatestWeight (top : I → ℤ) : Prop :=
  D.IsFiniteType ∧ weightSpace D ζ V top ≠ ⊥ ∧ ∀ μ, weightSpace D ζ V μ ≠ ⊥ →
    ∃ x : I →₀ ℤ, 0 ≤ x ∧ top = μ + D.weightLattice.rootHom x

end LusztigSpecialisation

end Canon
