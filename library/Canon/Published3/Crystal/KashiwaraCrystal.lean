/-
Kashiwara's crystals `B(∞)` and `B(λ)` as abstract crystals.
-/
import Canon.Crystal.Abstract
import Canon.Crystal.Infinity
import Canon.Crystal.WeightLatticeCrystal
import Canon.Crystal.HighestWeight

/-!
# The crystals `B(∞)` and `B(λ)`

The sets `B(∞) ⊆ L(∞) / q L(∞)` and `B(λ) ⊆ L(λ) / q L(λ)` of a quantum group carry the structure of
an abstract crystal, whose operators `ẽ_i`, `f̃_i` are induced by Kashiwara's operators.  This file
says when a given abstract crystal is one of these two.

## Main definitions

* `Published3.IsInfinityCrystal W K`: the crystal `K` is Kashiwara's `B(∞)`.
* `Published3.IsModuleCrystal W lam hlam K`: the crystal `K` is `B(lam)`.
-/

namespace Published3

open scoped Pointwise
open QuantumGroup

section Induced

variable {I P : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ} {B : Type*}
variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The map `ψ` identifies the elements of the crystal `K` with a set `S` of classes in `L / q L`,
for a lattice `L` over the functions regular at `q = 0` in a vector space over `ℚ(q)`, so that the
operators `ẽ_i`, `f̃_i` of `K` are induced by linear operators `e i`, `f i` of the vector space: if
`x` in `L` represents `ψ b`, then `e i x` and `f i x` lie in `L` and represent `ψ (ẽ_i b)` and
`ψ (f̃_i b)`, where `ψ 0 = 0`. -/
def IsInducedBy (K : AbstractCrystal α h B) (e f : I → Module.End (RatFunc ℚ) V)
    (L : Submodule Crystal.regularAtZero V)
    (S : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)))
    (ψ : B → ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) : Prop :=
  Function.Injective ψ ∧ Set.range ψ = S ∧
    ∀ (i : I) (b : B) (x : L), Submodule.Quotient.mk x = ψ b →
      (∃ y : L, (y : V) = e i x ∧ (K.e i b).elim 0 ψ = Submodule.Quotient.mk y) ∧
      ∃ y : L, (y : V) = f i x ∧ (K.f i b).elim 0 ψ = Submodule.Quotient.mk y

end Induced

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
variable {B : Type*}

/-- The abstract crystal `K` is Kashiwara's crystal `B(∞)`, the crystal of the crystal base
`(L(∞), B(∞))` of the negative part of the quantum group.  Its elements are those of the set
`B(∞)` of classes in `L(∞) / q L(∞)`, its operators `ẽ_i`, `f̃_i` are induced by Kashiwara's
operators of the negative part, the class of an element of degree `ν` has the weight
`-∑ i, ν i • α_i`, and `ε_i(b)` is the largest `k ≥ 0` with `ẽ_i ^ k b ≠ 0`.  In every crystal
`φ_i(b) = ε_i(b) + ⟨h_i, wt b⟩`.

See more: kashiwara-saito-geometric-crystal p.7 -/
def IsInfinityCrystal (K : AbstractCrystal W.root W.coroot B) : Prop :=
  K.IsUpperNormal ∧
    ∃ ψ, IsInducedBy K (LusztigAlgebraB.kashiwaraE C) (LusztigAlgebraB.kashiwaraF C)
        (LusztigAlgebraB.crystalLattice C) (LusztigAlgebraB.crystal C) ψ ∧
      ∀ (b : B) (x : LusztigAlgebraB.crystalLattice C) (ν : I →₀ ℕ),
        Submodule.Quotient.mk x = ψ b →
          (x : LusztigAlgebraB C) ∈ LusztigAlgebraB.weightSpace C ν →
            K.wt b = -ν.sum fun i n => n • W.root i

/-- The abstract crystal `K` is Kashiwara's crystal `B(lam)`, the crystal of the crystal base
`(L(lam), B(lam))` of the simple module `V(lam)` of highest weight `lam` over the quantum group.
Its elements are those of the set `B(lam)` of classes in `L(lam) / q L(lam)`, its operators `ẽ_i`,
`f̃_i` are induced by Kashiwara's operators of `V(lam)`, the class of a vector of weight `μ` has the
weight `μ`, and `ε_i(b)` and `φ_i(b)` are the largest `k ≥ 0` with `ẽ_i ^ k b ≠ 0` and with
`f̃_i ^ k b ≠ 0`.

See more: kashiwara-saito-geometric-crystal p.7 -/
def IsModuleCrystal (lam : P) (hlam : W.IsDominant lam)
    (K : AbstractCrystal W.root W.coroot B) : Prop :=
  K.IsNormal ∧
    ∃ ψ, IsInducedBy K (W.kashiwaraE (IntegrableModule W lam hlam))
        (W.kashiwaraF (IntegrableModule W lam hlam)) (IntegrableModule.crystalLattice W lam hlam)
        (IntegrableModule.crystal W lam hlam) ψ ∧
      ∀ (b : B) (x : IntegrableModule.crystalLattice W lam hlam) (μ : P),
        Submodule.Quotient.mk x = ψ b →
          (x : IntegrableModule W lam hlam) ∈
            weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (IntegrableModule W lam hlam) (AddMonoidHom.eval μ) →
            K.wt b = μ

end Published3
