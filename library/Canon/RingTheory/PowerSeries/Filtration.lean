import Canon.RingTheory.MvPowerSeries.MultiIndex
import Canon.RingTheory.FormalGroup.Law
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.Evaluation
import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import Mathlib.Topology.Algebra.Nonarchimedean.Bases

noncomputable section

/-- A ring filtration on `R`: a function `v : R → ℕ ∪ {∞}` with `v 0 = ∞`, `v` not identically
`∞`, `v (a - b) ≥ min (v a) (v b)` and `v (a b) ≥ v a + v b`. There is none on the zero ring.
See more: Hazewinkel, Formal Groups and Applications, §A.2, unnumbered ((A.2.1)-(A.2.3)).
Catalogue: ht-def-valuation-like-ring-filtration. -/
structure RingFiltration (R : Type*) [CommRing R] where
  /-- The order function `v`. -/
  toFun : R → ℕ∞
  /-- (A.2.1) `v 0 = ∞`. -/
  map_zero' : toFun 0 = ⊤
  /-- (A.2.1) `v` is not identically `∞`. -/
  exists_ne_top' : ∃ a, toFun a ≠ ⊤
  /-- (A.2.2) `v (a - b) ≥ min (v a) (v b)`. -/
  min_le_map_sub' : ∀ a b, min (toFun a) (toFun b) ≤ toFun (a - b)
  /-- (A.2.3) `v (a b) ≥ v a + v b`. -/
  add_le_map_mul' : ∀ a b, toFun a + toFun b ≤ toFun (a * b)

namespace RingFiltration

variable {R : Type*} [CommRing R] (v : RingFiltration R)

/-- A ring filtration is applied as its order function `v`.
See more: Hazewinkel, Formal Groups and Applications, §A.2, unnumbered ((A.2.1)-(A.2.3)).
Catalogue: ht-def-valuation-like-ring-filtration. -/
instance : CoeFun (RingFiltration R) fun _ ↦ R → ℕ∞ := ⟨toFun⟩

/-- The ideal `I_m = {a ∈ R | v a ≥ m}` of a ring filtration, for `m ∈ ℕ ∪ {∞}`.
See more: Hazewinkel, Formal Groups and Applications, §A.2, unnumbered ((A.2.1)-(A.2.3)).
Catalogue: ht-def-valuation-like-ring-filtration. -/
def ideal (m : ℕ∞) : Ideal R where
  carrier := {a | m ≤ v.toFun a}
  zero_mem' := by simp only [Set.mem_ofPred_eq, v.map_zero', le_top]
  add_mem' {a b} ha hb := by
    change m ≤ v.toFun a at ha
    change m ≤ v.toFun b at hb
    change m ≤ v.toFun (a + b)
    have hn : v.toFun b ≤ v.toFun (-b) := by
      simpa only [v.map_zero', le_top, inf_of_le_right, zero_sub] using v.min_le_map_sub' 0 b
    simpa only [sub_neg_eq_add] using
      (le_min ha (hb.trans hn)).trans (v.min_le_map_sub' a (-b))
  smul_mem' c a ha := by
    change m ≤ v.toFun a at ha
    change m ≤ v.toFun (c * a)
    exact ha.trans (le_add_self.trans (v.add_le_map_mul' c a))

/-- The filtration topology of `v`: the ideals `I_m`, `m ∈ ℕ`, form a basis of neighbourhoods of
`0`, so `a_n → a` iff `v (a_n - a) → ∞`. It is a ring topology, Hausdorff iff `I_∞ = 0`.
See more: Hazewinkel, Formal Groups and Applications, §A.2, unnumbered (prose following (A.2.3)).
Catalogue: ht-def-filtration-topology. -/
@[instance_reducible]
def topology : TopologicalSpace R :=
  SubmodulesRingBasis.topology (B := fun m : ℕ ↦ v.ideal m)
    { inter := fun i j ↦ ⟨max i j, fun a (ha : ((max i j : ℕ) : ℕ∞) ≤ v.toFun a) ↦
        Submodule.mem_inf.2
          ⟨show (i : ℕ∞) ≤ v.toFun a from (Nat.cast_le.2 (le_max_left i j)).trans ha,
            show (j : ℕ∞) ≤ v.toFun a from (Nat.cast_le.2 (le_max_right i j)).trans ha⟩⟩
      leftMul := fun a i ↦ ⟨i, by
        rintro _ ⟨b, hb, rfl⟩
        exact (v.ideal i).mul_mem_left a hb⟩
      mul := fun i ↦ ⟨i, by
        rintro _ ⟨a, -, b, hb, rfl⟩
        exact (v.ideal i).mul_mem_left a hb⟩ }

/-- A ring homomorphism `θ : R → S` between rings with ring filtrations `v`, `w` is continuous
when it is continuous for the filtration topologies; equivalently `v a_n → ∞` implies
`w (θ a_n) → ∞`.
See more: Hazewinkel, Formal Groups and Applications, (A.4.1) Continuous homomorphisms.
Catalogue: ht-def-continuous-ring-homomorphism. -/
def IsContinuousHom {S : Type*} [CommRing S] (w : RingFiltration S) (θ : R →+* S) : Prop :=
  @Continuous R S v.topology w.topology θ

/-- Membership in `I_m` is `v a ≥ m`.
See more: Hazewinkel, Formal Groups and Applications, §A.2, unnumbered ((A.2.1)-(A.2.3)).
Catalogue: ht-def-valuation-like-ring-filtration. -/
@[simp]
theorem mem_ideal {m : ℕ∞} {a : R} : a ∈ v.ideal m ↔ m ≤ v a := Iff.rfl

end RingFiltration

namespace PowerSeries

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- The Weierstrass degree of `f = ∑ aᵢ Xⁱ` over a local ring `A` with maximal ideal `m`: the
least `n` with `aₙ` a unit (so `aᵢ ∈ m` for `i < n`), and `∞` when every `aᵢ` lies in `m`. It is
the order of the reduction of `f` modulo `m`.
See more: Hazewinkel, Formal Groups and Applications, (A.3.1) Definitions.
Catalogue: ht-def-weierstrass-degree. -/
def weierstrassDegree (f : A⟦X⟧) : ℕ∞ :=
  (f.map (IsLocalRing.residue A)).order

end PowerSeries

namespace MvPowerSeries

variable {σ τ A : Type*} [CommRing A]

/-- The Jacobian matrix of a family `α = (α_i)_{i ∈ σ}` of power series in `Y = (Y_j)_{j ∈ τ}`:
the matrix `J` over `A` with `J i j` the coefficient of `Y_j` in `α_i`, so that
`α(Y) ≡ α(0) + J Y` modulo degree `2`.
See more: Hazewinkel, Formal Groups and Applications, (A.4.4) Jacobian matrix.
Catalogue: ht-def-jacobian-matrix. -/
def jacobian (α : σ → MvPowerSeries τ A) : Matrix σ τ A :=
  Matrix.of fun i j ↦ coeff (Finsupp.single j 1) (α i)

/-- The Jacobian matrix `J(θ)` of an `A`-algebra homomorphism `θ : A⟦X⟧ → A⟦Y⟧`: the Jacobian
matrix of the family `α_θ = (θ(X_i))_i` that determines `θ` when `θ` is continuous.
See more: Hazewinkel, Formal Groups and Applications, (A.4.4) Jacobian matrix.
Catalogue: ht-def-jacobian-matrix. -/
def jacobianAlgHom (θ : MvPowerSeries σ A →ₐ[A] MvPowerSeries τ A) : Matrix σ τ A :=
  jacobian fun i ↦ θ (X i)

end MvPowerSeries
