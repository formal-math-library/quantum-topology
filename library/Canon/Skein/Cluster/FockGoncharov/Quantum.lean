import Canon.Skein.Cluster.FockGoncharov.Ensemble
import Canon.Skein.Cluster.QuantumEnsemble.Torus
import Canon.Skein.Teichmuller.FockGoncharov.Configuration
import Canon.Skein.Cluster.FockGoncharov.Pinning
import Canon.RingTheory.HopfAlgebra.BraidedDual
import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided
import Canon.CategoryTheory.Monoidal.Module.TwistedBimodule
import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted
import Mathlib.Algebra.Category.HopfAlgCat.Basic
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.Matrix.Permutation
import Canon.Skein.Teichmuller.FockGoncharov.LocalSystem.GLocalSystem
import Mathlib.RepresentationTheory.Semisimple


noncomputable section

open LaurentPolynomial

/-- `X^a` is the highest term of `F`. Here `b` is a basis of the module `M` indexed by the
exponent vectors `a : I → ℤ`, for instance the Laurent monomials `X^a = ∏ X_i^(a i)` of a ring of
Laurent polynomials in the variables `X_i`. The monomial `X^a` occurs in `F` with nonzero
coefficient, and `c ≤ a` coordinatewise for every exponent `c` at which `F` has a nonzero
coefficient.

See more: fock-goncharov-cluster-ensembles p.39
Convention: stated for any module with a basis indexed by `I → ℤ`; the Laurent polynomials of the source are `AddMonoidAlgebra R (I → ℤ)` with its basis of monomials (`FockGoncharovQuantumSide.isHighestTerm_monomial_basis_iff`). -/
def Module.Basis.IsHighestTerm {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (b : Module.Basis (I → ℤ) R M) (F : M) (a : I → ℤ) : Prop :=
  a ∈ (b.repr F).support ∧ ∀ c ∈ (b.repr F).support, c ≤ a

namespace LinearMap.BilinForm.QuantumTorus

variable (R : Type*) [CommRing R] {Λ : Type*} [AddCommGroup Λ] {I : Type*} [Fintype I]

def monomialUnit (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (hB : ∀ a b, B b a = -B a b) (v : Λ) :
    (QuantumTorus R ω B)ˣ :=
  have hmul : ∀ a b, monomial R ω B a * monomial R ω B b =
      algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := fun a b => by
    simp only [monomial]
    rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
    exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)
  have h0 : monomial R ω B 0 = 1 :=
    Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)
  have hd : ∀ w, B w w = 0 := fun w => by have := hB w w; omega
  { val := monomial R ω B v
    inv := monomial R ω B (-v)
    val_inv := by
      simp only [hmul, add_neg_cancel, h0, map_neg, hd, neg_zero, zpow_zero, Units.val_one,
        map_one, one_mul]
    inv_val := by
      simp only [hmul, neg_add_cancel, h0, map_neg, LinearMap.neg_apply, hd, neg_zero, zpow_zero,
        Units.val_one, map_one, one_mul] }

def orderedMonomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (hB : ∀ a b, B b a = -B a b)
    (e : I → Λ) {n : ℕ} (o : I ≃ Fin n) (a : I → ℤ) : QuantumTorus R ω B :=
  algebraMap R _ ↑(ω ^ (-∑ i, ∑ j, if o i < o j then B (e i) (e j) * a i * a j else 0)) *
    (List.ofFn fun k : Fin n =>
      ((monomialUnit R ω B hB (e (o.symm k)) ^ a (o.symm k) : (QuantumTorus R ω B)ˣ) :
        QuantumTorus R ω B)).prod


@[simp] theorem val_monomialUnit (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ a b, B b a = -B a b) (v : Λ) :
    (monomialUnit R ω B hB v : QuantumTorus R ω B) = monomial R ω B v := rfl

end LinearMap.BilinForm.QuantumTorus

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

def orderedXMonomial (s : LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n) {n : ℕ} (o : I ≃ Fin n) (a : I → ℤ) :
    s.QuantumTorus D hD :=
  LinearMap.BilinForm.QuantumTorus.orderedMonomial ℤ[T;T⁻¹]
    LinearMap.BilinForm.QuantumTorus.formalQ (s.scaledForm D hD) (fun v w => by
      have h : (hD w v).choose = -(hD v w).choose := Int.cast_injective (α := ℚ) (by
        rw [Int.cast_neg, ← (hD w v).choose_spec, ← (hD v w).choose_spec, s.form_skew w v]
        ring)
      exact h) s.basis o a

end ClusterEnsemble.LatticeSeed
