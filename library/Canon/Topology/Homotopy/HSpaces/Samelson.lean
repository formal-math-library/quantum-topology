import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Data.ENat.Lattice
import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.Constructions.SmashProduct


universe u v w

open ContinuousMap unitInterval Set

namespace HSpace

variable {X : Type u} [TopologicalSpace X] [HSpace X]
variable {J : Type v} {K : Type w} [TopologicalSpace J] [TopologicalSpace K]

def commutatorMap (χ : C(X, X)) : C(X × X, X) :=
  hmul.comp (ContinuousMap.prodMk hmul (hmul.comp (χ.prodMap χ)))

def samelsonMap (χ : C(X, X)) (f : C(J, X)) (g : C(K, X)) : C(J × K, X) :=
  (commutatorMap χ).comp (f.prodMap g)

def IsSamelsonProduct (χ : C(X, X)) (j₀ : J) (k₀ : K) (f : C(J, X)) (g : C(K, X))
    (h : C(SmashProduct j₀ k₀, X)) : Prop :=
  f j₀ = e ∧ g k₀ = e ∧ h (SmashProduct.base j₀ k₀) = e ∧
    (h.comp ⟨fun p => SmashProduct.mk j₀ k₀ p.1 p.2, continuous_quot_mk⟩).HomotopicRel
      (samelsonMap χ f g) {(j₀, k₀)}

end HSpace

namespace Path

variable {X : Type u} [TopologicalSpace X]
variable {J : Type v} {K : Type w} [TopologicalSpace J] [TopologicalSpace K]

def loopInverse (x : X) : C(Path x x, Path x x) :=
  ⟨Path.symm, Path.continuous_symm⟩

def IsSamelsonProduct (x : X) (j₀ : J) (k₀ : K) (f : C(J, Path x x)) (g : C(K, Path x x))
    (h : C(SmashProduct j₀ k₀, Path x x)) : Prop :=
  HSpace.IsSamelsonProduct (loopInverse x) j₀ k₀ f g h

end Path

namespace Topology

variable {X : Type u} [TopologicalSpace X]

def fatWedge (x₀ : X) (k : ℕ) : Set (Fin k → X) :=
  {y | ∃ i, y i = x₀}

def HasLSCategoryLT (x₀ : X) (k : ℕ) : Prop :=
  ∃ H : C(I × X, Fin k → X), (∀ x, H (0, x) = fun _ => x) ∧
    (∀ x, H (1, x) ∈ fatWedge x₀ k) ∧ ∀ t, H (t, x₀) ∈ fatWedge x₀ k

noncomputable def lsCategory (x₀ : X) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasLSCategoryLT x₀ (k + 1)), (k : ℕ∞)

open RelCWComplex in
structure CWSpace.Stratification (X : Type u) [TopologicalSpace X] [CWSpace X] (k : ℕ) where
  stratum : ℕ → Subcomplex (univ : Set X)
  monotone : Monotone stratum
  exists_stratum_zero_eq : ∃ x, (stratum 0 : Set X) = {x}
  cellFrontier_subset : ∀ j, 0 < j → ∀ (n : ℕ) (i : cell (univ : Set X) n),
    openCell n i ⊆ stratum j → cellFrontier n i ⊆ stratum (j - 1)
  stratum_eq_univ : (stratum k : Set X) = univ

end Topology
