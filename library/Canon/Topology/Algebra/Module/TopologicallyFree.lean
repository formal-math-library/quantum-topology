import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

open Filter

universe u v w

noncomputable section

variable {k : Type u} [Field k]

def PowerSeriesModule (k : Type u) (A : Type v) [Field k] [AddCommGroup A] [Module k A] :
    Type v :=
  HahnModule ℕ k A

namespace PowerSeriesModule

variable (A : Type v) [AddCommGroup A] [Module k A]

instance : AddCommGroup (PowerSeriesModule k A) :=
  inferInstanceAs (AddCommGroup (HahnModule ℕ k A))

instance : Module (PowerSeries k) (PowerSeriesModule k A) :=
  letI : Module (HahnSeries ℕ k) (PowerSeriesModule k A) :=
    inferInstanceAs (Module (HahnSeries ℕ k) (HahnModule ℕ k A))
  Module.compHom _ (HahnSeries.ofPowerSeries ℕ k)

variable {A}

def coeff (n : ℕ) (x : PowerSeriesModule k A) : A :=
  ((HahnModule.of k).symm x).coeff n

def const (a : A) : PowerSeriesModule k A :=
  HahnModule.of k (HahnSeries.single 0 a)

end PowerSeriesModule

namespace PowerSeries

variable (k)

def IsZeroConvergent {V : Type v} [AddCommGroup V] [Module (PowerSeries k) V] {I : Type w}
    (x : I → V) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in cofinite,
    x i ∈ (Ideal.span {(X : PowerSeries k)} ^ n • ⊤ : Submodule (PowerSeries k) V)

def zeroConvergentSubmodule (I : Type w) : Submodule (PowerSeries k) (I → PowerSeries k) where
  carrier := {x | IsZeroConvergent k x}
  zero_mem' := show IsZeroConvergent k _ from fun _ =>
    Eventually.of_forall fun _ => Submodule.zero_mem _
  add_mem' {x y} (hx : IsZeroConvergent k x) (hy : IsZeroConvergent k y) :=
    show IsZeroConvergent k _ from fun n =>
      ((hx n).and (hy n)).mono fun _ h => Submodule.add_mem _ h.1 h.2
  smul_mem' c x (hx : IsZeroConvergent k x) := show IsZeroConvergent k _ from fun n =>
    (hx n).mono fun _ h => Submodule.smul_mem _ c h

variable {k}

def kroneckerDelta {I : Type w} [DecidableEq I] (j : I) : zeroConvergentSubmodule k I :=
  ⟨Pi.single j 1, fun _ => (eventually_cofinite_ne j).mono fun i h => by
    rw [Pi.single_eq_of_ne h]
    exact Submodule.zero_mem _⟩

variable {V : Type v} [AddCommGroup V] [Module (PowerSeries k) V]

def basisOfZeroConvergent {I : Type w} [DecidableEq I]
    (f : zeroConvergentSubmodule k I ≃ₗ[PowerSeries k] V) (i : I) : V :=
  f (kroneckerDelta i)

def coordinates {I : Type w} (f : zeroConvergentSubmodule k I ≃ₗ[PowerSeries k] V) (x : V) :
    I → PowerSeries k :=
  (f.symm x : I → PowerSeries k)

def formalBasis {I : Type w} [DecidableEq I] (f : (I → PowerSeries k) ≃ₗ[PowerSeries k] V)
    (i : I) : V :=
  f (Pi.single i 1)

end PowerSeries

namespace Module

variable (k) (V : Type v) [AddCommGroup V] [Module (PowerSeries k) V]

def TopologicallyFree : Prop :=
  ∃ (A : Type v) (_ : AddCommGroup A) (_ : Module k A),
    Nonempty (PowerSeriesModule k A ≃ₗ[PowerSeries k] V)

def FormalSeries : Prop :=
  ∃ (I : Type) (_ : Countable I), Nonempty ((I → PowerSeries k) ≃ₗ[PowerSeries k] V)

variable {k V}

def IsTopologicalBasis {ι : Type w} (e : ι → V) : Prop :=
  ∃ (A : Type v) (_ : AddCommGroup A) (_ : Module k A) (b : Basis ι k A)
    (f : PowerSeriesModule k A ≃ₗ[PowerSeries k] V), ∀ i, f (PowerSeriesModule.const (b i)) = e i

variable (k V)

def topologicalRank : Cardinal.{v} :=
  sInf {c | ∃ (ι : Type v) (e : ι → V), IsTopologicalBasis (k := k) e ∧ Cardinal.mk ι = c}

end Module

namespace Submodule

variable {V : Type v} [AddCommGroup V] [Module (PowerSeries k) V]

def topologicalCompletion (W : Submodule (PowerSeries k) V) : Submodule (PowerSeries k) V :=
  (LinearMap.range
      (AdicCompletion.map (Ideal.span {(PowerSeries.X : PowerSeries k)}) W.subtype)).restrictScalars
    (PowerSeries k) |>.comap (AdicCompletion.of (Ideal.span {(PowerSeries.X : PowerSeries k)}) V)

def rescaled {I : Type w} (e : I → V) (a : I → PowerSeries k) : Submodule (PowerSeries k) V :=
  (span (PowerSeries k) (Set.range fun i => a i • e i)).topologicalCompletion

def rescaledClosure {I : Type w} (e : I → V) (a : I → PowerSeries k) : Set V :=
  @closure V ((Ideal.span {(PowerSeries.X : PowerSeries k)}).adicModuleTopology V)
    ((rescaled e a : Submodule (PowerSeries k) V) : Set V)

end Submodule
