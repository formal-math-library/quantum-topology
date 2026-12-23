import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Canon.Topology.Algebra.HuberRing

open Filter Topology

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

def MvPowerSeries.CoeffsTendstoZero {σ : Type*} (f : MvPowerSeries σ A) : Prop :=
  Tendsto (fun m : σ →₀ ℕ => MvPowerSeries.coeff m f) cofinite (𝓝 0)

variable (A) in
class IsStronglyNoetherianTateRing : Prop extends IsTateRing A where
  exists_isNoetherianRing_restricted : ∀ n : ℕ, ∃ R : Subring (MvPowerSeries (Fin n) A),
    (R : Set (MvPowerSeries (Fin n) A)) = {f | f.CoeffsTendstoZero} ∧ IsNoetherianRing R
