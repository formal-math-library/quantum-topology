import Canon.Other.Proofs.Lemmas.Topology.GaugeMonodromy
import Canon.Other.Proofs.Lemmas.Topology.TileCocycle

/-!
# Potentials of local gauges

A potential of a family of local gauges is a function on the whole space that differs from each
gauge by a locally constant left factor. Two potentials on a preconnected space differ by a
constant one, and gauges and potentials pull back along continuous maps.

## Main definitions

* `Canon.LocalGauges.IsPotential`: potentials;
* `Canon.LocalGauges.comap`: the pullback of local gauges.
-/

noncomputable section

open Topology Filter Set

namespace Canon.LocalGauges

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {G : Type*} [Group G] {ι : Type*} (L : LocalGauges X G ι)

/-- A function that differs from every gauge by a locally constant left factor. -/
def IsPotential (s : X → G) : Prop :=
  ∀ i, ∀ x ∈ L.baseSet i, ∀ᶠ y in 𝓝 x, s y * (L.gauge i y)⁻¹ = s x * (L.gauge i x)⁻¹

/-- The pullback of local gauges along a continuous map. -/
def comap (f : C(Y, X)) : LocalGauges Y G ι where
  baseSet i := f ⁻¹' L.baseSet i
  isOpen_baseSet i := (L.isOpen_baseSet i).preimage f.continuous
  exists_mem y := L.exists_mem (f y)
  gauge i y := L.gauge i (f y)
  eventually_eq i j y hy := f.continuous.continuousAt.eventually (L.eventually_eq i j (f y) hy)

variable {L}

/-- It suffices to compare a potential with one gauge about each point. -/
theorem IsPotential.of_exists {s : X → G} (h : ∀ x, ∃ i, x ∈ L.baseSet i ∧
    ∀ᶠ y in 𝓝 x, s y * (L.gauge i y)⁻¹ = s x * (L.gauge i x)⁻¹) : L.IsPotential s := by
  intro j x hj
  obtain ⟨i, hi, hs⟩ := h x
  filter_upwards [hs, L.eventually_eq i j x ⟨hi, hj⟩] with y hy hg
  rw [← inv_mul_cancel_right (s y) (L.gauge i y), hy, mul_assoc (s x * _), hg, ← mul_assoc,
    inv_mul_cancel_right]

/-- A potential pulls back to a potential. -/
theorem IsPotential.comap {s : X → G} (h : L.IsPotential s) (f : C(Y, X)) :
    (L.comap f).IsPotential fun y => s (f y) := fun i y hy =>
  f.continuous.continuousAt.eventually (h i (f y) hy)

/-- A potential of a pullback pulls back further. -/
theorem IsPotential.comp {f : C(Y, X)} {s : Y → G} (h : (L.comap f).IsPotential s)
    (g : C(Z, Y)) : (L.comap (f.comp g)).IsPotential fun z => s (g z) := fun i z hz =>
  g.continuous.continuousAt.eventually (h i (g z) hz)

/-- Two potentials on a preconnected space differ by a constant left factor. -/
theorem IsPotential.eq_mul [PreconnectedSpace X] {s t : X → G} (hs : L.IsPotential s)
    (ht : L.IsPotential t) (x₀ x : X) : t x = t x₀ * (s x₀)⁻¹ * s x := by
  have hc : IsLocallyConstant fun x => t x * (s x)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
    obtain ⟨i, hi⟩ := L.exists_mem x
    filter_upwards [hs i x hi, ht i x hi] with y h₁ h₂
    have e : ∀ a b c : G, a * b⁻¹ = a * c⁻¹ * (b * c⁻¹)⁻¹ := fun a b c => by simp [mul_assoc]
    rw [e (t y) (s y) (L.gauge i y), e (t x) (s x) (L.gauge i x), h₁, h₂]
  have := hc.apply_eq_of_preconnectedSpace x x₀
  rw [← this, inv_mul_cancel_right]

end Canon.LocalGauges
