/-
Loops over the periods of closed curves.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Surface.NormalCurve
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FreeHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops over periods

A homotopy of closed curves ties the loops over their periods along the track of the starting
point, and the loop over `n` periods is the `n`-th power of the loop over one.

* `NormalSurfaces.Conjugacy.homotopic_of_lift`: lifts to a simply connected space compare paths.
* `NormalSurfaces.Conjugacy.track_trans_eq`: the rectangle of a homotopy.
* `NormalSurfaces.Conjugacy.loop_trans_track`: the two loops of a homotopy and its track.
* `NormalSurfaces.Conjugacy.mk_eq_periodLoop_zpow`: powers.
* `NormalSurfaces.Conjugacy.loopHomotopic_const_of_periodLoop_eq_one`: trivial loops are null.
-/

open Function Topology
open scoped unitInterval
open FundamentalGroup (fromPath)

namespace NormalSurfaces.Conjugacy

variable {X : Type*} [TopologicalSpace X]

/-- Paths that lift to paths with the same ends in a simply connected space are homotopic. -/
theorem homotopic_of_lift {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] (f : C(E, X))
    {u v : X} {p q : Path u v} {a b : E} (P Q : Path a b) (hp : ∀ t, f (P t) = p t)
    (hq : ∀ t, f (Q t) = q t) : p.Homotopic q :=
  Path.Homotopic.of_forall_eq (fun t => (hp t).symm) (fun t => (hq t).symm)
    ((SimplyConnectedSpace.paths_homotopic P Q).map f)

/-- Round a rectangle of a homotopy the two ways give the same class. -/
theorem track_trans_eq {H : ℝ × ℝ → X} (hH : Continuous H) (τ : ℝ) {u v u' v' : X}
    (p : Path u v) (q : Path u' v') (r : Path u u') (r' : Path v v')
    (hp : ∀ t : I, p t = H (0, τ * t)) (hq : ∀ t : I, q t = H (1, τ * t))
    (hr : ∀ s : I, r s = H (s, 0)) (hr' : ∀ s : I, r' s = H (s, τ)) :
    (p.trans r').Homotopic (r.trans q) := by
  refine homotopic_of_lift ⟨H, hH⟩ ((Path.segment ((0 : ℝ), (0 : ℝ)) (0, τ)).trans
    (Path.segment (0, τ) (1, τ))) ((Path.segment (0, 0) (1, 0)).trans
      (Path.segment (1, 0) (1, τ))) (fun t => ?_) fun t => ?_
  · simp only [Path.trans_apply]
    split_ifs <;> simp [Path.segment_apply, AffineMap.lineMap_apply_module, hp, hr', mul_comm]
    ring_nf
  · simp only [Path.trans_apply]
    split_ifs <;> simp [Path.segment_apply, AffineMap.lineMap_apply_module, hq, hr, mul_comm]

/-- Round the square of a homotopy of closed curves: a loop followed by the track is the track
followed by the other loop. -/
theorem loop_trans_track {H : ℝ × ℝ → X} (hH : Continuous H)
    (hper : ∀ s t, H (s, t + 1) = H (s, t)) {u v : X} (ℓ : Path u u) (m : Path v v) (r : Path u v)
    (hℓ : ∀ t : I, ℓ t = H (0, t)) (hm : ∀ t : I, m t = H (1, t))
    (hr : ∀ s : I, r s = H (s, 0)) : (ℓ.trans r).Homotopic (r.trans m) :=
  track_trans_eq hH 1 ℓ m r r (fun t => by rw [one_mul]; exact hℓ t)
    (fun t => by rw [one_mul]; exact hm t) hr
    fun s => (hr s).trans (by simpa using (hper (s : ℝ) 0).symm)

variable {γ : ℝ → X}

/-- The loop of a closed curve over one period. -/
def periodLoop (hc : Continuous γ) (hp : Periodic γ 1) : Path (γ 0) (γ 0) :=
  ⟨⟨fun t => γ t, hc.comp continuous_subtype_val⟩, by simp, by simpa using hp 0⟩

/-- The loop over one period at the parameter `t`. -/
@[simp]
theorem periodLoop_apply (hc : Continuous γ) (hp : Periodic γ 1) (t : I) :
    periodLoop hc hp t = γ t :=
  rfl

/-- The loop over `n` periods is the power of the loop over one. -/
theorem mk_eq_periodLoop_zpow (hc : Continuous γ) (hp : Periodic γ 1) (n : ℤ)
    (q : Path (γ 0) (γ 0)) (hq : ∀ t : I, q t = γ (n * t)) :
    fromPath (Path.Homotopic.Quotient.mk q) =
      fromPath (Path.Homotopic.Quotient.mk (periodLoop hc hp)) ^ n := by
  have hint : ∀ (m : ℤ) t, γ (t + m) = γ t := fun m t => by simpa using hp.int_mul m t
  let ρ : ℤ → Path (γ 0) (γ 0) := fun m => ⟨⟨fun t => γ (m * t), by fun_prop⟩, by simp,
    by simpa using hint m 0⟩
  let φ : Multiplicative ℤ →* FundamentalGroup X (γ 0) :=
    MonoidHom.mk' (fun m => fromPath (Path.Homotopic.Quotient.mk (ρ m.toAdd))) fun a b => by
      show _ = (Path.Homotopic.Quotient.mk (ρ b.toAdd)).trans (.mk (ρ a.toAdd))
      rw [← Path.Homotopic.Quotient.mk_trans]
      refine Path.Homotopic.Quotient.eq.2 (homotopic_of_lift ⟨γ, hc⟩
        (Path.segment (0 : ℝ) (a.toAdd + b.toAdd))
        ((Path.segment 0 (b.toAdd : ℝ)).trans (Path.segment _ (a.toAdd + b.toAdd : ℝ)))
        (fun t => ?_) fun t => ?_)
      · simp [ρ, Path.segment_apply, AffineMap.lineMap_apply_module, mul_comm]
      · simp only [Path.trans_apply]
        split_ifs <;> simp [ρ, Path.segment_apply, AffineMap.lineMap_apply_module, mul_comm]
        exact (congrArg γ (by ring)).trans (hint b.toAdd _)
  have h1 : periodLoop hc hp = ρ 1 := by ext t; simp [ρ]
  have hn : q = ρ n := Path.ext (funext hq)
  rw [hn, h1]
  show φ (Multiplicative.ofAdd n) = φ (Multiplicative.ofAdd 1) ^ n
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- A closed curve with trivial loop is freely homotopic to a point. -/
theorem loopHomotopic_const_of_periodLoop_eq_one (hc : Continuous γ) (hp : Periodic γ 1)
    (h : fromPath (Path.Homotopic.Quotient.mk (periodLoop hc hp)) = 1) :
    Surface.LoopHomotopic γ fun _ => γ 0 := by
  have h₀ : Canon.LoopRepresents γ (1 : FundamentalGroup X (γ 0)) := by
    refine ⟨periodLoop hc hp, Path.refl _, fun _ => rfl, ?_⟩
    rw [← h]
    simp [Path.Homotopic.Quotient.mk_trans]
  have h₁ : Canon.LoopRepresents (fun _ => γ 0) (1 : FundamentalGroup X (γ 0)) :=
    ⟨Path.refl _, Path.refl _, fun _ => rfl, by simp; rfl⟩
  obtain ⟨H, hper, hH₀, hH₁⟩ := h₀.exists_homotopy h₁ hp fun _ => rfl
  exact ⟨H, H.continuous, hH₀ 0 le_rfl, hH₁ 1 le_rfl, hper⟩

end NormalSurfaces.Conjugacy
