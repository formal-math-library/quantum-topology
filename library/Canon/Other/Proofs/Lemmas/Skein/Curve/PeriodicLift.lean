import Canon.Other.Proofs.Lemmas.Skein.CircleLift
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.DiagramIsotopy

/-!
# Curves along which a map to the circle has a periodic logarithm

Having a periodic lift through the exponential under a continuous map to the circle is invariant
under isotopy of curves, and so is, for diagrams, the number of components with such a property.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- A loop of the circle has a continuous periodic lift to the line. -/
def HasPeriodicLift (g : ℝ → Circle) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ Function.Periodic θ 1 ∧ ∀ t, Circle.exp (θ t) = g t

/-- A uniformly moving loop has a periodic lift only if it does not turn. -/
lemma eq_zero_of_hasPeriodicLift {c : Circle} {k : ℤ}
    (h : HasPeriodicLift fun t => c * Circle.exp (2 * Real.pi * ((k : ℝ) * t))) : k = 0 := by
  obtain ⟨θ, hc, hp, hl⟩ := h
  have hd : ∀ t : ℝ, ∃ n : ℤ, θ t - θ 0 - 2 * Real.pi * (k * t) = n * (2 * Real.pi) := fun t => by
    have e : Circle.exp (θ t) = Circle.exp (θ 0 + 2 * Real.pi * (k * t)) := by
      rw [Circle.exp_add, hl, hl]; simp
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 e
    exact ⟨n, by linarith⟩
  have h1 := eq_of_forall_mem_two_pi_multiples (by fun_prop) hd 1 0
  have h2 : θ 1 = θ 0 := by simpa using hp 0
  have h3 : (k : ℝ) * (2 * Real.pi) = 0 := by rw [h2] at h1; linarith
  have : (k : ℝ) = 0 := (mul_eq_zero.1 h3).resolve_right (by positivity)
  exact_mod_cast this

namespace SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F] {π : F → Circle} {γ δ : SimpleClosedCurve I F}

/-- Whether a continuous map to the circle has a periodic logarithm along a curve is the same for
isotopic curves. -/
theorem IsIsotopic.hasPeriodicLift (hπ : Continuous π) (h : γ.IsIsotopic δ)
    (hδ : HasPeriodicLift fun t => π (δ t)) : HasPeriodicLift fun t => π (γ t) := by
  obtain ⟨Φ, hΦ, h0, h1⟩ := h
  obtain ⟨u, hu, hδu⟩ := exists_eq_reparam (γ := Φ 1) (δ := δ) h1.subset
  obtain ⟨θ, hc, hp, hl⟩ := hδ
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  obtain ⟨η, hη, hηp, hηl⟩ := exists_periodic_lift_of_homotopy
    (G := fun p => π ((Φ p.1).toFun p.2)) (hπ.comp hΦ.continuous)
    (fun s => (Φ s).periodic.comp π) (b := 1)
    ⟨fun t => θ (u t), hc.comp hu.contDiff.continuous, fun t => by
      show θ (u (t + 1)) = θ (u t)
      rw [hud t]
      simpa using hp.int_mul d (u t), fun t => by
      rw [hl]; exact congrArg π (congrFun hδu t)⟩ 0
  exact ⟨η, hη, hηp, fun t => (hηl t).trans (congrArg π (congrFun h0 t))⟩

/-- Isotopic curves have periodic logarithms for the same maps to the circle. -/
theorem IsIsotopic.hasPeriodicLift_iff (hπ : Continuous π) (h : γ.IsIsotopic δ) :
    (HasPeriodicLift fun t => π (γ t)) ↔ HasPeriodicLift fun t => π (δ t) :=
  ⟨h.symm.hasPeriodicLift hπ, h.hasPeriodicLift hπ⟩

end SimpleClosedCurve

namespace SimpleDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]

/-- For a property of curves invariant under isotopy, isotopic diagrams have equally many
components with it. -/
theorem IsIsotopic.card_components_eq {P : SimpleClosedCurve I F → Prop}
    (hP : ∀ γ δ : SimpleClosedCurve I F, γ.IsIsotopic δ → (P γ ↔ P δ)) {D D' : SimpleDiagram I F}
    (h : D.IsIsotopic D') :
    Nat.card {i // P (D.component i)} = Nat.card {j // P (D'.component j)} := by
  obtain ⟨Φ, hΦ, hd, h0, h1⟩ := h
  obtain ⟨e, he⟩ := SimpleClosedCurve.exists_equiv_of_iUnion_range_eq (hd 1) D'.disjoint h1
  exact Nat.card_congr (e.subtypeEquiv fun i => hP _ _ ⟨Φ i, hΦ i, h0 i, he i⟩)

end SimpleDiagram

end Canon
