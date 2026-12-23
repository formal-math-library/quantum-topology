import Canon.Lemmas.Topology.MappingTorus.Flow
import Canon.Lemmas.Topology.MappingTorus.Quotient
import Canon.Published3.Topology.SuspensionFlow

/-!
# Tests for the suspension flow of a mapping torus

The motion of the fibres, the first return to a fibre, the closed trajectories, and the homotopy
that carries the fibre once around the circle.
-/

namespace Published3.MappingTorus.SuspensionFlowSanity

open Set

variable {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ X)

/-- The flow turns the circle at constant speed, once in the time `1`. -/
theorem proj_suspensionFlow (t : ℝ) (y : MappingTorusB φ) :
    MappingTorusB.proj φ (suspensionFlow φ t y) =
      Circle.exp (2 * Real.pi * t) * MappingTorusB.proj φ y := by
  obtain ⟨⟨x, s⟩, rfl⟩ := MappingTorusB.mk_surjective φ y
  change MappingTorusB.proj φ (MappingTorusB.mk φ (x, s + t)) = _
  rw [MappingTorusB.proj_mk, MappingTorusB.proj_mk, ← Circle.exp_add]
  congr 1
  ring

/-- In the time `1` the point `φ x` of the fibre at the height `0` comes to the point `x`. -/
theorem suspensionFlow_one (x : X) :
    suspensionFlow φ 1 (MappingTorusB.mk φ (φ x, 0)) = MappingTorusB.mk φ (x, 0) :=
  (congrArg (fun r => MappingTorusB.mk φ (φ x, r)) (zero_add 1)).trans
    ((congrArg (fun r => MappingTorusB.mk φ (φ x, r)) (zero_add 1).symm).trans
      (MappingTorusB.mk_apply_add_one φ x 0))

/-- This is the first return: between the times `0` and `1` the trajectory is outside the fibre. -/
theorem suspensionFlow_notMem_fibre (x : X) {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    suspensionFlow φ t (MappingTorusB.mk φ (x, 0)) ∉ MappingTorusB.proj φ ⁻¹' {1} := by
  intro h
  rw [mem_preimage, proj_suspensionFlow, MappingTorusB.proj_mk, mul_zero, Circle.exp_zero, mul_one,
    mem_singleton_iff, Circle.exp_eq_one] at h
  obtain ⟨n, hn⟩ := h
  have hn' : t = n := by
    have := Real.pi_pos
    field_simp at hn
    linarith
  rw [hn'] at h₀ h₁
  have h2 : (0 : ℤ) < n := by exact_mod_cast h₀
  have h3 : n < (1 : ℤ) := by exact_mod_cast h₁
  omega

/-- The trajectory of the class of `(x, s)` closes up after the time `n` exactly when `x` is a fixed
point of `φⁿ`. -/
theorem suspensionFlow_natCast_eq_iff (n : ℕ) (x : X) (s : ℝ) :
    suspensionFlow φ n (MappingTorusB.mk φ (x, s)) = MappingTorusB.mk φ (x, s) ↔
      (φ ^ n) x = x := by
  change MappingTorusB.mk φ (x, s + n) = _ ↔ _
  rw [eq_comm, MappingTorusB.mk_eq_mk_iff]
  refine ⟨?_, fun h => ⟨n, Prod.ext ?_ ?_⟩⟩
  · rintro ⟨m, hm⟩
    have h1 := congrArg Prod.fst hm
    have h2 : (n : ℝ) = m := add_left_cancel (congrArg Prod.snd hm)
    have h3 : (n : ℤ) = m := by exact_mod_cast h2
    rw [← h3, zpow_natCast] at h1
    exact h1.symm
  · rw [zpow_natCast]
    exact h.symm
  · rw [Int.cast_natCast]

/-- Following the flow for the time `1` is a homotopy in the mapping torus from `φ`, followed by the
inclusion of the fibre, to the inclusion of the fibre. -/
theorem exists_homotopy (i : C(X, MappingTorusB φ)) (hi : ∀ x, i x = MappingTorusB.mk φ (x, 0)) :
    ∃ H : (i.comp (φ : C(X, X))).Homotopy i, ∀ t x,
      H (t, x) = suspensionFlow φ t (i (φ x)) :=
  ⟨{  toFun := fun p => suspensionFlow φ p.1 (i (φ p.2))
      continuous_toFun := (suspensionFlow φ).cont'.comp
        (by fun_prop : Continuous fun p : unitInterval × X => ((p.1 : ℝ), i (φ p.2)))
      map_zero_left := fun x => (suspensionFlow φ).map_zero_apply (i (φ x))
      map_one_left := fun x => by
        change suspensionFlow φ 1 (i (φ x)) = i x
        rw [hi, hi]
        exact suspensionFlow_one φ x }, fun _ _ => rfl⟩

/-- It is the translation flow of the mapping torus as a quotient of `X × ℝ`. -/
theorem flow_eq (t : ℝ) (y : MappingTorusB φ) :
    (MappingTorusB.isPresentation_mk φ).flow t y = suspensionFlow φ t y := by
  obtain ⟨a, rfl⟩ := MappingTorusB.mk_surjective φ y
  exact (MappingTorusB.isPresentation_mk φ).flow_apply t a

end Published3.MappingTorus.SuspensionFlowSanity
