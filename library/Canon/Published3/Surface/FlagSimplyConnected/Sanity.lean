/-
Tests for simply connected surfaces given by flags.
-/
import Canon.Published3.Surface.FlagSimplyConnected
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coxeter.Basic

/-!
# Tests for `Published3.IsFlagSimplyConnected`

* A simply connected surface has no coverings but the trivial ones, and it is orientable.
* The surfaces on which a Coxeter group with three generators acts freely and transitively on the
  flags are simply connected: the spheres of the Platonic solids and the regular tilings of the
  plane.
* The projective plane and the torus are not simply connected.
* The names of the flags do not matter.
-/

namespace Published3

namespace FlagSimplyConnectedSanity

open FreeGroup

variable {Φ Ψ : Type*} {r : Fin 3 → Equiv.Perm Φ} {r' : Fin 3 → Equiv.Perm Ψ}

/-- A map of flags that respects the switches respects the walks. -/
theorem map_lift {π : Ψ → Φ} (hπ : ∀ k y, π (r' k y) = r k (π y)) (w : FreeGroup (Fin 3)) (y : Ψ) :
    π (lift r' w y) = lift r w (π y) := by
  induction w using FreeGroup.induction_on generalizing y with
  | C1 => simp
  | of k => simp [hπ]
  | inv_of k _ =>
    rw [_root_.map_inv, _root_.map_inv, lift_apply_of, lift_apply_of, Equiv.Perm.eq_inv_iff_eq,
      ← hπ]
    exact congrArg π ((r' k).apply_symm_apply y)
  | mul v w hv hw =>
    rw [_root_.map_mul, _root_.map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hv, hw]

/-- Property. A simply connected surface has no coverings but the trivial ones: closed walks lift to
closed walks.  The map `π` of flags is a covering when it respects the switches and the walks around
one vertex, edge or face lift to closed walks. -/
theorem lift_closed (h : IsFlagSimplyConnected r) {π : Ψ → Φ} (hπ : ∀ k y, π (r' k y) = r k (π y))
    (hc : ∀ i j n y, ((r i * r j) ^ n : Equiv.Perm Φ) (π y) = π y →
      ((r' i * r' j) ^ n : Equiv.Perm Ψ) y = y) (w : FreeGroup (Fin 3)) (y : Ψ)
    (hw : lift r w (π y) = π y) : lift r' w y = y := by
  have h1 := h (π y) w hw
  clear hw
  induction h1 using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨hg, u, i, j, n, rfl⟩ := hg
    simp only [_root_.map_mul, _root_.map_inv, _root_.map_pow, lift_apply_of, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_eq_iff_eq] at hg ⊢
    exact hc i j n _ (by rw [map_lift hπ]; exact hg)
  | one => simp
  | mul a b _ _ ha hb => rw [_root_.map_mul, Equiv.Perm.mul_apply, hb, ha]
  | inv a _ ha => rw [_root_.map_inv, Equiv.Perm.inv_eq_iff_eq, ha]

/-- Property. A simply connected surface is orientable: the number of the switches in a closed walk
is even. -/
theorem even_of_closed (h : IsFlagSimplyConnected r) (w : FreeGroup (Fin 3)) (x : Φ)
    (hw : lift r w x = x) : lift (fun _ => (-1 : ℤˣ)) w = 1 := by
  have h1 := h x w hw
  clear hw
  induction h1 using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨-, u, i, j, n, rfl⟩ := hg
    simp
  | one => simp
  | mul a b _ _ ha hb => rw [_root_.map_mul, hb, ha, one_mul]
  | inv a _ ha => rw [_root_.map_inv, ha, inv_one]

/-- Property. The names of the flags do not matter. -/
theorem of_equiv (e : Ψ ≃ Φ) (he : ∀ k y, e (r' k y) = r k (e y)) (h : IsFlagSimplyConnected r) :
    IsFlagSimplyConnected r' := by
  have h1 (w : FreeGroup (Fin 3)) (y : Ψ) : lift r w (e y) = e y ↔ lift r' w y = y := by
    rw [← map_lift he, e.apply_eq_iff_eq]
  intro y w hw
  simpa only [h1] using h (e y) w ((h1 w y).2 hw)

/-- Example. A Coxeter group with three generators, as the set of flags, with the switches that
multiply by the generators, is a simply connected surface.  These are the sphere with the tilings of
the Platonic solids, and the plane with its regular tilings. -/
theorem coxeter (M : CoxeterMatrix (Fin 3)) :
    IsFlagSimplyConnected fun k => Equiv.mulLeft (M.simple k) := by
  have h1 (w : FreeGroup (Fin 3)) (x : M.Group) :
      lift (fun k => Equiv.mulLeft (M.simple k)) w x = x ↔
        w ∈ Subgroup.normalClosure M.relationsSet := by
    have e1 : lift (fun k => Equiv.mulLeft (M.simple k)) =
        (MulAction.toPermHom M.Group M.Group).comp (lift M.simple) := by ext; simp
    have e2 : lift M.simple = QuotientGroup.mk' (Subgroup.normalClosure M.relationsSet) := by
      ext; simp; rfl
    rw [e1, e2]
    exact mul_eq_right.trans (QuotientGroup.eq_one_iff w)
  intro x w hw
  refine Subgroup.closure_mono ?_ ((h1 w x).1 hw)
  intro g hg
  refine ⟨(h1 g x).2 (Subgroup.subset_closure hg), ?_⟩
  obtain ⟨-, ⟨⟨i, j⟩, rfl⟩, hg⟩ := Group.mem_conjugatesOfSet_iff.1 hg
  obtain ⟨u, rfl⟩ := isConj_iff.1 hg
  exact ⟨u⁻¹, i, j, M i j, by rw [inv_inv]; rfl⟩

/-- Example. The projective plane, with one vertex, one edge and one face, is not simply connected.
-/
theorem not_projectivePlane :
    ¬ IsFlagSimplyConnected (Φ := ZMod 2 × ZMod 2)
      ![Equiv.addLeft (1, 0), Equiv.addLeft (1, 1), Equiv.addLeft (0, 1)] := by
  intro h
  have h1 := even_of_closed h (of 0 * of 1 * of 2) 0 (by decide)
  revert h1
  decide

/-- The torus glued from a square, with one vertex, two edges and one face: the switches of its
eight flags. -/
def torusSwitch : Fin 3 → Equiv.Perm (ZMod 2 × ZMod 2 × ZMod 2) :=
  ![Equiv.addLeft (1, 0, 0), ⟨fun x => (x.2.1, x.1, x.2.2 + 1), fun x => (x.2.1, x.1, x.2.2 + 1),
    by decide, by decide⟩, Equiv.addLeft (0, 1, 0)]

/-- Example. The torus is not simply connected. -/
theorem not_torus : ¬ IsFlagSimplyConnected torusSwitch := by
  intro h
  let r' : Fin 3 → Equiv.Perm ((ZMod 2 × ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2) :=
    ![(torusSwitch 0).prodCongr (Equiv.addLeft (1, 0)),
      (torusSwitch 1).prodCongr (Equiv.prodComm _ _), (torusSwitch 2).prodCongr (Equiv.refl _)]
  have h4 : ∀ i j, (torusSwitch i * torusSwitch j) ^ 4 = 1 ∧ (r' i * r' j) ^ 4 = 1 := by decide
  have h5 : ∀ (i j : Fin 3) (m : Fin 4) (y : (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 2 × ZMod 2),
      ((torusSwitch i * torusSwitch j) ^ (m : ℕ)) y.1 = y.1 → ((r' i * r' j) ^ (m : ℕ)) y = y := by
    decide
  have h1 := lift_closed (r' := r') h (π := Prod.fst) (by decide) (fun i j n => by
    rw [← Nat.div_add_mod n 4, pow_add, pow_add, pow_mul, pow_mul, (h4 i j).1, (h4 i j).2, one_pow,
      one_pow, one_mul, one_mul]
    exact h5 i j ⟨n % 4, Nat.mod_lt n four_pos⟩) (of 0 * of 1 * of 2 * of 1) 0 (by decide)
  revert h1
  decide

end FlagSimplyConnectedSanity

end Published3
