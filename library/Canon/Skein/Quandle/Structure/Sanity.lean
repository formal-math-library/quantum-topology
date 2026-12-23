import Canon.Skein.Quandle.Structure
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Defs

open Quandles

namespace Quandle

/-- The element `i` of the trivial quandle `T_n = Trivial (Fin n)`. -/
private def trivialElem {n : ℕ} (i : Fin n) : Trivial (Fin n) := i

/-- The element of the dihedral quandle `R_n` with residue `a`. -/
private def dihedralElem {n : ℕ} (a : ZMod n) : Dihedral n := a

/-- The residue in `ZMod n` of an element of the dihedral quandle `R_n`. -/
private def dihedralRes {n : ℕ} (a : Dihedral n) : ZMod n := a

/-- In a nonempty trivial quandle every `S_x` is the identity, so `S_X = {id}`.
Catalogue: qt-def-s-x-the-set-generating-the-inner-automorphism-group. -/
theorem innerGenerators_trivial (X : Type*) [Nonempty X] :
    innerGenerators (Trivial X) = {1} := by
  ext σ
  rw [innerGenerators, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl⟩; exact Equiv.ext fun _ => rfl
  · rintro rfl
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x, Equiv.ext fun _ => rfl⟩

/-- For the empty quandle `T_0`, `S_X` is empty (it does not contain the identity).
Catalogue: qt-def-s-x-the-set-generating-the-inner-automorphism-group. -/
theorem innerGenerators_trivial_fin_zero : innerGenerators (Trivial (Fin 0)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, _⟩ => Fin.elim0 x

/-- Non-instance: the identity is not one of the `S_x` of `R_3` (each `S_x` moves `x + 1`).
Catalogue: qt-def-s-x-the-set-generating-the-inner-automorphism-group. -/
theorem one_not_mem_innerGenerators_dihedral_three :
    (1 : Equiv.Perm (Dihedral 3)) ∉ innerGenerators (Dihedral 3) := by
  rintro ⟨x, hx⟩
  have key : ∀ a : ZMod 3, 2 * a - (a + 1) ≠ a + 1 := by decide
  exact key (dihedralRes x) (Equiv.congr_fun hx (dihedralElem (dihedralRes x + 1)))

/-- The inner automorphism group of a trivial quandle is trivial (not the full symmetric group).
Catalogue: qt-def-inner-automorphism-group-of-a-quandle. -/
theorem innerAutGroup_trivial (X : Type*) : innerAutGroup (Trivial X) = ⊥ := by
  refine le_bot_iff.mp ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨x, rfl⟩
  exact Subgroup.mem_bot.mpr (Equiv.ext fun _ => rfl)

/-- `Inn(R_3)` is the whole symmetric group `S_3`: each transposition is some `S_x`.
Catalogue: qt-def-inner-automorphism-group-of-a-quandle. -/
theorem innerAutGroup_dihedral_three : innerAutGroup (Dihedral 3) = ⊤ := by
  let _ : DecidableEq (Dihedral 3) := inferInstanceAs (DecidableEq (ZMod 3))
  have _ : Finite (Dihedral 3) := inferInstanceAs (Finite (ZMod 3))
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
  refine Subgroup.closure_mono ?_
  rintro σ ⟨a, b, hab, rfl⟩
  have key : ∀ a b c : ZMod 3, a ≠ b → 2 * (2 * (a + b)) - c = Equiv.swap a b c := by decide
  exact Set.mem_range.mpr
    ⟨dihedralElem (2 * (dihedralRes a + dihedralRes b)), Equiv.ext fun c => key a b c hab⟩

/-- In a trivial quandle every orbit is a single point.
Catalogue: qt-def-orbit-of-a-quandle. -/
theorem orbit_trivial {X : Type*} (x : Trivial X) : orbit x = {x} := by
  ext y
  rw [orbit, MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    have hg : (g : Equiv.Perm (Trivial X)) = 1 :=
      Subgroup.mem_bot.mp ((innerAutGroup_trivial X).le g.2)
    rw [Subgroup.smul_def, hg, one_smul]
  · rintro rfl; exact ⟨1, one_smul _ _⟩

/-- `R_3` has a single orbit: `S_{2(x+y)}` sends `x` to `y`.
Catalogue: qt-def-orbit-of-a-quandle. -/
theorem orbit_dihedral_three (x : Dihedral 3) : orbit x = Set.univ := by
  refine Set.eq_univ_of_forall fun y => MulAction.mem_orbit_iff.mpr ?_
  have key : ∀ a b : ZMod 3, 2 * (2 * (a + b)) - a = b := by decide
  exact ⟨⟨Rack.act' (dihedralElem (2 * (dihedralRes x + dihedralRes y))),
    Subgroup.subset_closure ⟨_, rfl⟩⟩, key x y⟩

/-- Non-instance: in `R_4` the orbit of `0` does not contain `1`: every `S_x` (`y ↦ 2x - y`), hence
every inner automorphism, preserves the parity of residues mod 4, so `R_4` has two orbits.
Catalogue: qt-def-orbit-of-a-quandle. -/
theorem one_not_mem_orbit_dihedral_four :
    dihedralElem (1 : ZMod 4) ∉ orbit (dihedralElem (0 : ZMod 4)) := by
  have key : ∀ g ∈ Subgroup.closure (innerGenerators (Dihedral 4)), ∀ b : Dihedral 4,
      2 * dihedralRes (g b) = 2 * dihedralRes b := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem σ hσ =>
      obtain ⟨x, rfl⟩ := hσ
      have k : ∀ a b : ZMod 4, 2 * (2 * a - b) = 2 * b := by decide
      exact fun b => k x b
    | one => exact fun _ => rfl
    | mul σ τ _ _ hσ hτ => exact fun b => (hσ (τ b)).trans (hτ b)
    | inv σ _ hσ =>
      intro b
      have h := hσ (σ.symm b)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
  intro h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  have h2 : 2 * dihedralRes (g • dihedralElem (0 : ZMod 4)) =
      2 * dihedralRes (dihedralElem (0 : ZMod 4)) := key g g.2 _
  rw [hg] at h2
  exact (by decide : ¬ ((2 : ZMod 4) * 1 = 2 * 0)) h2

/-- The trivial quandle of order 1 is connected.
Catalogue: qt-def-connected-quandle. -/
theorem isConnected_trivial_fin_one : IsConnected (Trivial (Fin 1)) :=
  ⟨⟨trivialElem 0⟩, ⟨fun x y => ⟨1, by rw [one_smul]; exact Subsingleton.elim (α := Fin 1) x y⟩⟩⟩

/-- The trivial quandle of order 2 is not connected (its orbits are the two points).
Catalogue: qt-def-connected-quandle. -/
theorem not_isConnected_trivial_fin_two : ¬ IsConnected (Trivial (Fin 2)) := by
  rintro ⟨_, h⟩
  obtain ⟨g, hg⟩ := h.1 (trivialElem 0) (trivialElem 1)
  have hmem : trivialElem 1 ∈ orbit (trivialElem (0 : Fin 2)) :=
    MulAction.mem_orbit_iff.mpr ⟨g, hg⟩
  rw [orbit_trivial, Set.mem_singleton_iff] at hmem
  exact (by decide : ¬ ((1 : Fin 2) = 0)) hmem

/-- Degenerate: the empty quandle has no orbit, so it is not connected.
Catalogue: qt-def-connected-quandle. -/
theorem not_isConnected_trivial_fin_zero : ¬ IsConnected (Trivial (Fin 0)) :=
  fun ⟨⟨x⟩, _⟩ => Fin.elim0 x

/-- The dihedral quandle `R_3` is connected.
Catalogue: qt-def-connected-quandle. -/
theorem isConnected_dihedral_three : IsConnected (Dihedral 3) :=
  ⟨⟨dihedralElem 0⟩, ⟨fun x y =>
    MulAction.mem_orbit_iff.mp
      (show y ∈ orbit x by rw [orbit_dihedral_three]; exact Set.mem_univ y)⟩⟩

/-- The one-element quandle is (vacuously) simple.
Catalogue: qt-def-simple-quandle. -/
theorem isSimple_trivial_fin_one : IsSimple (Trivial (Fin 1)) :=
  fun _ _ _ _ => Or.inl fun a b _ => Subsingleton.elim (α := Fin 1) a b

/-- The dihedral quandle `R_3` is simple: identifying two points identifies the third.
Catalogue: qt-def-simple-quandle. -/
theorem isSimple_dihedral_three : IsSimple (Dihedral 3) := by
  intro Q' _ f hf
  by_cases hinj : Function.Injective f
  · exact Or.inl hinj
  · right
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hinj
    have key : ∀ a b z : ZMod 3, a ≠ b → z = a ∨ z = b ∨ z = 2 * a - b := by decide
    have hc : f (a ◃ b) = f a := by rw [f.map_act, hab, Quandle.fix]
    have hall : ∀ z : Dihedral 3, f z = f a := fun z => by
      rcases key a b z hne with h | h | h
      · rw [show z = a from h]
      · rw [show z = b from h, hab]
      · rw [show z = a ◃ b from h, hc]
    exact ⟨fun y₁ y₂ => by
      obtain ⟨z₁, rfl⟩ := hf y₁
      obtain ⟨z₂, rfl⟩ := hf y₂
      rw [hall z₁, hall z₂]⟩

/-- Non-instance: `T_3` is not simple: collapsing two of its points is a surjection onto `T_2`
that is neither injective nor onto a one-element quandle.
Catalogue: qt-def-simple-quandle. -/
theorem not_isSimple_trivial_fin_three : ¬ IsSimple (Trivial (Fin 3)) := by
  intro h
  let f : Trivial (Fin 3) →◃ Trivial (Fin 2) :=
    ⟨fun i : Fin 3 => (if i = 0 then 0 else 1 : Fin 2), rfl⟩
  have hsurj : ∀ y : Fin 2, ∃ x : Fin 3, (if x = 0 then 0 else 1 : Fin 2) = y := by decide
  rcases h _ f hsurj with hi | hs
  · exact (by decide : ¬ ((1 : Fin 3) = 2)) (@hi (trivialElem 1) (trivialElem 2) rfl)
  · exact (by decide : ¬ ((0 : Fin 2) = 1)) (hs.elim (trivialElem 0) (trivialElem 1))

/-- Agreement: Mathlib's `Rack.act' x`, the permutation `y ↦ x ◃ y` (`Shelf.act`),
is the source's map `S_x : X → X`, `S_x(y) = y ∗ x`.
Catalogue: qt-def-the-map-s-x-associated-to-an-element-of-a-quandle. -/
theorem act'_eq_rightAct {X : Type*} [Quandle X] (x : X) :
    (⇑(Rack.act' x) = fun y => y ∗ x) ∧ ⇑(Rack.act' x) = Shelf.act x :=
  ⟨funext fun y => Rack.act'_apply x y, funext fun y => Rack.act'_apply x y⟩

end Quandle
