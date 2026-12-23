/-
Tests for simple ideals of Lie superalgebras.
-/
import Canon.Published2.LieSuper.SimpleIdeal
import Canon.Lemmas.Links2.LieSuper.RotationCurrent
import Canon.LieSuper.DirectSum.Sanity

/-!
# Tests for simple ideals

The simple ideals of a direct sum of simple Lie superalgebras include its factors, the whole
algebra is a simple ideal of itself exactly when it is simple, and for an ordinary Lie algebra the
notion is the one of Mathlib.  A simple ideal is a minimal ideal that is not abelian, but not
conversely: the rotation algebra with an odd parameter is an ideal of this kind that is not
simple.
-/

namespace Published2.LieSuper.SimpleIdealSanity

open LieSuperalgebraB LieSuperalgebraB.Sanity LieSuperalgebraB.DirectSumSanity

section General

variable {R : Type*} {L : Type*} {V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module R V]

/-- An ideal isomorphic to a Lie superalgebra `s` is a simple ideal exactly when `s` is simple. -/
theorem isSimpleIdeal_iff_of_isIsomorphic {g : LieSuperalgebraB R L} {I : Submodule R L}
    (h : g.IsIdeal I) {s : LieSuperalgebraB R V} (e : (ofIdeal g h).IsIsomorphic s) :
    IsSimpleIdeal g I ↔ s.IsSimple :=
  ⟨fun ⟨_, hI⟩ => IsIsomorphic.isSimple (IsIsomorphic.symm e) hI,
    fun hs => ⟨h, IsIsomorphic.isSimple e hs⟩⟩

/-- A Lie superalgebra is a simple ideal of itself exactly when it is simple. -/
theorem isSimpleIdeal_top_iff (g : LieSuperalgebraB R L) : IsSimpleIdeal g ⊤ ↔ g.IsSimple :=
  isSimpleIdeal_iff_of_isIsomorphic (isIdeal_top g)
    ⟨Submodule.topEquiv, fun _ _ hx => hx, fun _ _ => rfl⟩

/-- The zero ideal is not simple. -/
theorem not_isSimpleIdeal_bot (g : LieSuperalgebraB R L) : ¬IsSimpleIdeal g ⊥ := by
  rintro ⟨h, ⟨x, y, hxy⟩, -⟩
  exact hxy (Subsingleton.elim _ _)

/-- An ideal on which the bracket vanishes is not simple, even if it is a line. -/
theorem not_isSimpleIdeal_of_bracket_eq_zero (g : LieSuperalgebraB R L) {I : Submodule R L}
    (h : ∀ x ∈ I, ∀ y ∈ I, g.bracket x y = 0) : ¬IsSimpleIdeal g I := by
  rintro ⟨_, ⟨x, y, hxy⟩, -⟩
  exact hxy (Subtype.ext (h x x.2 y y.2))

/-- A simple ideal is minimal: an ideal meets it in zero or contains it. -/
theorem IsSimpleIdeal.inf_eq_bot_or_le {g : LieSuperalgebraB R L} {I J : Submodule R L}
    (hI : IsSimpleIdeal g I) (hJ : g.IsIdeal J) : I ⊓ J = ⊥ ∨ I ≤ J := by
  obtain ⟨h, -, hs⟩ := hI
  have hK : (ofIdeal g h).IsIdeal (J.comap I.subtype) := by
    refine ⟨fun x hx => ?_, fun x y hy => hJ.2 x y hy⟩
    obtain ⟨a, haI, ha, b, hbI, hb, hab⟩ := IsIdeal.exists_even_add_odd g h x.2
    obtain ⟨c, hcJ, hc, d, hdJ, hd, hcd⟩ := IsIdeal.exists_even_add_odd g hJ hx
    have hac : a - c = d - b := by
      rw [sub_eq_sub_iff_add_eq_add, hab, add_comm d c, hcd]
      rfl
    have h0 : a - c = 0 := eq_zero_of_mem_even_of_mem_odd g (Submodule.sub_mem _ ha hc)
      (hac ▸ Submodule.sub_mem _ hd hb)
    have ha' : a ∈ J := sub_eq_zero.1 h0 ▸ hcJ
    have hb' : b ∈ J := (sub_eq_zero.1 (hac ▸ h0)) ▸ hdJ
    rw [show x = (⟨a, haI⟩ : I) + ⟨b, hbI⟩ from Subtype.ext hab.symm]
    exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨ha', ha⟩) (Submodule.mem_inf.2 ⟨hb', hb⟩)
  rcases hs _ hK with h0 | h1
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
    have : (⟨x, hx.1⟩ : I) ∈ (⊥ : Submodule R I) := h0 ▸ hx.2
    exact congrArg Subtype.val ((Submodule.mem_bot R).1 this)
  · exact Or.inr fun x hx => (h1 ▸ Submodule.mem_top : (⟨x, hx⟩ : I) ∈ J.comap I.subtype)

/-- A factor of a product of Lie superalgebras is a simple ideal exactly when it is simple. -/
theorem isSimpleIdeal_range_single_iff {ι : Type*} [DecidableEq ι] {V : ι → Type*}
    [∀ k, AddCommGroup (V k)] [∀ k, Module R (V k)] (s : ∀ k, LieSuperalgebraB R (V k)) (k : ι) :
    IsSimpleIdeal (LieSuperalgebraB.pi s) (LinearMap.range (LinearMap.single R V k)) ↔
      (s k).IsSimple := by
  refine isSimpleIdeal_iff_of_isIsomorphic (isIdeal_range_single s k) (IsIsomorphic.symm
    ⟨LinearEquiv.ofInjective (LinearMap.single R V k) (Pi.single_injective k), fun i x hx => ?_,
      fun x y => Subtype.ext (pi_bracket_single_single s k x y).symm⟩)
  refine (mem_pi_part s i _).2 fun m => ?_
  change (Pi.single k x : ∀ k, V k) m ∈ (s m).part i
  by_cases hm : m = k
  · subst hm
    simpa using hx
  · simp [Pi.single_eq_of_ne hm]

end General

/-- An ideal of a Lie algebra is a simple ideal of the corresponding Lie superalgebra exactly when
it is a simple Lie algebra in the sense of Mathlib. -/
theorem isSimpleIdeal_ofLie_iff (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    (I : LieIdeal R L) :
    IsSimpleIdeal (ofLie R L) I.toSubmodule ↔ LieAlgebra.IsSimple R I := by
  have h : (ofLie R L).IsIdeal I.toSubmodule :=
    ⟨fun z hz => Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨hz, by simp [ofLie]⟩),
      fun x y hy => I.lie_mem hy⟩
  rw [← ofLie_isSimple_iff R I]
  refine isSimpleIdeal_iff_of_isIsomorphic h ⟨LinearEquiv.refl R I, fun i x hx => ?_,
    fun x y => rfl⟩
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl
  · simp [ofLie]
  · have h0 : (x : L) = 0 := by simpa [ofLie] using hx
    have : x = 0 := Subtype.ext h0
    simp [this]

/-- Both factors of `osp(1|2) ⊕ osp(1|2)` are simple ideals, while the whole algebra is not. -/
theorem isSimpleIdeal_osp12 (k : Fin 2) :
    IsSimpleIdeal (LieSuperalgebraB.pi fun _ : Fin 2 => osp12)
        (LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 => Fin 5 → ℚ) k)) ∧
      ¬IsSimpleIdeal (LieSuperalgebraB.pi fun _ : Fin 2 => osp12) ⊤ := by
  have h0 : ∀ k : Fin 2, IsSimpleIdeal (LieSuperalgebraB.pi fun _ : Fin 2 => osp12)
      (LinearMap.range (LinearMap.single ℚ (fun _ : Fin 2 => Fin 5 → ℚ) k)) := fun k =>
    (isSimpleIdeal_range_single_iff (fun _ : Fin 2 => osp12) k).2 osp12_isSimple
  refine ⟨h0 k, fun h => ?_⟩
  rcases IsSimpleIdeal.inf_eq_bot_or_le h (h0 0).1 with h1 | h1
  · rw [top_inf_eq] at h1
    exact not_isSimpleIdeal_bot _ (h1 ▸ h0 0)
  · obtain ⟨x, hx⟩ := h1 (Submodule.mem_top (x := fun _ => ![1, 0, 0, 0, 0]))
    simpa using congrFun (congrFun hx 1) 0

/-! ### A minimal ideal that is not simple -/

/-- The elements `a + b ξ` of the rotation algebra with an odd parameter `ξ` and its derivation form
a minimal ideal on which the bracket does not vanish (`rotationIdeal_minimal`).  It is not a simple
ideal: its elements `b ξ` form a smaller ideal of it. -/
theorem not_isSimpleIdeal_rotationIdeal : ¬IsSimpleIdeal rotationCurrent rotationIdeal := by
  rintro ⟨h, -, hs⟩
  have hJ : (ofIdeal rotationCurrent h).IsIdeal
      ((LinearMap.ker (LinearMap.fst ℚ (Fin 3 → ℚ) _)).comap rotationIdeal.subtype) :=
    ⟨fun x hx => Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hx, hx⟩),
      fun x y hy => oddPart_rotationIdeal_stable x.2 y.2 hy⟩
  rcases hs _ hJ with h0 | h1
  · have : (⟨(0, ![1, 0, 0], 0), rfl⟩ : rotationIdeal) ∈ (⊥ : Submodule ℚ rotationIdeal) :=
      h0 ▸ (rfl : (0 : Fin 3 → ℚ) = 0)
    simpa using congrFun (congrArg (fun x : rotationIdeal => x.1.2.1) ((Submodule.mem_bot ℚ).1 this)) 0
  · have : (⟨(![1, 0, 0], 0, 0), rfl⟩ : rotationIdeal) ∈
        (LinearMap.ker (LinearMap.fst ℚ (Fin 3 → ℚ) _)).comap rotationIdeal.subtype :=
      h1 ▸ Submodule.mem_top
    simpa using congrFun (show (![1, 0, 0] : Fin 3 → ℚ) = 0 from this) 0

end Published2.LieSuper.SimpleIdealSanity
