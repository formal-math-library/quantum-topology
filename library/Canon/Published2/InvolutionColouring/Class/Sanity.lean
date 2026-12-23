/-
Tests for the quandles of conjugacy classes.
-/
import Canon.Published2.InvolutionColouring.Class
import Canon.Skein.Quandle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests for the quandles of conjugacy classes

* Every conjugacy class is a union of classes, and a union contains the class of each element.  A
  subgroup is a union of classes exactly when it is normal.
* The quandle of a union of classes is a subquandle of the conjugation quandle of the group, and
  inversion carries it into Mathlib's conjugation quandle.
* The quandle of the reflections in the dihedral group is the dihedral quandle, a kei.  The quandle
  of the cycles of length three on four letters is no kei.
* A half turn is an involution of the dihedral group, but no reflection.
-/

namespace Published2.InvolutionColouring.ClassSanity

open Quandles

variable {G : Type*} [Group G]

/-- The source's case: every conjugacy class is a union of classes. -/
theorem exists_carrier_eq_conjClass (a : G) : ∃ S : ClassUnion G, S.carrier = {b | IsConj a b} :=
  ⟨⟨{b | IsConj a b}, fun g s hs => hs.trans (isConj_iff.2 ⟨g⁻¹, by rw [inv_inv]⟩)⟩, rfl⟩

/-- A union of conjugacy classes contains the class of each of its elements. -/
theorem isConj_mem (S : ClassUnion G) {a b : G} (ha : a ∈ S.carrier) (h : IsConj a b) :
    b ∈ S.carrier := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  simpa using S.conj_mem c⁻¹ a ha

/-- A subgroup is a union of conjugacy classes exactly when it is normal. -/
theorem exists_carrier_eq_iff_normal (H : Subgroup G) :
    (∃ S : ClassUnion G, S.carrier = H) ↔ H.Normal := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun n hn g => ?_⟩
    have h := S.conj_mem g⁻¹ n (hS ▸ hn)
    rw [hS, inv_inv] at h
    exact h
  · exact fun h => ⟨⟨H, fun g s hs => by simpa using h.conj_mem s hs g⁻¹⟩, rfl⟩

/-- In the quandle of a union of classes the image of `x` under `y` is the conjugate `y⁻¹ x y`: it
is a subquandle of the conjugation quandle. -/
theorem exists_subquandle (S : ClassUnion G) :
    ∃ T : Subquandle (Quandle.RightConj G), T.carrier = S.carrier ∧
      ∃ f : S.carrier →◃ Quandle.RightConj G, ∀ x, f x = (x : G) :=
  ⟨⟨S.carrier, fun {x y} _ hy => S.conj_mem x y hy, fun {x y : G} _ hy => by
    have h := S.conj_mem x⁻¹ y hy
    rwa [inv_inv] at h⟩, rfl, ⟨fun x => x.1, rfl⟩, fun _ => rfl⟩

/-- Inversion carries the quandle of a union of classes into Mathlib's conjugation quandle. -/
theorem exists_hom_conj (S : ClassUnion G) :
    ∃ f : S.carrier →◃ Quandle.Conj G, ∀ x, f x = (x : G)⁻¹ := by
  refine ⟨⟨fun x => (x : G)⁻¹, fun {x y} => ?_⟩, fun _ => rfl⟩
  change (x.1⁻¹ * y.1 * x.1)⁻¹ = x.1⁻¹ * y.1⁻¹ * x.1⁻¹⁻¹
  simp [mul_assoc]

/-- The quandle of the cycles of length three on four letters is no kei. -/
theorem exists_not_isInvolutory :
    ∃ S : ClassUnion (Equiv.Perm (Fin 4)), S.carrier = {σ | σ.IsThreeCycle} ∧
      ¬ Rack.IsInvolutory S.carrier := by
  refine ⟨⟨{σ | σ.IsThreeCycle}, fun g s hs => ?_⟩, rfl, fun h => ?_⟩
  · have h := Equiv.Perm.cycleType_conj (σ := s) (τ := g⁻¹)
    rw [inv_inv] at h
    exact h.trans hs
  · have h1 := congrArg Subtype.val (h
      ⟨_, Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := 1) (b := 2) (c := 3) (by decide)
        (by decide) (by decide)⟩
      ⟨_, Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := 0) (b := 1) (c := 2) (by decide)
        (by decide) (by decide)⟩)
    revert h1
    change ¬ (_ * (_ * _ * _) * _ = (_ : Equiv.Perm (Fin 4)))
    decide

/-- The quandle of the reflections in the dihedral group of order `2 n` is the dihedral quandle of
order `n`. -/
theorem exists_equiv_dihedral (n : ℕ) :
    ∃ e : Quandle.Dihedral n ≃◃ (reflections n).carrier,
      ∀ i : ZMod n, (e.toEquiv i : DihedralGroup n) = DihedralGroup.sr i :=
  ⟨{ toEquiv := Equiv.ofInjective DihedralGroup.sr fun _ _ => DihedralGroup.sr.inj
     map_act' := fun {i j : ZMod n} => Subtype.ext <| by
        change DihedralGroup.sr (2 * i - j) =
          (DihedralGroup.sr i)⁻¹ * DihedralGroup.sr j * DihedralGroup.sr i
        simp [two_mul]
        ring }, fun _ => rfl⟩

/-- The half turn of a square is an involution and no reflection. -/
theorem halfTurn_notMem : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 ∧
    (DihedralGroup.r 2 : DihedralGroup 4) ∉ (reflections 4).carrier := by
  refine ⟨orderOf_eq_prime (by decide) (by decide), ?_⟩
  rintro ⟨i, h⟩
  cases h

/-- The identity turns a kei into a symmetric quandle. -/
theorem keiInvolution_apply {X : Type*} [Quandle X] (h : Rack.IsInvolutory X) (x : X) :
    keiInvolution X h x = x := rfl

/-- The dihedral quandles are keis. -/
theorem exists_keiInvolution_dihedral (n : ℕ) :
    ∃ h, ∀ x, keiInvolution (Quandle.Dihedral n) h x = x :=
  ⟨Quandle.dihedralAct.inv n, fun _ => rfl⟩

end Published2.InvolutionColouring.ClassSanity
