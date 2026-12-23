/-
Tests for symmetric quandles and the symmetric double.
-/
import Canon.Published2.SymmetricQuandle.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for symmetric quandles

* In a group with conjugation the inverse is a good involution.
* The identity is a good involution of an involutory quandle and of no other.  So it is none of the
  permutations of three letters with conjugation.
* The double of `X` is the free symmetric quandle on `X`: a homomorphism from `X` to a quandle with
  a good involution extends in one way to the double so that the involutions correspond.
* The elements of the first copy act on each other as in `X`, and those of the second copy undo
  what those of the first copy do.
* The elements of the double are those of the product `X × {±1}`; the double of a quandle with one
  element has two elements.
-/

namespace Published2.SymmetricQuandle.BasicSanity

open Quandles

/-- The inverse is a good involution of a group with conjugation. -/
def inverse (G : Type*) [Group G] : GoodInvolution (Quandle.Conj G) where
  toFun g := (g⁻¹ : G)
  involutive g := inv_inv (g : G)
  map_act x y := by
    change (y * x * y⁻¹ : G)⁻¹ = (y * x⁻¹ * y⁻¹ : G)
    rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  act_map x y := by
    change (y⁻¹ * x * y⁻¹⁻¹ : G) = (y⁻¹ * x * y : G)
    rw [inv_inv]

/-- The identity is a good involution exactly of the involutory quandles. -/
theorem exists_goodInvolution_id_iff (X : Type*) [Quandle X] :
    (∃ ρ : GoodInvolution X, ∀ x, ρ x = x) ↔ Rack.IsInvolutory X := by
  refine ⟨fun ⟨ρ, h⟩ y x => ?_, fun h => ⟨⟨id, fun _ => rfl, fun _ _ => rfl, fun x y => ?_⟩,
    fun _ => rfl⟩⟩
  · have h1 := ρ.act_map (y ◃ x) y
    rwa [h, Rack.invAct_act_eq] at h1
  · exact (Rack.involutory_invAct_eq_act h y x).symm

/-- The identity is no good involution of the permutations of three letters. -/
theorem not_exists_goodInvolution_id_perm :
    ¬ ∃ ρ : GoodInvolution (Quandle.Conj (Equiv.Perm (Fin 3))), ∀ x, ρ x = x := by
  rw [exists_goodInvolution_id_iff]
  intro h
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have h1 : c * (c * Equiv.swap 0 1 * c⁻¹) * c⁻¹ = Equiv.swap 0 1 :=
    h c (Equiv.swap 0 1 : Equiv.Perm (Fin 3))
  revert h1
  decide

variable {X Y : Type*} [Quandle X] [Quandle Y]

/-- A good involution turns the operation into its inverse. -/
theorem map_act_eq_invAct (ρ : GoodInvolution X) (x y : X) : ρ (y ◃ x) = ρ y ◃⁻¹ ρ x := by
  rw [ρ.map_act, ← ρ.act_map, ρ.involutive]

/-- The elements of the double are the pairs of an element of `X` and a sign. -/
def doubleEquivProd (X : Type*) : Double X ≃ X × ℤˣ where
  toFun p := (p.elt, p.sign)
  invFun p := ⟨p.1, p.2⟩

/-- The first copy of `X` in its double. -/
def copy : X →◃ Double X where
  toFun x := ⟨x, 1⟩
  map_act' := rfl

/-- The elements of the first copy act on each other as in `X`. -/
theorem mk_one_act_mk_one (x y : X) : (⟨y, 1⟩ : Double X) ◃ ⟨x, 1⟩ = ⟨y ◃ x, 1⟩ := rfl

/-- An element of the second copy undoes the action of the same element of the first copy. -/
theorem mk_neg_one_act (x y : X) (ε : ℤˣ) :
    (⟨y, -1⟩ : Double X) ◃ ((⟨y, 1⟩ : Double X) ◃ ⟨x, ε⟩) = ⟨x, ε⟩ :=
  Double.ext (Rack.invAct_act_eq y x) rfl

/-- No element of the double is fixed by the involution. -/
theorem flip_ne (p : Double X) : flip X p ≠ p := fun h =>
  absurd (congrArg Double.sign h) (by
    change ¬ -p.sign = p.sign
    rcases Int.units_eq_one_or p.sign with h | h <;> rw [h] <;> decide)

/-- **Universal property.** A homomorphism from `X` to a symmetric quandle extends in one way to a
homomorphism from the double that is compatible with the involutions. -/
theorem existsUnique_hom (ρ : GoodInvolution Y) (f : X →◃ Y) :
    ∃! F : Double X →◃ Y, (∀ x, F (copy x) = f x) ∧ ∀ p, F (flip X p) = ρ (F p) := by
  have hinv : ∀ y x, f (y ◃⁻¹ x) = f y ◃⁻¹ f x := fun y x => by
    rw [← Rack.left_cancel (f y), Rack.act_invAct_eq, ← f.map_act, Rack.act_invAct_eq]
  have hne : ¬ (-1 : ℤˣ) = 1 := by decide
  let F : Double X →◃ Y :=
    { toFun := fun p => if p.sign = 1 then f p.elt else ρ (f p.elt)
      map_act' := by
        rintro ⟨y, δ⟩ ⟨x, ε⟩
        change ite (ε = 1) (f (ite (δ = 1) _ _)) (ρ (f (ite (δ = 1) _ _))) =
          ite (δ = 1) (f y) (ρ (f y)) ◃ ite (ε = 1) (f x) (ρ (f x))
        rcases Int.units_eq_one_or δ with rfl | rfl <;>
          rcases Int.units_eq_one_or ε with rfl | rfl <;>
          simp only [if_true, if_neg hne]
        · exact f.map_act
        · rw [f.map_act, ρ.map_act]
        · rw [hinv, ρ.act_map]
        · rw [hinv, ← ρ.act_map, ρ.map_act] }
  have h1 : ∀ x, F ⟨x, 1⟩ = f x := fun x => by
    change ite ((1 : ℤˣ) = 1) (f x) (ρ (f x)) = f x
    exact if_pos rfl
  have h2 : ∀ x, F ⟨x, -1⟩ = ρ (f x) := fun x => by
    change ite ((-1 : ℤˣ) = 1) (f x) (ρ (f x)) = ρ (f x)
    exact if_neg hne
  refine ⟨F, ⟨h1, ?_⟩, fun F' ⟨h3, h4⟩ => ?_⟩
  · rintro ⟨x, ε⟩
    change F ⟨x, -ε⟩ = _
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [h2, h1]
    · rw [neg_neg, h1, h2, ρ.involutive]
  · refine DFunLike.ext _ _ fun p => ?_
    obtain ⟨x, ε⟩ := p
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (h3 x).trans (h1 x).symm
    · exact (h4 (copy x)).trans ((congrArg ρ (h3 x)).trans (h2 x).symm)

/-- The double of a quandle with one element has two elements, which the involution exchanges. -/
theorem exists_forall_eq_or_eq_flip [Subsingleton X] (x : X) :
    ∀ p : Double X, p = ⟨x, 1⟩ ∨ p = flip X ⟨x, 1⟩ := by
  rintro ⟨y, ε⟩
  rw [Subsingleton.elim y x]
  rcases Int.units_eq_one_or ε with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

end Published2.SymmetricQuandle.BasicSanity
