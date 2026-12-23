import Canon.Braid.ArtinRepresentation
import Canon.Braid.Perm
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.HurwitzReach
import Canon.Lemmas.Braid.Perm
import Canon.Published3.Braid.HurwitzAction
import Canon.Published3.Braid.Reversal
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the Hurwitz action

On tuples of group elements the values on three strands, the agreement with the library's moves of
lists, the product of a tuple, which does not change, the conjugacy classes of the entries, which
the permutation of the braid moves around, and the full twist, which conjugates by the product. For
a commutative group the action only permutes. On the generators of a free group it is Artin's
representation read backwards, so it is faithful there. The three ways to write a 3-cycle as a
product of two transpositions form one orbit. Homomorphisms of racks respect the action.
-/

namespace Published3.HurwitzActionSanity

open Braid MulOpposite Quandle
open scoped Quandles

variable {n : ℕ}

/-- To prove a property of all braids it suffices to prove it for the generators and to see that it
passes to products and inverses. -/
theorem braid_induction {P : BraidGroup n → Prop} (h1 : P 1) (hσ : ∀ i, P (BraidGroup.σ i))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hinv : ∀ a, P a → P a⁻¹) (β : BraidGroup n) : P β := by
  have hβ : β ∈ Subgroup.closure (Set.range (BraidGroup.σ : Fin (n - 1) → BraidGroup n)) := by
    rw [BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hσ i
  | one => exact h1
  | mul x y _ _ hx hy => exact hmul x y hx hy
  | inv x _ hx => exact hinv x hx

/-- A generator acts by its Hurwitz move. -/
theorem hurwitzAction_σ (n : ℕ) (R : Type*) [Rack R] (i : Fin (n - 1)) :
    hurwitzAction n R (BraidGroup.σ i) = hurwitzMove R i :=
  BraidGroup.lift_σ _ _ _ i

/-- On triples of group elements the two generators replace `x, y, z` by `x y x⁻¹, x, z` and by
`x, y z y⁻¹, y`. -/
theorem three_group {G : Type*} [Group G] (x y z : G) :
    hurwitzAction 3 (Conj G) (BraidGroup.σ 0) ![x, y, z] = ![x * y * x⁻¹, x, z] ∧
      hurwitzAction 3 (Conj G) (BraidGroup.σ 1) ![x, y, z] = ![x, y * z * y⁻¹, y] := by
  rw [hurwitzAction_σ, hurwitzAction_σ]
  constructor <;> funext k <;> fin_cases k <;> rfl

/-- The inverse of the generator on two strands replaces `x, y` by `y, y⁻¹ x y`. -/
theorem two_group_inv {G : Type*} [Group G] (x y : G) :
    hurwitzAction 2 (Conj G) (BraidGroup.σ 0)⁻¹ ![x, y] = ![y, y⁻¹ * x * y] := by
  rw [map_inv, hurwitzAction_σ]
  funext k
  fin_cases k <;> rfl

/-- The full twist of three strands conjugates all entries by their product. -/
theorem three_full_twist {G : Type*} [Group G] (x y z : G) :
    hurwitzAction 3 (Conj G) ((BraidGroup.σ 0 * BraidGroup.σ 1) ^ 3) ![x, y, z] =
      ![x * y * z * x * (x * y * z)⁻¹, x * y * z * y * (x * y * z)⁻¹,
        x * y * z * z * (x * y * z)⁻¹] := by
  simp only [pow_succ, pow_zero, one_mul, map_mul, Equiv.Perm.mul_apply, (three_group _ _ _).1,
    (three_group _ _ _).2]
  funext k
  fin_cases k <;> simp [mul_assoc]

/-- A homomorphism of racks respects the Hurwitz action. -/
theorem hurwitzAction_comp {R S : Type*} [Rack R] [Rack S] (f : R →◃ S) (β : BraidGroup n)
    (x : Fin n → R) : hurwitzAction n S β (f ∘ x) = f ∘ hurwitzAction n R β x := by
  induction β using braid_induction generalizing x with
  | h1 => simp
  | hσ i =>
    rw [hurwitzAction_σ, hurwitzAction_σ]
    funext k
    simp only [hurwitzMove, Equiv.coe_fn_mk, Function.comp_apply]
    split_ifs <;> simp
  | hmul a b ha hb => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha, Equiv.Perm.mul_apply]
  | hinv a ha =>
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, ha, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- On lists of group elements the move is the library's move of the letter `(i, true)`. -/
theorem ofFn_hurwitzMove {G : Type*} [Group G] (i : Fin (n - 1)) (x : Fin n → G) :
    List.ofFn (hurwitzMove (Conj G) i x) = hurwitzAt i.val true (List.ofFn x) := by
  have hi : i.val + 1 < (List.ofFn x).length := by
    rw [List.length_ofFn]
    omega
  refine List.ext_getElem (by rw [length_hurwitzAt, List.length_ofFn, List.length_ofFn])
    fun k hk hk' => ?_
  have h := getD_hurwitzAt i.val true (List.ofFn x) hi k
  rw [List.length_ofFn] at hk
  simp only [List.getD, List.getElem?_eq_getElem hk', Option.getD_some] at h
  rw [h, List.getElem_ofFn]
  simp [hurwitzMove, hk, show i.val + 1 < n by omega, show i.val < n by omega]

/-- The product of a tuple does not change. -/
theorem prod_hurwitzAction {G : Type*} [Group G] (β : BraidGroup n) (x : Fin n → G) :
    (List.ofFn (hurwitzAction n (Conj G) β x)).prod = (List.ofFn x).prod := by
  induction β using braid_induction generalizing x with
  | h1 => rw [map_one, Equiv.Perm.one_apply]
  | hσ i => rw [hurwitzAction_σ, ofFn_hurwitzMove, prod_hurwitzAt]
  | hmul a b ha hb => rw [map_mul, Equiv.Perm.mul_apply, ha, hb]
  | hinv a ha =>
    rw [← ha, map_inv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- The entry at the place `k` is conjugate to the old entry at the place from which the braid
brings it. -/
theorem isConj_hurwitzAction {G : Type*} [Group G] (β : BraidGroup n) (x : Fin n → G) (k : Fin n) :
    IsConj (x k) (hurwitzAction n (Conj G) β x (BraidGroup.toPerm n β k)) := by
  induction β using braid_induction generalizing x k with
  | h1 => rw [map_one, map_one]; exact IsConj.refl _
  | hσ i =>
    rw [hurwitzAction_σ, BraidGroup.toPerm_σ_eq_swap]
    rcases eq_or_ne k ⟨i.val, by omega⟩ with rfl | h₁
    · rw [Equiv.swap_apply_left]
      exact isConj_iff.2 ⟨1, by simp [hurwitzMove]⟩
    rcases eq_or_ne k ⟨i.val + 1, by omega⟩ with rfl | h₂
    · rw [Equiv.swap_apply_right]
      exact isConj_iff.2 ⟨x ⟨i.val, by omega⟩, by simp [hurwitzMove]⟩
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      exact isConj_iff.2
        ⟨1, by simp [hurwitzMove, Fin.ext_iff.not.1 h₁, Fin.ext_iff.not.1 h₂]⟩
  | hmul a b ha hb =>
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (hb x k).trans (ha _ _)
  | hinv a ha =>
    have h := ha (hurwitzAction n (Conj G) a⁻¹ x) (BraidGroup.toPerm n a⁻¹ k)
    rw [map_inv, map_inv, Equiv.Perm.inv_def, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at h
    rw [map_inv, map_inv, Equiv.Perm.inv_def, Equiv.Perm.inv_def]
    exact h.symm

/-- For a commutative group the entries are only permuted. -/
theorem hurwitzAction_comm_group {G : Type*} [CommGroup G] (β : BraidGroup n) (x : Fin n → G)
    (k : Fin n) : hurwitzAction n (Conj G) β x (BraidGroup.toPerm n β k) = x k :=
  (isConj_iff_eq.1 (isConj_hurwitzAction β x k)).symm

/-- On the generators of the free group the action is Artin's representation, the braid being read
backwards. -/
theorem hurwitzAction_of (β : BraidGroup n) :
    hurwitzAction n (Conj (FreeGroup (Fin n))) β FreeGroup.of =
      artinRepresentation n (unop (braidReversal n β)) ∘ FreeGroup.of := by
  have hcomp : ∀ (f : MulAut (FreeGroup (Fin n))) (β : BraidGroup n) (x : Fin n → FreeGroup (Fin n)),
      hurwitzAction n (Conj (FreeGroup (Fin n))) β (f ∘ x) =
        f ∘ hurwitzAction n (Conj (FreeGroup (Fin n))) β x := fun f β x =>
    hurwitzAction_comp (Conj.map f.toMonoidHom) β x
  induction β using braid_induction with
  | h1 => rw [map_one, map_one, unop_one, map_one]; rfl
  | hσ i =>
    have hne : (⟨i.val, by omega⟩ : Fin n) ≠ ⟨i.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    rw [hurwitzAction_σ]
    funext k
    rw [show unop (braidReversal n (BraidGroup.σ i)) = BraidGroup.σ i from rfl,
      Function.comp_apply, artinRepresentation, BraidGroup.lift_σ, FreeGroup.artinEquiv_apply]
    rcases eq_or_ne k ⟨i.val, by omega⟩ with rfl | h₁
    · rw [FreeGroup.artinHom_of_left]
      simp [hurwitzMove]
    rcases eq_or_ne k ⟨i.val + 1, by omega⟩ with rfl | h₂
    · rw [FreeGroup.artinHom_of_right hne]
      simp [hurwitzMove]
    · rw [FreeGroup.artinHom_of_ne h₁ h₂]
      simp [hurwitzMove, Fin.ext_iff.not.1 h₁, Fin.ext_iff.not.1 h₂]
  | hmul a b ha hb =>
    rw [map_mul, Equiv.Perm.mul_apply, hb, hcomp, ha, map_mul, unop_mul, map_mul]
    rfl
  | hinv a ha =>
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hcomp, ha, map_inv, unop_inv, map_inv]
    funext k
    exact (MulAut.inv_apply_self _ _ _).symm

/-- The action on the tuples of elements of the free group is faithful. -/
theorem hurwitzAction_injective (n : ℕ) :
    Function.Injective (hurwitzAction n (Conj (FreeGroup (Fin n)))) := by
  intro a b h
  have h1 : artinRepresentation n (unop (braidReversal n a)) =
      artinRepresentation n (unop (braidReversal n b)) := by
    refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun k => ?_)
    have h2 := congrFun (hurwitzAction_of a) k
    rw [h, hurwitzAction_of b] at h2
    exact h2.symm
  have h3 := artinRepresentation_injective (ρ := artinRepresentation n)
    (fun i x => by rw [artinRepresentation, BraidGroup.lift_σ]; rfl) h1
  exact (braidReversal n).injective (unop_injective h3)

/-- The three ways to write the 3-cycle `(0 1 2)` as a product of two transpositions are permuted
cyclically by the braid group on two strands. -/
theorem transpositions :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    hurwitzAction 2 (Conj (Equiv.Perm (Fin 3))) (BraidGroup.σ 0) ![a, b] = ![c, a] ∧
      hurwitzAction 2 (Conj (Equiv.Perm (Fin 3))) (BraidGroup.σ 0) ![c, a] = ![b, c] ∧
      hurwitzAction 2 (Conj (Equiv.Perm (Fin 3))) (BraidGroup.σ 0) ![b, c] = ![a, b] := by
  simp only [hurwitzAction_σ]
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> decide

end Published3.HurwitzActionSanity
