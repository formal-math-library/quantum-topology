import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.CupCapAlgebra
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.SlotState

/-!
# Words seen by their strands

Each crossing of a word is, up to sign, an operator at the two strands that cross followed by
their exchange. So the operator of a word is a product of operators at pairs of strands, followed
by the renaming that the word makes.
-/

noncomputable section

open Matrix Finset

namespace Canon.LoopOperator

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Slot operators are additive. -/
theorem slotMap_add (s : σ) (E E' : Matrix Bool Bool R) :
    slotMap R s (E + E') = slotMap R s E + slotMap R s E' := by
  ext f g
  by_cases h : Function.update f s (g s) = g <;> simp [slotMap, h]

/-- Slot operators respect scalars. -/
theorem slotMap_smul (s : σ) (r : R) (E : Matrix Bool Bool R) :
    slotMap R s (r • E) = r • slotMap R s E := by
  ext f g
  by_cases h : Function.update f s (g s) = g <;> simp [slotMap, h]

/-- Slot operators of one slot, of zero. -/
theorem slotMap_zero (s : σ) : slotMap R s (0 : Matrix Bool Bool R) = 0 := by
  ext; simp [slotMap]

/-- The slot operator of one is one. -/
theorem slotMap_one (s : σ) : slotMap R s (1 : Matrix Bool Bool R) = 1 := by
  ext f g
  by_cases h : f = g
  · subst h; simp [slotMap]
  · rw [Matrix.one_apply_ne h, slotMap, Matrix.of_apply]
    split_ifs with h'
    · rw [Matrix.one_apply_ne]
      exact fun e => h (by rw [← h', ← e, Function.update_eq_self])
    · rfl

/-- The operator of a matrix of two letters at two slots. -/
def twoSlot (R : Type*) [CommRing R] (x y : σ) (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix (σ → Bool) (σ → Bool) R :=
  ∑ p : Bool, ∑ q : Bool, slotMap R x (Matrix.of fun i j => M (i, p) (j, q)) *
    slotMap R y (Matrix.single p q 1)

/-- The swap of two letters. -/
def swapLetters (R : Type*) [CommRing R] : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun a b => if a.1 = b.2 ∧ a.2 = b.1 then 1 else 0

/-- The two-slot operator is multiplicative at distinct slots. -/
theorem twoSlot_mul {x y : σ} (h : x ≠ y) (M N : Matrix (Bool × Bool) (Bool × Bool) R) :
    twoSlot R x y (M * N) = twoSlot R x y M * twoSlot R x y N := by
  have c : ∀ (E F E' F' : Matrix Bool Bool R),
      slotMap R x E * slotMap R y F * (slotMap R x E' * slotMap R y F') =
        slotMap R x (E * E') * slotMap R y (F * F') := fun E F E' F' => by
    rw [slotMap_mul, slotMap_mul, mul_assoc, ← mul_assoc (slotMap R y F),
      ← (commute_slotMap h E' F).eq]
    simp only [mul_assoc]
  have b : ∀ p q, (Matrix.of fun i j => (M * N) (i, p) (j, q)) =
      ∑ r : Bool, (Matrix.of fun i j => M (i, p) (j, r)) * (Matrix.of fun i j => N (i, r) (j, q)) :=
    fun p q => by
      ext i j
      simp [Matrix.mul_apply, Fintype.sum_prod_type]
      ring
  simp only [twoSlot, b, Fintype.sum_bool, add_mul, mul_add, c, slotMap_add]
  simp [slotMap_zero]
  abel

/-- The two-slot operator respects scalars. -/
theorem twoSlot_smul (x y : σ) (r : R) (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    twoSlot R x y (r • M) = r • twoSlot R x y M := by
  have : ∀ p q, (Matrix.of fun i j => (r • M) (i, p) (j, q)) =
      r • Matrix.of fun i j => M (i, p) (j, q) := fun _ _ => rfl
  simp only [twoSlot, this, slotMap_smul, smul_mul_assoc, smul_sum]

/-- The entries of a two-slot operator. -/
theorem twoSlot_apply {x y : σ} (h : x ≠ y) (M : Matrix (Bool × Bool) (Bool × Bool) R)
    (f g : σ → Bool) : twoSlot R x y M f g =
      if ∀ r, r ≠ x → r ≠ y → f r = g r then M (f x, f y) (g x, g y) else 0 := by
  simp only [twoSlot, Matrix.sum_apply, slotMap_mul_apply]
  simp only [slotMap, Matrix.of_apply, Function.update_of_ne h.symm, mul_ite, mul_zero]
  have hu : ∀ b : Bool, Function.update (Function.update f x b) y (g y) = g ↔
      b = g x ∧ ∀ r, r ≠ x → r ≠ y → f r = g r := fun b => by
    rw [update_eq_iff]
    refine ⟨fun e => ⟨by simpa using e x h, fun r hx hy => ?_⟩, fun e r hy => ?_⟩
    · simpa [Function.update_of_ne hx] using e r hy
    · by_cases hx : r = x
      · subst hx; simpa using e.1
      · simpa [Function.update_of_ne hx] using e.2 r hx hy
  simp only [hu]
  by_cases hr : ∀ r, r ≠ x → r ≠ y → f r = g r
  · rw [if_pos hr]
    have h1 : ∀ b : Bool, (b = g x ∧ ∀ r, r ≠ x → r ≠ y → f r = g r) ↔ b = g x := fun b =>
      ⟨And.left, fun e => ⟨e, hr⟩⟩
    simp only [h1, Finset.sum_ite_eq', mem_univ, if_true]
    cases f y <;> cases g y <;> simp [Matrix.single]
  · simp [hr]

/-- The two-slot operator of one is one. -/
theorem twoSlot_one {x y : σ} (h : x ≠ y) : twoSlot R x y 1 = 1 := by
  ext f g
  rw [twoSlot_apply h, Matrix.one_apply, Matrix.one_apply]
  by_cases e : f = g
  · subst e; simp
  · rw [if_neg e]
    by_cases hx : f x = g x ∧ f y = g y
    · rw [if_neg fun hr => e (funext fun r => ?_)]
      by_cases h1 : r = x
      · exact h1 ▸ hx.1
      · by_cases h2 : r = y
        · exact h2 ▸ hx.2
        · exact hr r h1 h2
    · simp [hx]

/-- The operator that renames the slots by `π`. -/
def renameOp (R : Type*) [CommRing R] (π : Equiv.Perm σ) : Matrix (σ → Bool) (σ → Bool) R :=
  Matrix.of fun f g => if f ∘ π = g then 1 else 0

/-- Renaming, then another operator. -/
theorem renameOp_mul_apply (π : Equiv.Perm σ) (M : Matrix (σ → Bool) (σ → Bool) R)
    (f g : σ → Bool) : (renameOp R π * M) f g = M (f ∘ π) g := by
  simp [Matrix.mul_apply, renameOp]

/-- Renamings compose. -/
theorem renameOp_mul (π ρ : Equiv.Perm σ) :
    renameOp R π * renameOp R ρ = renameOp R (π * ρ) := by
  ext f g
  rw [renameOp_mul_apply]
  rfl

omit [DecidableEq σ] in
/-- Renaming by the identity is one. -/
theorem renameOp_one : renameOp R (1 : Equiv.Perm σ) = 1 := by
  ext f g
  simp [renameOp, Matrix.one_apply]

/-- A renaming moves a slot operator to the renamed slot. -/
theorem renameOp_mul_slotMap (π : Equiv.Perm σ) (x : σ) (E : Matrix Bool Bool R) :
    renameOp R π * slotMap R x E = slotMap R (π x) E * renameOp R π := by
  ext f g
  rw [renameOp_mul_apply, slotMap_mul_apply]
  have hu : ∀ b, Function.update f (π x) b ∘ π = Function.update (f ∘ π) x b := fun b =>
    Function.update_comp_eq_of_injective f π.injective x b
  simp only [renameOp, Matrix.of_apply, mul_ite, mul_one, mul_zero, hu, slotMap,
      Function.comp_apply]
  by_cases h : Function.update (f ∘ π) x (g x) = g
  · rw [if_pos h, Finset.sum_eq_single (g x), if_pos h]
    · intro b _ hb
      rw [if_neg]
      exact fun e => hb (by simpa using congrFun e x)
    · simp
  · rw [if_neg h, Finset.sum_eq_zero fun b _ => if_neg fun e => h ?_]
    rw [show g x = b by simpa using (congrFun e x).symm]
    exact e

/-- A renaming moves a two-slot operator to the renamed slots. -/
theorem renameOp_mul_twoSlot (π : Equiv.Perm σ) (x y : σ)
    (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    renameOp R π * twoSlot R x y M = twoSlot R (π x) (π y) M * renameOp R π := by
  simp only [twoSlot, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, renameOp_mul_slotMap, mul_assoc, renameOp_mul_slotMap, ← mul_assoc]

/-- The swap of two letters at two slots renames them. -/
theorem twoSlot_swapLetters {x y : σ} (h : x ≠ y) :
    twoSlot R x y (swapLetters R) = renameOp R (Equiv.swap x y) := by
  ext f g
  rw [twoSlot_apply h, renameOp, Matrix.of_apply, swapLetters, Matrix.of_apply]
  rw [← ite_and]
  refine if_congr ⟨fun e => funext fun r => ?_, fun e => ?_⟩ rfl rfl
  · simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact e.2.2
    · subst h2; exact e.2.1
    · exact e.1 r h1 h2
  · subst e
    exact ⟨fun r hx hy => by simp [Equiv.swap_apply_of_ne_of_ne hx hy], by simp, by simp⟩

variable (A : Rˣ)

/-- The crossing of two letters with loop value `A` for `true` and `A⁻¹` for `false`. -/
def crossingLetters (o : Bool) : Matrix (Bool × Bool) (Bool × Bool) R :=
  ((if o then A else A⁻¹ : Rˣ) : R) • 1 - ((if o then A⁻¹ else A : Rˣ) : R) •
    Matrix.of fun a b => cupVector A a.1 a.2 * cupVector A b.1 b.2

/-- Minus the crossing followed by the swap, as an operator on the two strands that cross, the
left one first. -/
def strandLetters (o : Bool) : Matrix (Bool × Bool) (Bool × Bool) R :=
  -(crossingLetters A o * swapLetters R)

variable {n : ℕ}

/-- The operator of the crossing of the neighbouring positions `p` and `p + 1`. -/
def crossingAt (n p : ℕ) (o : Bool) : Matrix (Fin n → Bool) (Fin n → Bool) R :=
  if h : p + 1 < n then twoSlot R ⟨p, by omega⟩ ⟨p + 1, h⟩ (crossingLetters A o) else 1

/-- The exchange of the neighbouring positions `p` and `p + 1`. -/
def levelSwap (n p : ℕ) : Equiv.Perm (Fin n) :=
  if h : p + 1 < n then Equiv.swap ⟨p, by omega⟩ ⟨p + 1, h⟩ else 1

/-- The crossings of a word seen by the strands: for each, the strand on the left, the one on the
right and the sign; `π` gives the strand at each position. -/
def strandCrossings : Equiv.Perm (Fin n) → List (ℕ × Bool) → List (Fin n × Fin n × Bool)
  | _, [] => []
  | π, (p, o) :: w => if h : p + 1 < n then
      (π ⟨p, by omega⟩, π ⟨p + 1, h⟩, o) :: strandCrossings (π * levelSwap n p) w
    else strandCrossings π w

/-- The strands at the positions after a word. -/
def strandsAfter (π : Equiv.Perm (Fin n)) : List (ℕ × Bool) → Equiv.Perm (Fin n)
  | [] => π
  | (p, _) :: w => strandsAfter (π * levelSwap n p) w

/-- The operator of a word is, up to the sign of its length, the product of the operators of its
crossings seen by the strands, followed by the final renaming. -/
theorem renameOp_mul_prod_crossingAt : ∀ (π : Equiv.Perm (Fin n)) (w : List (ℕ × Bool)),
    (∀ x ∈ w, x.1 + 1 < n) →
    renameOp R π * (w.map fun x => crossingAt A n x.1 x.2).prod =
      (-1 : R) ^ w.length • (((strandCrossings π w).map fun x =>
        twoSlot R x.1 x.2.1 (strandLetters A x.2.2)).prod * renameOp R (strandsAfter π w))
  | π, [], _ => by simp [strandCrossings, strandsAfter]
  | π, (p, o) :: w, hw => by
    have h : p + 1 < n := hw (p, o) (by simp)
    have hne : (⟨p, by omega⟩ : Fin n) ≠ ⟨p + 1, h⟩ := by simp
    have hc : crossingAt A n p o = (-1 : R) •
        (twoSlot R ⟨p, by omega⟩ ⟨p + 1, h⟩ (strandLetters A o) *
          renameOp R (levelSwap n p)) := by
      rw [levelSwap, dif_pos h, ← twoSlot_swapLetters hne, ← twoSlot_mul hne, ← twoSlot_smul,
        crossingAt, dif_pos h]
      congr 1
      ext ⟨i, j⟩ ⟨a, b⟩
      cases i <;> cases j <;> cases a <;> cases b <;>
        simp [strandLetters, swapLetters, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [List.map_cons, List.prod_cons, strandCrossings, strandsAfter, dif_pos h,
      List.length_cons]
    rw [hc, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, renameOp_mul_twoSlot,
      mul_assoc (twoSlot R (π _) (π _) _), renameOp_mul, mul_assoc,
      renameOp_mul_prod_crossingAt _ w fun x hx => hw x (by simp [hx]), mul_smul_comm, smul_smul,
      ← pow_succ', ← mul_assoc]

end Canon.LoopOperator
