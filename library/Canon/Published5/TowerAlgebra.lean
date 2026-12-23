import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The tower algebra of a sequence of objects

Let `X 0, X 1, …` be objects of a linear monoidal category, and let `P n` be the tensor product of
the first `n` of them, where each new factor stands on the left. Tensoring with `X n` from the left
embeds the endomorphism algebra of `P n` in that of `P (n + 1)`. The tower algebra is the direct
limit of these algebras.

## Main definitions

* `Published5.towerObj`: the tensor products `P n`.
* `Published5.TowerAlgebra`: the direct limit of the algebras `End (P n)`.
-/

namespace Published5

open CategoryTheory MonoidalCategory

universe w v u

/-- The tensor product `X (n - 1) ⊗ (⋯ ⊗ (X 0 ⊗ 𝟙))` of the first `n` objects of a sequence. -/
def towerObj {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : ℕ → C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X n ⊗ towerObj X n

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace Tower

/-- The homomorphism `f ↦ Z ⊗ f` from `End Y` to `End (Z ⊗ Y)`. -/
def whiskerEnd (Z Y : C) : End Y →ₐ[k] End (Z ⊗ Y) where
  toFun f := Z ◁ f
  map_one' := whiskerLeft_id _ _
  map_mul' _ _ := whiskerLeft_comp _ _ _
  map_zero' := MonoidalPreadditive.whiskerLeft_zero
  map_add' _ _ := MonoidalPreadditive.whiskerLeft_add _ _
  commutes' r := (MonoidalLinear.whiskerLeft_smul Z r (𝟙 Y)).trans (by rw [whiskerLeft_id]; rfl)

variable (X : ℕ → C)

/-- The homomorphism `f ↦ X n ⊗ f` from `End (P n)` to `End (P (n + 1))`. -/
def endSucc (n : ℕ) : End (towerObj X n) →ₐ[k] End (towerObj X (n + 1)) :=
  whiskerEnd k _ (towerObj X n)

/-- The homomorphism `f ↦ X (j - 1) ⊗ (⋯ ⊗ (X i ⊗ f))` from `End (P i)` to `End (P j)`. -/
def endMap (i j : ℕ) (h : i ≤ j) : End (towerObj X i) →ₐ[k] End (towerObj X j) :=
  Nat.leRec (motive := fun j _ => End (towerObj X i) →ₐ[k] End (towerObj X j)) (AlgHom.id k _)
    (fun n _ f => (endSucc k X n).comp f) h

theorem endMap_self (i : ℕ) (f : End (towerObj X i)) : endMap k X i i le_rfl f = f := by
  simp [endMap]

theorem endMap_succ (i j : ℕ) (h : i ≤ j) (f : End (towerObj X i)) :
    endMap k X i (j + 1) (h.trans j.le_succ) f = endSucc k X j (endMap k X i j h f) := by
  rw [endMap, Nat.leRec_succ _ _ h]
  rfl

instance : DirectedSystem (fun n => End (towerObj X n)) (endMap k X · · ·) where
  map_self i f := endMap_self k X i f
  map_map j i l hij hjl f := by
    induction j, hjl using Nat.le_induction with
    | base => exact endMap_self k X _ _
    | succ n hn ih => rw [endMap_succ k X _ _ hn, ih, endMap_succ k X _ _ (hij.trans hn)]

end Tower

/-- The tower algebra of a sequence `X 0, X 1, …` of objects of a `k`-linear monoidal category: the
direct limit of the algebras `End (X (n - 1) ⊗ ⋯ ⊗ X 0)` under the homomorphisms `f ↦ X n ⊗ f`.

See more: standard textbooks
Convention: each new factor stands on the left; the direct limit is an algebra over `k`, not completed. -/
def TowerAlgebra (X : ℕ → C) : Type v :=
  DirectLimit (fun n => End (towerObj X n)) (Tower.endMap k X)

variable (X : ℕ → C)

noncomputable instance : Ring (TowerAlgebra k X) :=
  (inferInstance : Ring (DirectLimit (fun n => End (towerObj X n)) (Tower.endMap k X)))

noncomputable instance : Algebra k (TowerAlgebra k X) :=
  (inferInstance : Algebra k (DirectLimit (fun n => End (towerObj X n)) (Tower.endMap k X)))

namespace TowerAlgebra

/-- The homomorphism from `End (X (n - 1) ⊗ ⋯ ⊗ X 0)` to the tower algebra. -/
noncomputable def of (n : ℕ) : End (towerObj X n) →ₐ[k] TowerAlgebra k X :=
  DirectLimit.Algebra.of (fun n => End (towerObj X n)) (Tower.endMap k X) n

variable {k X}

/-- Each element of the tower algebra comes from `End (P n)` for all large `n`. -/
theorem eventually (a : TowerAlgebra k X) : ∀ᶠ n in Filter.atTop, ∃ f, of k X n f = a := by
  induction a using DirectLimit.induction with
  | ih i f =>
    filter_upwards [Filter.eventually_ge_atTop i] with n hn
    exact ⟨_, (DirectLimit.mk_apply (f := Tower.endMap k X) i n f hn :)⟩

theorem of_endMap (i j : ℕ) (h : i ≤ j) (f : End (towerObj X i)) :
    of k X j (Tower.endMap k X i j h f) = of k X i f :=
  DirectLimit.Algebra.of_f (G := fun n => End (towerObj X n)) (f := Tower.endMap k X) h f

end TowerAlgebra

end Published5
