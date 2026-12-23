/-
Tests of the braid group of the punctured torus and of its standard loops.
-/
import Canon.Topology.EllipticBraid.PuncturedTorus
import Canon.Topology.EllipticBraid.Presentation.Sanity
import Canon.Lemmas.BraidGroup.PuncturedTorus.LoopRelations
import Canon.Lemmas.BraidGroup.PuncturedTorus.Loops
import Canon.Lemmas.BraidGroup.PuncturedTorus.Filling
import Canon.Lemmas.BraidGroup.PuncturedTorus.StandardRelations
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for the braid group of the punctured torus

* Any braidings and two loop operators with the relations of the standard generators give a
  representation with these values on `exchange`, `horizontalLoop`, `verticalLoop`.
* The two translations are independent of infinite order and differ from the exchanges.
* The exchanges of three points map to the neighbouring transpositions.
* One point: the two loops do not commute, as on a punctured and unlike on a closed torus.
* Two points: the square of the exchange is not trivial.
* One point: the two loops wind once in the positive directions, by lifting to `ℝ`.
* The loops of the last point commute with their conjugates by the last exchange.
* The group maps onto the elliptic braid group of the closed torus, the standard loops to the
  generators `T_i`, `X_1`, `Y_1` with the points numbered from the last one.
* The standard loops have all the relations of the standard generators, the cross relation too,
  which fixes the sense of the exchange against the two translations; with the two loops
  interchanged it fails.
-/

noncomputable section

namespace EllipticBraid

namespace PuncturedTorusSanity

open PuncturedTorusBraid unitInterval

/-- Elements with the relations of the standard generators are their values in a
representation. -/
theorem exists_hom {G : Type*} [Group G] {m : ℕ} {c : Fin m → G} {x y : G} (h : GenRel c x y) :
    ∃ φ : PuncturedTorusBraidGroup True (m + 1) →* G,
      (∀ i : Fin (m + 1 - 1), φ (exchange True i) = c ⟨i, i.isLt⟩) ∧
        φ (horizontalLoop True (Fin.last m)) = x ∧ φ (verticalLoop True (Fin.last m)) = y :=
  h.exists_braidHom

/-- The loops of the last point commute with their conjugates `T X T` and `T Y T`, which are the
translations of the point before it. -/
theorem reflection_equations (m : ℕ) (i : Fin m) (hi : i.succ = Fin.last m) :
    Commute (exchange True (n := m + 1) i * horizontalLoop True (Fin.last m) * exchange True (n := m + 1) i)
        (horizontalLoop True (Fin.last m)) ∧
      Commute (exchange True (n := m + 1) i * verticalLoop True (Fin.last m) * exchange True (n := m + 1) i)
        (verticalLoop True (Fin.last m)) :=
  ⟨horizontalLoop_reflection i hi, verticalLoop_reflection i hi⟩

/-- The standard loops satisfy the relations of the standard generators: the braid relations, the
commutations, the reflection equations and the cross relation. -/
theorem standard_relations (m : ℕ) :
    GenRel (fun i : Fin m => exchange True (n := m + 1) i) (horizontalLoop True (Fin.last m)) (verticalLoop True (Fin.last m)) :=
  standardRel m

/-- The relations of the standard loops written out: the braid relations, the commutations of the
exchanges away from the last point with the two loops, and, for the exchange `T` of the last two
points, the cross relation `T Y T X = X T Y T⁻¹`. -/
theorem relations (m : ℕ) :
    (∀ i j : Fin m, (i : ℕ) + 1 = j →
      exchange True (n := m + 1) i * exchange True (n := m + 1) j * exchange True (n := m + 1) i =
        exchange True (n := m + 1) j * exchange True (n := m + 1) i * exchange True (n := m + 1) j) ∧
    (∀ i j : Fin m, (i : ℕ) + 2 ≤ j →
      exchange True (n := m + 1) i * exchange True (n := m + 1) j =
        exchange True (n := m + 1) j * exchange True (n := m + 1) i) ∧
    (∀ i : Fin m, (i : ℕ) + 1 < m →
      Commute (exchange True (n := m + 1) i) (horizontalLoop True (Fin.last m)) ∧
        Commute (exchange True (n := m + 1) i) (verticalLoop True (Fin.last m))) ∧
    ∀ i : Fin m, (i : ℕ) + 1 = m →
      exchange True (n := m + 1) i * verticalLoop True (Fin.last m) * exchange True (n := m + 1) i * horizontalLoop True (Fin.last m) =
        horizontalLoop True (Fin.last m) * exchange True (n := m + 1) i * verticalLoop True (Fin.last m) *
          (exchange True (n := m + 1) i)⁻¹ :=
  ⟨fun i j h => (standard_relations m).braid.braid i j h,
    fun i j h => (standard_relations m).braid.comm i j h,
    fun i h => ⟨(standard_relations m).comm_x i h, (standard_relations m).comm_y i h⟩,
    fun i h => (standard_relations m).cross i h⟩

open PresentationSanity in
/-- Filling in the puncture: the group maps onto Jordan's elliptic braid group of the closed
torus, the exchanges to the `T_i` and the two translations to `X_1` and `Y_1`, his numbering of
the points running from the last one. So the standard loops are lifts of his generators, with his
cross relation `X_1 Y_2 = Y_2 X_1 T_1²`. -/
theorem exists_surjective_torusBraidGroup (m : ℕ) :
    ∃ φ : PuncturedTorusBraidGroup True (m + 1) →* TorusBraidGroup (m + 1), Function.Surjective φ ∧
      (∀ i : Fin (m + 1 - 1), φ (exchange True i) = t ⟨m - 1 - i, by omega⟩) ∧
        φ (horizontalLoop True (Fin.last m)) = x 0 ∧ φ (verticalLoop True (Fin.last m)) = y 0 := by
  let c : Fin m → TorusBraidGroup (m + 1) := fun i => t ⟨m - 1 - i, by omega⟩
  have h0 : ∀ i : Fin m, (i : ℕ) + 1 = m → (⟨m - 1 - i, by omega⟩ : Fin (m + 1 - 1)).val = 0 :=
    fun i hi => by simp only; omega
  have hx : ∀ i : Fin m, (i : ℕ) + 1 = m → c i * x 0 * c i = x ⟨1, Nat.succ_lt_succ i.pos⟩ := fun i hi =>
    t_mul_x_mul_t _ _ _ (h0 i hi).symm (by rw [h0 i hi])
  have hy : ∀ i : Fin m, (i : ℕ) + 1 = m → c i * y 0 * c i = y ⟨1, Nat.succ_lt_succ i.pos⟩ := fun i hi =>
    t_mul_y_mul_t _ _ _ (h0 i hi).symm (by rw [h0 i hi])
  have hg : GenRel c (x (0 : Fin (m + 1))) (y 0) :=
    { braid :=
        { comm := fun i j h => (t_mul_t_comm _ _ (show m - 1 - (j : ℕ) + 2 ≤ m - 1 - i by omega)).symm
          braid := fun i j h =>
            (t_mul_t_mul_t _ _ (show m - 1 - (j : ℕ) + 1 = m - 1 - i by omega)).symm }
      comm_x := fun i h => t_mul_x_comm (n := m + 1) ⟨m - 1 - i, by omega⟩ 0
        (show (0 : ℕ) ≠ m - 1 - i by omega)
        (show (0 : ℕ) ≠ m - 1 - i + 1 by omega)
      comm_y := fun i h => t_mul_y_comm (n := m + 1) ⟨m - 1 - i, by omega⟩ 0
        (show (0 : ℕ) ≠ m - 1 - i by omega)
        (show (0 : ℕ) ≠ m - 1 - i + 1 by omega)
      refl_x := fun i h => by
        rw [hx i h, mul_assoc (x 0) (c i) (x 0), mul_assoc (x 0), hx i h]
        exact x_mul_x _ _
      refl_y := fun i h => by
        rw [hy i h, mul_assoc (y 0) (c i) (y 0), mul_assoc (y 0), hy i h]
        exact y_mul_y _ _
      cross := fun i h => by
        have e : x (0 : Fin (m + 1)) * y ⟨1, by omega⟩ =
            y ⟨1, by omega⟩ * x 0 * c i ^ 2 := by
          have h' := mk_eq_of_mem (n := m + 1)
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
              ⟨⟨m - 1 - i, by omega⟩, 0, ⟨1, by omega⟩, h0 i h, rfl, rfl, rfl⟩)
          simp only [map_mul, map_pow] at h'
          exact h'
        rw [← hy i h] at e
        calc c i * y 0 * c i * x 0 = c i * y 0 * c i * x 0 * c i ^ 2 * (c i ^ 2)⁻¹ :=
              (mul_inv_cancel_right _ _).symm
          _ = x 0 * (c i * y 0 * c i) * (c i ^ 2)⁻¹ := by rw [← e]
          _ = x 0 * c i * y 0 * (c i)⁻¹ := by rw [pow_two]; group }
  obtain ⟨φ, hc, hX, hY⟩ := exists_hom hg
  refine ⟨φ, MonoidHom.range_eq_top.1 (eq_top_iff.2 fun z _ =>
    PresentedGroup.generated_by _ φ.range ?_ z), hc, hX, hY⟩
  have hT : ∀ i : Fin (m + 1 - 1), t i ∈ φ.range := fun i =>
    ⟨exchange True ⟨m - 1 - i, by omega⟩, (hc _).trans (congrArg t (Fin.ext (by simp only; omega)))⟩
  have hgen : ∀ (j : ℕ) (hj : j < m + 1), x ⟨j, hj⟩ ∈ φ.range ∧ y ⟨j, hj⟩ ∈ φ.range := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨⟨_, hX⟩, ⟨_, hY⟩⟩
    | succ j ih =>
      intro hj
      rw [← t_mul_x_mul_t ⟨j, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl rfl,
        ← t_mul_y_mul_t ⟨j, by omega⟩ ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl rfl]
      exact ⟨mul_mem (mul_mem (hT _) (ih _).1) (hT _), mul_mem (mul_mem (hT _) (ih _).2) (hT _)⟩
  rintro (i | i | i)
  exacts [(hgen i i.isLt).1, (hgen i i.isLt).2, hT i]

/-- An invertible matrix over the field with seven elements from an inverse given with it. -/
def unitSeven (A B : Matrix (Fin 3) (Fin 3) (ZMod 7)) (h : A * B = 1) (h' : B * A = 1) :
    (Matrix (Fin 3) (Fin 3) (ZMod 7))ˣ :=
  ⟨A, B, h, h'⟩

/-- The cross relation with the two loops interchanged fails: clock and shift matrices with a
scalar exchange separate the horizontal from the vertical loop and fix the sense of the half
turn against them. -/
theorem swapped_cross_ne :
    exchange True (n := 1 + 1) 0 * horizontalLoop True (Fin.last 1) * exchange True (n := 1 + 1) 0 * verticalLoop True (Fin.last 1) ≠
      verticalLoop True (Fin.last 1) * exchange True (n := 1 + 1) 0 * horizontalLoop True (Fin.last 1) *
        (exchange True (n := 1 + 1) 0)⁻¹ := by
  obtain ⟨φ, hc, hx, hy⟩ := exists_hom (m := 1)
    (c := fun _ => unitSeven !![4, 0, 0; 0, 4, 0; 0, 0, 4] !![2, 0, 0; 0, 2, 0; 0, 0, 2]
      (by decide) (by decide))
    (x := unitSeven !![1, 0, 0; 0, 2, 0; 0, 0, 4] !![1, 0, 0; 0, 4, 0; 0, 0, 2]
      (by decide) (by decide))
    (y := unitSeven !![0, 0, 1; 1, 0, 0; 0, 1, 0] !![0, 1, 0; 0, 0, 1; 1, 0, 0]
      (by decide) (by decide))
    { braid := ⟨fun i j h => absurd h (by have := j.isLt; omega),
        fun i j h => absurd h (by have := j.isLt; omega)⟩
      comm_x := fun i h => absurd h (by have := i.isLt; omega)
      comm_y := fun i h => absurd h (by have := i.isLt; omega)
      refl_x := fun _ _ => Units.ext (by decide)
      refl_y := fun _ _ => Units.ext (by decide)
      cross := fun _ _ => Units.ext (by decide) }
  intro h
  have h' := congrArg φ h
  simp only [map_mul, map_inv, hc, hx, hy] at h'
  rw [Units.ext_iff] at h'
  exact absurd h' (by decide)

/-- A lift to `ℝ` of the image of a loop in the circle grows by one if the loop is homotopic to
one whose image winds once at constant speed. -/
theorem lift_apply_one {X : Type*} [TopologicalSpace X] {x : X} {ρ : Path x x}
    (F : C(X, AddCircle (1 : ℝ))) (γ : Path x x) {a : ℝ}
    (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ρ))
    (L : C(I, ℝ)) (hL : ∀ t, (L t : AddCircle (1 : ℝ)) = F (γ t))
    (hρ : ∀ t : I, F (ρ t) = ((a + t : ℝ) : AddCircle (1 : ℝ)))
    (ha : (L 0 : AddCircle (1 : ℝ)) = (a : AddCircle (1 : ℝ))) : L 1 = L 0 + 1 := by
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  have h := Path.Homotopic.Quotient.eq.1 hγ
  let M : C(I, ℝ) := ⟨fun t => L 0 + (t : ℝ), by fun_prop⟩
  have h₁ : (F.comp γ.toContinuousMap) 0 = ((L 0 : ℝ) : AddCircle (1 : ℝ)) := (hL 0).symm
  have h₂ : (F.comp ρ.toContinuousMap) 0 = ((L 0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [hL 0]; simp
  have e := cov.liftPath_apply_one_eq_of_homotopicRel (Nonempty.map (fun H => H.compContinuousMap F) h)
    (L 0) h₁ h₂
  have e₁ : L = cov.liftPath (F.comp γ.toContinuousMap) (L 0) h₁ :=
    (cov.eq_liftPath_iff' h₁).2 ⟨funext hL, rfl⟩
  have e₂ : M = cov.liftPath (F.comp ρ.toContinuousMap) (L 0) h₂ :=
    (cov.eq_liftPath_iff' h₂).2 ⟨funext fun t => by
      simp only [M, Function.comp_apply, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
        Path.coe_toContinuousMap, AddCircle.coe_add, ha, hρ], by simp [M]⟩
  rw [← e₁, ← e₂] at e
  simpa [M] using e

/-- The parity of the exchanges and the two winding numbers. -/
theorem exists_windingHom (m : ℕ) :
    ∃ φ : PuncturedTorusBraidGroup True (m + 1) →* Multiplicative (ZMod 2 × ℤ × ℤ),
      (∀ i : Fin (m + 1 - 1), φ (exchange True i) = Multiplicative.ofAdd (1, 0, 0)) ∧
        φ (horizontalLoop True (Fin.last m)) = Multiplicative.ofAdd (0, 1, 0) ∧
        φ (verticalLoop True (Fin.last m)) = Multiplicative.ofAdd (0, 0, 1) := by
  have hd : (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ℤ), (0 : ℤ)))⁻¹ =
      Multiplicative.ofAdd ((1 : ZMod 2), (0 : ℤ), (0 : ℤ)) :=
    congrArg Multiplicative.ofAdd (by simp [Prod.neg_mk])
  obtain ⟨φ, hφ⟩ := exists_hom (m := m)
    (c := fun _ => Multiplicative.ofAdd ((1 : ZMod 2), (0 : ℤ), (0 : ℤ)))
    (x := Multiplicative.ofAdd (0, 1, 0)) (y := Multiplicative.ofAdd (0, 0, 1))
    { braid := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      comm_x := fun _ _ => Commute.all _ _
      comm_y := fun _ _ => Commute.all _ _
      refl_x := fun _ _ => by simp only [mul_comm, mul_left_comm]
      refl_y := fun _ _ => by simp only [mul_comm, mul_left_comm]
      cross := fun _ _ => by
        rw [hd]
        simp only [mul_comm, mul_left_comm] }
  exact ⟨φ, hφ.1, hφ.2⟩

/-- No loop `X_n^a Y_n^b` other than `1` is contractible. -/
theorem zpow_mul_zpow_injective (m : ℕ) :
    Function.Injective fun p : ℤ × ℤ => horizontalLoop True (Fin.last m) ^ p.1 * verticalLoop True (Fin.last m) ^ p.2 := by
  obtain ⟨φ, -, hx, hy⟩ := exists_windingHom m
  intro p q h
  have h' := congrArg (fun g => (φ g).toAdd.2) h
  simp only [map_mul, map_zpow, hx, hy, toAdd_mul, toAdd_zpow, toAdd_ofAdd, Prod.snd_add] at h'
  simpa [Prod.ext_iff] using h'

/-- The translation along the horizontal cycle is not the one along the vertical cycle. -/
theorem horizontalLoop_ne_verticalLoop (m : ℕ) : horizontalLoop True (Fin.last m) ≠ verticalLoop True (Fin.last m) := by
  intro h
  exact absurd (zpow_mul_zpow_injective m (a₁ := (1, 0)) (a₂ := (0, 1)) (by simpa using h))
    (by simp)

/-- The translations are not trivial. -/
theorem horizontalLoop_ne_one (m : ℕ) : horizontalLoop True (Fin.last m) ≠ 1 ∧ verticalLoop True (Fin.last m) ≠ 1 := by
  constructor <;> intro h
  · exact absurd (zpow_mul_zpow_injective m (a₁ := (1, 0)) (a₂ := (0, 0)) (by simpa using h))
      (by simp)
  · exact absurd (zpow_mul_zpow_injective m (a₁ := (0, 1)) (a₂ := (0, 0)) (by simpa using h))
      (by simp)

/-- An exchange is not trivial and is no product of powers of the two translations. -/
theorem exchange_ne_zpow (m : ℕ) (i : Fin (m + 1 - 1)) (a b : ℤ) :
    exchange True i ≠ horizontalLoop True (Fin.last m) ^ a * verticalLoop True (Fin.last m) ^ b := by
  obtain ⟨φ, hc, hx, hy⟩ := exists_windingHom m
  intro h
  have h' := congrArg φ h
  rw [map_mul, map_zpow, map_zpow, hc, hx, hy] at h'
  have h'' := congrArg (fun g => g.toAdd.1) h'
  simp at h''

/-- An exchange is not trivial. -/
theorem exchange_ne_one (m : ℕ) (i : Fin (m + 1 - 1)) : exchange True (n := m + 1) i ≠ 1 := by
  simpa using exchange_ne_zpow m i 0 0

/-- The exchanges of three points go to the neighbouring transpositions. -/
theorem exists_perm_three : ∃ φ : PuncturedTorusBraidGroup True 3 →* Equiv.Perm (Fin 3),
    φ (exchange True (n := 3) 0) = Equiv.swap 0 1 ∧ φ (exchange True (n := 3) 1) = Equiv.swap 1 2 ∧
      φ (horizontalLoop True (Fin.last 2)) = 1 ∧ φ (verticalLoop True (Fin.last 2)) = 1 := by
  obtain ⟨φ, hc, hx, hy⟩ := exists_hom (m := 2)
    (c := ![Equiv.swap (0 : Fin 3) 1, Equiv.swap 1 2]) (x := 1) (y := 1)
    { braid :=
        ⟨fun i j h => absurd h (by have := j.isLt; omega),
          fun i j h => by revert i j; decide⟩
      comm_x := fun _ _ => Commute.one_right _
      comm_y := fun _ _ => Commute.one_right _
      refl_x := fun _ _ => by simp
      refl_y := fun _ _ => by simp
      cross := by decide }
  exact ⟨φ, hc 0, hc 1, hx, hy⟩

/-- Neighbouring exchanges do not commute. -/
theorem exchange_mul_exchange_ne :
    exchange True (n := 3) 0 * exchange True 1 ≠ exchange True 1 * exchange True (n := 3) 0 := by
  obtain ⟨φ, h0, h1, -⟩ := exists_perm_three
  intro h
  have h' := congrArg φ h
  rw [map_mul, map_mul, h0, h1] at h'
  exact absurd h' (by decide)

/-- One point: the two loops do not commute on the punctured torus. -/
theorem horizontalLoop_mul_verticalLoop_ne :
    horizontalLoop True (Fin.last 0) * verticalLoop True (Fin.last 0) ≠ verticalLoop True (Fin.last 0) * horizontalLoop True (Fin.last 0) := by
  obtain ⟨φ, -, hx, hy⟩ := exists_hom (m := 0) (c := Fin.elim0)
    (x := Equiv.swap (0 : Fin 3) 1) (y := Equiv.swap 1 2)
    { braid := ⟨fun i => i.elim0, fun i => i.elim0⟩
      comm_x := fun i => i.elim0
      comm_y := fun i => i.elim0
      refl_x := fun i => i.elim0
      refl_y := fun i => i.elim0
      cross := fun i => i.elim0 }
  intro h
  have h' := congrArg φ h
  rw [map_mul, map_mul, hx, hy] at h'
  exact absurd h' (by decide)

/-- One point: some representation sends the two loops to transpositions that do not commute,
so the puncture cannot be filled in. -/
theorem exists_noncommuting_hom_one :
    ∃ φ : PuncturedTorusBraidGroup True (0 + 1) →* Equiv.Perm (Fin 3),
      φ (horizontalLoop True (Fin.last 0)) * φ (verticalLoop True (Fin.last 0)) ≠ φ (verticalLoop True (Fin.last 0)) * φ (horizontalLoop True (Fin.last 0)) := by
  obtain ⟨φ, -, hx, hy⟩ := exists_hom (m := 0) (c := Fin.elim0)
    (x := Equiv.swap (0 : Fin 3) 1) (y := Equiv.swap 1 2)
    { braid := ⟨fun i => i.elim0, fun i => i.elim0⟩
      comm_x := fun i => i.elim0
      comm_y := fun i => i.elim0
      refl_x := fun i => i.elim0
      refl_y := fun i => i.elim0
      cross := fun i => i.elim0 }
  exact ⟨φ, by rw [hx, hy]; decide⟩

/-- An invertible matrix from an inverse given with it. -/
def unitOf (A B : Matrix (Fin 2) (Fin 2) (ZMod 5)) (h : A * B = 1) (h' : B * A = 1) :
    (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ :=
  ⟨A, B, h, h'⟩

/-- Two points: the exchange is not an involution. -/
theorem exchange_sq_ne_one : exchange True (n := 2) 0 ^ 2 ≠ 1 := by
  obtain ⟨φ, hc, -⟩ := exists_hom (m := 1)
    (c := fun _ => unitOf !![2, 0; 0, 2] !![3, 0; 0, 3] (by decide) (by decide))
    (x := unitOf !![0, 1; 1, 0] !![0, 1; 1, 0] (by decide) (by decide))
    (y := unitOf !![1, 0; 0, 4] !![1, 0; 0, 4] (by decide) (by decide))
    { braid := ⟨fun i j h => absurd h (by have := j.isLt; omega),
        fun i j h => absurd h (by have := j.isLt; omega)⟩
      comm_x := fun i h => absurd h (by have := i.isLt; omega)
      comm_y := fun i h => absurd h (by have := i.isLt; omega)
      refl_x := fun _ _ => Units.ext (by decide)
      refl_y := fun _ _ => Units.ext (by decide)
      cross := fun _ _ => Units.ext (by decide) }
  intro h
  have h' := congrArg φ h
  rw [map_pow, map_one, hc, Units.ext_iff] at h'
  exact absurd h' (by decide)

/-- One point: along the horizontal loop the first coordinate winds once in the positive
direction, so a lift of it to `ℝ` grows by one on every loop of this class. -/
theorem horizontalLoop_lift
    (F : C(UnorderedConfigurationSpace (Fin (0 + 1)) (PuncturedTorus True), AddCircle (1 : ℝ)))
    (hF : ∀ f h, F (config True f h) = ((f 0).1 : AddCircle (1 : ℝ)))
    (γ : Path (basepoint True (0 + 1)) (basepoint True (0 + 1)))
    (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = horizontalLoop True (Fin.last 0))
    (L : C(I, ℝ)) (hL : ∀ t, (L t : AddCircle (1 : ℝ)) = F (γ t)) : L 1 = L 0 + 1 :=
  lift_apply_one (a := (basePoints (0 + 1) 0).1) F γ hγ L hL (fun t => by
    refine (hF (translatePoints (Fin.last 0) (1, 0) t) (isAdmissible_translate (Fin.last 0) (1, 0) (by simp) t)).trans ?_
    simp [translatePoints])
    (by rw [← hF (basePoints (0 + 1)) (isAdmissible_base _), hL, Path.source]; rfl)

/-- One point: along the vertical loop the second coordinate winds once in the positive
direction. -/
theorem verticalLoop_lift
    (F : C(UnorderedConfigurationSpace (Fin (0 + 1)) (PuncturedTorus True), AddCircle (1 : ℝ)))
    (hF : ∀ f h, F (config True f h) = ((f 0).2 : AddCircle (1 : ℝ)))
    (γ : Path (basepoint True (0 + 1)) (basepoint True (0 + 1)))
    (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = verticalLoop True (Fin.last 0))
    (L : C(I, ℝ)) (hL : ∀ t, (L t : AddCircle (1 : ℝ)) = F (γ t)) : L 1 = L 0 + 1 :=
  lift_apply_one (a := (basePoints (0 + 1) 0).2) F γ hγ L hL (fun t => by
    refine (hF (translatePoints (Fin.last 0) (0, 1) t) (isAdmissible_translate (Fin.last 0) (0, 1) (by simp) t)).trans ?_
    simp [translatePoints])
    (by rw [← hF (basePoints (0 + 1)) (isAdmissible_base _), hL, Path.source]; rfl)

/-- With `punctured = False` no point of the torus is missing, and with `punctured = True` only
the origin is. -/
theorem mem_surface (p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :
    (∃ q : PuncturedTorus False, q.1 = p) ∧ ((∃ q : PuncturedTorus True, q.1 = p) ↔ p ≠ 0) :=
  ⟨⟨⟨p, False.elim⟩, rfl⟩, ⟨fun ⟨q, e⟩ => e ▸ q.2 trivial, fun h => ⟨⟨p, fun _ => h⟩, rfl⟩⟩⟩

/-- The surface with `punctured = False` is compact. -/
theorem compactSpace_closed : CompactSpace (PuncturedTorus False) :=
  isCompact_iff_compactSpace.1 <| show IsCompact {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | False → p ≠ 0} by
    rw [show {p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) | False → p ≠ 0} = Set.univ from
      Set.eq_univ_of_forall fun _ h => h.elim]
    exact isCompact_univ

/-- For `punctured = False` the configurations are those of the torus itself. -/
theorem exists_homeomorph_torus (n : ℕ) :
    ∃ e : UnorderedConfigurationSpace (Fin n) (PuncturedTorus False) ≃ₜ
        UnorderedConfigurationSpace (Fin n) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)),
      ∀ f h, e (config False f h) =
        UnorderedConfigurationSpace.mk ⟨fun i => torusPoint (f i), h.2⟩ :=
  ⟨{ toFun := UnorderedConfigurationSpace.map Subtype.val Subtype.val_injective
     invFun := UnorderedConfigurationSpace.map (fun p => ⟨p, False.elim⟩)
       fun _ _ h => congrArg Subtype.val h
     left_inv := fun S => by
       obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective S
       rfl
     right_inv := fun S => by
       obtain ⟨w, rfl⟩ := UnorderedConfigurationSpace.mk_surjective S
       rfl
     continuous_toFun := UnorderedConfigurationSpace.continuous_map continuous_subtype_val _
     continuous_invFun :=
       UnorderedConfigurationSpace.continuous_map (continuous_id.subtype_mk _) _ },
    fun _ _ => rfl⟩

/-- On the closed torus the standard loops satisfy every relation of Jordan's elliptic braid
group: its generators `X_i`, `Y_i`, `T_i` go to the loops numbered from the last point. -/
theorem exists_hom_closedTorus (m : ℕ) :
    ∃ ρ : TorusBraidGroup (m + 1) →* PuncturedTorusBraidGroup False (m + 1),
      (∀ i : Fin (m + 1 - 1), ρ (TorusBraidGroup.T i) =
        exchange False (⟨m - 1 - i, by omega⟩ : Fin (m + 1 - 1))) ∧
      ∀ j : Fin (m + 1), ρ (TorusBraidGroup.X j) = horizontalLoop False j.rev ∧
        ρ (TorusBraidGroup.Y j) = verticalLoop False j.rev :=
  exists_torusBraidGroup_hom_loops m

/-- One point: the two loops commute on the closed torus. -/
theorem commute_loops_closed :
    Commute (horizontalLoop False (Fin.last 0)) (verticalLoop False (Fin.last 0)) := by
  obtain ⟨ρ, -, h⟩ := exists_torusBraidGroup_hom_loops 0
  obtain ⟨hx, hy⟩ := h 0
  rw [show (Fin.rev (0 : Fin (0 + 1))) = Fin.last 0 from rfl] at hx hy
  rw [← hx, ← hy]
  exact Commute.map (PresentationSanity.x_mul_y_one : Commute _ _) ρ

/-- One point: filling in the puncture cannot be undone, as no homomorphism from the group of the
closed torus to that of the punctured torus carries the two loops to the two loops. -/
theorem no_hom_unfill :
    ¬ ∃ φ : PuncturedTorusBraidGroup False (0 + 1) →* PuncturedTorusBraidGroup True (0 + 1),
      φ (horizontalLoop False (Fin.last 0)) = horizontalLoop True (Fin.last 0) ∧
        φ (verticalLoop False (Fin.last 0)) = verticalLoop True (Fin.last 0) := by
  rintro ⟨φ, hx, hy⟩
  refine horizontalLoop_mul_verticalLoop_ne ?_
  rw [← hx, ← hy]
  exact (commute_loops_closed.map φ).eq

/-- Filling in the puncture carries the standard loops to the standard loops. -/
theorem exists_fill (n : ℕ) :
    ∃ φ : PuncturedTorusBraidGroup True n →* PuncturedTorusBraidGroup False n,
      (∀ i, φ (exchange True i) = exchange False i) ∧
      ∀ j : Fin n, φ (horizontalLoop True j) = horizontalLoop False j ∧
        φ (verticalLoop True j) = verticalLoop False j :=
  ⟨fill n, fill_exchange, fun j => ⟨fill_horizontalLoop j, fill_verticalLoop j⟩⟩

/-- The translations of neighbouring points: Jordan's `T X T = X'` and `T Y T = Y'`. -/
theorem translations_succ (m : ℕ) (i : Fin m) :
    horizontalLoop True i.castSucc =
        exchange True (n := m + 1) i * horizontalLoop True i.succ * exchange True (n := m + 1) i ∧
      verticalLoop True i.castSucc =
        exchange True (n := m + 1) i * verticalLoop True i.succ * exchange True (n := m + 1) i :=
  ⟨horizontalLoop_castSucc i, verticalLoop_castSucc i⟩

/-- The translations of two different points differ. -/
theorem loops_two_ne :
    horizontalLoop True (0 : Fin (1 + 1)) ≠ horizontalLoop True (1 : Fin (1 + 1)) ∧
      verticalLoop True (0 : Fin (1 + 1)) ≠ verticalLoop True (1 : Fin (1 + 1)) := by
  obtain ⟨φ, hc, hx, hy⟩ := exists_hom (m := 1)
    (c := fun _ => unitSeven !![4, 0, 0; 0, 4, 0; 0, 0, 4] !![2, 0, 0; 0, 2, 0; 0, 0, 2]
      (by decide) (by decide))
    (x := unitSeven !![1, 0, 0; 0, 2, 0; 0, 0, 4] !![1, 0, 0; 0, 4, 0; 0, 0, 2]
      (by decide) (by decide))
    (y := unitSeven !![0, 0, 1; 1, 0, 0; 0, 1, 0] !![0, 1, 0; 0, 0, 1; 1, 0, 0]
      (by decide) (by decide))
    { braid := ⟨fun i j h => absurd h (by have := j.isLt; omega),
        fun i j h => absurd h (by have := j.isLt; omega)⟩
      comm_x := fun i h => absurd h (by have := i.isLt; omega)
      comm_y := fun i h => absurd h (by have := i.isLt; omega)
      refl_x := fun _ _ => Units.ext (by decide)
      refl_y := fun _ _ => Units.ext (by decide)
      cross := fun _ _ => Units.ext (by decide) }
  obtain ⟨eX, eY⟩ := translations_succ 1 0
  constructor <;> intro h
  · have h' := congrArg φ (eX.symm.trans h)
    simp only [map_mul, hc, show Fin.succ (0 : Fin 1) = Fin.last 1 from rfl,
      show (1 : Fin (1 + 1)) = Fin.last 1 from rfl, hx] at h'
    rw [Units.ext_iff] at h'
    exact absurd h' (by decide)
  · have h' := congrArg φ (eY.symm.trans h)
    simp only [map_mul, hc, show Fin.succ (0 : Fin 1) = Fin.last 1 from rfl,
      show (1 : Fin (1 + 1)) = Fin.last 1 from rfl, hy] at h'
    rw [Units.ext_iff] at h'
    exact absurd h' (by decide)

end PuncturedTorusSanity

end EllipticBraid

end
