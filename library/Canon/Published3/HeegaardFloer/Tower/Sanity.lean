/-
Tests for the tower T⁺.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.SmallKnots
import Canon.Lemmas.Links3.KnotFloer.SphereTower
import Canon.Published3.HeegaardFloer.Tower

/-!
# Tests for the tower

* Multiplication by `U` carries the class of `U ^ n` to that of `U ^ (n + 1)`; the class of `1` is
  not zero and that of `U` is. Every element is killed by a power of `U` and divisible by every
  power.
* `U` lowers the degree by two, and there is nothing below the degree of the class of `1`.
* The homology of the complex `B⁺` of the unknot is `T⁺` with the class of `1` in degree zero, and
  in no other degree. The complex without generators has no tower.
-/

namespace Published3

open HeegaardFloer KnotFloer FurtherTheory.SurgeryCone Polynomial
open scoped Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- Multiplication by `U` carries the class of `U ^ n` to that of `U ^ (n + 1)`. -/
theorem X_smul_T (n : ℤ) :
    (X : R[X]) • (Submodule.Quotient.mk (LaurentPolynomial.T n) : PlusTower R) =
      Submodule.Quotient.mk (LaurentPolynomial.T (n + 1)) :=
  LaurentTower.X_smul_cls n

/-- The class of `1` is not zero. -/
theorem one_ne_zero_plusTower : (Submodule.Quotient.mk 1 : PlusTower ℤ) ≠ 0 := by
  rw [← LaurentPolynomial.T_zero]
  exact LaurentTower.cls_zero_ne_zero

/-- The tower is not zero. -/
theorem nontrivial_plusTower : Nontrivial (PlusTower ℤ) :=
  ⟨_, _, one_ne_zero_plusTower⟩

/-- The class of `U` is zero. -/
theorem T_one_eq_zero : (Submodule.Quotient.mk (LaurentPolynomial.T 1) : PlusTower R) = 0 :=
  LaurentTower.cls_eq_zero one_pos

/-- Every element is killed by a power of `U`. -/
theorem exists_pow_smul_eq_zero (a : PlusTower R) : ∃ N : ℕ, (X ^ N : R[X]) • a = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨M, hM⟩ := hp
    obtain ⟨N, hN⟩ := hq
    refine ⟨M + N, ?_⟩
    rw [Submodule.Quotient.mk_add, smul_add, pow_add, mul_smul, mul_smul, hN, smul_zero, add_zero,
      smul_comm, hM, smul_zero]
  | C_mul_T n c =>
    refine ⟨n.natAbs + 1, ?_⟩
    rw [← LaurentTower.smul_cls, smul_comm, LaurentTower.X_pow_smul_cls,
      LaurentTower.cls_eq_zero (by omega), smul_zero]

/-- The class of `U ^ (-1)` has degree two when that of `1` has degree zero. -/
theorem T_neg_one_mem_piece :
    (Submodule.Quotient.mk (LaurentPolynomial.T (-1)) : PlusTower ℤ) ∈ PlusTower.piece 0 2 :=
  AddSubgroup.subset_closure ⟨-1, 1, by norm_num, by simp⟩

/-- Multiplication by `U` lowers the degree by two. -/
theorem X_smul_mem_piece {d k : ℚ} {a : PlusTower R} (ha : a ∈ PlusTower.piece d k) :
    (X : R[X]) • a ∈ PlusTower.piece d (k - 2) := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨n, r, hk, rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨n + 1, r, by rw [hk]; push_cast; ring, ?_⟩
    rw [← LaurentTower.smul_cls, smul_comm, LaurentTower.X_smul_cls, LaurentTower.smul_cls]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

/-- There is nothing below the degree of the class of `1`. -/
theorem piece_eq_bot {d k : ℚ} (h : k < d) :
    (PlusTower.piece d k : AddSubgroup (PlusTower R)) = ⊥ := by
  refine AddSubgroup.closure_eq_bot_iff.2 ?_
  rintro _ ⟨n, r, hk, rfl⟩
  have hn : (0 : ℚ) < n := by linarith
  rw [Set.mem_singleton_iff, ← LaurentTower.smul_cls,
    LaurentTower.cls_eq_zero (by exact_mod_cast hn), smul_zero]

/-- The degree of the bottom of a tower is determined by the homology. -/
theorem HasTowerHomology.unique [Nontrivial R] {B : Type*} {U δ : Module.End R (B →₀ R)}
    {gr : B → ℤ} {c d d' : ℚ} (h : HasTowerHomology U δ gr c d)
    (h' : HasTowerHomology U δ gr c d') : d = d' := by
  suffices ∀ {d d' : ℚ}, HasTowerHomology U δ gr c d → HasTowerHomology U δ gr c d' → d' ≤ d from
    le_antisymm (this h' h) (this h h')
  clear h h' d d'
  rintro d d' ⟨φ, h⟩ ⟨φ', h'⟩
  by_contra hlt
  have h1 : (LaurentTower.cls 0 : PlusTower R) ∈ PlusTower.piece d d :=
    AddSubgroup.subset_closure ⟨0, 1, by simp, by simp [LaurentTower.cls]⟩
  have h2 := (h' d (φ.symm (LaurentTower.cls 0))).1
    ((h d _).2 (by rwa [LinearEquiv.apply_symm_apply]))
  rw [piece_eq_bot (not_le.1 hlt), AddSubgroup.mem_bot, LinearEquiv.map_eq_zero_iff,
    LinearEquiv.map_eq_zero_iff] at h2
  exact LaurentTower.cls_zero_ne_zero h2

/-- A shift of the grading shifts the degree of the bottom. -/
theorem HasTowerHomology.shift {B : Type*} {U δ : Module.End R (B →₀ R)} {gr : B → ℤ} {c d : ℚ}
    (h : HasTowerHomology U δ gr c d) (a : ℚ) : HasTowerHomology U δ gr (c + a) (d + a) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨φ, fun q x => ?_⟩
  have h1 : (PlusTower.piece (d + a) q : AddSubgroup (PlusTower R)) =
      PlusTower.piece d (q - a) := by
    refine congrArg AddSubgroup.closure (Set.ext fun t => exists_congr fun n => exists_congr
      fun r => and_congr_left' ⟨fun e => ?_, fun e => ?_⟩) <;> linarith
  have h2 : ∀ k : ℤ, (k : ℚ) + (c + a) = q ↔ (k : ℚ) + c = q - a := fun k => by
    constructor <;> intro e <;> linarith
  simp only [h1, h2, h]

/-- The homology of the complex `B⁺` of the unknot, which is that of the three-sphere, is `T⁺` with
the class of `1` in degree zero. -/
theorem hasTowerHomology_unknot : HasTowerHomology (bComplex unknotComplex).U
    (bComplex unknotComplex).differential (bComplex unknotComplex).grading 0 0 := by
  obtain ⟨c, hc⟩ := hasSphereColumn_unknotComplex
  obtain ⟨b, hb, -⟩ := hc.exists_sphereSeq
  exact Links.hasTowerHomology_of_isSphereSeq (T := SurgeryFormula.columnTower unknotComplex) hb

/-- It is not `T⁺` with the class of `1` in degree two. -/
theorem not_hasTowerHomology_unknot : ¬ HasTowerHomology (bComplex unknotComplex).U
    (bComplex unknotComplex).differential (bComplex unknotComplex).grading 0 2 :=
  fun h => absurd (h.unique hasTowerHomology_unknot) two_ne_zero

/-- The complex without generators does not have the homology `T⁺`. -/
theorem not_hasTowerHomology_empty : ¬ HasTowerHomology (0 : Module.End ℤ (Empty →₀ ℤ)) 0
    (fun b => b.elim) 0 0 := by
  rintro ⟨φ, -⟩
  have : Subsingleton (polynomialHomology (0 : Module.End ℤ (Empty →₀ ℤ)) 0) :=
    ⟨fun a b => by
      obtain ⟨v, hv, rfl⟩ := PolynomialHomology.exists_cycleClass_eq (Commute.zero_right _) a
      obtain ⟨w, hw, rfl⟩ := PolynomialHomology.exists_cycleClass_eq (Commute.zero_right _) b
      obtain rfl := Subsingleton.elim v w
      rfl⟩
  exact one_ne_zero_plusTower (φ.symm.injective (Subsingleton.elim _ _))

end Published3
