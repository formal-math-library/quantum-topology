/-
Tests for the left invariant derivations of the coordinate ring of the general linear group.
-/
import Mathlib.RingTheory.Derivation.Lie
import Canon.Published3.LinearAlgebraicGroup.LeftInvariantDerivation

/-!
# Tests for `Published3.LinearAlgebraicGroup.leftInvariantDerivation`

The derivation `δ_X` takes the matrix entries of `g` to those of `g X`.  It is left invariant, every
left invariant derivation is `δ_X` for exactly one matrix `X`, and the commutator of `δ_X` and `δ_Y`
is `δ_[X, Y]`.
-/

namespace Published3.LinearAlgebraicGroup.LeftInvariantDerivationTest

open _root_.LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix entry `g i j` as a regular function of `g`. -/
def entry (i j : n) : regularFunctions n ℂ :=
  ⟨fun g => (g : Matrix n n ℂ) i j, entry_mem_regularFunctions ℂ i j⟩

open scoped Matrix.Norms.L2Operator in
/-- **Values.**  The derivation `δ_X` takes the entry `(i, j)` of `g` to the entry `(i, j)` of
`g X`. -/
theorem leftInvariantDerivation_entry (X : Matrix n n ℂ) (i j : n) :
    leftInvariantDerivation X (entry i j) = ∑ k, X k j • entry i k := by
  refine Subtype.ext (funext fun g => ?_)
  have hexp : HasDerivAt (fun z : ℂ => (g : Matrix n n ℂ) * NormedSpace.exp (z • X))
      ((g : Matrix n n ℂ) * X) 0 := by
    simpa using (hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)).const_mul (g : Matrix n n ℂ)
  have h := ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℂ) hexp).deriv
  refine h.trans ?_
  simp [entry, Matrix.mul_apply, mul_comm]

/-- The determinant as a regular function. -/
def det : regularFunctions n ℂ :=
  ⟨fun g => (g : Matrix n n ℂ).det, det_mem_regularFunctions ℂ⟩

/-- The inverse of the determinant as a regular function. -/
noncomputable def detInv : regularFunctions n ℂ :=
  ⟨fun g => ((g : Matrix n n ℂ).det)⁻¹, det_inv_mem_regularFunctions ℂ⟩

/-- A derivation of the regular functions is determined by its values on the matrix entries. -/
theorem derivation_ext {D D' : Derivation ℂ (regularFunctions n ℂ) (regularFunctions n ℂ)}
    (h : ∀ i j, D (entry i j) = D' (entry i j)) : D = D' := by
  have hdet : D det = D' det := by
    have e : (det : regularFunctions n ℂ) =
        ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, entry (σ i) i := by
      refine Subtype.ext (funext fun g => ?_)
      simp [det, entry, Matrix.det_apply']
    have hmem : (det : regularFunctions n ℂ) ∈
        Algebra.adjoin ℂ (Set.range fun p : n × n => entry p.1 p.2) := by
      rw [e]
      refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.smul_mem _ (Subalgebra.prod_mem _ ?_) _
      exact fun i _ => Algebra.subset_adjoin ⟨(σ i, i), rfl⟩
    refine Derivation.eqOn_adjoin ?_ hmem
    rintro _ ⟨p, rfl⟩
    exact h p.1 p.2
  have hinv : (detInv : regularFunctions n ℂ) * det = 1 := by
    refine Subtype.ext (funext fun g => ?_)
    exact inv_mul_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  refine Derivation.ext_of_adjoin_eq_top _ Algebra.adjoin_adjoin_coe_preimage ?_
  rintro f (⟨p, hp⟩ | hf)
  · rw [show f = entry p.1 p.2 from Subtype.ext hp.symm]
    exact h p.1 p.2
  · rw [show f = detInv from Subtype.ext hf, D.leibniz_of_mul_eq_one hinv,
      D'.leibniz_of_mul_eq_one hinv, hdet]

/-- **The bracket.**  The commutator of `δ_X` and `δ_Y` is `δ_[X, Y]`, where
`[X, Y] = X Y - Y X`. -/
theorem lie_leftInvariantDerivation (X Y : Matrix n n ℂ) :
    ⁅leftInvariantDerivation X, leftInvariantDerivation Y⁆ =
      leftInvariantDerivation (X * Y - Y * X) := by
  refine derivation_ext fun i j => ?_
  have key : ∀ A B : Matrix n n ℂ, leftInvariantDerivation A (leftInvariantDerivation B (entry i j))
      = ∑ k, (A * B) k j • entry i k := fun A B => by
    simp only [leftInvariantDerivation_entry, map_sum, Derivation.map_smul, Finset.smul_sum,
      smul_smul, Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [Derivation.commutator_apply, key, key, leftInvariantDerivation_entry,
    ← Finset.sum_sub_distrib]
  simp only [Matrix.sub_apply, sub_smul]

/-- **Left invariance.**  The derivation `δ_X` commutes with the left translations. -/
theorem leftInvariantDerivation_translate (X : Matrix n n ℂ) (f : regularFunctions n ℂ)
    (h g : GL n ℂ) :
    (leftInvariantDerivation X
      ⟨fun g => (f : GL n ℂ → ℂ) (h * g), translate_left_mem_regularFunctions h f.2⟩ :
        GL n ℂ → ℂ) g = (leftInvariantDerivation X f : GL n ℂ → ℂ) (h * g) := by
  change deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (h * (g * expUnit (z • X)))) 0 =
    deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (h * g * expUnit (z • X))) 0
  simp only [mul_assoc]

/-- **All left invariant derivations.**  A derivation of the regular functions that commutes with
the left translations is `δ_X` for exactly one matrix `X`. -/
theorem existsUnique_leftInvariantDerivation
    (D : Derivation ℂ (regularFunctions n ℂ) (regularFunctions n ℂ))
    (hD : ∀ (f : regularFunctions n ℂ) (h g : GL n ℂ),
      (D ⟨fun g => (f : GL n ℂ → ℂ) (h * g), translate_left_mem_regularFunctions h f.2⟩ :
        GL n ℂ → ℂ) g = (D f : GL n ℂ → ℂ) (h * g)) :
    ∃! X, leftInvariantDerivation X = D := by
  have hone : ∀ (X : Matrix n n ℂ) (i j : n),
      (leftInvariantDerivation X (entry i j) : GL n ℂ → ℂ) 1 = X i j := fun X i j => by
    rw [leftInvariantDerivation_entry]
    simp [entry, Matrix.one_apply]
  refine ⟨Matrix.of fun i j => (D (entry i j) : GL n ℂ → ℂ) 1, derivation_ext fun i j => ?_,
    fun X hX => ?_⟩
  · refine Subtype.ext (funext fun g => ?_)
    have h1 := hD (entry i j) g 1
    have h2 : (⟨fun a => (entry i j : GL n ℂ → ℂ) (g * a),
        translate_left_mem_regularFunctions g (entry i j).2⟩ : regularFunctions n ℂ) =
        ∑ k, (g : Matrix n n ℂ) i k • entry k j := by
      refine Subtype.ext (funext fun a => ?_)
      simp [entry, Matrix.mul_apply]
    simp only [h2, mul_one, map_sum, Derivation.map_smul] at h1
    rw [← h1, leftInvariantDerivation_entry]
    simp [entry, mul_comm]
  · ext i j
    rw [← hone X i j, hX]
    rfl

/-- **Example.**  For the matrix `X = !![0, 1; 0, 0]` the derivation takes the entry `g 0 1` of a
matrix `g` of size two to the entry `g 0 0`. -/
theorem leftInvariantDerivation_nilpotent (g : GL (Fin 2) ℂ) :
    (leftInvariantDerivation !![0, 1; 0, 0] ⟨fun a => (a : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
      entry_mem_regularFunctions ℂ 0 1⟩ : GL (Fin 2) ℂ → ℂ) g =
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have h := leftInvariantDerivation_entry !![0, 1; 0, 0] (0 : Fin 2) 1
  simp only [entry] at h
  rw [h]
  simp

end Published3.LinearAlgebraicGroup.LeftInvariantDerivationTest
