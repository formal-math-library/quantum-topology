/-
Tests for the symplectic representation.
-/
import Canon.Lemmas.FurtherTheory.BoundaryStabilizer
import Canon.Published3.Surface.SymplecticRep

/-!
# Tests for the symplectic representation

The mapping class group maps onto the symplectic group, and the kernel is the Torelli group.  The
matrix of a Dehn twist of the torus with a hole is computed.
-/

namespace Published3.SymplecticRepSanity

open BoundaryAut

variable {g : ℕ}

/-- The symplectic representation is surjective: the mapping class group maps onto `Sp(2g, ℤ)`. -/
theorem toSp_surjective (g : ℕ) : Function.Surjective (toSp g) := by
  rintro ⟨A, hA⟩
  obtain ⟨a, ha, rfl⟩ := (FurtherTheory.BoundaryStabilizer.exists_exponentMatrix_eq_iff A).2 hA
  let l : Fin g ⊕ Fin g ≃ Fin g × Fin 2 := Equiv.ofBijective letter ⟨letter_injective, by
    rintro ⟨i, j⟩
    fin_cases j
    exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]⟩
  let e : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g × Fin 2) := FreeGroup.freeGroupCongr l
  have hw : e (Surface.surfaceRelator g) = .mk (FlatConnection.surfaceWord g) := by
    rw [mk_surfaceWord]
    refine (FurtherTheory.BoundaryStabilizer.map_surfaceRelator e.toMonoidHom).trans ?_
    rfl
  have h1 : MulAut.congr e a ∈ BoundaryAut g := by
    refine MulAction.mem_stabilizer_iff.2 ?_
    show e (a (e.symm _)) = _
    rw [← hw, e.symm_apply_apply, ha]
  refine ⟨⟨_, h1⟩, Subtype.ext (Matrix.ext fun p q => ?_)⟩
  have h2 : ∀ w, (exponents (e w)).toAdd p =
      (FurtherTheory.BoundaryStabilizer.exponent p w).toAdd := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x =>
      show (exponents (.of (letter x))).toAdd p = _
      simp [exponents, FurtherTheory.BoundaryStabilizer.exponent, letter_injective.eq_iff, eq_comm]
    | inv_of x h => simp [h]
    | mul a b ha hb => simp [ha, hb]
  have h3 : MulAut.congr e a (.of (letter q)) = e (a (.of q)) :=
    congrArg (fun w => e (a w)) (e.symm_apply_apply (.of q))
  show (exponents (MulAut.congr e a (.of (letter q)))).toAdd p = _
  rw [h3]
  exact h2 _

/-- **The kernel of the symplectic representation is the Torelli group.** -/
theorem ker_toSp (g : ℕ) : (toSp g).ker = (torelli g).subgroupOf (BoundaryAut g) := by
  have h : ∀ w : FreeGroup (Fin g × Fin 2), Abelianization.of w =
      ∏ p, Abelianization.of (.of (letter p)) ^ (exponents w).toAdd p := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x =>
      obtain ⟨q, rfl⟩ : ∃ q, letter q = x := by
        obtain ⟨i, j⟩ := x
        fin_cases j
        exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]
      have h1 : ∀ p, (exponents (.of (letter q))).toAdd p = if p = q then 1 else 0 := fun p => by
        simp [exponents, letter_injective.eq_iff]
      simp_rw [h1]
      simp
    | inv_of x h => simp [h]
    | mul a b ha hb => simp [ha, hb, zpow_add, Finset.prod_mul_distrib]
  ext φ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro h1
    refine ⟨φ.2, fun w => ?_⟩
    have h2 : matrix φ.1 = 1 := congrArg Subtype.val h1
    have h3 := matrix_mulVec φ.1 w
    rw [h2, Matrix.one_mulVec] at h3
    rw [h, ← h3, ← h]
  · rintro ⟨-, h1⟩
    refine Subtype.ext (Matrix.ext fun p q => ?_)
    have h2 : exponents (φ.1 (.of (letter q))) = exponents (.of (letter q)) :=
      congrArg (Abelianization.lift exponents) (h1 (.of (letter q)))
    show (exponents (φ.1 (.of (letter q)))).toAdd p =
      (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) p q
    rw [h2]
    simp [exponents, Matrix.one_apply, letter_injective.eq_iff]

/-- On the torus with a hole the Dehn twist `a ↦ a b`, `b ↦ b` takes the class of `a` to the class
`a + b`, so its matrix has the columns `(1, 1)` and `(0, 1)`. -/
theorem toSp_twist : ∃ φ : BoundaryAut 1,
    φ.1 (.of (0, 0)) = .of (0, 0) * .of (0, 1) ∧ φ.1 (.of (0, 1)) = .of (0, 1) ∧
      (toSp 1 φ).1 = Matrix.fromBlocks 1 0 1 1 := by
  let φ : BoundaryAut 1 := ofImages
    (fun x => if x.2 = 0 then .of (0, 0) * .of (0, 1) else .of (0, 1))
    (fun x => if x.2 = 0 then .of (0, 0) * (.of (0, 1))⁻¹ else .of (0, 1))
    (by decide) (by decide) (by decide)
  have h0 : φ.1 (.of (0, 0)) = .of (0, 0) * .of (0, 1) := ofImages_of ..
  have h1 : φ.1 (.of (0, 1)) = .of (0, 1) := ofImages_of ..
  refine ⟨φ, h0, h1, Matrix.ext fun p q => ?_⟩
  show (exponents (φ.1 (.of (letter q)))).toAdd p = _
  fin_cases p <;> fin_cases q <;> simp [letter, h0, h1, exponents]

end Published3.SymplecticRepSanity
