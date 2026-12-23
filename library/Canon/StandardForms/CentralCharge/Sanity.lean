import Canon.StandardForms.CentralCharge
import Canon.Lemmas.StandardForms.CentralCharge.GaloisLabel
import Canon.Lemmas.StandardForms.CentralCharge.Models
import Canon.Lemmas.TensorCat.VecG.Semion

/-!
# Tests for the Galois permutation

* A modular category has exactly one Galois permutation for every automorphism of the algebraic
  numbers; the identity gives the identity, composites give composites, and the image of the unit
  class is the label of the conjugate of the dimensions.
* For the complex vector spaces graded by `ℤ/5`, with S-matrix `(ζ^(xy))`, an automorphism with
  `ζ ↦ ζ²` has the doubling `x ↦ 2x` of the degrees as its Galois permutation, of order four.
* For the quotient category of quantum `sl₂` with the fusion rules of the Ising category, an
  automorphism with `√2 ↦ -√2` exchanges the two invertible classes and fixes the third.
* Super vector spaces, which are not modular, have no Galois permutation.
-/

namespace StandardForms.CentralCharge.Sanity

universe v u

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.VecG groupCohomology.mulAbelianCocycles₃

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Property.  A modular category has exactly one Galois permutation for each automorphism. -/
theorem existsUnique_of_isModular (h : IsModular ℂ θ) (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) :
    ∃! π : Equiv.Perm (SimpleClass C), IsGaloisPermutation θ σ π := by
  obtain ⟨_, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨σ', hσ⟩ := Complex.exists_ringEquiv_extending σ
  simp only [isGaloisPermutation_iff h hσ]
  exact existsUnique_galois_perm ℂ h σ'

/-- Property.  The identity is the Galois permutation of the identity. -/
theorem isGaloisPermutation_one (h : IsModular ℂ θ) :
    IsGaloisPermutation θ 1 (1 : Equiv.Perm (SimpleClass C)) :=
  (isGaloisPermutation_iff (σ' := RingEquiv.refl ℂ) h (fun _ => rfl) _).2 fun _ _ => rfl

/-- Property.  The Galois permutation of a composite is the composite. -/
theorem isGaloisPermutation_mul {σ τ : Gal(algebraicClosure ℚ ℂ/ℚ)}
    {π ρ : Equiv.Perm (SimpleClass C)} (hπ : IsGaloisPermutation θ σ π)
    (hρ : IsGaloisPermutation θ τ ρ) : IsGaloisPermutation θ (σ * τ) (π * ρ) := ⟨hπ.1, fun i j => by
  obtain ⟨h₁, e₁⟩ := hρ.2 i j
  obtain ⟨h₂, e₂⟩ := hπ.2 i (ρ j)
  exact ⟨h₁, (congrArg (fun x => ((σ x : algebraicClosure ℚ ℂ) : ℂ))
    (show τ ⟨_, h₁⟩ = ⟨_, h₂⟩ from Subtype.ext e₁)).trans e₂⟩⟩

/-- Property.  The image of the unit class is the class whose column is the conjugate of the
dimensions. -/
theorem map_ribbonScalarDim (h : IsModular ℂ θ) {σ : Gal(algebraicClosure ℚ ℂ/ℚ)}
    {π : Equiv.Perm (SimpleClass C)} (hπ : IsGaloisPermutation θ σ π) (i : SimpleClass C) :
    ∃ hd : ribbonScalarDim ℂ θ i.out ∈ algebraicClosure ℚ ℂ,
      ((σ ⟨_, hd⟩ : algebraicClosure ℚ ℂ) : ℂ) =
        dualSMatrix ℂ θ i (π (SimpleClass.unit ℂ C)) /
          ribbonScalarDim ℂ θ (π (SimpleClass.unit ℂ C)).out := by
  obtain ⟨_, -⟩ := h.2
  have := Fintype.ofFinite (SimpleClass C)
  have hpre := h.1.2.isPremodularData ℂ
  have h1 := hπ.2 i (SimpleClass.unit ℂ C)
  simp only [h.1.2.dualSMatrix_unit_right ℂ, dualSMatrix_unit_left ℂ, hpre.hd1] at h1
  simpa only [div_one] using h1

/-! ### Graded vector spaces of `ℤ/5` -/

section Five

/-- Example.  Some automorphism sends `ζ` to `ζ²`; its Galois permutation is the doubling of
the degrees, and nothing else. -/
theorem isGaloisPermutation_cyclicFive :
    ∃ (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (hζ : (fifthRoot : ℂ) ∈ algebraicClosure ℚ ℂ),
      ((σ ⟨_, hζ⟩ : algebraicClosure ℚ ℂ) : ℂ) = (fifthRoot : ℂ) ^ 2 ∧
      ∀ π : Equiv.Perm (SimpleClass (VecG ℂ (toCocycle cyclicFive))),
        IsGaloisPermutation (VecG.twist cyclicFive) σ π ↔
          ∀ x, π (classFive x) = classFive (2 * x) := by
  obtain ⟨σ, hm, hσζ⟩ := exists_algEquiv_fifthRoot
  refine ⟨σ, hm, hσζ, fun π => ?_⟩
  have hsurj : Function.Surjective classFive := fun a => by
    obtain ⟨g, rfl⟩ := (simpleClassEquiv ℂ (toCocycle cyclicFive)).surjective a
    exact ⟨g.toAdd, rfl⟩
  have hu : SimpleClass.unit ℂ (VecG ℂ (toCocycle cyclicFive)) = classFive 0 :=
    unit_eq_simpleClassEquiv_one
  have hq : ∀ x y, dualSMatrix ℂ (VecG.twist cyclicFive) (classFive x) (classFive y) /
      dualSMatrix ℂ (VecG.twist cyclicFive) (SimpleClass.unit ℂ _) (classFive y) =
      (fifthRoot : ℂ) ^ (x * y).val := fun x y => by
    rw [hu, dualSMatrix_cyclicFive, dualSMatrix_cyclicFive, zero_mul, ZMod.val_zero, pow_zero,
      div_one]
  have hσpow : ∀ (n : ℕ) (h : (fifthRoot : ℂ) ^ n ∈ algebraicClosure ℚ ℂ),
      ((σ ⟨_, h⟩ : algebraicClosure ℚ ℂ) : ℂ) = (fifthRoot : ℂ) ^ (2 * n) := fun n h => by
    rw [show (⟨_, h⟩ : algebraicClosure ℚ ℂ) = ⟨_, hm⟩ ^ n from rfl, map_pow,
      SubmonoidClass.coe_pow, hσζ, pow_mul]
  have hpow : ∀ m n : ℕ, (fifthRoot : ℂ) ^ m = (fifthRoot : ℂ) ^ n ↔ m ≡ n [MOD 5] := fun m n => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
      pow_eq_pow_iff_modEq, ← isPrimitiveRoot_fifthRoot.eq_orderOf]
  constructor
  · intro hπ x
    obtain ⟨y, hy⟩ := hsurj (π (classFive x))
    obtain ⟨h, e⟩ := hπ.2 (classFive 1) (classFive x)
    simp only [← hy, hq, one_mul] at h e
    rw [hσpow, hpow] at e
    rw [← hy]
    have key : ∀ a b : ZMod 5, 2 * a.val ≡ b.val [MOD 5] → b = 2 * a := by decide
    exact congrArg classFive (key x y e)
  · refine fun hπ => ⟨isModular_cyclicFive, fun i j => ?_⟩
    obtain ⟨x, rfl⟩ := hsurj i
    obtain ⟨y, rfl⟩ := hsurj j
    rw [hπ]
    simp only [hq]
    refine ⟨pow_mem hm _, ?_⟩
    rw [hσpow, hpow]
    revert x y
    decide

end Five

/-! ### Quantum `sl₂` at a sixteenth root of unity -/

open QuantumSl2 in
/-- Example.  For `√2 ↦ -√2` the Galois permutation exchanges the unit class with the other
invertible class and fixes the class of dimension `√2`. -/
theorem isGaloisPermutation_quantumSl2 {s : ℂˣ} (hs : IsPrimitiveRoot ((s : ℂ) ^ 4) 4) :
    letI : IsFusion ℂ (FundamentalQuotient s) :=
      (FundamentalQuotient.isModular_twist_four hs).1.1
    ∃ (σ : Gal(algebraicClosure ℚ ℂ/ℚ)) (a b : SimpleClass (FundamentalQuotient s)),
      a ≠ SimpleClass.unit ℂ (FundamentalQuotient s) ∧ b ≠ a ∧
      b ≠ SimpleClass.unit ℂ (FundamentalQuotient s) ∧
      ribbonScalarDim ℂ (FundamentalQuotient.twist s) b.out ^ 2 = 2 ∧
      ∀ π : Equiv.Perm (SimpleClass (FundamentalQuotient s)),
        IsGaloisPermutation (FundamentalQuotient.twist s) σ π ↔
          π (SimpleClass.unit ℂ (FundamentalQuotient s)) = a ∧
          π a = SimpleClass.unit ℂ (FundamentalQuotient s) ∧ π b = b := by
  classical
  let _ : IsFusion ℂ (FundamentalQuotient s) := (FundamentalQuotient.isModular_twist_four hs).1.1
  obtain ⟨d, e, σ, hm, hd, hu, hσd, hval⟩ := exists_quantumSl2_algEquiv_neg hs
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd
  -- the quotients `s_{ij}/s_{0j}` and their conjugates
  let q : Fin 3 → Fin 3 → ℂ := fun i j =>
    (!![1, 1, 1; d, 0, -d; 1, -1, 1] : Matrix (Fin 3) (Fin 3) ℂ) i j
  have hq : ∀ i j, dualSMatrix ℂ (FundamentalQuotient.twist s) (e i) (e j) /
      dualSMatrix ℂ (FundamentalQuotient.twist s) (e 0) (e j) = q i j := fun i j => by
    rw [hval, hval]
    fin_cases i <;> fin_cases j <;> simp [q, hd0]
  have hmq : ∀ i j, q i j ∈ algebraicClosure ℚ ℂ := fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [q] <;>
      first
        | exact one_mem _
        | exact zero_mem _
        | exact hm
        | exact neg_mem hm
        | exact neg_mem (one_mem _)
  have hσq : ∀ (i j : Fin 3) (h : q i j ∈ algebraicClosure ℚ ℂ),
      ((σ ⟨_, h⟩ : algebraicClosure ℚ ℂ) : ℂ) = q i ((![2, 1, 0] : Fin 3 → Fin 3) j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp only [q] <;>
      first
        | exact (congrArg Subtype.val (map_one σ))
        | exact (congrArg Subtype.val (map_zero σ))
        | exact hσd
        | exact (congrArg Subtype.val (map_neg σ ⟨d, hm⟩)).trans
            ((congrArg Neg.neg hσd).trans (neg_neg d))
        | exact (congrArg Subtype.val ((map_neg σ 1).trans (congrArg Neg.neg (map_one σ))))
  have hinj : ∀ j j', (∀ i, q i j = q i j') → j = j' := fun j j' h => by
    have h1 := h 1
    have hneg : d ≠ -d := fun h' => hd0 (by linear_combination h' / 2)
    fin_cases j <;> fin_cases j' <;> simp [q, hd0, hd0.symm, hneg, hneg.symm] at h1 ⊢
  refine ⟨σ, e 2, e 1, by rw [hu]; simp [e.injective.eq_iff], by simp [e.injective.eq_iff],
    by rw [hu]; simp [e.injective.eq_iff], ?_, fun π => ?_⟩
  · rw [← dualSMatrix_unit_left, hu, hval]
    simpa using hd
  · rw [hu]
    constructor
    · intro hπ
      have key : ∀ j, π (e j) = e ((![2, 1, 0] : Fin 3 → Fin 3) j) := fun j => by
        obtain ⟨j', hj⟩ := e.surjective (π (e j))
        rw [← hj, hinj j' _ fun i => ?_]
        obtain ⟨h, e1⟩ := hπ.2 (e i) (e j)
        simp only [hu, ← hj, hq] at h e1
        exact e1.symm.trans (hσq i j h)
      exact ⟨key 0, key 2, key 1⟩
    · rintro ⟨k0, k2, k1⟩
      refine ⟨FundamentalQuotient.isModular_twist_four hs, fun a b => ?_⟩
      obtain ⟨i, rfl⟩ := e.surjective a
      obtain ⟨j, rfl⟩ := e.surjective b
      have key : π (e j) = e ((![2, 1, 0] : Fin 3 → Fin 3) j) := by
        fin_cases j <;> assumption
      simp only [hu, key, hq]
      exact ⟨hmq i j, hσq i j _⟩

/-- Non-example.  Super vector spaces are not modular: the conjugation equations hold for every
permutation, and none is a Galois permutation. -/
theorem isGaloisPermutation_fermion (σ : Gal(algebraicClosure ℚ ℂ/ℚ))
    (π : Equiv.Perm VecG.FermionClass) :
    (∀ i j : VecG.FermionClass,
      dualSMatrix ℂ (VecG.twist VecG.fermion) i j /
        dualSMatrix ℂ (VecG.twist VecG.fermion) (SimpleClass.unit ℂ _) j = 1) ∧
      ¬ IsGaloisPermutation (VecG.twist VecG.fermion) σ π :=
  ⟨fun i j => by simp only [dualSMatrix_apply, VecG.endScalar_sPairing_rightDual_fermion, div_one],
    fun h => VecG.not_isModular_fermion h.1⟩

end StandardForms.CentralCharge.Sanity
