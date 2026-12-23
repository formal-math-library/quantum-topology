/-
Tests for the algebra presented by the quantum Serre relations.
-/
import Canon.Export.QuantumGroup.SerreHalf
import Canon.Published3.Nichols.CartanBraiding
import Canon.Published3.Nichols.SerreAlgebra
import Canon.Published3.QuantumGroup.PositiveHalf
import Canon.Lemmas.Links3.Nichols.BraidedCommutator
import Canon.Lemmas.Links3.Nichols.SerreElement
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# The quantum Serre relations of a diagonal braiding, tested

The algebra has the universal property of its presentation.  For the braiding matrix of a Cartan
datum the relations are those of the quantum group, and the algebra is its positive half.  For a
braiding of Cartan type the relations hold in the Nichols algebra.

With one generator there is no relation.  With two generators and Cartan integers `0` the algebra is
a quantum plane.  In type `A₂` the second braided commutator of the generators vanishes and the
first does not.  In type `B₂` the two orders of the generators have different exponents.
-/

noncomputable section

namespace Published3.Nichols.SerreAlgebraSanity

open _root_.QuantumGroup

section General

variable {k I : Type*} [CommRing k] (q : I → I → kˣ) (a : Matrix I I ℤ)

/-- Property: the generators satisfy the relations `(ad_c x_i) ^ (1 - a i j) (x_j) = 0`. -/
theorem iteratedQCommutator_x {i j : I} (hij : i ≠ j) :
    QuantumGroup.iteratedQCommutator (q i i : k) (q i j : k) (SerreAlgebra.x q a i)
      (SerreAlgebra.x q a j) (1 - a i j).toNat = 0 := by
  have h := RingQuot.mkAlgHom_rel k (s := SerreRelation q a) ⟨i, j, hij, rfl, rfl⟩
  rw [map_zero, QuantumGroup.map_iteratedQCommutator] at h
  exact h

/-- Property: elements of an algebra that satisfy the relations are the images of the generators
under a unique homomorphism. -/
theorem existsUnique_lift {A : Type*} [Ring A] [Algebra k A] (y : I → A)
    (hy : ∀ i j, i ≠ j → QuantumGroup.iteratedQCommutator (q i i : k) (q i j : k) (y i) (y j)
      (1 - a i j).toNat = 0) :
    ∃! f : SerreAlgebra q a →ₐ[k] A, ∀ i, f (SerreAlgebra.x q a i) = y i := by
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k y, ?_⟩, fun i => ?_, fun g hg => ?_⟩
  · rintro s t ⟨i, j, hij, rfl, rfl⟩
    rw [QuantumGroup.map_iteratedQCommutator, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      hy i j hij, map_zero]
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (FreeAlgebra.lift_ι_apply ..)
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun i => ?_))
    exact (hg i).trans ((RingQuot.liftAlgHom_mkAlgHom_apply ..).trans
      (FreeAlgebra.lift_ι_apply ..)).symm

end General

/-- Property: for a braiding of Cartan type the relations hold in the Nichols algebra, which is a
quotient of the algebra that they present. -/
theorem exists_hom_nicholsAlgebra {k I : Type*} [Field k] [DecidableEq I] (q : I → I → kˣ)
    (a : Matrix I I ℤ) (ha : ∀ i j, i ≠ j → a i j ≤ 0)
    (hq : ∀ i j, q i j * q j i = q i i ^ a i j) :
    ∃ f : SerreAlgebra q a →ₐ[k] NicholsAlgebra q, Function.Surjective f ∧
      ∀ i, f (SerreAlgebra.x q a i) =
        Ideal.Quotient.mkₐ k (nicholsIdeal q) (FreeAlgebra.ι k i) := by
  obtain ⟨f, hf, -⟩ := existsUnique_lift q a
    (fun i => Ideal.Quotient.mkₐ k (nicholsIdeal q) (FreeAlgebra.ι k i)) fun i j hij => by
      have h := ha i j hij
      rw [← QuantumGroup.map_iteratedQCommutator]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((Links.SerreElement.serreElement_mem_nicholsIdeal_iff
        hij).2 ⟨(-a i j).toNat, by omega, .inl ?_⟩)
      rw [hq, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add, neg_add_cancel, zpow_zero]
  refine ⟨f, fun y => ?_, hf⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (nicholsIdeal q) y
  exact ⟨RingQuot.mkAlgHom k (SerreRelation q a) b, DFunLike.congr_fun (FreeAlgebra.hom_ext
    (funext hf) : f.comp (RingQuot.mkAlgHom k _) = Ideal.Quotient.mkₐ k (nicholsIdeal q)) b⟩

/-- Value: for the braiding matrix of a Cartan datum the relations are the quantum Serre relations
of the quantum group. -/
theorem serreRelation_cartanBraiding {k I : Type*} [Field k] (C : CartanDatum I) (q : kˣ) :
    SerreRelation (cartanBraiding C q) C.cartan = QuantumGroup.SerreRelation k q C := by
  have key : ∀ i j : I, i ≠ j → QuantumGroup.iteratedQCommutator
      (cartanBraiding C q i i : k) (cartanBraiding C q i j : k) (FreeAlgebra.ι k i)
      (FreeAlgebra.ι k j) (1 - C.cartan i j).toNat =
      qSerre k (q ^ C.d i) (C.serreExp i j) (FreeAlgebra.ι k i) (FreeAlgebra.ι k j) := by
    intro i j hij
    have hn := C.cartan_nonpos i j hij
    have h1 : ((C.serreExp i j : ℕ) : ℤ) = 1 - C.cartan i j :=
      Int.toNat_of_nonneg (by omega)
    have h2 : cartanBraiding C q i i = (q ^ C.d i) ^ (2 : ℤ) := by
      rw [cartanBraiding, CartanDatum.pairing, C.cartan_diag, zpow_mul, zpow_natCast]
    have h3 : cartanBraiding C q i j = (q ^ C.d i) ^ (1 - ((C.serreExp i j : ℕ) : ℤ)) := by
      rw [h1, cartanBraiding, CartanDatum.pairing, zpow_mul, zpow_natCast]
      congr 1
      ring
    rw [qSerre_eq_twAd, h2, h3]
    rfl
  funext s t
  refine propext ⟨?_, ?_⟩
  · rintro ⟨i, j, hij, rfl, rfl⟩
    exact ⟨i, j, hij, key i j hij, rfl⟩
  · rintro ⟨i, j, hij, rfl, rfl⟩
    exact ⟨i, j, hij, (key i j hij).symm, rfl⟩

/-- Equal relations present the same algebra. -/
theorem exists_equiv_of_eq {k I : Type*} [CommRing k]
    {r s : FreeAlgebra k I → FreeAlgebra k I → Prop} (h : r = s) :
    ∃ e : RingQuot r ≃ₐ[k] RingQuot s, ∀ i, e (RingQuot.mkAlgHom k r (FreeAlgebra.ι k i)) =
      RingQuot.mkAlgHom k s (FreeAlgebra.ι k i) := by
  subst h
  exact ⟨AlgEquiv.refl, fun _ => rfl⟩

/-- Value: for the braiding matrix of a Cartan datum the algebra is the positive half of the quantum
group, with its generators. -/
theorem exists_equiv_positiveHalf {k I : Type*} [Field k] (C : CartanDatum I) (q : kˣ) :
    ∃ e : SerreAlgebra (cartanBraiding C q) C.cartan ≃ₐ[k] QuantumGroup.PositiveHalf k q C,
      ∀ i, e (SerreAlgebra.x _ _ i) = QuantumGroup.PositiveHalf.theta k q C i :=
  exists_equiv_of_eq (serreRelation_cartanBraiding C q)

/-- Value: over the rational functions in `q` it is the algebra `Export.SerreHalf`. -/
theorem exists_equiv_serreHalf {I : Type*} (C : CartanDatum I) :
    ∃ e : SerreAlgebra (cartanBraiding C (genericParameter ℚ)) C.cartan ≃ₐ[RatFunc ℚ]
        Export.SerreHalf C,
      ∀ i, e (SerreAlgebra.x _ _ i) = Export.SerreHalf.theta C i :=
  exists_equiv_of_eq (serreRelation_cartanBraiding C (genericParameter ℚ))

/-- Degenerate case: with one generator there is no relation, and no power of it vanishes. -/
theorem one_generator (n : ℕ) : SerreAlgebra.x (fun _ _ => (1 : ℚˣ)) !![2] 0 ^ n ≠ 0 := by
  intro h
  obtain ⟨f, hf, -⟩ := existsUnique_lift (fun _ _ => (1 : ℚˣ)) !![2] (fun _ => (1 : ℚ))
    fun i j hij => absurd (Subsingleton.elim i j) hij
  have h1 := congrArg f h
  rw [map_pow, hf, map_zero, one_pow] at h1
  exact one_ne_zero h1

/-- Example: two generators with `q 0 1 = 2` and Cartan integers `0` generate a quantum plane. -/
theorem quantum_plane :
    SerreAlgebra.x ![![1, Units.mk0 (2 : ℚ) two_ne_zero], ![(Units.mk0 2 two_ne_zero)⁻¹, 1]]
        !![2, 0; 0, 2] 0 * SerreAlgebra.x _ _ 1 =
      (2 : ℚ) • (SerreAlgebra.x _ _ 1 * SerreAlgebra.x _ _ 0) := by
  have h := iteratedQCommutator_x
    ![![1, Units.mk0 (2 : ℚ) two_ne_zero], ![(Units.mk0 2 two_ne_zero)⁻¹, 1]]
    !![2, 0; 0, 2] (by decide : (0 : Fin 2) ≠ 1)
  rw [← sub_eq_zero, ← h]
  change _ = _ * _ - (_ * _ ^ 0) • (_ * _)
  rw [pow_zero, mul_one]
  rfl

/-- Example: in type `A₂` with `q = 2` the second braided commutator of the generators vanishes. -/
theorem typeA_two :
    SerreAlgebra.x (cartanBraiding (CartanDatum.typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero))
        !![2, -1; -1, 2] 0 ^ 2 * SerreAlgebra.x _ _ 1 -
      (5 / 2 : ℚ) • (SerreAlgebra.x _ _ 0 * SerreAlgebra.x _ _ 1 * SerreAlgebra.x _ _ 0) +
      SerreAlgebra.x _ _ 1 * SerreAlgebra.x _ _ 0 ^ 2 = 0 := by
  have h := iteratedQCommutator_x
    (cartanBraiding (CartanDatum.typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero))
    !![2, -1; -1, 2] (by decide : (0 : Fin 2) ≠ 1)
  have h0 : (CartanDatum.typeA 2).pairing 0 0 = 2 := by decide
  have h1 : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  have h2 : (1 - (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) 0 1).toNat = 2 := by decide
  rw [QuantumGroup.iteratedQCommutator, h2, qString_succ, qString_succ, qString_zero] at h
  rw [← h]
  simp only [cartanBraiding, h0, h1, pow_zero, mul_one, pow_one, pow_two, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_assoc, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  module

/-- Non-example: in type `A₂` with `q = 2` the first braided commutator of the generators does not
vanish. -/
theorem typeA_two_ne :
    SerreAlgebra.x (cartanBraiding (CartanDatum.typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero))
        !![2, -1; -1, 2] 0 * SerreAlgebra.x _ _ 1 ≠
      (1 / 2 : ℚ) • (SerreAlgebra.x _ _ 1 * SerreAlgebra.x _ _ 0) := by
  obtain ⟨f, hf, -⟩ := existsUnique_lift
    (cartanBraiding (CartanDatum.typeA 2) (Units.mk0 (2 : ℚ) two_ne_zero)) !![2, -1; -1, 2]
    ![(Matrix.single 0 1 1 : Matrix (Fin 3) (Fin 3) ℚ), Matrix.single 1 2 1] (by
      intro i j hij
      have h2 : (1 - (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) i j).toNat = 2 := by
        revert i j; decide
      rw [h2]
      refine QuantumGroup.iteratedQCommutator_eq_zero fun a b hab => ?_
      have : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases i <;> fin_cases j <;>
        simp_all [pow_two])
  intro h
  have h1 := congrArg (fun z => f z 0 2) h
  simp [hf] at h1

/-- Example: in type `B₂` with `q = 2` the second braided commutator of the long simple root vector
with the short one vanishes. -/
theorem typeB_two :
    SerreAlgebra.x (cartanBraiding CartanDatum.typeB2 (Units.mk0 (2 : ℚ) two_ne_zero))
        !![2, -2; -1, 2] 1 ^ 2 * SerreAlgebra.x _ _ 0 -
      (17 / 4 : ℚ) • (SerreAlgebra.x _ _ 1 * SerreAlgebra.x _ _ 0 * SerreAlgebra.x _ _ 1) +
      SerreAlgebra.x _ _ 0 * SerreAlgebra.x _ _ 1 ^ 2 = 0 := by
  have h := iteratedQCommutator_x
    (cartanBraiding CartanDatum.typeB2 (Units.mk0 (2 : ℚ) two_ne_zero))
    !![2, -2; -1, 2] (by decide : (1 : Fin 2) ≠ 0)
  have h0 : CartanDatum.typeB2.pairing 1 1 = 4 := by decide
  have h1 : CartanDatum.typeB2.pairing 1 0 = -2 := by decide
  have h2 : (1 - (!![2, -2; -1, 2] : Matrix (Fin 2) (Fin 2) ℤ) 1 0).toNat = 2 := by decide
  rw [QuantumGroup.iteratedQCommutator, h2, qString_succ, qString_succ, qString_zero] at h
  rw [← h]
  simp only [cartanBraiding, h0, h1, pow_zero, mul_one, pow_one, pow_two, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_assoc, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  module

end Published3.Nichols.SerreAlgebraSanity

end
