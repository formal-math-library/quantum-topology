/-
Tests for the quantum Frobenius laws.
-/
import Canon.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius.SlTwo
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius.SlTwoReductive
import Canon.QuantumGroup.QuantumFrobenius
import Canon.Lemmas.Hopf.BialgHomAntipode
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Tests for Lusztig's quantum Frobenius homomorphism

* A homomorphism with the laws is unique, sends `K_μ` to `1`, `E_i^(mℓ)` to `e_i^m / m!` and
  `E_i` to `0` for `q ≠ 1`, commutes with the antipodes, and at a root of unity is surjective.
* Off the roots of unity, and without simple roots, the counit followed by the unit has the
  laws; for `𝔰𝔩₂` at a root of unity it has not.
* For `𝔰𝔩₂` at a primitive cube root of unity the homomorphism exists, with `E^(3) ↦ e` and
  `E^(6) ↦ e² / 2`.
* For `𝔰𝔩₂` the laws are those of `ReductiveDatum.IsQuantumFrobenius` of the root datum of `SL₂`.
-/

namespace QuantumGroup

namespace SemisimpleFrobeniusSanity

open CartanDatum

open scoped TensorProduct

section Frobenius

variable {I : Type*} [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

/-- A homomorphism with the laws is the only one. -/
theorem eq_of_isQuantumFrobenius {Fr Fr' : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping}
    (h : C.IsQuantumFrobenius q Fr) (h' : C.IsQuantumFrobenius q Fr') : Fr = Fr' :=
  h.eq h'

/-- Every `K_i` goes to `1`. -/
theorem map_K (Fr : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping) (i : I) :
    Fr (lusztigQuantumGroup.K C ℂ q i) = 1 :=
  map_K_eq_one Fr _

/-- A homomorphism of bialgebras commutes with the antipodes. -/
theorem map_antipode (Fr : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping)
    (x : C.lusztigQuantumGroup ℂ q) :
    Fr (HopfAlgebra.antipode ℂ x) = HopfAlgebra.antipode ℂ (Fr x) :=
  Hopf.bialgHom_antipode Fr x

/-- The source's laws at a primitive `l`-th root of unity: `E_i^(m l) ↦ e_i^m / m!`, so
`E_i^(l) ↦ e_i`, and `E_i^(n) ↦ 0` when `l` does not divide `n`. -/
theorem values_of_isPrimitiveRoot {Fr : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping}
    (h : C.IsQuantumFrobenius q Fr) {l : ℕ} (hl : 0 < l) (hq : IsPrimitiveRoot q l) (i : I)
    (m n : ℕ) :
    Fr (lusztigQuantumGroup.E C ℂ q i (m * l)) = (m.factorial : ℂ)⁻¹ • Enveloping.e C i ^ m ∧
      Fr (lusztigQuantumGroup.F C ℂ q i (m * l)) = (m.factorial : ℂ)⁻¹ • Enveloping.f C i ^ m ∧
      Fr (lusztigQuantumGroup.E C ℂ q i l) = Enveloping.e C i ∧
      Fr (lusztigQuantumGroup.F C ℂ q i l) = Enveloping.f C i ∧
      (¬l ∣ n → Fr (lusztigQuantumGroup.E C ℂ q i n) = 0 ∧
        Fr (lusztigQuantumGroup.F C ℂ q i n) = 0) := by
  have ho : orderOf q = l := hq.eq_orderOf.symm
  obtain ⟨hE, hF⟩ := h
  rw [ho] at hE hF
  refine ⟨?_, ?_, ?_, ?_, fun hn => ⟨?_, ?_⟩⟩
  · rw [hE, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hl]
  · rw [hF, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hl]
  · rw [hE, if_pos dvd_rfl, Nat.div_self hl]; simp
  · rw [hF, if_pos dvd_rfl, Nat.div_self hl]; simp
  · rw [hE, if_neg hn]
  · rw [hF, if_neg hn]

/-- At a root of unity a homomorphism with the laws is surjective. -/
theorem surjective_of_isQuantumFrobenius
    {Fr : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping}
    (h : C.IsQuantumFrobenius q Fr) (hq : orderOf q ≠ 0) : Function.Surjective Fr := by
  let S : Subalgebra ℂ C.Enveloping :=
    (Fr : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] C.Enveloping).range
  have hv : ∀ i, Fr (lusztigQuantumGroup.E C ℂ q i (orderOf q)) = Enveloping.e C i ∧
      Fr (lusztigQuantumGroup.F C ℂ q i (orderOf q)) = Enveloping.f C i := fun i =>
    have h' := values_of_isPrimitiveRoot C q h (Nat.pos_of_ne_zero hq)
      (IsPrimitiveRoot.orderOf q) i 0 0
    ⟨h'.2.2.1, h'.2.2.2.1⟩
  have hS : S = ⊤ := by
    refine top_le_iff.1 ((Enveloping.adjoin_generators C).symm.le.trans (Algebra.adjoin_le ?_))
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact ⟨_, (hv i).1⟩
    · exact ⟨_, (hv i).2⟩
    · have h' := Enveloping.lie_e_f C i i
      rw [if_pos rfl] at h'
      rw [← h']
      exact S.sub_mem (S.mul_mem ⟨_, (hv i).1⟩ ⟨_, (hv i).2⟩)
        (S.mul_mem ⟨_, (hv i).2⟩ ⟨_, (hv i).1⟩)
  intro u
  exact (hS ▸ Algebra.mem_top : u ∈ S)

/-- Without simple roots the counit followed by the unit has the laws. -/
theorem isQuantumFrobenius_of_isEmpty [IsEmpty I] :
    C.IsQuantumFrobenius q (counitHom C q) :=
  ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩

end Frobenius

/-- Off the roots of unity the counit followed by the unit has the laws, for `𝔰𝔩₂` as for every
Cartan datum. -/
theorem isQuantumFrobenius_counit_of_orderOf_eq_zero :
    ∀ q : ℂˣ, orderOf q = 0 →
      ∀ Fr : (typeA 1).lusztigQuantumGroup ℂ q →ₐc[ℂ] (typeA 1).Enveloping,
        (∀ x, Fr x = algebraMap ℂ (typeA 1).Enveloping (Coalgebra.counit x)) →
          (typeA 1).IsQuantumFrobenius q Fr := by
  intro q hq Fr hFr
  have h : Fr = counitHom (typeA 1) q := DFunLike.ext _ _ hFr
  exact h ▸ isQuantumFrobenius_counitHom_of_orderOf_eq_zero (typeA 1) hq

/-- For `𝔰𝔩₂` at a root of unity the counit followed by the unit has not the laws: it kills
`E^(l)`, whose image must be `e ≠ 0`. -/
theorem not_isQuantumFrobenius_counit :
    ∀ q : ℂˣ, orderOf q ≠ 0 →
      ∀ Fr : (typeA 1).lusztigQuantumGroup ℂ q →ₐc[ℂ] (typeA 1).Enveloping,
        (∀ x, Fr x = algebraMap ℂ (typeA 1).Enveloping (Coalgebra.counit x)) →
          ¬(typeA 1).IsQuantumFrobenius q Fr := by
  intro q hq Fr hFr h
  have h1 := h.1 0 (orderOf q)
  rw [hFr, show lusztigQuantumGroup.E (typeA 1) ℂ q 0 (orderOf q) =
    RestrictedUq.E (typeA 1).rootLatticeDatum ℂ q 0 (orderOf q) from rfl] at h1
  erw [RestrictedUq.counit_E] at h1
  rw [if_neg hq, map_zero, if_pos dvd_rfl, Nat.div_self (Nat.pos_of_ne_zero hq), pow_one] at h1
  obtain ⟨φ, -, hE, -⟩ := Enveloping.exists_lift_sl2
  have h0 : Enveloping.e (typeA 1) 0 = 0 := by simpa using h1.symm
  simpa [hE] using congrArg (fun x => φ x 0 1) h0

/-- For `𝔰𝔩₂` at a primitive cube root of unity some homomorphism has the laws; it takes
`E^(3)` to `e` and `E^(6)` to `e² / 2`, and likewise for `F`. -/
theorem exists_isQuantumFrobenius_cube : ∀ q : ℂˣ, IsPrimitiveRoot (q : ℂ) 3 →
    ∃ Fr : (typeA 1).lusztigQuantumGroup ℂ q →ₐc[ℂ] (typeA 1).Enveloping,
      (typeA 1).IsQuantumFrobenius q Fr ∧
        Fr (lusztigQuantumGroup.E (typeA 1) ℂ q 0 3) = Enveloping.e (typeA 1) 0 ∧
        Fr (lusztigQuantumGroup.E (typeA 1) ℂ q 0 6) =
          (1 / 2 : ℂ) • Enveloping.e (typeA 1) 0 ^ 2 ∧
        Fr (lusztigQuantumGroup.F (typeA 1) ℂ q 0 6) =
          (1 / 2 : ℂ) • Enveloping.f (typeA 1) 0 ^ 2 := by
  intro q hq
  obtain ⟨Fr, h⟩ := exists_isQuantumFrobenius_typeA_one (by decide : Odd 3) (by norm_num) hq
  have hv := values_of_isPrimitiveRoot (typeA 1) q h (by norm_num : 0 < 3)
    (IsPrimitiveRoot.coe_units_iff.1 hq) 0 2 0
  refine ⟨Fr, h, hv.2.2.1, hv.1.trans ?_, hv.2.1.trans ?_⟩ <;> norm_num

/-- The enveloping algebra of type `A₁` is that of the root datum of `SL₂`, generator to
generator, and under this identification the quantum Frobenius laws of the two agree: two
homomorphisms with corresponding values on the divided powers have the laws together. -/
theorem exists_algEquiv_reductive :
    ∃ Φ : (typeA 1).Enveloping ≃ₐ[ℂ] ReductiveDatum.sl2.envelopingAlgebra ℂ,
      (∀ i, Φ (Enveloping.e (typeA 1) i) = ReductiveDatum.envelopingAlgebra.E _ ℂ i 1) ∧
      (∀ i, Φ (Enveloping.f (typeA 1) i) = ReductiveDatum.envelopingAlgebra.F _ ℂ i 1) ∧
      ∀ (q : ℂˣ) (Fr : (typeA 1).lusztigQuantumGroup ℂ q →ₐc[ℂ] (typeA 1).Enveloping)
        (Fr' : ReductiveDatum.sl2.HopfHom q),
        (∀ i n, Fr' (RestrictedUq.E ReductiveDatum.sl2.latticeDatum ℂ q i n) =
          Φ (Fr (lusztigQuantumGroup.E (typeA 1) ℂ q i n))) →
        (∀ i n, Fr' (RestrictedUq.F ReductiveDatum.sl2.latticeDatum ℂ q i n) =
          Φ (Fr (lusztigQuantumGroup.F (typeA 1) ℂ q i n))) →
        ((typeA 1).IsQuantumFrobenius q Fr ↔ ReductiveDatum.sl2.IsQuantumFrobenius q Fr') := by
  obtain ⟨Φ, hE, hF⟩ := exists_algEquiv_sl2
  refine ⟨Φ, fun i => by rw [hE, ReductiveDatum.envelopingAlgebra.E_one],
    fun i => by rw [hF, ReductiveDatum.envelopingAlgebra.F_one], fun q Fr Fr' h h' => ?_⟩
  have eE : ∀ i m, Φ ((m.factorial : ℂ)⁻¹ • Enveloping.e (typeA 1) i ^ m) =
      ReductiveDatum.envelopingAlgebra.E ReductiveDatum.sl2 ℂ i m := fun i m => by
    rw [map_smul, map_pow, hE]; rfl
  have eF : ∀ i m, Φ ((m.factorial : ℂ)⁻¹ • Enveloping.f (typeA 1) i ^ m) =
      ReductiveDatum.envelopingAlgebra.F ReductiveDatum.sl2 ℂ i m := fun i m => by
    rw [map_smul, map_pow, hF]; rfl
  refine and_congr (forall₂_congr fun i n => ?_) (forall₂_congr fun i n => ?_)
  · rw [h]
    split_ifs <;> rw [← Φ.injective.eq_iff] <;> simp only [eE, map_zero]
  · rw [h']
    split_ifs <;> rw [← Φ.injective.eq_iff] <;> simp only [eF, map_zero]

section Comul

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ)

/-- The comultiplication followed by the exchange of factors is Lusztig's:
`E_i ↦ E_i ⊗ 1 + K_i ⊗ E_i` and `F_i ↦ F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem comm_comul (i : I) :
    let U := C.lusztigQuantumGroup ℂ q
    let τ := TensorProduct.comm ℂ U U
    τ (Coalgebra.comul (lusztigQuantumGroup.E C ℂ q i 1)) =
        lusztigQuantumGroup.E C ℂ q i 1 ⊗ₜ[ℂ] 1 +
          lusztigQuantumGroup.K C ℂ q i ⊗ₜ[ℂ] lusztigQuantumGroup.E C ℂ q i 1 ∧
      τ (Coalgebra.comul (lusztigQuantumGroup.F C ℂ q i 1)) =
        lusztigQuantumGroup.F C ℂ q i 1 ⊗ₜ[ℂ] lusztigQuantumGroup.Kinv C ℂ q i +
          1 ⊗ₜ[ℂ] lusztigQuantumGroup.F C ℂ q i 1 := by
  refine ⟨?_, ?_⟩
  · refine (congrArg (TensorProduct.comm ℂ (C.lusztigQuantumGroup ℂ q)
      (C.lusztigQuantumGroup ℂ q)) (RestrictedUq.comul_E_one C.rootLatticeDatum ℂ q i)).trans ?_
    exact (map_add _ _ _).trans (add_comm _ _)
  · refine (congrArg (TensorProduct.comm ℂ (C.lusztigQuantumGroup ℂ q)
      (C.lusztigQuantumGroup ℂ q)) (RestrictedUq.comul_F_one C.rootLatticeDatum ℂ q i)).trans ?_
    exact (map_add _ _ _).trans (add_comm _ _)

end Comul

end SemisimpleFrobeniusSanity

end QuantumGroup
