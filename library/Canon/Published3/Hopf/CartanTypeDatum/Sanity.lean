/-
Tests of the data of finite Cartan type.
-/
import Canon.Published3.Hopf.CartanTypeDatum
import Canon.Lemmas.Links3.Hopf.CartanTypeExamples
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.RootSystem.SmallRank
import Canon.FurtherTheorems.PointedHopf.Datum
import Canon.QuantumGroup.Component
import Canon.RingTheory.HopfAlgebra.Nichols.CartanType

/-!
# Tests of data of finite Cartan type

The quantum group of a semisimple Lie algebra gives a datum over its root lattice, with the braiding
matrix `v ^ (i · j)`.  The order of `χᵢ(gᵢ)` is the same for all vertices of a connected component
of the Dynkin diagram, if these orders are odd and prime to `3` in the components of type `G₂`; this
is the reason for the two assumptions of the source.  There is no datum over the trivial group, and
none for an affine Cartan matrix.  For numbered vertices the data are those of
`FurtherTheorems.PointedHopf.FiniteCartanDatum`.
-/

namespace Published3.CartanTypeDatumSanity

open _root_.QuantumGroup

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] {C : CartanDatum I}

/-- **Quantum groups.**  A Cartan datum of finite type and a unit `v` with `v ^ (i · i) ≠ 1` for all
`i` give a datum over the root lattice, with the braiding matrix `v ^ (i · j)`. -/
theorem exists_quantumGroup (hC : C.IsFiniteType) (v : kˣ) (hv : ∀ i, v ^ C.pairing i i ≠ 1) :
    ∃ D : CartanTypeDatum k (Multiplicative (I → ℤ)) C,
      D.braiding = fun i j => v ^ C.pairing i j := by
  classical
  exact ⟨Links.CartanType.quantumGroupDatum hC v hv, Links.CartanType.braiding_ofBraiding _ _ _ _⟩

/-- Comparison. The datum with the elements and the characters of a datum of
`FurtherTheorems.PointedHopf`, which comes with its Cartan matrix. -/
def ofFinite {θ : ℕ} (D : FurtherTheorems.PointedHopf.FiniteCartanDatum θ Γ k) :
    CartanTypeDatum k Γ D.toCartanDatum where
  g := D.g
  χ := D.χ
  isFiniteType := D.isSemisimple.1
  ne_one := D.ne_one
  cartan := D.cartan_condition

/-- Comparison. Every datum for a normalised Cartan matrix with numbered rows arises in this way
from exactly one datum of `FurtherTheorems.PointedHopf`. -/
theorem existsUnique_ofFinite {θ : ℕ} {C : CartanDatum (Fin θ)} (hC : C.IsNormalized)
    (D : CartanTypeDatum k Γ C) : ∃! D' : FurtherTheorems.PointedHopf.FiniteCartanDatum θ Γ k,
      D'.toCartanDatum = C ∧ HEq (ofFinite D') D := by
  refine ⟨⟨C, ⟨D.isFiniteType, hC⟩, D.g, D.χ, D.ne_one, D.cartan⟩, ⟨rfl, HEq.rfl⟩, ?_⟩
  rintro ⟨C', h, g, χ, h', h''⟩ ⟨rfl, e⟩
  cases e
  rfl

/-- The order of `χᵢ(gᵢ)` is the same at the two ends of an edge of the Dynkin diagram. -/
theorem orderOf_eq_of_edge (D : CartanTypeDatum k Γ C)
    (hodd : ∀ i, Odd (orderOf (D.braiding i i)))
    (h3 : ∀ i j, C.cartan i j * C.cartan j i = 3 → ¬ 3 ∣ orderOf (D.braiding i i)) {i j : I}
    (hij : C.cartan i j ≠ 0) : orderOf (D.braiding i i) = orderOf (D.braiding j j) := by
  by_cases he : i = j
  · rw [he]
  have key : ∀ i j, i ≠ j → C.cartan i j = -1 → C.cartan j i ≠ 0 →
      orderOf (D.braiding i i) = orderOf (D.braiding j j) := fun i j he h1 h0 => by
    have h4 := D.isFiniteType.cartan_mul_cartan_lt_four he
    have hle := C.cartan_nonpos j i (Ne.symm he)
    have hq : D.braiding i i = D.braiding j j ^ (-C.cartan j i).toNat := by
      have h := D.cartan i j
      rw [mul_comm, D.cartan j i, h1, zpow_neg, zpow_one] at h
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, h, inv_inv]
    rw [hq]
    refine Nat.Coprime.orderOf_pow ?_
    have hm : (-C.cartan j i).toNat = 1 ∨ (-C.cartan j i).toNat = 2 ∨
        (-C.cartan j i).toNat = 3 ∧ C.cartan j i * C.cartan i j = 3 := by
      rw [h1] at h4 ⊢
      omega
    rcases hm with hm | hm | ⟨hm, h⟩
    · simp [hm]
    · rw [hm]
      exact Nat.coprime_two_right.2 (hodd j)
    · rw [hm, Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (h3 j i h)
  have hji : C.cartan j i ≠ 0 := fun h => hij ((C.cartan_eq_zero_iff i j).2 h)
  have h4 := D.isFiniteType.cartan_mul_cartan_lt_four he
  have hle := C.cartan_nonpos j i (Ne.symm he)
  have hle' := C.cartan_nonpos i j he
  have h1 : C.cartan i j = -1 ∨ C.cartan j i = -1 := by
    by_contra hcon
    push Not at hcon
    nlinarith [show C.cartan i j ≤ -2 by omega, show C.cartan j i ≤ -2 by omega]
  rcases h1 with h | h
  · exact key i j he h hji
  · exact (key j i (Ne.symm he) h hij).symm

/-- The order of `χᵢ(gᵢ)` is constant on the components of the Dynkin diagram, if these orders are
odd and prime to `3` in the components of type `G₂`. -/
theorem orderOf_eq (D : CartanTypeDatum k Γ C) (hodd : ∀ i, Odd (orderOf (D.braiding i i)))
    (h3 : ∀ i j, C.cartan i j * C.cartan j i = 3 → ¬ 3 ∣ orderOf (D.braiding i i)) {i j : I}
    (hij : C.component i = C.component j) :
    orderOf (D.braiding i i) = orderOf (D.braiding j j) := by
  induction Quot.eqvGen_exact hij with
  | rel i j h => exact orderOf_eq_of_edge D hodd h3 h
  | refl => rfl
  | symm i j _ ih => exact (ih hij.symm).symm
  | trans i j l h1 h2 ih1 ih2 =>
    exact (ih1 (Quot.eqvGen_sound h1)).trans (ih2 (Quot.eqvGen_sound h2))

/-- The elements and characters of a datum are a realization of the Cartan matrix. -/
theorem exists_cartanRealization (D : CartanTypeDatum k Γ C) :
    ∃ R : C.cartan.CartanRealization Γ k, R.g = D.g ∧ R.χ = D.χ :=
  ⟨⟨D.g, D.χ, fun i j => (mul_comm _ _).trans (D.cartan i j)⟩, rfl, rfl⟩

/-- The quantum group of type `B₂` at `v = 2` gives a datum with `χ₀(g₀) = 4` and `χ₁(g₁) = 16`. -/
theorem exists_typeB2 : ∃ D : CartanTypeDatum ℚ (Multiplicative (Fin 2 → ℤ)) CartanDatum.typeB2,
    (D.braiding 0 0 : ℚ) = 4 ∧ (D.braiding 1 1 : ℚ) = 16 := by
  have h2 : ∀ n : ℕ, ((Units.mk0 (2 : ℚ) two_ne_zero ^ (n : ℤ) : ℚˣ) : ℚ) = 2 ^ n := by simp
  obtain ⟨D, hD⟩ := exists_quantumGroup
    CartanDatum.typeB2_isFiniteType_and_isIndecomposable.1
    (Units.mk0 (2 : ℚ) two_ne_zero) (Fin.forall_fin_two.2
      ⟨fun h => absurd ((h2 2).symm.trans (congrArg Units.val h)) (by norm_num),
        fun h => absurd ((h2 4).symm.trans (congrArg Units.val h)) (by norm_num)⟩)
  refine ⟨D, ?_⟩
  rw [hD]
  exact ⟨(h2 2).trans (by norm_num), (h2 4).trans (by norm_num)⟩

/-- There is no datum over the trivial group. -/
theorem isEmpty_unit : IsEmpty (CartanTypeDatum ℚ Unit CartanDatum.typeB2) :=
  ⟨fun D => D.ne_one 0 (by rw [Subsingleton.elim (D.g 0) 1, map_one])⟩

/-- There is no datum for the affine Cartan matrix of type `A₁⁽¹⁾`. -/
theorem isEmpty_affine :
    IsEmpty (CartanTypeDatum ℚ (Multiplicative (Fin 2 → ℤ)) CartanDatum.affineA1) :=
  ⟨fun D => absurd (D.isFiniteType ![1, 1] (by decide)) (by decide)⟩

end Published3.CartanTypeDatumSanity
