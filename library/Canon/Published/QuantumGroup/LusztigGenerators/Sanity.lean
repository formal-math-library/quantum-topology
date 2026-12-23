import Canon.Published.QuantumGroup.LusztigGenerators
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.SmallModules

/-!
# Tests for the generators of Lusztig's integral form

The set generates Lusztig's integral form over the ring of Laurent polynomials, and the whole
quantum group over the ground field.  It is a set of generators and not the form itself: in the
Weyl module of highest weight `n` of a quantum group of rank one, a generator sends the lowest
basis vector to `0` or `1` times the highest one, up to vectors of other weights.  So in quantum
`sl₂` the element `E ^ 2 / [2]` belongs to the set while `E ^ 2` and `E / [2]` do not, and with
symmetrizer `2` the factorial is taken at `q ^ 2`.
-/

namespace Published.QuantumGroup.LusztigGeneratorsSanity

open _root_.QuantumGroup

section General

variable {I Λ k : Type*} [AddCommGroup Λ] [Field k] (q : kˣ) {C : CartanDatum I}
  (R : LatticeDatum C Λ)

/-- The set generates Lusztig's integral form of the generic quantum group over the ring of
Laurent polynomials. -/
theorem adjoin_lusztigGenerators (R₀ : Type*) [CommRing R₀] (F : Type*) [Field F] [Algebra R₀ F]
    [FaithfulSMul R₀ F] :
    Algebra.adjoin (laurentSubalgebra R₀ F) (lusztigGenerators (genericParameter F) R) =
      Uq.lusztigForm R₀ F R :=
  rfl

/-- The generators `E_i` belong to the set. -/
theorem E_mem (i : I) : Uq.E k q R i ∈ lusztigGenerators q R :=
  Or.inl (Or.inl ⟨i, 1, (dividedPower_one _ _).symm⟩)

/-- The generators `F_i` belong to the set. -/
theorem F_mem (i : I) : Uq.F k q R i ∈ lusztigGenerators q R :=
  Or.inl (Or.inr ⟨i, 1, (dividedPower_one _ _).symm⟩)

/-- The elements `K_μ` belong to the set. -/
theorem K_mem (μ : Λ) : Uq.K k q R μ ∈ lusztigGenerators q R :=
  Or.inr ⟨μ, rfl⟩

/-- The unit element belongs to the set: it is `K_0`. -/
theorem one_mem : (1 : Uq k q R) ∈ lusztigGenerators q R := by
  rw [← Uq.K_zero]
  exact K_mem q R 0

/-- Over the ground field the set generates the whole quantum group. -/
theorem adjoin_eq_top : Algebra.adjoin k (lusztigGenerators q R) = ⊤ := by
  rw [eq_top_iff, ← Uq.adjoin_generators]
  refine Algebra.adjoin_mono ?_
  rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  · exact E_mem q R i
  · exact F_mem q R i
  · exact K_mem q R μ

end General

section RankOne

variable {I k : Type*} [Unique I] [Field k] (q : kˣ) {C : CartanDatum I}

/-- In the Weyl module of highest weight `n ≥ 1` of a quantum group of rank one, with its basis of
divided powers, every generator has the corner entry `0` or `1`. -/
theorem corner_eq {n : ℕ} (hn : n ≠ 0)
    (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0)
    {x : Uq k q (RootDatum.rootLattice C)} (hx : x ∈ lusztigGenerators q (RootDatum.rootLattice C)) :
    Sl2Weyl.rootLatticeRep q n hv x 0 (Fin.last n) = 0 ∨
      Sl2Weyl.rootLatticeRep q n hv x 0 (Fin.last n) = 1 := by
  classical
  obtain (⟨i, r, rfl⟩ | ⟨i, r, rfl⟩) | ⟨μ, rfl⟩ := hx
  · rw [Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_dividedPower_E_eq_ite]
    split_ifs
    · exact Or.inl rfl
    · by_cases hr : r = n
      · subst hr
        exact Or.inr (Sl2Weyl.EDiv_self_apply _ _)
      · refine Or.inl ?_
        rw [Sl2Weyl.EDiv_apply, if_neg]
        simpa using hr
  · rw [Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_dividedPower_F_eq_ite]
    split_ifs
    · exact Or.inl rfl
    · refine Or.inl ?_
      rw [Sl2Weyl.FDiv_apply, if_neg]
      simp only [Fin.val_zero, Fin.val_last]
      omega
  · refine Or.inl ?_
    rw [Sl2Weyl.rootLatticeRep, Sl2Weyl.rep_K, Sl2Weyl.torus, Matrix.diagonal_apply_ne]
    intro h
    exact hn (congrArg Fin.val h).symm

/-- In rank one a multiple `c E ^ n`, `n ≥ 1`, belongs to the set only when `c [n]!` is `0` or
`1`, the quantum factorial being taken at `q ^ d`. -/
theorem smul_E_pow_mem {n : ℕ} (hn : n ≠ 0)
    (hv : ((q ^ C.d default : kˣ) : k) - (((q ^ C.d default)⁻¹ : kˣ) : k) ≠ 0) {c : k}
    (hx : c • Uq.E k q (RootDatum.rootLattice C) default ^ n ∈
      lusztigGenerators q (RootDatum.rootLattice C)) :
    c * qFactorial (q ^ C.d default) n = 0 ∨ c * qFactorial (q ^ C.d default) n = 1 := by
  have h := corner_eq q hn hv hx
  rwa [map_smul, map_pow, Sl2Weyl.rootLatticeRep_E, Sl2Weyl.E_pow, Matrix.smul_apply,
    Matrix.smul_apply, Sl2Weyl.EDiv_self_apply, smul_eq_mul, smul_eq_mul, mul_one] at h

end RankOne

section Generic

/-- The generic quantum parameter: the variable of `ℚ(q)`. -/
noncomputable abbrev q : (RatFunc ℚ)ˣ :=
  genericParameter ℚ

/-- The lattice datum of quantum `sl₂`. -/
noncomputable abbrev sl2 : LatticeDatum (CartanDatum.typeA 1) (Fin 1 →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.typeA 1)

/-- The lattice datum of rank one with symmetrizer `2`, where `q_i = q ^ 2`. -/
noncomputable abbrev sl2Long : LatticeDatum (CartanDatum.rankOne 2 two_pos) (Unit →₀ ℤ) :=
  RootDatum.rootLattice (CartanDatum.rankOne 2 two_pos)

/-- A power of the generic parameter with nonzero exponent is not `1`. -/
theorem q_pow_ne_one {n : ℕ} (hn : n ≠ 0) : (q : RatFunc ℚ) ^ n ≠ 1 := by
  intro h
  have h1 : q ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one])
  exact hn (Int.natCast_eq_zero.mp (ratFuncX_zpow_eq_one _ h1))

/-- In quantum `sl₂` the second divided power `E ^ 2 / (q + q⁻¹)` belongs to the set. -/
theorem sl2_inv_smul_E_sq_mem :
    ((q : RatFunc ℚ) + ((q⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ • Uq.E (RatFunc ℚ) q sl2 0 ^ 2 ∈
      lusztigGenerators q sl2 := by
  refine Or.inl (Or.inl ⟨0, 2, ?_⟩)
  rw [show (CartanDatum.typeA 1).d 0 = 1 from rfl, pow_one, dividedPower_two]

/-- In quantum `sl₂` the square `E ^ 2` lies in Lusztig's form but is not one of the generators. -/
theorem sl2_E_sq_not_mem : Uq.E (RatFunc ℚ) q sl2 0 ^ 2 ∉ lusztigGenerators q sl2 := by
  intro hx
  have hv := val_sub_val_inv_ne_zero (q ^ (CartanDatum.typeA 1).d default)
    (pow_zpow_eq_one q ratFuncX_zpow_eq_one ((CartanDatum.typeA 1).d_pos default).ne')
  rw [← one_smul (RatFunc ℚ) (Uq.E (RatFunc ℚ) q sl2 0 ^ 2)] at hx
  have h := smul_E_pow_mem q two_ne_zero hv hx
  rw [one_mul, show (CartanDatum.typeA 1).d default = 1 from rfl, pow_one, qFactorial_two,
    Units.val_inv_eq_inv_val] at h
  have h0 : (q : RatFunc ℚ) ≠ 0 := q.ne_zero
  rcases h with h | h <;> field_simp at h
  · refine q_pow_ne_one (n := 4) (by norm_num) ?_
    linear_combination ((q : RatFunc ℚ) ^ 2 - 1) * h
  · refine q_pow_ne_one (n := 6) (by norm_num) ?_
    linear_combination ((q : RatFunc ℚ) + 1) * ((q : RatFunc ℚ) ^ 3 - 1) * h

/-- With symmetrizer `2` the divided powers are taken at `q ^ 2`: the element `E ^ 2 / (q + q⁻¹)`
is not one of the generators. -/
theorem long_inv_smul_E_sq_not_mem :
    ((q : RatFunc ℚ) + ((q⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))⁻¹ • Uq.E (RatFunc ℚ) q sl2Long () ^ 2 ∉
      lusztigGenerators q sl2Long := by
  intro hx
  have hv := val_sub_val_inv_ne_zero (q ^ (CartanDatum.rankOne 2 two_pos).d default)
    (pow_zpow_eq_one q ratFuncX_zpow_eq_one ((CartanDatum.rankOne 2 two_pos).d_pos default).ne')
  have h := smul_E_pow_mem q two_ne_zero hv hx
  have h0 : (q : RatFunc ℚ) ≠ 0 := q.ne_zero
  have h2 : (q : RatFunc ℚ) ^ 2 + 1 ≠ 0 := fun h2 => q_pow_ne_one (n := 4) (by norm_num)
    (by linear_combination ((q : RatFunc ℚ) ^ 2 - 1) * h2)
  rw [show (CartanDatum.rankOne 2 two_pos).d default = 2 from rfl, qFactorial_two,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h
  rcases h with h | h <;> field_simp at h
  · exact q_pow_ne_one (n := 8) (by norm_num)
      (by linear_combination ((q : RatFunc ℚ) ^ 4 - 1) * h)
  · have h3 : ((q : RatFunc ℚ) ^ 3 - 1) * ((q : RatFunc ℚ) ^ 1 - 1) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h3 with h3 | h3
    · exact q_pow_ne_one three_ne_zero (sub_eq_zero.mp h3)
    · exact q_pow_ne_one one_ne_zero (sub_eq_zero.mp h3)

end Generic

end Published.QuantumGroup.LusztigGeneratorsSanity
