import Canon.TensorCat.ModularRepresentation
import Canon.Lemmas.TensorCat.ModularRepresentation
import Canon.Lemmas.TensorCat.ModularCongruence
import Canon.Lemmas.TensorCat.CongruenceKernel
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.TensorCat.VecG.SemionModularData
import Canon.Lemmas.TensorCat.VecG.ToricModularData
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.ToricDoubleModularData
import Canon.Lemmas.QuantumSl2.IsingModularData
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Tests for the projective modular representation

The general tests: in a modular category over an algebraically closed field the representation
sends `S` and `T` to the classes of the S-matrix and of the T-matrix, whose entries are the
scalars of the traces of the double braidings and of the twists; a homomorphism with these two
values is the representation; the image of `T` has the order of the T-matrix; in characteristic
zero the kernel contains `Γ(N)` for `N` that order, and `Γ(m)` exactly when `N` divides `m`.
Outside modular categories the representation is trivial.

The example is the semion category: graded vector spaces over `ℂ` on the group with two
elements, with associator scalar `-1` and braiding scalar `i` on the generator.  It is modular,
its representation sends `S` to the class of the matrix with rows `1, 1` and `1, -1` and `T`
to the class of `diag (1, i)`; the image of `T` has order four, the kernel has level exactly
four, and the pair of EGNO, with the inverse twists, defines another homomorphism.  Super
vector spaces, with braiding scalar `-1`, are not modular and their representation is trivial.

The second example is the toric code `TensorCat.ToricCode`: vector spaces graded by
`ℤ/2 × ℤ/2` with the braiding of the bicharacter `(-1)^(a b')`.  Its representation sends `S`
to the class of the matrix `((-1)^(a b' + a' b))` and `T` to the class of `diag (1, 1, 1, -1)`,
and the kernel has level exactly two.

The third example has a class that is not its own dual: vector spaces graded by `ℤ/3` over
`ℂ` with braiding scalars `ω ^ (x y)`, `ω = exp (2 π i / 3)`.  Its representation sends `S` to
the class of `(ω ^ (x y))`, the matrix with the dual, and not to the class of the matrix
`(ω ^ (2 x y))` without it; no homomorphism sends `S` to the class of the latter and `T` to
the class of the T-matrix `diag (1, ω, ω)`.

The toric code as the Drinfeld centre of the complex vector spaces graded by the group with two
elements has the values of the second example, in a labelling of its classes by `ℤ/2 × ℤ/2`:
`S` goes to the class of the matrix `½ ((-1)^(s₁ t₂ + s₂ t₁))`, `T` to the class of
`diag (1, 1, 1, -1)`, and the kernel has level exactly two.

The last example has simple objects that are not invertible: the quotient category of quantum
`sl₂` at a sixteenth root of unity `s`, with the fusion rules of the Ising category.  There
`S` goes to the class of the matrix with rows `(1, d, 1)`, `(d, 0, -d)`, `(1, -d, 1)`, where
`d ^ 2 = 2`, and `T` to the class of `diag (1, s ^ 3, -1)`; the image of `T` has order sixteen
and the kernel has level exactly sixteen.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace ModularRepresentationSanity

universe w v u

open CategoryTheory MonoidalCategory Matrix MatrixGroups groupCohomology

/-! ### Modular categories over an algebraically closed field -/

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- In a modular category the representation sends `S` to the class of an invertible matrix
whose entry at `(a, b)` is the scalar of the trace of the double braiding of the dual of `a`
with `b`, and `T` to the class of an invertible diagonal matrix whose entry at `a` is the
scalar by which the twist acts on `a`.  The entries are scalars of the endomorphisms
themselves: the default value `0` of the scalar of an endomorphism is not met. -/
theorem modularRep_of_isModular (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) :
    ∃ A B : GL (SimpleClass C) k,
      (∀ a b : SimpleClass C, (A : Matrix (SimpleClass C) (SimpleClass C) k) a b • 𝟙 (𝟙_ C) =
        sPairing θ (a.out)ᘁ b.out) ∧
      (∀ a : SimpleClass C, (B : Matrix (SimpleClass C) (SimpleClass C) k) a a • 𝟙 a.out =
        θ.hom.app a.out) ∧
      (∀ a b : SimpleClass C, a ≠ b → (B : Matrix (SimpleClass C) (SimpleClass C) k) a b = 0) ∧
      modularRep k θ ModularGroup.S = ProjGenLinGroup.mk A ∧
      modularRep k θ ModularGroup.T = ProjGenLinGroup.mk B := by
  have := h.1.1
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep k
  refine ⟨A, B, fun a b => ?_, fun a => ?_, fun a b hab => ?_, hS, hT⟩
  · rw [hA, dualSMatrix_apply]
    exact endScalar_smul_id_eq h.1.1.unit_end _
  · rw [hB, twistMatrix_apply_self]
    exact twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)
  · rw [hB, twistMatrix_apply_ne k θ hab]

/-- In a modular category the matrix of the image of `S` is the S-matrix `(s_{a, b})` of EGNO
with the dual class in its first index. -/
theorem modularRep_S_eq_sMatrix_dual [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) :
    ∃ A : GL (SimpleClass C) k,
      (∀ a b : SimpleClass C, (A : Matrix (SimpleClass C) (SimpleClass C) k) a b =
        sMatrix k θ (SimpleClass.dual k a) b) ∧
      modularRep k θ ModularGroup.S = ProjGenLinGroup.mk A := by
  obtain ⟨A, B, hA, -, hS, -⟩ := h.exists_modularRep k
  exact ⟨A, fun a b => by rw [hA, dualSMatrix_apply_eq_sMatrix], hS⟩

/-- In a modular category any homomorphism with the two prescribed values is the projective
modular representation: the choice in the definition is unique. -/
theorem modularRep_unique (θ : 𝟭 C ≅ 𝟭 C) (hm : IsModular k θ) (A B : GL (SimpleClass C) k)
    (hA : (A : Matrix (SimpleClass C) (SimpleClass C) k) = dualSMatrix k θ)
    (hB : (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ)
    (ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k)
    (hS : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (hT : ρ ModularGroup.T = ProjGenLinGroup.mk B) : modularRep k θ = ρ :=
  modularRep_eq k θ hm hA hB hS hT

/-- The relations of the modular group hold up to scalars for the matrices of the images of
`S` and `T`: the cube of the product is a scalar multiple of the square of the first, whose
fourth power is scalar. -/
theorem matrix_relations_of_modularRep (θ : 𝟭 C ≅ 𝟭 C) (A B : GL (SimpleClass C) k)
    (hS : modularRep k θ ModularGroup.S = ProjGenLinGroup.mk A)
    (hT : modularRep k θ ModularGroup.T = ProjGenLinGroup.mk B) :
    (∃ c : k, ((A : Matrix (SimpleClass C) (SimpleClass C) k) * B) ^ 3 =
        c • (A : Matrix (SimpleClass C) (SimpleClass C) k) ^ 2) ∧
      ∃ c : k, (A : Matrix (SimpleClass C) (SimpleClass C) k) ^ 4 = c • 1 :=
  ModularData.exists_smul_of_map_S_of_map_T (modularRep k θ) hS hT

/-- In a modular category the matrices `S'` and `T` of the images of `S` and `T` satisfy the
relations of the modular group with the scalars of the source: `(S' T)³ = τ⁺ S'²` for the Gauss
sum `τ⁺` of the twists, and `S'⁴ = (dim C)²`. -/
theorem modularRep_relations (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) :
    ∃ A B : GL (SimpleClass C) k,
      ((A : Matrix (SimpleClass C) (SimpleClass C) k) * B) ^ 3 =
        gaussSum k θ 1 • (A : Matrix (SimpleClass C) (SimpleClass C) k) ^ 2 ∧
      (A : Matrix (SimpleClass C) (SimpleClass C) k) ^ 4 =
        premodularDim k θ ^ 2 • (1 : Matrix (SimpleClass C) (SimpleClass C) k) ∧
      (A : Matrix (SimpleClass C) (SimpleClass C) k) = dualSMatrix k θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ ∧
      modularRep k θ ModularGroup.S = ProjGenLinGroup.mk A ∧
      modularRep k θ ModularGroup.T = ProjGenLinGroup.mk B := by
  obtain ⟨A, B, hA, hB, hS, hT⟩ := h.exists_modularRep k
  refine ⟨A, B, ?_, ?_, hA, hB, hS, hT⟩
  · rw [hA, hB, h.dualSMatrix_mul_twistMatrix_pow_three k]
  · rw [hA, h.dualSMatrix_pow_four k]

/-- Normalised by a square root `r` of the dimension, the matrix `s = r⁻¹ S'` and the T-matrix
satisfy `s⁴ = 1` and `(s T)³ = (τ⁺ / r) s²`. -/
theorem normalized_relations (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) (r : k)
    (hr : r ^ 2 = premodularDim k θ) :
    (r⁻¹ • dualSMatrix k θ) ^ 4 = 1 ∧
      (r⁻¹ • dualSMatrix k θ * twistMatrix k θ) ^ 3 =
        (gaussSum k θ 1 / r) • (r⁻¹ • dualSMatrix k θ) ^ 2 := by
  have hr0 : r ≠ 0 := fun h0 => h.premodularDim_ne_zero k (by rw [← hr, h0, zero_pow two_ne_zero])
  constructor
  · rw [smul_pow, h.dualSMatrix_pow_four k, ← hr, smul_smul, ← pow_mul, ← mul_pow,
      inv_mul_cancel₀ hr0, one_pow, one_smul]
  · rw [Matrix.smul_mul, smul_pow, smul_pow, h.dualSMatrix_mul_twistMatrix_pow_three k,
      smul_smul, smul_smul]
    congr 1
    field_simp

/-- The square of the image of `S`, the image of `-1`, is the class of the charge conjugation
matrix, the permutation matrix of the duality `a ↦ a^*` on the classes. -/
theorem modularRep_S_sq [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) :
    ∃ E : GL (SimpleClass C) k,
      (∀ a b : SimpleClass C, (E : Matrix (SimpleClass C) (SimpleClass C) k) a b =
        if a = SimpleClass.dual k b then 1 else 0) ∧
      modularRep k θ (ModularGroup.S ^ 2) = ProjGenLinGroup.mk E := by
  obtain ⟨A, B, hA, -, hS, -⟩ := h.exists_modularRep k
  have hE := ModularData.dualMatrix_mul_self (k := k)
    (SimpleClass.dual_involutive k (C := C))
  let E : GL (SimpleClass C) k := ⟨_, _, hE, hE⟩
  refine ⟨E, fun a b => rfl, ?_⟩
  rw [map_pow, hS, ← map_pow, ← mul_inv_eq_one, ← map_inv, ← map_mul]
  refine ModularData.mk_eq_one_of_coe_eq_smul_one (c := premodularDim k θ) ?_
  rw [Units.val_mul, Units.val_pow_eq_pow_val, hA, h.dualSMatrix_sq k, Matrix.smul_mul]
  exact congrArg (premodularDim k θ • ·) hE

/-- The pair of EGNO Section 8.16, the S-matrix `(s_{a, b})` and the T-matrix of the inverse
twists, defines the same representation up to conjugation of `SL(2, ℤ)` by the diagonal matrix
with entries `1` and `-1`. -/
theorem egno_pair_eq_modularRep_comp_conjDiag (θ : 𝟭 C ≅ 𝟭 C)
    (h : IsModular k θ) (A' B' : GL (SimpleClass C) k)
    (hA' : (A' : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ)
    (hB' : (B' : Matrix (SimpleClass C) (SimpleClass C) k) = tMatrix k θ)
    (ρ' : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k)
    (hS' : ρ' ModularGroup.S = ProjGenLinGroup.mk A')
    (hT' : ρ' ModularGroup.T = ProjGenLinGroup.mk B') :
    ρ' = (modularRep k θ).comp ModularGroup.conjDiag :=
  h.eq_modularRep_comp_conjDiag k hA' hB' hS' hT'

/-- The image of `T` has the order of the T-matrix. -/
theorem orderOf_modularRep_T_of_isModular (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) :
    orderOf (modularRep k θ ModularGroup.T) = orderOf (twistMatrix k θ) :=
  h.orderOf_modularRep_T k

/-- The representation is that of a modular category with its twist: when `θ` is not a ribbon
structure making the category modular, it is trivial. -/
theorem modularRep_trivial_of_not_isModular (θ : 𝟭 C ≅ 𝟭 C) (h : ¬ IsModular k θ) :
    modularRep k θ = 1 :=
  modularRep_eq_one_of_not_isModular k θ h

/-- When the S-matrix is not invertible the representation is trivial. -/
theorem modularRep_trivial_of_not_isUnit (θ : 𝟭 C ≅ 𝟭 C) (h : ¬ IsUnit (dualSMatrix k θ)) :
    modularRep k θ = 1 :=
  modularRep_eq_one_of_not_isUnit k θ h

/-- The congruence subgroup theorem: in a modular category over an algebraically closed field of
characteristic zero the kernel contains `Γ(N)`, `N` being the order of the T-matrix. -/
theorem Gamma_orderOf_twistMatrix_le_ker_modularRep [CharZero k] (θ : 𝟭 C ≅ 𝟭 C)
    (h : IsModular k θ) :
    CongruenceSubgroup.Gamma (orderOf (twistMatrix k θ)) ≤ (modularRep k θ).ker :=
  h.Gamma_le_ker_modularRep k

/-- The level of the kernel is the order of the T-matrix: the kernel contains `Γ(m)` exactly
when that order divides `m`. -/
theorem Gamma_le_ker_modularRep_iff_orderOf_twistMatrix_dvd [CharZero k] (θ : 𝟭 C ≅ 𝟭 C)
    (h : IsModular k θ) (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (modularRep k θ).ker ↔ orderOf (twistMatrix k θ) ∣ m :=
  h.Gamma_le_ker_modularRep_iff k
    (h.isCongruenceSubgroup_ker_modularRep_of_Gamma_le k (h.Gamma_le_ker_modularRep k)) m

/-- Vafa's theorem for the representation: in characteristic zero the image of `T` has finite
order. -/
theorem isOfFinOrder_modularRep_T [CharZero k] (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) :
    IsOfFinOrder (modularRep k θ ModularGroup.T) := by
  rw [← orderOf_pos_iff, h.orderOf_modularRep_T k, orderOf_pos_iff]
  exact h.isOfFinOrder_diagonal_twistScalar k

/-- In characteristic zero the representation factors through a finite quotient of the modular
group: its image is finite. -/
theorem finite_range_modularRep [CharZero k] (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ) :
    Finite (modularRep k θ).range := by
  obtain ⟨N, hN, hle⟩ :=
    h.isCongruenceSubgroup_ker_modularRep_of_Gamma_le k (h.Gamma_le_ker_modularRep k)
  exact ModularGroup.finite_range_of_Gamma_le_ker (modularRep k θ) hN hle

/-- The dual in the S-matrix cannot be left out: in a modular category with a class of simple
objects that is not its own dual, the representation does not send `S` to the class of the
S-matrix `(s_{a, b})` of EGNO. -/
theorem modularRep_S_ne_mk_sMatrix [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (h : IsModular k θ)
    (a : SimpleClass C) (ha : SimpleClass.dual k a ≠ a) (A : GL (SimpleClass C) k)
    (hA : (A : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ) :
    modularRep k θ ModularGroup.S ≠ ProjGenLinGroup.mk A :=
  h.modularRep_S_ne_mk_sMatrix k ha hA

/-- In a modular category with a class of simple objects that is not its own dual, no
homomorphism at all sends `S` to the class of the S-matrix `(s_{a, b})`, without the dual, and
`T` to the class of the T-matrix of the twists. -/
theorem not_exists_map_S_sMatrix_map_T_twistMatrix [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C)
    (h : IsModular k θ) (a : SimpleClass C) (ha : SimpleClass.dual k a ≠ a) :
    ¬ ∃ (ρ : SL(2, ℤ) →* ProjGenLinGroup (SimpleClass C) k) (A B : GL (SimpleClass C) k),
      (A : Matrix (SimpleClass C) (SimpleClass C) k) = sMatrix k θ ∧
      (B : Matrix (SimpleClass C) (SimpleClass C) k) = twistMatrix k θ ∧
      ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B := by
  rintro ⟨ρ, A, B, hA, hB, hS, hT⟩
  exact ha (h.dual_eq_self_of_map_S_of_map_T k hA hB hS hT a)

end General

/-! ### The semion category -/

section Semion

open scoped Classical

attribute [local instance] VecG.fintypeSemionClass

/-- The semion category is modular, and its projective modular representation sends `S` to the
class of the matrix with entries `1, 1, 1, -1` and `T` to the class of the diagonal matrix with
entries `1, i`. -/
theorem modularRep_semion :
    IsModular ℂ (VecG.twist VecG.semion) ∧
      ∃ A B : GL VecG.SemionClass ℂ,
        (∀ g h : Multiplicative (ZMod 2),
          (A : Matrix VecG.SemionClass VecG.SemionClass ℂ) (VecG.semionClass g)
            (VecG.semionClass h) = if g = VecG.genTwo ∧ h = VecG.genTwo then -1 else 1) ∧
        (∀ g h : Multiplicative (ZMod 2),
          (B : Matrix VecG.SemionClass VecG.SemionClass ℂ) (VecG.semionClass g)
            (VecG.semionClass h) =
              if g = h then (if g = VecG.genTwo then Complex.I else 1) else 0) ∧
        modularRep ℂ (VecG.twist VecG.semion) ModularGroup.S = ProjGenLinGroup.mk A ∧
        modularRep ℂ (VecG.twist VecG.semion) ModularGroup.T = ProjGenLinGroup.mk B := by
  refine ⟨VecG.isModular_semion, ?_⟩
  obtain ⟨A, B, hA, hB, hS, hT⟩ := VecG.isModular_semion.exists_modularRep ℂ
  exact ⟨A, B, fun g h => by rw [hA, VecG.dualSMatrix_semion],
    fun g h => by rw [hB, VecG.twistMatrix_semion], hS, hT⟩

/-- The image of `T` under the representation of the semion category has order four. -/
theorem orderOf_modularRep_semion_T :
    orderOf (modularRep ℂ (VecG.twist VecG.semion) ModularGroup.T) = 4 := by
  rw [VecG.isModular_semion.orderOf_modularRep_T ℂ, VecG.orderOf_twistMatrix_semion]

/-- The images of `S` and `T` under the representation of the semion category do not
commute. -/
theorem modularRep_semion_T_mul_S_ne :
    modularRep ℂ (VecG.twist VecG.semion) (ModularGroup.T * ModularGroup.S) ≠
      modularRep ℂ (VecG.twist VecG.semion) (ModularGroup.S * ModularGroup.T) := by
  obtain ⟨A, B, hA, hB, hS, hT⟩ := VecG.isModular_semion.exists_modularRep ℂ
  rw [map_mul, map_mul, hS, hT, ← map_mul, ← map_mul]
  intro h
  obtain ⟨c, hc⟩ := ModularData.exists_coe_eq_smul_of_mk_eq_mk h
  rw [Units.val_mul, Units.val_mul, hA, hB] at hc
  exact VecG.twistMatrix_mul_dualSMatrix_semion_ne_smul c hc

/-- The pair of EGNO, the S-matrix without dual and the T-matrix of the inverse twists, defines
another homomorphism on the semion category: the representation is not invariant under
conjugation of `SL(2, ℤ)` by the diagonal matrix with entries `1` and `-1`. -/
theorem modularRep_semion_ne_comp_conjDiag :
    (modularRep ℂ (VecG.twist VecG.semion)).comp ModularGroup.conjDiag ≠
      modularRep ℂ (VecG.twist VecG.semion) := by
  obtain ⟨A, B, -, hB, -, hT⟩ := VecG.isModular_semion.exists_modularRep ℂ
  intro h
  have h1 := congrArg (fun ρ : SL(2, ℤ) →* ProjGenLinGroup VecG.SemionClass ℂ =>
    ρ ModularGroup.T) h
  simp only [MonoidHom.comp_apply, ModularGroup.conjDiag_T, map_inv] at h1
  rw [inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, hT, ← map_mul] at h1
  obtain ⟨c, hc⟩ := ModularData.exists_coe_eq_smul_one_of_mk_eq_one h1
  rw [Units.val_mul, hB, ← pow_two] at hc
  refine VecG.twistMatrix_semion_pow_ne_smul_one ?_ c hc
  rw [Complex.I_sq]
  norm_num

/-- The congruence subgroup theorem on the semion category: the kernel of its projective modular
representation contains `Γ(4)` and no `Γ(n)` with `0 < n < 4`. -/
theorem Gamma_four_le_ker_modularRep_semion :
    CongruenceSubgroup.Gamma 4 ≤ (modularRep ℂ (VecG.twist VecG.semion)).ker ∧
      ∀ n : ℕ, 0 < n → n < 4 →
        ¬ CongruenceSubgroup.Gamma n ≤ (modularRep ℂ (VecG.twist VecG.semion)).ker := by
  have h := VecG.isModular_semion.Gamma_le_ker_modularRep ℂ
  rw [VecG.orderOf_twistMatrix_semion] at h
  refine ⟨h, fun n hn hlt => ?_⟩
  refine VecG.isModular_semion.not_Gamma_le_ker_modularRep_of_lt ℂ hn ?_
  rwa [VecG.orderOf_twistMatrix_semion]

end Semion

/-! ### The toric code -/

section ToricCode

open scoped Classical

attribute [local instance] VecG.fintypeToricClass

/-- The toric code is modular, and its projective modular representation sends `S` to the class
of the matrix whose entry at the degrees `(a, b)` and `(a', b')` is `(-1)^(a b' + a' b)`, and
`T` to the class of the diagonal matrix with entry `-1` at the fermion, of degree `(1, 1)`, and
`1` at the three other classes. -/
theorem modularRep_toricCode :
    IsModular ℂ (VecG.twist ToricCode.cocycle) ∧
      ∃ A B : GL VecG.ToricClass ℂ,
        (∀ x y : ZMod 2 × ZMod 2,
          (A : Matrix VecG.ToricClass VecG.ToricClass ℂ) (VecG.toricClass x)
            (VecG.toricClass y) = if x.1 * y.2 + y.1 * x.2 = 0 then 1 else -1) ∧
        (∀ x y : ZMod 2 × ZMod 2,
          (B : Matrix VecG.ToricClass VecG.ToricClass ℂ) (VecG.toricClass x)
            (VecG.toricClass y) = if x = y then (if x = (1, 1) then -1 else 1) else 0) ∧
        modularRep ℂ (VecG.twist ToricCode.cocycle) ModularGroup.S = ProjGenLinGroup.mk A ∧
        modularRep ℂ (VecG.twist ToricCode.cocycle) ModularGroup.T = ProjGenLinGroup.mk B := by
  refine ⟨VecG.isModular_toricCode, ?_⟩
  obtain ⟨A, B, hA, hB, hS, hT⟩ := VecG.isModular_toricCode.exists_modularRep ℂ
  exact ⟨A, B, fun x y => by rw [hA, VecG.dualSMatrix_toricCode],
    fun x y => by rw [hB, VecG.twistMatrix_toricCode], hS, hT⟩

/-- The value of `S` on the toric code with the normalising factor `1 / 2`, the inverse of the
square root of the global dimension `4`: the representation sends `S` to the class of the
matrix `(1 / 2) (-1)^(a b' + a' b)` as well, a scalar multiple of the matrix of
`modularRep_toricCode`. -/
theorem modularRep_toricCode_S_normalized :
    ∃ A : GL VecG.ToricClass ℂ,
      (∀ x y : ZMod 2 × ZMod 2,
        (A : Matrix VecG.ToricClass VecG.ToricClass ℂ) (VecG.toricClass x)
          (VecG.toricClass y) = 1 / 2 * if x.1 * y.2 + y.1 * x.2 = 0 then 1 else -1) ∧
      modularRep ℂ (VecG.twist ToricCode.cocycle) ModularGroup.S = ProjGenLinGroup.mk A := by
  obtain ⟨-, A, -, hA, -, hS, -⟩ := modularRep_toricCode
  let Z : GL VecG.ToricClass ℂ :=
    ⟨(1 / 2 : ℂ) • 1, (2 : ℂ) • 1, by simp, by simp⟩
  have hZ : ProjGenLinGroup.mk Z = 1 :=
    ModularData.mk_eq_one_of_coe_eq_smul_one (c := 1 / 2) rfl
  refine ⟨Z * A, fun x y => ?_, ?_⟩
  · rw [Units.val_mul, show (Z : Matrix VecG.ToricClass VecG.ToricClass ℂ) = (1 / 2 : ℂ) • 1
      from rfl, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, hA, smul_eq_mul]
  · rw [map_mul, hZ, one_mul, hS]

/-- The congruence subgroup theorem on the toric code: the kernel of its projective modular
representation contains `Γ(2)` and not `Γ(1)`, the whole modular group. -/
theorem Gamma_two_le_ker_modularRep_toricCode :
    CongruenceSubgroup.Gamma 2 ≤ (modularRep ℂ (VecG.twist ToricCode.cocycle)).ker ∧
      ¬ CongruenceSubgroup.Gamma 1 ≤ (modularRep ℂ (VecG.twist ToricCode.cocycle)).ker := by
  have h := VecG.isModular_toricCode.Gamma_le_ker_modularRep ℂ
  rw [VecG.orderOf_twistMatrix_toricCode] at h
  refine ⟨h, VecG.isModular_toricCode.not_Gamma_le_ker_modularRep_of_lt ℂ one_pos ?_⟩
  rw [VecG.orderOf_twistMatrix_toricCode]
  exact one_lt_two

end ToricCode

/-! ### Graded vector spaces of `ℤ/3`: a class that is not its own dual -/

section CyclicThree

open scoped Classical

attribute [local instance] VecG.fintypeClassThreeComplex

/-- Graded vector spaces of `ℤ/3` over `ℂ` with braiding scalars `ω ^ (x y)`,
`ω = exp (2 π i / 3)`, form a modular category, and its projective modular representation sends
`S` to the class of the matrix `(ω ^ (x y))`, the S-matrix with the dual, and `T` to the class
of the diagonal matrix of the twists `ω ^ (x ^ 2)`, that is `diag (1, ω, ω)`. -/
theorem modularRep_cyclicThreeComplex :
    IsModular ℂ (VecG.twist VecG.cyclicThreeComplex) ∧
      ∃ A B : GL VecG.ClassThreeComplex ℂ,
        (∀ g h : Multiplicative (ZMod 3),
          (A : Matrix VecG.ClassThreeComplex VecG.ClassThreeComplex ℂ)
            (VecG.classThreeComplex g) (VecG.classThreeComplex h) =
              (VecG.cubeRootUnit : ℂ) ^ (g.toAdd.val * h.toAdd.val)) ∧
        (∀ g h : Multiplicative (ZMod 3),
          (B : Matrix VecG.ClassThreeComplex VecG.ClassThreeComplex ℂ)
            (VecG.classThreeComplex g) (VecG.classThreeComplex h) =
              if g = h then (VecG.cubeRootUnit : ℂ) ^ (g.toAdd.val * g.toAdd.val) else 0) ∧
        modularRep ℂ (VecG.twist VecG.cyclicThreeComplex) ModularGroup.S =
          ProjGenLinGroup.mk A ∧
        modularRep ℂ (VecG.twist VecG.cyclicThreeComplex) ModularGroup.T =
          ProjGenLinGroup.mk B := by
  refine ⟨VecG.isModular_cyclicThreeComplex, ?_⟩
  obtain ⟨A, B, hA, hB, hS, hT⟩ := VecG.isModular_cyclicThreeComplex.exists_modularRep ℂ
  exact ⟨A, B, fun g h => by rw [hA, VecG.dualSMatrix_cyclicThreeComplex],
    fun g h => by rw [hB, VecG.twistMatrix_cyclicThreeComplex], hS, hT⟩

/-- On graded vector spaces of `ℤ/3` the image of `S` is not the class of the S-matrix without
the dual, the matrix `(ω ^ (2 x y))`. -/
theorem modularRep_cyclicThreeComplex_S_ne (A : GL VecG.ClassThreeComplex ℂ)
    (hA : ∀ g h : Multiplicative (ZMod 3),
      (A : Matrix VecG.ClassThreeComplex VecG.ClassThreeComplex ℂ)
        (VecG.classThreeComplex g) (VecG.classThreeComplex h) =
          (VecG.cubeRootUnit : ℂ) ^ (2 * (g.toAdd.val * h.toAdd.val))) :
    modularRep ℂ (VecG.twist VecG.cyclicThreeComplex) ModularGroup.S ≠
      ProjGenLinGroup.mk A := by
  refine VecG.isModular_cyclicThreeComplex.modularRep_S_ne_mk_sMatrix ℂ
    VecG.dual_classThreeComplex_ne ?_
  ext a b
  obtain ⟨g, rfl⟩ := VecG.classThreeComplex_surjective a
  obtain ⟨h, rfl⟩ := VecG.classThreeComplex_surjective b
  rw [hA, VecG.sMatrix_cyclicThreeComplex]

/-- On graded vector spaces of `ℤ/3` no homomorphism sends `S` to the class of the S-matrix
without the dual and `T` to the class of the T-matrix. -/
theorem not_exists_map_S_sMatrix_map_T_twistMatrix_cyclicThreeComplex :
    ¬ ∃ (ρ : SL(2, ℤ) →* ProjGenLinGroup VecG.ClassThreeComplex ℂ)
        (A B : GL VecG.ClassThreeComplex ℂ),
      (A : Matrix VecG.ClassThreeComplex VecG.ClassThreeComplex ℂ) =
        sMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) ∧
      (B : Matrix VecG.ClassThreeComplex VecG.ClassThreeComplex ℂ) =
        twistMatrix ℂ (VecG.twist VecG.cyclicThreeComplex) ∧
      ρ ModularGroup.S = ProjGenLinGroup.mk A ∧ ρ ModularGroup.T = ProjGenLinGroup.mk B :=
  not_exists_map_S_sMatrix_map_T_twistMatrix ℂ _ VecG.isModular_cyclicThreeComplex _
    VecG.dual_classThreeComplex_ne

end CyclicThree

/-! ### The toric code as a quantum double -/

section ToricDouble

open scoped Classical

/-- The toric code as the Drinfeld centre of the complex vector spaces graded by the group with
two elements, with the twist of its pivotal structure.  It is modular; its classes of simple
objects are labelled by `ℤ/2 × ℤ/2`, the label `0` being the class of the unit object and the
tensor product adding the labels; its projective modular representation sends `S` to the class
of the matrix with entries `½ (-1) ^ (s₁ t₂ + s₂ t₁)` and `T` to the class of the diagonal
matrix with entries `(-1) ^ (t₁ t₂)`, that is, `diag (1, 1, 1, -1)`. -/
theorem modularRep_toricDouble [Fintype (SimpleClass VecG.ToricDouble)] :
    IsModular ℂ (pivotalTwist VecG.ToricDouble pivotalIso pivotalIso_naturality) ∧
      ∃ (e : ZMod 2 × ZMod 2 ≃ SimpleClass VecG.ToricDouble)
        (A B : GL (SimpleClass VecG.ToricDouble) ℂ),
        Nonempty ((e 0).out ≅ 𝟙_ VecG.ToricDouble) ∧
        (∀ s t, Nonempty ((e (s + t)).out ≅ (e s).out ⊗ (e t).out)) ∧
        (∀ s t, (A : Matrix (SimpleClass VecG.ToricDouble) (SimpleClass VecG.ToricDouble) ℂ)
          (e s) (e t) = 1 / 2 * (-1) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) ∧
        (∀ s t, (B : Matrix (SimpleClass VecG.ToricDouble) (SimpleClass VecG.ToricDouble) ℂ)
          (e s) (e t) = if s = t then (-1) ^ (s.1.val * s.2.val) else 0) ∧
        modularRep ℂ (pivotalTwist VecG.ToricDouble
          pivotalIso pivotalIso_naturality) ModularGroup.S = ProjGenLinGroup.mk A ∧
        modularRep ℂ (pivotalTwist VecG.ToricDouble
          pivotalIso pivotalIso_naturality) ModularGroup.T = ProjGenLinGroup.mk B := by
  have h := VecG.isModular_toricDouble
  obtain ⟨e, h0, hadd, hT, hS⟩ := VecG.exists_twistMatrix_dualSMatrix_toricDouble
  obtain ⟨A₀, B, hA₀, hB, hρS, hρT⟩ := h.exists_modularRep ℂ
  let A : GL (SimpleClass VecG.ToricDouble) ℂ :=
    ⟨(1 / 2 : ℂ) • (A₀ : Matrix (SimpleClass VecG.ToricDouble) (SimpleClass VecG.ToricDouble) ℂ),
      (2 : ℂ) • ((A₀⁻¹ : GL (SimpleClass VecG.ToricDouble) ℂ) :
        Matrix (SimpleClass VecG.ToricDouble) (SimpleClass VecG.ToricDouble) ℂ),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv]; norm_num,
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul]; norm_num⟩
  have hA : ProjGenLinGroup.mk A = ProjGenLinGroup.mk A₀ := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    refine ModularData.mk_eq_one_of_coe_eq_smul_one (c := 1 / 2) ?_
    change (1 / 2 : ℂ) • (A₀ : Matrix (SimpleClass VecG.ToricDouble)
      (SimpleClass VecG.ToricDouble) ℂ) * _ = _
    rw [Matrix.smul_mul, Units.mul_inv]
  refine ⟨h, e, A, B, h0, hadd, fun s t => ?_, fun s t => ?_, hρS.trans hA.symm, hρT⟩
  · change ((1 / 2 : ℂ) • (A₀ : Matrix (SimpleClass VecG.ToricDouble)
      (SimpleClass VecG.ToricDouble) ℂ)) (e s) (e t) = _
    rw [hA₀, hS, Matrix.smul_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, smul_eq_mul]
  · rw [hB, hT, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Matrix.diagonal_apply]

/-- The congruence subgroup theorem on the toric code as a quantum double: the kernel of its
projective modular representation contains `Γ(2)` and not `Γ(1)`, the whole modular group. -/
theorem Gamma_two_le_ker_modularRep_toricDouble [Fintype (SimpleClass VecG.ToricDouble)] :
    CongruenceSubgroup.Gamma 2 ≤ (modularRep ℂ (pivotalTwist VecG.ToricDouble
      pivotalIso pivotalIso_naturality)).ker ∧
      ¬ CongruenceSubgroup.Gamma 1 ≤ (modularRep ℂ (pivotalTwist VecG.ToricDouble
        pivotalIso pivotalIso_naturality)).ker := by
  have h := VecG.isModular_toricDouble.Gamma_le_ker_modularRep ℂ
  rw [VecG.orderOf_twistMatrix_toricDouble] at h
  refine ⟨h, VecG.isModular_toricDouble.not_Gamma_le_ker_modularRep_of_lt ℂ one_pos ?_⟩
  rw [VecG.orderOf_twistMatrix_toricDouble]
  exact one_lt_two

end ToricDouble

/-! ### Quantum `sl₂` at a sixteenth root of unity -/

section QuantumSl2

open scoped Classical

variable {k : Type u} [Field k] [IsAlgClosed k] {s : kˣ}
  [Fintype (SimpleClass (QuantumSl2.FundamentalQuotient s))]

/-- The quotient category of quantum `sl₂` for `q = s ^ 2` with `q ^ 2` a primitive fourth root
of unity, a modular category with the fusion rules of the Ising category, whose objects are not
all invertible.  In the order of the unit object, the fundamental object and the third simple
object, its projective modular representation sends `S` to the class of the matrix with rows
`(1, d, 1)`, `(d, 0, -d)`, `(1, -d, 1)`, where `d ^ 2 = 2`, and `T` to the class of
`diag (1, s ^ 3, -1)`. -/
theorem modularRep_quantumSl2 (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    IsModular k (QuantumSl2.FundamentalQuotient.twist s) ∧
      ∃ d : k, d ^ 2 = 2 ∧
        ∃ (e : Fin 3 ≃ SimpleClass (QuantumSl2.FundamentalQuotient s))
          (A B : GL (SimpleClass (QuantumSl2.FundamentalQuotient s)) k),
          Nonempty ((e 0).out ≅ 𝟙_ (QuantumSl2.FundamentalQuotient s)) ∧
          Nonempty ((e 1).out ≅ QuantumSl2.FundamentalQuotient.fundamental s) ∧
          (A : Matrix (SimpleClass (QuantumSl2.FundamentalQuotient s))
              (SimpleClass (QuantumSl2.FundamentalQuotient s)) k) =
            (!![1, d, 1; d, 0, -d; 1, -d, 1]).submatrix e.symm e.symm ∧
          (B : Matrix (SimpleClass (QuantumSl2.FundamentalQuotient s))
              (SimpleClass (QuantumSl2.FundamentalQuotient s)) k) =
            (Matrix.diagonal ![1, (s : k) ^ 3, -1]).submatrix e.symm e.symm ∧
          modularRep k (QuantumSl2.FundamentalQuotient.twist s) ModularGroup.S =
            ProjGenLinGroup.mk A ∧
          modularRep k (QuantumSl2.FundamentalQuotient.twist s) ModularGroup.T =
            ProjGenLinGroup.mk B := by
  have h := QuantumSl2.FundamentalQuotient.isModular_twist_four hs
  obtain ⟨d, hd, e, h0, h1, hT, hS⟩ :=
    QuantumSl2.FundamentalQuotient.exists_twistMatrix_dualSMatrix_of_four hs
  obtain ⟨A, B, hA, hB, hρS, hρT⟩ := h.exists_modularRep k
  exact ⟨h, d, hd, e, A, B, h0, h1, hA.trans hS, hB.trans hT, hρS, hρT⟩

/-- The image of `T` under the projective modular representation of the quotient category of
quantum `sl₂`, for `q = s ^ 2` with `q ^ 2` a primitive fourth root of unity, has order
sixteen. -/
theorem orderOf_modularRep_quantumSl2_T (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    orderOf (modularRep k (QuantumSl2.FundamentalQuotient.twist s) ModularGroup.T) = 16 := by
  rw [(QuantumSl2.FundamentalQuotient.isModular_twist_four hs).orderOf_modularRep_T k,
    QuantumSl2.FundamentalQuotient.orderOf_twistMatrix_of_four hs]

/-- The congruence subgroup theorem on the quotient category of quantum `sl₂`, for `q = s ^ 2`
with `q ^ 2` a primitive fourth root of unity, over a field of characteristic zero: the kernel
of its projective modular representation contains `Γ(16)` and no `Γ(n)` with `0 < n < 16`. -/
theorem Gamma_sixteen_le_ker_modularRep_quantumSl2 [CharZero k]
    (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    CongruenceSubgroup.Gamma 16 ≤
        (modularRep k (QuantumSl2.FundamentalQuotient.twist s)).ker ∧
      ∀ n : ℕ, 0 < n → n < 16 → ¬ CongruenceSubgroup.Gamma n ≤
        (modularRep k (QuantumSl2.FundamentalQuotient.twist s)).ker := by
  have hm := QuantumSl2.FundamentalQuotient.isModular_twist_four hs
  have h := hm.Gamma_le_ker_modularRep k
  rw [QuantumSl2.FundamentalQuotient.orderOf_twistMatrix_of_four hs] at h
  refine ⟨h, fun n hn hlt => hm.not_Gamma_le_ker_modularRep_of_lt k hn ?_⟩
  rwa [QuantumSl2.FundamentalQuotient.orderOf_twistMatrix_of_four hs]

end QuantumSl2

/-! ### Super vector spaces are not modular -/

section Fermion

open scoped Classical

attribute [local instance] VecG.fintypeFermionClass

/-- Super vector spaces are not modular, and their projective modular representation is the
trivial homomorphism. -/
theorem modularRep_fermion :
    ¬ IsModular ℂ (VecG.twist VecG.fermion) ∧ modularRep ℂ (VecG.twist VecG.fermion) = 1 :=
  ⟨VecG.not_isModular_fermion,
    modularRep_eq_one_of_not_isModular ℂ _ VecG.not_isModular_fermion⟩

end Fermion

end ModularRepresentationSanity

end TensorCat
