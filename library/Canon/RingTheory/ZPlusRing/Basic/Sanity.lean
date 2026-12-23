import Canon.RingTheory.ZPlusRing.Basic
import Canon.RingTheory.ZPlusRing.Basic.Widening.Agreement
import Canon.RingTheory.BundledBasedRing
import Canon.RingTheory.ZPlusRing.Sanity

/-!
# Tests for the bundled `ℤ₊`-rings, based rings and fusion rings

The structures `ZPlusRing`, `BasedRing`, `MultifusionRing` and `FusionRing` bundle a basis with
its laws.  The predicates `IsZPlusRing`, `IsBasedRing`, `IsMultifusionRing` and `IsFusionRing`
say the same of a given basis.  The first section proves that a basis carries one of the
structures exactly when it satisfies the matching predicate, so that the two sets of notions
agree.  The later sections give the examples of Etingof–Gelaki–Nikshych–Ostrik, Example 3.1.9
and §3.8, as structures: the integers, matrix rings, group rings, rings of rank two, and rings
given by a table of structure constants that separate the notions from each other.
-/

noncomputable section

open Module

namespace ZPlusRingBasicSanity

/-! ### The structures and the predicates on a basis agree -/

section Links

variable {ι A : Type*} [Ring A]

/-- The two predicates on a basis with non-negative structure constants are the same. -/
theorem isZPlusBasis_iff (b : Basis ι ℤ A) : b.IsZPlusBasis ↔ IsZPlusBasis b :=
  Iff.rfl

/-- A basis is the basis of a `ZPlusRing` exactly when it makes the ring a `ℤ₊`-ring. -/
theorem exists_zPlusRing_iff (b : Basis ι ℤ A) :
    (∃ R : ZPlusRing ι A, R.basis = b) ↔ IsZPlusRing b :=
  ⟨fun ⟨R, hR⟩ => hR ▸ ⟨R.isZPlusBasis, R.repr_one_nonneg⟩, fun h => ⟨⟨b, h.1, h.2⟩, rfl⟩⟩

/-- A `ZPlusRing` is determined by its basis. -/
theorem zPlusRing_ext {R R' : ZPlusRing ι A} (h : R.basis = R'.basis) : R = R' := by
  cases R
  cases R'
  cases h
  rfl

/-- A `ZPlusRing` is unital exactly when its basis makes the ring a unital `ℤ₊`-ring. -/
theorem isUnital_iff (R : ZPlusRing ι A) : R.IsUnital ↔ IsUnitalZPlusRing R.basis :=
  ⟨fun h => ⟨R.isZPlusBasis, h⟩, fun h => h.2⟩

/-- The index set `I₀` of a `ZPlusRing` is that of its basis. -/
theorem unitIndices_eq (R : ZPlusRing ι A) : R.unitIndices = ZPlusRingB.unitIndices R.basis :=
  rfl

/-- The map `τ` of a `ZPlusRing` is that of its basis. -/
theorem tau_eq (R : ZPlusRing ι A) (x : A) : R.tau x = ZPlusRingB.tau R.basis x :=
  rfl

/-- A basis is the basis of a `BasedRing` exactly when it makes the ring a based ring. -/
theorem exists_basedRing_iff (b : Basis ι ℤ A) :
    (∃ R : BasedRing ι A, R.basis = b) ↔ IsBasedRing b := by
  constructor
  · rintro ⟨R, rfl⟩
    refine ⟨⟨R.isZPlusBasis, R.repr_one_nonneg⟩, R.dual, R.dual_involutive, R.dualMap_mul,
      fun j => ?_, R.tau_mul_of_ne⟩
    have h := R.tau_mul_dual (R.dual j)
    rwa [R.dual_involutive j] at h
  · rintro ⟨hz, star, hinv, hanti, h1, h0⟩
    refine ⟨⟨⟨b, hz.1, hz.2⟩, star, hinv, hanti, fun i => ?_, h0⟩, rfl⟩
    have h := h1 (star i)
    rwa [hinv i] at h

/-- A basis is the basis of a `MultifusionRing` exactly when it makes the ring a multifusion
ring. -/
theorem exists_multifusionRing_iff (b : Basis ι ℤ A) :
    (∃ R : MultifusionRing ι A, R.basis = b) ↔ IsMultifusionRing b := by
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨(exists_basedRing_iff _).1 ⟨R.toBasedRing, rfl⟩, R.finite_index⟩
  · rintro ⟨hb, hfin⟩
    obtain ⟨R, rfl⟩ := (exists_basedRing_iff b).2 hb
    exact ⟨⟨R, hfin⟩, rfl⟩

/-- A basis is the basis of a `FusionRing` exactly when it makes the ring a fusion ring. -/
theorem exists_fusionRing_iff (b : Basis ι ℤ A) :
    (∃ R : FusionRing ι A, R.basis = b) ↔ IsFusionRing b := by
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨(exists_basedRing_iff _).1 ⟨R.toBasedRing, rfl⟩, R.isUnital, R.finite_index⟩
  · rintro ⟨hb, hu, hfin⟩
    obtain ⟨R, rfl⟩ := (exists_basedRing_iff b).2 hb
    exact ⟨⟨⟨R, hfin⟩, hu⟩, rfl⟩

/-- A based ring is a weak based ring in which every `dᵢ` is `1`. -/
def weakOfBased (R : BasedRing ι A) : WeakBasedRing ι A where
  toZPlusRing := R.toZPlusRing
  dual := R.dual
  dual_involutive := R.dual_involutive
  dualMap_mul := R.dualMap_mul
  d := fun _ => 1
  d_pos := fun _ => zero_lt_one
  tau_mul_dual := R.tau_mul_dual
  tau_mul_of_ne := R.tau_mul_of_ne

/-- A weak based ring in which every `dᵢ` is `1` is a based ring. -/
def basedOfWeak (W : WeakBasedRing ι A) (hd : ∀ i, W.d i = 1) : BasedRing ι A where
  toZPlusRing := W.toZPlusRing
  dual := W.dual
  dual_involutive := W.dual_involutive
  dualMap_mul := W.dualMap_mul
  tau_mul_dual := fun i => (W.tau_mul_dual i).trans (hd i)
  tau_mul_of_ne := W.tau_mul_of_ne

/-- The based rings are exactly the weak based rings with all `dᵢ = 1`: a `ℤ₊`-ring carries a
`BasedRing` structure exactly when it carries a `WeakBasedRing` structure whose integers `dᵢ`
are all `1`. -/
theorem exists_basedRing_iff_exists_weakBasedRing (Z : ZPlusRing ι A) :
    (∃ R : BasedRing ι A, R.toZPlusRing = Z) ↔
      ∃ W : WeakBasedRing ι A, W.toZPlusRing = Z ∧ ∀ i, W.d i = 1 :=
  ⟨fun ⟨R, hR⟩ => ⟨weakOfBased R, hR, fun _ => rfl⟩,
    fun ⟨W, hW, hd⟩ => ⟨basedOfWeak W hd, hW⟩⟩

end Links

/-! ### The integers -/

/-- The ring `ℤ` with the basis `1`: the only structure constant is `1`. -/
theorem isZPlusBasis_singleton : (Basis.singleton Unit ℤ).IsZPlusBasis :=
  ZPlusRingSanity.isZPlusBasis_singleton

/-- The ring `ℤ` with the basis `1` is a `ℤ₊`-ring. -/
theorem exists_zPlusRing_singleton : ∃ R : ZPlusRing Unit ℤ, R.basis = Basis.singleton Unit ℤ :=
  ⟨⟨Basis.singleton Unit ℤ, isZPlusBasis_singleton, fun i => by simp⟩, rfl⟩

/-! ### Matrix rings -/

section Matrices

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The ring of square integer matrices with the basis of matrix units `E i j`, and with the
transposition `E i j ↦ E j i`, is a multifusion ring. -/
theorem exists_multifusionRing_matrix :
    ∃ R : MultifusionRing (n × n) (Matrix n n ℤ),
      R.basis = Matrix.stdBasis ℤ n n ∧ R.dual = Prod.swap := by
  refine ⟨⟨⟨⟨Matrix.stdBasis ℤ n n, ZPlusRingSanity.isZPlusBasis_matrix n,
    (ZPlusRingSanity.isZPlusRing_matrix n).2⟩, Prod.swap, Prod.swap_swap, fun x y => ?_,
    fun p => ?_, fun p q h => ?_⟩, inferInstance⟩, rfl, rfl⟩
  · change (Matrix.stdBasis ℤ n n).constr ℤ (fun p : n × n => Matrix.stdBasis ℤ n n p.swap) _ =
      (Matrix.stdBasis ℤ n n).constr ℤ (fun p : n × n => Matrix.stdBasis ℤ n n p.swap) _ *
        (Matrix.stdBasis ℤ n n).constr ℤ (fun p : n × n => Matrix.stdBasis ℤ n n p.swap) _
    rw [Matrix.stdBasis_constr_swap_apply, Matrix.stdBasis_constr_swap_apply,
      Matrix.stdBasis_constr_swap_apply, Matrix.transpose_mul]
  · exact (ZPlusRingSanity.tau_matrix n _).trans
      ((Matrix.trace_stdBasis_mul_stdBasis p p.swap).trans (if_pos (Prod.swap_swap p).symm))
  · exact (ZPlusRingSanity.tau_matrix n _).trans
      ((Matrix.trace_stdBasis_mul_stdBasis p q).trans (if_neg h))

/-- In the matrix ring the basis elements occurring in the identity are the diagonal matrix
units. -/
theorem unitIndices_matrix (R : ZPlusRing (n × n) (Matrix n n ℤ))
    (hR : R.basis = Matrix.stdBasis ℤ n n) : R.unitIndices = {p | p.1 = p.2} := by
  rw [unitIndices_eq, hR]
  exact ZPlusRingSanity.unitIndices_matrix n

/-- In the matrix ring the map `τ` is the trace. -/
theorem tau_matrix (R : ZPlusRing (n × n) (Matrix n n ℤ))
    (hR : R.basis = Matrix.stdBasis ℤ n n) (M : Matrix n n ℤ) : R.tau M = M.trace := by
  rw [tau_eq, hR]
  exact ZPlusRingSanity.tau_matrix n M

end Matrices

/-- In the ring of `2 × 2` integer matrices the index set `I₀` consists of the two diagonal
pairs. -/
theorem unitIndices_matrix_two (R : ZPlusRing (Fin 2 × Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))
    (hR : R.basis = Matrix.stdBasis ℤ (Fin 2) (Fin 2)) : R.unitIndices = {(0, 0), (1, 1)} := by
  rw [unitIndices_matrix (Fin 2) R hR]
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp

/-- In the ring of `2 × 2` integer matrices `τ` takes the value `2` at the identity. -/
theorem tau_one_matrix_two (R : ZPlusRing (Fin 2 × Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))
    (hR : R.basis = Matrix.stdBasis ℤ (Fin 2) (Fin 2)) : R.tau 1 = 2 := by
  rw [tau_matrix (Fin 2) R hR, Matrix.trace_one, Fintype.card_fin]
  rfl

/-- The ring of `2 × 2` integer matrices is not unital: its identity is the sum of two basis
elements. -/
theorem not_isUnital_matrix_two (R : ZPlusRing (Fin 2 × Fin 2) (Matrix (Fin 2) (Fin 2) ℤ))
    (hR : R.basis = Matrix.stdBasis ℤ (Fin 2) (Fin 2)) : ¬ R.IsUnital := by
  rw [isUnital_iff, hR]
  exact ZPlusRingSanity.not_isUnitalZPlusRing_matrix_two

/-- The ring of `2 × 2` integer matrices, a multifusion ring, is not a fusion ring. -/
theorem not_exists_fusionRing_matrix_two :
    ¬ ∃ R : FusionRing (Fin 2 × Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      R.basis = Matrix.stdBasis ℤ (Fin 2) (Fin 2) := fun ⟨R, hR⟩ =>
  not_isUnital_matrix_two R.toZPlusRing hR R.isUnital

/-! ### Group rings -/

section GroupRing

variable (G : Type*) [Group G]

/-- A group ring with the basis of group elements is unital: the identity of the group is the
identity of the ring. -/
theorem isUnital_groupRing (R : ZPlusRing G (MonoidAlgebra ℤ G))
    (hR : R.basis = MonoidAlgebra.basis G ℤ) : R.IsUnital :=
  ⟨1, hR ▸ MonoidAlgebra.basis_one⟩

/-- In a group ring the index set `I₀` is the identity of the group alone. -/
theorem unitIndices_groupRing (R : ZPlusRing G (MonoidAlgebra ℤ G))
    (hR : R.basis = MonoidAlgebra.basis G ℤ) : R.unitIndices = {1} := by
  rw [unitIndices_eq, hR]
  exact MonoidAlgebra.setOf_basis_repr_one_ne_zero

/-- In a group ring the map `τ` is the coefficient of the identity element. -/
theorem tau_groupRing (R : ZPlusRing G (MonoidAlgebra ℤ G))
    (hR : R.basis = MonoidAlgebra.basis G ℤ) (x : MonoidAlgebra ℤ G) : R.tau x = x.coeff 1 := by
  rw [tau_eq, hR]
  exact ZPlusRingSanity.tau_groupRing G x

/-- A group ring with the basis of group elements and the inversion of the group is a based
ring. -/
theorem exists_basedRing_groupRing :
    ∃ R : BasedRing G (MonoidAlgebra ℤ G),
      R.basis = MonoidAlgebra.basis G ℤ ∧ R.dual = fun g => g⁻¹ := by
  classical
  refine ⟨⟨⟨MonoidAlgebra.basis G ℤ, ZPlusRingSanity.isZPlusBasis_groupRing G,
    fun g => MonoidAlgebra.basis_repr_one_nonneg g⟩, fun g => g⁻¹, inv_inv,
    MonoidAlgebra.basis_constr_inv_mul, fun g => ?_, fun g h hne => ?_⟩, rfl, rfl⟩
  · exact (ZPlusRingSanity.tau_groupRing G _).trans
      ((MonoidAlgebra.coeff_basis_mul_basis_one g g⁻¹).trans (if_pos (inv_inv g).symm))
  · exact (ZPlusRingSanity.tau_groupRing G _).trans
      ((MonoidAlgebra.coeff_basis_mul_basis_one g h).trans (if_neg hne))

/-- The group ring of a finite group is a fusion ring. -/
theorem exists_fusionRing_groupRing [Finite G] :
    ∃ R : FusionRing G (MonoidAlgebra ℤ G), R.basis = MonoidAlgebra.basis G ℤ :=
  (exists_fusionRing_iff _).2 ((ZPlusRingSanity.isFusionRing_groupRing_iff G).2 inferInstance)

end GroupRing

/-- The group ring of the infinite cyclic group, a based ring, has infinite rank: it is not a
multifusion ring. -/
theorem not_exists_multifusionRing_groupRing_int :
    ¬ ∃ R : MultifusionRing (Multiplicative ℤ) (MonoidAlgebra ℤ (Multiplicative ℤ)),
      R.basis = MonoidAlgebra.basis (Multiplicative ℤ) ℤ := fun ⟨R, _⟩ =>
  not_finite_iff_infinite.2 inferInstance R.finite_index

/-- The group ring of the infinite cyclic group is not a weak multifusion ring. -/
theorem not_exists_weakMultifusionRing_groupRing_int :
    ¬ ∃ W : WeakMultifusionRing (Multiplicative ℤ) (MonoidAlgebra ℤ (Multiplicative ℤ)),
      W.basis = MonoidAlgebra.basis (Multiplicative ℤ) ℤ := fun ⟨W, _⟩ =>
  not_finite_iff_infinite.2 inferInstance W.finite_index

/-! ### Rings of rank two -/

/-- The Yang–Lee ring, with basis `1, X` and `X² = 1 + X`, is a fusion ring with the identity
involution, and `τ (X * X) = τ (1 + X) = 1`. -/
theorem exists_fusionRing_yangLee :
    ∃ R : FusionRing (Fin 2) (QuadraticAlgebra ℤ 1 1),
      R.basis = QuadraticAlgebra.basis 1 1 ∧ R.dual = id ∧ R.tau (R.basis 1 * R.basis 1) = 1 := by
  obtain ⟨R, hR⟩ := (exists_fusionRing_iff _).2 ZPlusRingSanity.isFusionRing_yangLee
  have hτ : ∀ x, R.tau x = x.re := fun x => by
    rw [tau_eq, hR]
    exact ZPlusRingSanity.tau_quadratic 1 1 x
  have hd : ∀ i, R.dual i = i := fun i => by
    have h := R.tau_mul_dual i
    rw [hτ, hR] at h
    by_contra hne
    have h0 : ∀ j k : Fin 2, j ≠ k →
        (QuadraticAlgebra.basis (1 : ℤ) 1 k * QuadraticAlgebra.basis 1 1 j).re = 0 := by
      intro j k hjk
      fin_cases j <;> fin_cases k <;>
        simp [QuadraticAlgebra.basis_zero_eq_one, QuadraticAlgebra.basis_one_eq_omega] at hjk ⊢
    rw [h0 _ _ hne] at h
    exact zero_ne_one h
  refine ⟨R, hR, funext hd, ?_⟩
  have h := R.tau_mul_dual 1
  rwa [hd 1] at h

/-- The Gaussian integers with the basis `1, i` have no `ℤ₊`-basis: `i² = -1`. -/
theorem not_isZPlusBasis_gaussian : ¬ (QuadraticAlgebra.basis (-1 : ℤ) 0).IsZPlusBasis :=
  ZPlusRingSanity.not_isZPlusBasis_gaussian

/-- The Gaussian integers with the basis `1, i` are not a `ℤ₊`-ring, although the identity is
a basis element. -/
theorem not_exists_zPlusRing_gaussian :
    ¬ ∃ R : ZPlusRing (Fin 2) (QuadraticAlgebra ℤ (-1) 0),
      R.basis = QuadraticAlgebra.basis (-1) 0 := fun ⟨R, hR⟩ =>
  not_isZPlusBasis_gaussian (hR ▸ R.isZPlusBasis)

/-- The ring of real representations of the cyclic group of order three, with basis `1, V`
and `V² = 2 + V`, is a unital `ℤ₊`-ring. -/
theorem exists_zPlusRing_realRep :
    ∃ R : ZPlusRing (Fin 2) (QuadraticAlgebra ℤ 2 1),
      R.basis = QuadraticAlgebra.basis 2 1 ∧ R.IsUnital :=
  ⟨⟨QuadraticAlgebra.basis 2 1, ZPlusRingSanity.isUnitalZPlusRing_realRep.1,
    QuadraticAlgebra.basis_repr_one_nonneg 2 1⟩, rfl, ZPlusRingSanity.isUnitalZPlusRing_realRep.2⟩

/-- The ring of real representations of the cyclic group of order three is not a based ring:
`V * V` contains the identity twice. -/
theorem not_exists_basedRing_realRep :
    ¬ ∃ R : BasedRing (Fin 2) (QuadraticAlgebra ℤ 2 1), R.basis = QuadraticAlgebra.basis 2 1 :=
  fun h => ZPlusRingSanity.not_isBasedRing_realRep ((exists_basedRing_iff _).1 h)

/-! ### Rings given by structure constants -/

/-- The ring `ℤ × ℤ` with the basis `e = (1, 0)`, `f = (2, 1)` has a `ℤ₊`-basis: `e² = e`,
`ef = fe = 2e`, `f² = 2e + f`. -/
theorem isZPlusBasis_twisted : StructureConstants.twisted.basis.IsZPlusBasis :=
  StructureConstants.twisted.isZPlusBasis_basis_iff.2 (by decide)

/-- The ring `ℤ × ℤ` with the basis `e = (1, 0)`, `f = (2, 1)` is not a `ℤ₊`-ring: the identity
is `f - e`. -/
theorem not_exists_zPlusRing_twisted :
    ¬ ∃ R : ZPlusRing (Fin 2) StructureConstants.twisted.Carrier,
      R.basis = StructureConstants.twisted.basis := fun ⟨R, hR⟩ =>
  absurd (hR ▸ R.repr_one_nonneg 0) (by rw [StructureConstants.repr_one]; decide)

/-- In the ring `ℤ[x] / (x³ - 2x² - 1)` with the basis `1, X = x, Y = x² - x` (`X² = X + Y`,
`XY = YX = 1 + X + Y`, `Y² = 2X + Y`), `τ (bᵢ bⱼ)` is `1` when `i` is the image of `j` under
the exchange of `X` and `Y`, and `0` otherwise. -/
theorem tau_cubic (i j : Fin 3) :
    ZPlusRingB.tau StructureConstants.cubic.basis
      (StructureConstants.cubic.basis i * StructureConstants.cubic.basis j) =
        if i = Equiv.swap 1 2 j then 1 else 0 := by
  rw [StructureConstants.tau_basis_mul_basis]
  revert i j
  decide

/-- In the cubic ring the exchange of `X` and `Y` does not reverse products: it fixes
`X² = X + Y`, which is not `Y² = 2X + Y`. -/
theorem not_dualMap_mul_cubic (d : Fin 3 → Fin 3) (h1 : d 1 = 2) (h2 : d 2 = 1) :
    ¬ ∀ x y : StructureConstants.cubic.Carrier,
      StructureConstants.cubic.basis.constr ℤ (StructureConstants.cubic.basis ∘ d) (x * y) =
        StructureConstants.cubic.basis.constr ℤ (StructureConstants.cubic.basis ∘ d) y *
          StructureConstants.cubic.basis.constr ℤ (StructureConstants.cubic.basis ∘ d) x := by
  intro hanti
  have h := hanti (StructureConstants.cubic.basis 1) (StructureConstants.cubic.basis 1)
  rw [StructureConstants.cubic_X_mul_X, map_add, Basis.constr_basis, Basis.constr_basis,
    Function.comp_apply, Function.comp_apply, h1, h2, StructureConstants.cubic_Y_mul_Y] at h
  have h0 : StructureConstants.cubic.basis 1 = 0 := by
    have h' := sub_eq_zero.mpr h.symm
    have e : StructureConstants.cubic.basis 1 + StructureConstants.cubic.basis 1 +
        StructureConstants.cubic.basis 2 -
          (StructureConstants.cubic.basis 2 + StructureConstants.cubic.basis 1) =
        StructureConstants.cubic.basis 1 := by abel
    rwa [e] at h'
  exact StructureConstants.cubic.basis.ne_zero 1 h0

/-- The anti-involution law of a weak based ring is not redundant.  The cubic ring is a unital
`ℤ₊`-ring of finite rank in which `τ (bᵢ bⱼ) = δ_{i, j*}` for the exchange `*` of `X` and `Y`,
but it is not a weak based ring. -/
theorem not_exists_weakBasedRing_cubic :
    ¬ ∃ W : WeakBasedRing (Fin 3) StructureConstants.cubic.Carrier,
      W.basis = StructureConstants.cubic.basis := by
  rintro ⟨W, hW⟩
  have hd : ∀ i j, W.dual i = j ↔ i = Equiv.swap 1 2 j := fun i j => by
    rw [W.dual_eq_iff, tau_eq, hW, tau_cubic]
    split_ifs with h <;> simp [h]
  exact not_dualMap_mul_cubic W.dual ((hd 1 2).2 (by decide)) ((hd 2 1).2 (by decide))
    (hW ▸ W.dualMap_mul)

/-- The anti-involution law of a based ring is not redundant: the cubic ring is not a based
ring. -/
theorem not_exists_basedRing_cubic :
    ¬ ∃ R : BasedRing (Fin 3) StructureConstants.cubic.Carrier,
      R.basis = StructureConstants.cubic.basis := fun ⟨R, hR⟩ =>
  not_exists_weakBasedRing_cubic ⟨weakOfBased R, hR⟩

/-- The centre of the group ring of the symmetric group on three letters, with the basis of
class sums `1, c, t` (`c² = 2 + c`, `ct = tc = 2t`, `t² = 3 + 3c`), is a weak fusion ring with
the identity involution; the integers `dᵢ` are the sizes `1, 2, 3` of the conjugacy classes. -/
theorem exists_weakFusionRing_centerS3 :
    ∃ W : WeakFusionRing (Fin 3) StructureConstants.centerS3.Carrier,
      W.basis = StructureConstants.centerS3.basis ∧ W.dual = id ∧ W.d = ![1, 2, 3] := by
  have hmul : ∀ i j : Fin 3, StructureConstants.centerS3.basis i *
      StructureConstants.centerS3.basis j =
        StructureConstants.centerS3.basis j * StructureConstants.centerS3.basis i := by
    intro i j
    refine StructureConstants.centerS3.ext fun k => ?_
    rw [StructureConstants.basis_mul_basis, StructureConstants.basis_mul_basis]
    revert i j k
    decide
  have hid : StructureConstants.centerS3.basis.constr ℤ (StructureConstants.centerS3.basis ∘ id) =
      LinearMap.id := StructureConstants.centerS3.basis.ext fun i => by
    rw [Basis.constr_basis, Function.comp_apply, id, LinearMap.id_apply]
  refine ⟨⟨⟨⟨⟨StructureConstants.centerS3.basis,
    StructureConstants.centerS3.isZPlusBasis_basis_iff.2 (by decide),
    fun i => by rw [StructureConstants.repr_one]; revert i; decide⟩, id, fun _ => rfl,
    fun x y => ?_, ![1, 2, 3], by decide, fun i => ?_, fun i j h => ?_⟩, inferInstance⟩,
    ⟨0, StructureConstants.centerS3_basis_zero⟩⟩, rfl, rfl, rfl⟩
  · change StructureConstants.centerS3.basis.constr ℤ (StructureConstants.centerS3.basis ∘ id) _ =
      StructureConstants.centerS3.basis.constr ℤ (StructureConstants.centerS3.basis ∘ id) _ *
        StructureConstants.centerS3.basis.constr ℤ (StructureConstants.centerS3.basis ∘ id) _
    rw [hid]
    exact StructureConstants.centerS3.basis.map_mul_rev_of_basis LinearMap.id
      (fun i j => hmul i j) x y
  · refine (StructureConstants.tau_basis_mul_basis _ i (id i)).trans ?_
    revert i
    decide
  · refine (StructureConstants.tau_basis_mul_basis _ i j).trans ?_
    revert i j
    decide

/-- The centre of the group ring of the symmetric group on three letters is not a based ring:
`τ (c * c) = 2`. -/
theorem not_exists_basedRing_centerS3 :
    ¬ ∃ R : BasedRing (Fin 3) StructureConstants.centerS3.Carrier,
      R.basis = StructureConstants.centerS3.basis := by
  rintro ⟨R, hR⟩
  obtain ⟨W, hW, -, hd⟩ := exists_weakFusionRing_centerS3
  have h : (weakOfBased R).toZPlusRing = W.toZPlusRing := zPlusRing_ext (hR.trans hW.symm)
  have h2 : (1 : ℤ) = 2 := congrFun ((WeakBasedRing.dual_eq_and_d_eq _ _ h).2.trans hd) 1
  exact absurd h2 (by decide)

/-- The Ising ring, with basis `1, χ, V` and `χ² = 1`, `χV = Vχ = V`, `V² = 1 + χ`, is a
fusion ring. -/
theorem exists_fusionRing_ising :
    ∃ R : FusionRing (Fin 3) StructureConstants.ising.Carrier,
      R.basis = StructureConstants.ising.basis :=
  (exists_fusionRing_iff _).2 ⟨StructureConstants.ising.isBasedRing_basis id (by decide)
    (by decide) (by decide) (by decide) (by decide),
    ⟨0, StructureConstants.ising_basis_zero⟩, inferInstance⟩

/-- The ring of `2 × 2` integer matrices, a weak multifusion ring with all `dᵢ = 1`, is not a
weak fusion ring. -/
theorem not_exists_weakFusionRing_matrix_two :
    ¬ ∃ W : WeakFusionRing (Fin 2 × Fin 2) (Matrix (Fin 2) (Fin 2) ℤ),
      W.basis = Matrix.stdBasis ℤ (Fin 2) (Fin 2) := fun ⟨W, hW⟩ =>
  not_isUnital_matrix_two W.toZPlusRing hW W.isUnital

/-! ### First properties -/

section Properties

variable {ι A : Type*} [Ring A]

/-- In a unital `ZPlusRing` exactly one basis element occurs in the identity, the identity
itself. -/
theorem unitIndices_of_isUnital (R : ZPlusRing ι A) (h : R.IsUnital) :
    ∃ i, R.basis i = 1 ∧ R.unitIndices = {i} :=
  ZPlusRingSanity.unitIndices_of_isUnitalZPlusRing R.basis ((isUnital_iff R).1 h)

/-- In a unital `ZPlusRing` the map `τ` is the coefficient of the identity. -/
theorem tau_of_isUnital (R : ZPlusRing ι A) (h : R.IsUnital) :
    ∃ i, R.basis i = 1 ∧ ∀ x, R.tau x = R.basis.repr x i :=
  ZPlusRingSanity.tau_of_isUnitalZPlusRing R.basis ((isUnital_iff R).1 h)

/-- The value of `τ` on a basis element whose index occurs in the identity is `1`. -/
theorem tau_basis_of_mem (R : ZPlusRing ι A) {i : ι} (hi : i ∈ R.unitIndices) :
    R.tau (R.basis i) = 1 := by
  rw [ZPlusRing.tau, Basis.constr_basis, Set.indicator_of_mem hi, Pi.one_apply]

/-- The value of `τ` on a basis element whose index does not occur in the identity is `0`. -/
theorem tau_basis_of_notMem (R : ZPlusRing ι A) {i : ι} (hi : i ∉ R.unitIndices) :
    R.tau (R.basis i) = 0 := by
  rw [ZPlusRing.tau, Basis.constr_basis, Set.indicator_of_notMem hi]

/-- In a `ZPlusRing` the basis elements occurring in the identity are pairwise orthogonal
idempotents, so that `τ` takes the value `1` at each of them and at no other basis element. -/
theorem basis_mul_basis_of_mem_unitIndices (R : ZPlusRing ι A) {i j : ι}
    (hi : i ∈ R.unitIndices) (hj : j ∈ R.unitIndices) :
    R.basis i * R.basis i = R.basis i ∧ (i ≠ j → R.basis i * R.basis j = 0) :=
  ZPlusRingSanity.basis_mul_basis_of_mem_unitIndices R.basis
    ⟨R.isZPlusBasis, R.repr_one_nonneg⟩ hi hj

/-- In a based ring `τ (x * y) = τ (y * x)`. -/
theorem tau_mul_comm (R : BasedRing ι A) (x y : A) :
    R.toZPlusRing.tau (x * y) = R.toZPlusRing.tau (y * x) :=
  ZPlusRingSanity.tau_mul_comm_of_isBasedRing R.basis ((exists_basedRing_iff _).1 ⟨R, rfl⟩) x y

/-- The involution of a based ring is determined by its `ℤ₊`-ring. -/
theorem dual_unique (R R' : BasedRing ι A) (h : R.toZPlusRing = R'.toZPlusRing) :
    R.dual = R'.dual :=
  (WeakBasedRing.dual_eq_and_d_eq (weakOfBased R) (weakOfBased R') h).1

/-- A weak fusion ring is in particular a weak multifusion ring whose `ℤ₊`-ring is unital and
whose index set is finite. -/
theorem weakFusionRing_isUnital_and_finite (W : WeakFusionRing ι A) :
    W.toZPlusRing.IsUnital ∧ Finite ι :=
  ⟨W.isUnital, W.finite_index⟩

end Properties

/-! ### Bundled based rings

`BundledBasedRing` of `Canon.RingTheory.BundledBasedRing` makes the ring, its basis and its
involution the fields of one structure.  It carries the same data and laws as a `BasedRing`
structure on a ring: each gives the other, and the two passages are inverse to each other. -/

section Bundled

universe u

/-- A bundled based ring gives a `BasedRing` structure on its ring, with the same basis and the
same involution. -/
def basedRingOfBundled (R : BundledBasedRing.{u}) : BasedRing R.Index R.carrier where
  basis := R.basis
  isZPlusBasis := R.isBasedRing.1.1
  repr_one_nonneg := R.isBasedRing.1.2
  dual := R.star
  dual_involutive := R.star_involutive
  dualMap_mul := R.star_mul
  tau_mul_dual := fun i => by
    have h := R.tau_star_mul (R.star i)
    rwa [R.star_involutive i] at h
  tau_mul_of_ne := R.tau_mul_of_ne

/-- In a `BasedRing` structure `τ (b (j*) * b j) = 1`. -/
theorem tau_dual_mul {ι A : Type u} [Ring A] (R : BasedRing ι A) (j : ι) :
    ZPlusRingB.tau R.basis (R.basis (R.dual j) * R.basis j) = 1 := by
  have h := R.tau_mul_dual (R.dual j)
  rwa [R.dual_involutive j] at h

/-- A `BasedRing` structure on a ring gives a bundled based ring with that ring, the same basis
and the same involution. -/
def bundledOfBasedRing {ι A : Type u} [Ring A] (R : BasedRing ι A) : BundledBasedRing.{u} where
  carrier := A
  Index := ι
  basis := R.basis
  isBasedRing := ⟨⟨R.isZPlusBasis, R.repr_one_nonneg⟩, R.dual, R.dual_involutive, R.dualMap_mul,
    tau_dual_mul R, R.tau_mul_of_ne⟩
  star := R.dual
  star_involutive := R.dual_involutive
  star_mul := R.dualMap_mul
  tau_star_mul := tau_dual_mul R
  tau_mul_of_ne := R.tau_mul_of_ne

/-- Passing from a `BasedRing` structure to the bundled based ring and back gives the structure
again. -/
theorem basedRingOfBundled_bundledOfBasedRing {ι A : Type u} [Ring A] (R : BasedRing ι A) :
    basedRingOfBundled (bundledOfBasedRing R) = R :=
  rfl

/-- Passing from a bundled based ring to the `BasedRing` structure on its ring and back gives
the bundled based ring again. -/
theorem bundledOfBasedRing_basedRingOfBundled (R : BundledBasedRing.{u}) :
    bundledOfBasedRing (basedRingOfBundled R) = R :=
  rfl

/-- The involution of a bundled based ring is the one that its ring with its basis has as a
`BasedRing`: any `BasedRing` structure with the same basis has the same involution. -/
theorem dual_eq_star (R : BundledBasedRing.{u}) (B : BasedRing R.Index R.carrier)
    (h : B.basis = R.basis) : B.dual = R.star :=
  dual_unique B (basedRingOfBundled R) (zPlusRing_ext h)

end Bundled

end ZPlusRingBasicSanity

end
