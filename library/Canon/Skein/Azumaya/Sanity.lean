import Canon.Skein.Azumaya
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.Tactic.FinCases

open scoped TensorProduct Polynomial

namespace AzumayaSkeinSanity

open Canon.Skein

/-- Every element of a commutative ring is central. -/
theorem mem_center_of_comm {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a) (r : R) :
    r ∈ Subring.center R :=
  Subring.mem_center_iff.2 fun g => hc g r

/-- For a commutative ring, the inverse `r ↦ ⟨r, _⟩` of the inclusion of the centre. -/
def toCenter {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a) :
    R →+* Subring.center R where
  toFun r := ⟨r, mem_center_of_comm hc r⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A `k`-algebra whose structure map is bijective has PI degree one: `D ⊗ k̄ ≅ k̄ ≅ M₁(k̄)`. -/
theorem isPIDegree_one_of_bijective {k D : Type*} [Field k] [Ring D] [Algebra k D]
    (h : Function.Bijective (algebraMap k D)) : IsPIDegree k D 1 := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := k) (A := D) (B := AlgebraicClosure k)
  let e : k ≃ₐ[k] D := AlgEquiv.ofBijective (Algebra.ofId k D) h
  let f : D ⊗[k] AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k :=
    (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans
      (Algebra.TensorProduct.lid k (AlgebraicClosure k))
  have hbij : Function.Bijective
      (Algebra.ofId (AlgebraicClosure k) (Matrix (Fin 1) (Fin 1) (AlgebraicClosure k))) := by
    refine ⟨fun a b h => by simpa [Matrix.algebraMap_matrix_apply] using congrFun (congrFun h 0) 0,
      fun M => ⟨M 0 0, ?_⟩⟩
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.algebraMap_matrix_apply]
  refine ⟨one_pos, ⟨(AlgEquiv.ofRingEquiv (f := f.toRingEquiv) fun x => ?_).trans
    (AlgEquiv.ofBijective _ hbij)⟩⟩
  show f ((1 : D) ⊗ₜ x) = x
  simp [f]

/-- The tensor product `S⁻¹Z ⊗_Z R` is commutative when `R` is. -/
theorem tensor_mul_comm {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a)
    (S : Submonoid (Subring.center R)) (x y : Localization S ⊗[Subring.center R] R) :
    x * y = y * x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | tmul a' b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm a a', hc b b']
    | add y z hy hz => rw [mul_add, add_mul, hy, hz]
  | add x z hx hz => rw [add_mul, mul_add, hx, hz]

/-- In a nontrivial commutative ring, `0` is not a power of `1`. -/
theorem zero_not_mem_powers_one {Z : Type*} [CommRing Z] [Nontrivial Z] :
    (0 : Z) ∉ Submonoid.powers 1 := fun ⟨k, hk⟩ => by
  simp at hk

/-- In a prime ring, a nonzero central element is not nilpotent: if `cᵏ⁺¹ = 0` then
`cᵏ · r · c = cᵏ⁺¹ · r = 0` for every `r`, so `cᵏ = 0` or `c = 0`. -/
theorem zero_not_mem_powers_of_isPrimeRing {R : Type*} [Ring R] [hR : IsPrimeRing R]
    (c : Subring.center R) (hc : c ≠ 0) : (0 : Subring.center R) ∉ Submonoid.powers c := by
  rintro ⟨k, hk⟩
  induction k with
  | zero =>
    have h1 : (1 : Subring.center R) = 0 := (pow_zero c).symm.trans hk
    exact (one_ne_zero : (1 : R) ≠ 0) (congrArg Subtype.val h1)
  | succ k ih =>
    by_cases h0 : c ^ k = 0
    · exact ih h0
    · have hk' : c ^ (k + 1) = 0 := hk
      have key : ∀ r : R, ((c ^ k : Subring.center R) : R) * r * (c : R) = 0 := by
        intro r
        rw [mul_assoc, Subring.mem_center_iff.1 c.2 r, ← mul_assoc, ← Subring.coe_mul,
          ← pow_succ, hk', ZeroMemClass.coe_zero, zero_mul]
      rcases hR.eq_zero_or_eq_zero_of_mul_mem _ _ key with h | h
      · exact h0 (Subtype.ext h)
      · exact hc (Subtype.ext h)

/-- `IsAzumaya` moves along an isomorphism `φ : R ≃ S` of base rings compatible with the
structure maps. -/
theorem isAzumaya_of_ringEquiv_base {R S A : Type*} [CommRing R] [CommRing S] [Ring A]
    [Algebra R A] [Algebra S A] (φ : R ≃+* S)
    (hφ : ∀ r, algebraMap S A (φ r) = algebraMap R A r) [h : IsAzumaya R A] :
    IsAzumaya S A := by
  have hs : ∀ (r : R) (a : A), r • a = φ r • a := fun r a => by
    rw [Algebra.smul_def, Algebra.smul_def, hφ]
  let _ := RingHomInvPair.of_ringEquiv φ
  let _ := RingHomInvPair.of_ringEquiv_symm φ
  let e : A ≃ₛₗ[(φ : R →+* S)] A :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl, map_smul' := hs }
  have : Module.Projective S A := .of_equiv e
  have : FaithfulSMul S A := (faithfulSMul_iff_algebraMap_injective S A).2 fun x y hxy => by
    obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [hφ, hφ] at hxy
    rw [FaithfulSMul.algebraMap_injective R A hxy]
  have : Module.Finite S A := by
    obtain ⟨s, hsA⟩ := h.toFinite.fg_top
    refine ⟨⟨s, eq_top_iff.2 fun x => ?_⟩⟩
    rintro -
    have hx : x ∈ Submodule.span R (s : Set A) := hsA ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul r y _ hy => rw [hs]; exact Submodule.smul_mem _ _ hy
  have hs' : ∀ (r : R) (b : Aᵐᵒᵖ), r • b = φ r • b := fun r b =>
    MulOpposite.unop_injective (by rw [MulOpposite.unop_smul, MulOpposite.unop_smul, hs])
  have : SMulCommClass S R A := ⟨fun s r a => by rw [hs r a, hs r (s • a), smul_comm]⟩
  have : TensorProduct.CompatibleSMul S R A Aᵐᵒᵖ := ⟨fun r a b => by
    rw [hs, hs' r b]; exact TensorProduct.smul_tmul _ _ _⟩
  let q : A ⊗[R] Aᵐᵒᵖ →ₗ[S] A ⊗[S] Aᵐᵒᵖ := TensorProduct.mapOfCompatibleSMul S R S A Aᵐᵒᵖ
  have hq : Function.Surjective q := TensorProduct.mapOfCompatibleSMul_surjective S R S A Aᵐᵒᵖ
  have hcomm : ∀ (t : A ⊗[R] Aᵐᵒᵖ) (x : A),
      AlgHom.mulLeftRight S A (q t) x = AlgHom.mulLeftRight R A t x := by
    intro t x
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [q, AlgHom.mulLeftRight_apply]
    | add s t hs' ht' => simp only [map_add, LinearMap.add_apply, hs', ht']
  refine ⟨⟨fun x y hxy => ?_, fun f => ?_⟩⟩
  · obtain ⟨t, rfl⟩ := hq x
    obtain ⟨t', rfl⟩ := hq y
    have : AlgHom.mulLeftRight R A t = AlgHom.mulLeftRight R A t' :=
      LinearMap.ext fun c => by rw [← hcomm, ← hcomm, hxy]
    rw [h.bij.1 this]
  · let f' : Module.End R A :=
      { toFun := f, map_add' := f.map_add, map_smul' := fun r a => by
          rw [RingHom.id_apply, hs, hs]; exact f.map_smul _ _ }
    obtain ⟨t, ht⟩ := h.bij.2 f'
    exact ⟨q t, LinearMap.ext fun c => by rw [hcomm, ht]; rfl⟩

/-- `ℂ ≃ Z(Mₙ(ℂ))`, `c ↦ c • 1`: the centre of a matrix ring over a field is the scalars. -/
noncomputable def complexEquivCenterMatrix (n : ℕ) [NeZero n] :
    ℂ ≃+* Subring.center (Matrix (Fin n) (Fin n) ℂ) :=
  RingEquiv.ofBijective
    ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).codRestrict _ fun c =>
      Subring.mem_center_iff.2 fun g => (Algebra.commutes c g).symm)
    ⟨fun a b hab => by
      have := congrArg (fun M : Subring.center (Matrix (Fin n) (Fin n) ℂ) => M.1 0 0) hab
      simpa [Matrix.algebraMap_matrix_apply] using this,
     fun z => by
      have hz : (z : Matrix (Fin n) (Fin n) ℂ) ∈ Set.center (Matrix (Fin n) (Fin n) ℂ) :=
        Subring.mem_center_iff.1 z.2 |> fun h => Semigroup.mem_center_iff.2 fun g => (h g)
      rw [Matrix.center_eq_range] at hz
      obtain ⟨c, hc⟩ := hz
      exact ⟨c, Subtype.ext (by simpa [Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def] using hc)⟩⟩

/-- The only maximal ideal of `Z(Mₙ(ℂ)) ≅ ℂ` is `0`. -/
theorem eq_bot_of_isMaximal_center_matrix (n : ℕ) [NeZero n]
    (m : Ideal (Subring.center (Matrix (Fin n) (Fin n) ℂ))) (hm : m.IsMaximal) : m = ⊥ := by
  refine eq_bot_iff.2 fun z hz => ?_
  rw [Ideal.mem_bot]
  by_contra h0
  obtain ⟨c, rfl⟩ := (complexEquivCenterMatrix n).surjective z
  have hc : c ≠ 0 := fun hc => h0 (by rw [hc, map_zero])
  refine hm.ne_top ((Ideal.eq_top_iff_one m).2 ?_)
  have := m.mul_mem_left (complexEquivCenterMatrix n c⁻¹) hz
  rwa [← map_mul, inv_mul_cancel₀ hc, map_one] at this

/-- A `k`-algebra isomorphic to `Mₙ(k)`, `n ≥ 1`, has PI degree `n`:
`D ⊗ k̄ ≅ Mₙ(k) ⊗ k̄ ≅ Mₙ(k̄)` (Mathlib's `matrixEquivTensor`). -/
theorem isPIDegree_of_algEquiv {k D : Type*} [Field k] [Ring D] [Algebra k D] (n : ℕ)
    [NeZero n] (ψ : D ≃ₐ[k] Matrix (Fin n) (Fin n) k) : IsPIDegree k D n := by
  let _ := Algebra.TensorProduct.rightAlgebra (R := k) (A := D) (B := AlgebraicClosure k)
  let f : D ⊗[k] AlgebraicClosure k ≃ₐ[k] Matrix (Fin n) (Fin n) (AlgebraicClosure k) :=
    ((Algebra.TensorProduct.congr ψ AlgEquiv.refl).trans
      (Algebra.TensorProduct.comm k _ (AlgebraicClosure k))).trans
      (matrixEquivTensor (Fin n) k (AlgebraicClosure k)).symm
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne n),
    ⟨AlgEquiv.ofRingEquiv (f := f.toRingEquiv) fun x => ?_⟩⟩
  show f ((1 : D) ⊗ₜ x) = algebraMap (AlgebraicClosure k) _ x
  simp [f, Algebra.algebraMap_eq_smul_one]

/-- The ring of upper triangular `2 × 2` matrices over a commutative ring `K`. -/
def upperTriangular (K : Type*) [CommRing K] : Subring (Matrix (Fin 2) (Fin 2) K) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two] at ha hb ⊢
    simp [ha, hb]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at ha hb ⊢
    simp [ha, hb]
  zero_mem' := by simp
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Matrix.neg_apply] at ha ⊢
    simp [ha]

theorem mem_upperTriangular {K : Type*} [CommRing K] {M : Matrix (Fin 2) (Fin 2) K} :
    M ∈ upperTriangular K ↔ M 1 0 = 0 := Iff.rfl

/-- The matrix unit `e₁₁`. -/
def e11 (K : Type*) [CommRing K] : upperTriangular K :=
  ⟨!![1, 0; 0, 0], mem_upperTriangular.2 rfl⟩

/-- The matrix unit `e₁₂`. -/
def e12 (K : Type*) [CommRing K] : upperTriangular K :=
  ⟨!![0, 1; 0, 0], mem_upperTriangular.2 rfl⟩

/-- A central upper triangular matrix is scalar. -/
theorem center_entries {K : Type*} [CommRing K] {z : upperTriangular K}
    (hz : z ∈ Subring.center (upperTriangular K)) :
    z.1 0 1 = 0 ∧ z.1 0 0 = z.1 1 1 := by
  rw [Subring.mem_center_iff] at hz
  have h1 := congrArg (fun x : upperTriangular K => x.1 0 1) (hz (e11 K))
  have h2 := congrArg (fun x : upperTriangular K => x.1 0 1) (hz (e12 K))
  simp [e11, e12, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
  exact ⟨h1, h2.symm⟩

/-- The `Z`-linear map `x ↦ x₁₂ e₁₁`, which sends the two-sided ideal `K e₁₂` outside itself. -/
def offDiag (K : Type*) [CommRing K] :
    upperTriangular K →ₗ[Subring.center (upperTriangular K)] upperTriangular K where
  toFun x := ⟨!![x.1 0 1, 0; 0, 0], mem_upperTriangular.2 rfl⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_smul' z x := by
    obtain ⟨h01, -⟩ := center_entries z.2
    have h10 : (z : upperTriangular K).1 1 0 = 0 := (z : upperTriangular K).2
    have hs : ∀ y : upperTriangular K, z • y = (z : upperTriangular K) * y := fun _ => rfl
    simp only [hs, RingHom.id_apply]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10]

/-- An algebra map into `End_R(M)` is additive pointwise. -/
theorem algHom_end_add_apply {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] (f : A →ₐ[R] Module.End R M) (s t : A) (x : M) :
    f (s + t) x = f s x + f t x := by
  rw [map_add, LinearMap.add_apply]

/-- Every `Ψ(t)` sends the ideal `K e₁₂` into matrices with vanishing `(1,1)` entry. -/
theorem mulLeftRight_entry {K : Type*} [CommRing K]
    (t : upperTriangular K ⊗[Subring.center (upperTriangular K)] (upperTriangular K)ᵐᵒᵖ)
    (x : upperTriangular K) (h0 : x.1 0 0 = 0) (h1 : x.1 1 1 = 0) :
    (AlgHom.mulLeftRight (Subring.center (upperTriangular K)) (upperTriangular K) t x).1 0 0
      = 0 := by
  have hx : x.1 1 0 = 0 := x.2
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hb : b.unop.1 1 0 = 0 := b.unop.2
    simp [AlgHom.mulLeftRight_apply, Matrix.mul_apply, Fin.sum_univ_two, h0, h1, hx, hb]
  | add s t hs ht =>
    rw [algHom_end_add_apply]
    simp [hs, ht]

/-- The scalar matrices `k ↦ kI`, as a map into the centre of the upper triangular matrices. -/
def scalarCenter (K : Type*) [CommRing K] : K →+* Subring.center (upperTriangular K) :=
  ((Matrix.scalar (Fin 2)).codRestrict (upperTriangular K) fun k =>
      mem_upperTriangular.2 (by simp)).codRestrict _ fun k =>
    Subring.mem_center_iff.2 fun g => Subtype.ext (Matrix.scalar_commute k
      (fun r => Commute.all _ _) g.1).symm

/-- Every central upper triangular matrix is the scalar matrix of its `(1,1)` entry. -/
theorem eq_scalarCenter {K : Type*} [CommRing K] (z : Subring.center (upperTriangular K)) :
    z = scalarCenter K ((z : upperTriangular K).1 0 0) := by
  obtain ⟨h01, h00⟩ := center_entries z.2
  have h10 : (z : upperTriangular K).1 1 0 = 0 := (z : upperTriangular K).2
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scalarCenter, h01, h10, h00]

/-- A dual number with vanishing real part squares to zero. -/
theorem dualNumber_mul_self_eq_zero {d : DualNumber ℚ} (hd : d.fst = 0) : d * d = 0 := by
  ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hd]

/-- An integral domain is a prime ring. -/
theorem isPrimeRing_of_isDomain (R : Type*) [CommRing R] [IsDomain R] : IsPrimeRing R :=
  ⟨fun a b h => mul_eq_zero.1 (by simpa only [mul_one] using h 1)⟩

/-- The ideal `m₂ = 2ℤ` of the centre of `ℤ`. -/
def m2 : Ideal (Subring.center ℤ) := (Ideal.span {(2 : ℤ)}).comap (Subring.center ℤ).subtype

theorem toCenter_mem_m2 (r : ℤ) : toCenter mul_comm r ∈ m2 ↔ (2 : ℤ) ∣ r := by
  rw [m2, Ideal.mem_comap, Ideal.mem_span_singleton]
  rfl

/-- The characterisation `Ψ(α ⊗ β)(γ) = αγβ`, over the centre. Catches a map over the wrong base
ring. Catalogue: qt-con-multiplication-map-for-a-ring-and-its-opposite--skein-flat. -/
theorem azumayaMap_tmul_apply {R : Type*} [Ring R] (a b c : R) :
    azumayaMap R (a ⊗ₜ[Subring.center R] MulOpposite.op b) c = a * c * b := by
  simp [azumayaMap, AlgHom.mulLeftRight_apply]

/-- In `M₂(ℚ)`, `Ψ(e₁₂ ⊗ e₂₁)(1) = e₁₂ e₂₁ = e₁₁` (the reversed order `βγα` would give
`e₂₂`). Catalogue: qt-con-multiplication-map-for-a-ring-and-its-opposite--skein-flat. -/
theorem azumayaMap_matrix_units :
    azumayaMap (Matrix (Fin 2) (Fin 2) ℚ)
      (!![0, 1; 0, 0] ⊗ₜ[Subring.center (Matrix (Fin 2) (Fin 2) ℚ)] MulOpposite.op !![0, 0; 1, 0])
      1 = !![1, 0; 0, 0] := by
  rw [azumayaMap_tmul_apply, mul_one, Matrix.mul_fin_two]
  norm_num

/-- Agreement with Mathlib's `AlgHom.mulLeftRight` over the centre `Z(R)`.
Catalogue: qt-con-multiplication-map-for-a-ring-and-its-opposite--skein-flat. -/
theorem azumayaMap_eq_mulLeftRight (R : Type*) [Ring R] :
    azumayaMap R = AlgHom.mulLeftRight (Subring.center R) R := rfl

/-- Agreement with Mathlib's `IsAzumaya` over the centre (projective, finite, faithful, `Ψ`
bijective). Catalogue: qt-def-azumaya-algebra--skein-flat. -/
theorem isAzumayaAlgebra_iff (R : Type*) [Ring R] :
    IsAzumayaAlgebra R ↔ IsAzumaya (Subring.center R) R := Iff.rfl

/-- Degenerate case: a commutative ring is Azumaya over its centre (itself). Catches Azumaya over
`ℤ` instead of the centre (`ℚ` is not finite over `ℤ`).
Catalogue: qt-def-azumaya-algebra--skein-flat. -/
theorem isAzumayaAlgebra_of_comm {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a) :
    IsAzumayaAlgebra R := by
  have hmem := mem_center_of_comm hc
  let e : Subring.center R ≃ₗ[Subring.center R] R :=
    { toFun := Subtype.val, invFun := fun r => ⟨r, hmem r⟩,
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have : Module.Projective (Subring.center R) R := .of_equiv e
  have : Module.Finite (Subring.center R) R := .equiv e
  have : FaithfulSMul (Subring.center R) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have key : ∀ (a : R) (b : Rᵐᵒᵖ),
      a ⊗ₜ[Subring.center R] b = (a * b.unop) ⊗ₜ[Subring.center R] (1 : Rᵐᵒᵖ) := by
    intro a b
    have hb : b = (⟨b.unop, hmem _⟩ : Subring.center R) • (1 : Rᵐᵒᵖ) := by
      apply MulOpposite.unop_injective
      change b.unop = b.unop * 1
      rw [mul_one]
    calc a ⊗ₜ[Subring.center R] b
        = a ⊗ₜ[Subring.center R] ((⟨b.unop, hmem _⟩ : Subring.center R) • (1 : Rᵐᵒᵖ)) := by
          rw [← hb]
      _ = (b.unop * a) ⊗ₜ[Subring.center R] (1 : Rᵐᵒᵖ) := (TensorProduct.smul_tmul _ _ _).symm
      _ = (a * b.unop) ⊗ₜ[Subring.center R] (1 : Rᵐᵒᵖ) := by rw [hc]
  have hleft : ∀ t : R ⊗[Subring.center R] Rᵐᵒᵖ,
      (AlgHom.mulLeftRight (Subring.center R) R t 1) ⊗ₜ[Subring.center R] (1 : Rᵐᵒᵖ) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rw [AlgHom.mulLeftRight_apply, mul_one, key a b]
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hx, hy]
  show IsAzumaya (Subring.center R) R
  refine { bij := ⟨fun s t hst => ?_, fun f => ?_⟩ }
  · rw [← hleft s, ← hleft t, hst]
  · refine ⟨f 1 ⊗ₜ[Subring.center R] (1 : Rᵐᵒᵖ), LinearMap.ext fun x => ?_⟩
    have hx : f x = x * f 1 := by
      have h := f.map_smul (⟨x, hmem x⟩ : Subring.center R) 1
      rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
      exact h
    rw [AlgHom.mulLeftRight_apply, hx, MulOpposite.unop_one, mul_one, hc]

/-- Being Azumaya over the centre is invariant under ring isomorphisms (the centres correspond).
Catches a definition `IsAzumaya ℤ`, which is invariant too, but for which `isAzumayaAlgebra_of_comm` fails.
Catalogue: qt-def-azumaya-algebra--skein-flat. -/
theorem isAzumayaAlgebra_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    (h : IsAzumayaAlgebra A) : IsAzumayaAlgebra B := by
  have h' : IsAzumaya (Subring.center A) A := h
  let eC : Subring.center A ≃+* Subring.center B := Subring.centerCongr e
  let _ : Algebra (Subring.center A) B :=
    ((algebraMap (Subring.center B) B).comp (eC : Subring.center A →+* Subring.center B)).toAlgebra'
      fun c x => (Subring.mem_center_iff.1 (eC c).2 x).symm
  let eA : A ≃ₐ[Subring.center A] B := { e with commutes' := fun _ => rfl }
  have : IsAzumaya (Subring.center A) B := IsAzumaya.of_AlgEquiv _ _ _ eA
  exact isAzumaya_of_ringEquiv_base eC fun _ => rfl

/-- Over any nontrivial commutative ring `K`, the upper triangular `2 × 2` matrices are not
Azumaya: `Ψ` misses the `Z(R)`-linear map `x ↦ x₁₂ e₁₁`, since every `Ψ(t)` preserves the ideal
`K e₁₂`. Catalogue: qt-def-azumaya-algebra--skein-flat. -/
theorem not_isAzumayaAlgebra_upperTriangular_of_nontrivial (K : Type*) [CommRing K]
    [Nontrivial K] : ¬ IsAzumayaAlgebra (upperTriangular K) := by
  intro h
  have h' : IsAzumaya (Subring.center (upperTriangular K)) (upperTriangular K) := h
  obtain ⟨t, ht⟩ := h'.bij.2 (offDiag K)
  have h1 := mulLeftRight_entry t (e12 K) rfl rfl
  rw [ht] at h1
  have h2 : (offDiag K (e12 K)).1 0 0 = 1 := rfl
  rw [h2] at h1
  exact one_ne_zero h1

/-- Non-instance: the upper triangular `2 × 2` rational matrices are f.g. free over their centre
`ℚ` but not Azumaya — `Ψ` misses the `Z(R)`-linear map `x ↦ x₁₂ e₁₁`, since every `Ψ(t)`
preserves the ideal `ℚ e₁₂`. Catches a definition that drops the bijectivity of `Ψ`.
Catalogue: qt-def-azumaya-algebra--skein-flat. -/
theorem not_isAzumayaAlgebra_upperTriangular : ¬ IsAzumayaAlgebra (upperTriangular ℚ) :=
  not_isAzumayaAlgebra_upperTriangular_of_nontrivial ℚ

/-- At `n = 1`: `M₁(ℂ)` is Azumaya. Catalogue: qt-def-azumaya-algebra-2--skein-flat. -/
theorem isAzumayaAlgebra_matrix_fin_one : IsAzumayaAlgebra (Matrix (Fin 1) (Fin 1) ℂ) :=
  isAzumayaAlgebra_of_comm fun a b => by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]

/-- In the affine reading of the sheaf description: `Mₙ(ℂ)` is Azumaya over its centre for
every `n ≥ 1`, noncommutative for `n ≥ 2`. From Mathlib's `IsAzumaya.matrix` over `ℂ`, moved to
the centre along `ℂ ≃ Z(Mₙ(ℂ))`. Catches a definition demanding finiteness over `ℤ` (`Mₙ(ℂ)` is not finite over `ℤ`).
Catalogue: qt-def-azumaya-algebra-2--skein-flat. -/
theorem isAzumayaAlgebra_matrix (n : ℕ) [NeZero n] :
    IsAzumayaAlgebra (Matrix (Fin n) (Fin n) ℂ) :=
  have : IsAzumaya ℂ (Matrix (Fin n) (Fin n) ℂ) := IsAzumaya.matrix ℂ (Fin n)
  isAzumaya_of_ringEquiv_base (complexEquivCenterMatrix n) fun _ => rfl

/-- Agreement with Mathlib's `TwoSidedIdeal.map`: `mR` is the pushout of `m` along `Z(R) ↪ R`.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem centralIdealExtension_eq_map {R : Type*} [Ring R] (m : Ideal (Subring.center R)) :
    centralIdealExtension m =
      (TwoSidedIdeal.map (algebraMap (Subring.center R) R) m.toTwoSided).asIdeal := rfl

/-- For a commutative ring, `mR = m`: `r ∈ mR ↔ r ∈ m`. Catches an `mR` that ignores `m`.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem mem_centralIdealExtension_of_comm {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a)
    (m : Ideal (Subring.center R)) (r : R) :
    r ∈ centralIdealExtension m ↔ toCenter hc r ∈ m := by
  constructor
  · intro hr
    let φ : R →+* Subring.center R ⧸ m := (Ideal.Quotient.mk m).comp (toCenter hc)
    have hle : TwoSidedIdeal.map (algebraMap (Subring.center R) R) m.toTwoSided ≤
        TwoSidedIdeal.ker φ := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_toTwoSided.1 hz)
    exact Ideal.Quotient.eq_zero_iff_mem.1
      ((TwoSidedIdeal.mem_ker φ).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hr)))
  · intro hr
    exact TwoSidedIdeal.mem_asIdeal.2
      (TwoSidedIdeal.subset_span ⟨toCenter hc r, Ideal.mem_toTwoSided.2 hr, rfl⟩)

/-- In `ℤ`, with `m₂ = 2ℤ`, `2 ∈ m₂ℤ` and `3 ∉ m₂ℤ` (neither `⊥` nor `⊤`). `2 ∈ m₂ℤ` is
shown directly as the image of `2 ∈ m₂`, so the proof itself needs `mR` to be built from `m`.
Catches a definition in which `mR` is not built from `m`. Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem centralIdealExtension_int :
    (2 : ℤ) ∈ centralIdealExtension m2 ∧ (3 : ℤ) ∉ centralIdealExtension m2 :=
  ⟨TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span
      ⟨toCenter mul_comm 2, Ideal.mem_toTwoSided.2 ((toCenter_mem_m2 2).2 ⟨1, rfl⟩), rfl⟩),
    by rw [mem_centralIdealExtension_of_comm mul_comm, toCenter_mem_m2]; decide⟩

/-- For the zero ideal of the centre, `0R = 0`. Catches an `mR` that ignores `m`.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem centralIdealExtension_bot (R : Type*) [Ring R] :
    centralIdealExtension (⊥ : Ideal (Subring.center R)) = ⊥ := by
  refine eq_bot_iff.2 fun r hr => ?_
  have h := (TwoSidedIdeal.span_le (I := ⊥)).2 ?_ (TwoSidedIdeal.mem_asIdeal.1 hr)
  · exact Ideal.mem_bot.2 ((TwoSidedIdeal.mem_bot _).1 h)
  · rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_toTwoSided, Ideal.mem_bot] at hz
    rw [hz, map_zero]
    exact zero_mem _

/-- Agreement with Mathlib's `Ideal.Quotient.algebraQuotientOfLEComap`.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem centralQuotientAlgebra_eq {R : Type*} [Ring R] (m : Ideal (Subring.center R))
    (h : m ≤ (centralIdealExtension m).comap (algebraMap (Subring.center R) R)) :
    centralQuotientAlgebra m = Ideal.Quotient.algebraQuotientOfLEComap h := rfl

/-- Characterisation: the structure map of `R/mR` over `Z(R)/m` is induced by `Z(R) ↪ R`.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem algebraMap_centralQuotient_mk {R : Type*} [Ring R] (m : Ideal (Subring.center R))
    (z : Subring.center R) :
    letI := centralQuotientAlgebra m
    algebraMap (Subring.center R ⧸ m) (R ⧸ centralIdealExtension m) (Ideal.Quotient.mk m z) =
      Ideal.Quotient.mk _ (z : R) := rfl

/-- In `ℤ/m₂ℤ` over `Z(ℤ)/m₂`, the class of `3` maps to the class of `3`, which is not `0`.
Catches a definition for which `R/mR = 0`. Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem algebraMap_centralQuotient_int :
    letI := centralQuotientAlgebra m2
    algebraMap (Subring.center ℤ ⧸ m2) (ℤ ⧸ centralIdealExtension m2)
      (Ideal.Quotient.mk m2 (toCenter mul_comm 3)) ≠ 0 := by
  intro h
  exact centralIdealExtension_int.2 ((Ideal.Quotient.eq_zero_iff_mem (a := (3 : ℤ))).1 h)

/-- For a commutative ring and a maximal `m`, the structure map `Z(R)/m → R/mR` is bijective.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem fibre_bijective_of_comm {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a)
    (m : Ideal (Subring.center R)) (hm : m.IsMaximal) :
    letI := hm
    letI := centralQuotientAlgebra m
    letI := Ideal.Quotient.field m
    Function.Bijective (algebraMap (Subring.center R ⧸ m) (R ⧸ centralIdealExtension m)) := by
  let _ := centralQuotientAlgebra m
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hz := (Ideal.Quotient.eq_zero_iff_mem (a := (z : R))).1 ha
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem_centralIdealExtension_of_comm hc m _).1 hz)
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk m (toCenter hc r), rfl⟩

/-- A commutative ring is Azumaya of rank `1²`: every fibre `R/mR` is the field `Z(R)/m`. Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem isAzumayaOfRankN2_one_of_comm {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a) :
    IsAzumayaOfRankN2 R 1 :=
  ⟨isAzumayaAlgebra_of_comm hc, fun m hm => by
    let _ := hm
    let _ := centralQuotientAlgebra m
    let _ := Ideal.Quotient.field m
    exact isPIDegree_one_of_bijective (fibre_bijective_of_comm hc m hm)⟩

/-- `ℚ` is Azumaya of rank `1²`. Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem isAzumayaOfRankN2_rat_one : IsAzumayaOfRankN2 ℚ 1 :=
  isAzumayaOfRankN2_one_of_comm mul_comm

/-- Non-instance: `ℚ` is not Azumaya of rank `0²` (its fibre `ℚ` has positive PI degree). Catches
a definition that drops the fibre condition. Catalogue:
qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem not_isAzumayaOfRankN2_rat_zero : ¬ IsAzumayaOfRankN2 ℚ 0 := by
  rintro ⟨-, h⟩
  have : Nontrivial (Subring.center ℚ) :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (congrArg Subtype.val h01)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Subring.center ℚ)
  obtain ⟨h0, -⟩ := h m hm
  exact lt_irrefl 0 h0

/-- Degenerate case: the zero ring, whose centre has no maximal ideal, is Azumaya of rank `n²` for
every `n`. Catches a fibre condition asked at SOME maximal ideal instead of every one.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem isAzumayaOfRankN2_punit (n : ℕ) : IsAzumayaOfRankN2 PUnit.{1} n := by
  refine ⟨isAzumayaAlgebra_of_comm fun _ _ => rfl, fun m hm => ?_⟩
  exact absurd ((Ideal.eq_top_iff_one m).2 (by
    rw [show (1 : Subring.center PUnit.{1}) = 0 from Subtype.ext rfl]; exact m.zero_mem))
    hm.ne_top

/-- At a rank parameter `n ≥ 2`: `M₂(ℂ)` is Azumaya of rank `2²`. Its centre is `ℂ`, whose
only maximal ideal is `0`, so the one fibre is `M₂(ℂ)` itself, of PI degree `2`. Catches PI degree
confused with the rank, `IsPIDegree … (n ^ 2)`, which `0² = 0` and `1² = 1` cannot see.
Catalogue: qt-def-azumaya-algebra-of-rank-n--skein-flat. -/
theorem isAzumayaOfRankN2_matrix_fin_two : IsAzumayaOfRankN2 (Matrix (Fin 2) (Fin 2) ℂ) 2 := by
  refine ⟨isAzumayaAlgebra_matrix 2, fun m hm => ?_⟩
  let _ := hm
  let _ := centralQuotientAlgebra m
  let _ := Ideal.Quotient.field m
  have hm0 := eq_bot_of_isMaximal_center_matrix 2 m hm
  let e := complexEquivCenterMatrix 2
  let kC : Subring.center (Matrix (Fin 2) (Fin 2) ℂ) ⧸ m ≃+* ℂ :=
    ((Ideal.quotEquivOfEq hm0).trans (RingEquiv.quotientBot _)).trans e.symm
  let qR : Matrix (Fin 2) (Fin 2) ℂ ⧸ centralIdealExtension m ≃+* Matrix (Fin 2) (Fin 2) ℂ :=
    (Ideal.quotEquivOfEq (by rw [hm0, centralIdealExtension_bot])).trans
      (RingEquiv.quotientBot _)
  refine isPIDegree_of_algEquiv 2
    (AlgEquiv.ofRingEquiv (f := qR.trans kC.symm.mapMatrix) fun x => ?_)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, rfl⟩ := e.surjective z
  have he : (e c : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal fun _ => c := by
    change algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c = _
    rw [Matrix.algebraMap_eq_diagonal]
    rfl
  rw [algebraMap_centralQuotient_mk, RingEquiv.trans_apply, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk, RingEquiv.quotientBot_mk, he, RingEquiv.mapMatrix_apply,
    Matrix.diagonal_map (map_zero _), Matrix.algebraMap_eq_diagonal]
  congr 1

/-- A nonzero commutative ring is almost Azumaya, with `c = 1` and `n = 1`. Catches a PI degree
forced above one. Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
theorem isAlmostAzumaya_of_comm {R : Type*} [Ring R] [Nontrivial R]
    (hc : ∀ a b : R, a * b = b * a) : IsAlmostAzumaya R :=
  have : Nontrivial (Subring.center R) :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (congrArg Subtype.val h01)⟩⟩
  ⟨1, zero_not_mem_powers_one, 1, one_pos,
    isAzumayaOfRankN2_one_of_comm (tensor_mul_comm hc _)⟩

/-- `ℚ` is almost Azumaya (and affine, prime and finite over its centre, as
Karuo–Korinman's definition asks).
Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
theorem isAlmostAzumaya_rat : IsAlmostAzumaya ℚ := isAlmostAzumaya_of_comm mul_comm

/-- Non-instance: the zero ring is not almost Azumaya (its only central element `c = 0` is
nilpotent: `c⁰ = 1 = 0`; it is not prime either). Catches a definition that drops the clause
`0 ∉ {cᵏ}`, under which `R_0 = 0` is Azumaya of rank `1²`.
Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
theorem not_isAlmostAzumaya_punit : ¬ IsAlmostAzumaya PUnit.{1} := by
  rintro ⟨c, hc, -⟩
  exact hc ⟨0, Subtype.ext (Subsingleton.elim _ _)⟩

/-- When `0` is a power of `c`, the localisation `R_c` is the zero ring, which is Azumaya of
rank `n²` for every `n`. This is why the clause `0 ∉ {cᵏ}` is needed.
Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
theorem isAzumayaOfRankN2_centralLocalizationPowers_of_mem_powers {R : Type*} [Ring R]
    (c : Subring.center R) (h0 : (0 : Subring.center R) ∈ Submonoid.powers c) (n : ℕ) :
    IsAzumayaOfRankN2 (centralLocalizationPowers c) n := by
  have hsub : Subsingleton (Localization (Submonoid.powers c)) :=
    IsLocalization.uniqueOfZeroMem (M := Submonoid.powers c) h0 |>.instSubsingleton
  have hT : Subsingleton (centralLocalizationPowers c) := by
    constructor
    intro x y
    have h1 : (1 : centralLocalizationPowers c) = 0 := by
      show (1 : Localization (Submonoid.powers c)) ⊗ₜ[Subring.center R] (1 : R) = 0
      rw [Subsingleton.elim (1 : Localization (Submonoid.powers c)) 0, TensorProduct.zero_tmul]
    rw [← one_mul x, ← one_mul y, h1, zero_mul, zero_mul]
  refine ⟨isAzumayaAlgebra_of_comm fun a b => Subsingleton.elim _ _, fun m hm => ?_⟩
  exact absurd ((Ideal.eq_top_iff_one m).2 (by
    rw [show (1 : Subring.center (centralLocalizationPowers c)) = 0 from
      Subtype.ext (Subsingleton.elim _ _)]; exact m.zero_mem)) hm.ne_top

/-- The upper triangular matrices over `ℚ[ε]` have the nonzero central element `εI`, whose
localisation is Azumaya of rank `1²` because `(εI)² = 0`: exactly the witness that a clause
`c ≠ 0` in place of `0 ∉ {cᵏ}` would accept.
Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
theorem exists_ne_zero_isAzumayaOfRankN2_upperTriangular_dualNumber :
    ∃ c : Subring.center (upperTriangular (DualNumber ℚ)),
      c ≠ 0 ∧ IsAzumayaOfRankN2 (centralLocalizationPowers c) 1 := by
  refine ⟨scalarCenter _ DualNumber.eps, fun h => ?_,
    isAzumayaOfRankN2_centralLocalizationPowers_of_mem_powers _
      (Submonoid.mem_powers_iff _ _ |>.2 ⟨2, ?_⟩) 1⟩
  · have := congrArg (fun z : Subring.center (upperTriangular (DualNumber ℚ)) =>
      TrivSqZeroExt.snd ((z : upperTriangular (DualNumber ℚ)).1 0 0)) h
    simp [scalarCenter] at this
  · rw [← map_pow, pow_two, DualNumber.eps_mul_eps, map_zero]

/-- Non-instance: the upper triangular `2 × 2` matrices over the dual numbers `ℚ[ε]` are not
almost Azumaya, although `εI` is a nonzero nilpotent central element. Every central element is
`dI`; if `d` is not nilpotent it is a unit, so `R_c ≅ R`, which is not Azumaya. Catches the
clause `c ≠ 0` in place of `0 ∉ {cᵏ}`.
Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
theorem not_isAlmostAzumaya_upperTriangular_dualNumber :
    ¬ IsAlmostAzumaya (upperTriangular (DualNumber ℚ)) := by
  rintro ⟨c, hc, n, -, h⟩
  have hcd := eq_scalarCenter c
  have hu : IsUnit ((c : upperTriangular (DualNumber ℚ)).1 0 0) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
    intro h0
    refine hc (Submonoid.mem_powers_iff _ _ |>.2 ⟨2, ?_⟩)
    rw [hcd, ← map_pow, pow_two, dualNumber_mul_self_eq_zero h0, map_zero]
  have hcu : IsUnit c := hcd ▸ hu.map (scalarCenter _)
  have H : Submonoid.powers c ≤ IsUnit.submonoid _ := Submonoid.powers_le.2 hcu
  let e : centralLocalizationPowers c ≃+* upperTriangular (DualNumber ℚ) :=
    ((Algebra.TensorProduct.congr
      (IsLocalization.atUnits (Subring.center (upperTriangular (DualNumber ℚ)))
        (Submonoid.powers c) (S := Localization (Submonoid.powers c)) H).symm
      AlgEquiv.refl).trans (Algebra.TensorProduct.lid _ _)).toRingEquiv
  exact not_isAzumayaAlgebra_upperTriangular_of_nontrivial _ (isAzumayaAlgebra_of_ringEquiv e h.1)

/-- For a prime ring `R` (the case of FKL's Theorem 2.6), `R` is almost Azumaya if and only if
there is a nonzero `c ∈ Z(R)` and an integer `n > 0` with `R_c` Azumaya of rank `n²`: the clause
`0 ∉ {cᵏ}` then says no more than the printed `c ∈ Z(R) \ {0}`, since the centre of a prime
ring has no nonzero nilpotents (`zero_not_mem_powers_of_isPrimeRing`).
Catalogue: qt-def-almost-azumaya-algebra--skein-flat. -/
theorem isAlmostAzumaya_iff_of_isPrimeRing (R : Type*) [Ring R] [IsPrimeRing R] :
    IsAlmostAzumaya R ↔ ∃ c : Subring.center R, c ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧
      IsAzumayaOfRankN2 (centralLocalizationPowers c) n := by
  constructor
  · rintro ⟨c, hc, n, hn, h⟩
    exact ⟨c, fun h0 => hc ⟨1, (pow_one c).trans h0⟩, n, hn, h⟩
  · rintro ⟨c, hc, n, hn, h⟩
    exact ⟨c, AzumayaSkeinSanity.zero_not_mem_powers_of_isPrimeRing c hc, n, hn, h⟩

/-- A commutative domain of finite type over a field `k` is affine, prime and finite over its
centre (itself). Catches a predicate asking `A` finite over `k` through its instances.
Catalogue: qt-def-azumaya-algebra-3--skein-flat. -/
theorem isAffinePrimeFiniteOverCenter_of_comm (k A : Type*) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] : IsAffinePrimeFiniteOverCenter k A :=
  ⟨inferInstance, isPrimeRing_of_isDomain A,
    (isAzumayaAlgebra_of_comm (R := A) mul_comm : IsAzumaya (Subring.center A) A).toFinite⟩

/-- Instance: `ℚ` is affine, prime and finite over its centre.
Catalogue: qt-def-azumaya-algebra-3--skein-flat. -/
theorem isAffinePrimeFiniteOverCenter_rat : IsAffinePrimeFiniteOverCenter ℚ ℚ :=
  isAffinePrimeFiniteOverCenter_of_comm ℚ ℚ

/-- Agreement with Mathlib's `Algebra.FiniteType` on `ℚ[X]`, where the prime and finite-over-the-
centre conditions hold: the predicate is then exactly finite type over `ℚ`. `ℚ[X]` is infinite
dimensional over `ℚ`, so this catches finiteness asked over `k` instead of the centre.
Catalogue: qt-def-azumaya-algebra-3--skein-flat. -/
theorem isAffinePrimeFiniteOverCenter_polynomial_iff :
    IsAffinePrimeFiniteOverCenter ℚ ℚ[X] ↔ Algebra.FiniteType ℚ ℚ[X] :=
  ⟨And.left, fun h => ⟨h, isPrimeRing_of_isDomain ℚ[X],
    (isAzumayaAlgebra_of_comm (R := ℚ[X]) mul_comm :
      IsAzumaya (Subring.center ℚ[X]) ℚ[X]).toFinite⟩⟩

/-- Non-instance: `ℚ × ℚ` is affine and finite over its centre (itself) but not prime, since
`(1,0) · r · (0,1) = 0` for every `r`. It is almost Azumaya in FKL's sense
(`isAlmostAzumaya_of_comm`), so this separates the two notions. Catches a predicate without the
prime condition. Catalogue: qt-def-azumaya-algebra-3--skein-flat. -/
theorem not_isAffinePrimeFiniteOverCenter_prod : ¬ IsAffinePrimeFiniteOverCenter ℚ (ℚ × ℚ) := by
  rintro ⟨-, hp, -⟩
  have := hp.eq_zero_or_eq_zero_of_mul_mem (1, 0) (0, 1) (fun r => by
    ext
    · simp only [Prod.fst_mul, one_mul, mul_zero, Prod.fst_zero]
    · simp only [Prod.snd_mul, zero_mul, mul_one, Prod.snd_zero])
  simp only [Prod.mk_eq_zero, one_ne_zero, and_true, and_false, or_self] at this

/-- Degenerate non-instance: the zero ring, which meets the three conditions of Karuo–Korinman's
definition as literally worded, is excluded because a prime ring is nontrivial.
Catalogue: qt-def-azumaya-algebra-3--skein-flat. -/
theorem not_isAffinePrimeFiniteOverCenter_punit : ¬ IsAffinePrimeFiniteOverCenter ℚ PUnit :=
  fun ⟨_, hp, _⟩ => not_nontrivial PUnit hp.toNontrivial

end AzumayaSkeinSanity
