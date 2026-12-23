/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean
  Copyright (c) 2021 Eric Wieser. Authors: Eric Wieser
-/
import Canon.RingTheory.Bialgebra.FilteredGraded
import Canon.RingTheory.Bialgebra.FilteredGraded.Sanity
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.GradedAlgebra.Basic

open TensorProduct

namespace QT.Witnesses.RingTheory.Bialgebra.FilteredGraded

section Antidiagonal

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem tmul_mem_tensorAntidiagonal {𝒜 : ℕ → Submodule K A} {p q n : ℕ} (h : p + q = n)
    {a b : A} (ha : a ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
    a ⊗ₜ[K] b ∈ Submodule.tensorAntidiagonal 𝒜 n :=
  Submodule.mem_iSup_of_mem ((p, q) : ℕ × ℕ)
    (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ _ ha hb))

/-- The pure tensors spanning `∑_{p+q=n} 𝒜 p ⊗ 𝒜 q`. -/
def antidiagonalTensors (𝒜 : ℕ → Submodule K A) (n : ℕ) : Set (A ⊗[K] A) :=
  {x | ∃ p q a b, p + q = n ∧ a ∈ 𝒜 p ∧ b ∈ 𝒜 q ∧ x = a ⊗ₜ[K] b}

theorem tensorAntidiagonal_eq_span (𝒜 : ℕ → Submodule K A) (n : ℕ) :
    Submodule.tensorAntidiagonal 𝒜 n = Submodule.span K (antidiagonalTensors 𝒜 n) := by
  apply le_antisymm
  · refine iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun a ha b hb => ?_
    exact Submodule.subset_span ⟨pq.1, pq.2, a, b, hpq, ha, hb, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, q, a, b, h, ha, hb, rfl⟩
    exact tmul_mem_tensorAntidiagonal h ha hb

/-- For a multiplicative family, `∑_{p+q=m} ⊗ · ∑_{p+q=k} ⊗ ⊆ ∑_{p+q=m+k} ⊗`. -/
theorem tensorAntidiagonal_mul_le {𝒜 : ℕ → Submodule K A}
    (h𝒜 : ∀ p q, 𝒜 p * 𝒜 q ≤ 𝒜 (p + q)) (m k : ℕ) :
    Submodule.tensorAntidiagonal 𝒜 m * Submodule.tensorAntidiagonal 𝒜 k ≤
      Submodule.tensorAntidiagonal 𝒜 (m + k) := by
  rw [tensorAntidiagonal_eq_span, tensorAntidiagonal_eq_span, Submodule.span_mul_span,
    Submodule.span_le]
  rintro _ ⟨_, ⟨p, q, a, b, h, ha, hb, rfl⟩, _, ⟨r, s, c, d, h', hc, hd, rfl⟩, rfl⟩
  dsimp only
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact tmul_mem_tensorAntidiagonal (by omega : (p + r) + (q + s) = m + k)
    (h𝒜 p r (Submodule.mul_mem_mul ha hc)) (h𝒜 q s (Submodule.mul_mem_mul hb hd))

end Antidiagonal

section Augmentation

variable (K A : Type*) [Field K] [CommRing A] [Bialgebra K A]

/-- The augmentation ideal `ker ε` of a commutative bialgebra. -/
noncomputable abbrev augmentationIdeal : Ideal A :=
  RingHom.ker (Bialgebra.counitAlgHom K A)

/-- The augmentation-ideal filtration `Aₙ = (ker ε)ⁿ`. -/
noncomputable abbrev augmentationFiltration : DecreasingFiltration K A :=
  FilteredGradedSanity.adicFiltration (augmentationIdeal K A)

variable {K A}

theorem mem_augmentationFiltration {n : ℕ} {a : A} :
    a ∈ augmentationFiltration K A n ↔ a ∈ augmentationIdeal K A ^ n := Iff.rfl

theorem isAlgebraFiltration_augmentationFiltration :
    (augmentationFiltration K A).IsAlgebraFiltration :=
  FilteredGradedSanity.isAlgebraFiltration_adicFiltration _

theorem comul_mem_one_of_counit_eq_zero {b : A} (hb : Coalgebra.counit (R := K) b = 0) :
    Coalgebra.comul (R := K) b ∈
      Submodule.tensorAntidiagonal (⇑(augmentationFiltration K A)) 1 := by
  have hF0 : ∀ x : A, x ∈ augmentationFiltration K A 0 := fun x => by
    rw [mem_augmentationFiltration, pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  set P : A →ₗ[K] A := LinearMap.id - Algebra.linearMap K A ∘ₗ Coalgebra.counit
  have hP : ∀ x, P x ∈ augmentationFiltration K A 1 := fun x => by
    rw [mem_augmentationFiltration, pow_one, RingHom.mem_ker]
    simp [P, Bialgebra.counitAlgHom_apply]
  have hsplit : LinearMap.rTensor A P (Coalgebra.comul (R := K) b) =
      Coalgebra.comul (R := K) b - 1 ⊗ₜ[K] b := by
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.rTensor_comp,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      Coalgebra.rTensor_counit_comul, LinearMap.rTensor_tmul, Algebra.linearMap_apply,
      map_one]
  have hb1 : b ∈ augmentationFiltration K A 1 := by
    rw [mem_augmentationFiltration, pow_one, RingHom.mem_ker, Bialgebra.counitAlgHom_apply]
    exact hb
  rw [← sub_add_cancel (Coalgebra.comul (R := K) b) (1 ⊗ₜ[K] b), ← hsplit]
  refine add_mem ?_ (tmul_mem_tensorAntidiagonal (by rfl) (hF0 1) hb1)
  induction Coalgebra.comul (R := K) b using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul x y =>
    rw [LinearMap.rTensor_tmul]
    exact tmul_mem_tensorAntidiagonal (by rfl) (hP x) (hF0 y)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem isCoalgebraFiltration_augmentationFiltration :
    (augmentationFiltration K A).IsCoalgebraFiltration where
  comul_mem n := by
    induction n with
    | zero =>
      intro a _
      induction Coalgebra.comul (R := K) a using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul x y =>
        refine tmul_mem_tensorAntidiagonal (p := 0) (q := 0) rfl ?_ ?_ <;>
          rw [mem_augmentationFiltration, pow_zero, Ideal.one_eq_top] <;> exact Submodule.mem_top
      | add x y hx hy => exact add_mem hx hy
    | succ n ih =>
      intro a ha
      rw [mem_augmentationFiltration, pow_succ] at ha
      refine Submodule.mul_induction_on (C := fun a => Coalgebra.comul (R := K) a ∈
        Submodule.tensorAntidiagonal (⇑(augmentationFiltration K A)) (n + 1)) ha ?_ ?_
      · intro m hm b hb
        rw [← Bialgebra.comulAlgHom_apply, map_mul, Bialgebra.comulAlgHom_apply,
          Bialgebra.comulAlgHom_apply]
        refine tensorAntidiagonal_mul_le
          (isAlgebraFiltration_augmentationFiltration (K := K) (A := A)).mul_le n 1
          (Submodule.mul_mem_mul (ih m hm) (comul_mem_one_of_counit_eq_zero ?_))
        rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply] at hb
        exact hb
      · intro x y hx hy
        rw [map_add]
        exact add_mem hx hy

theorem isBialgebraFiltration_augmentationFiltration :
    (augmentationFiltration K A).IsBialgebraFiltration :=
  ⟨isAlgebraFiltration_augmentationFiltration, isCoalgebraFiltration_augmentationFiltration⟩

end Augmentation

/-- The group bialgebra `ℚ[ℤ]` (group-like `X^{±1}`), the group algebra of the infinite cyclic
group. -/
abbrev GroupAlgebraInt : Type := AddMonoidAlgebra ℚ ℤ

/-- MODEL. The augmentation-ideal filtration `(ker ε)ⁿ` of the group algebra `ℚ[ℤ]` is a filtered
algebra (Chmutov–Duzhin–Mostovoy §A.2.3: group algebras filtered by powers of the augmentation
ideal). -/
theorem groupAlgebraInt_isAlgebraFiltration :
    (augmentationFiltration ℚ GroupAlgebraInt).IsAlgebraFiltration :=
  isAlgebraFiltration_augmentationFiltration

/-- The augmentation-ideal filtration of the group bialgebra `ℚ[ℤ]` is a filtered
coalgebra. -/
theorem groupAlgebraInt_isCoalgebraFiltration :
    (augmentationFiltration ℚ GroupAlgebraInt).IsCoalgebraFiltration :=
  isCoalgebraFiltration_augmentationFiltration

/-- MODEL. The augmentation-ideal filtration of the group bialgebra `ℚ[ℤ]` is a filtered
bialgebra. -/
theorem groupAlgebraInt_isBialgebraFiltration :
    (augmentationFiltration ℚ GroupAlgebraInt).IsBialgebraFiltration :=
  isBialgebraFiltration_augmentationFiltration

section Symmetric

open scoped DirectSum

variable (K M : Type*) [Field K] [AddCommGroup M] [Module K M]

/-- The degree-`n` part `Mⁿ` of the symmetric algebra `S(M)`. -/
abbrev symDegree (n : ℕ) : Submodule K (SymmetricAlgebra K M) :=
  LinearMap.range (SymmetricAlgebra.ι K M) ^ n

/-- `SymmetricAlgebra.ι` into the graded direct sum, in degree `1`. -/
noncomputable def symGradedι : M →ₗ[K] ⨁ i : ℕ, ↥(symDegree K M i) :=
  DirectSum.lof K ℕ (fun i => ↥(symDegree K M i)) 1 ∘ₗ
    (SymmetricAlgebra.ι K M).codRestrict _ fun m => by
      simpa only [pow_one] using LinearMap.mem_range_self _ m

theorem symGradedι_apply (m : M) :
    symGradedι K M m =
      DirectSum.of (fun i : ℕ => ↥(symDegree K M i)) 1
        ⟨SymmetricAlgebra.ι K M m, by simpa only [pow_one] using LinearMap.mem_range_self _ m⟩ :=
  rfl

/-- The symmetric algebra is graded by the powers of `M`. -/
noncomputable instance symGradedAlgebra : GradedAlgebra (symDegree K M) :=
  GradedAlgebra.ofAlgHom _ (SymmetricAlgebra.lift (symGradedι K M))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun m => by
      change DirectSum.coeAlgHom _
          (SymmetricAlgebra.lift (symGradedι K M) (SymmetricAlgebra.ι K M m)) =
        SymmetricAlgebra.ι K M m
      rw [SymmetricAlgebra.lift_ι_apply, symGradedι_apply, DirectSum.coeAlgHom_of])
    fun i x => by
    obtain ⟨x, hx⟩ := x
    dsimp only [Subtype.coe_mk, DirectSum.lof_eq_of]
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes, DirectSum.algebraMap_apply]; rfl
    | add x y i hx hy ihx ihy =>
      rw [map_add, ihx, ihy, ← map_add]
      rfl
    | mem_mul m hm i x hx ih =>
      obtain ⟨_, rfl⟩ := hm
      rw [map_mul, ih, SymmetricAlgebra.lift_ι_apply, symGradedι_apply, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)

theorem symDegree_mul_le (p q : ℕ) : symDegree K M p * symDegree K M q ≤ symDegree K M (p + q) :=
  (pow_add _ p q).ge

variable {K M}

theorem comul_mem_symDegree (n : ℕ) :
    ∀ a ∈ symDegree K M n, Coalgebra.comul (R := K) a ∈
      Submodule.tensorAntidiagonal (symDegree K M) n := by
  induction n with
  | zero =>
    intro a ha
    rw [symDegree, pow_zero, Submodule.one_eq_range] at ha
    obtain ⟨r, rfl⟩ := ha
    rw [Algebra.linearMap_apply, ← Bialgebra.comulAlgHom_apply, AlgHom.commutes,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one, ← smul_tmul']
    have h0 : (1 : SymmetricAlgebra K M) ∈ symDegree K M 0 := by
      rw [symDegree, pow_zero]; exact Submodule.one_le.1 le_rfl
    exact Submodule.smul_mem _ _ (tmul_mem_tensorAntidiagonal (p := 0) (q := 0) rfl h0 h0)
  | succ n ih =>
    intro a ha
    rw [symDegree, pow_succ] at ha
    refine Submodule.mul_induction_on (C := fun a => Coalgebra.comul (R := K) a ∈
      Submodule.tensorAntidiagonal (symDegree K M) (n + 1)) ha ?_ ?_
    · intro m hm b hb
      obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hb
      rw [← Bialgebra.comulAlgHom_apply, map_mul, Bialgebra.comulAlgHom_apply,
        Bialgebra.comulAlgHom_apply]
      refine tensorAntidiagonal_mul_le (symDegree_mul_le K M) n 1
        (Submodule.mul_mem_mul (ih m hm) ?_)
      have hι : SymmetricAlgebra.ι K M x ∈ symDegree K M 1 := by
        simpa only [pow_one] using LinearMap.mem_range_self _ x
      rw [SymmetricAlgebra.comul_ι]
      have h0 : (1 : SymmetricAlgebra K M) ∈ symDegree K M 0 := by
        rw [symDegree, pow_zero]; exact Submodule.one_le.1 le_rfl
      exact add_mem (tmul_mem_tensorAntidiagonal (p := 1) (q := 0) rfl hι h0)
        (tmul_mem_tensorAntidiagonal (p := 0) (q := 1) rfl h0 hι)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem counit_eq_zero_symDegree (k : ℕ) (hk : k ≠ 0) :
    ∀ a ∈ symDegree K M k, Coalgebra.counit (R := K) a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  intro a ha
  rw [symDegree, pow_succ] at ha
  refine Submodule.mul_induction_on (C := fun a => Coalgebra.counit (R := K) a = 0) ha ?_ ?_
  · intro m _ b hb
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 hb
    rw [← Bialgebra.counitAlgHom_apply, map_mul, SymmetricAlgebra.counitAlgHom_eq,
      SymmetricAlgebra.algebraMapInv_ι, mul_zero]
  · intro x y hx hy
    rw [map_add, hx, hy, add_zero]

variable (K M)

/-- The symmetric algebra `S(M)` with primitive generators, graded by polynomial degree, is a
graded bialgebra. -/
@[instance_reducible]
noncomputable def symGradedBialgebra : GradedBialgebra (symDegree K M) where
  toGradedRing := symGradedAlgebra K M
  comul_mem := comul_mem_symDegree
  counit_eq_zero := counit_eq_zero_symDegree

/-- The polynomial bialgebra `ℚ[x] = S(ℚ)`, `x` primitive (`δx = x ⊗ 1 + 1 ⊗ x`), graded by
degree, is a graded coalgebra (Chmutov–Duzhin–Mostovoy §A.2.3). -/
@[instance_reducible]
noncomputable def polynomialGradedCoalgebra : GradedCoalgebra (symDegree ℚ ℚ) :=
  (symGradedBialgebra ℚ ℚ).toGradedCoalgebra

/-- MODEL. The polynomial bialgebra `ℚ[x] = S(ℚ)`, `x` primitive, graded by degree, is a graded
bialgebra (Chmutov–Duzhin–Mostovoy §A.2.3). -/
@[instance_reducible]
noncomputable def polynomialGradedBialgebra : GradedBialgebra (symDegree ℚ ℚ) :=
  symGradedBialgebra ℚ ℚ

/-- The model is not concentrated in degree `0`: `x ∈ ℚ[x]₁` is nonzero. -/
theorem symDegree_one_ne_bot : symDegree ℚ ℚ 1 ≠ ⊥ := by
  intro h
  have hx : SymmetricAlgebra.ι ℚ ℚ 1 ∈ symDegree ℚ ℚ 1 := by
    simpa only [pow_one] using LinearMap.mem_range_self _ (1 : ℚ)
  rw [h, Submodule.mem_bot] at hx
  have := congrArg (SymmetricAlgebra.lift (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) hx
  rw [SymmetricAlgebra.lift_ι_apply, map_zero, LinearMap.id_apply] at this
  exact one_ne_zero this

end Symmetric

end QT.Witnesses.RingTheory.Bialgebra.FilteredGraded

