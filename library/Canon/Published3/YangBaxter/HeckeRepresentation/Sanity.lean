import Canon.Lemmas.YangBaxter.PureTensor
import Canon.Published.Hecke.TensorSpace
import Canon.Published3.YangBaxter.HeckeRepresentation
import Canon.QuantumGroup.JimboRMatrix

/-!
# Tests for the representations of Hecke and skein algebras on tensor powers
-/

namespace Published3.YangBaxter.HeckeRepresentationSanity

open scoped TensorProduct

section Hecke

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (R : Module.End k (V ⊗[k] V))
  (hR : (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V *
      (TensorProduct.assoc k V V V).conj (R.rTensor V) =
    R.lTensor V * (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V)
  {a b : k} (hq : R * R = a • R + b • 1) {n : ℕ}

/-- A generator acts by `R` on two neighbouring factors. -/
theorem heckeRepresentation_T (i : Fin (n - 1)) :
    heckeRepresentation R hR hq n (HeckeAlgebraB.T a b i) =
      TensorPower.adjacentOperator k V n i R :=
  HeckeAlgebraB.lift_T a b _ _ _ _ i

/-- It is the only algebra homomorphism with these values. -/
theorem heckeRepresentation_unique (ρ : HeckeAlgebraB k a b n →ₐ[k] Module.End k (⨂[k]^n V))
    (h : ∀ i, ρ (HeckeAlgebraB.T a b i) = TensorPower.adjacentOperator k V n i R) :
    ρ = heckeRepresentation R hR hq n :=
  HeckeAlgebraB.algHom_ext a b fun i => (h i).trans (heckeRepresentation_T R hR hq i).symm

end Hecke

section Examples

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] {n : ℕ}

/-- The flip satisfies the Yang–Baxter equation. -/
theorem flip_yangBaxter :
    let R := (TensorProduct.comm k V V).toLinearMap
    (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V *
        (TensorProduct.assoc k V V V).conj (R.rTensor V) =
      R.lTensor V * (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V := by
  ext x y z
  simp [LinearEquiv.conj_apply]

/-- The flip is an involution. -/
theorem flip_quadratic : (TensorProduct.comm k V V).toLinearMap * (TensorProduct.comm k V V) =
    (0 : k) • (TensorProduct.comm k V V).toLinearMap + (1 : k) • 1 := by
  ext x y
  simp

/-- For the flip the generators, with `T² = 1`, exchange two neighbouring factors: it is the action
of the symmetric group. -/
theorem heckeRepresentation_flip (i : Fin (n - 1)) (f : Fin n → V) :
    heckeRepresentation _ flip_yangBaxter flip_quadratic n (HeckeAlgebraB.T 0 1 i)
        (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k
        (f ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) := by
  rw [heckeRepresentation_T, adjacentOperator_comm_tprod]

/-- An operator on the second of two neighbouring factors. -/
theorem adjacentOperator_lTensor_tprod (B : Module.End k V) (i : Fin (n - 1)) (f : Fin n → V) :
    TensorPower.adjacentOperator k V n i (B.lTensor V) (PiTensorProduct.tprod k f) =
      PiTensorProduct.tprod k (Function.update f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
        (B (f ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩))) := by
  rw [TensorPower.adjacentOperator_tprod i (a := ⟨i.val, by omega⟩)
    (b := ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) (by simp [Fin.ext_iff]) rfl rfl,
    LinearMap.lTensor_tmul, TensorPower.insertTwo_tmul, Function.update_eq_self]

/-- The Yang–Baxter equation cannot be dropped: `R = id ⊗ B` with `B = diag (1, -1)` satisfies
`R² = 1`, but no algebra homomorphism sends the generators to `R` on neighbouring factors. -/
theorem not_exists_of_not_yangBaxter :
    let B : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![1, 0; 0, -1]
    (B.lTensor (Fin 2 → ℚ) * B.lTensor (Fin 2 → ℚ) = (0 : ℚ) • B.lTensor _ + (1 : ℚ) • 1) ∧
      ¬ ∃ ρ : HeckeAlgebraB ℚ 0 1 3 →ₐ[ℚ] Module.End ℚ (⨂[ℚ]^3 (Fin 2 → ℚ)),
        ∀ i, ρ (HeckeAlgebraB.T 0 1 i) =
          TensorPower.adjacentOperator ℚ (Fin 2 → ℚ) 3 i (B.lTensor (Fin 2 → ℚ)) := by
  intro B
  have hB : B * B = 1 := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    simp [Matrix.one_fin_two.symm, Module.End.one_eq_id]
  refine ⟨by rw [zero_smul, one_smul, zero_add, ← LinearMap.lTensor_mul, hB,
    Module.End.one_eq_id, LinearMap.lTensor_id, Module.End.one_eq_id], ?_⟩
  rintro ⟨ρ, h⟩
  have h1 := congrArg ρ (HeckeAlgebraB.T_braid (R := ℚ) 0 1 (n := 3) 0 1 rfl)
  simp only [map_mul, h] at h1
  have h2 := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiRing ℚ (Fin 3) (1 : ℚ)).compLinearMap
    fun i => LinearMap.proj (![0, 0, 1] i : Fin 2)))
      (DFunLike.congr_fun h1 (PiTensorProduct.tprod ℚ ![Pi.single 0 1, Pi.single 0 1, Pi.single 1 1]))
  simp only [Module.End.mul_apply, adjacentOperator_lTensor_tprod] at h2
  have h3 : (-1 : ℚ) = 1 := by simpa [B, Fin.prod_univ_three, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2
  norm_num at h3

end Examples

section Jimbo

variable {k : Type*} [CommRing k] (q : kˣ) (N : ℕ)

/-- Jimbo's R-matrix on two basis vectors. -/
theorem jimbo_single (a b : Fin N) :
    QuantumGroup.jimboRMatrix q N (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      if a = b then (q : k) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)
      else Pi.single b 1 ⊗ₜ[k] Pi.single a 1 +
        if b < a then ((q : k) - ((q⁻¹ : kˣ) : k)) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)
        else 0 := by
  have h := Module.Basis.tensorProduct_apply (Pi.basisFun k (Fin N)) (Pi.basisFun k (Fin N)) a b
  simp only [Pi.basisFun_apply] at h
  rw [← h, QuantumGroup.jimboRMatrix, Module.Basis.constr_basis]
  simp

/-- Jimbo's R-matrix satisfies the Yang–Baxter equation. -/
theorem jimbo_yangBaxter :
    let R := QuantumGroup.jimboRMatrix q N
    (TensorProduct.assoc k _ _ _).conj (R.rTensor (Fin N → k)) * R.lTensor (Fin N → k) *
        (TensorProduct.assoc k _ _ _).conj (R.rTensor (Fin N → k)) =
      R.lTensor (Fin N → k) * (TensorProduct.assoc k _ _ _).conj (R.rTensor (Fin N → k)) *
        R.lTensor (Fin N → k) := by
  intro R
  have same : ∀ a, R (Pi.single a 1 ⊗ₜ[k] Pi.single a 1) =
      (q : k) • (Pi.single a 1 ⊗ₜ[k] Pi.single a 1) := fun a => by
    rw [jimbo_single, if_pos rfl]
  have lt : ∀ a b, a < b → R (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      Pi.single b 1 ⊗ₜ[k] Pi.single a 1 := fun a b h => by
    rw [jimbo_single, if_neg h.ne, if_neg h.not_gt, add_zero]
  have gt : ∀ a b, b < a → R (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) =
      Pi.single b 1 ⊗ₜ[k] Pi.single a 1 + ((q : k) - ((q⁻¹ : kˣ) : k)) •
        (Pi.single a 1 ⊗ₜ[k] Pi.single b 1) := fun a b h => by
    rw [jimbo_single, if_neg h.ne', if_pos h]
  have hL : ∀ x y z : Fin N → k, (TensorProduct.assoc k _ _ _).conj (R.rTensor (Fin N → k))
      (x ⊗ₜ[k] (y ⊗ₜ[k] z)) = TensorProduct.assoc k _ _ _ (R (x ⊗ₜ[k] y) ⊗ₜ[k] z) := fun x y z => by
    simp [LinearEquiv.conj_apply]
  refine ((Pi.basisFun k (Fin N)).tensorProduct
    ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N)))).ext fun p => ?_
  obtain ⟨a, b, c⟩ := p
  simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Module.End.mul_apply, hL,
    LinearMap.lTensor_tmul]
  clear_value R
  rcases lt_trichotomy a b with h1 | h1 | h1 <;> rcases lt_trichotomy b c with h2 | h2 | h2 <;>
    rcases lt_trichotomy a c with h3 | h3 | h3 <;> first | (exfalso; order) | skip
  all_goals
    simp only [same, lt, gt, h1, h2, h3, hL, map_add, map_smul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  all_goals
    have hqq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
    match_scalars <;> first
      | ring1
      | linear_combination ((q : k) - ((q⁻¹ : kˣ) : k)) * hqq
      | linear_combination -((q : k) - ((q⁻¹ : kˣ) : k)) * hqq

/-- Jimbo's R-matrix satisfies the quadratic relation with `a = q - q⁻¹` and `b = 1`. -/
theorem jimbo_quadratic :
    QuantumGroup.jimboRMatrix q N * QuantumGroup.jimboRMatrix q N =
      ((q : k) - ((q⁻¹ : kˣ) : k)) • QuantumGroup.jimboRMatrix q N + (1 : k) • 1 := by
  refine ((Pi.basisFun k (Fin N)).tensorProduct (Pi.basisFun k (Fin N))).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  have hqq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Module.End.mul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · simp only [jimbo_single, h.ne, h.ne', h, h.not_gt, if_true, if_false, add_zero]
    module
  · simp only [jimbo_single, if_true, map_smul]
    match_scalars
    linear_combination hqq
  · simp only [jimbo_single, h.ne, h.ne', h, h.not_gt, if_true, if_false, map_add, map_smul,
      add_zero]
    module

/-- Over a field Jimbo's R-matrix gives Jimbo's representation, the action of the Hecke algebra on
`(K^N)^{⊗n}` of quantum Schur–Weyl duality. -/
theorem heckeRepresentation_jimbo {K : Type*} [Field K] (q : Kˣ) (n : ℕ) :
    heckeRepresentation (QuantumGroup.jimboRMatrix q N) (jimbo_yangBaxter q N)
      (jimbo_quadratic q N) n = Published.Hecke.tensorRep q N n :=
  HeckeAlgebraB.algHom_ext _ _ fun i => by
    rw [heckeRepresentation_T, Published.Hecke.tensorRep, HeckeAlgebraB.lift_T]

end Jimbo

section Skein

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V)
  (hR : (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) * R.toLinearMap.lTensor V *
      (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) =
    R.toLinearMap.lTensor V * (TensorProduct.assoc K V V V).conj (R.toLinearMap.rTensor V) *
      R.toLinearMap.lTensor V)
  {t x : K} (ht : t • R.toLinearMap - t⁻¹ • R.symm.toLinearMap = x • LinearMap.id) {n : ℕ}

/-- The class of a braid acts as the braid. -/
theorem skeinRepresentation_ofBraid (β : Braid.BraidGroup n) :
    skeinRepresentation R hR ht n (Homfly.SkeinAlgebra.ofBraid t x β) =
      (QuantumGroup.braidGroupRepresentation R n (TuraevBraid.yangBaxterArtin R hR n)
        (BraidGroup.ofArtin n β)).toLinearMap :=
  Homfly.SkeinAlgebra.lift_ofBraid t x _ _ β

/-- A positive crossing of neighbouring strands acts by `R` on the two factors. -/
theorem skeinRepresentation_σ (i : Fin (n - 1)) :
    skeinRepresentation R hR ht n (Homfly.SkeinAlgebra.ofBraid t x (Braid.BraidGroup.σ i)) =
      TensorPower.adjacentOperator K V n i R.toLinearMap := by
  rw [skeinRepresentation_ofBraid, BraidGroup.ofArtin_σ]
  exact (braidGroupRepresentation_sigma R n _ i).1

/-- A negative crossing of neighbouring strands acts by the inverse of `R`. -/
theorem skeinRepresentation_σ_inv (i : Fin (n - 1)) :
    skeinRepresentation R hR ht n (Homfly.SkeinAlgebra.ofBraid t x (Braid.BraidGroup.σ i)⁻¹) =
      TensorPower.adjacentOperator K V n i R.symm.toLinearMap := by
  rw [skeinRepresentation_ofBraid, map_inv, BraidGroup.ofArtin_σ]
  exact (braidGroupRepresentation_sigma R n _ i).2

/-- For the R-matrix of an enhanced Yang–Baxter operator with the skein relation, the class of a
braid acts as the braid does in `EnhancedYangBaxterOperator.braidRepresentation`. -/
theorem skeinRepresentation_enhanced [FiniteDimensional K V] (S : EnhancedYangBaxterOperator K V)
    (ht : t • S.R.toLinearMap - t⁻¹ • S.R.symm.toLinearMap = x • LinearMap.id)
    (β : Braid.BraidGroup n) :
    skeinRepresentation S.R S.yangBaxter ht n (Homfly.SkeinAlgebra.ofBraid t x β) =
      (S.braidRepresentation n β).toLinearMap := by
  have h : ((skeinRepresentation S.R S.yangBaxter ht n).toMonoidHom.comp
      (Homfly.SkeinAlgebra.ofBraid t x)) = LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
        (S.braidRepresentation n) := by
    refine Braid.BraidGroup.monoidHom_ext fun i => ?_
    refine (skeinRepresentation_σ S.R S.yangBaxter ht i).trans (PiTensorProduct.ext ?_)
    ext v
    refine (TensorPower.adjacentOperator_tprod i (a := ⟨i.val, by omega⟩)
      (b := ⟨i.val + 1, by omega⟩) (by simp [Fin.ext_iff]) rfl rfl _ v).trans ?_
    rw [_root_.YangBaxter.eq_insertTwo _ v _ (TensorPower.insertTwo_tmul _ v)]
    refine (_root_.YangBaxter.adjacentSite_tprod n i S.R.toLinearMap v).symm.trans ?_
    rw [MonoidHom.comp_apply, EnhancedYangBaxterOperator.braidRepresentation,
      MonoidHom.comp_apply, Braid.BraidGroup.lift_σ]
    rfl
  exact DFunLike.congr_fun h β

/-- Multiples of a solution of the Yang–Baxter equation are solutions. -/
theorem smul_yangBaxter {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V] (c : k)
    {R : Module.End k (V ⊗[k] V)}
    (hR : (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V *
        (TensorProduct.assoc k V V V).conj (R.rTensor V) =
      R.lTensor V * (TensorProduct.assoc k V V V).conj (R.rTensor V) * R.lTensor V) :
    (TensorProduct.assoc k V V V).conj ((c • R).rTensor V) * (c • R).lTensor V *
        (TensorProduct.assoc k V V V).conj ((c • R).rTensor V) =
      (c • R).lTensor V * (TensorProduct.assoc k V V V).conj ((c • R).rTensor V) *
        (c • R).lTensor V := by
  simp only [LinearMap.rTensor_smul, LinearMap.lTensor_smul, map_smul, smul_mul_assoc,
    mul_smul_comm, hR]

include ht in
/-- The skein relation of `R` is a quadratic relation of `t R`. -/
theorem quadratic_of_skein (h0 : t ≠ 0) :
    (t • R.toLinearMap) * (t • R.toLinearMap) = x • (t • R.toLinearMap) + (1 : K) • 1 := by
  have h1 : R.symm.toLinearMap * R.toLinearMap = 1 := LinearMap.ext fun v => R.symm_apply_apply v
  have h2 := congrArg (fun X => t • (X * R.toLinearMap)) ht
  simp only [sub_mul, smul_mul_assoc, h1, smul_sub, smul_smul, mul_inv_cancel₀ h0] at h2
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, sub_eq_iff_eq_add.1 h2, smul_smul, mul_comm t x]
  rfl

/-- Under the isomorphism of the Hecke algebra with the skein algebra that sends `T i`, with
`T² = x T + 1`, to `t σ_i`, it is the representation in which `T i` acts by `t R`. -/
theorem skeinRepresentation_heckeEquiv (h0 : t ≠ 0) (y : HeckeAlgebraB K x 1 n) :
    skeinRepresentation R hR ht n
        (Homfly.SkeinAlgebra.heckeEquiv t x h0 t h0 x 1 (mul_comm x t) (one_mul _) n y) =
      heckeRepresentation (t • R.toLinearMap) (smul_yangBaxter t hR) (quadratic_of_skein R ht h0) n
        y := by
  have h : (skeinRepresentation R hR ht n).comp
      (Homfly.SkeinAlgebra.heckeEquiv t x h0 t h0 x 1 (mul_comm x t) (one_mul _) n).toAlgHom =
      heckeRepresentation (t • R.toLinearMap) (smul_yangBaxter t hR) (quadratic_of_skein R ht h0)
        n := by
    refine heckeRepresentation_unique _ _ _ _ fun i => ?_
    rw [← adjacentHom_apply, map_smul, adjacentHom_apply, ← skeinRepresentation_σ R hR ht,
      ← map_smul]
    exact congrArg (skeinRepresentation R hR ht n)
      (Homfly.SkeinAlgebra.heckeEquiv_T t x h0 t h0 x 1 (mul_comm x t) (one_mul _) i)
  exact DFunLike.congr_fun h y

end Skein

section Fundamental

variable {K : Type*} [Field K]

/-- An operator with `J² = w J + 1` is invertible, and its multiples satisfy a skein relation. -/
theorem exists_equiv_of_quadratic {V : Type*} [AddCommGroup V] [Module K V] (r : Kˣ) (w : K)
    (J : Module.End K (V ⊗[K] V)) (h : J * J = w • J + (1 : K) • 1) :
    ∃ R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V, R.toLinearMap = (r : K)⁻¹ • J ∧
      (r : K) • R.toLinearMap - (r : K)⁻¹ • R.symm.toLinearMap = w • LinearMap.id := by
  have h1 : ((r : K)⁻¹ • J) * ((r : K) • (J - w • 1)) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ r.ne_zero, one_smul, mul_sub, h, mul_smul_comm,
      mul_one, add_sub_cancel_left, one_smul]
  have h2 : ((r : K) • (J - w • 1)) * ((r : K)⁻¹ • J) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ r.ne_zero, one_smul, sub_mul, h, smul_mul_assoc,
      one_mul, add_sub_cancel_left, one_smul]
  refine ⟨LinearEquiv.ofLinearMap _ _ h1 h2, rfl, ?_⟩
  show (r : K) • (r : K)⁻¹ • J - (r : K)⁻¹ • (r : K) • (J - w • 1) = w • 1
  rw [smul_smul, smul_smul, mul_inv_cancel₀ r.ne_zero, inv_mul_cancel₀ r.ne_zero, one_smul,
    one_smul, sub_sub_cancel]

/-- The action of the skein algebra on the tensor power of the fundamental representation of
quantum `SU(N)`: the R-matrix is `r⁻¹` times Jimbo's, where `r ^ N = q` in the usual normalisation,
and the parameters are `t = r` and `x = q - q⁻¹`. -/
theorem exists_fundamental (q r : Kˣ) (N n : ℕ) :
    ∃ R hR ht, ∀ i, skeinRepresentation (V := Fin N → K) (t := (r : K))
        (x := (q : K) - ((q⁻¹ : Kˣ) : K)) R hR ht n
        (Homfly.SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.σ i)) =
      (r : K)⁻¹ • TensorPower.adjacentOperator K (Fin N → K) n i
        (QuantumGroup.jimboRMatrix q N) := by
  obtain ⟨R, h, ht⟩ := exists_equiv_of_quadratic r _ _ (jimbo_quadratic q N)
  refine ⟨R, h ▸ smul_yangBaxter _ (jimbo_yangBaxter q N), ht, fun i => ?_⟩
  rw [skeinRepresentation_σ, h, ← adjacentHom_apply, ← adjacentHom_apply, ← map_smul]

end Fundamental

end Published3.YangBaxter.HeckeRepresentationSanity
