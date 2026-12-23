import Canon.Other.Proofs.LinkHomology.Soergel.BottSamelson

/-!
# The structure maps of `B_m`

Multiplication `B_m ⊗_R M → M{-1}` and the map `M{1} → B_m ⊗_R M` given by
`x_m ⊗ 1 - 1 ⊗ x_{m+1}`, from which the Rouquier complexes of the braid generators are made, with
their naturality.
-/

universe u

open CategoryTheory MvPolynomial
open scoped TensorProduct

noncomputable section

namespace Canon.LinkHomology

variable {k : Type u} [CommRing k] {n : ℕ}

namespace GradedBimodule

variable {M N : GradedBimodule k n} (m : Fin (n - 1))

/-- Multiplication `r ⊗ x ↦ r x` as a map `R ⊗[Rˢ] M → M`. -/
def multiplication : M.SoergelTensorCarrier m →ₗ[↥(symmetricInvariants k n m)] M.carrier :=
  TensorProduct.lift <| LinearMap.mk₂ _ (fun (r : SoergelRing k n) (x : M.carrier) ↦ r • x)
    (fun r s x ↦ add_smul r s x) (fun a r x ↦ smul_assoc a r x) (fun r x y ↦ smul_add r x y)
    (fun a r x ↦ (smul_comm a r x).symm)

variable (M) in
/-- The multiplication map `B_m ⊗_R M → M{-1}`, sending `r ⊗ x` to `r x`.


-/
def soergelMul : M.soergelTensor m ⟶ M.shift (-1) where
  toLinearMap :=
    { toFun := fun t ↦ multiplication m t
      map_add' := map_add (multiplication m)
      map_smul' := fun e (t : M.SoergelTensorCarrier m) ↦ by
        change multiplication m (M.soergelTensorAction m e t) = e • multiplication m t
        induction e using TensorProduct.induction_on with
        | zero =>
          rw [map_zero, LinearMap.zero_apply, map_zero]
          exact (zero_smul (EnvelopingRing k n) (multiplication m t)).symm
        | tmul a b =>
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul r x =>
            change (a * r) • (((1 : SoergelRing k n) ⊗ₜ[k] b) • x) = (a ⊗ₜ[k] b) • (r • x)
            rw [smul_eq_tmul_one_smul, smul_eq_tmul_one_smul, ← mul_smul, ← mul_smul,
              Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              one_mul, mul_one, mul_one]
          | add s t hs ht => simp only [map_add, smul_add, hs, ht]
        | add a b ha hb => simp only [map_add, LinearMap.add_apply, add_smul, ha, hb] }
  map_mem := by
    intro d t ht
    change multiplication m t ∈ M.grading (d - -1)
    refine Submodule.mem_comap.1 ((Submodule.span_le.2 ?_ : M.soergelTensorGrading m d ≤
      (M.grading (d - -1)).comap ((multiplication m).restrictScalars k)) ht)
    rintro _ ⟨e, d', r, x, hed, hr, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change r • x ∈ _
    rw [show d - -1 = d' + e by omega]
    exact smul_mem_grading hr hx

/-- `x ↦ x_m ⊗ x - 1 ⊗ x_{m+1} x`, a map `M → R ⊗[Rˢ] M`. -/
def coevaluation (x : M.carrier) : M.SoergelTensorCarrier m :=
  (X (BraidGroup.left m) : SoergelRing k n) ⊗ₜ x -
    1 ⊗ₜ ((X (BraidGroup.right m) : SoergelRing k n) • x)

/-- The element `x_m ⊗ 1 - 1 ⊗ x_{m+1}` of `B_m` is central. -/
lemma mul_coevaluation (r : SoergelRing k n) (x : M.carrier) :
    r • coevaluation m x = coevaluation m (r • x) := by
  induction r using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul, hp, hq, add_smul]
    simp only [coevaluation, smul_add, TensorProduct.tmul_add]
    abel
  | monomial s c =>
    obtain ⟨a, b, ha, hb, -, -, h⟩ := Canon.Lemmas.LinkHomology.exists_add_mul_X
      (left_ne_right m) (isWeightedHomogeneous_monomial (fun _ ↦ (2 : ℤ)) s c rfl)
    rw [h]
    let u : SoergelRing k n := X (BraidGroup.left m)
    let w : SoergelRing k n := X (BraidGroup.right m)
    have huw : u + w ∈ symmetricInvariants k n m :=
      mem_symmetricInvariants.2 (Canon.Lemmas.LinkHomology.rename_swap_X_add_X _ _)
    have huw' : u * w ∈ symmetricInvariants k n m :=
      mem_symmetricInvariants.2 (Canon.Lemmas.LinkHomology.rename_swap_X_mul_X _ _)
    have hpull : ∀ (p : SoergelRing k n), p ∈ symmetricInvariants k n m →
        ∀ (q : SoergelRing k n) (y : M.carrier),
          (q * p) ⊗ₜ[↥(symmetricInvariants k n m)] y = q ⊗ₜ (p • y) := by
      intro p hp q y
      rw [mul_comm]
      exact TensorProduct.smul_tmul (⟨p, hp⟩ : ↥(symmetricInvariants k n m)) q y
    simp only [coevaluation, smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    change ((a + b * u) * u) ⊗ₜ[↥(symmetricInvariants k n m)] x - (a + b * u) ⊗ₜ (w • x) =
      u ⊗ₜ ((a + b * u) • x) - 1 ⊗ₜ (w • (a + b * u) • x)
    rw [show (a + b * u) * u = u * a + u * (b * (u + w)) - 1 * (b * (u * w)) by ring,
      TensorProduct.sub_tmul, TensorProduct.add_tmul, hpull a ha, hpull _ (mul_mem hb huw),
      hpull _ (mul_mem hb huw')]
    have h' : (a + b * u) ⊗ₜ[↥(symmetricInvariants k n m)] (w • x) =
        (1 * a) ⊗ₜ (w • x) + (u * b) ⊗ₜ (w • x) := by
      rw [← TensorProduct.add_tmul, one_mul, mul_comm u b]
    rw [h', hpull a ha, hpull b hb, smul_smul, smul_smul, smul_smul,
      show b * (u + w) = b * u + b * w by ring,
      show w * (a + b * u) = a * w + b * (u * w) by ring]
    simp only [add_smul, TensorProduct.tmul_add]
    abel

variable (M) in
/-- The map `M{1} → B_m ⊗_R M`, sending `x` to `x_m ⊗ x - 1 ⊗ x_{m+1} x`.


-/
def soergelUnitMap : M.shift 1 ⟶ M.soergelTensor m where
  toLinearMap :=
    { toFun := fun x ↦ coevaluation (M := M) m x
      map_add' := fun x y ↦ by
        change coevaluation (M := M) m (x + y) = _
        simp only [coevaluation, smul_add, TensorProduct.tmul_add]
        exact add_sub_add_comm _ _ _ _
      map_smul' := fun e (x : M.carrier) ↦ by
        change coevaluation (M := M) m (e • x) =
          M.soergelTensorAction m e (coevaluation (M := M) m x)
        induction e using TensorProduct.induction_on with
        | zero =>
          rw [map_zero, LinearMap.zero_apply]
          change coevaluation m ((0 : EnvelopingRing k n) • x) = 0
          simp only [coevaluation, zero_smul (EnvelopingRing k n) x, smul_zero,
            TensorProduct.tmul_zero, sub_zero]
        | tmul a b =>
          rw [show (a ⊗ₜ[k] b) • (x : M.carrier) = a • (((1 : SoergelRing k n) ⊗ₜ[k] b) • x) by
            rw [smul_eq_tmul_one_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
              one_mul], ← mul_coevaluation]
          simp only [coevaluation, smul_sub, TensorProduct.smul_tmul', map_sub,
            soergelTensorAction_tmul, smul_eq_mul, mul_one]
          rw [smul_comm (X (BraidGroup.right m) : SoergelRing k n)
            ((1 : SoergelRing k n) ⊗ₜ[k] b) x]
        | add a b ha hb =>
          rw [map_add, LinearMap.add_apply, ← ha, ← hb]
          simp only [coevaluation, add_smul, smul_add, TensorProduct.tmul_add]
          abel }
  map_mem := by
    intro d x hx
    change coevaluation (M := M) m x ∈ M.soergelTensorGrading m d
    refine Submodule.sub_mem _ ?_ ?_
    · exact M.tmul_mem_soergelTensorGrading m (e := 2) (d' := d - 1) (by omega)
        (isWeightedHomogeneous_X k _ _) hx
    · refine M.tmul_mem_soergelTensorGrading m (e := 0) (d' := d - 1 + 2) (by omega)
        (isWeightedHomogeneous_one k _) ?_
      exact M.leftVar_smul_mem (BraidGroup.right m) hx

lemma soergelMul_naturality (f : M ⟶ N) :
    soergelTensorMap m f ≫ soergelMul N m = soergelMul M m ≫ shiftMap f (-1) := by
  refine hom_ext (LinearMap.ext fun (t : M.SoergelTensorCarrier m) ↦ ?_)
  change multiplication m ((restrictInvariants m f).lTensor _ t) =
    f.toLinearMap (multiplication m t)
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r x => exact (map_smul_left f r x).symm
  | add s t hs ht => simp only [map_add, hs, ht]

lemma soergelUnitMap_naturality (f : M ⟶ N) :
    shiftMap f 1 ≫ soergelUnitMap N m = soergelUnitMap M m ≫ soergelTensorMap m f := by
  refine hom_ext (LinearMap.ext fun (x : M.carrier) ↦ ?_)
  change coevaluation m (f.toLinearMap x) =
    (restrictInvariants m f).lTensor _ (coevaluation m x)
  rw [coevaluation, coevaluation, map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    ← map_smul_left f]
  rfl

end GradedBimodule

end Canon.LinkHomology
