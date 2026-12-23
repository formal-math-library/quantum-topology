import Canon.Other.Proofs.HopfAlgebra.Quasitriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Hopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistedRMatrix

/-!
# The R-matrix of the truncated quantum group

For standard data the class of `R = D Θ⁻¹` in the square of `U_ℏ / ℏ ^ N` is a universal R-matrix
of this Hopf algebra, and `Θ D⁻¹` is its inverse.

## Main statements

* `Canon.FormalQuantumGroup.isUniversalRMatrix_truncR`: the axioms of a universal R-matrix.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k]

section Cube

variable (a : I → I → ℤ) (d : I → kˣ) (N : ℕ)

/-- The square of the truncation over the truncated scalars. -/
abbrev TruncDouble : Type _ := Truncation a d N ⊗[TruncScalar k N] Truncation a d N

/-- The cube of the truncation over the truncated scalars. -/
abbrev TruncTriple : Type _ := Truncation a d N ⊗[TruncScalar k N] TruncDouble a d N

/-- The symbols in the three legs of the cube of the truncation. -/
def truncCubeSym : (⨂[k] _ : Fin 3, Free I k) →ₐ[k] TruncTriple a d N :=
  tensorPowerLift
    ![((Algebra.TensorProduct.includeLeft (R := (TruncScalar k N)) (S := (TruncScalar k N))
        (A := (Truncation a d N)) (B := TruncDouble a d N)).restrictScalars
        k).comp (truncSym a d N),
      (((Algebra.TensorProduct.includeRight (R := (TruncScalar k N)) (A := (Truncation a d N))
          (B := TruncDouble a d N)).comp
        Algebra.TensorProduct.includeLeft).restrictScalars k).comp (truncSym a d N),
      (((Algebra.TensorProduct.includeRight (R := (TruncScalar k N)) (A := (Truncation a d N))
          (B := TruncDouble a d N)).comp
        Algebra.TensorProduct.includeRight).restrictScalars k).comp (truncSym a d N)]
    fun i j hij x y ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Commute, SemiconjBy]

/-- A series over the cube of the symbols in the cube of the truncation. -/
def truncCube : PowerSeries (⨂[k] _ : Fin 3, Free I k) →ₐ[k] TruncTriple a d N :=
  truncEval (N := N) (truncCubeSym a d N)

/-- The values on the symbols in each leg. -/
theorem truncSquareSym_single (x : Free I k) :
    truncSquareSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 x) =
      truncSym a d N x ⊗ₜ 1 ∧
    truncSquareSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1 x) =
      1 ⊗ₜ truncSym a d N x := by
  constructor <;> · rw [truncSquareSym, tensorPowerLift_single]; rfl

/-- The values on the symbols in each leg of the cube. -/
theorem truncCubeSym_single (x : Free I k) :
    truncCubeSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) 0 x) =
      truncSym a d N x ⊗ₜ 1 ∧
    truncCubeSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) 1 x) =
      1 ⊗ₜ (truncSym a d N x ⊗ₜ 1) ∧
    truncCubeSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) 2 x) =
      1 ⊗ₜ (1 ⊗ₜ truncSym a d N x) := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [truncCubeSym, tensorPowerLift_single]; rfl

variable {a d N}

variable [IsSymmetrisedCartan a d]

/-- The flip of the square. -/
theorem truncSquare_flip (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncSquare a d N (HAdic.flip u) = tensorFlip (TruncScalar k N) (truncSquare a d N u) := by
  rw [truncSquare, HAdic.flip, truncEval_mapAlgHom,
    ← AlgEquiv.coe_toAlgHom (tensorFlip
        (TruncScalar k N) : TruncDouble a d N ≃ₐ[TruncScalar k N] TruncDouble a d N),
        map_truncEval]
  congr 2
  refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
  simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single]
  match i with
  | 0 =>
    change truncSquareSym a d N _ = tensorFlip (TruncScalar k N) (truncSquareSym a d N _)
    rw [(truncSquareSym_single a d N x).1]
    exact (truncSquareSym_single a d N x).2
  | 1 =>
    change truncSquareSym a d N _ = tensorFlip (TruncScalar k N) (truncSquareSym a d N _)
    rw [(truncSquareSym_single a d N x).2]
    exact (truncSquareSym_single a d N x).1

omit [IsSymmetrisedCartan a d] in
/-- A map of the square into the cube placing the legs is the corresponding algebra map. -/
theorem truncCube_placeLegs {g : TruncDouble a d N →ₐ[TruncScalar k N] TruncTriple a d N}
    (σ : Fin 2 ↪ Fin 3)
    (h₀ : ∀ x, g (truncSym a d N x ⊗ₜ 1) =
      truncCubeSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) (σ 0) x))
    (h₁ : ∀ x, g (1 ⊗ₜ truncSym a d N x) =
      truncCubeSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 ↦ Free I k) (σ 1) x))
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncCube a d N (mapAlgHom (placeLegs σ) u) = g (truncSquare a d N u) := by
  rw [truncCube, truncSquare, truncEval_mapAlgHom, map_truncEval]
  congr 2
  refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
  simp only [AlgHom.comp_apply, placeLegs, tensorPowerLift_single]
  match i with
  | 0 => exact (h₀ x).symm.trans (congrArg g (truncSquareSym_single a d N x).1.symm)
  | 1 => exact (h₁ x).symm.trans (congrArg g (truncSquareSym_single a d N x).2.symm)

theorem truncCube_leg12 (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncCube a d N (HAdic.leg12 u) = tensorLeg12 (TruncScalar k N) (truncSquare a d N u) := by
  rw [HAdic.leg12]
  refine truncCube_placeLegs _ (fun x ↦ ?_) (fun x ↦ ?_) u
  · rw [tensorLeg12, Algebra.TensorProduct.map_tmul, map_one]
    exact (truncCubeSym_single a d N x).1.symm
  · rw [tensorLeg12, Algebra.TensorProduct.map_tmul, map_one]
    exact (truncCubeSym_single a d N x).2.1.symm

theorem truncCube_leg13 (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncCube a d N (HAdic.leg13 u) = tensorLeg13 (TruncScalar k N) (truncSquare a d N u) := by
  rw [HAdic.leg13]
  refine truncCube_placeLegs _ (fun x ↦ ?_) (fun x ↦ ?_) u
  · rw [tensorLeg13, Algebra.TensorProduct.map_tmul, map_one]
    exact (truncCubeSym_single a d N x).1.symm
  · rw [tensorLeg13, Algebra.TensorProduct.map_tmul, map_one]
    exact (truncCubeSym_single a d N x).2.2.symm

theorem truncCube_leg23 (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncCube a d N (HAdic.leg23 u) = tensorLeg23 (TruncScalar k N) (truncSquare a d N u) := by
  rw [HAdic.leg23]
  refine truncCube_placeLegs _ (fun x ↦ ?_) (fun x ↦ ?_) u
  · exact (truncCubeSym_single a d N x).2.1.symm
  · exact (truncCubeSym_single a d N x).2.2.symm

omit [IsSymmetrisedCartan a d] in
theorem truncCube_legSeries (u : PowerSeries (Free I k)) :
    truncCube a d N (legSeries 0 u) = truncMk a d N u ⊗ₜ 1 ∧
      truncCube a d N (legSeries 1 u) = 1 ⊗ₜ (truncMk a d N u ⊗ₜ 1) ∧
        truncCube a d N (legSeries 2 u) = 1 ⊗ₜ (1 ⊗ₜ truncMk a d N u) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [truncCube, legSeries, truncEval_mapAlgHom, truncMk_eq_truncEval]
    refine Eq.trans ?_ (map_truncEval (Algebra.TensorProduct.includeLeft
      (R := (TruncScalar k N)) (S := (TruncScalar k N)) (A := (Truncation a d N))
          (B := TruncDouble a d N)) (truncSym a d N) u).symm
    congr 2
    exact AlgHom.ext fun x ↦ (truncCubeSym_single a d N x).1
  · rw [truncCube, legSeries, truncEval_mapAlgHom, truncMk_eq_truncEval]
    refine Eq.trans ?_ (map_truncEval ((Algebra.TensorProduct.includeRight
      (R := (TruncScalar k N)) (A := (Truncation a d N))
          (B := TruncDouble a d N)).comp Algebra.TensorProduct.includeLeft)
      (truncSym a d N) u).symm
    congr 2
    exact AlgHom.ext fun x ↦ (truncCubeSym_single a d N x).2.1
  · rw [truncCube, legSeries, truncEval_mapAlgHom, truncMk_eq_truncEval]
    refine Eq.trans ?_ (map_truncEval ((Algebra.TensorProduct.includeRight
      (R := (TruncScalar k N)) (A := (Truncation a d N))
          (B := TruncDouble a d N)).comp Algebra.TensorProduct.includeRight)
      (truncSym a d N) u).symm
    congr 2
    exact AlgHom.ext fun x ↦ (truncCubeSym_single a d N x).2.2

omit [IsSymmetrisedCartan a d] in
/-- The cube map kills the relations. -/
theorem truncCube_eq_zero {x : PowerSeries (⨂[k] _ : Fin 3, Free I k)}
    (hx : x ∈ relationIdeal d a 3) : truncCube a d N x = 0 := by
  refine truncEval_eq_zero_of_mem_closedSpan _ ?_ hx
  rintro _ ⟨i, r, hr, rfl⟩
  change truncCube a d N (legSeries i r) = 0
  match i with
  | 0 => rw [(truncCube_legSeries r).1, truncMk_rel hr, TensorProduct.zero_tmul]
  | 1 => rw [(truncCube_legSeries r).2.1, truncMk_rel hr]; simp
  | 2 => rw [(truncCube_legSeries r).2.2, truncMk_rel hr]; simp

theorem truncCube_comulFirst (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncCube a d N (HAdic.extend (comulFirst (comul d)) u) =
      TensorProduct.assoc (TruncScalar k N) (Truncation a d N) (Truncation a d N)
          (Truncation a d N) ((Coalgebra.comul (R := (TruncScalar k N)) (A :=
          (Truncation a d N))).rTensor (Truncation a d N)
        (truncSquare a d N u)) := by
  let g : TruncDouble a d N →ₐ[TruncScalar k N] TruncTriple a d N :=
    (Algebra.TensorProduct.assoc (TruncScalar k N) (TruncScalar k N) (TruncScalar k N)
        (Truncation a d N) (Truncation a d N) (Truncation a d N)).toAlgHom.comp
      (Algebra.TensorProduct.map (truncComul a d N) (AlgHom.id (TruncScalar k N)
          (Truncation a d N)))
  change _ = g (truncSquare a d N u)
  rw [truncCube, truncEval_extend, truncSquare, map_truncEval]
  congr 2
  refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
  match i with
  | 0 =>
    change truncCube a d N (comulFirst (comul d) (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 0 x)) = g (truncSquareSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 x))
    rw [(truncSquareSym_single a d N x).1, comulFirst, tensorPowerLift_single]
    change truncCube a d N (mapAlgHom (placeLegs ⟨![0, 1], by decide⟩) (comul d x)) = _
    rw [← HAdic.leg12, truncCube_leg12, ← truncComul_sym]
    simp only [g, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, map_one]
    induction truncComul a d N (truncSym a d N x) using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [tensorLeg12]
    | add p q hp hq => simp [TensorProduct.add_tmul, hp, hq]
  | 1 =>
    change truncCube a d N (comulFirst (comul d) (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 1 x)) = g (truncSquareSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1 x))
    rw [(truncSquareSym_single a d N x).2, comulFirst, tensorPowerLift_single]
    change truncCube a d N (legSeries 2 (PowerSeries.C x)) = _
    rw [(truncCube_legSeries _).2.2]
    simp [g, Algebra.TensorProduct.one_def]
    rfl

theorem truncCube_comulSecond (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    truncCube a d N (HAdic.extend (comulSecond (comul d)) u) =
      (Coalgebra.comul (R := (TruncScalar k N)) (A := (Truncation a d N))).lTensor
          (Truncation a d N) (truncSquare a d N u) := by
  let g : TruncDouble a d N →ₐ[TruncScalar k N] TruncTriple a d N :=
    Algebra.TensorProduct.map (AlgHom.id (TruncScalar k N) (Truncation a d N)) (truncComul a d N)
  change _ = g (truncSquare a d N u)
  rw [truncCube, truncEval_extend, truncSquare, map_truncEval]
  congr 2
  refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun x ↦ ?_
  match i with
  | 0 =>
    change truncCube a d N (comulSecond (comul d) (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 0 x)) = g (truncSquareSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 x))
    rw [(truncSquareSym_single a d N x).1, comulSecond, tensorPowerLift_single]
    change truncCube a d N (legSeries 0 (PowerSeries.C x)) = _
    rw [(truncCube_legSeries _).1]
    simp [g]
    rfl
  | 1 =>
    change truncCube a d N (comulSecond (comul d) (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 ↦ Free I k) 1 x)) = g (truncSquareSym a d N
        (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1 x))
    rw [(truncSquareSym_single a d N x).2, comulSecond, tensorPowerLift_single]
    change truncCube a d N (mapAlgHom (placeLegs ⟨![1, 2], by decide⟩) (comul d x)) = _
    rw [← HAdic.leg23, truncCube_leg23, ← truncComul_sym]
    simp [g, tensorLeg23]

end Cube

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- Standard data give a symmetrised Cartan matrix. -/
theorem IsStandardData.isSymmetrisedCartan (h : IsStandardData D d w) :
    IsSymmetrisedCartan D.a d :=
  ⟨symmetrizes_scaling h, D.a_self, fun _ _ hij ↦ D.a_nonpos hij⟩

variable (N : ℕ)

/-- The R-matrix of the truncation. -/
def truncR (h : IsStandardData D d w) :
    Truncation D.a d N ⊗[TruncScalar k N] Truncation D.a d N :=
  truncSquare D.a d N (rMatrixSeries D d w h)

/-- The inverse R-matrix of the truncation. -/
def truncRInv (h : IsStandardData D d w) :
    Truncation D.a d N ⊗[TruncScalar k N] Truncation D.a d N :=
  truncSquare D.a d N (rMatrixInvSeries D d w h)

theorem truncRInv_mul_truncR (h : IsStandardData D d w) :
    truncRInv N h * truncR N h = 1 ∧ truncR N h * truncRInv N h = 1 := by
  simp only [truncR, truncRInv, ← map_mul, (rMatrixInvSeries_mul_rMatrixSeries D d w h).1,
    (rMatrixInvSeries_mul_rMatrixSeries D d w h).2, map_one, and_self]

/-- The class of `R = D Θ⁻¹` is a universal R-matrix of the truncation. -/
theorem isUniversalRMatrix_truncR [IsSymmetrisedCartan D.a d] (h : IsStandardData D d w) :
    IsUniversalRMatrix (truncR N h) := by
  have hR := IsStandardRMatrix.isUniversalRMatrix h.isFiniteType (isStandardRMatrix_rMatrixSeries h)
  refine ⟨⟨⟨_, truncRInv N h, (truncRInv_mul_truncR N h).2, (truncRInv_mul_truncR N h).1⟩, rfl⟩,
    fun x ↦ ?_, ?_, ?_⟩
  · change tensorFlip (TruncScalar k N) (truncComul D.a d N x) * truncR N h =
      truncR N h * truncComul D.a d N x
    have hx : x ∈ Algebra.adjoin (TruncScalar k N)
        (Set.range fun z ↦ truncSym D.a d N (FreeAlgebra.ι k z)) :=
      adjoin_truncSym D.a d N ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      simp only [truncComul_sym]
      rw [← truncSquare_flip, truncR, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      exact truncSquare_eq_zero (hR.flip_comul_mul _)
    | algebraMap r => rw [AlgHom.commutes, AlgEquiv.commutes, Algebra.commutes]
    | add y z _ _ hy hz => rw [map_add, map_add, add_mul, hy, hz, mul_add]
    | mul y z _ _ hy hz => rw [map_mul, map_mul, mul_assoc, hz, ← mul_assoc, hy, mul_assoc]
  · rw [truncR, ← truncCube_comulFirst, ← truncCube_leg13, ← truncCube_leg23, ← map_mul,
      ← sub_eq_zero, ← map_sub]
    exact truncCube_eq_zero hR.comul_first
  · rw [truncR, ← truncCube_comulSecond, ← truncCube_leg13, ← truncCube_leg12, ← map_mul,
      ← sub_eq_zero, ← map_sub]
    exact truncCube_eq_zero hR.comul_second

end Canon.FormalQuantumGroup

end
