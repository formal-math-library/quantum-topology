import Canon.Published.Hopf.Comatrix
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests of comatrices
-/

namespace Published.Hopf

open Coalgebra TensorProduct

section Comodule

variable {R C D M ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid D] [Module R D] [Coalgebra R D] [AddCommMonoid M] [Module R M] [Fintype ι]

/-- In a basis, the coaction is given by the matrix of coefficients. -/
theorem coact_basis (P : RightComodule R C M) (b : Module.Basis ι R M) (j : ι) :
    P.coact (b j) = ∑ i, b i ⊗ₜ[R] coefficientMatrix P b i j := by
  have h : ∀ t : M ⊗[R] C,
      t = ∑ i, b i ⊗ₜ[R] TensorProduct.lid R C ((b.coord i).rTensor C t) := by
    intro t
    induction t with
    | zero => simp
    | tmul m c =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul, b.sum_repr]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
  exact h (P.coact (b j))

/-- The coefficients in `M ⊗ N` of the vectors of a basis of `M` are unique. -/
theorem sum_basis_tmul_injective {N : Type*} [AddCommMonoid N] [Module R N]
    (b : Module.Basis ι R M) {x y : ι → N} (h : ∑ i, b i ⊗ₜ[R] x i = ∑ i, b i ⊗ₜ[R] y i) :
    x = y := by
  classical
  funext k
  have h' := congrArg (fun t => TensorProduct.lid R N ((b.coord k).rTensor N t)) h
  simpa [map_sum, Finsupp.single_apply, ite_smul] using h'

/-- The matrix of coefficients is the only matrix that gives the coaction in the basis. -/
theorem coefficientMatrix_eq_iff (P : RightComodule R C M) (b : Module.Basis ι R M)
    (X : Matrix ι ι C) :
    coefficientMatrix P b = X ↔ ∀ j, P.coact (b j) = ∑ i, b i ⊗ₜ[R] X i j := by
  refine ⟨fun h j => h ▸ coact_basis P b j, fun h => ?_⟩
  ext i j
  exact congrFun (sum_basis_tmul_injective b (x := fun i => coefficientMatrix P b i j)
    (y := fun i => X i j) ((coact_basis P b j).symm.trans (h j))) i

/-- The comultiplication of a coalgebra in a basis is given by the matrix of coefficients of the
regular comodule. -/
theorem comul_basis (b : Module.Basis ι R C) (j : ι) :
    comul (b j) = ∑ i, b i ⊗ₜ[R] coefficientMatrix (RightComodule.self R C) b i j :=
  coact_basis (RightComodule.self R C) b j

variable [DecidableEq ι]

/-- The matrix of coefficients of a comodule is a comatrix. -/
theorem isComatrix_coefficientMatrix (P : RightComodule R C M) (b : Module.Basis ι R M) :
    IsComatrix R (coefficientMatrix P b) where
  comul_apply i j := by
    have h := LinearMap.congr_fun P.coassoc (b j)
    simp only [LinearMap.comp_apply, coact_basis P b, map_sum, LinearMap.rTensor_tmul,
      LinearMap.lTensor_tmul, TensorProduct.sum_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul] at h
    rw [Finset.sum_comm] at h
    simp only [← TensorProduct.tmul_sum] at h
    exact (congrFun (sum_basis_tmul_injective b (x := fun i => ∑ k, _)
      (y := fun i => comul (coefficientMatrix P b i j)) h) i).symm
  map_counit := by
    ext i j
    have h := LinearMap.congr_fun P.coact_counit (b j)
    simp only [LinearMap.comp_apply, coact_basis P b, map_sum, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.id_apply] at h
    have h' := congrArg (b.repr · i) h
    simpa [Finsupp.single_apply, Matrix.one_apply, eq_comm] using h'

/-- Every comatrix is the matrix of coefficients of a comodule in a basis. -/
theorem exists_coefficientMatrix_eq {X : Matrix ι ι C} (hX : IsComatrix R X) :
    ∃ P : RightComodule R C (ι → R), coefficientMatrix P (Pi.basisFun R ι) = X := by
  let ρ : (ι → R) →ₗ[R] (ι → R) ⊗[R] C :=
    (Pi.basisFun R ι).constr R fun j => ∑ i, Pi.basisFun R ι i ⊗ₜ[R] X i j
  have hρ (j : ι) : ρ (Pi.basisFun R ι j) = ∑ i, Pi.basisFun R ι i ⊗ₜ[R] X i j :=
    (Pi.basisFun R ι).constr_basis R _ j
  refine ⟨⟨ρ, (Pi.basisFun R ι).ext fun j => ?_, (Pi.basisFun R ι).ext fun j => ?_⟩,
    (coefficientMatrix_eq_iff _ _ _).mpr hρ⟩
  · simp only [LinearMap.comp_apply, hρ, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.sum_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, hX.comul_apply,
      TensorProduct.tmul_sum]
    exact Finset.sum_comm
  · have hε (i : ι) : counit (R := R) (X i j) = (1 : Matrix ι ι R) i j :=
      congrFun (congrFun hX.map_counit i) j
    simp only [LinearMap.comp_apply, hρ, map_sum, LinearMap.lTensor_tmul, hε, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, LinearMap.id_apply]

/-- The image of a comatrix under a homomorphism of coalgebras is a comatrix. -/
theorem IsComatrix.map {X : Matrix ι ι C} (hX : IsComatrix R X) (f : C →ₗc[R] D) :
    IsComatrix R (X.map f) where
  comul_apply i j := by
    rw [Matrix.map_apply, ← CoalgHomClass.map_comp_comul_apply, hX.comul_apply]
    simp
  map_counit := by
    ext i j
    simpa using congrFun (congrFun hX.map_counit i) j

/-- A matrix of size one is a comatrix exactly when its entry is group-like. -/
theorem isComatrix_fin_one_iff (g : C) : IsComatrix R !![g] ↔ IsGroupLikeElem R g := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨fun i j => ?_, ?_⟩⟩
  · simpa using congrFun (congrFun h.map_counit 0) 0
  · simpa using h.comul_apply 0 0
  · fin_cases i; fin_cases j
    simpa using h.comul_eq_tmul_self
  · ext i j
    fin_cases i; fin_cases j
    simpa using h.counit_eq_one

/-- A diagonal matrix of group-like elements is a comatrix. -/
theorem isComatrix_diagonal (g : ι → GroupLike R C) :
    IsComatrix R (Matrix.diagonal fun i => (g i : C)) where
  comul_apply i j := by
    rcases eq_or_ne i j with rfl | h
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [Matrix.diagonal_apply_ne _ hk.symm])
        (by simp)]
      simp
    · rw [Matrix.diagonal_apply_ne _ h, map_zero, Finset.sum_eq_zero]
      intro k _
      rcases eq_or_ne i k with rfl | hk
      · rw [Matrix.diagonal_apply_ne _ h, TensorProduct.tmul_zero]
      · rw [Matrix.diagonal_apply_ne _ hk, TensorProduct.zero_tmul]
  map_counit := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]

/-- The zero matrix is not a comatrix, unless it is empty or the ring is trivial. -/
theorem not_isComatrix_zero [Nontrivial R] [Nonempty ι] : ¬ IsComatrix R (0 : Matrix ι ι C) := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  simpa using congrFun (congrFun h.map_counit i) i

end Comodule

section Examples

/-- The zero matrix over the coalgebra `ℤ` is not a comatrix: its counit is zero. -/
theorem not_isComatrix_zero_int : ¬ IsComatrix ℤ (0 : Matrix (Fin 1) (Fin 1) ℤ) :=
  not_isComatrix_zero

/-- The element `(2, -1)` of the coalgebra `ℤ × ℤ` has counit `1`, but it is not group-like, so it is
not a comatrix of size one. -/
theorem not_isComatrix_two_neg_one : ¬ IsComatrix ℤ !![((2, -1) : ℤ × ℤ)] := by
  intro h
  have h1 := congrArg (TensorProduct.lift (((LinearMap.mul ℤ ℤ).compl₂ (LinearMap.fst ℤ ℤ ℤ)) ∘ₗ
    LinearMap.fst ℤ ℤ ℤ)) (h.comul_apply 0 0)
  simp at h1

/-- The basis `(1, 0)`, `(1, 1)` of `ℤ × ℤ`. -/
noncomputable def shearBasis : Module.Basis (Fin 2) ℤ (ℤ × ℤ) :=
  Module.Basis.ofEquivFun
    { toFun p := ![p.1 - p.2, p.2]
      invFun v := (v 0 + v 1, v 1)
      map_add' p q := by ext i; fin_cases i <;> simp; ring
      map_smul' c p := by ext i; fin_cases i <;> simp; ring
      left_inv p := by simp
      right_inv v := by ext i; fin_cases i <;> simp }

/-- The matrix of the comultiplication of the coalgebra `ℤ × ℤ` in the basis `(1, 0)`, `(1, 1)`. -/
theorem coefficientMatrix_shearBasis :
    coefficientMatrix (RightComodule.self ℤ (ℤ × ℤ)) shearBasis =
      !![(1, 0), (1, -1); 0, (0, 1)] := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [coefficientMatrix, shearBasis, RightComodule.matrixElement, RightComodule.self,
      Pi.single_apply]

end Examples

section SkewPrimitive

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- An upper triangular matrix of size two with group-like elements on the diagonal is a comatrix
exactly when its other entry is skew-primitive. -/
theorem isComatrix_fin_two_iff (g h : GroupLike R C) (x : C) :
    IsComatrix R !![(g : C), x; 0, (h : C)] ↔ IsSkewPrimitiveElem R g h x := by
  refine ⟨fun H => by simpa [IsSkewPrimitiveElem] using H.comul_apply 0 1,
    fun hx => ⟨fun i j => ?_, ?_⟩⟩
  · have hx' : comul (R := R) x = (g : C) ⊗ₜ[R] x + x ⊗ₜ[R] (h : C) := hx
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hx'
    · simp
    · simp
  · have hx' : comul (R := R) x = (g : C) ⊗ₜ[R] x + x ⊗ₜ[R] (h : C) := hx
    have hε : counit (R := R) x = 0 := by
      have h1 := congrArg (fun t => counit (R := R) (TensorProduct.rid R C t))
        ((lTensor_counit_comul (R := R) x).symm.trans
          (congrArg ((counit (R := R) (A := C)).lTensor C) hx'))
      simpa using h1
    ext i j
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hε
    · simp
    · simp

end SkewPrimitive

section HopfAlgebra

variable {R H ι : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [Fintype ι]
  [DecidableEq ι]

/-- A comatrix over a Hopf algebra is invertible, and the antipode gives its inverse. -/
theorem IsComatrix.mul_map_antipode {X : Matrix ι ι H} (hX : IsComatrix R X) :
    X * X.map (HopfAlgebra.antipode R) = 1 := by
  ext i j
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) (X i j)
  rw [hX.comul_apply] at h
  have hε : counit (R := R) (X i j) = (1 : Matrix ι ι R) i j :=
    congrFun (congrFun hX.map_counit i) j
  rw [hε] at h
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h

/-- A comatrix over a Hopf algebra is invertible, and the antipode gives its inverse. -/
theorem IsComatrix.map_antipode_mul {X : Matrix ι ι H} (hX : IsComatrix R X) :
    X.map (HopfAlgebra.antipode R) * X = 1 := by
  ext i j
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) (X i j)
  rw [hX.comul_apply] at h
  have hε : counit (R := R) (X i j) = (1 : Matrix ι ι R) i j :=
    congrFun (congrFun hX.map_counit i) j
  rw [hε] at h
  simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h

end HopfAlgebra

end Published.Hopf
