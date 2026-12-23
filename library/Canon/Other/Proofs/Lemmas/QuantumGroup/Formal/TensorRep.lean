import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Separation
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.DrinfeldJimbo
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor products of representations of the quantum group over formal power series

Two representations by series of matrices and a comultiplication which respects the relations give
a representation on the Kronecker product. Its constant term is, for a comultiplication primitive
modulo `ℏ`, the tensor product of the constant terms, so independence of elements on vectors
`u ⊗ v` gives independence of their matrix entries.

## Main definitions and results

* `Canon.FormalQuantumGroup.MatrixRep.tensor`: the representation on a Kronecker product.
* `Canon.FormalQuantumGroup.linearIndependent_entries_of_tensor`: independence of matrix entries.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FormalQuantumGroup

open PowerSeries

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {Λ : Type*} {size : Λ → ℕ}

/-- A Kronecker product of representations kills the relations of the tensor power. -/
theorem extend_kroneckerRep_eq_zero (φ : ∀ l, MatrixRep a d (size l)) {n : ℕ} (l : Fin n → Λ)
    {x : PowerSeries (⨂[k] _ : Fin n, Free I k)} (hx : x ∈ relationIdeal d a n) :
    HAdic.extend (kroneckerRep (fun l ↦ (φ l).action) l) x = 0 := by
  refine HAdic.map_eq_zero_of_mem_closedSpan
    (HAdic.extend (kroneckerRep (fun l ↦ (φ l).action) l)).toRingHom ?_ (fun N m hm ↦ ?_) hx
  · rintro _ ⟨i, r, hr, rfl⟩
    show HAdic.extend _ (legSeries i r) = 0
    rw [HAdic.extend_kroneckerRep_legSeries, (φ (l i)).rel r hr, map_zero]
  · show coeff m (HAdic.extend _ (X ^ N)) = 0
    rw [map_pow, HAdic.extend_X, coeff_X_pow, if_neg (by omega)]

namespace MatrixRep

variable (φ : ∀ l, MatrixRep a d (size l))
  (Δ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k))
  (hΔ : ∀ r, Rel d a r → HAdic.extend Δ r ∈ relationIdeal d a 2)

/-- The representation on the Kronecker product of two members of a family, by a comultiplication
which respects the relations. -/
def tensor (l : Fin 2 → Λ) :
    MatrixRep a d (Fintype.card (∀ i, Fin (size (l i)))) where
  action := (mapAlgHom (Matrix.reindexAlgEquiv k k
    (Fintype.equivFin (∀ i, Fin (size (l i))))).toAlgHom).comp
      ((HAdic.extend (kroneckerRep (fun l ↦ (φ l).action) l)).comp Δ)
  rel r hr := by
    rw [HAdic.extend_map_left, HAdic.extend_extend, extend_kroneckerRep_eq_zero φ l (hΔ r hr),
      map_zero]

end MatrixRep

/-- The constant term of a series `exp (ℏ x)` is `1`, also after a map of coefficients. -/
private theorem constantCoeff_map_expSeries {A B : Type*} [Ring A] [Algebra k A] [Ring B]
    (g : A →+* B) (x : A) : constantCoeff (PowerSeries.map g (expSeries (k := k) x)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map]
  simp [expSeries]

/-- The comultiplication is primitive on the symbols modulo `ℏ`. -/
theorem coeff_zero_comul_symbol (x : I ⊕ I ⊕ I) :
    coeff 0 (comul d (FreeAlgebra.ι k x)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (FreeAlgebra.ι k x) +
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1
          (FreeAlgebra.ι k x) := by
  rcases x with i | i | i <;>
    simp [comul, legSeries, mapAlgHom_apply, freeH, freeE, freeF, kSeries,
      constantCoeff_map_expSeries, -PiTensorProduct.singleAlgHom_apply]

/-- The comultiplication with inverse Cartan factors is primitive on the symbols modulo `ℏ`. -/
theorem coeff_zero_drinfeldJimboComul_symbol (x : I ⊕ I ⊕ I) :
    coeff 0 (drinfeldJimboComul d (FreeAlgebra.ι k x)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (FreeAlgebra.ι k x) +
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1
          (FreeAlgebra.ι k x) := by
  rcases x with i | i | i <;>
    simp [drinfeldJimboComul, legSeries, mapAlgHom_apply, freeH, freeE, freeF, kSeries,
      constantCoeff_map_expSeries, -PiTensorProduct.singleAlgHom_apply]

variable (φ : ∀ l, MatrixRep a d (size l))

/-- The coordinates of a tensor of two columns, indexed as a Kronecker product. -/
def pairColumn (l : Fin 2 → Λ) :
    ((Fin (size (l 0)) → k) ⊗[k] (Fin (size (l 1)) → k)) ≃ₗ[k]
      ((∀ i, Fin (size (l i))) → k) :=
  ((Pi.basisFun k (Fin (size (l 0)))).tensorProduct (Pi.basisFun k (Fin (size (l 1))))).equivFun
    ≪≫ₗ LinearEquiv.funCongrLeft k k (piFinTwoEquiv fun i ↦ Fin (size (l i)))

omit [Algebra ℚ k] in
/-- The column of a pure tensor. -/
@[simp]
theorem pairColumn_tmul (l : Fin 2 → Λ) (u : Fin (size (l 0)) → k) (v : Fin (size (l 1)) → k)
    (x : ∀ i, Fin (size (l i))) : pairColumn l (u ⊗ₜ v) x = u (x 0) * v (x 1) := by
  simp [pairColumn, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]

omit [Algebra ℚ k] in
/-- A matrix placed in one factor of a Kronecker product acts on that factor. -/
theorem piKronecker_single_mulVec (l : Fin 2 → Λ) (i : Fin 2)
    (M : Matrix (Fin (size (l i))) (Fin (size (l i))) k) (w : (∀ j, Fin (size (l j))) → k)
    (x : ∀ j, Fin (size (l j))) :
    (piKronecker k (fun j ↦ Fin (size (l j))) (PiTensorProduct.singleAlgHom (R := k)
      (A := fun j ↦ Matrix (Fin (size (l j))) (Fin (size (l j))) k) i M)).mulVec w x =
      ∑ z, M (x i) z * w (Function.update x i z) := by
  classical
  simp only [Matrix.mulVec, dotProduct, PiTensorProduct.singleAlgHom_apply,
    MonoidHom.mulSingle_apply, piKronecker_tprod]
  refine (Finset.sum_bij_ne_zero (fun y _ _ ↦ y i) (fun y _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_)
  · intro y _ hy y' _ hy' e
    funext j
    rcases eq_or_ne j i with rfl | hj
    · exact e
    · have h : ∀ y : ∀ j, Fin (size (l j)), (∏ j', (Pi.mulSingle i M :
          ∀ j, Matrix (Fin (size (l j))) (Fin (size (l j))) k) j' (x j') (y j')) * w y ≠ 0 →
          x j = y j := fun y hy ↦ by
        by_contra hne
        refine hy (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _)
        rw [Pi.mulSingle_eq_of_ne hj, Matrix.one_apply_ne hne]
      rw [← h y hy, ← h y' hy']
  · intro z _ hz
    refine ⟨Function.update x i z, Finset.mem_univ _, ?_, by simp⟩
    convert hz using 1
    rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  · intro y _ hy
    have hy' : y = Function.update x i (y i) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_of_ne hj]
        by_contra hne
        refine hy (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_) _)
        rw [Pi.mulSingle_eq_of_ne hj, Matrix.one_apply_ne (Ne.symm hne)]
    rw [← hy', Finset.prod_eq_single i
      (fun j _ hj ↦ by rw [Pi.mulSingle_eq_of_ne hj, hy', Function.update_of_ne hj,
        Matrix.one_apply_eq]) (by simp), Pi.mulSingle_eq_same]

/-- Elements independent as operators on vectors `u ⊗ v` of tensor products of constant terms have
independent matrix entries in the constant terms of the tensor representations. -/
theorem linearIndependent_entries_of_tensor
    (Δ : Free I k →ₐ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k))
    (hΔ : ∀ r, Rel d a r → HAdic.extend Δ r ∈ relationIdeal d a 2)
    (hΔ₀ : ∀ x, coeff 0 (Δ (FreeAlgebra.ι k x)) =
      PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 0 (FreeAlgebra.ι k x) +
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) 1
          (FreeAlgebra.ι k x))
    {σ S : Type*} {b : σ → Free I k} (pair : S → Fin 2 → Λ)
    (π : ∀ s, Free I k →ₐ[k]
      Module.End k ((Fin (size (pair s 0)) → k) ⊗[k] (Fin (size (pair s 1)) → k)))
    (hπ : ∀ s x u v, π s (FreeAlgebra.ι k x) (u ⊗ₜ v) =
      (coeff 0 ((φ (pair s 0)).action (FreeAlgebra.ι k x))).mulVec u ⊗ₜ v +
        u ⊗ₜ (coeff 0 ((φ (pair s 1)).action (FreeAlgebra.ι k x))).mulVec v)
    (w : ∀ s, (Fin (size (pair s 0)) → k) ⊗[k] (Fin (size (pair s 1)) → k))
    (hind : LinearIndependent k fun t s ↦ π s (b t) (w s)) :
    LinearIndependent k fun t (e : Σ s, Fin (Fintype.card (∀ i, Fin (size (pair s i)))) ×
        Fin (Fintype.card (∀ i, Fin (size (pair s i))))) ↦
      coeff 0 ((MatrixRep.tensor φ Δ hΔ (pair e.1)).action (b t)) e.2.1 e.2.2 := by
  classical
  let P := fun s ↦ ((Matrix.reindexAlgEquiv k k
    (Fintype.equivFin (∀ i, Fin (size (pair s i))))).symm)
  let C : ∀ s, Free I k →ₐ[k] Matrix (∀ i, Fin (size (pair s i))) (∀ i, Fin (size (pair s i))) k :=
    fun s ↦ (P s).toAlgHom.comp (AlgHom.mk (constantCoeff.comp
      ((MatrixRep.tensor φ Δ hΔ (pair s)).action).toRingHom) fun r ↦ by
        simp [PowerSeries.algebraMap_apply])
  have hCe : ∀ s y, C s y = P s (coeff 0 ((MatrixRep.tensor φ Δ hΔ (pair s)).action y)) :=
    fun s y ↦ by rw [coeff_zero_eq_constantCoeff_apply]; rfl
  have key : ∀ s y, (C s y).mulVecLin ∘ₗ (pairColumn (pair s)).toLinearMap =
      (pairColumn (pair s)).toLinearMap ∘ₗ π s y := by
    intro s y
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      refine LinearMap.ext fun u ↦ ?_
      simp [Algebra.algebraMap_eq_smul_one]
    | add x y hx hy =>
      rw [map_add, map_add, Matrix.mulVecLin_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
    | mul x y hx hy =>
      rw [map_mul, map_mul, Matrix.mulVecLin_mul, LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc,
        hx, LinearMap.comp_assoc, Module.End.mul_eq_comp]
    | grade1 x =>
      refine TensorProduct.ext' fun u v ↦ funext fun z ↦ ?_
      have hC : C s (FreeAlgebra.ι k x) =
          piKronecker k (fun j ↦ Fin (size (pair s j))) (PiTensorProduct.singleAlgHom (R := k)
            (A := fun j ↦ Matrix (Fin (size (pair s j))) (Fin (size (pair s j))) k) 0
            (coeff 0 ((φ (pair s 0)).action (FreeAlgebra.ι k x)))) +
          piKronecker k (fun j ↦ Fin (size (pair s j))) (PiTensorProduct.singleAlgHom (R := k)
            (A := fun j ↦ Matrix (Fin (size (pair s j))) (Fin (size (pair s j))) k) 1
            (coeff 0 ((φ (pair s 1)).action (FreeAlgebra.ι k x)))) := by
        rw [hCe]
        simp only [MatrixRep.tensor, AlgHom.comp_apply, mapAlgHom_apply, coeff_map,
          HAdic.coeff_zero_extend, hΔ₀, map_add]
        simp [P, -PiTensorProduct.singleAlgHom_apply, kroneckerRep, mapAlgHom_apply]
      show (C s (FreeAlgebra.ι k x)).mulVec (pairColumn (pair s) (u ⊗ₜ v)) z =
        pairColumn (pair s) (π s (FreeAlgebra.ι k x) (u ⊗ₜ v)) z
      rw [hC, Matrix.add_mulVec, Pi.add_apply, piKronecker_single_mulVec,
        piKronecker_single_mulVec, hπ, map_add, Pi.add_apply]
      simp [pairColumn_tmul, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc,
        mul_left_comm]
  let L : ((Σ s, Fin (Fintype.card (∀ i, Fin (size (pair s i)))) ×
      Fin (Fintype.card (∀ i, Fin (size (pair s i))))) → k) →ₗ[k]
      ∀ s, (Fin (size (pair s 0)) → k) ⊗[k] (Fin (size (pair s 1)) → k) :=
    LinearMap.pi fun s ↦ (pairColumn (pair s)).symm.toLinearMap ∘ₗ
      ({ toFun := fun g ↦ (P s (Matrix.of fun i j ↦ g ⟨s, i, j⟩)).mulVec
            (pairColumn (pair s) (w s))
         map_add' := fun g g' ↦ by
          rw [← Matrix.add_mulVec, ← map_add]
          exact congrArg (fun M ↦ (P s M).mulVec _) (Matrix.ext fun i j ↦ rfl)
         map_smul' := fun c g ↦ by
          rw [RingHom.id_apply, ← Matrix.smul_mulVec, ← map_smul]
          exact congrArg (fun M ↦ (P s M).mulVec _) (Matrix.ext fun i j ↦ rfl) } :
        ((Σ s, Fin (Fintype.card (∀ i, Fin (size (pair s i)))) ×
          Fin (Fintype.card (∀ i, Fin (size (pair s i))))) → k) →ₗ[k] _)
  refine LinearIndependent.of_comp L ?_
  have he : (fun t s ↦ π s (b t) (w s)) = L ∘ fun t e ↦
      coeff 0 ((MatrixRep.tensor φ Δ hΔ (pair e.1)).action (b t)) e.2.1 e.2.2 := by
    funext t s
    have := LinearMap.congr_fun (key s (b t)) (w s)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.mulVecLin_apply] at this
    show π s (b t) (w s) = (pairColumn (pair s)).symm
      ((P s (Matrix.of fun i j ↦ coeff 0 ((MatrixRep.tensor φ Δ hΔ (pair s)).action (b t)) i
          j)).mulVec
        (pairColumn (pair s) (w s)))
    rw [show (Matrix.of fun i j ↦ coeff 0 ((MatrixRep.tensor φ Δ hΔ (pair s)).action (b t)) i j) =
      coeff 0 ((MatrixRep.tensor φ Δ hΔ (pair s)).action (b t)) from rfl, ← hCe, this,
      LinearEquiv.symm_apply_apply]
  exact he ▸ hind

end Canon.FormalQuantumGroup

end
