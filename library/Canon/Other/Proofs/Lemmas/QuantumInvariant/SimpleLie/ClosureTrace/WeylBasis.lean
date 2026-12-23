import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GenericImage
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericWeylModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.PiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.Uniqueness

/-!
# The R-matrix of Weyl modules in the lattice bases

At the parameter `exp (ℏ / 2)` over Laurent series the Weyl modules have bases in which the
generators act by the matrices of the lattice representations of the same weights. In these bases
the action of the universal R-matrix is the matrix of the R-matrix series: both exchange the
comultiplication and they agree on the highest weight vectors.

## Main results

* `Canon.FormalQuantumGroup.exists_weylBasis`
* `Canon.FormalQuantumGroup.toMatrix_isRMatrixAction`
-/

noncomputable section

open Matrix TensorProduct

namespace Canon.FormalQuantumGroup

open LusztigSpecialisation

variable {I : Type*} {k : Type} [Field k] [Algebra ℚ k] [CharZero k] {D : CartanDatum I}
  {d : I → kˣ} {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j)) {g : J → I → ℕ} {tops : ∀ j, Fin (size j)}
  (hΛ : ∀ j, IsSimpleLattice (Λ j) (fun i => (g j i : ℤ)) (tops j))

attribute [local instance] charZero_laurentSeries

/-- A basis of the product of the Weyl modules in which the generators have the matrices of the
sum of the lattice representations. -/
structure IsLatticeBasis (b : Module.Basis (Σ j, Fin (size j)) (LaurentSeries k)
    (∀ j, WeylModule D (genericParam k) (g j))) : Prop where
  /-- The vectors are weight vectors. -/
  mem_weightSpace : ∀ x, b x ∈
    LusztigSpecialisation.weightSpace D (genericParam k) _ (sumWeight Λ x)
  /-- Each vector lies in the factor of its colour. -/
  apply_of_ne : ∀ x l, l ≠ x.1 → b x l = 0
  /-- The matrices of `E i`. -/
  toMatrix_E : ∀ i, LinearMap.toMatrix b b
    (genericAction D (evalLaurent_genericParam_injective k) _ (QuantumGroup.E i)) =
      sumRep Λ (QuantumGroup.E i)
  /-- The matrices of `F i`. -/
  toMatrix_F : ∀ i, LinearMap.toMatrix b b
    (genericAction D (evalLaurent_genericParam_injective k) _ (QuantumGroup.F i)) =
      sumRep Λ (QuantumGroup.F i)
  /-- The matrices of `K γ`. -/
  toMatrix_K : ∀ γ, LinearMap.toMatrix b b
    (genericAction D (evalLaurent_genericParam_injective k) _ (QuantumGroup.K γ)) =
      sumRep Λ (QuantumGroup.K γ)

include hΛ in
/-- The product of the Weyl modules has a lattice basis. -/
theorem exists_weylBasis (hD : D.IsFiniteType) :
    ∃ b : Module.Basis (Σ j, Fin (size j)) (LaurentSeries k)
      (∀ j, WeylModule D (genericParam k) (g j)), IsLatticeBasis Λ b := by
  classical
  have hζ := evalLaurent_genericParam_injective k
  choose eΛ heΛ _ using hΛ
  choose eW heW _ using fun j => exists_equiv_dominantModule hζ (g j) hD
  let φ := fun j => (eW j).symm.trans (eΛ j)
  have hφ : ∀ j x v, φ j (fieldHom D hζ x • v) = (Λ j).rep x *ᵥ φ j v := fun j x v => by
    have e : (eW j).symm (fieldHom D hζ x • v) = x • (eW j).symm v :=
      (eW j).symm_apply_eq.2 (by rw [heW, LinearEquiv.apply_symm_apply])
    simp [φ, e, heΛ]
  let Φ : (∀ j, WeylModule D (genericParam k) (g j)) ≃ₗ[LaurentSeries k]
      ((Σ j, Fin (size j)) → LaurentSeries k) :=
    (LinearEquiv.piCongrRight φ).trans
      (LinearEquiv.piCurry (LaurentSeries k) fun j (_ : Fin (size j)) => LaurentSeries k).symm
  have hΦ : ∀ v x, Φ v x = φ x.1 (v x.1) x.2 := fun v x => rfl
  let b := Module.Basis.ofEquivFun Φ
  have hact : ∀ x v, Φ (fieldHom D hζ x • v) = sumRep Λ x *ᵥ Φ v := fun x v => funext fun y => by
    obtain ⟨j, a⟩ := y
    rw [hΦ, Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp only [sumRep_apply, Matrix.blockDiagonal'_apply_eq, hΦ, Pi.smul_apply, hφ,
        Matrix.mulVec, dotProduct]
    · intro l _ hl
      simp [sumRep_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hl.symm]
    · simp
  have hmat : ∀ (x : QuantumGroup D.rootLattice (genericParam k)) (y : GenericQuantumGroup D),
      fieldHom D hζ x = LusztigSpecialisation.genericHom D hζ y →
        LinearMap.toMatrix b b (genericAction D hζ _ y) = sumRep Λ x := fun x y e =>
    Matrix.ext fun z t => by
      rw [LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply, genericAction_apply, ← e,
        hact, Matrix.mulVec, dotProduct, Finset.sum_eq_single t]
      · simp [b]
      · intro u _ hu
        simp [b, hu]
      · simp
  have := Module.Finite.of_basis b
  refine ⟨b, ⟨fun x => mem_weightSpace_of_K_smul hζ
    (isTypeOne_pi fun j => isTypeOne_weylModule D _ _) fun i => ?_,
    fun x l hl => (φ l).injective (funext fun c => ?_),
    fun i => hmat _ _ (fieldHom_E hζ i), fun i => hmat _ _ (fieldHom_F hζ i),
    fun γ => hmat _ _ (fieldHom_K hζ γ)⟩⟩
  swap
  · rw [map_zero, Pi.zero_apply, ← hΦ (b x) ⟨l, c⟩]
    obtain ⟨j, a⟩ := x
    simp [b, hl]
  refine Φ.injective (funext fun y => ?_)
  rw [← genericAction_K hζ, genericAction_apply, ← fieldHom_K hζ, hact, sumRep_K,
    Matrix.mulVec_diagonal, map_smul, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne y x with rfl | hy
  · simp [D.weightPairing_single, zpow_mul]
  · simp [b, hy]

variable [Fintype I] [DecidableEq I] {w : List I}

include hΛ in
/-- In a lattice basis the action of the universal R-matrix has the matrix of the R-matrix
series, the left factor in the second place. -/
theorem toMatrix_isRMatrixAction (h : IsStandardData D d w)
    {b : Module.Basis (Σ j, Fin (size j)) (LaurentSeries k)
      (∀ j, WeylModule D (genericParam k) (g j))} (hb : IsLatticeBasis Λ b) {word : List I}
    {R : (∀ j, WeylModule D (genericParam k) (g j)) ⊗[LaurentSeries k]
        (∀ j, WeylModule D (genericParam k) (g j)) →ₗ[LaurentSeries k]
      (∀ j, WeylModule D (genericParam k) (g j)) ⊗[LaurentSeries k]
        (∀ j, WeylModule D (genericParam k) (g j))}
    (hR : IsRMatrixAction D (genericParam k) (laurentParam ((D.weightDenominator : k)⁻¹)) word
      (∀ j, WeylModule D (genericParam k) (g j)) (∀ j, WeylModule D (genericParam k) (g j)) R)
    (a' a : (Σ j, Fin (size j)) × Σ j, Fin (size j)) :
    LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) R a' a =
      rValue Λ h ![a'.2, a'.1] ![a.2, a.1] := by
  classical
  have hζ := evalLaurent_genericParam_injective k
  have hD := h.isFiniteType
  have := Module.Finite.of_basis b
  obtain ⟨hs, hword, hV, -, -⟩ := id hR
  obtain ⟨R₀, hR₀, -, hex⟩ := exists_isRMatrixAction hζ hD hs hword hV hV
  obtain rfl := hR.eq_of_isFiniteType hD hR₀
  set B := b.tensorProduct b
  let e : (Fin 2 → Σ j, Fin (size j)) ≃ (Σ j, Fin (size j)) × (Σ j, Fin (size j)) :=
    (piFinTwoEquiv fun _ => Σ j, Fin (size j)).trans (Equiv.prodComm _ _)
  have he : ∀ z, e z = (z 1, z 0) := fun z => rfl
  let T := fun A : Module.End (LaurentSeries k) ((∀ j, WeylModule D (genericParam k) (g j))
      ⊗[LaurentSeries k] ∀ j, WeylModule D (genericParam k) (g j)) =>
    (LinearMap.toMatrix B B A).submatrix e e
  have hmul : ∀ A A', T (A ∘ₗ A') = T A * T A' := fun A A' => by
    simp only [T, LinearMap.toMatrix_comp B B B, Matrix.submatrix_mul_equiv]
  have hmap : ∀ (A A' : Module.End (LaurentSeries k) (∀ j, WeylModule D (genericParam k) (g j))),
      T (TensorProduct.map A A') =
        onLeg 0 (LinearMap.toMatrix b b A') * onLeg 1 (LinearMap.toMatrix b b A) := fun A A' =>
    Matrix.ext fun z x => by
      simp only [T, B, Matrix.submatrix_apply, he, LinearMap.toMatrix_apply,
        Module.Basis.tensorProduct_apply, TensorProduct.map_tmul,
        Module.Basis.tensorProduct_repr_tmul_apply, onLeg_mul_onLeg_apply, smul_eq_mul]
  have hadd : ∀ A A', T (A + A') = T A + T A' := fun A A' => by
    simp only [T, map_add]; rfl
  have hM : IsFExchange Λ (T R) := fun i => by
    have e' := congrArg T (hex i).2
    simp only [hmul, hadd, LinearMap.rTensor_def, LinearMap.lTensor_def, hmap, hb.toMatrix_F,
      hb.toMatrix_K, LinearMap.toMatrix_id, map_one, mul_one, one_mul] at e'
    rw [add_comm (onLeg 1 (sumRep Λ (QuantumGroup.F i)))] at e'
    rw [(commute_legMatrix (k := LaurentSeries k) (m := fun _ : Fin 2 => Σ j, Fin (size j))
      (show (1 : Fin 2) ≠ 0 by decide) _ _).eq]
    exact e'
  have key : T R = rValue Λ h := by
    refine hM.eq_of_eqOn_tops Λ hΛ (isFExchange_rValue Λ h) fun z x ⟨j, hj⟩ => ?_
    have hE : ∀ i, genericAction D hζ _ (QuantumGroup.E i) (b (x 1)) = 0 := fun i =>
      b.ext_elem fun y => by
        rw [← LinearMap.toMatrix_apply b b, hb.toMatrix_E, hj, sumRep_apply, map_zero,
          Finsupp.zero_apply]
        obtain ⟨l, c⟩ := y
        rcases eq_or_ne l j with rfl | hl
        · rw [Matrix.blockDiagonal'_apply_eq]
          simpa [Matrix.mulVec_single_one] using congrFun ((hΛ l).rep_E_mulVec i) c
        · exact Matrix.blockDiagonal'_apply_ne _ _ _ hl
    rw [rValue_apply_top Λ h hΛ (fun j i => Int.natCast_nonneg _) (Or.inl ⟨j, hj⟩)]
    simp only [T, Matrix.submatrix_apply, LinearMap.toMatrix_apply, he, B,
      Module.Basis.tensorProduct_apply, hR.apply_of_highest hζ hD (hb.mem_weightSpace _) hE
        (hb.mem_weightSpace (x 0)), map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hzx : z = x
    · subst hzx
      simp [D.weightExponent_comm (sumWeight Λ (z 0))]
    · rw [if_neg hzx]
      rcases not_and_or.1 fun hh : z 0 = x 0 ∧ z 1 = x 1 =>
          hzx (funext (Fin.forall_fin_two.2 hh)) with h' | h' <;> simp [Ne.symm h']
  rw [← key]
  rfl

end Canon.FormalQuantumGroup

end
