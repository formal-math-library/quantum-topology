import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Braiding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule

/-!
# Coloured numbers in modules of type one

On a finite-dimensional module of type one the swap after the R-matrix satisfies the braid
relation at every parameter, being natural and satisfying the hexagon. So a coloured closed braid
has a number for all colours that are finite-dimensional modules of type one.

## Main results

* `Canon.LusztigSpecialisation.yangBaxter_rMatrixOperator`
* `Canon.LusztigSpecialisation.exists_braidHom_rMatrixOperator`
* `Canon.LusztigSpecialisation.exists_isColouredInvariant_of_isTypeOne`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I} {W : Type} [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W]

omit [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W] [FiniteDimensional k W] in
/-- The swap after the R-matrix satisfies the braid relation on an object of type one. -/
theorem yangBaxter_rMatrixCommutor (hD : D.IsFiniteType) (hw : D.IsLongestWord word)
    (hs : s ^ D.weightDenominator = ζ) {X : FinDimModule k (LusztigSpecialisation D ζ)}
    (hX : IsTypeOne D ζ X) :
    let c : Module.End k (X ⊗[k] X) := rMatrixCommutor word s hX hX
    c.rTensor X * (TensorProduct.assoc k X X X).symm.conj (c.lTensor X) * c.rTensor X =
      (TensorProduct.assoc k X X X).symm.conj (c.lTensor X) * c.rTensor X *
        (TensorProduct.assoc k X X X).symm.conj (c.lTensor X) := by
  intro c
  -- the crossing of one strand with two
  let C : X ⊗[k] (X ⊗[k] X) →ₗ[k] (X ⊗[k] X) ⊗[k] X :=
    rMatrixCommutor (Y := (X ⊗ X : FinDimModule k _)) word s hX (isTypeOne_tensor hX hX)
  set c₂ := (TensorProduct.assoc k X X X).symm.conj (c.lTensor X) with hc₂
  have hC : ∀ t, C (TensorProduct.assoc k X X X t) = c₂ (c.rTensor X t) := fun t => by
    have h : TensorProduct.assoc k X X X (C (TensorProduct.assoc k X X X t)) =
        c.lTensor X (TensorProduct.assoc k X X X (c.rTensor X
          ((TensorProduct.assoc k X X X).symm (TensorProduct.assoc k X X X t)))) :=
      rMatrixCommutor_tensor_right hD hw hX hX hs hX (TensorProduct.assoc k X X X t)
    rw [LinearEquiv.symm_apply_apply] at h
    rw [hc₂, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, ← h,
      LinearEquiv.symm_apply_apply]
  -- which is natural in the two
  have hnat : ∀ u, C (c.lTensor X u) = c.rTensor X (C u) := fun u => by
    have h := LinearMap.congr_fun (rMatrixOperator_naturality (s := s) hD hw hX
      (isTypeOne_tensor (X := X) (Y := X) hX hX) hX (isTypeOne_tensor (X := X) (Y := X) hX hX)
      (𝟙 X) (rMatrixModuleIso hD hw hX hX hs).hom) u
    refine (congrArg (TensorProduct.comm k X (X ⊗[k] X)) h).trans ?_
    show TensorProduct.comm k X (X ⊗[k] X) (TensorProduct.map LinearMap.id c
        (rMatrixOperator (W := (X ⊗ X : FinDimModule k _)) word s hX (isTypeOne_tensor hX hX) u)) =
      c.rTensor X (TensorProduct.comm k X (X ⊗[k] X)
        (rMatrixOperator (W := (X ⊗ X : FinDimModule k _)) word s hX (isTypeOne_tensor hX hX) u))
    generalize rMatrixOperator (W := (X ⊗ X : FinDimModule k _)) word s hX
      (isTypeOne_tensor hX hX) u = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  refine LinearMap.ext fun t => ?_
  have h : ∀ v, C (c.lTensor X (TensorProduct.assoc k X X X v)) = c₂ (c.rTensor X (c₂ v)) :=
    fun v => by
      rw [← hC, hc₂, LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
  simp only [Module.End.mul_apply]
  rw [← h, hnat, hC]

/-- The swap after the R-matrix satisfies the braid relation on a module of type one. -/
theorem yangBaxter_rMatrixOperator (hD : D.IsFiniteType) (hw : D.IsLongestWord word)
    (hs : s ^ D.weightDenominator = ζ) (hW : IsTypeOne D ζ W) :
    let c : Module.End k (W ⊗[k] W) :=
      (TensorProduct.comm k W W).toLinearMap ∘ₗ rMatrixOperator word s hW hW
    c.rTensor W * (TensorProduct.assoc k W W W).symm.conj (c.lTensor W) * c.rTensor W =
      (TensorProduct.assoc k W W W).symm.conj (c.lTensor W) * c.rTensor W *
        (TensorProduct.assoc k W W W).symm.conj (c.lTensor W) :=
  yangBaxter_rMatrixCommutor hD hw hs
    (X := FinDimModule.of k (LusztigSpecialisation D ζ) W) hW

/-- The braid groups act on the tensor powers of a module of type one by the R-matrix. -/
theorem exists_braidHom_rMatrixOperator (hD : D.IsFiniteType) (hw : D.IsLongestWord word)
    (hs : s ^ D.weightDenominator = ζ) (hW : IsTypeOne D ζ W) (n : ℕ) :
    ∃ ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, W))ˣ, ∀ i,
      (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, W)) =
        pairMap ((TensorProduct.comm k W W).toLinearMap ∘ₗ rMatrixOperator word s hW hW)
          (EnhancedYangBaxterOperator.left_ne_right i) := by
  let e := LinearEquiv.ofBijective
    ((TensorProduct.comm k W W).toLinearMap ∘ₗ rMatrixOperator word s hW hW)
    ((TensorProduct.comm k W W).bijective.comp (bijective_rMatrixOperator hD hw hW hW))
  refine ⟨BraidGroup.lift
    (fun i => Units.map (pairHom (EnhancedYangBaxterOperator.left_ne_right i))
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e))
    (fun i j h => Units.ext <| by
      apply pairMap_comm <;> simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff] <;> omega)
    (fun i j hij => Units.ext <| by
      have hj : BraidGroup.left j = BraidGroup.right i := by
        ext; simp [BraidGroup.left, BraidGroup.right, hij]
      simp only [Units.val_mul, Units.coe_map]
      convert pairMap_braid _ (yangBaxter_rMatrixOperator hD hw hs hW)
        (EnhancedYangBaxterOperator.left_ne_right i)
        (l := BraidGroup.right j) (by simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]; omega)
        (by simp [BraidGroup.right, Fin.ext_iff]; omega) using 3 <;> simp [pairHom, hj] <;> rfl),
    fun i => ?_⟩
  simp [e]
  rfl

variable {J : Type} [Finite J] {V : J → Type} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)] [∀ j, FiniteDimensional k (V j)]

/-- In finite type every coloured braid has a number in finite-dimensional modules of type one. -/
theorem exists_isColouredInvariant_of_isTypeOne (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) (hV : ∀ j, IsTypeOne D ζ (V j)) {n : ℕ} (β : BraidGroup n)
    (colour : Fin n → J) (hc : ∀ p, colour (BraidGroup.toPerm β p) = colour p) :
    ∃ x, IsColouredInvariant D ζ s V β colour x := by
  obtain ⟨w, hw⟩ := hD.exists_isLongestWord
  have hT := isTypeOne_pi hV
  obtain ⟨ρ, hρ⟩ := exists_braidHom_rMatrixOperator hD hw hs hT n
  exact ⟨_, .of_trace ⟨hD, inferInstance, hV, hc, w, _, ρ,
    isRMatrixAction_rMatrixOperator hD hw hT hT hs, hρ, rfl⟩⟩

end Canon.LusztigSpecialisation

end
