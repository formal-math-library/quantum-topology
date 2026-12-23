import Canon.RepresentationTheory.GeometricLanglands.Hitchin.Quantization
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open AlgebraicGeometry PowerSeries TensorProduct

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Hitchin.Quantization

section Trivial

variable (k : Type*) [CommRing k] (G : Type*) [CommGroup G]

/-- Functions on the trivial `Spec k[G]`-torsor over the disc: `P = k[[t]] ⊗ k[G]`. -/
abbrev TrivialTorsor : Type _ := k⟦X⟧ ⊗[k] MonoidAlgebra k G

/-- The coaction `ρ : P → P ⊗ k[G]`, `a ⊗ h ↦ (a ⊗ h₁) ⊗ h₂`. -/
def trivialCoaction : TrivialTorsor k G →ₐ[k⟦X⟧] TrivialTorsor k G ⊗[k] MonoidAlgebra k G :=
  Algebra.TensorProduct.lift
    ((Algebra.TensorProduct.includeLeft :
      TrivialTorsor k G →ₐ[k⟦X⟧] TrivialTorsor k G ⊗[k] MonoidAlgebra k G).comp
        (Algebra.TensorProduct.includeLeft : k⟦X⟧ →ₐ[k⟦X⟧] TrivialTorsor k G))
    ((Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : MonoidAlgebra k G →ₐ[k] TrivialTorsor k G)
      (AlgHom.id k (MonoidAlgebra k G))).comp (Bialgebra.comulAlgHom k (MonoidAlgebra k G)))
    fun _ _ ↦ Commute.all (S := TrivialTorsor k G ⊗[k] MonoidAlgebra k G) _ _

theorem trivialCoaction_tmul_single (a : k⟦X⟧) (g : G) (c : k) :
    trivialCoaction k G (a ⊗ₜ MonoidAlgebra.single g c) =
      (a ⊗ₜ MonoidAlgebra.single g 1) ⊗ₜ MonoidAlgebra.single g c := by
  simp [trivialCoaction]

theorem trivialCoaction_counit :
    (TensorProduct.rid k (TrivialTorsor k G)).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k)).lTensor (TrivialTorsor k G) ∘ₗ
        ((trivialCoaction k G).restrictScalars k).toLinearMap = LinearMap.id := by
  ext a g
  simp [trivialCoaction_tmul_single]

theorem trivialCoaction_coassoc :
    (TensorProduct.assoc k (TrivialTorsor k G) (MonoidAlgebra k G) (MonoidAlgebra k G)).toLinearMap
      ∘ₗ ((trivialCoaction k G).restrictScalars k).toLinearMap.rTensor (MonoidAlgebra k G) ∘ₗ
        ((trivialCoaction k G).restrictScalars k).toLinearMap =
      (Coalgebra.comul (R := k)).lTensor (TrivialTorsor k G) ∘ₗ
        ((trivialCoaction k G).restrictScalars k).toLinearMap := by
  ext a g
  simp [trivialCoaction_tmul_single]

/-- The torsor map `P ⊗_O P → P ⊗ k[G]`, `p ⊗ q ↦ (p ⊗ 1) ρ(q)`. -/
abbrev trivialGalois :
    TrivialTorsor k G ⊗[k⟦X⟧] TrivialTorsor k G →ₐ[k⟦X⟧]
      TrivialTorsor k G ⊗[k] MonoidAlgebra k G :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft (trivialCoaction k G)
    fun _ _ ↦ Commute.all (S := TrivialTorsor k G ⊗[k] MonoidAlgebra k G) _ _

/-- The group element `g ↦ (1 ⊗ g⁻¹) ⊗ (1 ⊗ g)` of `P ⊗_O P`. -/
def trivialGaloisInvGen : G →* TrivialTorsor k G ⊗[k⟦X⟧] TrivialTorsor k G where
  toFun g := ((1 : k⟦X⟧) ⊗ₜ MonoidAlgebra.single g⁻¹ (1 : k)) ⊗ₜ
    ((1 : k⟦X⟧) ⊗ₜ MonoidAlgebra.single g (1 : k))
  map_one' := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
  map_mul' g h := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, mul_one,
      mul_inv]

/-- The inverse `P ⊗ k[G] → P ⊗_O P`, `p ⊗ g ↦ (p (1 ⊗ g⁻¹)) ⊗ (1 ⊗ g)`. -/
def trivialGaloisInv :
    TrivialTorsor k G ⊗[k] MonoidAlgebra k G →ₐ[k⟦X⟧]
      TrivialTorsor k G ⊗[k⟦X⟧] TrivialTorsor k G :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (MonoidAlgebra.lift k (TrivialTorsor k G ⊗[k⟦X⟧] TrivialTorsor k G) G
      (trivialGaloisInvGen k G))
    fun _ _ ↦ Commute.all (S := TrivialTorsor k G ⊗[k⟦X⟧] TrivialTorsor k G) _ _

theorem trivialGalois_comp_inv :
    (trivialGalois k G).comp (trivialGaloisInv k G) = AlgHom.id _ _ := by
  ext <;> simp [trivialGaloisInv, trivialGaloisInvGen, Algebra.TensorProduct.one_def,
    MonoidAlgebra.one_def, trivialCoaction_tmul_single]

theorem trivialGaloisInv_comp :
    (trivialGaloisInv k G).comp (trivialGalois k G) = AlgHom.id _ _ := by
  ext <;> simp [trivialGaloisInv, trivialGaloisInvGen, Algebra.TensorProduct.one_def,
    MonoidAlgebra.one_def, trivialCoaction_tmul_single]

theorem trivialGalois_bijective : Function.Bijective (trivialGalois k G) :=
  Function.bijective_iff_has_inverse.mpr ⟨trivialGaloisInv k G,
    fun x ↦ congrArg (· x) (trivialGaloisInv_comp k G),
    fun x ↦ congrArg (· x) (trivialGalois_comp_inv k G)⟩

theorem trivialTorsor_faithfullyFlat [Nontrivial k] :
    Module.FaithfullyFlat k⟦X⟧ (TrivialTorsor k G) := inferInstance

/-- `ξ ⊗ 1` on `P = k[[t]] ⊗ k[G]`, for a derivation `ξ` of `k[[t]]`. -/
def derRTensor (D : Derivation k k⟦X⟧ k⟦X⟧) :
    Derivation k (TrivialTorsor k G) (TrivialTorsor k G) :=
  Derivation.mk' ((D : k⟦X⟧ →ₗ[k] k⟦X⟧).rTensor (MonoidAlgebra k G)) fun x y ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', add_smul, smul_add]; abel
    | tmul a h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', smul_add, add_smul]; abel
      | tmul b h' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, add_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm h h']

@[simp] theorem derRTensor_tmul (D : Derivation k k⟦X⟧ k⟦X⟧) (a : k⟦X⟧) (h : MonoidAlgebra k G) :
    derRTensor k G D (a ⊗ₜ h) = D a ⊗ₜ h := rfl

/-- `Der O → Der(P)`, `ξ ↦ ξ ⊗ 1`. -/
def trivialDerP : Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k (TrivialTorsor k G) (TrivialTorsor k G)
    where
  toFun := derRTensor k G
  map_add' ξ η := Derivation.ext fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a h => simp [add_tmul]
  map_smul' c ξ := Derivation.ext fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a h => simp [smul_tmul']
  map_lie' {ξ η} := Derivation.ext fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a h => simp [Derivation.commutator_apply, sub_tmul]

theorem trivialCoaction_derP (ξ : Derivation k k⟦X⟧ k⟦X⟧) (p : TrivialTorsor k G) :
    trivialCoaction k G (trivialDerP k G ξ p) =
      (trivialDerP k G ξ : TrivialTorsor k G →ₗ[k] TrivialTorsor k G).rTensor
        (MonoidAlgebra k G) (trivialCoaction k G p) := by
  have : ((trivialCoaction k G).restrictScalars k).toLinearMap ∘ₗ
      (trivialDerP k G ξ : TrivialTorsor k G →ₗ[k] TrivialTorsor k G) =
      (trivialDerP k G ξ : TrivialTorsor k G →ₗ[k] TrivialTorsor k G).rTensor
        (MonoidAlgebra k G) ∘ₗ ((trivialCoaction k G).restrictScalars k).toLinearMap := by
    ext a g
    simp [trivialDerP, trivialCoaction_tmul_single]
  exact LinearMap.congr_fun this p

/-- The trivial `Spec k[G]`-torsor over the disc `Spec k[[t]]`, with `Der O` acting on
`k[[t]]` and on `P = k[[t]] ⊗ k[G]` by `ξ ⊗ 1`. -/
def trivialDerOTorsor [Nontrivial k] :
    DerOTorsor k k⟦X⟧ (TrivialTorsor k G) (MonoidAlgebra k G) where
  coaction := trivialCoaction k G
  coaction_counit := trivialCoaction_counit k G
  coaction_coassoc := trivialCoaction_coassoc k G
  bijective := trivialGalois_bijective k G
  faithfullyFlat := trivialTorsor_faithfullyFlat k G
  derA := LieHom.id
  derP := trivialDerP k G
  derP_algebraMap ξ a := by simp [trivialDerP, Algebra.TensorProduct.algebraMap_apply]
  coaction_derP := trivialCoaction_derP k G

end Trivial

/-- The trivial `𝔾_m`-torsor over the formal disc `Spec ℚ[[t]]` (`𝔾_m = Spec ℚ[ℤ]`), with its
natural `Der O`-action: `ξ` acts on `ℚ[[t]]` and by `ξ ⊗ 1` on `ℚ[[t]] ⊗ ℚ[ℤ]`. -/
def gmDerOTorsor :
    DerOTorsor ℚ ℚ⟦X⟧ (TrivialTorsor ℚ (Multiplicative ℤ)) (MonoidAlgebra ℚ (Multiplicative ℤ)) :=
  trivialDerOTorsor ℚ (Multiplicative ℤ)

/-- `F_L` for the trivial `𝔾_m`-torsor over the disc `Spec ℚ[[t]]`, transported along the
identification `ff = id` of its base (degenerate).
See more: beilinson-drinfeld-hitchin, 5.4.10, second paragraph (with `A = z = O`, `ff = id`). -/
def gmTransport :
    gmDerOTorsor.Transport AlgEquiv.refl (TrivialTorsor ℚ (Multiplicative ℤ)) :=
  ⟨gmDerOTorsor, ⟨{
      base := AlgEquiv.refl
      total := AlgEquiv.refl
      total_algebraMap := fun _ => rfl
      coaction_total := fun p => by
        change gmDerOTorsor.coaction p = LinearMap.rTensor (MonoidAlgebra ℚ (Multiplicative ℤ))
          LinearMap.id (gmDerOTorsor.coaction p)
        rw [LinearMap.rTensor_id, LinearMap.id_apply]
      base_derA := fun _ _ => rfl
      total_derP := fun _ _ => rfl }, rfl⟩⟩

section Rescale

variable {k : Type*} [CommRing k]

/-- `e ∘ D ∘ e⁻¹`, a derivation of `k[[t]]` transported along an automorphism `e`. -/
def conjDerivation (e : k⟦X⟧ ≃ₐ[k] k⟦X⟧) (D : Derivation k k⟦X⟧ k⟦X⟧) :
    Derivation k k⟦X⟧ k⟦X⟧ :=
  Derivation.mk' (e.toLinearMap ∘ₗ (D : k⟦X⟧ →ₗ[k] k⟦X⟧) ∘ₗ e.symm.toLinearMap)
    fun x y => by simp [Derivation.leibniz, smul_eq_mul]

@[simp] theorem conjDerivation_apply (e : k⟦X⟧ ≃ₐ[k] k⟦X⟧) (D : Derivation k k⟦X⟧ k⟦X⟧)
    (z : k⟦X⟧) : conjDerivation e D z = e (D (e.symm z)) := rfl

/-- `D ↦ e ∘ D ∘ e⁻¹` as a Lie algebra automorphism of `Der O`. -/
def derivationConj (e : k⟦X⟧ ≃ₐ[k] k⟦X⟧) :
    Derivation k k⟦X⟧ k⟦X⟧ →ₗ⁅k⁆ Derivation k k⟦X⟧ k⟦X⟧ where
  toFun := conjDerivation e
  map_add' _ _ := Derivation.ext fun _ => by simp
  map_smul' _ _ := Derivation.ext fun _ => by simp
  map_lie' {_ _} := Derivation.ext fun _ => by simp [Derivation.commutator_apply]

/-- `t ↦ c t` on `k[[t]]`, for a unit `c`. -/
def rescaleAlgEquiv (c : kˣ) : k⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
  AlgEquiv.ofAlgHom
    { rescale (c : k) with
      commutes' := fun r => by ext n; simp [coeff_C]; split_ifs <;> simp_all }
    { rescale ((c⁻¹ : kˣ) : k) with
      commutes' := fun r => by ext n; simp [coeff_C]; split_ifs <;> simp_all }
    (AlgHom.ext fun f => by simp [rescale_rescale])
    (AlgHom.ext fun f => by simp [rescale_rescale])

variable (G : Type*) [CommGroup G] [Nontrivial k]

/-- The trivial `Spec k[G]`-torsor over the disc with `Der O` acting through `ξ ↦ ff ξ ff⁻¹`:
the target of the transport along `ff`. -/
def rescaledDerOTorsor (ff : k⟦X⟧ ≃ₐ[k] k⟦X⟧) :
    DerOTorsor k k⟦X⟧ (TrivialTorsor k G) (MonoidAlgebra k G) where
  __ := trivialDerOTorsor k G
  derA := derivationConj ff
  derP := (trivialDerP k G).comp (derivationConj ff)
  derP_algebraMap ξ a := by simp [trivialDerP, Algebra.TensorProduct.algebraMap_apply]
  coaction_derP ξ p := trivialCoaction_derP k G (derivationConj ff ξ) p

/-- The trivial `Spec k[G]`-torsor over the disc transported along any automorphism `ff` of
`k[[t]]`: total isomorphism `ff ⊗ 1`. -/
def trivialTransport (ff : k⟦X⟧ ≃ₐ[k] k⟦X⟧) :
    (trivialDerOTorsor k G).Transport ff (TrivialTorsor k G) :=
  ⟨rescaledDerOTorsor G ff, ⟨{
      base := ff
      total := Algebra.TensorProduct.congr ff AlgEquiv.refl
      total_algebraMap := fun a => by simp [Algebra.TensorProduct.algebraMap_apply]
      coaction_total := fun p => by
        have : ((trivialCoaction k G).restrictScalars k).toLinearMap ∘ₗ
            (Algebra.TensorProduct.congr ff AlgEquiv.refl).toLinearMap =
            (Algebra.TensorProduct.congr ff AlgEquiv.refl).toLinearMap.rTensor (MonoidAlgebra k G)
              ∘ₗ ((trivialCoaction k G).restrictScalars k).toLinearMap := by
          ext a g
          simp [trivialCoaction_tmul_single]
        exact LinearMap.congr_fun this p
      base_derA := fun ξ a => by simp [rescaledDerOTorsor, trivialDerOTorsor, derivationConj]
      total_derP := fun ξ p => by
        have : (Algebra.TensorProduct.congr ff AlgEquiv.refl).toLinearMap ∘ₗ
            (trivialDerP k G ξ : TrivialTorsor k G →ₗ[k] TrivialTorsor k G) =
            (trivialDerP k G (derivationConj ff ξ) : TrivialTorsor k G →ₗ[k] TrivialTorsor k G)
              ∘ₗ (Algebra.TensorProduct.congr ff AlgEquiv.refl).toLinearMap := by
          ext a g
          simp [trivialDerP, derivationConj]
        exact LinearMap.congr_fun this p }, rfl⟩⟩

end Rescale

/-- `F_L` for the trivial `𝔾_m`-torsor over the disc `Spec ℚ[[t]]`, transported along the
automorphism `ff : t ↦ 2t` of its base (`ff ≠ id`, `gmRescale_ne_refl`): the torsor over the
new base has `Der O` acting by `ff ξ ff⁻¹`, and the total isomorphism is `ff ⊗ 1`.
See more: beilinson-drinfeld-hitchin, 5.4.10, second paragraph (with `A = z = O`). -/
def gmRescaleTransport :
    gmDerOTorsor.Transport (rescaleAlgEquiv (Units.mk0 (2 : ℚ) two_ne_zero))
      (TrivialTorsor ℚ (Multiplicative ℤ)) :=
  trivialTransport (Multiplicative ℤ) _

/-- The base isomorphism `t ↦ 2t` of the model is not the identity. -/
theorem gmRescale_ne_refl :
    rescaleAlgEquiv (Units.mk0 (2 : ℚ) two_ne_zero) ≠ AlgEquiv.refl := by
  intro h
  have := congrArg (fun e : ℚ⟦X⟧ ≃ₐ[ℚ] ℚ⟦X⟧ => coeff 1 (e X)) h
  simp [rescaleAlgEquiv] at this

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Hitchin.Quantization
