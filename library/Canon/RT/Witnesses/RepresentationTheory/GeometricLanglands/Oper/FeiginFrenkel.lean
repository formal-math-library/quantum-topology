import Canon.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open AlgebraicGeometry PowerSeries TensorProduct

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel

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

@[simp] theorem trivialDerP_apply (ξ : Derivation k k⟦X⟧ k⟦X⟧) (p : TrivialTorsor k G) :
    trivialDerP k G ξ p = derRTensor k G ξ p := rfl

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
  faithfullyFlat := inferInstance
  derA := LieHom.id
  derP := trivialDerP k G
  derP_algebraMap ξ a := by simp [trivialDerP, Algebra.TensorProduct.algebraMap_apply]
  coaction_derP := trivialCoaction_derP k G

variable {k G}

/-- `g ↦ χ(g) g`, a group map `G → k[G]ˣ`-valued, for a character `χ : G → kˣ`. -/
def charTwistGen (χ : G →* kˣ) : G →* MonoidAlgebra k G where
  toFun g := MonoidAlgebra.single g (χ g : k)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' g h := by simp [MonoidAlgebra.single_mul_single]

/-- The algebra map `k[G] → k[G]`, `g ↦ χ(g) g`. -/
def charTwistHom (χ : G →* kˣ) : MonoidAlgebra k G →ₐ[k] MonoidAlgebra k G :=
  MonoidAlgebra.lift k (MonoidAlgebra k G) G (charTwistGen χ)

@[simp] theorem charTwistHom_single (χ : G →* kˣ) (g : G) (c : k) :
    charTwistHom χ (MonoidAlgebra.single g c) = MonoidAlgebra.single g (c * (χ g : k)) := by
  rw [charTwistHom, MonoidAlgebra.lift_single]
  simp [charTwistGen]

/-- The twist of `k[G]` by a character, `g ↦ χ(g) g`, with inverse the twist by `χ⁻¹`. -/
def charTwist (χ : G →* kˣ) : MonoidAlgebra k G ≃ₐ[k] MonoidAlgebra k G :=
  AlgEquiv.ofAlgHom (charTwistHom χ) (charTwistHom χ⁻¹)
    (by ext; simp) (by ext; simp)

/-- The gauge automorphism `a ⊗ g ↦ a ⊗ χ(g) g` of the trivial torsor `P = k[[t]] ⊗ k[G]`. -/
def gauge (χ : G →* kˣ) : TrivialTorsor k G ≃ₐ[k] TrivialTorsor k G :=
  Algebra.TensorProduct.congr AlgEquiv.refl (charTwist χ)

@[simp] theorem gauge_tmul (χ : G →* kˣ) (a : k⟦X⟧) (h : MonoidAlgebra k G) :
    gauge χ (a ⊗ₜ h) = a ⊗ₜ charTwist χ h := rfl

theorem gauge_coaction (χ : G →* kˣ) (p : TrivialTorsor k G) :
    trivialCoaction k G (gauge χ p) =
      ((gauge χ).toLinearMap.rTensor (MonoidAlgebra k G)) (trivialCoaction k G p) := by
  have : ((trivialCoaction k G).restrictScalars k).toLinearMap ∘ₗ (gauge χ).toLinearMap =
      (gauge χ).toLinearMap.rTensor (MonoidAlgebra k G) ∘ₗ
        ((trivialCoaction k G).restrictScalars k).toLinearMap := by
    ext a g
    have hs : MonoidAlgebra.single g (χ g : k) = (χ g : k) • MonoidAlgebra.single g 1 := by
      rw [MonoidAlgebra.smul_single', mul_one]
    simp [charTwist, trivialCoaction_tmul_single]
    rw [hs, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul']
  exact LinearMap.congr_fun this p

theorem gauge_derP (χ : G →* kˣ) (ξ : Derivation k k⟦X⟧ k⟦X⟧) (p : TrivialTorsor k G) :
    gauge χ (derRTensor k G ξ p) = derRTensor k G ξ (gauge χ p) := by
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a h => simp

/-- The gauge automorphism of the trivial torsor by a constant character `χ : G → kˣ`, as an
identification `(Spec k[[t]], P) ≅ (Spec k[[t]], P)` of `Spec k[G]`-torsors with `Der O`-action,
over the identity of the base. -/
def gaugeEquiv [Nontrivial k] (χ : G →* kˣ) :
    DerOTorsor.Equiv (trivialDerOTorsor k G) (trivialDerOTorsor k G) where
  base := AlgEquiv.refl
  total := gauge χ
  total_algebraMap a := by
    simp [Algebra.TensorProduct.algebraMap_apply, charTwist, MonoidAlgebra.one_def]
  coaction_total p := gauge_coaction χ p
  base_derA ξ a := rfl
  total_derP ξ p := gauge_derP χ ξ p

end Trivial

/-- The character `n ↦ 2ⁿ` of `ℤ` (multiplicatively), valued in `ℚˣ`. -/
def twoPow : Multiplicative ℤ →* ℚˣ := zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)

/-- The model: the gauge automorphism of the trivial `𝔾_m`-torsor `Spec ℚ[[t]] ⊗ ℚ[z, z⁻¹]` over
the formal disc `Spec ℚ[[t]]` by the constant section `2 ∈ 𝔾_m(ℚ) ⊂ 𝔾_m(O)`, `a ⊗ zⁿ ↦ 2ⁿ a ⊗ zⁿ`,
over the identity of `ℚ[[t]]`: an identification of `^LG`-torsors with `Der O`-action
(`^LG = 𝔾_m`, `A = A' = O`, `F_A = F' = ` the trivial torsor).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §5.2.18.
Catalogue: rt-con-torsor-f-z-spec-z-identification-f. -/
def gmGaugeEquiv :
    DerOTorsor.Equiv (trivialDerOTorsor ℚ (Multiplicative ℤ))
      (trivialDerOTorsor ℚ (Multiplicative ℤ)) :=
  gaugeEquiv twoPow

/-- The model is not the identity: it sends `1 ⊗ z` to `2 (1 ⊗ z)`. -/
theorem gmGaugeEquiv_total_z :
    gmGaugeEquiv.total ((1 : ℚ⟦X⟧) ⊗ₜ MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) =
      (1 : ℚ⟦X⟧) ⊗ₜ MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) (2 : ℚ) := by
  simp [gmGaugeEquiv, gaugeEquiv, charTwist, twoPow]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Oper.FeiginFrenkel
