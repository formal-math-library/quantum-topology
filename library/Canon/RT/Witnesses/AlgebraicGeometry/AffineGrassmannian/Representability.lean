import Canon.AlgebraicGeometry.AffineGrassmannian.Representability
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Category.CommBialgCat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.EssentialImage

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Representability

open CategoryTheory MvPolynomial SymmetricAlgebra TensorProduct

section Primitive

variable (W : Type) [AddCommGroup W] [Module ℚ W]

/-- The doubling endomorphism `μ ∘ Δ` of `Sym W`, an algebra map since `Sym W` is commutative. -/
def dbl : SymmetricAlgebra ℚ W →ₐ[ℚ] SymmetricAlgebra ℚ W :=
  (Algebra.TensorProduct.lmul' ℚ).comp (Bialgebra.comulAlgHom ℚ _)

theorem dbl_ι (w : W) : dbl W (ι ℚ W w) = 2 • ι ℚ W w := by
  simp [dbl, two_smul]

theorem dbl_of_primitive {p : SymmetricAlgebra ℚ W}
    (hp : Coalgebra.comul (R := ℚ) p = p ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] p) : dbl W p = 2 • p := by
  have : Bialgebra.comulAlgHom ℚ (SymmetricAlgebra ℚ W) p = p ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] p := hp
  simp [dbl, this, two_smul]

theorem coeff_aeval_two_smul_X {I : Type} (P : MvPolynomial I ℚ) (m : I →₀ ℕ) :
    coeff m (aeval (fun i => (2 : ℚ) • (X i : MvPolynomial I ℚ)) P) =
      2 ^ m.degree * coeff m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    have h : aeval (fun i => (2 : ℚ) • (X i : MvPolynomial I ℚ)) (monomial u a) =
        monomial u (2 ^ u.degree * a) := by
      rw [aeval_monomial, monomial_eq, Finsupp.degree_apply]
      simp only [smul_eq_C_mul, mul_pow, Finsupp.prod_mul, algebraMap_eq]
      rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum, map_mul, map_prod]
      simp only [map_pow]
      ring
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hu
    · rw [hu]
    · rw [mul_zero]
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, mul_add]

theorem mem_span_X_of_aeval_two_smul {I : Type} {P : MvPolynomial I ℚ}
    (h : aeval (fun i => (2 : ℚ) • (X i : MvPolynomial I ℚ)) P = 2 • P) :
    P ∈ Submodule.span ℚ (Set.range (X : I → MvPolynomial I ℚ)) := by
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc := congrArg (coeff m) h
  rw [coeff_aeval_two_smul_X, coeff_smul, nsmul_eq_mul, Nat.cast_ofNat] at hc
  have hne : coeff m P ≠ 0 := mem_support_iff.mp hm
  have hpow : (2 : ℚ) ^ m.degree = 2 ^ 1 := by
    rw [pow_one]; exact mul_right_cancel₀ hne hc
  have hdeg : m.degree = 1 := pow_right_injective₀ two_pos (by norm_num) hpow
  obtain ⟨i, rfl⟩ : m ∈ Set.range (fun a : I => Finsupp.single a 1) := by
    rw [Finsupp.range_single_one]; exact hdeg
  rw [show monomial (Finsupp.single i 1) (coeff (Finsupp.single i 1) P) =
      coeff (Finsupp.single i 1) P • X i by rw [X, smul_monomial, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Over `ℚ`, every primitive element of `Sym W` lies in `W`. -/
theorem mem_range_ι_of_primitive {p : SymmetricAlgebra ℚ W}
    (hp : Coalgebra.comul (R := ℚ) p = p ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] p) :
    p ∈ LinearMap.range (ι ℚ W) := by
  let b := Module.Basis.ofVectorSpace ℚ W
  let e := equivMvPolynomial b
  have htr : e.toAlgHom.comp (dbl W) =
      (aeval fun i => (2 : ℚ) • (X i : MvPolynomial _ ℚ)).comp e.toAlgHom := by
    refine SymmetricAlgebra.algHom_ext (b.ext fun i => ?_)
    simp [e, dbl_ι, Algebra.smul_def]
    exact (map_ofNat _ 2).trans (map_ofNat C 2).symm
  have h2 : aeval (fun i => (2 : ℚ) • (X i : MvPolynomial _ ℚ)) (e p) = 2 • e p := by
    have := congrArg (fun φ => φ p) htr
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at this
    rw [← this, dbl_of_primitive W hp, map_nsmul]
  have hm := Submodule.mem_map_of_mem (f := e.symm.toLinearEquiv.toLinearMap)
    (mem_span_X_of_aeval_two_smul h2)
  rw [Submodule.map_span] at hm
  simp only [LinearEquiv.coe_coe, AlgEquiv.toLinearEquiv_apply, AlgEquiv.symm_apply_apply] at hm
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨b i, by simp [e]⟩

theorem ι_injective : Function.Injective (ι ℚ W) := by
  let b := Module.Basis.ofVectorSpace ℚ W
  have h : ∀ w, equivMvPolynomial b (ι ℚ W w) =
      Finsupp.linearCombination ℚ (X : _ → MvPolynomial _ ℚ) (b.repr w) := fun w => by
    conv_lhs => rw [← b.linearCombination_repr w]
    simp [Finsupp.linearCombination_apply, map_finsuppSum]
  intro x y hxy
  have := congrArg (equivMvPolynomial b) hxy
  rw [h, h] at this
  exact b.repr.injective (MvPolynomial.linearIndependent_X _ ℚ this)

end Primitive

section Functors

/-- `Sym f` as a map of bialgebras. -/
def symMap {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) : SymmetricAlgebra ℚ V →ₐc[ℚ] SymmetricAlgebra ℚ W :=
  BialgHom.ofAlgHom (SymmetricAlgebra.lift (ι ℚ W ∘ₗ f))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by simp [algebraMapInv_ι]))
    (SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by simp))

@[simp]
theorem symMap_ι {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (v : V) : symMap f (ι ℚ V v) = ι ℚ W (f v) := by
  simp [symMap]

/-- `(5.11)` at the abelian point analogue: `V ↦ Sym V`, generators primitive. -/
def envelope : ModuleCat.{0} ℚ ⥤ CommBialgCat.{0} ℚ where
  obj V := CommBialgCat.of ℚ (SymmetricAlgebra ℚ V)
  map f := CommBialgCat.ofHom (symMap f.hom)
  map_id V := by
    ext1; apply BialgHom.coe_toAlgHom_injective
    exact SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by simp)
  map_comp f g := by
    ext1; apply BialgHom.coe_toAlgHom_injective
    exact SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => by simp)

/-- The forgetful functor `CommAlgCat ℚ ⥤ ModuleCat ℚ`. -/
def forgetAlg : CommAlgCat.{0} ℚ ⥤ ModuleCat.{0} ℚ where
  obj A := ModuleCat.of ℚ A
  map f := ModuleCat.ofHom f.hom.toLinearMap

/-- A linear map `V ⟶ forget A`, read as a linear map into the algebra `A`. -/
def toLin {V : ModuleCat.{0} ℚ} {A : CommAlgCat.{0} ℚ} (f : V ⟶ forgetAlg.obj A) :
    V →ₗ[ℚ] A :=
  f.hom

/-- `Sym ⊣ forget`. -/
def adj : envelope ⋙ forget₂ (CommBialgCat.{0} ℚ) (CommAlgCat.{0} ℚ) ⊣ forgetAlg :=
  Adjunction.mkOfHomEquiv
    { homEquiv V A :=
        { toFun g := ModuleCat.ofHom (g.hom.toLinearMap ∘ₗ ι ℚ V)
          invFun f := CommAlgCat.ofHom (SymmetricAlgebra.lift (toLin f))
          left_inv g := by
            ext1; refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => ?_)
            change SymmetricAlgebra.lift (g.hom.toLinearMap ∘ₗ ι ℚ V) (ι ℚ V v) = g.hom (ι ℚ V v)
            rw [lift_ι_apply]; rfl
          right_inv f := by
            ext v
            change SymmetricAlgebra.lift (toLin f) (ι ℚ V v) = f.hom v
            rw [lift_ι_apply]; rfl }
      homEquiv_naturality_left_symm := fun f g => by
        ext1; refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => ?_)
        change SymmetricAlgebra.lift (toLin (f ≫ g)) (ι ℚ _ v) =
          SymmetricAlgebra.lift (toLin g) (symMap f.hom (ι ℚ _ v))
        rw [symMap_ι, lift_ι_apply, lift_ι_apply]; rfl
      homEquiv_naturality_right f g := by ext v; rfl }

instance : envelope.Faithful where
  map_injective {V W} f g h := by
    ext v
    have := congrArg (fun φ : envelope.obj V ⟶ envelope.obj W => φ.hom (ι ℚ V v)) h
    change symMap f.hom (ι ℚ V v) = symMap g.hom (ι ℚ V v) at this
    rw [symMap_ι, symMap_ι] at this
    exact ι_injective W this

instance : envelope.Full where
  map_surjective {V W} g := by
    let g' : SymmetricAlgebra ℚ V →ₐc[ℚ] SymmetricAlgebra ℚ W := g.hom
    have hprim : ∀ v : V, g' (ι ℚ V v) ∈ LinearMap.range (ι ℚ W) := fun v => by
      apply mem_range_ι_of_primitive
      rw [← CoalgHomClass.map_comp_comul_apply, comul_ι]
      simp [map_one]
    let f : V →ₗ[ℚ] W := (LinearEquiv.ofInjective _ (ι_injective W)).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict _ (g'.toLinearMap ∘ₗ ι ℚ V) hprim
    have hf : ∀ v, ι ℚ W (f v) = g' (ι ℚ V v) := fun v => by
      have h := LinearEquiv.ofInjective_apply (ι ℚ W) (h := ι_injective W)
        ((LinearEquiv.ofInjective _ (ι_injective W)).symm
          (LinearMap.codRestrict _ (g'.toLinearMap ∘ₗ ι ℚ V) hprim v))
      rw [LinearEquiv.apply_symm_apply] at h
      exact h.symm
    refine ⟨ModuleCat.ofHom f, ?_⟩
    ext1; apply BialgHom.coe_toAlgHom_injective
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun v => ?_)
    change symMap f (ι ℚ V v) = g' (ι ℚ V v)
    rw [symMap_ι, hf]

/-- `(5.11)` on the connected objects: all of `ModuleCat ℚ`. -/
abbrev envelopeTop : (⊤ : ObjectProperty (ModuleCat.{0} ℚ)).FullSubcategory ⥤
    CommBialgCat.{0} ℚ :=
  ObjectProperty.ι _ ⋙ envelope

instance : envelopeTop.Full := Functor.Full.comp _ _
instance : envelopeTop.Faithful := Functor.Faithful.comp _ _

end Functors

end RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Representability
