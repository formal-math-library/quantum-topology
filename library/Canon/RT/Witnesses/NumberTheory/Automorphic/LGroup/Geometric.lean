import Canon.NumberTheory.Automorphic.LGroup.Geometric
import Canon.NumberTheory.Automorphic.LGroup.Geometric.Sanity

noncomputable section

open CategoryTheory HopfAlgebra HopfAlgebra.SplitReductiveGroup ReductivePinningSanity.GL2
  LGroupGeometricSanity

namespace RT.Witnesses.NumberTheory.Automorphic.LGroup.Geometric

/-- `GL₂` over `ℂ` is a Langlands dual group of `GL₂` over `ℂ`, through the self-duality
`e₁ - e₂ ↦ (1, -1)` of the root datum of `GL₂`. -/
def gl2DualGL2 : (gl2Split (k := ℂ)).LanglandsDualGroup ℂ Bool XG (ℤ × ℤ) :=
  ⟨GL2 ℂ, gl2Split, gl2DatumEquivFlip⟩

/-- Every element of `Gal(ℂ/ℝ)` is `1` or complex conjugation. -/
lemma galC_eq_one_or (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun x => congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f x) h)
  · exact Or.inr (AlgEquiv.ext fun x => congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f x) h)

lemma conjAe_ne_one : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := fun h => by
  have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => (σ Complex.I).im) h
  simp at this
  norm_num at this

lemma conjAe_mul_self : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) :=
  AlgEquiv.ext fun x => by simp

open Classical in
/-- The homomorphism `Gal(ℂ/ℝ) → M` sending `conj` to an element `x` with `x² = 1`. -/
def galHom {M : Type*} [Group M] (x : M) (hx : x * x = 1) : (ℂ ≃ₐ[ℝ] ℂ) →* M where
  toFun σ := if σ = 1 then 1 else x
  map_one' := if_pos rfl
  map_mul' σ τ := by
    rcases galC_eq_one_or σ with rfl | rfl <;> rcases galC_eq_one_or τ with rfl | rfl <;>
      simp [conjAe_ne_one, conjAe_mul_self, hx]

lemma galHom_conjAe {M : Type*} [Group M] (x : M) (hx : x * x = 1) :
    galHom x hx Complex.conjAe = x := by
  classical
  exact if_neg conjAe_ne_one

/-- The bialgebra automorphism `t ↦ t⁻¹` of `E[ℤ]`. -/
def invBialg (E : Type) [CommRing E] : AddMonoidAlgebra E ℤ →ₐc[E] AddMonoidAlgebra E ℤ :=
  AddMonoidAlgebra.mapDomainBialgHom E (-AddMonoidHom.id ℤ)

lemma invBialg_single (E : Type) [CommRing E] (n : ℤ) (c : E) :
    invBialg E (AddMonoidAlgebra.single n c) = AddMonoidAlgebra.single (-n) c :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

lemma invBialg_invBialg (E : Type) [CommRing E] (h : AddMonoidAlgebra E ℤ) :
    invBialg E (invBialg E h) = h := by
  rw [invBialg, AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom,
    show (-AddMonoidHom.id ℤ).comp (-AddMonoidHom.id ℤ) = AddMonoidHom.id ℤ from
      AddMonoidHom.ext fun n => neg_neg n, AddMonoidAlgebra.mapDomainBialgHom_id]
  rfl

/-- Inversion `t ↦ t⁻¹` on `𝔾_m(R) = Hom(E[ℤ], R)`: precomposition with `invBialg`. -/
def invPoints (E : Type) [CommRing E] (R : Type) [CommRing R] [Algebra E R] :
    Points E (AddMonoidAlgebra E ℤ) R →* Points E (AddMonoidAlgebra E ℤ) R :=
  Units.map
    { toFun := fun f => WithConv.toConv (f.ofConv.comp (invBialg E : _ →ₐ[E] _))
      map_one' := congrArg WithConv.toConv (by
        rw [AlgHom.convOne_def, WithConv.ofConv_toConv, AlgHom.comp_assoc,
          BialgHom.counitAlgHom_comp])
      map_mul' := fun f g => by
        rw [AlgHom.convMul_comp_bialgHom_distrib, WithConv.toConv_ofConv] }

lemma invPoints_invPoints (E : Type) [CommRing E] (R : Type) [CommRing R] [Algebra E R]
    (g : Points E (AddMonoidAlgebra E ℤ) R) : invPoints E R (invPoints E R g) = g :=
  Units.ext (congrArg WithConv.toConv (AlgHom.ext fun h =>
    congrArg g.val.ofConv (invBialg_invBialg E h)))

/-- Inversion as an automorphism of the group functor `𝔾_m = convPointsFunctor E E[ℤ]`. -/
def invAut (E : Type) [CommRing E] : Aut (convPointsFunctor E (AddMonoidAlgebra E ℤ)) :=
  NatIso.ofComponents
    (fun R => MulEquiv.toGrpIso
      { invPoints E R with
        invFun := invPoints E R
        left_inv := invPoints_invPoints E R
        right_inv := invPoints_invPoints E R })
    (fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl))

lemma invAut_mul_self (E : Type) [CommRing E] : invAut E * invAut E = 1 :=
  Iso.ext (NatTrans.ext (funext fun R => GrpCat.hom_ext (MonoidHom.ext fun g =>
    invPoints_invPoints E R g)))

lemma negAut_mul_self : negAut * negAut = 1 := by
  ext x
  · rfl
  · rfl
  · rfl

/-- Inversion on the dual `𝔾_m` is the pinned automorphism dual to `-1` on the root datum. -/
lemma isDualPinnedAut_negAut (E : Type) [CommRing E] :
    (torusDual E ℂ).IsDualPinnedAut (torusPinning E ℂ) negAut (invAut E) := by
  refine ⟨fun R t => ?_, Equiv.refl _, fun i => i.1.elim⟩
  refine Units.ext (congrArg WithConv.toConv
    (AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)))
  change AddMonoidAlgebra.lift E R ℤ t (invBialg E (AddMonoidAlgebra.single n 1)) =
    AddMonoidAlgebra.lift E R ℤ (t.comp _) (AddMonoidAlgebra.single n 1)
  rw [invBialg_single, AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
  rw [MonoidHom.comp_apply]
  refine congrArg (fun x => (1 : E) • t x) ?_
  change Multiplicative.ofAdd (-n) = Multiplicative.ofAdd
    ((RootPairing.Equiv.weightEquiv _ _ torusEquivFlip).symm (RootPairing.Equiv.coweightEquiv _ _
      negAut (RootPairing.Equiv.weightEquiv _ _ torusEquivFlip n)))
  congr 1
  exact ((RootPairing.Equiv.weightEquiv _ _ torusEquivFlip).eq_symm_apply).mpr rfl

/-- The L-group datum of the compact torus `U(1)` over `ℝ`: `Gal(ℂ/ℝ)` acts on the root datum
of `𝔾_m` through `conj ↦ -1`, and on the dual `𝔾_m` over `ℂ` by the dual pinned automorphism,
inversion `t ↦ t⁻¹`; `ᴸU(1) = ℂ^× ⋊ Gal(ℂ/ℝ)`. -/
def u1DualAction : (torusDual ℂ ℂ).DualAction (torusPinning ℂ ℂ) (ℂ ≃ₐ[ℝ] ℂ) where
  onRootDatum := galHom negAut negAut_mul_self
  act := galHom (invAut ℂ) (invAut_mul_self ℂ)
  isDualPinnedAut γ := by
    rcases galC_eq_one_or γ with rfl | rfl
    · rw [map_one, map_one]
      exact isDualPinnedAut_one _ _
    · erw [galHom_conjAe, galHom_conjAe]
      exact isDualPinnedAut_negAut ℂ

/-- `-[negAut] = id` on `X^*(𝔾_m) = ℤ`. -/
lemma neg_weightEquiv_negAut :
    (-((RootPairing.Equiv.weightEquiv _ _ negAut).toLinearMap : ℤ →+ ℤ)) = AddMonoidHom.id ℤ :=
  AddMonoidHom.ext fun n => neg_neg n

/-- The L-group of the compact real form `U(1)` of `𝔾_m`: the holomorphic involution `θ = id`
(so `-σ = [θ] = 1`, `σ = -1`), with `conj` acting on the dual `ℂ^×` by `t ↦ t⁻¹`. -/
def u1RealFormAction :
    (torusDual ℂ ℂ).RealFormAction (torusPinning ℂ ℂ) (BialgEquiv.refl ℂ _) where
  toDualAction := u1DualAction
  involutive _ := rfl
  exists_opposite := by
    refine ⟨1, emptyBase ℤ, ?_, fun i => i.elim⟩
    erw [show u1DualAction.onRootDatum Complex.conjAe = negAut from
      galHom_conjAe _ negAut_mul_self,
      neg_weightEquiv_negAut, AddMonoidAlgebra.mapDomainBialgHom_id]
    rfl

end RT.Witnesses.NumberTheory.Automorphic.LGroup.Geometric
