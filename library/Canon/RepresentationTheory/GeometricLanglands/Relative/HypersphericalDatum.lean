import Canon.RepresentationTheory.GeometricLanglands.Relative.DualGroup
import Canon.RepresentationTheory.GeometricLanglands.Relative.Hyperspherical
import Canon.RepresentationTheory.GeometricLanglands.Relative.SphericalVariety
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

noncomputable section

universe u
open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.AffineGroupScheme

variable (k : Type u) [CommRing k]

variable {k} {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} {S : Type u} [AddCommGroup S] [Module k S]
  [Module.Finite k S] [Module.Projective k S]

variable (k) in
/-- A `k`-algebra as an algebra over `R`, along `R → k`. -/
@[reducible] def restrictScalarsFunctor (R : Type u) [CommRing R] [Algebra R k] :
    CommAlgCat.{u} k ⥤ CommAlgCat.{u} R where
  obj A := letI : Algebra R A := ((algebraMap k A).comp (algebraMap R k)).toAlgebra
    CommAlgCat.of R A
  map {A B} f := letI : Algebra R A := ((algebraMap k A).comp (algebraMap R k)).toAlgebra
    letI : Algebra R B := ((algebraMap k B).comp (algebraMap R k)).toAlgebra
    CommAlgCat.ofHom
      { f.hom.toRingHom with commutes' := fun r => f.hom.commutes (algebraMap R k r) }

/-- The group functor `K` is that of a split reductive group. -/
def IsSplitReductiveHopf (K : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop :=
  ∃ (O : Type u) (_ : CommRing O) (_ : HopfAlgebra k O) (ι X Y : Type) (_ : Finite ι)
    (_ : AddCommGroup X) (_ : AddCommGroup Y) (_ : Module.Finite ℤ X) (_ : Module.Finite ℤ Y),
    Nonempty (HopfAlgebra.SplitReductiveGroup k O ι X Y) ∧
      Nonempty (K ≅ HopfAlgebra.convPointsFunctor k O)

namespace PolarizedHypersphericalDatum

variable {K : Type u} [Field K] {V : Type u} [AddCommGroup V] [Module K V] [Module.Finite K V]

variable (V) in
/-- `R ⊗ (V ⊕ V^*)` is the sum of `R ⊗ V` and its dual over `R`. -/
def prodDualTensorEquiv (R : Type u) [CommRing R] [Algebra K R] :
    R ⊗[K] (V × Module.Dual K V) ≃ₗ[R] (R ⊗[K] V) × Module.Dual R (R ⊗[K] V) :=
  (TensorProduct.prodRight K R R V (Module.Dual K V)).trans
    ((LinearEquiv.refl R _).prodCongr (TensorProduct.isBaseChange K V R).toDualBaseChange)

variable {G H : CommAlgCat.{u} K ⥤ GrpCat.{u}} (D : PolarizedHypersphericalDatum G H V)

/-- The action of the `R`-points of `H` on `R ⊗ (V ⊕ V^*)`, dual on the second summand. -/
def prodDualRepApp (R : CommAlgCat.{u} K) :
    H.obj R →* LinearMap.GeneralLinearGroup R (R ⊗[K] (V × Module.Dual K V)) where
  toFun h := (LinearMap.GeneralLinearGroup.generalLinearEquiv R _).symm
    ((prodDualTensorEquiv V R).trans ((D.symplecticRep R h).trans (prodDualTensorEquiv V R).symm))
  map_one' := Units.ext (LinearMap.ext fun x => by
    change (prodDualTensorEquiv V R).symm (D.symplecticRep R 1 (prodDualTensorEquiv V R x)) = x
    rw [map_one, LinearEquiv.coe_one, id, LinearEquiv.symm_apply_apply])
  map_mul' a b := Units.ext (LinearMap.ext fun x => by
    change (prodDualTensorEquiv V R).symm (D.symplecticRep R (a * b) (prodDualTensorEquiv V R x)) =
      (prodDualTensorEquiv V R).symm (D.symplecticRep R a (prodDualTensorEquiv V R
        ((prodDualTensorEquiv V R).symm (D.symplecticRep R b (prodDualTensorEquiv V R x)))))
    rw [map_mul, LinearEquiv.apply_symm_apply]; rfl)


section Plumbing

variable {D}

private theorem toDualBaseChange_tmul_tmul (R : Type u) [CommRing R] [Algebra K R] (r : R)
    (ξ : Module.Dual K V) (s : R) (v : V) :
    (TensorProduct.isBaseChange K V R).toDualBaseChange (r ⊗ₜ ξ) (s ⊗ₜ v) =
      s * (r * algebraMap K R (ξ v)) := by
  rw [show s ⊗ₜ[K] v = s • ((1 : R) ⊗ₜ[K] v) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  exact congrArg (s * ·) (IsBaseChange.toDualBaseChange_tmul _ r ξ v)

private theorem prodDualTensorEquiv_tmul (R : Type u) [CommRing R] [Algebra K R] (r : R)
    (x : V × Module.Dual K V) :
    prodDualTensorEquiv V R (r ⊗ₜ x) =
      (r ⊗ₜ x.1, (TensorProduct.isBaseChange K V R).toDualBaseChange (r ⊗ₜ x.2)) := rfl

variable (K V) in
private theorem standardSymplecticForm_isSymplectic :
    (LinearMap.standardSymplecticForm K V).IsSymplectic := by
  refine ⟨fun x => by simp only [LinearMap.standardSymplecticForm, LinearMap.mk₂_apply, sub_self],
    fun x y h => ?_, fun Φ => ?_⟩
  · have h1 : ∀ w, x.2 w = y.2 w := fun w => by
      have e := congrArg (fun f : Module.Dual K (V × Module.Dual K V) => f (w, 0)) h
      simpa only [LinearMap.standardSymplecticForm, LinearMap.mk₂_apply, LinearMap.zero_apply,
        sub_zero] using e
    have h2 : ∀ ζ : Module.Dual K V, ζ x.1 = ζ y.1 := fun ζ => by
      have e := congrArg (fun f : Module.Dual K (V × Module.Dual K V) => f (0, ζ)) h
      simpa only [LinearMap.standardSymplecticForm, LinearMap.mk₂_apply, map_zero, zero_sub,
        neg_inj] using e
    refine Prod.ext ?_ (LinearMap.ext h1)
    rw [← sub_eq_zero]
    exact (Module.forall_dual_apply_eq_zero_iff K _).1 fun ζ => by rw [map_sub, h2, sub_self]
  · refine ⟨(-(Module.evalEquiv K V).symm (Φ ∘ₗ LinearMap.inr K V (Module.Dual K V)),
      Φ ∘ₗ LinearMap.inl K V (Module.Dual K V)), LinearMap.ext fun y => ?_⟩
    have e : y.2 ((Module.evalEquiv K V).symm (Φ ∘ₗ LinearMap.inr K V (Module.Dual K V))) =
        Φ (0, y.2) := by
      rw [← Module.Dual.eval_apply (R := K), ← Module.evalEquiv_toLinearMap,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rfl
    simp only [LinearMap.standardSymplecticForm, LinearMap.mk₂_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.inl_apply, map_neg, e, sub_neg_eq_add]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

private theorem baseChange_standardSymplecticForm (R : Type u) [CommRing R] [Algebra K R]
    (x y : R ⊗[K] (V × Module.Dual K V)) :
    LinearMap.BilinForm.baseChange R (LinearMap.standardSymplecticForm K V) x y =
      LinearMap.standardSymplecticForm R (R ⊗[K] V) (prodDualTensorEquiv V R x)
        (prodDualTensorEquiv V R y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul r p =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul s q =>
      simp only [LinearMap.BilinForm.baseChange_tmul, prodDualTensorEquiv_tmul,
        LinearMap.standardSymplecticForm, LinearMap.mk₂_apply, toDualBaseChange_tmul_tmul]
      simp only [Algebra.smul_def, map_sub]
      ring

private theorem prodDualTensorEquiv_prodDualRepApp (R : CommAlgCat.{u} K) (h : H.obj R)
    (x : R ⊗[K] (V × Module.Dual K V)) :
    prodDualTensorEquiv V R ((D.prodDualRepApp R h : Module.End R _) x) =
      D.symplecticRep R h (prodDualTensorEquiv V R x) :=
  LinearEquiv.apply_symm_apply _ _

private theorem symplecticRep_apply_fst (R : CommAlgCat.{u} K) (h : H.obj R)
    (x : (R ⊗[K] V) × Module.Dual R (R ⊗[K] V)) :
    (D.symplecticRep R h x).1 =
      Units.val (α := Module.End R (R ⊗[K] V)) ((D.rhoPlus.app R).hom h) x.1 := rfl

private theorem symplecticRep_apply_snd (R : CommAlgCat.{u} K) (h : H.obj R)
    (x : (R ⊗[K] V) × Module.Dual R (R ⊗[K] V)) (w : R ⊗[K] V) :
    (D.symplecticRep R h x).2 w =
      x.2 (Units.val (α := Module.End R (R ⊗[K] V)) ((D.rhoPlus.app R).hom h)⁻¹ w) := rfl

omit [Module.Finite K V] in
private theorem generalLinearGroupFunctor_map_apply {R R' : CommAlgCat.{u} K} (f : R ⟶ R')
    (g : (Module.generalLinearGroupFunctor K V).obj R) (s : R') (v : V) :
    Units.val (α := Module.End R' (R' ⊗[K] V))
        (((Module.generalLinearGroupFunctor K V).map f).hom g) (s ⊗ₜ v) =
      s • f.hom.toLinearMap.rTensor V (Units.val (α := Module.End R (R ⊗[K] V)) g (1 ⊗ₜ v)) :=
  rfl

omit [Module.Finite K V] in
private theorem generalLinearGroupFunctor_map_inv_apply {R R' : CommAlgCat.{u} K} (f : R ⟶ R')
    (g : (Module.generalLinearGroupFunctor K V).obj R) (s : R') (v : V) :
    Units.val (α := Module.End R' (R' ⊗[K] V))
        (((Module.generalLinearGroupFunctor K V).map f).hom g)⁻¹ (s ⊗ₜ v) =
      s • f.hom.toLinearMap.rTensor V (Units.val (α := Module.End R (R ⊗[K] V)) g⁻¹ (1 ⊗ₜ v)) :=
  rfl

private theorem prodDualTensorEquiv_rTensor_fst {R R' : CommAlgCat.{u} K} (f : R ⟶ R')
    (z : R ⊗[K] (V × Module.Dual K V)) :
    (prodDualTensorEquiv V R' (f.hom.toLinearMap.rTensor _ z)).1 =
      f.hom.toLinearMap.rTensor V (prodDualTensorEquiv V R z).1 := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.fst_zero]
  | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]
  | tmul r p => rfl

private theorem prodDualTensorEquiv_rTensor_snd {R R' : CommAlgCat.{u} K} (f : R ⟶ R')
    (z : R ⊗[K] (V × Module.Dual K V)) (s : R') (v : V) :
    (prodDualTensorEquiv V R' (f.hom.toLinearMap.rTensor _ z)).2 (s ⊗ₜ v) =
      s * f.hom ((prodDualTensorEquiv V R z).2 (1 ⊗ₜ v)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Prod.snd_zero, LinearMap.zero_apply, mul_zero]
  | add x y hx hy => simp only [map_add, Prod.snd_add, LinearMap.add_apply, hx, hy, mul_add]
  | tmul r p =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, prodDualTensorEquiv_tmul,
      toDualBaseChange_tmul_tmul, map_mul, AlgHom.commutes, one_mul]

private theorem toDualBaseChange_one_rTensor {R R' : CommAlgCat.{u} K} (f : R ⟶ R')
    (ξ : Module.Dual K V) (w : R ⊗[K] V) :
    (TensorProduct.isBaseChange K V R').toDualBaseChange (1 ⊗ₜ ξ)
        (f.hom.toLinearMap.rTensor V w) =
      f.hom ((TensorProduct.isBaseChange K V R).toDualBaseChange (1 ⊗ₜ ξ) w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, toDualBaseChange_tmul_tmul,
      map_mul, map_one, AlgHom.commutes]

end Plumbing

/-- The action `ρ` of `H` on `S = V ⊕ V^*` that a polarized datum gives. -/
def prodDualRep : Representation H (V × Module.Dual K V) where
  app R := GrpCat.ofHom (D.prodDualRepApp R)
  naturality R R' f := by
    refine GrpCat.hom_ext (MonoidHom.ext fun h => Units.ext ?_)
    have hρ := congrArg (fun φ => (GrpCat.Hom.hom φ h : LinearMap.GeneralLinearGroup R' _))
      (D.rhoPlus.naturality f)
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at hρ ⊢
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s p =>
      have key : Units.val (α := Module.End R' _) (D.prodDualRepApp R' ((H.map f).hom h))
          (1 ⊗ₜ p) = f.hom.toLinearMap.rTensor _
            (Units.val (α := Module.End R _) (D.prodDualRepApp R h) (1 ⊗ₜ p)) := by
        apply (prodDualTensorEquiv V R').injective
        rw [prodDualTensorEquiv_prodDualRepApp]
        refine Prod.ext ?_ (LinearMap.ext fun w => ?_)
        · rw [symplecticRep_apply_fst, prodDualTensorEquiv_rTensor_fst,
            prodDualTensorEquiv_prodDualRepApp, symplecticRep_apply_fst, hρ]
          exact (generalLinearGroupFunctor_map_apply f _ 1 p.1).trans (one_smul R' _)
        · induction w using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul t v =>
            rw [symplecticRep_apply_snd, prodDualTensorEquiv_rTensor_snd,
              prodDualTensorEquiv_prodDualRepApp, symplecticRep_apply_snd, hρ]
            refine (congrArg ((prodDualTensorEquiv V R' (1 ⊗ₜ p)).2)
              (generalLinearGroupFunctor_map_inv_apply f _ t v)).trans ?_
            change (TensorProduct.isBaseChange K V R').toDualBaseChange (1 ⊗ₜ p.2)
              (t • f.hom.toLinearMap.rTensor V _) = _
            rw [map_smul, smul_eq_mul, toDualBaseChange_one_rTensor]
            rfl
      change Units.val (α := Module.End R' _) (D.prodDualRepApp R' ((H.map f).hom h)) (s ⊗ₜ p) =
        s • f.hom.toLinearMap.rTensor _
          (Units.val (α := Module.End R _) (D.prodDualRepApp R h) (1 ⊗ₜ p))
      rw [← key, ← LinearMap.map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end PolarizedHypersphericalDatum

end AlgebraicGeometry.AffineGroupScheme

namespace SphericalVariety

variable (k K : Type*) {G : Type*} [Field k] [Field K] [Algebra k K] [Group G]
  [MulSemiringAction G K] (A : Type*) [CommRing A] [Algebra A K] (B : Subgroup G)

/-- The monoid `c_X` of the affine toric variety `X // N`: the cocharacters that are nonnegative on
the weights of the `B`-eigenfunctions that are regular on `X`, `A` the ring of regular functions.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.4.8 (p. 97). -/
def toricCone : AddSubmonoid (CocharacterLattice k K B) where
  carrier := {φ | ∀ f : eigenfunctions k K B, (∃ a : A, algebraMap A K a = ((f : Kˣ) : K)) →
    0 ≤ φ (Additive.ofMul ↑f)}
  zero_mem' _ _ := le_rfl
  add_mem' ha hb f hf := add_nonneg (ha f hf) (hb f hf)

/-- The submonoid `c_X^D` generated by the valuations of the colours, the prime divisors of `X` that
are stable under `B` and not under `G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.4.8 (p. 97). -/
def colorCone : AddSubmonoid (CocharacterLattice k K B) :=
  AddSubmonoid.closure {φ | ∃ v : Valuation K (WithZero (Multiplicative ℤ)),
    IsPrimeDivisorValuation A v ∧ (∀ b ∈ B, ∀ f, v (b • f) = v f) ∧
    (¬ ∀ (g : G) f, v (g • f) = v f) ∧ ∀ f : eigenfunctions k K B,
      v ((f : Kˣ) : K) = WithZero.exp (-φ (Additive.ofMul ↑f))}

/-- The monoid `c_X⁻` of those elements of `c_X` that are nonpositive on the roots `γ i`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.4.8 (p. 97). -/
def antidominantToricCone {ι : Type*} (γ : ι → Additive (WeightLattice k K B)) :
    AddSubmonoid (CocharacterLattice k K B) where
  carrier := {φ | φ ∈ toricCone k K A B ∧ ∀ i, φ (γ i) ≤ 0}
  zero_mem' := ⟨(toricCone k K A B).zero_mem, fun _ => le_rfl⟩
  add_mem' ha hb := ⟨(toricCone k K A B).add_mem ha.1 hb.1, fun i => add_nonpos (ha.2 i) (hb.2 i)⟩

/-- The nonzero elements of `c` that are no sum of two nonzero elements of `c` and no sum of an
element of `c` and a nonzero element of `d`. -/
def saturatedSet {M : Type*} [AddCommMonoid M] (c d : AddSubmonoid M) : Set M :=
  {x | x ∈ c ∧ x ≠ 0 ∧ (∀ a ∈ c, ∀ b ∈ c, a ≠ 0 → b ≠ 0 → a + b ≠ x) ∧
    ∀ θ ∈ c, ∀ v ∈ d, v ≠ 0 → θ + v ≠ x}

/-- The set `D_sat^G(X)` of antidominant weights, for the simple roots `γ i` of the dual group of
`X`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.4.8 (p. 97). -/
def saturatedWeights {ι : Type*} (γ : ι → Additive (WeightLattice k K B)) :
    Set (CocharacterLattice k K B) :=
  saturatedSet (antidominantToricCone k K A B γ) (colorCone k K A B)

end SphericalVariety
