/-
The adjoint action of loops on an affine Kac–Moody algebra, and its pair with the arcs.
-/
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.PositiveLoop
import Canon.RingTheory.HopfAlgebra.AdjointPoints

/-!
# The Harish-Chandra pair of an affine Kac–Moody algebra and the arc group

Let `G = Spec H` be an affine group of finite type over a field `k` of characteristic zero, `𝔤` its
Lie algebra and `κ` a symmetric bilinear form on `𝔤` that is invariant under `G`.  A loop
`γ ∈ G(k((t)))` acts on `ĝ_κ = 𝔤((t)) ⊕ k` by `u ↦ γ u γ⁻¹ + Res κ(γ⁻¹dγ, u)`.  A tangent vector at
the unit of the arc group `L⁺G` is `1 + ε ξ` for a unique `ξ ∈ 𝔤[[t]]`.  Together these are the
Harish-Chandra pair `(ĝ_κ, L⁺G)`.

## Main definitions

All names are in `ComplementaryLemmas.ArcPair`.

* `adKacMoody`: the adjoint action of a loop on `ĝ_κ`.
* `arcLoop`: the element `ξ` of a tangent vector `1 + ε ξ` of the arc group.
* `arcPair`: the pair `(ĝ_κ, L⁺G)`.
-/

universe u v w

noncomputable section

open WithConv Coalgebra HopfAlgebra LieAlgebra
open scoped TensorProduct PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.ArcPair

open AdjointPoints FormalAffineKacMoody LieModule.Cohomology AlgebraicGeometry

section Tangent

variable {k : Type u} [Field k]

/-- A linear map with the Leibniz rule along an algebra map, applied to a convolution product. -/
theorem comp_convMul {H : Type*} [AddCommMonoid H] [Module k H] [Coalgebra k H] {S S' : Type*}
    [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] (φ : S →ₐ[k] S') (δ : S →ₗ[k] S')
    (hδ : ∀ a b, δ (a * b) = φ a * δ b + δ a * φ b) (A B : WithConv (H →ₗ[k] S)) :
    toConv (δ ∘ₗ (A * B).ofConv) =
      toConv (φ.toLinearMap ∘ₗ A.ofConv) * toConv (δ ∘ₗ B.ofConv) +
        toConv (δ ∘ₗ A.ofConv) * toConv (φ.toLinearMap ∘ₗ B.ofConv) := by
  ext x
  change δ ((A * B) x) = (toConv (φ.toLinearMap ∘ₗ A.ofConv) * toConv (δ ∘ₗ B.ofConv)) x +
    (toConv (δ ∘ₗ A.ofConv) * toConv (φ.toLinearMap ∘ₗ B.ofConv)) x
  simp only [LinearMap.convMul_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [hδ]
  | add u v hu hv => simp only [map_add, hu, hv]; abel

/-- The coefficient of `ε` of a power series over `k[ε]`. -/
def epsCoeff : (DualNumber k)⟦X⟧ →ₗ[k] k⟦X⟧ where
  toFun p := .mk fun n => (PowerSeries.coeff n p).snd
  map_add' p q := by ext n; simp
  map_smul' c p := by ext n; simp

/-- The coefficients of `epsCoeff p`. -/
@[simp]
theorem coeff_epsCoeff (p : (DualNumber k)⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (epsCoeff p) = (PowerSeries.coeff n p).snd :=
  PowerSeries.coeff_mk n fun n => (PowerSeries.coeff n p).snd

/-- The Leibniz rule for the coefficient of `ε`. -/
theorem epsCoeff_mul (p q : (DualNumber k)⟦X⟧) :
    epsCoeff (p * q) = PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k) p * epsCoeff q +
      epsCoeff p * PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k) q := by
  ext n
  simp only [coeff_epsCoeff, PowerSeries.coeff_mul, map_add, PowerSeries.mapAlgHom_apply,
    PowerSeries.coeff_map, ← Finset.sum_add_distrib]
  rw [TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TrivSqZeroExt.snd_mul]
  simp

/-- A series over `k` modulo `ε`. -/
theorem fst_constant (p : k⟦X⟧) : PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k)
    (PowerSeries.mapAlgHom (Algebra.ofId k (DualNumber k)) p) = p := by
  ext n
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_map]
  rfl

/-- A series over `k` has no coefficient of `ε`. -/
theorem epsCoeff_constant (p : k⟦X⟧) :
    epsCoeff (PowerSeries.mapAlgHom (Algebra.ofId k (DualNumber k)) p) = 0 := by
  ext n
  rw [coeff_epsCoeff, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

/-- The constant series `ε` is zero modulo `ε`. -/
theorem fst_eps : PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k)
    (PowerSeries.C (DualNumber.eps : DualNumber k)) = 0 := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
  simp

/-- The constant series `ε` has coefficient `1` at `ε`. -/
theorem epsCoeff_eps : epsCoeff (PowerSeries.C (DualNumber.eps : DualNumber k)) = 1 := by
  ext n
  rw [coeff_epsCoeff, PowerSeries.coeff_C, PowerSeries.coeff_one]
  split_ifs <;> simp

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A tangent vector of `L⁺G` at the unit is the unit modulo `ε`. -/
theorem fst_tangent (γ : ArcGroup.tangent k H) :
    toConv ((PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k)).toLinearMap ∘ₗ
      (pointForm k H _ γ.1).ofConv) = 1 := by
  have h := congrArg (pointForm k H _) (MonoidHom.mem_ker.1 γ.2)
  rw [map_one] at h
  exact h

/-- The form `f ↦ ξ(f)` of the tangent vector `1 + ε ξ` of `L⁺G` at the unit. -/
def tangentForm (γ : ArcGroup.tangent k H) : AffineGroup.lieForms k H k⟦X⟧ :=
  ⟨epsCoeff ∘ₗ (pointForm k H _ γ.1).ofConv, fun a b => by
    have h : ∀ f, PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k) (γ.1.val.ofConv f) =
        algebraMap k k⟦X⟧ (counit f) := fun f =>
      LinearMap.congr_fun (congrArg ofConv (fst_tangent γ)) f
    change epsCoeff (γ.1.val.ofConv (a * b)) = _ * epsCoeff (γ.1.val.ofConv b) +
      epsCoeff (γ.1.val.ofConv a) * _
    rw [map_mul, epsCoeff_mul, h, h]⟩

/-- The form of a product of tangent vectors is the sum. -/
theorem tangentForm_mul (γ δ : ArcGroup.tangent k H) :
    tangentForm (γ * δ) = tangentForm γ + tangentForm δ := by
  refine Subtype.ext (toConv_injective ?_)
  have h := comp_convMul (PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k)) epsCoeff epsCoeff_mul
    (pointForm k H _ γ.1) (pointForm k H _ δ.1)
  rw [fst_tangent, fst_tangent, one_mul, mul_one, ← map_mul, add_comm] at h
  exact h

/-- The form of a tangent vector conjugated by an arc. -/
theorem tangentForm_conj (γ : ArcGroup k H k) (δ δ' : ArcGroup.tangent k H)
    (h : δ'.1 = pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k _)) γ * δ.1 *
      (pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k _)) γ)⁻¹) :
    toConv (tangentForm δ').1 =
      pointForm k H _ γ * toConv (tangentForm δ).1 * pointForm k H _ γ⁻¹ := by
  have h0 : ∀ γ : ArcGroup k H k, toConv (epsCoeff ∘ₗ (pointForm k H _
      (pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k _)) γ)).ofConv) = 0 := fun γ =>
    ofConv_injective (LinearMap.ext fun f => epsCoeff_constant (γ.val.ofConv f))
  have h1 : ∀ γ : ArcGroup k H k,
      toConv ((PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k)).toLinearMap ∘ₗ (pointForm k H _
        (pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k _)) γ)).ofConv) =
        pointForm k H _ γ := fun γ =>
    ofConv_injective (LinearMap.ext fun f => fst_constant (γ.val.ofConv f))
  have hmul := comp_convMul (H := H) (PowerSeries.mapAlgHom (TrivSqZeroExt.fstHom k k k)) epsCoeff
    epsCoeff_mul
  change toConv (epsCoeff ∘ₗ (pointForm k H _ δ'.1).ofConv) = _
  rw [h, map_mul, map_mul, hmul, hmul, ← map_inv, h0, h0, h1, h1, mul_zero, zero_add, zero_mul,
    add_zero]
  rfl

/-- Every form with values in `k[[t]]` is that of a tangent vector of `L⁺G`. -/
theorem exists_tangentForm_eq (φ : AffineGroup.lieForms k H k⟦X⟧) :
    ∃ γ : ArcGroup.tangent k H, tangentForm γ = φ := by
  let inc : k⟦X⟧ →ₐ[k] (DualNumber k)⟦X⟧ := PowerSeries.mapAlgHom (Algebra.ofId k (DualNumber k))
  let e : (DualNumber k)⟦X⟧ := PowerSeries.C DualNumber.eps
  have he : e * e = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  let φ' : AffineGroup.lieForms k H (DualNumber k)⟦X⟧ := ⟨inc.toLinearMap ∘ₗ φ.1, fun a b => by
    simp only [LinearMap.comp_apply, φ.2 a b, AlgHom.toLinearMap_apply, map_add, map_mul,
      AlgHom.commutes]⟩
  have hγ : ∀ f, (Points.ofAlgHom k H (infinitesimalHom e he φ')).val.ofConv f =
      algebraMap k _ (counit f) + e * inc (φ.1 f) := fun f => by
    rw [Points.val_ofAlgHom]
    rfl
  refine ⟨⟨Points.ofAlgHom k H (infinitesimalHom e he φ'), MonoidHom.mem_ker.2 ?_⟩, ?_⟩
  · refine Points.val_injective (AlgHom.ext fun f => ?_)
    rw [Points.val_pointsMap, AlgHom.comp_apply, hγ, map_add, map_mul, fst_eps, zero_mul, add_zero,
      AlgHom.commutes]
    rfl
  · refine Subtype.ext (LinearMap.ext fun f => ?_)
    change epsCoeff ((Points.ofAlgHom k H (infinitesimalHom e he φ')).val.ofConv f) = _
    rw [hγ, map_add, epsCoeff_mul, fst_eps, epsCoeff_eps, zero_mul, zero_add, one_mul,
      fst_constant, ← AlgHom.commutes inc, epsCoeff_constant, zero_add]

end Tangent

section Residue

variable {k : Type u} [Field k]

/-- The cocycle of `ĝ_κ` is `Res κ(du, v)`. -/
theorem cocycleMap_eq [CharZero k] {L : Type*} [LieRing L] [LieAlgebra k L]
    (Φ : LinearMap.BilinForm k L) (hΦ : Φ.lieInvariant L) (hs : Φ.IsSymm)
    (u v : formalLoopAlgebra k L) :
    cocycleMap k L Φ hΦ hs u v =
      (TrivialLieModule.equiv k _ k).symm ((Φ.baseChange (LaurentSeries k)
        ((LaurentSeries.eulerDerivation k).toLinearMap.rTensor _ u) v).coeff 0) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', HahnSeries.coeff_add]
  | tmul f x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv', HahnSeries.coeff_add]
    | tmul h y =>
      rw [LinearMap.rTensor_tmul, LinearMap.BilinForm.baseChange_tmul, HahnSeries.coeff_smul]
      rfl

variable (k) in
/-- The inclusion `k[[t]] → k((t))`. -/
abbrev arcMap : k⟦X⟧ →ₐ[k] LaurentSeries k :=
  IsScalarTower.toAlgHom k k⟦X⟧ (LaurentSeries k)

/-- The derivative `t d/dt` of a power series is divisible by `t`. -/
theorem eulerDerivation_arcMap (p : k⟦X⟧) : LaurentSeries.eulerDerivation k (arcMap k p) =
    arcMap k (PowerSeries.X * PowerSeries.derivative k p) := by
  ext n
  change (n : k) * (arcMap k p).coeff n = _
  rw [IsScalarTower.coe_toAlgHom', LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe,
    PowerSeries.coeff_coe]
  split_ifs with h
  · rw [mul_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
    rcases m with _ | m
    · simp
    · rw [Int.natAbs_natCast, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast
      ring

/-- The values of a convolution product of two linear maps lie in a submodule that contains the
products of their values. -/
theorem convMul_mem {H : Type*} [AddCommMonoid H] [Module k H] [Coalgebra k H] {S : Type*}
    [CommRing S] [Algebra k S] {A B : WithConv (H →ₗ[k] S)} {N : Submodule k S}
    (h : ∀ x y, A x * B y ∈ N) (f : H) : (A * B) f ∈ N := by
  rw [LinearMap.convMul_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add]; exact N.add_mem hx hy

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  (κ : LinearMap.BilinForm k (PointDerivation k H))

/-- The central term `u ↦ Res κ(γ⁻¹dγ, u)` of the adjoint action of a loop `γ` on `ĝ_κ`. -/
def residueTerm (γ : Points k H (LaurentSeries k)) :
    formalLoopAlgebra k (PointDerivation k H) →ₗ[k] k :=
  HahnSeries.coeff.linearMap 0 ∘ₗ (κ.baseChange (LaurentSeries k)
    (maurerCartan (LaurentSeries.eulerDerivation k) γ)).restrictScalars k

/-- The residue is the constant coefficient for the derivation `t d/dt`. -/
theorem residueTerm_apply (γ : Points k H (LaurentSeries k))
    (u : formalLoopAlgebra k (PointDerivation k H)) :
    residueTerm κ γ u = (κ.baseChange (LaurentSeries k)
      (maurerCartan (LaurentSeries.eulerDerivation k) γ) u).coeff 0 :=
  rfl

/-- The central term of the constant loop at the unit is zero. -/
theorem residueTerm_one : residueTerm κ (1 : Points k H (LaurentSeries k)) = 0 := by
  have h := maurerCartan_mul (LaurentSeries.eulerDerivation k) (1 : Points k H (LaurentSeries k)) 1
  rw [inv_one, map_one, Module.End.one_apply, mul_one, left_eq_add] at h
  refine LinearMap.ext fun u => ?_
  rw [residueTerm_apply, h, map_zero, LinearMap.zero_apply, HahnSeries.coeff_zero,
    LinearMap.zero_apply]

/-- For an arc `γ` the values of `γ⁻¹ t(dγ/dt)` are power series divisible by `t`. -/
theorem tensorForm_maurerCartan_arc (γ : ArcGroup k H k) (f : H) :
    tensorForm k H _ (maurerCartan (LaurentSeries.eulerDerivation k)
      (pointsMap k H (arcMap k) γ)) f ∈
        LinearMap.range ((arcMap k).toLinearMap ∘ₗ LinearMap.mulLeft k (PowerSeries.X : k⟦X⟧)) := by
  have h := toConv_tensorForm_maurerCartan (LaurentSeries.eulerDerivation k)
    (pointsMap k H (arcMap k) γ)
  change (toConv (tensorForm k H _ _)) f ∈ _
  rw [h]
  refine convMul_mem (fun x y => ?_) f
  refine ⟨γ⁻¹.val.ofConv x * PowerSeries.derivative k (γ.val.ofConv y), ?_⟩
  change arcMap k (PowerSeries.X * _) =
    arcMap k (γ⁻¹.val.ofConv x) * LaurentSeries.eulerDerivation k (arcMap k (γ.val.ofConv y))
  rw [mul_left_comm, map_mul, eulerDerivation_arcMap]

/-- The central term vanishes for an arc and an element of `𝔤[[t]]`. -/
theorem residueTerm_arc (γ : ArcGroup k H k) (u : k⟦X⟧ ⊗[k] PointDerivation k H) :
    residueTerm κ (pointsMap k H (arcMap k) γ) ((arcMap k).toLinearMap.rTensor _ u) = 0 := by
  obtain ⟨ι, _, a, b, hab⟩ := exists_coordinates.{u, u} k H
  let θ := maurerCartan (LaurentSeries.eulerDerivation k) (pointsMap k H (arcMap k) γ)
  have hθ : ∑ i, tensorForm k H _ θ (a i) ⊗ₜ b i = θ :=
    tensorForm_injective (hab _ _ (tensorForm_mem θ))
  rw [residueTerm_apply]
  change (κ.baseChange (LaurentSeries k) θ _).coeff 0 = 0
  rw [← hθ]
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, HahnSeries.coeff_add, hu, hv, add_zero]
  | tmul p x =>
    rw [map_sum, LinearMap.sum_apply, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨q, hq⟩ := tensorForm_maurerCartan_arc γ (a i)
    have hq' : tensorForm k H _ θ (a i) = arcMap k (PowerSeries.X * q) := hq.symm
    have h0 : (arcMap k (PowerSeries.X * q * p)).coeff 0 = 0 := by
      rw [IsScalarTower.coe_toAlgHom', LaurentSeries.coe_algebraMap, PowerSeries.coeff_coe,
        if_neg (lt_irrefl 0), mul_assoc]
      exact PowerSeries.coeff_zero_X_mul _
    rw [LinearMap.rTensor_tmul, LinearMap.BilinForm.baseChange_tmul, HahnSeries.coeff_smul, hq',
      AlgHom.toLinearMap_apply, ← map_mul, h0, smul_zero]

end Residue

section Loops

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  (hG : IsInvariantForm k H κ) (hs : κ.IsSymm)

/-- The adjoint action of a loop `γ ∈ G(k((t)))` on the affine Kac–Moody algebra `ĝ_κ`:
`u + c ↦ γ u γ⁻¹ + c + Res κ(γ⁻¹dγ, u)` for `u ∈ 𝔤((t))`.
See more: Beilinson–Drinfeld, Quantization of Hitchin, 2.5.1, formula (19) (`κ = -½ Tr(ad · ad)`).
Catalogue: infrastructure (the pair of rt-def-kazhdan-lusztig-category). -/
def adKacMoody (γ : Points k H (LaurentSeries k)) :
    FormalAffineKacMoody k (PointDerivation k H) κ hG.lieInvariant hs →ₗ⁅k⁆
      FormalAffineKacMoody k (PointDerivation k H) κ hG.lieInvariant hs where
  toFun x := ofProd _ (adjointPoints k H (LaurentSeries k) γ ((ofProd _).symm x).1,
    ((ofProd _).symm x).2 +
      (TrivialLieModule.equiv k _ k).symm (residueTerm κ γ ((ofProd _).symm x).1))
  map_add' x y := by
    rw [← of_add]; congr 1
    simp only [of_symm_add, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq,
      true_and]
    abel
  map_smul' r x := by
    rw [← of_smul]; congr 1
    simp only [of_symm_smul, Prod.smul_fst, Prod.smul_snd, map_smul, Prod.smul_mk, smul_add,
      RingHom.id_apply]
    rw [LinearMapClass.map_smul_of_tower]
  map_lie' {x y} := by
    simp only [bracket_ofTwoCocycle, Equiv.symm_apply_apply, trivial_lie_zero, adjointPoints_lie]
    congr 2
    simp only [add_zero, sub_zero]
    change cocycleMap k _ κ hG.lieInvariant hs _ _ + _ = cocycleMap k _ κ hG.lieInvariant hs _ _
    rw [cocycleMap_eq, cocycleMap_eq, residueTerm_apply, ← map_add, ← HahnSeries.coeff_add]
    exact congrArg (fun f : LaurentSeries k => (TrivialLieModule.equiv k _ k).symm (f.coeff 0))
      (hG.rTensor_adjointPoints _ γ _ _).symm

/-- The value of the adjoint action on `u + c`. -/
theorem adKacMoody_ofProd (γ : Points k H (LaurentSeries k)) (p) :
    adKacMoody hG hs γ (ofProd _ p) = ofProd _ (adjointPoints k H (LaurentSeries k) γ p.1,
      p.2 + (TrivialLieModule.equiv k _ k).symm (residueTerm κ γ p.1)) :=
  rfl

/-- The unit acts trivially on `ĝ_κ`. -/
theorem adKacMoody_one (x : FormalAffineKacMoody k (PointDerivation k H) κ hG.lieInvariant hs) :
    adKacMoody hG hs 1 x = x := by
  obtain ⟨p, rfl⟩ := (ofProd _).surjective x
  rw [adKacMoody_ofProd, residueTerm_one, map_one, Module.End.one_apply, LinearMap.zero_apply,
    map_zero, add_zero]

/-- A product of loops acts on `ĝ_κ` by the composition. -/
theorem adKacMoody_mul (γ δ : Points k H (LaurentSeries k))
    (x : FormalAffineKacMoody k (PointDerivation k H) κ hG.lieInvariant hs) :
    adKacMoody hG hs (γ * δ) x = adKacMoody hG hs γ (adKacMoody hG hs δ x) := by
  obtain ⟨p, rfl⟩ := (ofProd _).surjective x
  have h : residueTerm κ (γ * δ) p.1 =
      residueTerm κ γ (adjointPoints k H (LaurentSeries k) δ p.1) + residueTerm κ δ p.1 := by
    rw [residueTerm_apply, hG.maurerCartan_mul]
    rfl
  rw [adKacMoody_ofProd, adKacMoody_ofProd, adKacMoody_ofProd, h, map_mul, Module.End.mul_apply,
    map_add]
  refine congrArg (fun c => ofProd _ (_, c)) ?_
  rw [add_assoc]
  exact congrArg _ (add_comm _ _)

/-- Loops fix the central element of `ĝ_κ`. -/
theorem adKacMoody_central (γ : Points k H (LaurentSeries k)) :
    adKacMoody hG hs γ (one k (PointDerivation k H) κ hG.lieInvariant hs) =
      one k (PointDerivation k H) κ hG.lieInvariant hs := by
  refine (adKacMoody_ofProd hG hs γ _).trans ?_
  simp only [map_zero, add_zero]
  rfl

/-- The algebra map of `U_κ(ĝ)` that extends the adjoint action of a loop on `ĝ_κ`. -/
def adEnveloping (γ : Points k H (LaurentSeries k)) :
    Enveloping k (PointDerivation k H) κ hG.lieInvariant hs →ₐ[k]
      Enveloping k (PointDerivation k H) κ hG.lieInvariant hs :=
  RingQuot.liftAlgHom k ⟨UniversalEnvelopingAlgebra.lift k
      ((ofLie k (PointDerivation k H) κ hG.lieInvariant hs).comp (adKacMoody hG hs γ)),
    fun x y h => by
      obtain ⟨rfl, rfl⟩ := h
      rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, adKacMoody_central,
        ofLie_one, map_one]⟩

/-- On the elements of `ĝ_κ` it is the adjoint action. -/
theorem adEnveloping_ofLie (γ : Points k H (LaurentSeries k))
    (x : FormalAffineKacMoody k (PointDerivation k H) κ hG.lieInvariant hs) :
    adEnveloping hG hs γ (ofLie k (PointDerivation k H) κ hG.lieInvariant hs x) =
      ofLie k (PointDerivation k H) κ hG.lieInvariant hs (adKacMoody hG hs γ x) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ..).trans (UniversalEnvelopingAlgebra.lift_ι_apply ..)

omit [CharZero k] in
/-- Two algebra maps from `U_κ(ĝ)` that agree on `ĝ_κ` are equal. -/
theorem enveloping_algHom_ext [CharZero k] {A : Type*} [Ring A] [Algebra k A] {g : Type*}
    [LieRing g] [LieAlgebra k g] {Φ : LinearMap.BilinForm k g} {hΦ : Φ.lieInvariant g}
    {hs : Φ.IsSymm} {f f' : Enveloping k g Φ hΦ hs →ₐ[k] A}
    (h : ∀ x, f (ofLie k g Φ hΦ hs x) = f' (ofLie k g Φ hΦ hs x)) : f = f' := by
  refine RingQuot.ringQuot_ext' k _ _ (UniversalEnvelopingAlgebra.hom_ext k ?_)
  ext x : 1
  exact h x

/-- The adjoint action of the loop group `G(k((t)))` on `U_κ(ĝ)`. -/
def adEquiv : Points k H (LaurentSeries k) →*
    (Enveloping k (PointDerivation k H) κ hG.lieInvariant hs ≃ₐ[k]
      Enveloping k (PointDerivation k H) κ hG.lieInvariant hs) where
  toFun γ := AlgEquiv.ofAlgHom (adEnveloping hG hs γ) (adEnveloping hG hs γ⁻¹)
    (enveloping_algHom_ext fun x => by
      rw [AlgHom.comp_apply, adEnveloping_ofLie, adEnveloping_ofLie, ← adKacMoody_mul,
        mul_inv_cancel, adKacMoody_one, AlgHom.id_apply])
    (enveloping_algHom_ext fun x => by
      rw [AlgHom.comp_apply, adEnveloping_ofLie, adEnveloping_ofLie, ← adKacMoody_mul,
        inv_mul_cancel, adKacMoody_one, AlgHom.id_apply])
  map_one' := AlgEquiv.coe_toAlgHom_injective (enveloping_algHom_ext fun x => by
    change adEnveloping hG hs 1 _ = _
    rw [adEnveloping_ofLie, adKacMoody_one]
    rfl)
  map_mul' γ δ := AlgEquiv.coe_toAlgHom_injective (enveloping_algHom_ext fun x => by
    change adEnveloping hG hs (γ * δ) _ = adEnveloping hG hs γ (adEnveloping hG hs δ _)
    rw [adEnveloping_ofLie, adEnveloping_ofLie, adEnveloping_ofLie, adKacMoody_mul])

end Loops

section Pair

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The elements of `𝔤[[t]]` are the image of `k[[t]] ⊗ 𝔤`. -/
theorem range_arcMap : LinearMap.range ((arcMap k).toLinearMap.rTensor (PointDerivation k H)) =
    FormalLoopAlgebra.congruence k (PointDerivation k H) 0 := by
  rw [FormalLoopAlgebra.congruence]
  congr 2
  ext p : 1
  simp

variable [Algebra.FiniteType k H]

/-- The element `ξ` of `𝔤[[t]] ⊂ 𝔤((t))` of a tangent vector `1 + ε ξ` of `L⁺G` at the unit. -/
def arcLoop (γ : ArcGroup.tangent k H) : formalLoopAlgebra k (PointDerivation k H) :=
  (arcMap k).toLinearMap.rTensor _ ((formsEquiv k H k⟦X⟧).symm (tangentForm γ))

/-- The element of a product of tangent vectors is the sum. -/
theorem arcLoop_mul (γ δ : ArcGroup.tangent k H) : arcLoop (γ * δ) = arcLoop γ + arcLoop δ := by
  rw [arcLoop, tangentForm_mul, map_add, map_add]
  rfl

/-- Conjugation of a tangent vector by an arc is the adjoint action on `𝔤[[t]]`. -/
theorem arcLoop_conj (γ : ArcGroup k H k) (δ δ' : ArcGroup.tangent k H)
    (h : δ'.1 = pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k _)) γ * δ.1 *
      (pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k _)) γ)⁻¹) :
    arcLoop δ' = adjointPoints k H (LaurentSeries k) (pointsMap k H (arcMap k) γ) (arcLoop δ) := by
  rw [arcLoop, arcLoop, adjointPoints_pointsMap]
  refine congrArg _ (tensorForm_injective (toConv_injective ?_))
  rw [toConv_tensorForm_adjointPoints, tensorForm_formsEquiv_symm, tensorForm_formsEquiv_symm,
    tangentForm_conj γ δ δ' h]

variable [CharZero k] {κ : LinearMap.BilinForm k (PointDerivation k H)}
  (hG : IsInvariantForm k H κ) (hs : κ.IsSymm)

/-- The class of a loop in `U_κ(ĝ)` is additive. -/
theorem loop_add {g : Type*} [LieRing g] [LieAlgebra k g] {Φ : LinearMap.BilinForm k g}
    {hΦ : Φ.lieInvariant g} {hs : Φ.IsSymm} (u v : formalLoopAlgebra k g) :
    loop k g Φ hΦ hs (u + v) = loop k g Φ hΦ hs u + loop k g Φ hΦ hs v := by
  change ofLie k g Φ hΦ hs _ = ofLie k g Φ hΦ hs _ + ofLie k g Φ hΦ hs _
  rw [← map_add, ← of_add, Prod.mk_add_mk, add_zero]

/-- An arc acts on `𝔤[[t]]` by conjugation alone. -/
theorem adKacMoody_arcLoop (γ : ArcGroup k H k) (δ : ArcGroup.tangent k H) :
    adKacMoody hG hs (pointsMap k H (arcMap k) γ) (ofProd _ (arcLoop δ, 0)) = ofProd _
      (adjointPoints k H (LaurentSeries k) (pointsMap k H (arcMap k) γ) (arcLoop δ), 0) := by
  have h : residueTerm κ (pointsMap k H (arcMap k) γ) (arcLoop δ) = 0 := residueTerm_arc κ γ _
  rw [adKacMoody_ofProd, h, map_zero, add_zero]

/-- The **Harish-Chandra pair** `(ĝ_κ, L⁺G)` of a group `G = Spec H` of finite type with Lie
algebra `𝔤`, and a symmetric form `κ` on `𝔤` invariant under `G`: the arcs `γ ∈ G(k[[t]])` act on
`U_κ(ĝ)` by `u ↦ γ u γ⁻¹ + Res κ(γ⁻¹dγ, u)` for `u ∈ 𝔤((t))`, and the tangent vector `1 + ε ξ` of
`L⁺G` at the unit goes to `ξ ∈ 𝔤[[t]]`.
See more: Gaitsgory, *Outline* (Langlands for `GL(2)`), §10.1.1.
Catalogue: infrastructure (the pair of rt-def-kazhdan-lusztig-category). -/
def arcPair : ArcGroup.HarishChandraPair k H (PointDerivation k H) κ hG.lieInvariant hs where
  Ad := (adEquiv hG hs).comp (pointsMap k H (arcMap k))
  lie γ := loop k (PointDerivation k H) κ hG.lieInvariant hs (arcLoop γ)
  lie_mul γ δ := by rw [arcLoop_mul, loop_add]
  lie_mem γ := ⟨_, by rw [← range_arcMap]; exact ⟨_, rfl⟩, rfl⟩
  lie_surj u hu := by
    rw [← range_arcMap] at hu
    obtain ⟨v, rfl⟩ := hu
    obtain ⟨γ, hγ⟩ := exists_tangentForm_eq (formsEquiv k H k⟦X⟧ v)
    exact ⟨γ, by rw [arcLoop, hγ, LinearEquiv.symm_apply_apply]⟩
  Ad_lie γ δ := by
    refine (adEnveloping_ofLie hG hs _ _).trans ?_
    rw [adKacMoody_arcLoop]
    exact congrArg (loop k (PointDerivation k H) κ hG.lieInvariant hs)
      (arcLoop_conj γ δ _ rfl).symm

end Pair

/-- The critical form, minus one half of the Killing form, is symmetric. -/
theorem isSymm_kacMoodyForm {k : Type*} [Field k] [CharZero k] (g : Type*) [LieRing g]
    [LieAlgebra k g] [FiniteDimensional k g] : (kacMoodyForm k g).IsSymm :=
  ⟨fun x y => by simp only [kacMoodyForm, LinearMap.smul_apply, LieModule.traceForm_comm k g g x y]⟩

/-- The critical form, minus one half of the Killing form, is invariant under the adjoint action of
the group. -/
theorem isInvariantForm_kacMoodyForm {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] :
    IsInvariantForm k H (kacMoodyForm k (PointDerivation k H)) :=
  isInvariantForm_killingForm.smul _

end ComplementaryLemmas.ArcPair
