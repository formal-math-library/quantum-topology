/-
The adjoint action of the points of an affine group with values in any algebra.
-/
import Canon.AffineGroup.GaugeTransform
import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AdjointRepresentation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The adjoint action over an algebra

Let `G = Spec H` be an affine group of finite type over a field `k` and `S` a commutative
`k`-algebra.  The points of `G` with values in `S` act on `S ⊗ Lie G` by `u ↦ γ u γ⁻¹`.  This
product is taken in the convolution algebra of linear maps `H → S`, which contains both the points
and, as the forms with the Leibniz rule at the unit, `S ⊗ Lie G`.  For a derivation `D` of `S` the
same algebra contains `γ⁻¹ D(γ)`, an element of `S ⊗ Lie G`.

## Main definitions

All names are in `ComplementaryLemmas.AdjointPoints`.

* `adjointPoints k H S`: the adjoint action of `G(S)` on `S ⊗ Lie G`.
* `maurerCartan D γ`: the element `γ⁻¹ D(γ)`.
* `infinitesimalPoint e he u`: the point `1 + e u` for `e * e = 0`.
* `IsInvariantForm k H κ`: the bilinear form `κ` on `Lie G` is invariant under `G`.

## Main results

* `rTensor_adjointPoints`: `D(γ u γ⁻¹) = γ (D(u) + [γ⁻¹ D(γ), u]) γ⁻¹`.
* `isInvariantForm_killingForm`: the Killing form is invariant under `G`.
-/

universe u v w

noncomputable section

open WithConv Coalgebra HopfAlgebra LieAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.AdjointPoints

section Forms

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (S : Type w)
  [CommRing S] [Algebra k S]

/-- The element `∑ sᵢ ⊗ ξᵢ` of `S ⊗ Lie G` as the linear map `f ↦ ∑ ξᵢ(f) sᵢ` on the functions
of `G = Spec H`. -/
def tensorForm : S ⊗[k] PointDerivation k H →ₗ[S] H →ₗ[k] S :=
  LinearMap.liftBaseChange S
    ((Algebra.linearMap k S).compRight k ∘ₗ PointDerivation.toForm k H)

variable {k H S}

/-- The values of a pure tensor. -/
@[simp]
theorem tensorForm_tmul (s : S) (ξ : PointDerivation k H) (f : H) :
    tensorForm k H S (s ⊗ₜ ξ) f = s * algebraMap k S (PointDerivation.toForm k H ξ f) :=
  rfl

/-- The form of an element of `S ⊗ Lie G` has the Leibniz rule at the unit. -/
theorem tensorForm_mem (u : S ⊗[k] PointDerivation k H) :
    tensorForm k H S u ∈ AffineGroup.lieForms k H S := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | tmul s ξ =>
    intro a b
    simp only [tensorForm_tmul, PointDerivation.toForm_mul, map_add, map_mul]
    ring

/-- The bracket of `S ⊗ Lie G` is the commutator of the convolution product. -/
theorem toConv_tensorForm_lie (u v : S ⊗[k] PointDerivation k H) :
    toConv (tensorForm k H S ⁅u, v⁆) =
      toConv (tensorForm k H S u) * toConv (tensorForm k H S v) -
        toConv (tensorForm k H S v) * toConv (tensorForm k H S u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' =>
    simp only [add_lie, map_add, toConv_add, hu, hu', add_mul, mul_add]
    abel
  | tmul s ξ =>
    induction v using TensorProduct.induction_on with
    | zero => rw [lie_zero (s ⊗ₜ[k] ξ : S ⊗[k] PointDerivation k H)]; simp
    | add v v' hv hv' =>
      rw [lie_add (s ⊗ₜ[k] ξ : S ⊗[k] PointDerivation k H)]
      simp only [map_add, toConv_add, hv, hv', add_mul, mul_add]
      abel
    | tmul t η =>
      have key : ∀ (s t : S) (ξ η : PointDerivation k H) (f : H),
          (toConv (tensorForm k H S (s ⊗ₜ ξ)) * toConv (tensorForm k H S (t ⊗ₜ η))) f =
            s * t * algebraMap k S ((toConv (PointDerivation.toForm k H ξ) *
              toConv (PointDerivation.toForm k H η)) f) := by
        intro s t ξ η f
        simp only [LinearMap.convMul_apply]
        induction comul (R := k) f using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy, mul_add]
        | tmul a b =>
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, tensorForm_tmul, map_mul]
          ring
      ext f
      change tensorForm k H S ⁅s ⊗ₜ[k] ξ, t ⊗ₜ[k] η⁆ f =
        (toConv (tensorForm k H S (s ⊗ₜ ξ)) * toConv (tensorForm k H S (t ⊗ₜ η))) f -
          (toConv (tensorForm k H S (t ⊗ₜ η)) * toConv (tensorForm k H S (s ⊗ₜ ξ))) f
      rw [key, key, LieAlgebra.ExtendScalars.bracket_tmul, tensorForm_tmul,
        PointDerivation.toForm_lie, map_sub]
      ring

/-- An element of `S ⊗ Lie G` is determined by its values. -/
theorem tensorForm_injective : Function.Injective (tensorForm k H S) := by
  have h : ∀ u : S ⊗[k] PointDerivation k H,
      tensorForm k H S u = evalTensor k H S (TensorProduct.comm k _ _ u) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul s ξ =>
      ext f
      rw [TensorProduct.comm_tmul, evalTensor_tmul, tensorForm_tmul, Algebra.smul_def, mul_comm]
  intro u v huv
  rw [h, h] at huv
  exact (TensorProduct.comm k _ _).injective (evalTensor_injective huv)

variable [Algebra.FiniteType k H]

variable (k H) in
/-- There are finitely many functions `aᵢ` and tangent vectors `bᵢ` such that every Lie algebra
valued form `φ` is `∑ φ(aᵢ) ⊗ bᵢ`. -/
theorem exists_coordinates : ∃ (ι : Type u) (_ : Fintype ι) (a : ι → H)
    (b : ι → PointDerivation k H), ∀ (S : Type w) [CommRing S] [Algebra k S] (φ : H →ₗ[k] S),
      φ ∈ AffineGroup.lieForms k H S → tensorForm k H S (∑ i, φ (a i) ⊗ₜ b i) = φ := by
  classical
  let b := Module.Free.chooseBasis k (PointDerivation k H)
  obtain ⟨a, ha⟩ := exists_dual_elements b
  refine ⟨_, inferInstance, a, b, fun S _ _ φ hφ => LinearMap.ext fun f => ?_⟩
  refine (eq_of_sub_eq_zero ((Module.forall_dual_apply_eq_zero_iff k _).1 fun l => ?_))
  let η : PointDerivation k H := PointDerivation.mk (l ∘ₗ φ) fun x y => by
    rw [LinearMap.comp_apply, hφ x y, ← Algebra.smul_def, mul_comm (φ x), ← Algebra.smul_def,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (counit (R := k) y)]
    rfl
  have hη : ∀ g, PointDerivation.toForm k H η g = l (φ g) := fun g => rfl
  have hb : η = ∑ j, l (φ (a j)) • b j := by
    conv_lhs => rw [← b.sum_repr η]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • b j) ?_
    have := congrArg (fun ξ => PointDerivation.toForm k H ξ (a j)) (b.sum_repr η)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ha, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this.trans (hη _)
  have := congrArg (fun ξ => PointDerivation.toForm k H ξ f) hb
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hη] at this
  rw [map_sub, map_sum, LinearMap.sum_apply, map_sum, this, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensorForm_tmul, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- For a group of finite type every Lie algebra valued form comes from `S ⊗ Lie G`. -/
theorem exists_tensorForm_eq {φ : H →ₗ[k] S} (hφ : φ ∈ AffineGroup.lieForms k H S) :
    ∃ u, tensorForm k H S u = φ :=
  let ⟨_, _, _, _, h⟩ := exists_coordinates k H
  ⟨_, h S φ hφ⟩

variable (k H S) in
/-- `S ⊗ Lie G` as the Lie algebra valued forms with coefficients in `S`, for `G` of finite
type. -/
def formsEquiv : S ⊗[k] PointDerivation k H ≃ₗ[S] AffineGroup.lieForms k H S :=
  LinearEquiv.ofBijective ((tensorForm k H S).codRestrict _ tensorForm_mem)
    ⟨fun _ _ h => tensorForm_injective (congrArg Subtype.val h),
      fun φ => (exists_tensorForm_eq φ.2).imp fun _ h => Subtype.ext h⟩

/-- The form that `formsEquiv` gives. -/
theorem coe_formsEquiv (u : S ⊗[k] PointDerivation k H) :
    (formsEquiv k H S u : H →ₗ[k] S) = tensorForm k H S u :=
  rfl

/-- The values of the element of `S ⊗ Lie G` of a form. -/
theorem tensorForm_formsEquiv_symm (φ : AffineGroup.lieForms k H S) :
    tensorForm k H S ((formsEquiv k H S).symm φ) = φ := by
  rw [← coe_formsEquiv, LinearEquiv.apply_symm_apply]

omit [Algebra.FiniteType k H] in
variable (k H S) in
/-- A point of `G` with values in `S` as an element of the convolution algebra of linear maps
`H → S`. -/
def pointForm : Points k H S →* WithConv (H →ₗ[k] S) :=
  (AffineGroup.Points.toLinear (k := k) (H := H) (S := S)).comp (Units.coeHom _)

omit [Algebra.FiniteType k H] in
/-- The values of a point. -/
theorem pointForm_apply (γ : Points k H S) (f : H) : pointForm k H S γ f = γ.val.ofConv f :=
  rfl

omit [Algebra.FiniteType k H] in
/-- A conjugate of a form with the Leibniz rule at the unit has it too. -/
theorem isLeibnizAt_conj (γ : Points k H S) {A : WithConv (H →ₗ[k] S)}
    (hA : AffineGroup.IsLeibnizAt 1 A) :
    AffineGroup.IsLeibnizAt 1 (pointForm k H S γ * A * pointForm k H S γ⁻¹) := by
  let g : AffineGroup.Points k H S := γ.val
  let g' : AffineGroup.Points k H S := γ⁻¹.val
  have h := (hA.point_mul g).mul_point g'
  rwa [mul_one, show g * g' = 1 from γ.mul_inv] at h

/-- Conjugation by a point on `S ⊗ Lie G`. -/
def conjTensor (γ : Points k H S) : Module.End S (S ⊗[k] PointDerivation k H) where
  toFun u := (formsEquiv k H S).symm
    ⟨(pointForm k H S γ * toConv (tensorForm k H S u) * pointForm k H S γ⁻¹).ofConv,
      isLeibnizAt_conj γ (tensorForm_mem u)⟩
  map_add' u v := by
    rw [← map_add]
    congr 1
    ext f
    simp [mul_add, add_mul]
  map_smul' s u := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext f
    simp

/-- The form of a conjugate. -/
theorem toConv_tensorForm_conjTensor (γ : Points k H S) (u : S ⊗[k] PointDerivation k H) :
    toConv (tensorForm k H S (conjTensor γ u)) =
      pointForm k H S γ * toConv (tensorForm k H S u) * pointForm k H S γ⁻¹ :=
  congrArg toConv (tensorForm_formsEquiv_symm _)

variable (k H S) in
/-- The adjoint action of the points of `G = Spec H` with values in `S` on `S ⊗ Lie G`: `γ` takes
`u` to `γ u γ⁻¹`, computed in the convolution algebra of linear maps `H → S`. -/
def adjointPoints : Representation S (Points k H S) (S ⊗[k] PointDerivation k H) where
  toFun := conjTensor
  map_one' := LinearMap.ext fun u => tensorForm_injective <| toConv_injective <| by
    rw [toConv_tensorForm_conjTensor, inv_one, map_one, one_mul, mul_one, Module.End.one_apply]
  map_mul' γ δ := LinearMap.ext fun u => tensorForm_injective <| toConv_injective <| by
    simp only [Module.End.mul_apply, toConv_tensorForm_conjTensor, mul_inv_rev, map_mul, mul_assoc]

/-- The form of `γ u γ⁻¹`. -/
theorem toConv_tensorForm_adjointPoints (γ : Points k H S) (u : S ⊗[k] PointDerivation k H) :
    toConv (tensorForm k H S (adjointPoints k H S γ u)) =
      pointForm k H S γ * toConv (tensorForm k H S u) * pointForm k H S γ⁻¹ :=
  toConv_tensorForm_conjTensor γ u

/-- The adjoint action respects the bracket. -/
theorem adjointPoints_lie (γ : Points k H S) (u v : S ⊗[k] PointDerivation k H) :
    adjointPoints k H S γ ⁅u, v⁆ = ⁅adjointPoints k H S γ u, adjointPoints k H S γ v⁆ := by
  have h : pointForm k H S γ⁻¹ * pointForm k H S γ = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  refine tensorForm_injective (toConv_injective ?_)
  rw [toConv_tensorForm_adjointPoints, toConv_tensorForm_lie, toConv_tensorForm_lie,
    toConv_tensorForm_adjointPoints, toConv_tensorForm_adjointPoints, mul_sub, sub_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (pointForm k H S γ⁻¹) (pointForm k H S γ), h, one_mul,
    ← mul_assoc (pointForm k H S γ⁻¹) (pointForm k H S γ), h, one_mul]

/-- For points with values in `k` this is the adjoint representation of `G`. -/
theorem adjointPoints_one_tmul (g : Points k H k) (ξ : PointDerivation k H) :
    adjointPoints k H k g (1 ⊗ₜ ξ) = 1 ⊗ₜ lieAdjointRepresentation k H g.val ξ := by
  have h : ∀ η : PointDerivation k H, tensorForm k H k (1 ⊗ₜ η) = PointDerivation.toForm k H η :=
    fun η => LinearMap.ext fun f => by simp
  refine tensorForm_injective (toConv_injective ?_)
  rw [toConv_tensorForm_adjointPoints, h, h, lieAdjointRepresentation_apply,
    PointDerivation.toConv_toForm_adjoint]
  have hi : g⁻¹.val = toConv (pointInv g.val.ofConv) := Units.val_inv_eq_inv_val g
  change _ = _ * toConv (toConv (pointInv g.val.ofConv)).ofConv.toLinearMap
  rw [← hi]
  rfl

end Forms

section MaurerCartan

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {S : Type w}
  [CommRing S] [Algebra k S]

/-- A linear map of the coefficients acts on the values of a form. -/
theorem tensorForm_rTensor {S' : Type*} [CommRing S'] [Algebra k S'] (φ : S →ₗ[k] S')
    (u : S ⊗[k] PointDerivation k H) :
    tensorForm k H S' (φ.rTensor _ u) = φ ∘ₗ tensorForm k H S u := by
  induction u using TensorProduct.induction_on with
  | zero => ext; simp
  | add u v hu hv => ext; simp [hu, hv]
  | tmul s ξ =>
    ext f
    rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, tensorForm_tmul, tensorForm_tmul, mul_comm,
      ← Algebra.smul_def, mul_comm, ← Algebra.smul_def, map_smul]

/-- The form `γ⁻¹ D(γ)` has the Leibniz rule at the unit. -/
theorem isLeibnizAt_maurerCartan (D : Derivation k S S) (γ : Points k H S) :
    AffineGroup.IsLeibnizAt 1 (pointForm k H S γ⁻¹ *
      toConv ((D : S →ₗ[k] S) ∘ₗ (pointForm k H S γ).ofConv)) := by
  let g : AffineGroup.Points k H S := γ.val
  let g' : AffineGroup.Points k H S := γ⁻¹.val
  have h := (AffineGroup.isLeibnizAt_derivation D g).point_mul g'
  rwa [show g' * g = 1 from γ.inv_mul] at h

variable [Algebra.FiniteType k H]

/-- The element `γ⁻¹ D(γ)` of `S ⊗ Lie G` for a point `γ` of `G` with values in `S` and a
derivation `D` of `S`: the pullback along `γ` of the left-invariant Maurer–Cartan form, evaluated
at `D`. -/
def maurerCartan (D : Derivation k S S) (γ : Points k H S) : S ⊗[k] PointDerivation k H :=
  (formsEquiv k H S).symm ⟨_, isLeibnizAt_maurerCartan D γ⟩

/-- The form of `γ⁻¹ D(γ)`. -/
theorem toConv_tensorForm_maurerCartan (D : Derivation k S S) (γ : Points k H S) :
    toConv (tensorForm k H S (maurerCartan D γ)) = pointForm k H S γ⁻¹ *
      toConv ((D : S →ₗ[k] S) ∘ₗ (pointForm k H S γ).ofConv) :=
  congrArg toConv (tensorForm_formsEquiv_symm _)

/-- The cocycle rule `(γδ)⁻¹ D(γδ) = δ⁻¹ (γ⁻¹ D(γ)) δ + δ⁻¹ D(δ)`. -/
theorem maurerCartan_mul (D : Derivation k S S) (γ δ : Points k H S) :
    maurerCartan D (γ * δ) =
      adjointPoints k H S δ⁻¹ (maurerCartan D γ) + maurerCartan D δ := by
  have h : pointForm k H S γ⁻¹ * pointForm k H S γ = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  refine tensorForm_injective (toConv_injective ?_)
  rw [map_add, toConv_add, toConv_tensorForm_adjointPoints, toConv_tensorForm_maurerCartan,
    toConv_tensorForm_maurerCartan, toConv_tensorForm_maurerCartan, map_mul, mul_inv_rev, map_mul,
    AffineGroup.derivation_comp_mul, inv_inv, mul_add]
  simp only [mul_assoc]
  rw [← mul_assoc (pointForm k H S γ⁻¹) (pointForm k H S γ), h, one_mul]

/-- `D(γ u γ⁻¹) = γ (D(u) + [γ⁻¹ D(γ), u]) γ⁻¹`. -/
theorem rTensor_adjointPoints (D : Derivation k S S) (γ : Points k H S)
    (u : S ⊗[k] PointDerivation k H) :
    (D : S →ₗ[k] S).rTensor _ (adjointPoints k H S γ u) =
      adjointPoints k H S γ ((D : S →ₗ[k] S).rTensor _ u + ⁅maurerCartan D γ, u⁆) := by
  have h : pointForm k H S γ * pointForm k H S γ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have h' : pointForm k H S γ⁻¹ * pointForm k H S γ = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hD : toConv ((D : S →ₗ[k] S) ∘ₗ (pointForm k H S γ⁻¹).ofConv) = -(pointForm k H S γ⁻¹ *
      toConv ((D : S →ₗ[k] S) ∘ₗ (pointForm k H S γ).ofConv) * pointForm k H S γ⁻¹) := by
    have h1 := AffineGroup.derivation_comp_mul D (pointForm k H S γ) (pointForm k H S γ⁻¹)
    have h0 : toConv ((D : S →ₗ[k] S) ∘ₗ (1 : WithConv (H →ₗ[k] S)).ofConv) = 0 := by
      ext f
      exact D.map_algebraMap _
    rw [h, h0] at h1
    rw [eq_neg_iff_add_eq_zero, ← mul_zero (pointForm k H S γ⁻¹), h1, mul_add, ← mul_assoc,
      ← mul_assoc (pointForm k H S γ⁻¹) (pointForm k H S γ), h', one_mul, add_comm]
  refine tensorForm_injective (toConv_injective ?_)
  rw [tensorForm_rTensor, toConv_tensorForm_adjointPoints, map_add, toConv_add,
    toConv_tensorForm_lie, toConv_tensorForm_maurerCartan, tensorForm_rTensor]
  have h2 := AffineGroup.derivation_comp_mul D
    (pointForm k H S γ * toConv (tensorForm k H S u)) (pointForm k H S γ⁻¹)
  rw [← toConv_tensorForm_adjointPoints, ofConv_toConv, AffineGroup.derivation_comp_mul, hD] at h2
  rw [h2]
  have h3 : ∀ A, pointForm k H S γ * (pointForm k H S γ⁻¹ * A) = A := fun A => by
    rw [← mul_assoc, h, one_mul]
  simp only [mul_assoc, mul_neg, mul_add, mul_sub, add_mul, sub_mul, h3]
  abel

end MaurerCartan

section Naturality

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The adjoint action is natural in the coefficients. -/
theorem adjointPoints_pointsMap {S : Type v} [CommRing S] [Algebra k S] {S' : Type w} [CommRing S']
    [Algebra k S'] (φ : S →ₐ[k] S') (γ : Points k H S) (u : S ⊗[k] PointDerivation k H) :
    adjointPoints k H S' (pointsMap k H φ γ) (φ.toLinearMap.rTensor _ u) =
      φ.toLinearMap.rTensor _ (adjointPoints k H S γ u) := by
  have h : ∀ γ : Points k H S, toConv (φ.toLinearMap ∘ₗ (pointForm k H S γ).ofConv) =
      pointForm k H S' (pointsMap k H φ γ) := fun _ => rfl
  refine tensorForm_injective (toConv_injective ?_)
  rw [toConv_tensorForm_adjointPoints, tensorForm_rTensor, tensorForm_rTensor, ← map_inv, ← h, ← h]
  have h2 := toConv_tensorForm_adjointPoints γ u
  rw [← ofConv_toConv (tensorForm k H S (adjointPoints k H S γ u)), h2,
    LinearMap.algHom_comp_convMul_distrib, LinearMap.algHom_comp_convMul_distrib]

end Naturality

section Infinitesimal

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {S : Type w}
  [CommRing S] [Algebra k S]

/-- The algebra map `f ↦ f(1) + e φ(f)`, for an element `e` of square zero and a Lie algebra
valued form `φ`. -/
def infinitesimalHom (e : S) (he : e * e = 0) (φ : AffineGroup.lieForms k H S) : H →ₐ[k] S :=
  AlgHom.ofLinearMap (Algebra.linearMap k S ∘ₗ counit + e • φ.1)
    (by
      have h : φ.1 1 = 0 := by simpa [Bialgebra.counit_one] using φ.2 1 1
      simp [h, Bialgebra.counit_one])
    fun a b => by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
        LinearMap.smul_apply, smul_eq_mul, Bialgebra.counit_mul, map_mul, φ.2 a b]
      linear_combination (-φ.1 a * φ.1 b) * he

/-- The point `1 + e u` of `G`, for an element `e` of square zero and `u ∈ S ⊗ Lie G`. -/
def infinitesimalPoint (e : S) (he : e * e = 0) (u : S ⊗[k] PointDerivation k H) : Points k H S :=
  Points.ofAlgHom k H (infinitesimalHom e he ⟨_, tensorForm_mem u⟩)

/-- The form of the point `1 + e u`. -/
theorem pointForm_infinitesimalPoint (e : S) (he : e * e = 0) (u : S ⊗[k] PointDerivation k H) :
    pointForm k H S (infinitesimalPoint e he u) = 1 + e • toConv (tensorForm k H S u) := by
  ext f
  rw [pointForm_apply, infinitesimalPoint, Points.val_ofAlgHom]
  rfl

/-- The form of the inverse `1 - e u` of the point `1 + e u`. -/
theorem pointForm_infinitesimalPoint_inv (e : S) (he : e * e = 0)
    (u : S ⊗[k] PointDerivation k H) :
    pointForm k H S (infinitesimalPoint e he u)⁻¹ = 1 - e • toConv (tensorForm k H S u) := by
  have h1 : pointForm k H S (infinitesimalPoint e he u)⁻¹ *
      pointForm k H S (infinitesimalPoint e he u) = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : pointForm k H S (infinitesimalPoint e he u) *
      (1 - e • toConv (tensorForm k H S u)) = 1 := by
    rw [pointForm_infinitesimalPoint]
    simp only [add_mul, mul_sub, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, he, zero_smul, add_zero, add_sub_cancel_right]
  exact left_inv_eq_right_inv h1 h2

variable [Algebra.FiniteType k H]

/-- The adjoint action of `1 + e u` is `v ↦ v + e [u, v]`. -/
theorem adjointPoints_infinitesimalPoint (e : S) (he : e * e = 0)
    (u v : S ⊗[k] PointDerivation k H) :
    adjointPoints k H S (infinitesimalPoint e he u) v = v + e • ⁅u, v⁆ := by
  refine tensorForm_injective (toConv_injective ?_)
  rw [toConv_tensorForm_adjointPoints, pointForm_infinitesimalPoint,
    pointForm_infinitesimalPoint_inv, map_add, map_smul, toConv_add, toConv_smul,
    toConv_tensorForm_lie]
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, he, zero_smul, smul_sub]
  abel

end Infinitesimal

section InvariantForm

/-- An invariant bilinear form stays invariant after extension of scalars:
`κ([u, v], w) = κ(u, [v, w])`. -/
theorem baseChange_lie {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
    {Φ : LinearMap.BilinForm k L} (hΦ : Φ.lieInvariant L) {S : Type*} [CommRing S] [Algebra k S]
    (u v w : S ⊗[k] L) :
    Φ.baseChange S ⁅u, v⁆ w = Φ.baseChange S u ⁅v, w⁆ := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [add_lie, map_add, LinearMap.add_apply, hu, hu']
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => rw [lie_zero (a ⊗ₜ[k] x : S ⊗[k] L)]; simp
    | add v v' hv hv' =>
      rw [lie_add (a ⊗ₜ[k] x : S ⊗[k] L)]
      simp only [add_lie, map_add, LinearMap.add_apply, hv, hv']
    | tmul b y =>
      induction w using TensorProduct.induction_on with
      | zero => rw [lie_zero (b ⊗ₜ[k] y : S ⊗[k] L)]; simp
      | add w w' hw hw' =>
        rw [lie_add (b ⊗ₜ[k] y : S ⊗[k] L), map_add, map_add, hw, hw']
      | tmul c z =>
        rw [ExtendScalars.bracket_tmul, ExtendScalars.bracket_tmul,
          LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, mul_assoc,
          ← lie_skew, map_neg, LinearMap.neg_apply, hΦ, neg_neg]


variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

variable (k H) in
/-- The bilinear form `κ` on `Lie G` is invariant under the adjoint action of `G = Spec H`, that
is of its points with values in every commutative `k`-algebra. -/
def IsInvariantForm (κ : LinearMap.BilinForm k (PointDerivation k H)) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra k S] (γ : Points k H S) (u v : S ⊗[k] PointDerivation k H),
    κ.baseChange S (adjointPoints k H S γ u) (adjointPoints k H S γ v) = κ.baseChange S u v

/-- A form that is invariant under the adjoint action of `G` is invariant under the action of
its Lie algebra. -/
theorem IsInvariantForm.lieInvariant {κ : LinearMap.BilinForm k (PointDerivation k H)}
    (hG : IsInvariantForm k H κ) : κ.lieInvariant (PointDerivation k H) := by
  intro x y z
  have he : (DualNumber.eps : DualNumber k) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
  have h := hG (DualNumber k) (infinitesimalPoint DualNumber.eps he (1 ⊗ₜ x)) (1 ⊗ₜ y) (1 ⊗ₜ z)
  rw [adjointPoints_infinitesimalPoint, adjointPoints_infinitesimalPoint,
    ExtendScalars.bracket_tmul, ExtendScalars.bracket_tmul] at h
  have h2 := congrArg TrivSqZeroExt.snd h
  simp only [TensorProduct.smul_tmul', map_add, LinearMap.add_apply,
    LinearMap.BilinForm.baseChange_tmul] at h2
  simp only [mul_one, one_mul, smul_eq_mul, he, smul_zero, add_zero, TrivSqZeroExt.snd_add,
    TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_one, DualNumber.snd_eps, mul_zero, zero_add] at h2
  exact eq_neg_of_add_eq_zero_left h2

/-- The Killing form is invariant under the adjoint action. -/
theorem isInvariantForm_killingForm :
    IsInvariantForm k H (killingForm k (PointDerivation k H)) := by
  intro S _ _ γ u v
  let e : S ⊗[k] PointDerivation k H ≃ₗ⁅S⁆ S ⊗[k] PointDerivation k H :=
    { adjointPoints k H S γ with
      map_lie' := adjointPoints_lie γ _ _
      invFun := adjointPoints k H S γ⁻¹
      left_inv := fun u => by
        change adjointPoints k H S γ⁻¹ (adjointPoints k H S γ u) = u
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := fun u => by
        change adjointPoints k H S γ (adjointPoints k H S γ⁻¹ u) = u
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  have h := killingForm_of_equiv_apply e u v
  have hb : killingForm S (S ⊗[k] PointDerivation k H) =
      (killingForm k (PointDerivation k H)).baseChange S :=
    LieModule.traceForm_baseChange k (PointDerivation k H) (PointDerivation k H) S
  rw [hb] at h
  exact h

/-- A multiple of an invariant form is invariant. -/
theorem IsInvariantForm.smul {κ : LinearMap.BilinForm k (PointDerivation k H)}
    (hG : IsInvariantForm k H κ) (c : k) : IsInvariantForm k H (c • κ) := by
  intro S _ _ γ u v
  have h : (c • κ).baseChange S = c • κ.baseChange S := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply]
    | tmul s a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, map_add]
      | tmul t b =>
        simp only [LinearMap.BilinForm.baseChange_tmul, LinearMap.smul_apply, smul_assoc]
  simp only [h, LinearMap.smul_apply, hG S γ u v]

variable {κ : LinearMap.BilinForm k (PointDerivation k H)} (hG : IsInvariantForm k H κ) {S : Type u}
  [CommRing S] [Algebra k S] (D : Derivation k S S)

include hG

/-- The form `κ(γ⁻¹ D(γ), u)` of a product of points. -/
theorem IsInvariantForm.maurerCartan_mul (γ δ : Points k H S) (u : S ⊗[k] PointDerivation k H) :
    κ.baseChange S (maurerCartan D (γ * δ)) u =
      κ.baseChange S (maurerCartan D γ) (adjointPoints k H S δ u) +
        κ.baseChange S (maurerCartan D δ) u := by
  have h := hG S δ (adjointPoints k H S δ⁻¹ (maurerCartan D γ)) u
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
  rw [AdjointPoints.maurerCartan_mul, map_add, LinearMap.add_apply, h]

/-- The form `κ(D(u), v)` is invariant under the adjoint action of `γ` up to the term
`κ(γ⁻¹ D(γ), [u, v])`. -/
theorem IsInvariantForm.rTensor_adjointPoints (γ : Points k H S)
    (u v : S ⊗[k] PointDerivation k H) :
    κ.baseChange S ((D : S →ₗ[k] S).rTensor _ (adjointPoints k H S γ u)) (adjointPoints k H S γ v) =
      κ.baseChange S ((D : S →ₗ[k] S).rTensor _ u) v +
        κ.baseChange S (maurerCartan D γ) ⁅u, v⁆ := by
  rw [AdjointPoints.rTensor_adjointPoints, hG, map_add, LinearMap.add_apply,
    baseChange_lie hG.lieInvariant]

end InvariantForm

end ComplementaryLemmas.AdjointPoints
