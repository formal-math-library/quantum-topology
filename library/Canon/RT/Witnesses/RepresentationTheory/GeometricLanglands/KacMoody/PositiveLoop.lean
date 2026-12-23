import Canon.RepresentationTheory.GeometricLanglands.KacMoody.PositiveLoop
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.PositiveLoop.Sanity
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open scoped TensorProduct
open AlgebraicGeometry AlgebraicGeometry.ArcGroup HopfAlgebra Polynomial
open LieAlgebra LieAlgebra.FormalAffineKacMoody

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.KacMoody.PositiveLoop

/-- `O(𝔾_m) = ℚ[t, t⁻¹] = ℚ[ℤ]`, with Mathlib's group-algebra Hopf structure. -/
abbrev Gm : Type := AddMonoidAlgebra ℚ ℤ

/-- The coordinate `t ∈ ℚ[t, t⁻¹]` is grouplike: the weight-one character of `𝔾_m`. -/
theorem isGroupLikeElem_t : IsGroupLikeElem ℚ (AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) : Gm) :=
  AddMonoidAlgebra.isGroupLikeElem_single_one 1

/-- The weight-one representation of `L⁺𝔾_m` on `ℚ`: `γ ↦ t(γ(0))`, trivial on the first
congruence subgroup (it factors through `G^1 = 𝔾_m`). -/
abbrev gmWeightOne : FDRep ℚ Gm ℚ := character isGroupLikeElem_t

/-- The action of `L⁺𝔾_m` on `ℚ` through the weight-one character of `𝔾_m`. -/
def gmWeightOneAction : Action ℚ Gm ℚ ℚ := gmWeightOne.action

/-- The endomorphism `2 · id` of the weight-one representation of `L⁺𝔾_m`. -/
def gmWeightOneTwo : FDRep.Hom ℚ Gm ℚ gmWeightOne gmWeightOne where
  hom := (2 : ℚ) • LinearMap.id
  comm R' _ _ _ _ γ x := by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ofNat_smul_eq_nsmul (R := ℚ),
      ofNat_smul_eq_nsmul (R := ℚ), map_nsmul]

/-- `O(𝔾_a) = ℚ[X]` as a bialgebra: `X` is primitive, `Δ X = X ⊗ 1 + 1 ⊗ X`, `ε X = 0`. -/
instance gaBialgebra : Bialgebra ℚ ℚ[X] :=
  Bialgebra.ofAlgHom (aeval (X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ X)) (aeval 0)
    (by
      ext
      simp [Algebra.TensorProduct.one_def, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel)
    (by ext; simp)
    (by ext; simp)

theorem ga_comul_X : Coalgebra.comul (R := ℚ) (X : ℚ[X]) = X ⊗ₜ[ℚ] (1 : ℚ[X]) + 1 ⊗ₜ X := by
  change aeval _ X = _; simp

theorem ga_counit_X : Coalgebra.counit (R := ℚ) (X : ℚ[X]) = 0 := by
  change aeval _ X = _; simp

/-- `O(𝔾_a) = ℚ[X]` as a Hopf algebra, with antipode `X ↦ -X`. -/
instance gaHopfAlgebra : HopfAlgebra ℚ ℚ[X] where
  antipode := (aeval (-X : ℚ[X])).toLinearMap
  mul_antipode_rTensor_comul := by
    have h : (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ).comp ((Algebra.TensorProduct.map
        (aeval (-X : ℚ[X])) (AlgHom.id ℚ ℚ[X])).comp (Bialgebra.comulAlgHom ℚ ℚ[X])) =
        (Algebra.ofId ℚ ℚ[X]).comp (Bialgebra.counitAlgHom ℚ ℚ[X]) := by
      apply Polynomial.algHom_ext
      change (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ) (Algebra.TensorProduct.map _ _
        (Coalgebra.comul (R := ℚ) (X : ℚ[X]))) = algebraMap ℚ ℚ[X] (aeval 0 X)
      simp [ga_comul_X]
    exact congr(($h).toLinearMap)
  mul_antipode_lTensor_comul := by
    have h : (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ).comp ((Algebra.TensorProduct.map
        (AlgHom.id ℚ ℚ[X]) (aeval (-X : ℚ[X]))).comp (Bialgebra.comulAlgHom ℚ ℚ[X])) =
        (Algebra.ofId ℚ ℚ[X]).comp (Bialgebra.counitAlgHom ℚ ℚ[X]) := by
      apply Polynomial.algHom_ext
      change (Algebra.TensorProduct.lmul' (S := ℚ[X]) ℚ) (Algebra.TensorProduct.map _ _
        (Coalgebra.comul (R := ℚ) (X : ℚ[X]))) = algebraMap ℚ ℚ[X] (aeval 0 X)
      simp [ga_comul_X]
    exact congr(($h).toLinearMap)

/-- The coordinate `X` of a point of `𝔾_a`: `𝔾_a(A) ≅ (A, +)`. -/
def evalX {A : Type} [CommRing A] [Algebra ℚ A] : Points ℚ ℚ[X] A →* Multiplicative A where
  toFun γ := Multiplicative.ofAdd ((γ : WithConv (ℚ[X] →ₐ[ℚ] A)).ofConv X)
  map_one' := by
    rw [Units.val_one, AlgHom.convOne_apply, ga_counit_X, map_zero, ofAdd_zero]
  map_mul' γ δ := by
    rw [Units.val_mul, AlgHom.convMul_apply, ga_comul_X, ← ofAdd_add, map_add,
      Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
      mul_one, one_mul]

theorem evalX_ofAlgHom {A : Type} [CommRing A] [Algebra ℚ A] (p : A) :
    evalX (Points.ofAlgHom ℚ ℚ[X] (aeval p)) = Multiplicative.ofAdd p := by
  change Multiplicative.ofAdd (aeval p X) = _
  rw [aeval_X]

/-- `𝔤 = Lie 𝔾_a = ℚ`, abelian. -/
instance ratLieRing : LieRing ℚ := LieRing.ofAssociativeRing

/-- `𝔤 = Lie 𝔾_a = ℚ` as a Lie algebra over `ℚ`. -/
instance ratLieAlgebra : LieAlgebra ℚ ℚ := LieAlgebra.ofAssociativeAlgebra

/-- The commutator Lie ring of `ℚ[y_0, y_1, …]`. -/
instance vacLieRing : LieRing (MvPolynomial ℕ ℚ) := LieRing.ofAssociativeRing

/-- The commutator Lie algebra of `ℚ[y_0, y_1, …]`. -/
instance vacLieAlgebra : LieAlgebra ℚ (MvPolynomial ℕ ℚ) := LieAlgebra.ofAssociativeAlgebra

/-- The level `κ = 0` on `𝔤 = Lie 𝔾_a = ℚ`. -/
abbrev κ0 : LinearMap.BilinForm ℚ ℚ := 0

theorem κ0_lieInvariant : κ0.lieInvariant ℚ := fun _ _ _ => by simp

theorem κ0_isSymm : κ0.IsSymm := LinearMap.BilinForm.isSymm_zero

/-- `U_0(ĝ)` for `𝔤 = ℚ`. -/
abbrev U0 : Type := Enveloping ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm

/-- The inclusion `t^N ℚ[[t]] → ℚ((t))` defining `FormalLoopAlgebra.congruence N`. -/
abbrev congrIncl (N : ℕ) : PowerSeries ℚ →ₗ[ℚ] LaurentSeries ℚ :=
  LinearMap.mulLeft ℚ (HahnSeries.single ((N : ℕ) : ℤ) 1) ∘ₗ
    (IsScalarTower.toAlgHom ℚ (PowerSeries ℚ) (LaurentSeries ℚ)).toLinearMap

/-- The arc `f(t) ⊗ 1 ∈ 𝔤[[t]] ⊂ 𝔤((t))`. -/
def arc (f : PowerSeries ℚ) : formalLoopAlgebra ℚ ℚ := (congrIncl 0).rTensor ℚ (f ⊗ₜ 1)

theorem arc_mem (f : PowerSeries ℚ) : arc f ∈ FormalLoopAlgebra.congruence ℚ ℚ 0 :=
  ⟨f ⊗ₜ 1, rfl⟩

theorem arc_add (f f' : PowerSeries ℚ) : arc (f + f') = arc f + arc f' := by
  rw [arc, TensorProduct.add_tmul, map_add]; rfl

theorem loop_add (u v : formalLoopAlgebra ℚ ℚ) :
    loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm (u + v) =
      loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm u + loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm v := by
  unfold loop
  rw [← map_add, ← map_add, ← of_add, Prod.mk_add_mk, add_zero]

/-- The tangent vector `f(t)` of `γ ∈ Lie(L⁺𝔾_a)`: `γ(X) = ε f(t)`. -/
def tangentSeries (γ : ArcGroup ℚ ℚ[X] (DualNumber ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (PowerSeries.coeff n (Multiplicative.toAdd (evalX γ))).snd

theorem tangentSeries_mul (γ δ : ArcGroup ℚ ℚ[X] (DualNumber ℚ)) :
    tangentSeries (γ * δ) = tangentSeries γ + tangentSeries δ := by
  ext n
  simp [tangentSeries, map_mul, toAdd_mul]

theorem tangentSeries_conj (γ δ : ArcGroup ℚ ℚ[X] (DualNumber ℚ)) :
    tangentSeries (γ * δ * γ⁻¹) = tangentSeries δ := by
  have h : evalX (γ * δ * γ⁻¹) = evalX δ := by
    rw [map_mul (evalX (A := PowerSeries (DualNumber ℚ))), map_mul, map_inv, mul_inv_cancel_comm]
  rw [tangentSeries, tangentSeries, h]

/-- The point `γ(X) = ε f(t)` of `L⁺𝔾_a(ℚ[ε])`. -/
def epsArc (f : PowerSeries ℚ) : ArcGroup ℚ ℚ[X] (DualNumber ℚ) :=
  Points.ofAlgHom ℚ ℚ[X] (aeval (PowerSeries.mk fun n => TrivSqZeroExt.inr (PowerSeries.coeff n f)))

theorem epsArc_mem (f : PowerSeries ℚ) : epsArc f ∈ tangent ℚ ℚ[X] := by
  refine (MonoidHom.mem_ker).2 (Units.ext (WithConv.ofConv_injective ?_))
  refine Polynomial.algHom_ext ?_
  change PowerSeries.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ : DualNumber ℚ →+* ℚ) (aeval _ X) =
    (WithConv.ofConv 1 : ℚ[X] →ₐ[ℚ] PowerSeries ℚ) X
  rw [AlgHom.convOne_apply, ga_counit_X, map_zero, aeval_X]
  ext n
  simp

theorem tangentSeries_epsArc (f : PowerSeries ℚ) : tangentSeries (epsArc f) = f := by
  ext n
  rw [tangentSeries, epsArc, evalX_ofAlgHom]
  simp

/-- `Lie(L⁺𝔾_a) → 𝔤[[t]] ⊂ U_0(ĝ)`, `ε f(t) ↦ f(t) ⊗ 1`. -/
def gaLie (γ : tangent ℚ ℚ[X]) : U0 :=
  loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm (arc (tangentSeries γ))

/-- The Harish-Chandra pair `(ĝ_0, L⁺𝔾_a)` for `𝔤 = Lie 𝔾_a = ℚ` at the level `κ = 0`:
`Ad` is trivial (`𝔾_a` is commutative and `κ = 0`), and `Lie(L⁺𝔾_a) ≅ 𝔤[[t]]` by
`ε f(t) ↦ f(t) ⊗ 1`. -/
def gaHarishChandraPair :
    HarishChandraPair ℚ ℚ[X] ℚ κ0 κ0_lieInvariant κ0_isSymm where
  Ad := 1
  lie := gaLie
  lie_mul γ δ := by
    rw [gaLie, gaLie, gaLie, Subgroup.coe_mul, tangentSeries_mul, arc_add, loop_add]
  lie_mem γ := ⟨_, arc_mem _, rfl⟩
  lie_surj u hu := by
    obtain ⟨w, rfl⟩ := hu
    refine ⟨⟨epsArc (TensorProduct.rid ℚ _ w), epsArc_mem _⟩, ?_⟩
    rw [gaLie, tangentSeries_epsArc, arc, ← TensorProduct.rid_symm_apply,
      LinearEquiv.symm_apply_apply]
  Ad_lie γ δ := by
    rw [MonoidHom.one_apply, AlgEquiv.one_apply, gaLie, gaLie]
    exact congrArg (fun f => loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm (arc f))
      (tangentSeries_conj _ _).symm

/-- The polar part `u ↦ Σ_{n < N} u_{-n-1} y_n`, truncated at `N`. -/
def polarSum (N : ℕ) (u : LaurentSeries ℚ) : MvPolynomial ℕ ℚ :=
  ∑ n ∈ Finset.range N, u.coeff (-((n : ℤ) + 1)) • MvPolynomial.X n

/-- A bound for the pole order of `u`. -/
def poleBound (u : LaurentSeries ℚ) : ℕ := (-u.order).toNat

theorem polarSum_eq (u : LaurentSeries ℚ) {N : ℕ} (h : poleBound u ≤ N) :
    polarSum N u = polarSum (poleBound u) u := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 h) fun n _ hn => ?_).symm
  rw [Finset.mem_range, not_lt] at hn
  have h1 : -u.order ≤ (poleBound u : ℤ) := Int.self_le_toNat _
  rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_smul]

/-- The polar part `u ↦ Σ_{n ≥ 0} u_{-n-1} y_n` of a Laurent series (`t^{-n-1} ↦ y_n`). -/
def polar : LaurentSeries ℚ →ₗ[ℚ] MvPolynomial ℕ ℚ where
  toFun u := polarSum (poleBound u) u
  map_add' u v := by
    let N := max (poleBound u) (max (poleBound v) (poleBound (u + v)))
    rw [← polarSum_eq (u + v) (N := N) (by omega), ← polarSum_eq u (N := N) (by omega),
      ← polarSum_eq v (N := N) (by omega)]
    simp only [polarSum, HahnSeries.coeff_add, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    let N := max (poleBound u) (poleBound (c • u))
    rw [← polarSum_eq (c • u) (N := N) (by omega), ← polarSum_eq u (N := N) (by omega)]
    simp only [polarSum, HahnSeries.coeff_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

theorem polar_congrIncl (f : PowerSeries ℚ) : polar (congrIncl 0 f) = 0 := by
  change polarSum _ _ = 0
  refine Finset.sum_eq_zero fun n _ => ?_
  change (HahnSeries.single ((0 : ℕ) : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ f).coeff
    (-((n : ℤ) + 1)) • (MvPolynomial.X n : MvPolynomial ℕ ℚ) = 0
  rw [Nat.cast_zero, HahnSeries.single_zero_one, one_mul, PowerSeries.coeff_coe,
    if_pos (by omega), zero_smul]

/-- The polar part on `𝔤((t)) = ℚ((t)) ⊗ ℚ`. -/
def loopPolar : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  polar ∘ₗ (TensorProduct.rid ℚ (LaurentSeries ℚ)).toLinearMap

theorem loopPolar_congr (w : PowerSeries ℚ ⊗[ℚ] ℚ) :
    loopPolar ((congrIncl 0).rTensor ℚ w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul f c =>
    rw [LinearMap.rTensor_tmul, loopPolar, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, map_smul, polar_congrIncl, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem loop_bracket_eq_zero (u v : formalLoopAlgebra ℚ ℚ) : ⁅u, v⁆ = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => exact zero_lie v
  | tmul a x =>
    induction v using TensorProduct.induction_on with
    | zero => exact lie_zero (L := formalLoopAlgebra ℚ ℚ) (a ⊗ₜ x)
    | tmul b y =>
      rw [ExtendScalars.bracket_tmul, show ⁅x, y⁆ = 0 from sub_eq_zero.2 (mul_comm x y),
        TensorProduct.tmul_zero]
    | add v w hv hw =>
      exact (lie_add (L := formalLoopAlgebra ℚ ℚ) (a ⊗ₜ x) v w).trans (by rw [hv, hw, add_zero])
  | add x y hx hy =>
    exact (add_lie (L := formalLoopAlgebra ℚ ℚ) x y v).trans (by rw [hx, hy, add_zero])

/-- `ĝ_0 → ℚ[y_0, y_1, …]`: `(u, c) ↦ polar(u) + c`. -/
def vacLin : FormalAffineKacMoody ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm →ₗ[ℚ] MvPolynomial ℕ ℚ where
  toFun x := loopPolar x.carrier.1 +
    Algebra.linearMap ℚ (MvPolynomial ℕ ℚ) (TrivialLieModule.equiv ℚ _ ℚ x.carrier.2)
  map_add' x y := by
    change loopPolar (x.carrier.1 + y.carrier.1) + Algebra.linearMap ℚ (MvPolynomial ℕ ℚ)
      (TrivialLieModule.equiv ℚ _ ℚ (x.carrier.2 + y.carrier.2)) = _
    rw [map_add, map_add, map_add]
    abel
  map_smul' c x := by
    change loopPolar (c • x.carrier.1) + Algebra.linearMap ℚ (MvPolynomial ℕ ℚ)
      (TrivialLieModule.equiv ℚ _ ℚ (c • x.carrier.2)) = _
    rw [map_smul, map_smul, map_smul, RingHom.id_apply, smul_add]

/-- `ĝ_0 → ℚ[y_0, y_1, …]` is a Lie algebra map (`ĝ_0` is abelian). -/
def vacLie : FormalAffineKacMoody ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm →ₗ⁅ℚ⁆ MvPolynomial ℕ ℚ :=
  { vacLin with
    map_lie' := fun {x y} => by
      rw [Ring.lie_def, mul_comm, sub_self]
      change vacLin ⁅x, y⁆ = 0
      rw [bracket_ofTwoCocycle]
      change loopPolar ⁅x.carrier.1, y.carrier.1⁆ + Algebra.linearMap ℚ (MvPolynomial ℕ ℚ)
        (TrivialLieModule.equiv ℚ _ ℚ (_ + _ - _)) = 0
      rw [loop_bracket_eq_zero, map_zero, zero_add, trivial_lie_zero, trivial_lie_zero,
        add_zero, sub_zero]
      simp [kacMoodyCocycle, LinearMap.BilinForm.tmul] }

/-- The coordinate `t(γ) ∈ A` of a point `γ ∈ 𝔾_m(A)`. -/
abbrev evalT {A : Type} [CommRing A] [Algebra ℚ A] : Points ℚ Gm A →* A :=
  evalGroupLike isGroupLikeElem_t

/-- An algebra map out of `ℚ[t, t⁻¹]` is determined by the image of `t`. -/
theorem gm_algHom_ext {A : Type} [CommRing A] [Algebra ℚ A] {f f' : Gm →ₐ[ℚ] A}
    (h : f (AddMonoidAlgebra.single 1 1) = f' (AddMonoidAlgebra.single 1 1)) : f = f' :=
  (AddMonoidAlgebra.lift ℚ A ℤ).symm.injective (MonoidHom.ext_mint h)

/-- Points of `𝔾_m` are determined by their coordinate `t`. -/
theorem evalT_injective {A : Type} [CommRing A] [Algebra ℚ A] :
    Function.Injective (evalT (A := A)) := fun _ _ h =>
  Units.ext (WithConv.ofConv_injective (gm_algHom_ext h))

/-- The `ε`-part `f(t)` of `1 + ε f(t) ∈ ℚ[ε][[t]]`. -/
def epsPart (p : PowerSeries (DualNumber ℚ)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (PowerSeries.coeff n p).snd

/-- `1 + ε f(t) ∈ ℚ[ε][[t]]`. -/
def onePlusEps (f : PowerSeries ℚ) : PowerSeries (DualNumber ℚ) :=
  1 + PowerSeries.C DualNumber.eps * PowerSeries.map (TrivSqZeroExt.inlHom ℚ ℚ) f

theorem epsPart_onePlusEps (f : PowerSeries ℚ) : epsPart (onePlusEps f) = f := by
  ext n
  simp [epsPart, onePlusEps, PowerSeries.coeff_one, apply_ite TrivSqZeroExt.snd]

theorem onePlusEps_mul (f f' : PowerSeries ℚ) :
    onePlusEps f * onePlusEps f' = onePlusEps (f + f') := by
  have h : PowerSeries.C DualNumber.eps * PowerSeries.C DualNumber.eps =
      (0 : PowerSeries (DualNumber ℚ)) := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  simp only [onePlusEps, map_add]
  linear_combination (PowerSeries.map (TrivSqZeroExt.inlHom ℚ ℚ) f *
    PowerSeries.map (TrivSqZeroExt.inlHom ℚ ℚ) f') * h

/-- A series with constant part `1` is `1 + ε f(t)`. -/
theorem eq_onePlusEps {p : PowerSeries (DualNumber ℚ)}
    (hp : PowerSeries.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ : DualNumber ℚ →+* ℚ) p = 1) :
    p = onePlusEps (epsPart p) := by
  ext n : 1
  have h := congrArg (PowerSeries.coeff n) hp
  rw [PowerSeries.coeff_map] at h
  refine TrivSqZeroExt.ext ?_ ?_
  · simp [onePlusEps, PowerSeries.coeff_one, apply_ite TrivSqZeroExt.fst] at h ⊢
    exact h
  · simp [onePlusEps, epsPart, PowerSeries.coeff_one, apply_ite TrivSqZeroExt.snd]

theorem evalT_tangent (γ : tangent ℚ Gm) :
    evalT (γ : ArcGroup ℚ Gm (DualNumber ℚ)) = onePlusEps (epsPart (evalT (γ : ArcGroup ℚ Gm _))) :=
  eq_onePlusEps (by
    have h := congrArg (evalT (A := PowerSeries ℚ)) ((MonoidHom.mem_ker).1 γ.2)
    rw [map_one] at h
    exact h)

/-- The tangent vector `f(t)` of `γ ∈ Lie(L⁺𝔾_m)`: `t(γ) = 1 + ε f(t)`. -/
def gmTangentSeries (γ : ArcGroup ℚ Gm (DualNumber ℚ)) : PowerSeries ℚ := epsPart (evalT γ)

theorem gmTangentSeries_mul (γ δ : tangent ℚ Gm) :
    gmTangentSeries (γ * δ : tangent ℚ Gm) = gmTangentSeries γ + gmTangentSeries δ := by
  rw [gmTangentSeries, Subgroup.coe_mul, map_mul, evalT_tangent γ, evalT_tangent δ,
    onePlusEps_mul, epsPart_onePlusEps]; rfl

theorem gmTangentSeries_conj (γ δ : ArcGroup ℚ Gm (DualNumber ℚ)) :
    gmTangentSeries (γ * δ * γ⁻¹) = gmTangentSeries δ := by
  rw [gmTangentSeries, gmTangentSeries, map_mul, map_mul, mul_right_comm, ← map_mul,
    mul_inv_cancel, map_one, one_mul]

/-- `1 + ε f(t)` as a unit of `ℚ[ε][[t]]`, with inverse `1 - ε f(t)`. -/
def onePlusEpsUnit (f : PowerSeries ℚ) : (PowerSeries (DualNumber ℚ))ˣ where
  val := onePlusEps f
  inv := onePlusEps (-f)
  val_inv := by rw [onePlusEps_mul, add_neg_cancel]; simp [onePlusEps]
  inv_val := by rw [onePlusEps_mul, neg_add_cancel]; simp [onePlusEps]

/-- The point `t ↦ 1 + ε f(t)` of `L⁺𝔾_m(ℚ[ε])`. -/
def gmEpsArc (f : PowerSeries ℚ) : ArcGroup ℚ Gm (DualNumber ℚ) :=
  Points.ofAlgHom ℚ Gm (AddMonoidAlgebra.lift ℚ _ ℤ
    ((Units.coeHom _).comp (zpowersHom _ (onePlusEpsUnit f))))

theorem evalT_gmEpsArc (f : PowerSeries ℚ) : evalT (gmEpsArc f) = onePlusEps f := by
  change AddMonoidAlgebra.lift ℚ _ ℤ _ (AddMonoidAlgebra.single 1 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, zpowersHom_apply,
    toAdd_ofAdd, zpow_one]
  rfl

theorem gmEpsArc_mem (f : PowerSeries ℚ) : gmEpsArc f ∈ tangent ℚ Gm := by
  refine (MonoidHom.mem_ker).2 (evalT_injective ?_)
  change PowerSeries.map (TrivSqZeroExt.fstHom ℚ ℚ ℚ : DualNumber ℚ →+* ℚ)
    (evalT (gmEpsArc f)) = evalT (1 : ArcGroup ℚ Gm ℚ)
  rw [evalT_gmEpsArc, map_one]
  simp [onePlusEps]

/-- `Lie(L⁺𝔾_m) → 𝔤[[t]] ⊂ U_0(ĝ)`, `1 + ε f(t) ↦ f(t) ⊗ 1`. -/
def gmLie (γ : tangent ℚ Gm) : U0 :=
  loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm (arc (gmTangentSeries γ))

/-- The Harish-Chandra pair `(ĝ_0, L⁺𝔾_m)` for `𝔤 = Lie 𝔾_m = ℚ` at the level `κ = 0`: `Ad` is
trivial (`𝔾_m` is commutative and `κ = 0`), and `Lie(L⁺𝔾_m) ≅ 𝔤[[t]]` by
`1 + ε f(t) ↦ f(t) ⊗ 1`. -/
def gmHarishChandraPair : HarishChandraPair ℚ Gm ℚ κ0 κ0_lieInvariant κ0_isSymm where
  Ad := 1
  lie := gmLie
  lie_mul γ δ := by rw [gmLie, gmLie, gmLie, gmTangentSeries_mul, arc_add, loop_add]
  lie_mem γ := ⟨_, arc_mem _, rfl⟩
  lie_surj u hu := by
    obtain ⟨w, rfl⟩ := hu
    refine ⟨⟨gmEpsArc (TensorProduct.rid ℚ _ w), gmEpsArc_mem _⟩, ?_⟩
    rw [gmLie, gmTangentSeries, evalT_gmEpsArc, epsPart_onePlusEps, arc,
      ← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
  Ad_lie γ δ := by
    rw [MonoidHom.one_apply, AlgEquiv.one_apply, gmLie, gmLie]
    exact congrArg (fun f => loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm (arc f))
      (gmTangentSeries_conj _ _).symm

/-- The constant term `u ↦ u_0` of a Laurent series. -/
def coeffZero : LaurentSeries ℚ →ₗ[ℚ] ℚ where
  toFun u := u.coeff 0
  map_add' _ _ := HahnSeries.coeff_add
  map_smul' _ _ := HahnSeries.coeff_smul

/-- The constant term on `𝔤((t)) = ℚ((t)) ⊗ ℚ`, as a scalar of `ℚ[y_0, y_1, …]`. -/
def loopConst : formalLoopAlgebra ℚ ℚ →ₗ[ℚ] MvPolynomial ℕ ℚ :=
  Algebra.linearMap ℚ (MvPolynomial ℕ ℚ) ∘ₗ coeffZero ∘ₗ
    (TensorProduct.rid ℚ (LaurentSeries ℚ)).toLinearMap

theorem congrIncl_zero_coeff_zero (f : PowerSeries ℚ) :
    coeffZero (congrIncl 0 f) = PowerSeries.constantCoeff f := by
  change (HahnSeries.single ((0 : ℕ) : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ f).coeff 0 = _
  rw [Nat.cast_zero, HahnSeries.single_zero_one, one_mul, PowerSeries.coeff_coe,
    if_neg (lt_irrefl 0), Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem loopConst_arc (f : PowerSeries ℚ) :
    loopConst (arc f) = MvPolynomial.C (PowerSeries.constantCoeff f) := by
  rw [loopConst, arc, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, one_smul, congrIncl_zero_coeff_zero]
  rfl

theorem congrIncl_one (f : PowerSeries ℚ) : congrIncl 1 f = congrIncl 0 (PowerSeries.X * f) := by
  change HahnSeries.single ((1 : ℕ) : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ f =
    HahnSeries.single ((0 : ℕ) : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * f)
  rw [Nat.cast_zero, HahnSeries.single_zero_one, one_mul, map_mul, HahnSeries.ofPowerSeries_X,
    Nat.cast_one]

theorem loop_congr_one (w : PowerSeries ℚ ⊗[ℚ] ℚ) :
    loopPolar ((congrIncl 1).rTensor ℚ w) + loopConst ((congrIncl 1).rTensor ℚ w) = 0 := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, add_zero]
  | tmul f c =>
    rw [LinearMap.rTensor_tmul, congrIncl_one, ← LinearMap.rTensor_tmul, loopPolar_congr,
      zero_add, show (PowerSeries.X * f) ⊗ₜ[ℚ] c = c • ((PowerSeries.X * f) ⊗ₜ[ℚ] (1 : ℚ)) by
        rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one], map_smul, map_smul]
    change c • loopConst (arc (PowerSeries.X * f)) = 0
    rw [loopConst_arc, map_mul, PowerSeries.constantCoeff_X, zero_mul, map_zero, smul_zero]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, add_add_add_comm, hx, hy, add_zero]

/-- `ĝ_0 → ℚ[y_0, y_1, …]`: `(u, c) ↦ polar(u) + u_0 + c`. -/
def gmLin : FormalAffineKacMoody ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm →ₗ[ℚ] MvPolynomial ℕ ℚ where
  toFun x := vacLin x + loopConst x.carrier.1
  map_add' x y := by
    change vacLin (x + y) + loopConst (x.carrier.1 + y.carrier.1) = _
    rw [map_add, map_add]
    abel
  map_smul' c x := by
    change vacLin (c • x) + loopConst (c • x.carrier.1) = _
    rw [map_smul, map_smul, RingHom.id_apply, smul_add]

/-- `ĝ_0 → ℚ[y_0, y_1, …]` is a Lie algebra map (`ĝ_0` is abelian). -/
def gmLieHom : FormalAffineKacMoody ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm →ₗ⁅ℚ⁆ MvPolynomial ℕ ℚ :=
  { gmLin with
    map_lie' := fun {x y} => by
      rw [Ring.lie_def, mul_comm, sub_self]
      have h1 : vacLin ⁅x, y⁆ = 0 := by
        have h := vacLie.map_lie x y
        rw [Ring.lie_def, mul_comm, sub_self] at h
        exact h
      change vacLin ⁅x, y⁆ + loopConst (⁅x, y⁆ :
        FormalAffineKacMoody ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm).carrier.1 = 0
      rw [h1, zero_add, bracket_ofTwoCocycle]
      change loopConst ⁅x.carrier.1, y.carrier.1⁆ = 0
      rw [loop_bracket_eq_zero, map_zero] }

/-- `U_0(ĝ) → ℚ[y_0, y_1, …]`, the action on the weight-one module. -/
def gmRho : U0 →ₐ[ℚ] MvPolynomial ℕ ℚ :=
  RingQuot.liftAlgHom ℚ ⟨UniversalEnvelopingAlgebra.lift ℚ gmLieHom, by
    rintro a b ⟨rfl, rfl⟩
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, map_one]
    change loopPolar 0 + Algebra.linearMap ℚ (MvPolynomial ℕ ℚ)
      (TrivialLieModule.equiv ℚ _ ℚ ((TrivialLieModule.equiv ℚ _ ℚ).symm 1)) + loopConst 0 = 1
    rw [map_zero, map_zero, zero_add, add_zero, LinearEquiv.apply_symm_apply,
      Algebra.linearMap_apply, map_one]⟩

theorem gmRho_loop (u : formalLoopAlgebra ℚ ℚ) :
    gmRho (loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm u) = loopPolar u + loopConst u := by
  rw [loop, NormalizedEnvelopingAlgebra.mk, gmRho, RingQuot.liftAlgHom_mkAlgHom_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply]
  change loopPolar u + Algebra.linearMap ℚ (MvPolynomial ℕ ℚ) (TrivialLieModule.equiv ℚ _ ℚ 0) +
    loopConst u = _
  rw [map_zero, map_zero, add_zero]

/-- `ℚ[y_0, y_1, …]` as a `U_0(ĝ)`-module through `gmRho`. -/
instance gmModule : Module U0 (MvPolynomial ℕ ℚ) := Module.compHom _ gmRho.toRingHom

theorem gm_smul (u : U0) (m : MvPolynomial ℕ ℚ) : u • m = gmRho u * m := rfl

section CharacterAction

variable {k : Type} [Field k] {H : Type} [CommRing H] [HopfAlgebra k H] {R : Type} [CommRing R]
  [Algebra k R]

/-- `φ ⊗ id` is semilinear for the left scalar actions. -/
theorem rTensor_smul_left {R' R'' V : Type} [CommRing R'] [Algebra R R'] [CommRing R'']
    [Algebra R R''] [AddCommGroup V] [Module R V] (φ : R' →ₐ[R] R'') (c : R')
    (x : R' ⊗[R] V) : φ.toLinearMap.rTensor V (c • x) = φ c • φ.toLinearMap.rTensor V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a b => simp only [TensorProduct.smul_tmul', LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, smul_eq_mul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- `id ⊗ f` is `R'`-linear. -/
theorem lTensor_smul_left {R' V W : Type} [CommRing R'] [Algebra R R'] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (c : R') (x : R' ⊗[R] V) :
    f.lTensor R' (c • x) = c • f.lTensor R' x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a b => simp only [TensorProduct.smul_tmul', LinearMap.lTensor_tmul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- `L⁺G_S` acting on an `R`-module through a character `χ` of `G`: `γ` acts by `χ(γ(0))`. -/
def characterAction {χ : H} (hχ : IsGroupLikeElem k χ) (V : Type) [AddCommGroup V]
    [Module R V] : Action k H R V where
  act R' _ _ _ _ := (algebraMap R' (Module.End R' (R' ⊗[R] V))).toMonoidHom.comp
    ((PowerSeries.constantCoeff (R := R')).toMonoidHom.comp (evalGroupLike hχ))
  natural {R' R''} _ _ _ _ _ _ _ _ φ γ x := by
    change φ.toLinearMap.rTensor V (algebraMap R' (Module.End R' (R' ⊗[R] V))
      (PowerSeries.constantCoeff (evalGroupLike hχ γ)) x) =
      algebraMap R'' (Module.End R'' (R'' ⊗[R] V)) (PowerSeries.constantCoeff
        (PowerSeries.map (φ.restrictScalars k : R' →+* R'') (evalGroupLike hχ γ)))
        (φ.toLinearMap.rTensor V x)
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply, rTensor_smul_left,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    rfl

theorem characterAction_act {χ : H} (hχ : IsGroupLikeElem k χ) (V : Type) [AddCommGroup V]
    [Module R V] (R' : Type) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    (γ : ArcGroup k H R') (x : R' ⊗[R] V) :
    (characterAction hχ V).act R' γ x = PowerSeries.constantCoeff (evalGroupLike hχ γ) • x :=
  Module.algebraMap_end_apply _ _ _ _ x

end CharacterAction

/-- The weight-one module `ℚ[y_0, y_1, …]` of `KL(𝔾_m, 0)`, `𝔤 = Lie 𝔾_m = ℚ`: `u ∈ ĝ_0` acts by
multiplication by `polar(u) + u_0` (`t^{-n-1} ⊗ 1 ↦ y_n`, `1 ⊗ 1 ↦ 1`, `t 𝔤[[t]] ↦ 0`, central
`1 ↦ 1`), and `γ ∈ L⁺𝔾_m` by the weight-one character `t(γ(0))`, whose derivative
`1 + ε f(t) ↦ f(0)` is the action of `f(t) ⊗ 1 ∈ 𝔤[[t]]`. -/
abbrev gmWeightOneKL : KazhdanLusztig ℚ Gm ℚ κ0 κ0_lieInvariant κ0_isSymm gmHarishChandraPair where
  carrier := MvPolynomial ℕ ℚ
  tower := ⟨fun c u m => by rw [gm_smul, gm_smul, map_smul, smul_mul_assoc]⟩
  smooth v := ⟨1, fun u hu => by
    obtain ⟨w, rfl⟩ := hu
    rw [gm_smul, gmRho_loop, loop_congr_one, zero_mul]⟩
  action := characterAction isGroupLikeElem_t _
  lie_act γ m := by
    rw [characterAction_act]
    change _ = 1 ⊗ₜ m + DualNumber.eps ⊗ₜ (gmLie γ • m)
    rw [evalT_tangent, gm_smul, gmLie, gmRho_loop, arc,
      loopPolar_congr, zero_add, ← arc, loopConst_arc, ← MvPolynomial.smul_eq_C_mul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    have hc (f : PowerSeries ℚ) : PowerSeries.constantCoeff
        (PowerSeries.map (TrivSqZeroExt.inlHom ℚ ℚ) f) = TrivSqZeroExt.inl
          (PowerSeries.constantCoeff f) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
      rfl
    congr 1
    ext <;> simp [onePlusEps, gmTangentSeries, hc]
  Ad_act γ u m := by
    rw [characterAction_act, characterAction_act]
    change _ = (1 : ArcGroup ℚ Gm ℚ →* (U0 ≃ₐ[ℚ] U0)) γ u • _
    rw [map_smul, map_smul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul, one_smul, MonoidHom.one_apply,
      AlgEquiv.one_apply, gm_smul, gm_smul, mul_smul_comm]

/-- Multiplication by `y_0` on the weight-one module, the action of `t^{-1} ⊗ 1 ∈ ĝ_0`
(central at `κ = 0`): a `ĝ_0`-linear map, `L⁺𝔾_m`-equivariant since `L⁺𝔾_m` acts by scalars. -/
def gmWeightOneMulY0 :
    KazhdanLusztig.Hom ℚ Gm ℚ κ0 κ0_lieInvariant κ0_isSymm gmWeightOneKL gmWeightOneKL where
  hom := LinearMap.mulLeft ℚ (MvPolynomial.X 0)
  hom_smul u m := by
    change MvPolynomial.X 0 * (gmRho u * m) = gmRho u * (MvPolynomial.X 0 * m)
    ring
  comm R' _ _ _ _ γ x := by
    rw [characterAction_act, characterAction_act, lTensor_smul_left]

/-- The action of `L⁺𝔾_m` is not trivial: the constant arc `t ↦ 2` acts by `2`. -/
theorem gmWeightOneKL_act_ne_one : ∃ γ : ArcGroup ℚ Gm ℚ, gmWeightOneKL.action.act ℚ γ ≠ 1 := by
  let c : (PowerSeries ℚ)ˣ := Units.map PowerSeries.C.toMonoidHom (Units.mk0 (2 : ℚ) two_ne_zero)
  refine ⟨Points.ofAlgHom ℚ Gm (AddMonoidAlgebra.lift ℚ _ ℤ
    ((Units.coeHom _).comp (zpowersHom _ c))), fun h => ?_⟩
  have h1 := congrArg (fun f => TensorProduct.lid ℚ (MvPolynomial ℕ ℚ) (f (1 ⊗ₜ 1))) h
  simp only [characterAction_act, Module.End.one_apply, map_smul, TensorProduct.lid_tmul,
    one_smul] at h1
  change PowerSeries.constantCoeff (AddMonoidAlgebra.lift ℚ _ ℤ _
    (AddMonoidAlgebra.single 1 1)) • (1 : MvPolynomial ℕ ℚ) = 1 at h1
  rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, zpowersHom_apply,
    toAdd_ofAdd, zpow_one] at h1
  change PowerSeries.constantCoeff (PowerSeries.C (2 : ℚ)) • (1 : MvPolynomial ℕ ℚ) = 1 at h1
  rw [PowerSeries.constantCoeff_C, MvPolynomial.smul_eq_C_mul, mul_one] at h1
  have h2 : (2 : ℚ) = 1 := MvPolynomial.C_injective ℕ ℚ (h1.trans (map_one _).symm)
  norm_num at h2

/-- The derivative law is not vacuous: `1 + ε ∈ Lie(L⁺𝔾_m)` goes to `1 ⊗ 1 ∈ 𝔤[[t]]`, which acts
on the weight-one module as the identity. -/
theorem gmWeightOneKL_lie_smul (m : MvPolynomial ℕ ℚ) :
    gmHarishChandraPair.lie ⟨gmEpsArc 1, gmEpsArc_mem 1⟩ • m = m := by
  change gmLie _ • m = m
  rw [gm_smul, gmLie, gmTangentSeries, evalT_gmEpsArc, epsPart_onePlusEps, gmRho_loop, arc,
    loopPolar_congr, zero_add, ← arc, loopConst_arc, map_one, map_one, one_mul]

/-- The module is not trivial: `t^{-1} ⊗ 1 ∈ ĝ_0` sends `1` to `y_0`. -/
theorem gmWeightOneKL_tinv_smul_one :
    loop ℚ ℚ κ0 κ0_lieInvariant κ0_isSymm (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ (1 : ℚ)) •
      (1 : gmWeightOneKL.carrier) = MvPolynomial.X 0 := by
  rw [gm_smul, gmRho_loop, mul_one]
  have h0 : loopConst (HahnSeries.single (-1 : ℤ) (1 : ℚ) ⊗ₜ (1 : ℚ)) = 0 := by
    rw [loopConst, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, one_smul]
    change algebraMap ℚ _ ((HahnSeries.single (-1 : ℤ) (1 : ℚ)).coeff 0) = 0
    rw [HahnSeries.coeff_single_of_ne (by norm_num), map_zero]
  rw [h0, add_zero, loopPolar, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, one_smul]
  change polarSum (poleBound _) _ = _
  rw [poleBound, HahnSeries.order_single one_ne_zero]
  simp [polarSum]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.KacMoody.PositiveLoop
