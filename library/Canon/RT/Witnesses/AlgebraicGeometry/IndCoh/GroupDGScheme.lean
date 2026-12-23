import Canon.AlgebraicGeometry.IndCoh.GroupDGScheme
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Canon.AlgebraicGeometry.IndCoh.GroupDGScheme.Sanity

universe u

open CategoryTheory MonoidalCategory TensorProduct AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.IndCoh.GroupDGScheme

section Torus

variable (k : Type u) [Field k]

/-- The conjugation coaction of `𝔾_m` on `𝒪(𝔾_m)` is trivial. -/
theorem conjCoaction_laurent (f : LaurentPolynomial k) :
    AffineGroupScheme.conjCoaction k (LaurentPolynomial k) f = 1 ⊗ₜ f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, TensorProduct.tmul_add]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, TensorProduct.tmul_smul]
    simp only [AffineGroupScheme.conjCoaction, LinearMap.coe_comp, Function.comp_apply,
      LaurentPolynomial.comul_T, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply,
      LaurentPolynomial.antipode_T, LinearMap.id_apply]
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]

/-- `pt/𝔾_m ×_{𝔤𝔩₁/𝔾_m} pt/𝔾_m = 𝔤𝔩₁[-1]/𝔾_m`: the adjoint coaction of the torus `𝔾_m` on
`𝒪(𝔤𝔩₁[-1]) = Sym(𝔤𝔩₁^*[1])`, which is trivial (`𝔾_m` is abelian). -/
noncomputable def torusAdjointSelfIntersection :
    AffineGroupScheme.AdjointSelfIntersection k (LaurentPolynomial k) where
  coact := Algebra.TensorProduct.includeRight
  coact_counit := by
    ext x
    simp
  coact_coassoc := by
    ext x
    simp [Algebra.TensorProduct.one_def]
  coact_coord x y hy := by
    have hinj : Function.Injective
        (((RingHom.ker (Bialgebra.counitAlgHom k (LaurentPolynomial k))).subtype.restrictScalars
          k).lTensor (LaurentPolynomial k)) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
    have hy' : y = 1 ⊗ₜ x := hinj (by rw [hy, conjCoaction_laurent]; rfl)
    subst hy'
    simp

/-- `𝔾_m` over `ℚ`: the Langlands dual of `GL₁`, with its (trivial) adjoint coaction. -/
noncomputable def torusAdjointSelfIntersectionRat :
    AffineGroupScheme.AdjointSelfIntersection ℚ (LaurentPolynomial ℚ) :=
  torusAdjointSelfIntersection ℚ

end Torus

section Coadjoint

open WithConv AffineGroupScheme

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The conjugation coaction as an algebra map: `i₁ * i₂ * i₁⁻¹` in the convolution group of
algebra maps `H → H ⊗ H`. -/
noncomputable def conjAlgHom : H →ₐ[k] H ⊗[k] H :=
  (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) *
    toConv (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) *
    (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H))⁻¹).ofConv

/-- `conjCoaction` is the algebra map `conjAlgHom`. -/
theorem conjCoaction_eq_conjAlgHom : conjCoaction k H = (conjAlgHom k H).toLinearMap := by
  have key : ∀ t : (H ⊗[k] H) ⊗[k] H,
      ((LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)).rTensor H ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k H H).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc k H H H).toLinearMap) t =
      Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
        ((Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map
          (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)))
        ((Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).comp
          (HopfAlgebra.antipodeAlgHom k H)) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul ab c =>
      induction ab using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]
  ext f
  change
    ((LinearMap.mul' k H ∘ₗ TensorProduct.map LinearMap.id (HopfAlgebra.antipode k)).rTensor H ∘ₗ
        (TensorProduct.assoc k H H H).symm.toLinearMap ∘ₗ
        (TensorProduct.comm k H H).toLinearMap.lTensor H ∘ₗ
        (TensorProduct.assoc k H H H).toLinearMap)
      ((Coalgebra.comul (R := k) (A := H)).rTensor H (Coalgebra.comul f)) = _
  rw [key, conjAlgHom]
  simp only [AlgHom.convMul_def, WithConv.ofConv_toConv, AlgHom.toLinearMap_apply,
    AlgHom.coe_comp, Function.comp_apply, Bialgebra.comulAlgHom_apply]
  congr 1
  induction Coalgebra.comul (R := k) f using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.coe_comp,
      Function.comp_apply, Bialgebra.comulAlgHom_apply]
    rfl

theorem conjCoaction_apply (f : H) : conjCoaction k H f = conjAlgHom k H f := by
  rw [conjCoaction_eq_conjAlgHom]
  rfl

/-- Composing with an algebra map `φ` carries `conjAlgHom` to `φ i₁ * φ i₂ * (φ i₁)⁻¹`. -/
theorem comp_conjAlgHom (φ : H ⊗[k] H →ₐ[k] H) :
    φ.comp (conjAlgHom k H) =
      (toConv (φ.comp Algebra.TensorProduct.includeLeft) *
        toConv (φ.comp Algebra.TensorProduct.includeRight) *
        (toConv (φ.comp Algebra.TensorProduct.includeLeft))⁻¹).ofConv := by
  rw [conjAlgHom, AlgHom.comp_convMul_distrib, ofConv_toConv, AlgHom.comp_convMul_distrib,
    ofConv_toConv]
  rfl

/-- Counit law of the conjugation coaction in the acting variable: `ρ(f)(e, h) = f(h)`. -/
theorem counit_rTensor_conjCoaction (f : H) :
    (Coalgebra.counit (R := k) (A := H)).rTensor H (conjCoaction k H f) = 1 ⊗ₜ f := by
  set φ : H ⊗[k] H →ₐ[k] H := Algebra.TensorProduct.lift
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) (AlgHom.id k H)
    (fun _ _ => .all _ _)
  have h1 : toConv (φ.comp Algebra.TensorProduct.includeLeft) = 1 := by
    apply WithConv.ofConv_injective
    ext x
    simp [φ, AlgHom.convOne_apply]
  have h2 : φ.comp Algebra.TensorProduct.includeRight = AlgHom.id k H := by
    ext x
    simp [φ]
  have hφ : φ.comp (conjAlgHom k H) = AlgHom.id k H := by
    rw [comp_conjAlgHom, h1, h2]
    simp
  have hl : ∀ t : H ⊗[k] H,
      TensorProduct.lid k H ((Coalgebra.counit (R := k) (A := H)).rTensor H t) = φ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [φ, Algebra.smul_def]
  apply (TensorProduct.lid k H).injective
  rw [hl, conjCoaction_apply, ← AlgHom.comp_apply, hφ]
  simp

/-- The other counit law: `ρ(f)(g, e) = f(e)`. -/
theorem counit_conjAlgHom (f : H) :
    Algebra.TensorProduct.lift (AlgHom.id k H)
      ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) (fun _ _ => .all _ _)
      (conjAlgHom k H f) = algebraMap k H (Coalgebra.counit f) := by
  set ψ : H ⊗[k] H →ₐ[k] H := Algebra.TensorProduct.lift (AlgHom.id k H)
    ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) (fun _ _ => .all _ _)
  have h1 : ψ.comp Algebra.TensorProduct.includeLeft = AlgHom.id k H := by
    ext x
    simp [ψ]
  have h2 : toConv (ψ.comp Algebra.TensorProduct.includeRight) = 1 := by
    apply WithConv.ofConv_injective
    ext x
    simp [ψ, AlgHom.convOne_apply]
  have hψ : ψ.comp (conjAlgHom k H) = (1 : WithConv (H →ₐ[k] H)).ofConv := by
    rw [comp_conjAlgHom, h1, h2, mul_one, mul_inv_cancel]
  rw [← AlgHom.comp_apply, hψ, AlgHom.convOne_apply]

end Coadjoint

section Coadjoint

open WithConv AffineGroupScheme

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

theorem sub_counit_mem (f : H) :
    f - algebraMap k H (Coalgebra.counit f) ∈ RingHom.ker (Bialgebra.counitAlgHom k H) := by
  simp [RingHom.mem_ker]

/-- The projection `H → 𝔪_e/𝔪_e²`, `f ↦ [f - ε(f)]`. -/
noncomputable def cotProj : H →ₗ[k] (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent where
  toFun f := (RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent ⟨_, sub_counit_mem k H f⟩
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext
    simp only [map_add, Submodule.coe_add]
    ring
  map_smul' c f := by
    rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
    congr 1
    ext
    simp [Algebra.smul_def, mul_sub]

variable {k H}

theorem cotProj_of_mem (x : RingHom.ker (Bialgebra.counitAlgHom k H)) :
    cotProj k H x = (RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent x := by
  have hx : Coalgebra.counit (R := k) (x : H) = 0 := x.2
  change (RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent _ = _
  congr 1
  ext
  simp only [hx, map_zero, sub_zero]

theorem cotProj_one : cotProj k H 1 = 0 := by
  change (RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent _ = 0
  rw [Ideal.toCotangent_eq_zero]
  simp

/-- `f ↦ [f - ε(f)]` is a derivation at the unit. -/
theorem cotProj_mul (f g : H) :
    cotProj k H (f * g) = Coalgebra.counit (R := k) f • cotProj k H g +
      Coalgebra.counit (R := k) g • cotProj k H f := by
  set I := RingHom.ker (Bialgebra.counitAlgHom k H)
  set u : I := ⟨_, sub_counit_mem k H f⟩
  set v : I := ⟨_, sub_counit_mem k H g⟩
  have e : cotProj k H (f * g) = I.toCotangent
      (Coalgebra.counit (R := k) f • v + Coalgebra.counit (R := k) g • u) := by
    change I.toCotangent _ = _
    rw [Ideal.toCotangent_eq, pow_two]
    convert Ideal.mul_mem_mul u.2 v.2 using 1
    simp only [u, v, Submodule.coe_add, Submodule.coe_smul_of_tower, Bialgebra.counit_mul, map_mul,
      Algebra.smul_def]
    ring
  rw [e, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  rfl

end Coadjoint

section Coadjoint

open WithConv AffineGroupScheme

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- `x a(e) ⊗ m = e • (x ⊗ m)`. -/
theorem mul_algebraMap_tmul {M : Type u} [AddCommGroup M] [Module k M] (x : H) (e : k) (m : M) :
    (x * algebraMap k H e) ⊗ₜ[k] m = e • (x ⊗ₜ[k] m) := by
  rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul']

/-- `1 ⊗ [·]` is a derivation along `1 ⊗ ε : H ⊗ H → H`. -/
theorem lTensor_cotProj_mul (s t : H ⊗[k] H) :
    (cotProj k H).lTensor H (s * t) =
      (cotProj k H).lTensor H (s * (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (Algebra.TensorProduct.lift (AlgHom.id k H)
          ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) (fun _ _ => .all _ _) t)) +
      (cotProj k H).lTensor H (t * (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (Algebra.TensorProduct.lift (AlgHom.id k H)
          ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) (fun _ _ => .all _ _) s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]; abel
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]; abel
    | tmul c d =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, cotProj_mul,
        Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply,
        AlgHom.id_apply, AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply,
        Bialgebra.counitAlgHom_apply, mul_one, mul_smul_comm, map_smul,
        TensorProduct.tmul_add, TensorProduct.tmul_smul, mul_algebraMap_tmul]
      rw [mul_comm c a]
      abel

/-- The coadjoint coaction on `𝔪_e/𝔪_e²`, `[x] ↦ (1 ⊗ [·])(ρ(x))`. -/
noncomputable def coadCot : (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent →ₗ[k]
    H ⊗[k] (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent :=
  Ideal.Cotangent.lift (((cotProj k H).lTensor H ∘ₗ conjCoaction k H) ∘ₗ
    (RingHom.ker (Bialgebra.counitAlgHom k H)).subtype.restrictScalars k) (fun x y => by
      have hx : Coalgebra.counit (R := k) (x : H) = 0 := x.2
      have hy : Coalgebra.counit (R := k) (y : H) = 0 := y.2
      change (cotProj k H).lTensor H (conjCoaction k H ((x : H) * y)) = 0
      rw [conjCoaction_apply, map_mul, lTensor_cotProj_mul, counit_conjAlgHom,
        counit_conjAlgHom, hx, hy]
      simp)

theorem coadCot_toCotangent (x : RingHom.ker (Bialgebra.counitAlgHom k H)) :
    coadCot ((RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent x) =
      (cotProj k H).lTensor H (conjCoaction k H x) :=
  rfl

/-- The coordinates of `ǧ[-1]` anticommute. -/
theorem coord_anticomm (m m' : (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent) :
    PointSelfIntersection.coord k H _ m * PointSelfIntersection.coord k H _ m' =
      -(PointSelfIntersection.coord k H _ m' * PointSelfIntersection.coord k H _ m) := by
  have h := RingQuot.mkAlgHom_rel k (ShiftedSymmetricAlgebra.Rel.comm (R := k) (n := -1) m m')
  rw [map_mul, map_zsmul, map_mul] at h
  have hn : (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) = -1 := by decide
  rw [hn, neg_one_zsmul] at h
  exact h

theorem lTensor_coord_anticomm (s t : H ⊗[k] (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent) :
    (PointSelfIntersection.coord k H _).lTensor H s *
        (PointSelfIntersection.coord k H _).lTensor H t =
      -((PointSelfIntersection.coord k H _).lTensor H t *
        (PointSelfIntersection.coord k H _).lTensor H s) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]; abel
  | tmul a m =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, mul_add, map_add, hx, hy]; abel
    | tmul b m' =>
      simp only [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, coord_anticomm m,
        TensorProduct.tmul_neg, mul_comm a b]

theorem lTensor_coord_sq (t : H ⊗[k] (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent) :
    (PointSelfIntersection.coord k H _).lTensor H t *
        (PointSelfIntersection.coord k H _).lTensor H t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, mul_add, hx, hy, lTensor_coord_anticomm y x]
    abel
  | tmul a m =>
    rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      PointSelfIntersection.coord_mul_self, TensorProduct.tmul_zero]

variable (k H) in
/-- The coadjoint coaction of `Ǧ = Spec H` on `𝒪(ǧ[-1]) = Sym(ǧ^*[1])`, extended
multiplicatively from `coadCot` on the coordinates. -/
noncomputable def coadCoact : PointSelfIntersection k H (Bialgebra.counitAlgHom k H) →ₐ[k]
    H ⊗[k] PointSelfIntersection k H (Bialgebra.counitAlgHom k H) :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k
    ((PointSelfIntersection.coord k H _).lTensor H ∘ₗ coadCot), by
    rintro _ _ (⟨m, m'⟩ | ⟨m, -⟩)
    · have hn : (((-1 : ℤ).negOnePow : ℤˣ) : ℤ) = -1 := by decide
      rw [map_zsmul, map_mul, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply, hn,
        neg_one_zsmul]
      exact lTensor_coord_anticomm _ _
    · rw [map_mul, map_zero, TensorAlgebra.lift_ι_apply]
      exact lTensor_coord_sq _⟩

theorem coadCoact_coord (m : (RingHom.ker (Bialgebra.counitAlgHom k H)).Cotangent) :
    coadCoact k H (PointSelfIntersection.coord k H _ m) =
      (PointSelfIntersection.coord k H _).lTensor H (coadCot m) := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k m)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
  rfl

/-- On every `[f - ε(f)]`: `coact = (1 ⊗ coord [·]) ∘ ρ`. -/
theorem coadCoact_coord_cotProj (f : H) :
    coadCoact k H (PointSelfIntersection.coord k H _ (cotProj k H f)) =
      ((PointSelfIntersection.coord k H _ ∘ₗ cotProj k H).lTensor H) (conjCoaction k H f) := by
  change coadCoact k H (PointSelfIntersection.coord k H _
    ((RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent ⟨_, sub_counit_mem k H f⟩)) = _
  rw [coadCoact_coord, coadCot_toCotangent, LinearMap.lTensor_comp, LinearMap.comp_apply]
  congr 1
  change (cotProj k H).lTensor H (conjCoaction k H (f - algebraMap k H _)) = _
  rw [map_sub, conjCoaction_apply, conjCoaction_apply, AlgHom.commutes, map_sub,
    Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (A := H),
    ← TensorProduct.smul_tmul', map_smul, LinearMap.lTensor_tmul,
    cotProj_one, TensorProduct.tmul_zero, smul_zero, sub_zero]

end Coadjoint

section Coadjoint

open WithConv AffineGroupScheme

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- `pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ = ǧ[-1]/Ǧ` for an affine group scheme `Ǧ = Spec H`: the coadjoint
coaction of `H` on `𝒪(ǧ[-1]) = Sym(ǧ^*[1])`, `ǧ^* = 𝔪_e/𝔪_e²`, `[x] ↦ (1 ⊗ [·])(ρ(x))` with
`ρ` the conjugation coaction, extended multiplicatively. -/
noncomputable def coadjointSelfIntersection : AdjointSelfIntersection k H where
  coact := coadCoact k H
  coact_counit := by
    set L := PointSelfIntersection.coord k H (Bialgebra.counitAlgHom k H) ∘ₗ cotProj k H
    have hc : ∀ t : H ⊗[k] H,
        Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k _) (L.lTensor H t) =
          L.lTensor k ((Coalgebra.counit (R := k) (A := H)).rTensor H t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp
    have h : (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k _)).comp
        (coadCoact k H) = (Algebra.TensorProduct.lid k
          (PointSelfIntersection k H (Bialgebra.counitAlgHom k H))).symm.toAlgHom := by
      refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun m => ?_))
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ m
      change Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k _)
          (coadCoact k H (PointSelfIntersection.coord k H _
            ((RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent x))) =
        (Algebra.TensorProduct.lid k _).symm (PointSelfIntersection.coord k H _
            ((RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent x))
      rw [← cotProj_of_mem, coadCoact_coord_cotProj, hc, counit_rTensor_conjCoaction]
      simp [L]
    exact LinearMap.ext fun p => DFunLike.congr_fun h p
  coact_coassoc := by
    set L := PointSelfIntersection.coord k H (Bialgebra.counitAlgHom k H) ∘ₗ cotProj k H
    have ha : ∀ (s : H ⊗[k] H) (b : H),
        Algebra.TensorProduct.assoc k k k H H _ (s ⊗ₜ L b) =
          (L.lTensor H).lTensor H (TensorProduct.assoc k H H H (s ⊗ₜ b)) := by
      intro s b
      induction s using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul c d => simp
    have hL : ∀ t : H ⊗[k] H,
        Algebra.TensorProduct.assoc k k k H H _
            (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k _)
              (L.lTensor H t)) =
          (L.lTensor H).lTensor H (TensorProduct.assoc k H H H
            ((Coalgebra.comul (R := k) (A := H)).rTensor H t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]
        exact ha _ _
    have hR : ∀ t : H ⊗[k] H,
        Algebra.TensorProduct.map (AlgHom.id k H) (coadCoact k H) (L.lTensor H t) =
          (L.lTensor H ∘ₗ conjCoaction k H).lTensor H t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul,
          AlgHom.id_apply, LinearMap.comp_apply, coadCoact_coord_cotProj]
        rfl
    have h : (Algebra.TensorProduct.assoc k k k H H _).toAlgHom.comp
        ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k _)).comp
          (coadCoact k H)) =
        (Algebra.TensorProduct.map (AlgHom.id k H) (coadCoact k H)).comp (coadCoact k H) := by
      refine RingQuot.ringQuot_ext' k _ _ (TensorAlgebra.hom_ext (LinearMap.ext fun m => ?_))
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ m
      change Algebra.TensorProduct.assoc k k k H H _
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k _)
            (coadCoact k H (PointSelfIntersection.coord k H _
              ((RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent x)))) =
        Algebra.TensorProduct.map (AlgHom.id k H) (coadCoact k H)
          (coadCoact k H (PointSelfIntersection.coord k H _
            ((RingHom.ker (Bialgebra.counitAlgHom k H)).toCotangent x)))
      rw [← cotProj_of_mem, coadCoact_coord_cotProj, hL, hR]
      have e := LinearMap.congr_fun (conjCoaction_coassoc (k := k) (H := H)) (x : H)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at e
      rw [e]
      simp only [LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact LinearMap.ext fun p => DFunLike.congr_fun h p
  coact_coord x y hy := by
    rw [← cotProj_of_mem, coadCoact_coord_cotProj, ← hy, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp, LinearMap.comp_assoc]
    congr 3
    exact LinearMap.ext fun z => cotProj_of_mem z

end Coadjoint

/-- `a (-(b c)) + c = 0` when `a b = 1`. -/
theorem mul_neg_mul_add_self {R : Type u} [CommRing R] (a b c : R) (h : a * b = 1) :
    a * -(b * c) + c = 0 := by
  rw [mul_neg, ← mul_assoc, h, one_mul, neg_add_cancel]

section Affine

open LaurentPolynomial

attribute [local instance 2000] Algebra.toModule

variable (k : Type u) [Field k]

/-- `𝒪(Aff₁) = k[a, a⁻¹][b]`, the ring of the affine group `Aff₁ = 𝔾_a ⋊ 𝔾_m` of the line,
`(a, b) · (a', b') = (a a', a b' + b)` (`x ↦ a x + b`); `a = Polynomial.C (T 1)`, `b = X`. -/
abbrev AffRing : Type u := Polynomial (LaurentPolynomial k)

/-- `𝒪(Aff₁ × Aff₁)` is commutative. -/
theorem affRing_tensor_commute (x y : AffRing k ⊗[k] AffRing k) : Commute x y :=
  Commute.all x y

/-- The group law of `Aff₁` on functions: `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ 1`. -/
noncomputable def affComul : AffRing k →ₐ[k] AffRing k ⊗[k] AffRing k :=
  Polynomial.eval₂AlgHom
    ((Algebra.TensorProduct.map (Polynomial.CAlgHom : _ →ₐ[k] AffRing k) Polynomial.CAlgHom).comp
      (Bialgebra.comulAlgHom k (LaurentPolynomial k)))
    ((Polynomial.C (T 1) : AffRing k) ⊗ₜ[k] (Polynomial.X : AffRing k) +
      (Polynomial.X : AffRing k) ⊗ₜ[k] (1 : AffRing k))
    (fun _ => affRing_tensor_commute k _ _)

/-- The unit of `Aff₁` on functions: `a ↦ 1`, `b ↦ 0`. -/
noncomputable def affCounit : AffRing k →ₐ[k] k :=
  Polynomial.eval₂AlgHom (Bialgebra.counitAlgHom k (LaurentPolynomial k)) 0
    (fun _ => Commute.all _ _)

/-- The inverse of `Aff₁` on functions: `a ↦ a⁻¹`, `b ↦ -a⁻¹ b`. -/
noncomputable def affAntipode : AffRing k →ₐ[k] AffRing k :=
  Polynomial.eval₂AlgHom
    ((Polynomial.CAlgHom : _ →ₐ[k] AffRing k).comp (HopfAlgebra.antipodeAlgHom k _))
    (-(Polynomial.C (T (-1)) * Polynomial.X)) (fun _ => Commute.all _ _)

@[simp] theorem affComul_C_T (n : ℤ) :
    affComul k (Polynomial.C (T n)) =
      (Polynomial.C (T n) : AffRing k) ⊗ₜ[k] (Polynomial.C (T n) : AffRing k) := by
  simp [affComul]

@[simp] theorem affComul_X :
    affComul k Polynomial.X = (Polynomial.C (T 1) : AffRing k) ⊗ₜ[k] (Polynomial.X : AffRing k) +
      (Polynomial.X : AffRing k) ⊗ₜ[k] (1 : AffRing k) := by
  simp [affComul]

@[simp] theorem affCounit_C_T (n : ℤ) : affCounit k (Polynomial.C (T n)) = 1 := by
  simp [affCounit]

@[simp] theorem affCounit_X : affCounit k Polynomial.X = 0 := by
  simp [affCounit]

@[simp] theorem affAntipode_C_T (n : ℤ) :
    affAntipode k (Polynomial.C (T n)) = Polynomial.C (T (-n)) := by
  simp [affAntipode]

@[simp] theorem affAntipode_X :
    affAntipode k Polynomial.X = -(Polynomial.C (T (-1)) * Polynomial.X) := by
  simp [affAntipode]

/-- Algebra maps out of `𝒪(Aff₁)` agree when they agree on every `a^n` and on `b`. -/
theorem affRing_algHom_ext {B : Type u} [Semiring B] [Algebra k B] {f g : AffRing k →ₐ[k] B}
    (hT : ∀ n : ℤ, f (Polynomial.C (T n)) = g (Polynomial.C (T n)))
    (hX : f Polynomial.X = g Polynomial.X) : f = g := by
  refine Polynomial.algHom_ext' ?_ hX
  exact AddMonoidAlgebra.algHom_ext (R := k) (A := k) (M := ℤ) (fun n => hT n)
    (Subsingleton.elim _ _)

theorem affComul_coassoc :
    (Algebra.TensorProduct.assoc k k k (AffRing k) (AffRing k) (AffRing k)).toAlgHom.comp
      ((Algebra.TensorProduct.map (affComul k) (.id k (AffRing k))).comp (affComul k)) =
    (Algebra.TensorProduct.map (.id k (AffRing k)) (affComul k)).comp (affComul k) := by
  refine affRing_algHom_ext k (fun n => ?_) ?_
  · simp
  · simp [TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc,
      Algebra.TensorProduct.one_def]

theorem affComul_rTensor :
    (Algebra.TensorProduct.map (affCounit k) (.id k (AffRing k))).comp (affComul k) =
      (Algebra.TensorProduct.lid k (AffRing k)).symm := by
  refine affRing_algHom_ext k (fun n => ?_) ?_
  · simp
  · simp

theorem affComul_lTensor :
    (Algebra.TensorProduct.map (.id k (AffRing k)) (affCounit k)).comp (affComul k) =
      (Algebra.TensorProduct.rid k k (AffRing k)).symm := by
  refine affRing_algHom_ext k (fun n => ?_) ?_
  · simp
  · simp

noncomputable instance : Bialgebra k (AffRing k) :=
  Bialgebra.ofAlgHom (affComul k) (affCounit k) (affComul_coassoc k) (affComul_rTensor k)
    (affComul_lTensor k)

theorem affRing_comulAlgHom : Bialgebra.comulAlgHom k (AffRing k) = affComul k :=
  AlgHom.ext fun _ => rfl

theorem affRing_counitAlgHom : Bialgebra.counitAlgHom k (AffRing k) = affCounit k :=
  AlgHom.ext fun _ => rfl

theorem affC_T_mul_C_T (m n : ℤ) :
    (Polynomial.C (T m) : AffRing k) * Polynomial.C (T n) = Polynomial.C (T (m + n)) := by
  rw [← Polynomial.C_mul, ← T_add]

theorem affAntipode_left :
    (Algebra.TensorProduct.lift (affAntipode k) (AlgHom.id k (AffRing k))
      (fun _ _ => Commute.all _ _)).comp (affComul k) =
      (Algebra.ofId k (AffRing k)).comp (affCounit k) := by
  refine affRing_algHom_ext k (fun n => ?_) ?_
  · simp only [AlgHom.comp_apply, affComul_C_T, Algebra.TensorProduct.lift_tmul,
      affAntipode_C_T, AlgHom.id_apply, affC_T_mul_C_T, neg_add_cancel, T_zero, map_one,
      affCounit_C_T]
  · simp only [AlgHom.comp_apply, affComul_X, map_add, Algebra.TensorProduct.lift_tmul,
      affAntipode_C_T, affAntipode_X, AlgHom.id_apply, affCounit_X, map_zero, mul_one]
    exact add_neg_cancel _

theorem affAntipode_right :
    (Algebra.TensorProduct.lift (AlgHom.id k (AffRing k)) (affAntipode k)
      (fun _ _ => Commute.all _ _)).comp (affComul k) =
      (Algebra.ofId k (AffRing k)).comp (affCounit k) := by
  refine affRing_algHom_ext k (fun n => ?_) ?_
  · simp only [AlgHom.comp_apply, affComul_C_T, Algebra.TensorProduct.lift_tmul,
      affAntipode_C_T, AlgHom.id_apply, affC_T_mul_C_T, add_neg_cancel, T_zero, map_one,
      affCounit_C_T]
  · simp only [AlgHom.comp_apply, affComul_X, map_add, Algebra.TensorProduct.lift_tmul,
      affAntipode_X, AlgHom.id_apply, affCounit_X, map_zero, map_one, mul_one]
    have h : (Polynomial.C (T 1) : AffRing k) * Polynomial.C (T (-1)) = 1 := by
      rw [affC_T_mul_C_T, add_neg_cancel, T_zero, map_one]
    exact mul_neg_mul_add_self _ _ _ h

noncomputable instance : HopfAlgebra k (AffRing k) :=
  HopfAlgebra.ofAlgHom (affAntipode k)
    (by rw [affRing_comulAlgHom, affRing_counitAlgHom]; exact affAntipode_left k)
    (by rw [affRing_comulAlgHom, affRing_counitAlgHom]; exact affAntipode_right k)

end Affine

section Model

/-- `pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ = ǧ[-1]/Ǧ` for `Ǧ = Aff₁ = 𝔾_a ⋊ 𝔾_m` over `ℚ` (the affine group of the
line, `𝒪 = ℚ[a, a⁻¹][b]`, non-commutative): the coadjoint coaction on `𝒪(ǧ[-1]) = Λ(ǧ^*)`,
`ǧ^* = 𝔪_e/𝔪_e²` spanned by `[a - 1]`, `[b]`, with `[b] ↦ a ⊗ [b] - b ⊗ [a - 1]`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §1.2.1, unnumbered (`Ǧ` an affine algebraic group, `ǧ/Ǧ` the adjoint quotient). -/
noncomputable def affAdjointSelfIntersectionRat :
    AffineGroupScheme.AdjointSelfIntersection ℚ (AffRing ℚ) :=
  coadjointSelfIntersection ℚ (AffRing ℚ)

/-- `a ≠ 1` in `ℚ[a, a⁻¹]`. -/
theorem laurent_T_one_ne_one : (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ≠ 1 := by
  rw [← LaurentPolynomial.T_zero]
  intro h
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 h)

/-- Non-degeneracy of the model: `Aff₁` is not commutative, so its conjugation coaction is not
the trivial one `f ↦ 1 ⊗ f` (as it is for the torus `𝔾_m`); evaluated at `(a, b) = (T, 0)` and
`(1, 1)`, `Δ b = a ⊗ b + b ⊗ 1` gives `T` while `τ(Δ b)` gives `1`. -/
theorem affRat_conjCoaction_ne_trivial :
    ¬ ∀ f : AffRing ℚ, AffineGroupScheme.conjCoaction ℚ (AffRing ℚ) f = 1 ⊗ₜ f := by
  intro h
  set φ : AffRing ℚ ⊗[ℚ] AffRing ℚ →ₐ[ℚ] LaurentPolynomial ℚ := Algebra.TensorProduct.lift
    (Polynomial.eval₂AlgHom (AlgHom.id ℚ _) 0 (fun _ => Commute.all _ _))
    (Polynomial.eval₂AlgHom (AlgHom.id ℚ _) 1 (fun _ => Commute.all _ _)) (fun _ _ => .all _ _)
  have e := congrArg φ (AffineGroupScheme.comm_comul_of_conjCoaction_eq h Polynomial.X)
  change φ (TensorProduct.comm ℚ _ _ (affComul ℚ Polynomial.X)) = φ (affComul ℚ Polynomial.X) at e
  rw [affComul_X] at e
  simp [φ] at e
  exact laurent_T_one_ne_one e.symm

end Model

end RT.Witnesses.AlgebraicGeometry.IndCoh.GroupDGScheme
