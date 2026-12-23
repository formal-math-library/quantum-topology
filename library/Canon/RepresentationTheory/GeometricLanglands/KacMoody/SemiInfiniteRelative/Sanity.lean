import Canon.RepresentationTheory.GeometricLanglands.KacMoody.SemiInfiniteRelative
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open scoped TensorProduct
open CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SemiInfiniteRelativeSanity

section Splitting

variable {k : Type*} [Field k] [CharZero k] {A Ared : Type*} [CommRing A] [HopfAlgebra k A]
  [CommRing Ared] [HopfAlgebra k Ared]

/-- Degenerate case `H_u = 1`: a linearly reductive `H` of finite type, with `q = s = id`, is a
reductive quotient splitting (the unipotence law holds for `O(H)/ker ε = k`).
Catalogue: rt-def-reductive-quotient-splitting-h-red-h. -/
theorem exists_id_splitting [Algebra.FiniteType k A]
    (hI : ∃ I : A →ₗ[k] k, I 1 = 1 ∧
      ∀ a, TensorProduct.lid k A (LinearMap.rTensor A I (Coalgebra.comul a)) = I a • 1) :
    ∃ S : HopfAlgebra.ReductiveQuotientSplitting k A A, S.quotient = BialgHom.id k A := by
  refine ⟨{ quotient := BialgHom.id k A, splitting := BialgHom.id k A
            splitting_comp_quotient := BialgHom.comp_id _, finiteType := inferInstance
            exists_integral := hI, kernel_unipotent := ?_ }, rfl⟩
  intro C hC _
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hker : a - algebraMap k A (Coalgebra.counit (R := k) a) ∈
      RingHom.ker (Bialgebra.counitAlgHom k A) := by simp [RingHom.mem_ker]
  have hmem : a - algebraMap k A (Coalgebra.counit (R := k) a) ∈
      HopfAlgebra.kernelIdeal (BialgHom.id k A) := Ideal.mem_map_of_mem _ hker
  have hq : Ideal.Quotient.mk (HopfAlgebra.kernelIdeal (BialgHom.id k A)) a =
      Coalgebra.counit (R := k) a • (1 : A ⧸ HopfAlgebra.kernelIdeal (BialgHom.id k A)) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact Ideal.Quotient.eq.2 hmem
  have h0 : Coalgebra.counit (R := k) a ≠ 0 := fun h => hc0 (by rw [hq, h, zero_smul])
  have := C.smul_mem (Coalgebra.counit (R := k) a)⁻¹ hc
  rwa [hq, smul_smul, inv_mul_cancel₀ h0, one_smul] at this

/-- The splitting `H_red → H` is a closed immersion: `s : O(H) → O(H_red)` is surjective.
Catalogue: rt-def-reductive-quotient-splitting-h-red-h. -/
theorem splitting_surjective (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared) :
    Function.Surjective S.splitting := fun b =>
  ⟨S.quotient b, DFunLike.congr_fun S.splitting_comp_quotient b⟩

/-- Non-instance: `𝔾_m → 1` is not a reductive quotient splitting (the kernel `𝔾_m` is a
torus, not unipotent: `ℚ·t` is a subcoalgebra of `ℚ[t^±]` without `1`).
Catalogue: rt-def-reductive-quotient-splitting-h-red-h. -/
theorem isEmpty_torus :
    IsEmpty (HopfAlgebra.ReductiveQuotientSplitting ℚ (AddMonoidAlgebra ℚ ℤ) ℚ) := by
  refine ⟨fun S => ?_⟩
  have hI : HopfAlgebra.kernelIdeal S.quotient = ⊥ := by
    have : RingHom.ker (Bialgebra.counitAlgHom ℚ ℚ) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).1 fun x y hxy => by
        simpa [CommSemiring.counit_apply] using hxy
    rw [HopfAlgebra.kernelIdeal, this, Ideal.map_bot]
  have hmk : ∀ x y : AddMonoidAlgebra ℚ ℤ,
      Ideal.Quotient.mk (HopfAlgebra.kernelIdeal S.quotient) x =
      Ideal.Quotient.mk _ y → x = y := fun x y hxy => by
    rwa [Ideal.Quotient.eq, hI, Ideal.mem_bot, sub_eq_zero] at hxy
  have hsm : ∀ (r : ℚ) (x : AddMonoidAlgebra ℚ ℤ),
      Ideal.Quotient.mk (HopfAlgebra.kernelIdeal S.quotient) (r • x) =
        r • Ideal.Quotient.mk (HopfAlgebra.kernelIdeal S.quotient) x := fun r x => by
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using
      map_smul (Ideal.Quotient.mkₐ ℚ (HopfAlgebra.kernelIdeal S.quotient)) r x
  set g : AddMonoidAlgebra ℚ ℤ := AddMonoidAlgebra.single 1 1
  have key := S.kernel_unipotent
    (Submodule.span ℚ {Ideal.Quotient.mk (HopfAlgebra.kernelIdeal S.quotient) g}) ?_ ?_
  · obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 key
    have h1 : r • g = 1 := hmk _ _ (by rw [hsm, hr, map_one])
    have := congrArg (fun f : AddMonoidAlgebra ℚ ℤ => f.coeff 0) h1
    simp only [g, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply] at this
    norm_num at this
  · rw [Ne, Submodule.span_singleton_eq_bot]
    intro h
    have h1 : g = 0 := hmk _ _ (by rw [h, map_zero])
    have := congrArg (fun f : AddMonoidAlgebra ℚ ℤ => f.coeff 1) h1
    simp only [g, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
    exact one_ne_zero this
  · intro a ha
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ha
    obtain rfl : r • g = a := hmk _ _ (by rw [hsm, hr])
    refine ⟨r • ((⟨_, Submodule.mem_span_singleton_self _⟩ :
      Submodule.span ℚ {Ideal.Quotient.mk (HopfAlgebra.kernelIdeal S.quotient) g}) ⊗ₜ
      (⟨_, Submodule.mem_span_singleton_self _⟩ :
      Submodule.span ℚ {Ideal.Quotient.mk (HopfAlgebra.kernelIdeal S.quotient) g})), ?_⟩
    simp [g]

end Splitting

section MapsGrp

variable {k : Type*} [Field k] [CharZero k] {A Ared B : Type*} [CommRing A] [HopfAlgebra k A]
  [CommRing Ared] [HopfAlgebra k Ared] [CommRing B] [HopfAlgebra k B]

/-- The point `q ∘ φ` of `MapsGrp(H, G)_φ` (extend `φ` trivially along `H → H_red`). -/
def trivialPoint (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared) (φ : B →ₐc[k] Ared) :
    S.MapsGrpFiber φ :=
  ⟨S.quotient.comp φ, by
    rw [← BialgHom.comp_assoc, S.splitting_comp_quotient, BialgHom.id_comp]⟩

/-- If `H_u` is trivial (`H_red → H` an isomorphism), `MapsGrp(H, G)_φ` is one point.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem mapsGrpFiber_unique_of_injective
    (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared) (φ : B →ₐc[k] Ared)
    (hS : Function.Injective S.splitting) :
    Nonempty (S.MapsGrpFiber φ) ∧ Subsingleton (S.MapsGrpFiber φ) :=
  ⟨⟨trivialPoint S φ⟩, ⟨fun ψ₁ ψ₂ => Subtype.ext (BialgHom.ext fun x =>
    hS ((DFunLike.congr_fun ψ₁.2 x).trans (DFunLike.congr_fun ψ₂.2 x).symm))⟩⟩

/-- The stabiliser of `φ` fixes the trivial extension `q ∘ φ`.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem smul_trivialPoint (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared)
    (φ : B →ₐc[k] Ared) (u : HopfAlgebra.mapsGrpStabilizer φ) :
    u • trivialPoint S φ = trivialPoint S φ :=
  Subtype.ext (by
    change (S.quotient.comp φ).comp _ = S.quotient.comp φ
    rw [BialgHom.comp_assoc]; exact congrArg S.quotient.comp (u⁻¹).2)

/-- `Stab_G(φ)` acts through conjugation: `g · ψ = ψ ∘ Ad_g` (`g ψ(·) g⁻¹` as group maps).
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem conjStabilizer_smul_val (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared)
    (φ : B →ₐc[k] Ared) (g : HopfAlgebra.conjStabilizer φ) (ψ : S.MapsGrpFiber φ) :
    (g • ψ).1 = ψ.1.comp (HopfAlgebra.adjoint (g : WithConv (B →ₐ[k] k))) :=
  rfl

/-- `Stab_G(φ)` fixes the trivial extension `q ∘ φ`.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem conjStabilizer_smul_trivialPoint (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared)
    (φ : B →ₐc[k] Ared) (g : HopfAlgebra.conjStabilizer φ) :
    g • trivialPoint S φ = trivialPoint S φ :=
  smul_trivialPoint S φ (HopfAlgebra.conjStabilizerHom φ g)

omit [CharZero k] in
/-- For commutative `G` (`O(G)` cocommutative) conjugation is trivial, `Ad_g = id`.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem adjoint_eq_id_of_isCocomm [Coalgebra.IsCocomm k B] (g : WithConv (B →ₐ[k] k)) :
    HopfAlgebra.adjoint g = BialgHom.id k B := by
  apply BialgHom.coe_toAlgHom_injective
  apply WithConv.toConv_injective
  change HopfAlgebra.adjointConv g = WithConv.toConv (AlgHom.id k B)
  rw [HopfAlgebra.adjointConv, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

omit [CharZero k] in
/-- `Ad_g` is conjugation by `g` on points: for `g, h ∈ G(k)`, `h ∘ Ad_g = g h g⁻¹`.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem point_comp_adjoint (g h : WithConv (B →ₐ[k] k)) :
    WithConv.toConv (h.ofConv.comp (HopfAlgebra.adjoint g : B →ₐ[k] B)) = g * h * g⁻¹ := by
  have e : ∀ f : WithConv (B →ₐ[k] k),
      HopfAlgebra.convPostcomp h.ofConv (HopfAlgebra.convPostcomp (Algebra.ofId k B) f) = f :=
    fun f => by
      simp only [HopfAlgebra.convPostcomp, MonoidHom.coe_mk, OneHom.coe_mk,
        ← AlgHom.comp_assoc, Subsingleton.elim (h.ofConv.comp (Algebra.ofId k B)) (AlgHom.id k k),
        AlgHom.id_comp, WithConv.toConv_ofConv]
  change HopfAlgebra.convPostcomp h.ofConv (HopfAlgebra.adjointConv g) = _
  rw [HopfAlgebra.adjointConv, map_mul, map_mul, e, e]
  rfl

omit [CharZero k] in
/-- For commutative `G`, `Stab_G(φ)` is all of `G(k)`.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem conjStabilizer_eq_top_of_isCocomm [Coalgebra.IsCocomm k B] (φ : B →ₐc[k] Ared) :
    HopfAlgebra.conjStabilizer φ = ⊤ :=
  eq_top_iff.2 fun g _ => by
    change φ.comp (HopfAlgebra.adjoint g⁻¹) = φ
    rw [adjoint_eq_id_of_isCocomm]; exact BialgHom.comp_id φ

/-- The `R`-point `R ⊗ (q ∘ φ)` of `MapsGrp(H, G)_φ`. -/
noncomputable def trivialPointAt (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared)
    (φ : B →ₐc[k] Ared) (R : CommAlgCat k) : (S.mapsGrpFiberFunctor φ).obj R :=
  ⟨HopfAlgebra.baseChange R (S.quotient.comp φ), BialgHom.coe_toAlgHom_injective
    (HopfAlgebra.Aux.algHom_ext_one_tmul fun b => by
      change (1 : R) ⊗ₜ S.splitting (S.quotient (φ b)) = 1 ⊗ₜ φ b
      rw [← BialgHom.comp_apply, S.splitting_comp_quotient, BialgHom.id_apply])⟩

/-- The functor of points is functorial on the trivial extension: `f : R → R'` sends
`R ⊗ (q ∘ φ)` to `R' ⊗ (q ∘ φ)`.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem mapsGrpFiberFunctor_map_trivialPointAt
    (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared) (φ : B →ₐc[k] Ared)
    {R R' : CommAlgCat k} (f : R ⟶ R') :
    (S.mapsGrpFiberFunctor φ).map f (trivialPointAt S φ R) = trivialPointAt S φ R' :=
  Subtype.ext (BialgHom.coe_toAlgHom_injective (HopfAlgebra.Aux.algHom_ext_one_tmul fun b => by
    change HopfAlgebra.Aux.mapBaseChangeAlgHom f.hom _ (1 ⊗ₜ b) = (1 : R') ⊗ₜ _
    rw [HopfAlgebra.Aux.mapBaseChangeAlgHom_one_tmul]
    change Algebra.TensorProduct.map f.hom (AlgHom.id k A) ((1 : R) ⊗ₜ _) = _
    rw [Algebra.TensorProduct.map_tmul, map_one]; rfl))

/-- The `k`-points are the value at `k`: `q ∘ φ` corresponds to `k ⊗ (q ∘ φ)`.
Catalogue: rt-con-mapsgrp-phi-fiber-phi-projection-mapsgrp. -/
theorem mapsGrpFiberEquiv_trivialPoint (S : HopfAlgebra.ReductiveQuotientSplitting k A Ared)
    (φ : B →ₐc[k] Ared) :
    S.mapsGrpFiberEquiv φ (trivialPoint S φ) = trivialPointAt S φ (CommAlgCat.of k k) :=
  rfl

end MapsGrp

/-- `ℚ` in every degree, `d^{i,i+1} = c` for even `i` and `0` otherwise. -/
noncomputable abbrev parityComplex (c : ℚ) : CochainComplex (ModuleCat.{0} ℚ) ℤ where
  X _ := ModuleCat.of ℚ ℚ
  d i j := if i + 1 = j ∧ Even i then ModuleCat.ofHom (c • LinearMap.id) else 0
  shape i j hij := if_neg fun h => hij h.1
  d_comp_d' i j l hij hjl := by
    change i + 1 = j at hij; change j + 1 = l at hjl
    subst hij hjl
    rcases (em (Even i)) with h | h
    · rw [if_neg (show ¬(i + 1 + 1 = i + 1 + 1 ∧ Even (i + 1)) from
        fun h' => (Int.even_add_one.1 h'.2) h), Limits.comp_zero]
    · rw [if_neg (show ¬(i + 1 = i + 1 ∧ Even i) from fun h' => h h'.2), Limits.zero_comp]

/-- The contraction `X^i → X^j`, `v ↦ x v`, when `j + 1 = i` and `j + e` is even. -/
noncomputable def parityContract (e i j : ℤ) : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ :=
  if j + 1 = i ∧ Even (j + e) then LinearMap.lsmul ℚ ℚ else 0

/-- The parity contractions anticommute (their composites vanish). -/
lemma parityContract_anticomm (e i j l : ℤ) (x y v : ℚ) :
    parityContract e j l x (parityContract e i j y v) +
      parityContract e j l y (parityContract e i j x v) = 0 := by
  simp only [parityContract]
  by_cases h1 : l + 1 = j ∧ Even (l + e)
  · by_cases h2 : j + 1 = i ∧ Even (j + e)
    · obtain ⟨rfl, h1'⟩ := h1
      have h3 := h2.2
      rw [add_right_comm, Int.even_add_one] at h3
      exact absurd h1' h3
    · rw [if_neg h2]; simp
  · rw [if_neg h1]; simp

/-- `BialgHom.id` is the identity linear map. -/
lemma bialgHom_id_toLinearMap :
    (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)).toLinearMap = LinearMap.id := rfl

/-- `𝔾_m` coacting on `ℚ` in degree `n` with weight `0` (`n` even) or `1` (`n` odd), no
tangent action, contractions `X^{2m} → X^{2m-1}`. -/
noncomputable def weightCoaction :
    CochainComplex.CartanCoaction ℚ (AddMonoidAlgebra ℚ ℤ) ℚ (parityComplex 0) where
  coact n := (TensorProduct.mk ℚ ℚ (AddMonoidAlgebra ℚ ℤ)).flip
    (AddMonoidAlgebra.single (if Even n then 0 else 1) 1)
  coact_counit n v := by
    simp only [LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.lTensor_tmul,
      AddMonoidAlgebra.counit_single, CommSemiring.counit_apply, TensorProduct.rid_tmul, one_smul]
  coact_coassoc n v := by
    simp only [LinearMap.flip_apply, TensorProduct.mk_apply, LinearMap.rTensor_tmul,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, AddMonoidAlgebra.comul_single,
      CommSemiring.comul_apply, TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply]
  coact_d i j := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul]
    split_ifs <;> simp
  tangent := 0
  tangent_mul x a b := by simp
  contract := parityContract 1
  contract_shape i j h := by
    simp only [parityContract]; split_ifs with h'; exacts [absurd h'.1 h, rfl]
  tangent_lie x y := by
    simp only [LinearMap.zero_apply, WithConv.toConv_zero, mul_zero, sub_self]
  contract_anticomm i j l x y v := parityContract_anticomm 1 i j l x y v
  cartan n x v := by
    simp
  lie_contract i j x y v := by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    simp only [LinearMap.zero_apply, LinearMap.lTensor_zero, map_zero, sub_self]

/-- `(H, 𝔥[1])`-invariants see the contractions: in degree `0` (weight `0`, so
`𝔾_m`-invariant) the basic part is `0`, as `i_1 = id : X^0 → X^{-1}`.
Catalogue: rt-def-relative-semi-infinite-cohomology. -/
theorem basicSubmodule_zero :
    weightCoaction.basicSubmodule (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) ⊤ 0 = ⊥ := by
  refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot ℚ).2 ?_
  have h2 := (Submodule.mem_inf.1 hv).2
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at h2
  simpa [weightCoaction, parityContract] using h2 (-1) 1 Submodule.mem_top

/-- `(H, 𝔥[1])`-invariants see the coaction: in degree `1` (weight `1`, no contraction) the
basic part is `0`.
Catalogue: rt-def-relative-semi-infinite-cohomology. -/
theorem basicSubmodule_one :
    weightCoaction.basicSubmodule (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) ⊤ 1 = ⊥ := by
  refine eq_bot_iff.2 fun v hv => (Submodule.mem_bot ℚ).2 ?_
  have h1 := (Submodule.mem_inf.1 hv).1
  rw [LinearMap.mem_eqLocus] at h1
  have h := congrArg (fun t => (TensorProduct.lid ℚ (AddMonoidAlgebra ℚ ℤ) t).coeff 0) h1
  simp only [weightCoaction, LinearMap.comp_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply, bialgHom_id_toLinearMap, LinearMap.lTensor_id, LinearMap.id_apply,
    TensorProduct.lid_tmul,
    Int.not_even_one, reduceIte, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply] at h
  norm_num at h
  linarith

/-- The bracket law: with zero tangent map (`L_x = 0`), every `i_⁅x,y⁆` vanishes.
Catalogue: rt-def-relative-semi-infinite-cohomology. -/
theorem contract_lie_eq_zero_of_tangent_eq_zero {k A h : Type*} [Field k] [CommRing A]
    [HopfAlgebra k A] [LieRing h] [LieAlgebra k h] {C : CochainComplex (ModuleCat.{0} k) ℤ}
    (P : CochainComplex.CartanCoaction k A h C) (hP : P.tangent = 0) (i j : ℤ) (x y : h) :
    P.contract i j ⁅x, y⁆ = 0 := by
  ext v
  rw [← P.lie_contract, hP]
  simp only [LinearMap.zero_apply, LinearMap.lTensor_zero, map_zero, sub_self]

/-- Non-instance: for `𝔥 = 𝔤𝔩₂(ℚ)` (`⁅E₁₁, E₁₂⁆ = E₁₂`), zero tangent map and the contraction
`i_{E₁₂} = id : X^1 → X^0` on `parityComplex 0` is not an `(H, 𝔥[1])`-structure, though it
satisfies the Cartan formula (`d = 0`, `L = 0`).
Catalogue: rt-def-relative-semi-infinite-cohomology. -/
theorem isEmpty_nonBracketCoaction :
    IsEmpty {P : CochainComplex.CartanCoaction ℚ (AddMonoidAlgebra ℚ ℤ)
      (Matrix (Fin 2) (Fin 2) ℚ) (parityComplex 0) //
        P.tangent = 0 ∧ ∀ v, P.contract 1 0 (Matrix.single (0 : Fin 2) (1 : Fin 2) 1) v = v} := by
  refine ⟨fun ⟨P, hP, hv⟩ => ?_⟩
  have hxy : ⁅(Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ)), Matrix.single (0 : Fin 2)
      (1 : Fin 2) (1 : ℚ)⁆ = Matrix.single 0 1 1 := by
    rw [LieRing.of_associative_ring_bracket, Matrix.single_mul_single_same,
      mul_one, Matrix.single_mul_single_of_ne (h := by decide), sub_zero]
  have h0 := contract_lie_eq_zero_of_tangent_eq_zero P hP 1 0
    (Matrix.single (0 : Fin 2) (0 : Fin 2) 1) (Matrix.single (0 : Fin 2) (1 : Fin 2) 1)
  rw [hxy] at h0
  have h1 := hv (1 : ℚ)
  rw [h0, LinearMap.zero_apply] at h1
  exact one_ne_zero h1.symm

/-- Relative to `𝔥' = 0` only the coaction counts: in degree `0` everything is basic.
Catalogue: rt-def-relative-semi-infinite-cohomology. -/
theorem basicSubmodule_bot_zero :
    weightCoaction.basicSubmodule (BialgHom.id ℚ (AddMonoidAlgebra ℚ ℤ)) ⊥ 0 = ⊤ := by
  refine eq_top_iff.2 fun v _ => Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [LinearMap.mem_eqLocus]
    simp only [weightCoaction, LinearMap.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, bialgHom_id_toLinearMap, LinearMap.lTensor_id, LinearMap.id_apply]
    rw [if_pos (show Even (0 : ℤ) from ⟨0, rfl⟩), ← AddMonoidAlgebra.one_def]
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, Submodule.mem_bot]
    rintro j x rfl; simp

/-- The scalar action `x ↦ x · id` of `ℚ` in every degree. -/
noncomputable def scalarAction (n : ℤ) :
    ℚ →ₗ⁅ℚ⁆ Module.End ℚ ((parityComplex 1).X n) :=
  (Algebra.ofId ℚ (Module.End ℚ ((parityComplex 1).X n))).toLieHom

/-- On `ℚ →(id) ℚ` (even to odd degrees), `i_x = x` from odd degrees is a
self-anticommuting homotopy from the zero action to the scalar action: `[d, i_x] = x`.
Catalogue: rt-def-self-anticommuting-homotopy-i-h-intertwining-two-g-can-actio. -/
theorem exists_scalarHomotopy :
    ∃ H : CochainComplex.ActionHomotopy (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ) (parityComplex 1)
      (fun _ => 0) scalarAction, H.contract = parityContract 0 :=
  ⟨{ a_d := fun i j x => by simp
     a'_d := fun i j x => LinearMap.ext fun v => by
       simp only [scalarAction, AlgHom.toLieHom_apply, Algebra.ofId_apply,
         Module.algebraMap_end_apply, LinearMap.comp_apply, map_smul]
     contract := parityContract 0
     contract_shape := fun i j h => by
       simp only [parityContract]; split_ifs with h'; exacts [absurd h'.1 h, rfl]
     contract_anticomm := parityContract_anticomm 0
     homotopy := fun n x v => by
       rcases Int.even_or_odd n with hn | hn
       · simp [parityComplex, parityContract, scalarAction, hn, Int.not_odd_iff_even.2 hn]
       · have hn' : ¬ Even n := Int.not_even_iff_odd.2 hn
         simp [parityComplex, parityContract, scalarAction, hn', hn]
     a'_contract := fun i j x y v => by
       have hxy : ⁅x, y⁆ = (0 : ℚ) := by
         rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
       simp only [scalarAction, AlgHom.toLieHom_apply, Algebra.ofId_apply,
         Module.algebraMap_end_apply, map_smul, sub_self, LieHom.id_apply, hxy, map_zero,
         LinearMap.zero_apply]
     a_contract := fun i j x y v => by simp }, rfl⟩

/-- A homotopy with zero contractions forces the two actions to agree.
Catalogue: rt-def-self-anticommuting-homotopy-i-h-intertwining-two-g-can-actio. -/
theorem eq_of_contract_eq_zero {k L g : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LieRing g] [LieAlgebra k g] {π : L →ₗ⁅k⁆ g} {C : CochainComplex (ModuleCat.{0} k) ℤ}
    {a a' : ∀ n, L →ₗ⁅k⁆ Module.End k (C.X n)}
    (H : CochainComplex.ActionHomotopy π C a a')
    (h0 : ∀ i j, H.contract i j = 0) : a = a' := by
  funext n; ext x v
  have h := H.homotopy n x v
  simp only [h0, LinearMap.zero_apply, map_zero, add_zero, sub_eq_zero] at h
  exact h.symm

section VertexPoisson

variable {k V : Type*} [Field k] [CharZero k] [CommRing V] [Algebra k V]

/-- `a_(n) 1 = 0`: the products act by derivations, so kill the unit.
Catalogue: rt-def-vertex-poisson-algebra. -/
theorem nprod_one (P : VertexPoissonAlgebra k V) (n : ℕ) (a : V) : P.nprod n a 1 = 0 := by
  simpa using P.leibniz n a 1 1

/-- Skew-symmetry in its easiest instance: if `a_(m) a = 0` for `m ≥ 1` then
`a_(0) a = -a_(0) a`, so `a_(0) a = 0`.
Catalogue: rt-def-vertex-poisson-algebra. -/
theorem nprod_zero_self (P : VertexPoissonAlgebra k V) (a : V)
    (h : ∀ m, 1 ≤ m → P.nprod m a a = 0) : P.nprod 0 a a = 0 := by
  have hs := P.skew 0 1 a a h
  rw [Finset.sum_range_one] at hs
  simp only [zero_add, pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
    neg_smul, one_smul, Module.End.one_apply] at hs
  have h2 : (2 : k) • P.nprod 0 a a = 0 := by
    rw [two_smul]; nth_rw 1 [hs]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Translation covariance `(Ta)_(n+1) = -(n+1) a_(n)`: if `T = 0` all products vanish.
Catalogue: rt-def-vertex-poisson-algebra. -/
theorem nprod_eq_zero_of_T_eq_zero (P : VertexPoissonAlgebra k V) (hT : P.T = 0) (n : ℕ)
    (a b : V) : P.nprod n a b = 0 := by
  have h := P.nprod_T_succ n a b
  rw [hT, Derivation.zero_apply, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_add_one_ne_zero n)

end VertexPoisson

end SemiInfiniteRelativeSanity

