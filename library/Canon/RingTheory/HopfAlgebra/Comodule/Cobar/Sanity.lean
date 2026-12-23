import Canon.RingTheory.HopfAlgebra.Comodule.Cobar

noncomputable section

open TensorProduct CategoryTheory
open Coalgebra hiding TensorProduct.map TensorProduct.map_tmul TensorProduct.lid TensorProduct.rid
  TensorProduct.assoc TensorProduct.assoc_tmul TensorProduct.lid_tmul TensorProduct.rid_tmul

universe u

section Construction

variable {R C M N : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RightComodule R C M) (Q : LeftComodule R C N)

/-- `s_0 ∘ d_0 = 1` on `C^0(M, Γ, N)` (counit law of `M`).
Catalogue: ht-con-cobar-construction. -/
theorem RightComodule.cobarCodegeneracy_comp_cobarCoface_zero (m : M) (n : N) :
    cobarCodegeneracy R C M N 0 0 (P.cobarCoface Q 0 0 (m ⊗ₜ[R] n)) = m ⊗ₜ[R] n := by
  change ((TensorProduct.lid R N).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor N).lTensor M
    (TensorProduct.assoc R M C N (P.coact.rTensor N (m ⊗ₜ[R] n))) = m ⊗ₜ[R] n
  have h := LinearMap.congr_fun P.coact_counit m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
  rw [LinearMap.rTensor_tmul]
  conv_rhs => rw [← h]
  induction P.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp_all [add_tmul]

/-- `s_0 ∘ d_1 = 1` on `C^0(M, Γ, N)` (counit law of `N`).
Catalogue: ht-con-cobar-construction. -/
theorem RightComodule.cobarCodegeneracy_comp_cobarCoface_one (m : M) (n : N) :
    cobarCodegeneracy R C M N 0 0 (P.cobarCoface Q 0 1 (m ⊗ₜ[R] n)) = m ⊗ₜ[R] n := by
  change m ⊗ₜ[R] (TensorProduct.lid R N ((counit (R := R) (A := C)).rTensor N (Q.coact n))) =
    m ⊗ₜ[R] n
  have h := LinearMap.congr_fun Q.counit_coact n
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
  rw [h]

/-- `s_0 ∘ d_1 = 1` on `C^1(M, Γ, N)`: `d_1` is `Δ` on the first factor `Γ` (counit law of `Γ`).
Catalogue: ht-con-cobar-construction. -/
theorem RightComodule.cobarCodegeneracy_comp_cobarCoface_one_degOne (m : M) (c : C) (n : N) :
    cobarCodegeneracy R C M N 1 0 (P.cobarCoface Q 1 1 (m ⊗ₜ[R] (c ⊗ₜ[R] n))) =
      m ⊗ₜ[R] (c ⊗ₜ[R] n) := by
  change m ⊗ₜ[R] (TensorProduct.lid R (C ⊗[R] N) ((counit (R := R) (A := C)).rTensor (C ⊗[R] N)
    (TensorProduct.assoc R C C N ((comul (R := R) (A := C)).rTensor N (c ⊗ₜ[R] n))))) =
      m ⊗ₜ[R] (c ⊗ₜ[R] n)
  have key (u : C ⊗[R] C) : TensorProduct.lid R (C ⊗[R] N) ((counit (R := R) (A := C)).rTensor
      (C ⊗[R] N) (TensorProduct.assoc R C C N (u ⊗ₜ[R] n))) =
      TensorProduct.lid R C ((counit (R := R) (A := C)).rTensor C u) ⊗ₜ[R] n := by
    induction u using TensorProduct.induction_on <;> simp_all [add_tmul, smul_tmul']
  rw [LinearMap.rTensor_tmul, key, Coalgebra.rTensor_counit_comul]
  simp

/-- `H^0` of the cobar complex is the cotensor product: `ker δ^0 = M □_Γ N`.
Catalogue: ht-con-cobar-complex. -/
theorem RightComodule.ker_cobarDifferential_zero :
    LinearMap.ker (P.cobarDifferential Q 0) = P.cotensor Q := by
  have h : P.cobarDifferential Q 0 = P.cobarCoface Q 0 0 - P.cobarCoface Q 0 1 := by
    simp [RightComodule.cobarDifferential, Fin.sum_univ_two, sub_eq_add_neg]
  rw [h]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  exact Iff.rfl

/-- `Z^0` of the cochain complex `cobarComplex` is the cotensor product: `ker d^0 = M □_Γ N`.
Catalogue: ht-con-cobar-complex. -/
theorem RightComodule.ker_cobarComplex_d_zero :
    LinearMap.ker ((P.cobarComplex Q).d 0 1).hom = P.cotensor Q := by
  rw [← P.ker_cobarDifferential_zero Q]
  exact congrArg (fun f ↦ LinearMap.ker (ModuleCat.Hom.hom f))
    (CochainComplex.of_d (fun p ↦ cobarObj R C M N p)
      (fun p ↦ ModuleCat.ofHom (P.cobarDifferential Q p)) 0)

variable (R C N) in
/-- Cosimplicial identity on `Γ^{⊗p} ⊗ N`: `s_j s_i = s_i s_{j+1}` for `i ≤ j ≤ p`.
Catalogue: ht-con-cobar-construction. -/
theorem Coalgebra.cobarTensorCodegeneracy_comp_cobarTensorCodegeneracy :
    ∀ (p i j : ℕ), i ≤ j → j ≤ p →
    cobarTensorCodegeneracy R C N p j ∘ₗ cobarTensorCodegeneracy R C N (p + 1) i =
      cobarTensorCodegeneracy R C N p i ∘ₗ cobarTensorCodegeneracy R C N (p + 1) (j + 1)
  | p, 0, j, _, _ => by
      have hs0 (k : ℕ) : cobarTensorCodegeneracy R C N k 0 =
          (_root_.TensorProduct.lid R (cobarTensor R C N k)).toLinearMap ∘ₗ
            (counit (R := R) (A := C)).rTensor (cobarTensor R C N k) := by
        cases k <;> rfl
      have hcn {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
          (f : X →ₗ[R] Y) :
          ((_root_.TensorProduct.lid R Y).toLinearMap ∘ₗ (counit (R := R) (A := C)).rTensor Y) ∘ₗ
            f.lTensor C = f ∘ₗ ((_root_.TensorProduct.lid R X).toLinearMap ∘ₗ
              (counit (R := R) (A := C)).rTensor X) :=
        TensorProduct.ext' fun c x ↦ by simp
      rw [hs0, hs0]
      exact (hcn (cobarTensorCodegeneracy R C N p j)).symm
  | 0, _ + 1, _, h, h' => absurd (h.trans h') (by omega)
  | _ + 1, _ + 1, 0, h, _ => absurd h (by omega)
  | p + 1, i + 1, j + 1, h, h' => by
      change (cobarTensorCodegeneracy R C N p j).lTensor C ∘ₗ
          (cobarTensorCodegeneracy R C N (p + 1) i).lTensor C =
        (cobarTensorCodegeneracy R C N p i).lTensor C ∘ₗ
          (cobarTensorCodegeneracy R C N (p + 1) (j + 1)).lTensor C
      rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
        cobarTensorCodegeneracy_comp_cobarTensorCodegeneracy p i j (by omega) (by omega)]

variable (R C M N) in
/-- The cosimplicial identity `s_j s_i = s_i s_{j+1}` (`i ≤ j`) of the cobar construction.
Catalogue: ht-con-cobar-construction. -/
theorem Coalgebra.cobarCodegeneracy_comp_cobarCodegeneracy (p : ℕ) {i j : Fin (p + 1)}
    (h : i ≤ j) :
    cobarCodegeneracy R C M N p j ∘ₗ cobarCodegeneracy R C M N (p + 1) i.castSucc =
      cobarCodegeneracy R C M N p i ∘ₗ cobarCodegeneracy R C M N (p + 1) j.succ := by
  change (cobarTensorCodegeneracy R C N p j).lTensor M ∘ₗ
      (cobarTensorCodegeneracy R C N (p + 1) i).lTensor M =
    (cobarTensorCodegeneracy R C N p i).lTensor M ∘ₗ
      (cobarTensorCodegeneracy R C N (p + 1) (j + 1)).lTensor M
  rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp,
    cobarTensorCodegeneracy_comp_cobarTensorCodegeneracy R C N p i j h (by omega)]

end Construction

section Trivial

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For the trivial coalgebra `Γ = k` (so `Γ̄ = 0`) the normalized cobar complex vanishes in
degree `1`.
Catalogue: ht-con-cobar-complex. -/
theorem Coalgebra.normalizedCobar_one_of_trivial : normalizedCobar R R M N 1 = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have h0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx 0)
  have key (y : M ⊗[R] (R ⊗[R] N)) : (TensorProduct.mk R R N 1).lTensor M
      (((_root_.TensorProduct.lid R N).toLinearMap ∘ₗ
        (counit (R := R) (A := R)).rTensor N).lTensor M y) =
      y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp_all
    | tmul m z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp_all [tmul_add]
      | tmul r n =>
        have hr : r ⊗ₜ[R] n = (1 : R) ⊗ₜ[R] (r • n) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp [hr]
  have := key x
  rw [show ((_root_.TensorProduct.lid R N).toLinearMap ∘ₗ
    (counit (R := R) (A := R)).rTensor N).lTensor M
    x = 0 from h0, map_zero] at this
  exact this.symm

/-- For the trivial coalgebra `Γ = k` every level of the cobar construction is `k`:
`C^p(k, k, k) ≅ k` for every `p`.
Catalogue: ht-con-cobar-construction. -/
theorem Coalgebra.cobarObj_self_equiv (p : ℕ) : Nonempty (cobarObj R R R R p ≃ₗ[R] R) := by
  have h (q : ℕ) : Nonempty (cobarTensor R R R q ≃ₗ[R] R) := by
    induction q with
    | zero => exact ⟨LinearEquiv.refl R R⟩
    | succ q ih =>
      obtain ⟨e⟩ := ih
      exact ⟨(TensorProduct.congr (LinearEquiv.refl R R) e).trans (_root_.TensorProduct.lid R R)⟩
  obtain ⟨e⟩ := h p
  exact ⟨(TensorProduct.congr (LinearEquiv.refl R R) e).trans (_root_.TensorProduct.lid R R)⟩

/-- For the trivial coalgebra `Γ = k` the normalized cobar complex vanishes in every degree
`p + 1` (`Γ̄ = 0`), so the cosimplicial object contracts onto degree `0`.
Catalogue: ht-con-cobar-construction. -/
theorem Coalgebra.normalizedCobar_succ_of_trivial (p : ℕ) :
    normalizedCobar R R M N (p + 1) = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have h0 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx 0)
  change (cobarTensorCodegeneracy R R N p 0).lTensor M x = 0 at h0
  have hs0 : cobarTensorCodegeneracy R R N p 0 =
      (_root_.TensorProduct.lid R (cobarTensor R R N p)).toLinearMap ∘ₗ
        (counit (R := R) (A := R)).rTensor (cobarTensor R R N p) := by
    cases p <;> rfl
  rw [hs0] at h0
  have key (y : M ⊗[R] (R ⊗[R] cobarTensor R R N p)) :
      (TensorProduct.mk R R (cobarTensor R R N p) 1).lTensor M
        (((_root_.TensorProduct.lid R (cobarTensor R R N p)).toLinearMap ∘ₗ
          (counit (R := R) (A := R)).rTensor (cobarTensor R R N p)).lTensor M y) = y := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp_all
    | tmul m z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp_all [tmul_add]
      | tmul r n =>
        have hr : r ⊗ₜ[R] n = (1 : R) ⊗ₜ[R] (r • n) := by
          rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        simp [hr]
  have := key x
  rw [show ((_root_.TensorProduct.lid R (cobarTensor R R N p)).toLinearMap ∘ₗ
    (counit (R := R) (A := R)).rTensor (cobarTensor R R N p)).lTensor M x = 0 from h0,
    map_zero] at this
  exact this.symm

end Trivial

section AlexanderWhitney

variable {R C C' M N M' N' : Type u} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
  [AddCommGroup C'] [Module R C'] [Coalgebra R C'] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- The external tensor of the regular right comodules `Γ` and `Γ'` is the regular right comodule
of the tensor-product coalgebra: its coaction is Mathlib's `Δ` on `Γ ⊗ Γ'`.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
theorem RightComodule.externalTensor_self_coact :
    ((RightComodule.self R C).externalTensor (RightComodule.self R C')).coact =
      comul (R := R) (A := C ⊗[R] C') :=
  TensorProduct.ext' fun c c' ↦ by
    simp [RightComodule.externalTensor, RightComodule.self, TensorProduct.comul_tmul]; rfl

/-- The external tensor of the regular left comodules `Γ` and `Γ'` is the regular left comodule
of the tensor-product coalgebra: its coaction is Mathlib's `Δ` on `Γ ⊗ Γ'`.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
theorem LeftComodule.externalTensor_self_coact :
    ((LeftComodule.self R C).externalTensor (LeftComodule.self R C')).coact =
      comul (R := R) (A := C ⊗[R] C') :=
  TensorProduct.ext' fun c c' ↦ by
    simp [LeftComodule.externalTensor, LeftComodule.self, TensorProduct.comul_tmul]; rfl

/-- In bidegree `(0, 0)` the Alexander–Whitney pairing is the shuffle
`(m ⊗ n) ⊗ (m' ⊗ n') ↦ (m ⊗ m') ⊗ (n ⊗ n')`.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
theorem LeftComodule.alexanderWhitney_zero_zero (Q : LeftComodule R C N)
    (P' : RightComodule R C' M') (m : M) (n : N) (m' : M') (n' : N') :
    Q.alexanderWhitney P' M N' 0 0 ((m ⊗ₜ[R] n) ⊗ₜ[R] (m' ⊗ₜ[R] n')) =
      (m ⊗ₜ[R] m') ⊗ₜ[R] (n ⊗ₜ[R] n') := by
  rfl

/-- In bidegree `(1, 0)`, with `k`-coefficients and a non-trivial coaction on `M'`, the pairing
applies the front coface of `M'`: `[γ]n ⊗ m' ↦ m'₀ [γ ⊗ m'₁] (n ⊗ 1)`.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
theorem LeftComodule.alexanderWhitney_one_zero (Q : LeftComodule R C N)
    (P' : RightComodule R C' M') (γ : C) (n : N) (m' : M') :
    Q.alexanderWhitney P' R R 1 0 (((1 : R) ⊗ₜ[R] (γ ⊗ₜ[R] n)) ⊗ₜ[R] (m' ⊗ₜ[R] (1 : R))) =
      (TensorProduct.map (TensorProduct.mk R R M' 1)
        ((TensorProduct.mk R (C ⊗[R] C') (N ⊗[R] R)).flip (n ⊗ₜ[R] (1 : R)) ∘ₗ
          (TensorProduct.mk R C C' γ))) (P'.coact m') := by
  have key : ((cobarTensorAdd R (C ⊗[R] C') (N ⊗[R] R) 0 1).toLinearMap ∘ₗ
      cobarTensorMap LinearMap.id (cobarTensorZip R C C' N R 0) 1 ∘ₗ
        cobarTensorZip R C C' (cobarTensor R C N 0) (cobarTensor R C' R 0) 1).lTensor (R ⊗[R] M') ∘ₗ
      (tensorTensorTensorComm R R (cobarTensor R C (cobarTensor R C N 0) 1) M'
        (cobarTensor R C' (cobarTensor R C' R 0) 1)).toLinearMap ∘ₗ
      TensorProduct.mk R _ _ ((cobarTensorMap LinearMap.id (Q.cobarBack 0) 1).lTensor R
        ((1 : R) ⊗ₜ[R] (γ ⊗ₜ[R] n))) ∘ₗ (TensorProduct.assoc R M' C' R).toLinearMap ∘ₗ
      (TensorProduct.mk R (M' ⊗[R] C') R).flip (1 : R) =
      TensorProduct.map (TensorProduct.mk R R M' 1)
        ((TensorProduct.mk R (C ⊗[R] C') (N ⊗[R] R)).flip (n ⊗ₜ[R] (1 : R)) ∘ₗ
          (TensorProduct.mk R C C' γ)) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearMap.congr_fun key (P'.coact m')

/-- In bidegree `(0, 1)`, with a non-trivial left coaction on `N`, the component of the
Alexander–Whitney chain map applies the back coface of `N`:
`m n ⊗ m'[γ']n' ↦ (m ⊗ m') [n₋₁ ⊗ γ'] (n₀ ⊗ n')`.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
theorem RightComodule.cobarAlexanderWhitney_zero_one (P : RightComodule R C M)
    (Q : LeftComodule R C N) (P' : RightComodule R C' M') (Q' : LeftComodule R C' N') (m : M)
    (n : N) (m' : M') (γ' : C') (n' : N') :
    (P.cobarAlexanderWhitney Q P' Q').1 0 1 ((m ⊗ₜ[R] n) ⊗ₜ[R] (m' ⊗ₜ[R] (γ' ⊗ₜ[R] n'))) =
      ((m ⊗ₜ[R] m') ⊗ₜ[R] (TensorProduct.map ((TensorProduct.mk R C C').flip γ')
        ((TensorProduct.mk R N N').flip n') (Q.coact n) : (C ⊗[R] C') ⊗[R] (N ⊗[R] N')) :
        (M ⊗[R] M') ⊗[R] ((C ⊗[R] C') ⊗[R] (N ⊗[R] N'))) := by
  have key : TensorProduct.mk R (M ⊗[R] M') _ (m ⊗ₜ[R] m') ∘ₗ
      cobarTensorZip R C C' N N' 1 ∘ₗ
        (TensorProduct.mk R (C ⊗[R] N) (C' ⊗[R] N')).flip (γ' ⊗ₜ[R] n') =
      TensorProduct.mk R (M ⊗[R] M') ((C ⊗[R] C') ⊗[R] (N ⊗[R] N')) (m ⊗ₜ[R] m') ∘ₗ
        TensorProduct.map ((TensorProduct.mk R C C').flip γ') ((TensorProduct.mk R N N').flip n') :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearMap.congr_fun key (Q.coact n)

end AlexanderWhitney

section Product

variable {R C : Type u} [CommRing R] [Ring C] [Bialgebra R C]

/-- With `N = k`, the product on the cobar complex is juxtaposition,
`[γ] ⊗ [γ'] ↦ [γ|γ']`.
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
theorem LeftComodule.cobarProduct_trivial_one_one (γ γ' : C) :
    (LeftComodule.trivial R (1 : GroupLike R C)).cobarProduct (TensorProduct.lid R R).toLinearMap
      1 1 (((1 : R) ⊗ₜ[R] (γ ⊗ₜ[R] (1 : R))) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (γ' ⊗ₜ[R] (1 : R)))) =
      (1 : R) ⊗ₜ[R] (γ ⊗ₜ[R] (γ' ⊗ₜ[R] (1 : R))) := by
  change (TensorProduct.lid R R ((1 : R) ⊗ₜ[R] (1 : R))) ⊗ₜ[R]
      (LinearMap.mul' R C (γ ⊗ₜ[R] (1 : C)) ⊗ₜ[R] (LinearMap.mul' R C ((1 : C) ⊗ₜ[R] γ') ⊗ₜ[R]
        TensorProduct.lid R R ((1 : R) ⊗ₜ[R] (1 : R)))) = _
  simp

/-- On the bundled internal product chain map: with `N = k` and `μ = 1` (target the
cobar complex of the diagonal comodule `k ⊗ k`), its component in bidegree `(1, 1)` is
juxtaposition, `[γ] ⊗ [γ'] ↦ [γ|γ']` (coefficient `1 ⊗ 1`).
Catalogue: ht-con-alexander-whitney-diagonal-cup-product-pairing-on-ext-over-a. -/
theorem LeftComodule.cobarInternalProduct_trivial_one_one (γ γ' : C) :
    ((LeftComodule.trivial R (1 : GroupLike R C)).cobarInternalProduct
        ((LeftComodule.trivial R (1 : GroupLike R C)).tensor
          (LeftComodule.trivial R (1 : GroupLike R C))) LinearMap.id
        (by rw [LinearMap.lTensor_id, LinearMap.comp_id, LinearMap.id_comp])).1 1 1
      (((1 : R) ⊗ₜ[R] (γ ⊗ₜ[R] (1 : R))) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (γ' ⊗ₜ[R] (1 : R)))) =
      (1 : R) ⊗ₜ[R] (γ ⊗ₜ[R] (γ' ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)))) := by
  change (TensorProduct.lid R R ((1 : R) ⊗ₜ[R] (1 : R))) ⊗ₜ[R]
      (LinearMap.mul' R C (γ ⊗ₜ[R] (1 : C)) ⊗ₜ[R] (LinearMap.mul' R C ((1 : C) ⊗ₜ[R] γ') ⊗ₜ[R]
        ((1 : R) ⊗ₜ[R] (1 : R)))) = _
  simp

end Product
