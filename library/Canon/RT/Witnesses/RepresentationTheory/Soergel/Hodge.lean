import Canon.RepresentationTheory.Soergel.Hodge
import Canon.RepresentationTheory.Soergel.Hodge.Sanity
import Mathlib.Algebra.Category.ModuleCat.Simple

open Module TensorProduct CategoryTheory Limits

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Soergel.Hodge

open CoxeterMatrix CoxeterMatrix.Realization CoxeterMatrix.Realization.HodgeSanity.A1

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)

/-- The root `α_s ∈ R`. -/
abbrev αR : R₁ := SymmetricAlgebra.ι ℚ _ (realA1.root 0)

theorem αR_ne_zero : αR ≠ 0 := by
  intro h1
  have h2 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) h1
  simp [realA1] at h2

theorem ι_eq_smul (φ : Dual ℚ ℚ) : SymmetricAlgebra.ι ℚ _ φ = (φ 1 / 2) • αR := by
  rw [αR, ← map_smul]
  congr 1
  refine LinearMap.ext_ring ?_
  simp [realA1]

/-- `α_s` divides `g - s(g)`. -/
theorem αR_dvd (g : R₁) : αR ∣ g - ps g := by
  induction g using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, sub_self]; exact dvd_zero _
  | ι φ =>
    refine ⟨algebraMap ℚ R₁ (φ 1), ?_⟩
    rw [ps_ι, sub_neg_eq_add, ι_eq_smul, ← two_smul ℚ, smul_smul, Algebra.smul_def, mul_comm]
    congr 2
    ring
  | mul a b ha hb =>
    have : a * b - ps (a * b) = (a - ps a) * b + ps a * (b - ps b) := by rw [map_mul]; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  | add a b ha hb =>
    have : a + b - ps (a + b) = (a - ps a) + (b - ps b) := by rw [map_add]; ring
    rw [this]
    exact dvd_add ha hb

/-- The Demazure operator `∂_s(g) = (g - s(g)) / α_s`. -/
def demFun (g : R₁) : R₁ := Classical.choose (αR_dvd g)

theorem αR_mul_demFun (g : R₁) : αR * demFun g = g - ps g :=
  (Classical.choose_spec (αR_dvd g)).symm

theorem demFun_eq {g q : R₁} (h : αR * q = g - ps g) : demFun g = q :=
  mul_left_cancel₀ αR_ne_zero ((αR_mul_demFun g).trans h.symm)

/-- The Demazure operator as a `ℚ`-linear map. -/
def dem : R₁ →ₗ[ℚ] R₁ where
  toFun := demFun
  map_add' a b := demFun_eq (by rw [mul_add, αR_mul_demFun, αR_mul_demFun, map_add]; ring)
  map_smul' c a := demFun_eq (by
    rw [RingHom.id_apply, mul_smul_comm, αR_mul_demFun, map_smul, smul_sub])

theorem αR_mul_dem (g : R₁) : αR * dem g = g - ps g := αR_mul_demFun g

/-- `∂_s` is `R^s`-linear. -/
theorem dem_mul_of_inv (g f : R₁) (hf : ps f = f) : dem (g * f) = dem g * f :=
  demFun_eq (by rw [← mul_assoc, αR_mul_dem, map_mul, hf]; ring)

/-- The expression `ss`. -/
abbrev wss : List (Fin 1) := [0, 0]

/-- The ideal of `B_sB_s` in `R^{⊗ 3}`. -/
abbrev I₂ : Ideal (Tn 3) := realA1.bottSamelsonIdeal cs₁ wss

theorem gen_mem₂ (i : Fin 2) (f : R₁) (hf : ps f = f) :
    sAH 3 i.castSucc f - sAH 3 i.succ f ∈ I₂ :=
  Ideal.subset_span ⟨i, f, (AlgHom.mem_equalizer _ _ _).mpr hf, rfl⟩

theorem sAH_mul_tprod (n : ℕ) (i : Fin n) (f : R₁) (b : Fin n → R₁) :
    PiTensorProduct.tprod ℚ b * sAH n i f =
      PiTensorProduct.tprod ℚ (Function.update b i (b i * f)) := by
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- The factors of `f ⊗ g ⊗ h ↦ f ∂_s(g) ⊗ h`. -/
def mergeFactors : Fin 3 → R₁ →ₗ[ℚ] Tn 2 :=
  ![(sAH 2 0).toLinearMap, (sAH 2 0).toLinearMap ∘ₗ dem, (sAH 2 1).toLinearMap]

/-- `f ⊗ g ⊗ h ↦ f ∂_s(g) ⊗ h` on `R^{⊗ 3}`. -/
def mergeT : Tn 3 →ₗ[ℚ] Tn 2 :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 3) (Tn 2)).compLinearMap mergeFactors)

theorem mergeT_tprod (b : Fin 3 → R₁) : mergeT (PiTensorProduct.tprod ℚ b) =
    sAH 2 0 (b 0) * sAH 2 0 (dem (b 1)) * sAH 2 1 (b 2) := by
  rw [mergeT, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_three]
  rfl

theorem mergeT_mul_mem (x : Tn 3) (hx : x ∈ I₂) (t : Tn 3) :
    Ideal.Quotient.mk I₁ (mergeT (t * x)) = 0 := by
  induction hx using Submodule.span_induction generalizing t with
  | mem x hx =>
    obtain ⟨i, f, hf, rfl⟩ := hx
    have hf' : ps f = f := ps_eq_of_mem hf
    suffices H : (Ideal.Quotient.mkₐ ℚ I₁).toLinearMap ∘ₗ mergeT ∘ₗ
        LinearMap.mulRight ℚ (sAH 3 i.castSucc f - sAH 3 i.succ f) = 0 from
      LinearMap.congr_fun H t
    refine PiTensorProduct.ext (MultilinearMap.ext fun b ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.mulRight_apply, LinearMap.zero_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_sub, map_sub]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.succ_zero_eq_one]
      rw [sAH_mul_tprod, sAH_mul_tprod, mergeT_tprod, mergeT_tprod]
      simp only [Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
      rw [dem_mul_of_inv _ _ hf', map_mul, map_mul]
      convert I₁.zero_mem using 1
      ring
    · simp only [Fin.mk_one, Fin.castSucc_one, Fin.succ_one_eq_two]
      rw [sAH_mul_tprod, sAH_mul_tprod, mergeT_tprod, mergeT_tprod]
      simp only [Function.update_self,
        Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
        Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
      rw [dem_mul_of_inv _ _ hf', map_mul, map_mul]
      convert I₁.mul_mem_left (sAH 2 0 (b 0) * sAH 2 0 (dem (b 1)) * sAH 2 1 (b 2))
        (gen_mem₁ f hf') using 1
      ring
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, ← mul_assoc]; exact hx _

theorem mergeT_act (f g : R₁) (a : Tn 3) :
    mergeT (sAH 3 0 f * sAH 3 2 g * a) = sAH 2 0 f * sAH 2 1 g * mergeT a := by
  suffices H : mergeT ∘ₗ LinearMap.mulLeft ℚ (sAH 3 0 f * sAH 3 2 g) =
      LinearMap.mulLeft ℚ (sAH 2 0 f * sAH 2 1 g) ∘ₗ mergeT from LinearMap.congr_fun H a
  refine PiTensorProduct.ext (MultilinearMap.ext fun b ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.mulLeft_apply]
  rw [mul_comm, ← mul_assoc, sAH_mul_tprod, sAH_mul_tprod, mergeT_tprod, mergeT_tprod]
  simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide),
    Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide), map_mul]
  ring

/-- `B_sB_s → B_s` on the quotients, additively. -/
def mergeQ : realA1.BottSamelson cs₁ wss →+ realA1.BottSamelson cs₁ ws :=
  QuotientAddGroup.lift I₂.toAddSubgroup
    ((Ideal.Quotient.mk I₁).toAddMonoidHom.comp mergeT.toAddMonoidHom)
    (fun x hx ↦ AddMonoidHom.mem_ker.mpr (by
      have h := mergeT_mul_mem x hx 1
      rw [one_mul] at h
      exact h))

theorem mergeQ_mk (a : Tn 3) : mergeQ (Ideal.Quotient.mk I₂ a) = Ideal.Quotient.mk I₁ (mergeT a) :=
  rfl

/-- The merging trivalent vertex `B_sB_s → B_s`, `f ⊗ g ⊗ h ↦ f ∂_s(g) ⊗ h`. -/
def mergeA1 : realA1.BottSamelson cs₁ wss →ₗ[R₁ ⊗[ℚ] R₁] realA1.BottSamelson cs₁ ws where
  toFun := mergeQ
  map_add' := mergeQ.map_add
  map_smul' r y := by
    induction r using TensorProduct.induction_on with
    | zero =>
      rw [RingHom.id_apply]
      exact (congrArg mergeQ (zero_smul (R₁ ⊗[ℚ] R₁) y)).trans
        (mergeQ.map_zero.trans (zero_smul (R₁ ⊗[ℚ] R₁) (mergeQ y)).symm)
    | tmul f g =>
      rw [RingHom.id_apply, HodgeSanity.tmul_smul, HodgeSanity.tmul_smul]
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h := congrArg (Ideal.Quotient.mk I₁) (mergeT_act f g a)
      simp only [map_mul] at h
      exact h
    | add r r' hr hr' =>
      rw [RingHom.id_apply] at hr hr' ⊢
      rw [add_smul, add_smul, mergeQ.map_add, hr, hr']

/-- `f ⊗ h ↦ f ⊗ 1 ⊗ h` on `R^{⊗ 2}`. -/
def splitT : Tn 2 →ₐ[ℚ] Tn 3 := evalT 2 ![sAH 3 0, sAH 3 2]

theorem I₁_le_comap : I₁ ≤ I₂.comap splitT := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, f, hf, rfl⟩
  have hf' : ps f = f := ps_eq_of_mem hf
  fin_cases i
  show splitT (sAH 2 0 f - sAH 2 1 f) ∈ I₂
  rw [map_sub, splitT, evalT_single, evalT_single]
  have h := I₂.add_mem (gen_mem₂ 0 f hf') (gen_mem₂ 1 f hf')
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one,
    Fin.succ_one_eq_two, sub_add_sub_cancel] at h
  exact h

/-- `B_s → B_sB_s`, `f ⊗ h ↦ f ⊗ 1 ⊗ h`, a ring map. -/
def splitR : realA1.BottSamelson cs₁ ws →+* realA1.BottSamelson cs₁ wss :=
  Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₂).comp splitT.toRingHom)
    (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (I₁_le_comap ha))

theorem splitR_single (i : Fin 2) (f : R₁) :
    splitR (realA1.bottSamelsonSingle cs₁ ws i f) =
      realA1.bottSamelsonSingle cs₁ wss (![0, 2] i) f := by
  show Ideal.Quotient.mk I₂ (splitT (sAH 2 i f)) = _
  rw [splitT, evalT_single]
  fin_cases i <;> rfl

/-- The splitting trivalent vertex `B_s → B_sB_s`, `f ⊗ h ↦ f ⊗ 1 ⊗ h`. -/
def splitA1 : realA1.BottSamelson cs₁ ws →ₗ[R₁ ⊗[ℚ] R₁] realA1.BottSamelson cs₁ wss where
  toFun := splitR
  map_add' := splitR.map_add
  map_smul' r y := by
    induction r using TensorProduct.induction_on with
    | zero =>
      rw [RingHom.id_apply]
      exact (congrArg splitR (zero_smul (R₁ ⊗[ℚ] R₁) y)).trans
        (splitR.map_zero.trans (zero_smul (R₁ ⊗[ℚ] R₁) (splitR y)).symm)
    | tmul f g =>
      rw [RingHom.id_apply, HodgeSanity.tmul_smul, HodgeSanity.tmul_smul, map_mul, map_mul]
      congr 2
      · exact splitR_single 0 f
      · exact splitR_single 1 g
    | add r r' hr hr' =>
      rw [RingHom.id_apply] at hr hr' ⊢
      rw [add_smul, add_smul, splitR.map_add, hr, hr']

/-- The trivalent vertices of `B_s` for `A₁` over `ℚ` (`𝔥 = ℚ`, `α_s = 2 · id`): the merge
`B_sB_s → B_s`, `f ⊗ g ⊗ h ↦ f ∂_s(g) ⊗ h` with the Demazure operator `∂_s(g) = (g - s(g))/α_s`,
and the split `B_s → B_sB_s`, `f ⊗ h ↦ f ⊗ 1 ⊗ h` (Elias–Williamson, *Soergel calculus*, §1.4).
-/
def trivalentVerticesA1 : realA1.TrivalentVertices cs₁ 0 where
  merge := mergeA1
  split := splitA1
  split_one := map_one splitR
  merge_single f g hfg := by
    show mergeQ (Ideal.Quotient.mk I₂ (sAH 3 1 f)) = Ideal.Quotient.mk I₁ (sAH 2 0 g)
    have hd : dem f = g := mul_left_cancel₀ αR_ne_zero ((αR_mul_dem f).trans hfg.symm)
    rw [mergeQ_mk, PiTensorProduct.singleAlgHom_apply, mergeT_tprod]
    simp [hd]
    rfl

/-- Graded `ℚ`-vector spaces, as cochain complexes of `ℚ`-modules, with the shift
`(X⟦n⟧)ᵢ = X_{i+n}` (`B(1)ᵢ = Bᵢ₊₁`). -/
abbrev CQ : Type 1 := CochainComplex (ModuleCat.{0} ℚ) ℤ

instance instHasFiniteBiproductsCQ : HasFiniteBiproducts CQ :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- `ℚ` in degree `0`. -/
abbrev qPt : CQ :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- Perverse objects: those concentrated in degree `0` (for `R = ℚ`, `B̄ = B`). -/
def IsPure : ObjectProperty CQ := fun K ↦ ∀ n, n ≠ 0 → IsZero (K.X n)

theorem qPt_isPure : IsPure qPt := fun _ hn ↦
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hn

theorem isZero_of_X (K : CQ) (h : ∀ n, IsZero (K.X n)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  exact HomologicalComplex.hom_ext _ _ fun n ↦ (h n).eq_of_src _ _

theorem isZero_X_of_biprod {K L : CQ} (n : ℤ) (h : IsZero ((K ⊞ L).X n)) :
    IsZero (K.X n) ∧ IsZero (L.X n) := by
  constructor
  · rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (K.X n) = (biprod.inl (X := K) (Y := L) ≫ biprod.fst).f n := by
      rw [biprod.inl_fst, HomologicalComplex.id_f]
    rw [this, HomologicalComplex.comp_f, h.eq_zero_of_tgt ((biprod.inl : K ⟶ K ⊞ L).f n),
      zero_comp]
  · rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (L.X n) = (biprod.inr (X := K) (Y := L) ≫ biprod.snd).f n := by
      rw [biprod.inr_snd, HomologicalComplex.id_f]
    rw [this, HomologicalComplex.comp_f, h.eq_zero_of_tgt ((biprod.inr : L ⟶ K ⊞ L).f n),
      zero_comp]

/-- `ℚ` in degree `0` is indecomposable. -/
theorem indecomposable_qPt : Indecomposable qPt := by
  have hQ : Indecomposable (ModuleCat.of ℚ ℚ) := indecomposable_of_simple _
  have eQ : ModuleCat.of ℚ ℚ ≅ qPt.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).symm
  refine ⟨fun h ↦ ?_, fun Y Z e ↦ ?_⟩
  · have h0 : IsZero (qPt.X 0) := by
      rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.id_f, h.eq_of_src (𝟙 qPt) 0,
        HomologicalComplex.zero_f]
    exact hQ.1 (h0.of_iso eQ)
  have eX : ∀ n, qPt.X n ≅ (Y ⊞ Z).X n := fun n ↦ (HomologicalComplex.eval _ _ n).mapIso e
  have hn : ∀ n, n ≠ 0 → IsZero (Y.X n) ∧ IsZero (Z.X n) := fun n hn ↦
    isZero_X_of_biprod n ((qPt_isPure n hn).of_iso (eX n).symm)
  have eB : (Y ⊞ Z).X 0 ≅ Y.X 0 ⊞ Z.X 0 := (HomologicalComplex.eval _ _ 0).mapBiprod Y Z
  have e0 : ModuleCat.of ℚ ℚ ≅ Y.X 0 ⊞ Z.X 0 := eQ ≪≫ eX 0 ≪≫ eB
  rcases hQ.2 _ _ e0 with h0 | h0
  · left
    exact isZero_of_X Y fun n ↦ if h : n = 0 then h ▸ h0 else (hn n h).1
  · right
    exact isZero_of_X Z fun n ↦ if h : n = 0 then h ▸ h0 else (hn n h).2

/-- The shifts `1, -1`. -/
def qShifts : Fin 2 → ℤ := ![1, -1]

/-- `X = ℚ⟦1⟧ ⊕ ℚ⟦-1⟧`. -/
def Xq : CQ := ⨁ fun a : Fin 2 ↦ qPt⟦qShifts a⟧

/-- The decomposition (6.2) `X ≅ ℚ(1) ⊕ ℚ(-1)` of the graded `ℚ`-vector space `X = ℚ⟦1⟧ ⊕ ℚ⟦-1⟧`
into the indecomposable perverse object `ℚ` (degree `0`) shifted by `1` and `-1`: Soergel bimodules
for the trivial Coxeter system with `𝔥 = 0` (`R = ℚ`, `B_e = ℚ`) (Elias–Williamson, *The Hodge
theory of Soergel bimodules*, §6.2). -/
def perverseDecompositionQ : PerverseDecomposition IsPure Xq where
  ι := Fin 2
  obj _ := qPt
  shift := qShifts
  indecomposable _ := indecomposable_qPt
  perverse _ := qPt_isPure
  iso := Iso.refl _

end RT.Witnesses.RepresentationTheory.Soergel.Hodge
