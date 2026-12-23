import Canon.Lemmas.Supplements.VerlindeSL.TiltingGeneration
import Canon.Lemmas.VerlindeSL.DiagonalMatrix
import Canon.Lemmas.VerlindeSL.TiltingModules.WeylModuleTwo
import Canon.Published3.QuantumGroup.OqSLWeight
import Canon.VerlindeSL.Category.TiltingComodule
import Canon.Lemmas.Comodule.RestrictExact
import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.VerlindeSL.GenericParameter
import Canon.Lemmas.VerlindeSL.Rigid

/-!
# Tests for the tilting comodules of `O_q(SL_n)`

* Weights: the basis vector `e i` of the vector comodule has weight `ε i`, weights of tensor factors
  add, adding a constant to the entries of a weight does not change it, and the weights are those of
  the quantum group and those of the restriction to the torus.
* Maximal weights: the first basis vector of the vector comodule has one, the second has not.
* The group `SL_1` is trivial: its Weyl modules are the spaces of dimension one.
* Weyl modules: they are those of the quantum group, there is one for each dominant weight, and a
  comodule has a Weyl filtration exactly when its representation of the quantum group has one. The
  vector comodule is a Weyl module, for every `q`. A quotient of `X` that is a Weyl module splits
  off when no weight of `X` is greater than its maximal weight.
* Tilting modules: a comodule is tilting exactly when its representation of the quantum group has a
  Weyl filtration and a dual Weyl filtration. For every `q`, the unit comodule and the vector
  comodule are tilting, and so are tensor products, direct sums and direct summands of tilting
  comodules. When `q ^ 2 = -1`, the Weyl module of `SL_2` of highest weight `2` is not tilting, and
  its dual has no Weyl filtration.
* Generation: when the order of `q ^ 2` is infinite or at least `n`, the tilting comodules are those
  obtained from the vector comodule by tensor products, direct sums and direct summands. When `q` is
  not a root of unity, these are all comodules.
-/

namespace VerlindeSL.TiltingComoduleTest

open scoped TensorProduct

open CategoryTheory Limits MonoidalCategory QuantumGroup

variable {q : ℂˣ} {n : ℕ}

/-! ### Weights -/

theorem hasWeight_vector (i : Fin n) :
    HasWeight (OqSL.vectorComodule q n) (Pi.single i 1) (Pi.single i 1) := fun t ht =>
  funext fun j => by
    rw [DiagonalMatrix.act_vector ht, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_ne j i with rfl | h
    · rw [Finset.prod_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, zpow_zero])
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, Pi.single_eq_same, zpow_one]
    · rw [Pi.single_eq_of_ne h, mul_zero, mul_zero]

theorem hasWeight_tmul {X Y : FDComod ℂ (OqSL ℂ q n).1} {μ ν : Fin n → ℤ} {x : X} {y : Y}
    (hx : HasWeight X μ x) (hy : HasWeight Y ν y) :
    HasWeight (X ⊗ Y) (μ + ν) (x ⊗ₜ[ℂ] y) := fun t ht => by
  refine (LinearMap.congr_fun (FDComod.act_tensor t X Y) (x ⊗ₜ[ℂ] y)).trans ?_
  rw [TensorProduct.map_tmul, hx t ht, hy t ht, TensorProduct.smul_tmul_smul,
    ← Finset.prod_mul_distrib]
  refine congrArg (· • x ⊗ₜ[ℂ] y) (Finset.prod_congr rfl fun i _ => ?_)
  rw [Pi.add_apply, zpow_add₀ (DiagonalMatrix.ne_zero ht i)]

theorem hasWeight_add_const (X : FDComod ℂ (OqSL ℂ q n).1) (μ : Fin n → ℤ) (c : ℤ) (v : X) :
    HasWeight X (fun i => μ i + c) v ↔ HasWeight X μ v := by
  refine forall₂_congr fun t ht => ?_
  rw [Finset.prod_congr rfl fun i _ => zpow_add₀ (DiagonalMatrix.ne_zero ht i) (μ i) c,
    Finset.prod_mul_distrib, Finset.prod_zpow, DiagonalMatrix.prod_eq_one ht, one_zpow, mul_one]

theorem hasWeight_iff_quantumGroup (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) (μ : Fin (n + 1) → ℤ)
    (v : X) : HasWeight X μ v ↔ v ∈ RestrictedUq.weightSpace (C := CartanDatum.typeA n)
      ((toRep q n).obj X).ρ (CartanDatum.typeAWeight n μ) :=
  forall_act_eq_iff X μ v

/-- The weights are those of the restriction to the torus of the diagonal matrices. -/
theorem hasWeight_iff_mem_weightSpace (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) (μ : Fin (n + 1) → ℤ)
    (v : X) : HasWeight X μ v ↔
      v ∈ Published3.OqSL.weightSpace X (∑ i, μ i • Published3.OqSL.entryWeight (n + 1) i) := by
  have he (i : Fin (n + 1)) : Published3.OqSL.entryWeight (n + 1) i =
      CartanDatum.typeAWeight n (Pi.single i 1) := by
    funext j
    rw [CartanDatum.typeAWeight_apply]
    simp [Published3.OqSL.entryWeight, Pi.single_apply, Fin.ext_iff]
  have hμ : ∑ i, μ i • Published3.OqSL.entryWeight (n + 1) i = CartanDatum.typeAWeight n μ := by
    simp only [he, ← map_zsmul, ← map_sum]
    exact congrArg _ (pi_eq_sum_univ' μ).symm
  have hτ (i j : Fin (n + 1)) : Published3.OqSL.torusRestriction q (n + 1) (OqSL.x i j) =
      if i = j then .single (CartanDatum.typeAWeight n (Pi.single i 1)) 1 else 0 := by
    rw [← he]
    exact OqSL.lift_x _ _ i j
  have hm : v ∈ Published3.OqSL.weightSpace X (CartanDatum.typeAWeight n μ) ↔
      (Published3.OqSL.torusRestriction q (n + 1)).toCoalgHom.toLinearMap.lTensor X (X.coact v) =
        v ⊗ₜ .single (CartanDatum.typeAWeight n μ) 1 := by
    refine FDComod.mem_weightSpace.trans (Eq.congr_left ?_)
    exact LinearMap.congr_fun (LinearMap.lTensor_id (Published3.OqSL.restrictTorus X) _)
      ((Published3.OqSL.restrictTorus X).coact v)
  rw [hμ, hm]
  refine ⟨fun h => ?_, fun h t ht => act_eq_of_coact hτ ht h⟩
  exact coact_eq_of_separated _ (T := RestrictedUq.cartanOperator ((toRep q n).obj X).ρ)
    (fun _ _ => RestrictedUq.cartanCharacter_separated _ _)
    (fun χ w hw => (RestrictedUq.mem_weightSpace_iff_cartanOperator _ _ _).1
      (mem_weightSpace_of_coact hτ hw))
    ((RestrictedUq.mem_weightSpace_iff_cartanOperator _ _ _).1 ((forall_act_eq_iff X μ v).1 h))

/-! ### Maximal weights -/

/-- A sum of simple roots has total zero, and none of its partial sums is negative. -/
theorem sum_nonneg_of_mem_closure {α : Fin n → ℤ}
    (h : α ∈ AddSubmonoid.closure {α | ∃ i j, i ⋖ j ∧ α = Pi.single i 1 - Pi.single j 1}) :
    ∑ i, α i = 0 ∧ ∀ k, 0 ≤ ∑ i ∈ Finset.Iic k, α i := by
  induction h using AddSubmonoid.closure_induction with
  | mem α h =>
    obtain ⟨i, j, hij, rfl⟩ := h
    refine ⟨by simp [Finset.sum_sub_distrib], fun k => ?_⟩
    have h : j ≤ k → i ≤ k := hij.le.trans
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_Iic]
    split_ifs <;> omega
  | zero => simp
  | add α β _ _ hα hβ =>
    exact ⟨by simp [Finset.sum_add_distrib, hα.1, hβ.1], fun k => by
      simpa [Finset.sum_add_distrib] using add_nonneg (hα.2 k) (hβ.2 k)⟩

theorem two_zpow_injective : Function.Injective fun m : ℤ => (2 : ℂ) ^ m := fun a b h => by
  have h1 := congrArg norm h
  simp only [norm_zpow, Complex.norm_ofNat] at h1
  exact zpow_right_injective₀ two_pos (by norm_num) h1

/-- The weight of a vector of the vector comodule whose entry `i` is not zero is `ε i`, up to a
constant. -/
theorem eq_of_hasWeight_vector {μ : Fin n → ℤ} {v : Fin n → ℂ}
    (h : HasWeight (OqSL.vectorComodule q n) μ v) {i : Fin n} (hi : v i ≠ 0) (j k : Fin n) :
    μ j - μ k = (Pi.single i 1 : Fin n → ℤ) j - (Pi.single i 1 : Fin n → ℤ) k := by
  rcases eq_or_ne j k with rfl | hjk
  · simp
  obtain ⟨t, ht, hd⟩ := DiagonalMatrix.exists_entries q hjk
  have h1 := congrFun (h t ht) i
  rw [DiagonalMatrix.act_vector ht, Pi.smul_apply, smul_eq_mul] at h1
  refine two_zpow_injective ?_
  have h2 := mul_right_cancel₀ hi h1
  rw [Finset.prod_eq_mul j k hjk (fun l _ hl => by rw [hd, if_neg hl.1, if_neg hl.2, one_zpow])
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), hd, hd, hd,
    if_pos rfl, if_neg hjk.symm, if_pos rfl, inv_zpow', ← zpow_add₀ two_ne_zero,
    ← sub_eq_add_neg] at h2
  refine h2.symm.trans ?_
  rcases eq_or_ne i j with rfl | hij
  · simp [hjk.symm]
  · rcases eq_or_ne i k with rfl | hik
    · simp [hij, hij.symm]
    · simp [hij, hik, hij.symm, hik.symm]

theorem isMaximalVector_vector [NeZero n] :
    IsMaximalVector (OqSL.vectorComodule q n) (Pi.single 0 1) (Pi.single 0 1) := by
  refine ⟨hasWeight_vector 0, fun ν w hw hw0 hν => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw0
  obtain ⟨hs, hp⟩ := sum_nonneg_of_mem_closure hν
  have h := eq_of_hasWeight_vector hw hi
  -- the total of `ν` is one, so `ν` is `ε i`
  have hν1 : ν = Pi.single i 1 := by
    have h0 : ∑ j, (ν j - ν 0 - ((Pi.single i 1 : Fin n → ℤ) j - (Pi.single i 1 : Fin n → ℤ) 0)) =
      0 := Finset.sum_eq_zero fun j _ => sub_eq_zero.2 (h j 0)
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0 hs
    have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have h1 : ν 0 = (Pi.single i 1 : Fin n → ℤ) 0 := by
      refine mul_left_cancel₀ hn ?_
      linarith
    exact funext fun j => by have := h j 0; omega
  rcases eq_or_ne i 0 with rfl | hi0
  · exact hν1
  · have h2 := hp 0
    have h3 : Finset.Iic (0 : Fin n) = {0} := by
      ext j
      simp
    rw [h3, Finset.sum_singleton, hν1, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hi0.symm] at h2
    omega

theorem not_isMaximalVector_vector (q : ℂˣ) (n : ℕ) :
    ¬ IsMaximalVector (OqSL.vectorComodule q (n + 2)) (Pi.single 1 1) (Pi.single 1 1) := fun h => by
  have h1 := h.2 _ _ (hasWeight_vector 0) (Pi.single_ne_zero_iff.2 one_ne_zero)
    (AddSubmonoid.subset_closure ⟨0, 1, ?_, rfl⟩)
  · simpa using congrFun h1 0
  · exact ⟨Fin.lt_def.2 (by simp), fun c h0 h1 => by
      simp only [Fin.lt_def, Fin.val_zero, Fin.val_one] at h0 h1
      omega⟩

/-! ### The trivial group `SL_1` -/

theorem isMaximalVector_one (X : FDComod ℂ (OqSL ℂ q 1).1) (μ : Fin 1 → ℤ) (v : X) :
    IsMaximalVector X μ v := by
  refine ⟨fun t _ => ?_, fun ν w _ _ h => ?_⟩
  · rw [DiagonalMatrix.act_one]
    simp [DiagonalMatrix.x_one]
  · have h0 : {α : Fin 1 → ℤ | ∃ i j, i ⋖ j ∧ α = Pi.single i 1 - Pi.single j 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun α ⟨i, j, hij, _⟩ => hij.ne (Subsingleton.elim i j)
    rwa [h0, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot, sub_eq_zero] at h

theorem isWeylComodule_one_iff (W : FDComod ℂ (OqSL ℂ q 1).1) :
    IsWeylComodule W ↔ Module.finrank ℂ W = 1 := by
  constructor
  · rintro ⟨μ, v, hv, -, h⟩
    refine finrank_eq_one v hv fun w => ?_
    by_contra hw
    obtain ⟨φ, hφ, h0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (mt Submodule.mem_span_singleton.1 hw) inferInstance
    have hv0 : φ v = 0 := by
      have h1 := Submodule.mem_map_of_mem (f := φ) (Submodule.mem_span_singleton_self v)
      rwa [h0, Submodule.mem_bot] at h1
    obtain ⟨f, hf⟩ := DiagonalMatrix.exists_hom (LinearMap.id + φ.smulRight v)
    have h1 := (h W v (isMaximalVector_one W μ v)).unique (y₁ := f) (y₂ := 𝟙 W)
      (by rw [hf]; simp [hv0]) rfl
    have h2 := LinearMap.congr_fun (hf.symm.trans (congrArg FDComod.Hom.toLinearMap h1)) w
    simp [hφ, hv] at h2
  · intro h
    obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.1 h
    refine ⟨0, v, hv, isMaximalVector_one W 0 v, fun X x _ => ?_⟩
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    obtain ⟨f, hf⟩ := DiagonalMatrix.exists_hom (φ.smulRight x)
    refine ⟨f, by simp [hf, hφ], fun g hg => FDComod.hom_ext (LinearMap.ext fun w => ?_)⟩
    obtain ⟨c, rfl⟩ := h w
    simp [hf, hφ, ← hg]

/-! ### Weyl modules -/

theorem isWeylComodule_iff_quantumGroup (W : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    IsWeylComodule W ↔ ∃ x : Fin n → ℤ, (CartanDatum.typeA n).IsDominant x ∧
      ∃ e : Tilting.WeylModule (CartanDatum.typeA n) ℂ q x ≃ₗ[ℂ] W,
        Hopf.IsRepHom (Tilting.WeylModule.action (CartanDatum.typeA n) ℂ q x)
          ((toRep q n).obj W).ρ e.toLinearMap :=
  isWeylComodule_iff W

theorem exists_isWeylComodule {x : Fin n → ℤ} (hx : (CartanDatum.typeA n).IsDominant x) :
    ∃ W : FDComod ℂ (OqSL ℂ q (n + 1)).1, IsWeylComodule W ∧
      ∃ e : Tilting.WeylModule (CartanDatum.typeA n) ℂ q x ≃ₗ[ℂ] W,
        Hopf.IsRepHom (Tilting.WeylModule.action (CartanDatum.typeA n) ℂ q x)
          ((toRep q n).obj W).ρ e.toLinearMap := by
  obtain ⟨W, e, he⟩ := exists_toRep_weylModule (q := q) hx
  exact ⟨W, (isWeylComodule_iff W).2 ⟨x, hx, e, he⟩, e, he⟩

theorem isWeylComodule_vector (q : ℂˣ) (n : ℕ) :
    IsWeylComodule (OqSL.vectorComodule q (n + 2)) := by
  obtain ⟨hd, e, he⟩ := exists_linearEquiv_weylModule_vector (n := n + 1) (k := ℂ) (by omega) q
  exact (isWeylComodule_iff _).2 ⟨_, hd,
    e.trans (Hopf.FDRep.linearEquivOfIso (toRepVector q (n + 1)).symm),
    (Hopf.FDRep.isRepHom_linearEquivOfIso (toRepVector q (n + 1)).symm).comp he⟩

/-- A quotient of `X` that is a Weyl module splits off when no weight of `X` is greater than its
maximal weight `μ`. This is the condition on `X` in `IsMaximalVector X μ 0`, as the zero vector has
every weight. -/
theorem exists_section_of_isWeylComodule {W : FDComod ℂ (OqSL ℂ q (n + 1)).1}
    (hW : IsWeylComodule W) : ∃ μ : Fin (n + 1) → ℤ, (∃ w : W, w ≠ 0 ∧ IsMaximalVector W μ w) ∧
      ∀ (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) (g : X ⟶ W),
        Function.Surjective (FDComod.Hom.toLinearMap g) → IsMaximalVector X μ 0 →
          ∃ s : W ⟶ X, s ≫ g = 𝟙 W := by
  obtain ⟨μ, w, hw0, hw, h⟩ := hW
  refine ⟨μ, ⟨w, hw0, hw⟩, fun X g hg hX => ?_⟩
  obtain ⟨x, hx⟩ := hg w
  let χ : Fin n → ℤ := ∑ i, μ i • Published3.OqSL.entryWeight (n + 1) i
  -- the projection of a comodule to its vectors of weight `μ`
  let p (Y : FDComod ℂ (OqSL ℂ q (n + 1)).1) : Y →ₗ[ℂ] Y := Published3.OqSL.weightProjection Y χ
  have hp : FDComod.Hom.toLinearMap g (p X x) = w := by
    refine (LinearMap.congr_fun (FDComod.act_comm (FDComod.weightFunctional (BialgHom.id ℂ _) χ)
      (FDComod.restrictHom (Published3.OqSL.torusRestriction q (n + 1)).toCoalgHom g)) x).trans ?_
    refine (congrArg (p W) hx).trans ?_
    exact (FDComod.act_weightFunctional_eq _ (Published3.OqSL.restrictTorus W)
      ((hasWeight_iff_mem_weightSpace W μ w).1 hw.1) χ).trans (if_pos rfl)
  obtain ⟨s, hs, -⟩ := h X (p X x) ⟨(hasWeight_iff_mem_weightSpace X μ _).2
    (FDComod.act_weightFunctional_mem _ (Published3.OqSL.restrictTorus X) _ x), hX.2⟩
  exact ⟨s, (h W w hw).unique ((congrArg _ hs).trans hp) rfl⟩

theorem hasWeylFiltration_iff_quantumGroup (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    HasWeylFiltration X ↔
      letI : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)
        ((toRep q n).obj X).V := Module.compHom _ ((toRep q n).obj X).ρ.toRingHom
      Tilting.HasWeylFiltration (CartanDatum.typeA n) ℂ q ((toRep q n).obj X).V :=
  hasWeylFiltration_iff X

theorem hasWeylFiltration_of_isWeylComodule {W : FDComod ℂ (OqSL ℂ q n).1}
    (hW : IsWeylComodule W) : HasWeylFiltration W :=
  VerlindeSL.hasWeylFiltration_of_isWeylComodule hW

/-! ### Tilting modules -/

theorem isTiltingComodule_iff_quantumGroup (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    IsTiltingComodule X ↔ Tilting.isTilting (CartanDatum.typeA n) q ((toRep q n).obj X) :=
  isTiltingComodule_iff X

theorem isTiltingComodule_unit : IsTiltingComodule (𝟙_ (FDComod ℂ (OqSL ℂ q (n + 1)).1)) :=
  (isTiltingComodule_iff _).2 (isMonoidal_inverseImage_isTilting q n).prop_unit

theorem isTiltingComodule_vector : IsTiltingComodule (OqSL.vectorComodule q (n + 1)) :=
  (isTiltingComodule_iff _).2 (isTilting_toRep_vectorComodule q n)

theorem isTiltingComodule_tensor {X Y : FDComod ℂ (OqSL ℂ q (n + 1)).1} (hX : IsTiltingComodule X)
    (hY : IsTiltingComodule Y) : IsTiltingComodule (X ⊗ Y) :=
  (isTiltingComodule_iff _).2 ((isMonoidal_inverseImage_isTilting q n).prop_tensor _ _
    ((isTiltingComodule_iff X).1 hX) ((isTiltingComodule_iff Y).1 hY))

theorem isTiltingComodule_biproduct {X Y : FDComod ℂ (OqSL ℂ q (n + 1)).1} (b : BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : IsTiltingComodule X) (hY : IsTiltingComodule Y) :
    IsTiltingComodule b.pt :=
  (isTiltingComodule_iff _).2 (inverseImage_isTilting_pt b hb ((isTiltingComodule_iff X).1 hX)
    ((isTiltingComodule_iff Y).1 hY))

theorem isTiltingComodule_retract {X Y : FDComod ℂ (OqSL ℂ q (n + 1)).1} (r : Retract X Y)
    (hY : IsTiltingComodule Y) : IsTiltingComodule X :=
  (isTiltingComodule_iff _).2 ((isStableUnderRetracts_inverseImage_isTilting q n).of_retract r
    ((isTiltingComodule_iff Y).1 hY))

/-- A comodule is tilting exactly when its dual is. -/
theorem isTiltingComodule_iff_dual (X Y : FDComod ℂ (OqSL ℂ q n).1) [ExactPairing X Y] :
    IsTiltingComodule X ↔ IsTiltingComodule Y := by
  simpa only [tilting_iff_isTiltingComodule] using tilting_iff_of_exactPairing X Y

theorem isTiltingComodule_of_not_isOfFinOrder (hq : ¬ IsOfFinOrder q)
    (X : FDComod ℂ (OqSL ℂ q n).1) : IsTiltingComodule X :=
  (tilting_iff_isTiltingComodule q n X).1 (tilting_of_not_isOfFinOrder hq X)

theorem exists_hasWeylFiltration_not_isTiltingComodule (hq : (q : ℂ) ^ 2 = -1) :
    ∃ X : FDComod ℂ (OqSL ℂ q 2).1, HasWeylFiltration X ∧ ¬ IsTiltingComodule X :=
  VerlindeSL.exists_hasWeylFiltration_not_isTiltingComodule hq

/-- When `q ^ 2 = -1`, there is a comodule of `O_q(SL_2)` whose dual has a Weyl filtration and that
is not a tilting module. -/
theorem exists_dual_hasWeylFiltration_not_isTiltingComodule (hq : (q : ℂ) ^ 2 = -1) :
    ∃ X D : FDComod ℂ (OqSL ℂ q 2).1, Nonempty (ExactPairing X D) ∧ HasWeylFiltration D ∧
      ¬ IsTiltingComodule X := by
  obtain ⟨D, hD, h⟩ := exists_hasWeylFiltration_not_isTiltingComodule hq
  obtain ⟨_⟩ := FDComod.nonempty_rigidCategory (OqSL.isCoopAntipode_skewAntipode (q := q) (n := 2))
  exact ⟨ᘁD, D, ⟨inferInstance⟩, hD, mt (isTiltingComodule_iff_dual (ᘁD) D).1 h⟩

theorem exists_not_hasWeylFiltration (hq : (q : ℂ) ^ 2 = -1) :
    ∃ X : FDComod ℂ (OqSL ℂ q 2).1, ¬ HasWeylFiltration X := by
  obtain ⟨X, hX, h⟩ := exists_hasWeylFiltration_not_isTiltingComodule hq
  obtain ⟨D⟩ := FDComod.nonempty_hasRightDual X
  exact ⟨D.rightDual, fun hD => h ⟨hX, _, ⟨D.exact⟩, hD⟩⟩

end VerlindeSL.TiltingComoduleTest

/-! ### Generation -/

namespace Supplements.TiltingComoduleTest

open CategoryTheory Limits QuantumGroup _root_.VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- When the order of `q ^ 2` is infinite or at least `n`, the tilting comodules of `O_q(SL_n)` are
the smallest class of comodules that contains the vector comodule and is closed under tensor
products, direct sums and direct summands. -/
theorem isTiltingComodule_iff_forall (hn : n ≠ 0) (hq : orderOf (q ^ 2) = 0 ∨ n ≤ orderOf (q ^ 2))
    (X : FDComod ℂ (OqSL ℂ q n).1) :
    IsTiltingComodule X ↔ ∀ P : ObjectProperty (FDComod ℂ (OqSL ℂ q n).1), P.IsMonoidal →
      P.IsStableUnderRetracts → (∀ (Y Z : FDComod ℂ (OqSL ℂ q n).1) (b : BinaryBicone Y Z),
        b.IsBilimit → P Y → P Z → P b.pt) → P (OqSL.vectorComodule q n) → P X :=
  Supplements.VerlindeSL.isTiltingComodule_iff_forall hn hq X

/-- When `q` is not a root of unity, every finite-dimensional comodule is tilting. -/
theorem isTiltingComodule_of_not_isOfFinOrder (hq : ¬ IsOfFinOrder q)
    (X : FDComod ℂ (OqSL ℂ q n).1) : IsTiltingComodule X :=
  Supplements.VerlindeSL.isTiltingComodule_of_not_isOfFinOrder hq X

/-- The comodules of `O_q(SL_(n+1))` are a full monoidal subcategory of the finite-dimensional
representations of the quantum group of type `A_n`, and the tilting comodules are those of its
objects that are tilting modules of the quantum group. -/
theorem exists_functor_isTilting_iff (q : ℂˣ) (n : ℕ) :
    ∃ F : FDComod ℂ (OqSL ℂ q (n + 1)).1 ⥤
        Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q),
      F.Full ∧ F.Faithful ∧ Nonempty F.Monoidal ∧
        ∀ X, IsTiltingComodule X ↔ Tilting.isTilting (CartanDatum.typeA n) q (F.obj X) :=
  ⟨toRep q n, inferInstance, inferInstance, ⟨inferInstance⟩, isTiltingComodule_iff⟩

end Supplements.TiltingComoduleTest
