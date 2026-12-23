import Canon.Topology.Knot.BottomTangle.Hopf.Sanity
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi


open TensorProduct CompletedTensorProduct

noncomputable section

namespace ZModTwoRibbon

local notation "𝔥ℚ" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

abbrev H2 : Type := ZMod 2 → PowerSeries ℚ

theorem extend_of {M N : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M] [AddCommGroup N]
    [Module (PowerSeries ℚ) N] (f : M →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ N) (x : M) :
    extend f (AdicCompletion.of 𝔥ℚ M x) = f x := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  exact AdicCompletion.ofLinearEquiv_symm_of _ (f x)

theorem tensor_of {M N : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M] [AddCommGroup N]
    [Module (PowerSeries ℚ) N] (x : M) (y : N) :
    tensor (k := ℚ) M N (AdicCompletion.of 𝔥ℚ M x ⊗ₜ AdicCompletion.of 𝔥ℚ N y) =
      AdicCompletion.of 𝔥ℚ _ (x ⊗ₜ y) := by
  simp only [tensor, LinearMap.comp_apply]
  exact extend_of _ _

theorem tensorMap_of {M N P Q : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M]
    [AddCommGroup N] [Module (PowerSeries ℚ) N] [AddCommGroup P] [Module (PowerSeries ℚ) P]
    [AddCommGroup Q] [Module (PowerSeries ℚ) Q]
    (f : M →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ P) (g : N →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ Q)
    (x : M) (y : N) :
    tensorMap f g (AdicCompletion.of 𝔥ℚ _ (x ⊗ₜ y)) = tensor (k := ℚ) P Q (f x ⊗ₜ g y) := by
  simp only [tensorMap]
  rw [extend_of]
  rfl

theorem map_of {M N : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M] [AddCommGroup N]
    [Module (PowerSeries ℚ) N] (f : M →ₗ[PowerSeries ℚ] N) (x : M) :
    CompletedTensorProduct.map (k := ℚ) f (AdicCompletion.of 𝔥ℚ M x) =
      AdicCompletion.of 𝔥ℚ N (f x) := rfl

theorem tensorMap_of_eq {M N M' N' : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M]
    [AddCommGroup N] [Module (PowerSeries ℚ) N] [AddCommGroup M'] [Module (PowerSeries ℚ) M']
    [AddCommGroup N'] [Module (PowerSeries ℚ) N']
    (f : M →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ M') (g : N →ₗ[PowerSeries ℚ] AdicCompletion 𝔥ℚ N')
    (f₀ : M →ₗ[PowerSeries ℚ] M') (g₀ : N →ₗ[PowerSeries ℚ] N')
    (hf : ∀ x, f x = AdicCompletion.of 𝔥ℚ M' (f₀ x))
    (hg : ∀ y, g y = AdicCompletion.of 𝔥ℚ N' (g₀ y)) (z : M ⊗[PowerSeries ℚ] N) :
    tensorMap f g (AdicCompletion.of 𝔥ℚ _ z) =
      AdicCompletion.of 𝔥ℚ _ (TensorProduct.map f₀ g₀ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rw [tensorMap_of, hf, hg, tensor_of, TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem completedMul_of {A : Type} [Ring A] [Algebra (PowerSeries ℚ) A] (x y : A) :
    completedMul (k := ℚ) A (AdicCompletion.of 𝔥ℚ _ x) (AdicCompletion.of 𝔥ℚ _ y) =
      AdicCompletion.of 𝔥ℚ _ (x * y) := by
  simp only [completedMul, TensorProduct.curry_apply, LinearMap.comp_apply, tensor_of, map_of,
    LinearMap.mul'_apply]

def selfEquiv : PowerSeriesModule ℚ ℚ ≃ₗ[PowerSeries ℚ] PowerSeries ℚ :=
  { toFun := fun x => HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm x)
    invFun := fun p => HahnModule.of ℚ (HahnSeries.toPowerSeries.symm p)
    left_inv := fun x => by
      change HahnModule.of ℚ (HahnSeries.toPowerSeries.symm
        (HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm x))) = x
      rw [RingEquiv.symm_apply_apply]
      rfl
    right_inv := fun p => by simp only [Equiv.symm_apply_apply, RingEquiv.apply_symm_apply]
    map_add' := fun x y => map_add HahnSeries.toPowerSeries ((HahnModule.of ℚ).symm x) _
    map_smul' := fun c x => by
      have hc : HahnSeries.toPowerSeries (HahnSeries.ofPowerSeries ℕ ℚ c) = c := by
        ext n
        rw [HahnSeries.coeff_toPowerSeries]
        simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) c n
      change HahnSeries.toPowerSeries
          (HahnSeries.ofPowerSeries ℕ ℚ c * (HahnModule.of ℚ).symm x) = _
      rw [map_mul, hc]
      rfl }

theorem psm_ext {A : Type} [AddCommGroup A] [Module ℚ A] {x y : PowerSeriesModule ℚ A}
    (h : ∀ n, PowerSeriesModule.coeff n x = PowerSeriesModule.coeff n y) : x = y :=
  HahnModule.ext x y (funext h)

theorem coeff_sum {A : Type} [AddCommGroup A] [Module ℚ A] {J : Type} (s : Finset J)
    (f : J → PowerSeriesModule ℚ A) (n : ℕ) :
    PowerSeriesModule.coeff n (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeriesModule.coeff n (f i) :=
  map_sum (AddMonoidHom.mk' (PowerSeriesModule.coeff (k := ℚ) (A := A) n) fun _ _ => rfl) f s

def hmap {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (φ : A →ₗ[ℚ] B) : PowerSeriesModule ℚ A →ₗ[PowerSeries ℚ] PowerSeriesModule ℚ B :=
  { toFun := fun x => HahnModule.of ℚ (((HahnModule.of ℚ).symm x).map φ)
    map_add' := fun x y => psm_ext fun n =>
      map_add φ (((HahnModule.of ℚ).symm x).coeff n) (((HahnModule.of ℚ).symm y).coeff n)
    map_smul' := fun c x => psm_ext fun n => by
      change φ (((HahnModule.of ℚ).symm ((HahnSeries.ofPowerSeries ℕ ℚ c) •
        (show HahnModule ℕ ℚ A from x))).coeff n) =
        ((HahnModule.of ℚ).symm ((HahnSeries.ofPowerSeries ℕ ℚ c) •
          HahnModule.of ℚ (((HahnModule.of ℚ).symm x).map φ))).coeff n
      have hsub : ((HahnModule.of ℚ).symm
          (HahnModule.of ℚ (((HahnModule.of ℚ).symm x).map φ))).support ⊆
          ((HahnModule.of ℚ).symm (show HahnModule ℕ ℚ A from x)).support := fun m hm h =>
        hm (show φ (((HahnModule.of ℚ).symm (show HahnModule ℕ ℚ A from x)).coeff m) = 0 by
          rw [h, map_zero])
      rw [HahnModule.coeff_smul, HahnModule.coeff_smul_right
        ((HahnModule.of ℚ).symm (show HahnModule ℕ ℚ A from x)).isPWO_support hsub, map_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [map_smul]
      rfl }

theorem coeff_hmap {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (φ : A →ₗ[ℚ] B) (x : PowerSeriesModule ℚ A) (n : ℕ) :
    PowerSeriesModule.coeff n (hmap φ x) = φ (PowerSeriesModule.coeff n x) := rfl

theorem coeff_selfEquiv (x : PowerSeriesModule ℚ ℚ) (n : ℕ) :
    PowerSeries.coeff n (selfEquiv x) = PowerSeriesModule.coeff n x :=
  HahnSeries.coeff_toPowerSeries

theorem coeff_selfEquiv_symm (p : PowerSeries ℚ) (n : ℕ) :
    PowerSeriesModule.coeff n (selfEquiv.symm p) = PowerSeries.coeff n p := by
  rw [← coeff_selfEquiv, LinearEquiv.apply_symm_apply]

theorem coeff_const (a : ZMod 2 → ℚ) (n : ℕ) :
    PowerSeriesModule.coeff n (PowerSeriesModule.const (k := ℚ) a) = if n = 0 then a else 0 := by
  simp only [PowerSeriesModule.coeff, PowerSeriesModule.const, Equiv.symm_apply_apply,
    HahnSeries.coeff_single]
  split_ifs <;> rfl

def piEquiv : PowerSeriesModule ℚ (ZMod 2 → ℚ) ≃ₗ[PowerSeries ℚ] H2 :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun g => selfEquiv.toLinearMap ∘ₗ hmap (LinearMap.proj g))
    (∑ g, hmap (LinearMap.single ℚ (fun _ : ZMod 2 => ℚ) g) ∘ₗ selfEquiv.symm.toLinearMap ∘ₗ
      LinearMap.proj g)
    (LinearMap.ext fun y => funext fun g => PowerSeries.ext fun n => by
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearEquiv.coe_coe,
        LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, LinearMap.id_apply,
        coeff_selfEquiv, coeff_hmap, coeff_sum, LinearMap.coe_single,
        coeff_selfEquiv_symm, Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true])
    (LinearMap.ext fun x => psm_ext fun n => by
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearEquiv.coe_coe,
        LinearMap.coe_sum, Finset.sum_apply, LinearMap.proj_apply, LinearMap.id_apply,
        coeff_hmap, coeff_sum, LinearMap.coe_single, LinearEquiv.symm_apply_apply]
      exact Finset.univ_sum_single _)

theorem piEquiv_const (i : ZMod 2) :
    piEquiv (PowerSeriesModule.const (k := ℚ) (Pi.basisFun ℚ (ZMod 2) i)) = Pi.single i 1 :=
  funext fun g => PowerSeries.ext fun n => by
    simp only [piEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coeff_selfEquiv, coeff_hmap, coeff_const, Pi.basisFun_apply,
      LinearMap.proj_apply]
    by_cases hg : g = i
    · subst hg
      simp only [Pi.single_eq_same, PowerSeries.coeff_one,
        apply_ite (fun f : ZMod 2 → ℚ => f g)]
      split_ifs <;> rfl
    · split_ifs <;> simp only [Pi.single_eq_of_ne hg, Pi.zero_apply, map_zero]

theorem basis_single : Module.IsTopologicalBasis (k := ℚ)
    (fun i : ZMod 2 => (Pi.single i 1 : H2)) :=
  ⟨ZMod 2 → ℚ, inferInstance, inferInstance, Pi.basisFun ℚ (ZMod 2), piEquiv, piEquiv_const⟩

theorem mem_pow_smul_top_fun (n : ℕ) (x : H2) :
    x ∈ (𝔥ℚ ^ n • ⊤ : Submodule (PowerSeries ℚ) H2) ↔
      ∀ g, x g ∈ (𝔥ℚ ^ n • ⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)) := by
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨y, rfl⟩ g
    exact ⟨y g, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

theorem isAdicComplete_fun : IsAdicComplete 𝔥ℚ H2 :=
  { haus' := fun x hx => funext fun g => by
      refine IsHausdorff.haus (inferInstance : IsHausdorff 𝔥ℚ (PowerSeries ℚ)) (x g) fun n => ?_
      have := (mem_pow_smul_top_fun n x).1 (SModEq.zero.1 (hx n)) g
      exact SModEq.zero.2 this
    prec' := fun f hf => by
      have key : ∀ g, ∃ L : PowerSeries ℚ, ∀ n, f n g ≡ L [SMOD
          (𝔥ℚ ^ n • ⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ))] := fun g =>
        IsPrecomplete.prec (inferInstance : IsPrecomplete 𝔥ℚ (PowerSeries ℚ)) fun {m n} hmn =>
          SModEq.sub_mem.2 ((mem_pow_smul_top_fun m _).1 (SModEq.sub_mem.1 (hf hmn)) g)
      choose L hL using key
      exact ⟨L, fun n => SModEq.sub_mem.2 ((mem_pow_smul_top_fun n _).2 fun g =>
        SModEq.sub_mem.1 (hL g n))⟩ }

def comul₀ : H2 →ₗ[PowerSeries ℚ] H2 ⊗[PowerSeries ℚ] H2 :=
  ∑ b : ZMod 2, ∑ c : ZMod 2, (LinearMap.proj (b + c)).smulRight (Pi.single b 1 ⊗ₜ Pi.single c 1)

theorem comul₀_apply (x : H2) :
    comul₀ x = ∑ b, ∑ c, x (b + c) • (Pi.single b 1 ⊗ₜ[PowerSeries ℚ] Pi.single c 1) := by
  simp only [comul₀, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

def coord₂ : H2 ⊗[PowerSeries ℚ] H2 ≃ₐ[PowerSeries ℚ] (ZMod 2 → ZMod 2 → PowerSeries ℚ) :=
  Algebra.TensorProduct.piScalarRight (PowerSeries ℚ) (PowerSeries ℚ) H2 (ZMod 2)

theorem coord₂_tmul (x y : H2) (c b : ZMod 2) : coord₂ (x ⊗ₜ y) c b = y c * x b := by
  simp only [coord₂, Algebra.TensorProduct.piScalarRight_tmul_apply, Pi.smul_apply,
    smul_eq_mul]

theorem sum_ite_ite (f : ZMod 2 → ZMod 2 → PowerSeries ℚ) (b c : ZMod 2) :
    (∑ x, ∑ y, if b = x then if c = y then f x y else 0 else 0) = f b c := by
  rw [Fintype.sum_eq_single b fun x hx => Finset.sum_eq_zero fun y _ => if_neg (Ne.symm hx),
    Fintype.sum_eq_single c fun y hy => by rw [if_pos rfl, if_neg (Ne.symm hy)], if_pos rfl,
    if_pos rfl]

theorem sum_ite_ite' (f : ZMod 2 → ZMod 2 → PowerSeries ℚ) (b c : ZMod 2) :
    (∑ x, ∑ y, if c = y then if b = x then f x y else 0 else 0) = f b c := by
  rw [← sum_ite_ite f b c]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : b = x <;> by_cases hy : c = y <;> simp only [hx, hy, if_true, if_false]

theorem coord₂_comul₀ (x : H2) (c b : ZMod 2) : coord₂ (comul₀ x) c b = x (b + c) := by
  simp only [comul₀_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, coord₂_tmul,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact sum_ite_ite (fun y z => x (y + z)) b c

theorem coord₂_comm (z : H2 ⊗[PowerSeries ℚ] H2) (c b : ZMod 2) :
    coord₂ (TensorProduct.comm _ _ _ z) c b = coord₂ z b c := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul x y => rw [TensorProduct.comm_tmul, coord₂_tmul, coord₂_tmul, mul_comm]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

def coord₃ : (H2 ⊗[PowerSeries ℚ] H2) ⊗[PowerSeries ℚ] H2 ≃ₐ[PowerSeries ℚ]
    (ZMod 2 → ZMod 2 → ZMod 2 → PowerSeries ℚ) :=
  (Algebra.TensorProduct.piScalarRight (PowerSeries ℚ) (PowerSeries ℚ) (H2 ⊗[PowerSeries ℚ] H2)
    (ZMod 2)).trans (AlgEquiv.piCongrRight fun _ => coord₂)

theorem coord₃_tmul (w : H2 ⊗[PowerSeries ℚ] H2) (z : H2) (c c' b : ZMod 2) :
    coord₃ (w ⊗ₜ z) c c' b = z c * coord₂ w c' b := by
  simp only [coord₃, AlgEquiv.trans_apply, Algebra.TensorProduct.piScalarRight_tmul,
    AlgEquiv.piCongrRight_apply, map_smul, Pi.smul_apply, smul_eq_mul]

theorem coord₃_comulLeft (z : H2 ⊗[PowerSeries ℚ] H2) (c c' b : ZMod 2) :
    coord₃ (TensorProduct.map comul₀ LinearMap.id z) c c' b = coord₂ z c (b + c') := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul u w => rw [TensorProduct.map_tmul, LinearMap.id_apply, coord₃_tmul, coord₂_comul₀,
      coord₂_tmul]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

theorem coord₃_r13 (z : H2 ⊗[PowerSeries ℚ] H2) (c c' b : ZMod 2) :
    coord₃ (TensorProduct.map ((TensorProduct.mk _ H2 H2).flip 1) LinearMap.id z) c c' b =
      coord₂ z c b := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul u w => rw [TensorProduct.map_tmul, LinearMap.id_apply, coord₃_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply, coord₂_tmul, coord₂_tmul, Pi.one_apply, one_mul]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

theorem coord₃_r23 (z : H2 ⊗[PowerSeries ℚ] H2) (c c' b : ZMod 2) :
    coord₃ (TensorProduct.map (TensorProduct.mk _ H2 H2 1) LinearMap.id z) c c' b =
      coord₂ z c c' := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul u w => rw [TensorProduct.map_tmul, LinearMap.id_apply, coord₃_tmul,
      TensorProduct.mk_apply, coord₂_tmul, coord₂_tmul, Pi.one_apply, mul_one]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

theorem coord₃_r12 (z : H2 ⊗[PowerSeries ℚ] H2) (c c' b : ZMod 2) :
    coord₃ ((TensorProduct.mk _ (H2 ⊗[PowerSeries ℚ] H2) H2).flip 1 z) c c' b =
      coord₂ z c' b := by
  rw [LinearMap.flip_apply, TensorProduct.mk_apply, coord₃_tmul, Pi.one_apply, one_mul]

theorem coord₃_comulRight (z : H2 ⊗[PowerSeries ℚ] H2) (c c' b : ZMod 2) :
    coord₃ ((TensorProduct.assoc _ H2 H2 H2).symm (TensorProduct.map LinearMap.id comul₀ z))
      c c' b = coord₂ z (c' + c) b := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul u w =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, comul₀_apply, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, map_sum, map_smul, TensorProduct.assoc_symm_tmul,
      Finset.sum_apply, Pi.smul_apply, coord₃_tmul, coord₂_tmul, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_zero, ite_mul, one_mul, zero_mul]
    rw [sum_ite_ite (fun p q => w (p + q) * u b) c' c]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

def counit₀ : H2 →ₐ[PowerSeries ℚ] PowerSeries ℚ :=
  Pi.evalAlgHom (PowerSeries ℚ) (fun _ => PowerSeries ℚ) 0

def antipode₀ : H2 →ₗ[PowerSeries ℚ] H2 :=
  LinearMap.funLeft (PowerSeries ℚ) (PowerSeries ℚ) (Neg.neg : ZMod 2 → ZMod 2)

def hopf : TopologicalHopfAlgebra ℚ H2 where
  topologicallyFree := ⟨ZMod 2 → ℚ, inferInstance, inferInstance, ⟨piEquiv⟩⟩
  topologicalRank_le :=
    (csInf_le' (s := {c | ∃ (J : Type) (e : J → H2),
      Module.IsTopologicalBasis (k := ℚ) e ∧ Cardinal.mk J = c})
      ⟨ZMod 2, _, basis_single, rfl⟩).trans Cardinal.mk_le_aleph0
  isAdicComplete := isAdicComplete_fun
  comul := AdicCompletion.of 𝔥ℚ _ ∘ₗ comul₀
  counit := counit₀
  antipode := antipode₀
  coassoc := fun x => by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ comul₀ LinearMap.id (fun _ => rfl)
      (fun _ => rfl), tensorMap_of_eq _ _ LinearMap.id comul₀ (fun _ => rfl)
      (fun _ => rfl), map_of, LinearEquiv.coe_coe]
    congr 1
    apply (TensorProduct.assoc _ H2 H2 H2).symm.injective
    rw [LinearEquiv.symm_apply_apply]
    refine coord₃.injective (funext fun c => funext fun c' => funext fun b => ?_)
    rw [coord₃_comulLeft, coord₃_comulRight, coord₂_comul₀, coord₂_comul₀, add_assoc]
  comul_one := by
    rw [LinearMap.comp_apply]
    congr 1
    refine coord₂.injective (funext fun c => funext fun b => ?_)
    rw [coord₂_comul₀, coord₂_tmul, Pi.one_apply, Pi.one_apply, Pi.one_apply, mul_one]
  comul_mul := fun x y => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, tensor_of,
      map_of, LinearMap.mul'_apply]
    congr 1
    refine coord₂.injective (funext fun c => funext fun b => ?_)
    simp only [coord₂_comul₀, map_mul, Pi.mul_apply]
  counit_left := fun x => by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ counit₀.toLinearMap LinearMap.id
      (fun _ => rfl) (fun _ => rfl), map_of, LinearEquiv.coe_coe]
    congr 1
    funext a
    simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, counit₀, Pi.evalAlgHom_apply, TensorProduct.lid_tmul,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_ite' (fun y z => x (y + z)) 0 a, zero_add]
  counit_right := fun x => by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ LinearMap.id counit₀.toLinearMap
      (fun _ => rfl) (fun _ => rfl), map_of, LinearEquiv.coe_coe]
    congr 1
    funext a
    simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, counit₀, Pi.evalAlgHom_apply, TensorProduct.rid_tmul,
      Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [sum_ite_ite (fun y z => x (y + z)) a 0, add_zero]
  antipode_left := fun x => by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ antipode₀ LinearMap.id (fun _ => rfl)
      (fun _ => rfl), map_of]
    congr 1
    funext a
    simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      antipode₀, LinearMap.funLeft_apply, LinearMap.mul'_apply, counit₀, Pi.evalAlgHom_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [sum_ite_ite' (fun y z => x (y + z)) (-a) a, neg_add_cancel]
  antipode_right := fun x => by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ LinearMap.id antipode₀ (fun _ => rfl)
      (fun _ => rfl), map_of]
    congr 1
    funext a
    simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
      antipode₀, LinearMap.funLeft_apply, LinearMap.mul'_apply, counit₀, Pi.evalAlgHom_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [sum_ite_ite' (fun y z => x (y + z)) a (-a), add_neg_cancel]
  antipode_bijective :=
    ⟨LinearMap.funLeft_injective_of_surjective _ _ _ neg_surjective,
      LinearMap.funLeft_surjective_of_injective _ _ _ neg_injective⟩

theorem hopf_comul (x : H2) : hopf.comul x = AdicCompletion.of 𝔥ℚ _ (comul₀ x) := rfl

def gZ2 : H2 := Pi.single 0 1 - Pi.single 1 1

def rα : Fin 2 → H2 := ![Pi.single 0 1, Pi.single 1 1]

def rβ : Fin 2 → H2 := ![1, gZ2]

def R₀ : H2 ⊗[PowerSeries ℚ] H2 := ∑ j, rα j ⊗ₜ rβ j

def rZ2 : H2 ⊗̂[ℚ] H2 := AdicCompletion.of 𝔥ℚ _ (∑ j, rα j ⊗ₜ rβ j)

theorem one_ne_zero_z2 : (1 : ZMod 2) ≠ 0 := by decide

theorem one_add_one_z2 : (1 + 1 : ZMod 2) = 0 := by decide

theorem z2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem coord₂_R₀ (c b : ZMod 2) :
    coord₂ (∑ j, rα j ⊗ₜ rβ j) c b = if b = 1 ∧ c = 1 then -1 else 1 := by
  simp only [Fin.sum_univ_two, map_add, Pi.add_apply, coord₂_tmul, rα, rβ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases z2_cases c with rfl | rfl <;> rcases z2_cases b with rfl | rfl <;>
    simp [gZ2, one_ne_zero_z2.symm]

theorem coord₂_R₀_add_left (c p q : ZMod 2) :
    coord₂ (∑ j, rα j ⊗ₜ rβ j) c (p + q) =
      coord₂ (∑ j, rα j ⊗ₜ rβ j) c p * coord₂ (∑ j, rα j ⊗ₜ rβ j) c q := by
  simp only [coord₂_R₀]
  rcases z2_cases c with rfl | rfl <;> rcases z2_cases p with rfl | rfl <;>
    rcases z2_cases q with rfl | rfl <;>
    simp [one_ne_zero_z2.symm, one_add_one_z2]

theorem coord₂_R₀_add_right (p q b : ZMod 2) :
    coord₂ (∑ j, rα j ⊗ₜ rβ j) (p + q) b =
      coord₂ (∑ j, rα j ⊗ₜ rβ j) q b * coord₂ (∑ j, rα j ⊗ₜ rβ j) p b := by
  simp only [coord₂_R₀]
  rcases z2_cases b with rfl | rfl <;> rcases z2_cases p with rfl | rfl <;>
    rcases z2_cases q with rfl | rfl <;>
    simp [one_ne_zero_z2.symm, one_add_one_z2]

theorem isUniversalRMatrix_rZ2 : hopf.IsQuasitriangularElement rZ2 where
  isUnit := ⟨rZ2, by
    rw [rZ2, completedMul_of]
    congr 1
    refine coord₂.injective (funext fun c => funext fun b => ?_)
    simp only [map_mul, map_one, Pi.mul_apply, Pi.one_apply, coord₂_R₀]
    split_ifs <;> norm_num, by
    rw [rZ2, completedMul_of]
    congr 1
    refine coord₂.injective (funext fun c => funext fun b => ?_)
    simp only [map_mul, map_one, Pi.mul_apply, Pi.one_apply, coord₂_R₀]
    split_ifs <;> norm_num⟩
  comul_op := fun x => by
    rw [hopf_comul, rZ2, map_of, completedMul_of, completedMul_of]
    congr 1
    refine coord₂.injective (funext fun c => funext fun b => ?_)
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      LinearEquiv.coe_coe, coord₂_comm, coord₂_comul₀, coord₂_comul₀, add_comm, mul_comm]
  comul_left := by
    rw [rZ2, tensorMap_of_eq _ _ comul₀ LinearMap.id (fun _ => rfl) (fun _ => rfl), map_of,
      map_of, completedMul_of]
    congr 1
    refine coord₃.injective (funext fun c => funext fun c' => funext fun b => ?_)
    rw [map_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, coord₃_comulLeft, coord₃_r13,
      coord₃_r23, coord₂_R₀_add_left]
  comul_right := by
    rw [rZ2, tensorMap_of_eq _ _ LinearMap.id comul₀ (fun _ => rfl) (fun _ => rfl), map_of,
      map_of, map_of, completedMul_of]
    congr 1
    refine coord₃.injective (funext fun c => funext fun c' => funext fun b => ?_)
    rw [map_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, LinearEquiv.coe_coe,
      coord₃_comulRight, coord₃_r13, coord₃_r12, coord₂_R₀_add_right]

theorem antipode₀_eq (x : H2) : antipode₀ x = x :=
  funext fun a => by
    rw [antipode₀, LinearMap.funLeft_apply, ZMod.neg_eq_self_mod_two]

theorem drinfeldElement_rZ2 : hopf.drinfeldElement rZ2 = gZ2 := by
  have := isAdicComplete_fun
  simp only [TopologicalHopfAlgebra.drinfeldElement, TopologicalHopfAlgebra.mul, rZ2, map_of,
    LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [tensorMap_of_eq _ _ antipode₀ LinearMap.id (fun _ => rfl) (fun _ => rfl), map_of]
  change (AdicCompletion.ofLinearEquiv 𝔥ℚ H2).symm (AdicCompletion.of 𝔥ℚ H2 _) = gZ2
  rw [AdicCompletion.ofLinearEquiv_symm_of]
  funext a
  rcases z2_cases a with rfl | rfl <;>
    simp [rα, rβ, gZ2, Fin.sum_univ_two, antipode₀_eq, one_ne_zero_z2.symm]

theorem isRibbonElement_one : hopf.IsRibbonElement rZ2 1 where
  central := fun x => by simp
  sq_eq := by
    rw [drinfeldElement_rZ2]
    change (1 : H2) * 1 = gZ2 * antipode₀ gZ2
    funext a
    rcases z2_cases a with rfl | rfl <;>
      simp [gZ2, antipode₀_eq, one_ne_zero_z2.symm]
  antipode_eq := rfl
  counit_eq := map_one counit₀
  comul_eq := by
    rw [rZ2, map_of, completedMul_of, Units.val_one, hopf_comul, completedMul_of]
    congr 1
    refine coord₂.injective (funext fun c => funext fun b => ?_)
    rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      LinearEquiv.coe_coe, coord₂_comm, coord₂_comul₀, coord₂_R₀, coord₂_R₀, coord₂_tmul]
    simp only [Pi.one_apply]
    split_ifs <;> simp_all

theorem constantCoeff_eq_of_eval_one {M : Type} [AddCommGroup M] [Module (PowerSeries ℚ) M]
    (f : M →ₗ[PowerSeries ℚ] PowerSeries ℚ) (x y : M)
    (h : AdicCompletion.eval 𝔥ℚ M 1 (AdicCompletion.of 𝔥ℚ M x) =
      AdicCompletion.eval 𝔥ℚ M 1 (AdicCompletion.of 𝔥ℚ M y)) :
    PowerSeries.constantCoeff (f x) = PowerSeries.constantCoeff (f y) := by
  rw [AdicCompletion.eval_of, AdicCompletion.eval_of, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq] at h
  have hf : f (x - y) ∈ (𝔥ℚ ^ 1 • ⊤ : Submodule (PowerSeries ℚ) (PowerSeries ℚ)) := by
    have := Submodule.mem_map_of_mem (f := f) h
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  simp only [pow_one, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and, map_sub] at hf
  obtain ⟨z, hz⟩ := hf
  have := congrArg PowerSeries.constantCoeff hz
  simp only [smul_eq_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul, map_sub] at this
  exact sub_eq_zero.1 this.symm

def evalPair (p q : ZMod 2) : H2 ⊗[PowerSeries ℚ] H2 →ₗ[PowerSeries ℚ] PowerSeries ℚ :=
  LinearMap.mul' (PowerSeries ℚ) (PowerSeries ℚ) ∘ₗ TensorProduct.map
    (LinearMap.proj (R := PowerSeries ℚ) (φ := fun _ : ZMod 2 => PowerSeries ℚ) p)
    (LinearMap.proj (R := PowerSeries ℚ) (φ := fun _ : ZMod 2 => PowerSeries ℚ) q)

theorem evalPair_tmul (p q : ZMod 2) (x y : H2) : evalPair p q (x ⊗ₜ y) = x p * y q := rfl

theorem rZ2_ne_pure (a b : H2) : AdicCompletion.of 𝔥ℚ _ (a ⊗ₜ[PowerSeries ℚ] b) ≠ rZ2 := by
  intro h
  have h1 := congrArg (AdicCompletion.eval 𝔥ℚ _ 1) h
  have e : ∀ p q : ZMod 2, PowerSeries.constantCoeff (a p) * PowerSeries.constantCoeff (b q) =
      PowerSeries.constantCoeff (evalPair p q (∑ j, rα j ⊗ₜ rβ j)) := fun p q => by
    rw [← map_mul, ← evalPair_tmul]
    exact constantCoeff_eq_of_eval_one (evalPair p q) _ _ h1
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp [evalPair_tmul, Fin.sum_univ_two, rα, rβ, gZ2, one_ne_zero_z2.symm] at e00 e01 e10 e11
  have hring : (PowerSeries.constantCoeff (a 0) * PowerSeries.constantCoeff (b 0)) *
      (PowerSeries.constantCoeff (a 1) * PowerSeries.constantCoeff (b 1)) =
      (PowerSeries.constantCoeff (a 0) * PowerSeries.constantCoeff (b 1)) *
      (PowerSeries.constantCoeff (a 1) * PowerSeries.constantCoeff (b 0)) := by ring
  rw [e00, e01, e10, e11] at hring
  norm_num at hring

open BottomTangleDiagram in
theorem isUniversalInvariant_cPlus_z2 :
    hopf.IsUniversalInvariant rZ2 1 cPlus
      (AdicCompletion.of 𝔥ℚ _ (∑ σ : Fin cPlus.crossings.length → Fin 2,
        PiTensorProduct.tprod (PowerSeries ℚ)
          ![hopf.antipode (rα (σ ⟨0, by decide⟩)) * hopf.antipode (rβ (σ ⟨1, by decide⟩)),
            rα (σ ⟨1, by decide⟩) * rβ (σ ⟨0, by decide⟩)])) :=
  BottomTangleHopfSanity.isUniversalInvariant_cPlus hopf rα rβ 1 isUniversalRMatrix_rZ2
    isRibbonElement_one

theorem isUniversalInvariant_mixedClasp_z2 :
    hopf.IsUniversalInvariant rZ2 1
      ({ rows := [[.localMax, .localMax], [.vertical, .positive, .vertical],
          [.vertical, .negative, .vertical]]
         widths := by decide
         ends := by decide
         covers := by decide } : BottomTangleDiagram 2)
      (AdicCompletion.of 𝔥ℚ _
        (∑ σ : Fin 2 → Fin 2, PiTensorProduct.tprod (PowerSeries ℚ)
          ![hopf.antipode (rα (σ 0)) * hopf.antipode (hopf.antipode (rα (σ 1))),
            rβ (σ 1) * rβ (σ 0)])) :=
  BottomTangleHopfSanity.isUniversalInvariant_mixedClasp_rat hopf rα rβ 1 isUniversalRMatrix_rZ2
    isRibbonElement_one

theorem hopf_antipode (x : H2) : hopf.antipode x = x := antipode₀_eq x

theorem leg_products :
    (Pi.single 0 1 * Pi.single 0 1 : H2) = Pi.single 0 1 ∧
    (Pi.single 0 1 * Pi.single 1 1 : H2) = 0 ∧ (Pi.single 1 1 * Pi.single 0 1 : H2) = 0 ∧
    (Pi.single 1 1 * Pi.single 1 1 : H2) = Pi.single 1 1 ∧ gZ2 * gZ2 = 1 ∧
    Pi.single 0 1 * gZ2 = Pi.single 0 1 ∧ Pi.single 1 1 * gZ2 = -Pi.single 1 1 ∧
    (1 : H2) = Pi.single 0 1 + Pi.single 1 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext a <;> rcases z2_cases a with rfl | rfl <;>
    simp [gZ2, one_ne_zero_z2.symm]

theorem sum_fin_two_fun (F : Fin 2 → Fin 2 → PowerSeries ℚ) :
    ∑ σ : Fin 2 → Fin 2, F (σ 0) (σ 1) = ∑ j, ∑ l, F j l := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 2) _ _ fun σ => rfl

theorem tensorFunctional_mixedClasp_z2_same
    (χ : Fin 2 → H2 →ₗ[PowerSeries ℚ] PowerSeries ℚ) :
    TopologicalHopfAlgebra.tensorFunctional χ
        (∑ σ : Fin 2 → Fin 2, PiTensorProduct.tprod (PowerSeries ℚ)
          ![hopf.antipode (rα (σ 0)) * hopf.antipode (hopf.antipode (rα (σ 1))),
            rβ (σ 1) * rβ (σ 0)]) =
      TopologicalHopfAlgebra.tensorFunctional χ
        (∑ σ : Fin 2 → Fin 2, PiTensorProduct.tprod (PowerSeries ℚ)
          ![hopf.antipode (rα (σ 0)) * hopf.antipode (rβ (σ 1)),
            hopf.antipode (rα (σ 1)) * rβ (σ 0)]) := by
  obtain ⟨h00, h01, h10, h11, hgg, h0g, h1g, hone⟩ := leg_products
  simp only [map_sum, BottomTangleHopfSanity.tensorFunctional_tprod, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, hopf_antipode]
  refine (sum_fin_two_fun fun j l => χ 0 (rα j * rα l) * χ 1 (rβ l * rβ j)).trans
    (Eq.trans ?_ (sum_fin_two_fun fun j l => χ 0 (rα j * rβ l) * χ 1 (rα l * rβ j)).symm)
  simp only [Fin.sum_univ_two, rα, rβ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h00, h01, h10, h11, hgg, h0g, h1g, mul_one, one_mul]
  rw [hone]
  simp only [map_add, map_neg, map_zero]
  ring

end ZModTwoRibbon
