import Canon.RingTheory.HopfAlgebra.Topological.Basic
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi

open TensorProduct CompletedTensorProduct

universe u

noncomputable section

namespace HopfSubalgebraExample

variable {k : Type u} [Field k]

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries k)}
local notation "ι" => AdicCompletion.of 𝔥

/-- `k[[h]] ≅ k⟦h⟧` as `k⟦h⟧`-modules. -/
def selfEquiv : PowerSeriesModule k k ≃ₗ[PowerSeries k] PowerSeries k where
  toFun x := HahnSeries.toPowerSeries ((HahnModule.of k).symm x)
  invFun p := HahnModule.of k (HahnSeries.toPowerSeries.symm p)
  left_inv x := by
    change HahnModule.of k (HahnSeries.toPowerSeries.symm
      (HahnSeries.toPowerSeries ((HahnModule.of k).symm x))) = x
    rw [RingEquiv.symm_apply_apply]
    rfl
  right_inv p := by simp only [Equiv.symm_apply_apply, RingEquiv.apply_symm_apply]
  map_add' x y := map_add HahnSeries.toPowerSeries ((HahnModule.of k).symm x) _
  map_smul' c x := by
    have hc : HahnSeries.toPowerSeries (HahnSeries.ofPowerSeries ℕ k c) = c := by
      ext n
      rw [HahnSeries.coeff_toPowerSeries]
      simpa only [Nat.cast_id] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℕ) c n
    change HahnSeries.toPowerSeries
        (HahnSeries.ofPowerSeries ℕ k c * (HahnModule.of k).symm x) = _
    rw [map_mul, hc]
    rfl

section Completion

variable {M N M' N' : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N] [AddCommGroup M'] [Module (PowerSeries k) M'] [AddCommGroup N']
  [Module (PowerSeries k) N']

/-- `map f (ι x) = ι (f x)`. -/
lemma map_of (f : M →ₗ[PowerSeries k] N) (x : M) :
    CompletedTensorProduct.map f (ι M x) = ι N (f x) := rfl

/-- `extend f (ι x) = f x`. -/
lemma extend_of (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 N) (x : M) :
    extend f (ι M x) = f x := by
  have := AdicCompletion.isAdicComplete (M := N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries k))
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 (f x)

/-- `tensorRight (ι x ⊗ n) = ι (x ⊗ n)`. -/
lemma tensorRight_of_tmul (x : M) (n : N) :
    tensorRight M N (ι M x ⊗ₜ n) = ι _ (x ⊗ₜ n) := rfl

/-- `tensorLeft (m ⊗ ι y) = ι (m ⊗ y)`. -/
lemma tensorLeft_tmul_of (m : M) (y : N) :
    tensorLeft M N (m ⊗ₜ ι N y) = ι _ (m ⊗ₜ y) := rfl

/-- `ι x ⊗̂ ι y = ι (x ⊗ y)`. -/
lemma tensor_of_tmul_of (x : M) (y : N) :
    tensor M N (ι M x ⊗ₜ ι N y) = ι _ (x ⊗ₜ y) := by
  simp only [tensor, LinearMap.comp_apply, tensorRight_of_tmul, extend_of, tensorLeft_tmul_of]

/-- `(f ⊗̂ g)(ι (x ⊗ y)) = f x ⊗̂ g y`. -/
lemma tensorMap_of (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 M')
    (g : N →ₗ[PowerSeries k] AdicCompletion 𝔥 N') (x : M) (y : N) :
    tensorMap f g (ι _ (x ⊗ₜ y)) = tensor M' N' (f x ⊗ₜ g y) := by
  simp only [tensorMap, extend_of, LinearMap.comp_apply, TensorProduct.map_tmul]

/-- `f ⊗̂ g` on the completion of an uncompleted tensor, for `f`, `g` uncompleted. -/
lemma tensorMap_of_eq (f : M →ₗ[PowerSeries k] AdicCompletion 𝔥 M')
    (g : N →ₗ[PowerSeries k] AdicCompletion 𝔥 N') (f₀ : M →ₗ[PowerSeries k] M')
    (g₀ : N →ₗ[PowerSeries k] N') (hf : ∀ x, f x = ι M' (f₀ x)) (hg : ∀ y, g y = ι N' (g₀ y))
    (z : M ⊗[PowerSeries k] N) :
    tensorMap f g (ι _ z) = ι _ (TensorProduct.map f₀ g₀ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rw [tensorMap_of, hf, hg, tensor_of_tmul_of, TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Completion

section Fun

variable (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `Δ₀(f) = ∑_{b, c} f(b + c) δ_b ⊗ δ_c`, the coproduct of the functions on `G`. -/
def comul₀ : (G → PowerSeries k) →ₗ[PowerSeries k]
    (G → PowerSeries k) ⊗[PowerSeries k] (G → PowerSeries k) :=
  ∑ b : G, ∑ c : G, (LinearMap.proj (b + c)).smulRight (Pi.single b 1 ⊗ₜ Pi.single c 1)

variable {G}

lemma comul₀_apply (x : G → PowerSeries k) :
    comul₀ G x = ∑ b, ∑ c, x (b + c) • (Pi.single b 1 ⊗ₜ[PowerSeries k] Pi.single c 1) := by
  simp only [comul₀, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

variable (G) in
/-- The coordinates `H ⊗ H ≅ (G → G → k⟦h⟧)`, `x ⊗ y ↦ (c ↦ b ↦ y(c) x(b))`. -/
def coord₂ : (G → PowerSeries k) ⊗[PowerSeries k] (G → PowerSeries k) ≃ₐ[PowerSeries k]
    (G → G → PowerSeries k) :=
  Algebra.TensorProduct.piScalarRight (PowerSeries k) (PowerSeries k) (G → PowerSeries k) G

omit [AddCommGroup G] in
lemma coord₂_tmul (x y : G → PowerSeries k) (c b : G) : coord₂ G (x ⊗ₜ y) c b = y c * x b := by
  simp only [coord₂, Algebra.TensorProduct.piScalarRight_tmul_apply, Pi.smul_apply, smul_eq_mul]

omit [AddCommGroup G] in
/-- A double sum of Kronecker deltas. -/
lemma sum_ite_ite {R : Type*} [AddCommMonoid R] (f : G → G → R) (b c : G) :
    (∑ x, ∑ y, if b = x then if c = y then f x y else 0 else 0) = f b c := by
  rw [Fintype.sum_eq_single b fun x hx => Finset.sum_eq_zero fun y _ => if_neg (Ne.symm hx),
    Fintype.sum_eq_single c fun y hy => by rw [if_pos rfl, if_neg (Ne.symm hy)], if_pos rfl,
    if_pos rfl]

omit [AddCommGroup G] in
/-- A double sum of Kronecker deltas, conditions in the other order. -/
lemma sum_ite_ite' {R : Type*} [AddCommMonoid R] (f : G → G → R) (b c : G) :
    (∑ x, ∑ y, if c = y then if b = x then f x y else 0 else 0) = f b c := by
  rw [← sum_ite_ite f b c]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : b = x <;> by_cases hy : c = y <;> simp only [hx, hy, if_true, if_false]

lemma coord₂_comul₀ (x : G → PowerSeries k) (c b : G) : coord₂ G (comul₀ G x) c b = x (b + c) := by
  simp only [comul₀_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, coord₂_tmul,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact sum_ite_ite (fun y z => x (y + z)) b c

variable (G) in
/-- The coordinates `H ⊗ (H ⊗ H) ≅ (G → G → G → k⟦h⟧)`,
`x ⊗ (y ⊗ z) ↦ (a ↦ c ↦ b ↦ x(a) z(c) y(b))`. -/
def coord₃ : (G → PowerSeries k) ⊗[PowerSeries k] ((G → PowerSeries k) ⊗[PowerSeries k]
    (G → PowerSeries k)) ≃ₗ[PowerSeries k] (G → G → G → PowerSeries k) :=
  TensorProduct.comm _ _ _ ≪≫ₗ TensorProduct.piScalarRight (PowerSeries k) (PowerSeries k) _ G ≪≫ₗ
    LinearEquiv.piCongrRight fun _ => (coord₂ G).toLinearEquiv

omit [AddCommGroup G] in
lemma coord₃_tmul (x y z : G → PowerSeries k) (a c b : G) :
    coord₃ G (x ⊗ₜ (y ⊗ₜ z)) a c b = x a * (z c * y b) := by
  simp only [coord₃, LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    LinearEquiv.piCongrRight_apply, AlgEquiv.toLinearEquiv_apply, map_smul, Pi.smul_apply,
    coord₂_tmul, smul_eq_mul]

/-- The counit `ε(f) = f(0)` of the functions on `G`. -/
def counit₀ : (G → PowerSeries k) →ₐ[PowerSeries k] PowerSeries k :=
  Pi.evalAlgHom (PowerSeries k) (fun _ => PowerSeries k) 0

/-- The antipode `S(f)(a) = f(-a)` of the functions on `G`. -/
def antipode₀ : (G → PowerSeries k) →ₗ[PowerSeries k] (G → PowerSeries k) :=
  LinearMap.funLeft (PowerSeries k) (PowerSeries k) (Neg.neg : G → G)

omit [Fintype G] [DecidableEq G] in
@[simp] lemma counit₀_apply (x : G → PowerSeries k) : counit₀ (G := G) x = x 0 := rfl

omit [Fintype G] [DecidableEq G] in
@[simp] lemma antipode₀_apply (x : G → PowerSeries k) (a : G) :
    antipode₀ (G := G) x a = x (-a) := rfl

lemma coord₃_assoc (z : (G → PowerSeries k) ⊗[PowerSeries k] (G → PowerSeries k)) (a c b : G) :
    coord₃ G (TensorProduct.assoc _ _ _ _ (TensorProduct.map (comul₀ G) LinearMap.id z)) a c b =
      coord₂ G z c (a + b) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul y w =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, comul₀_apply, TensorProduct.sum_tmul,
      ← TensorProduct.smul_tmul', map_sum, map_smul, TensorProduct.assoc_tmul, Finset.sum_apply,
      Pi.smul_apply, coord₃_tmul, coord₂_tmul, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ite_mul, one_mul, zero_mul]
    rw [sum_ite_ite' (fun b' c' => y (b' + c') * w c) a b, mul_comm]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

lemma coord₃_map (z : (G → PowerSeries k) ⊗[PowerSeries k] (G → PowerSeries k)) (a c b : G) :
    coord₃ G (TensorProduct.map LinearMap.id (comul₀ G) z) a c b = coord₂ G z (b + c) a := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul y w =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, comul₀_apply, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, map_sum, map_smul, Finset.sum_apply,
      Pi.smul_apply, coord₃_tmul, coord₂_tmul, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [sum_ite_ite (fun b' c' => w (b' + c') * y a) b c]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

lemma coassoc₀ (x : G → PowerSeries k) :
    TensorProduct.assoc _ _ _ _ (TensorProduct.map (comul₀ G) LinearMap.id (comul₀ G x)) =
      TensorProduct.map LinearMap.id (comul₀ G) (comul₀ G x) := by
  refine (coord₃ G).injective (funext fun a => funext fun c => funext fun b => ?_)
  rw [coord₃_assoc, coord₃_map, coord₂_comul₀, coord₂_comul₀, add_assoc]

lemma comul₀_mul (x y : G → PowerSeries k) : comul₀ G (x * y) = comul₀ G x * comul₀ G y := by
  refine (coord₂ G).injective (funext fun c => funext fun b => ?_)
  simp only [coord₂_comul₀, map_mul, Pi.mul_apply]

lemma comul₀_one : comul₀ G (1 : G → PowerSeries k) = 1 ⊗ₜ 1 := by
  refine (coord₂ G).injective (funext fun c => funext fun b => ?_)
  rw [coord₂_comul₀, coord₂_tmul, Pi.one_apply, Pi.one_apply, Pi.one_apply, mul_one]

lemma counit_left₀ (x : G → PowerSeries k) : TensorProduct.lid _ _
    (TensorProduct.map (counit₀ (G := G)).toLinearMap LinearMap.id (comul₀ G x)) = x := by
  funext a
  simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, counit₀_apply, TensorProduct.lid_tmul, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_ite' (fun y z => x (y + z)) 0 a, zero_add]

lemma counit_right₀ (x : G → PowerSeries k) : TensorProduct.rid _ _
    (TensorProduct.map LinearMap.id (counit₀ (G := G)).toLinearMap (comul₀ G x)) = x := by
  funext a
  simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, counit₀_apply, TensorProduct.rid_tmul, Finset.sum_apply,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_ite (fun y z => x (y + z)) a 0, add_zero]

lemma antipode_left₀ (x : G → PowerSeries k) : LinearMap.mul' _ _
    (TensorProduct.map (antipode₀ (G := G)) LinearMap.id (comul₀ G x)) =
      algebraMap _ _ (counit₀ (G := G) x) := by
  funext a
  simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
    antipode₀_apply, LinearMap.mul'_apply, counit₀_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.mul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [sum_ite_ite' (fun y z => x (y + z)) (-a) a, neg_add_cancel]

lemma antipode_right₀ (x : G → PowerSeries k) : LinearMap.mul' _ _
    (TensorProduct.map LinearMap.id (antipode₀ (G := G)) (comul₀ G x)) =
      algebraMap _ _ (counit₀ (G := G) x) := by
  funext a
  simp only [comul₀_apply, map_sum, map_smul, TensorProduct.map_tmul, LinearMap.id_apply,
    antipode₀_apply, LinearMap.mul'_apply, counit₀_apply, Finset.sum_apply,
    Pi.smul_apply, Pi.mul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [sum_ite_ite' (fun y z => x (y + z)) a (-a), add_neg_cancel]

omit [Fintype G] [DecidableEq G] in
lemma antipode₀_bijective : Function.Bijective (antipode₀ (G := G) (k := k)) :=
  ⟨LinearMap.funLeft_injective_of_surjective _ _ _ neg_surjective,
    LinearMap.funLeft_surjective_of_injective _ _ _ neg_injective⟩

end Fun

section Free

variable {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

/-- The `n`-th coefficient `A[[h]] → A`, additively. -/
def coeffHom (n : ℕ) : PowerSeriesModule k A →+ A where
  toFun := PowerSeriesModule.coeff n
  map_zero' := rfl
  map_add' _ _ := rfl

lemma coeff_sum {ι' : Type*} (s : Finset ι') (f : ι' → PowerSeriesModule k A) (n : ℕ) :
    PowerSeriesModule.coeff n (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeriesModule.coeff n (f i) :=
  map_sum (coeffHom n) f s

lemma psm_ext {x y : PowerSeriesModule k A}
    (h : ∀ n, PowerSeriesModule.coeff n x = PowerSeriesModule.coeff n y) : x = y :=
  HahnModule.ext x y (funext h)

/-- `φ : A → B` applied coefficientwise, `A[[h]] → B[[h]]`. -/
def hmap (φ : A →ₗ[k] B) : PowerSeriesModule k A →ₗ[PowerSeries k] PowerSeriesModule k B where
  toFun x := HahnModule.of k (((HahnModule.of k).symm x).map φ)
  map_add' x y := psm_ext fun n =>
    map_add φ (((HahnModule.of k).symm x).coeff n) (((HahnModule.of k).symm y).coeff n)
  map_smul' c x := psm_ext fun n => by
    change φ (((HahnModule.of k).symm ((HahnSeries.ofPowerSeries ℕ k c) •
      (show HahnModule ℕ k A from x))).coeff n) =
      ((HahnModule.of k).symm ((HahnSeries.ofPowerSeries ℕ k c) •
        HahnModule.of k (((HahnModule.of k).symm x).map φ))).coeff n
    have hsub : ((HahnModule.of k).symm
        (HahnModule.of k (((HahnModule.of k).symm x).map φ))).support ⊆
        ((HahnModule.of k).symm (show HahnModule ℕ k A from x)).support := fun m hm h =>
      hm (show φ (((HahnModule.of k).symm (show HahnModule ℕ k A from x)).coeff m) = 0 by
        rw [h, map_zero])
    rw [HahnModule.coeff_smul, HahnModule.coeff_smul_right
      ((HahnModule.of k).symm (show HahnModule ℕ k A from x)).isPWO_support hsub, map_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [map_smul]
    rfl

lemma coeff_hmap (φ : A →ₗ[k] B) (x : PowerSeriesModule k A) (n : ℕ) :
    PowerSeriesModule.coeff n (hmap φ x) = φ (PowerSeriesModule.coeff n x) := rfl

lemma coeff_selfEquiv (x : PowerSeriesModule k k) (n : ℕ) :
    PowerSeries.coeff n (selfEquiv x) = PowerSeriesModule.coeff n x :=
  HahnSeries.coeff_toPowerSeries

lemma coeff_selfEquiv_symm (p : PowerSeries k) (n : ℕ) :
    PowerSeriesModule.coeff n (selfEquiv.symm p) = PowerSeries.coeff n p := by
  rw [← coeff_selfEquiv, LinearEquiv.apply_symm_apply]

omit [AddCommGroup A] in
lemma coeff_const [AddCommGroup A] [Module k A] (a : A) (n : ℕ) :
    PowerSeriesModule.coeff n (PowerSeriesModule.const (k := k) a) = if n = 0 then a else 0 := by
  simp only [PowerSeriesModule.coeff, PowerSeriesModule.const, Equiv.symm_apply_apply,
    HahnSeries.coeff_single]
  split_ifs <;> rfl

end Free

section FunFree

variable (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `(G → k)[[h]] ≅ (G → k⟦h⟧)`, coefficientwise. -/
def piEquiv : PowerSeriesModule k (G → k) ≃ₗ[PowerSeries k] (G → PowerSeries k) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun g => selfEquiv.toLinearMap ∘ₗ hmap (LinearMap.proj g))
    (∑ g, hmap (LinearMap.single k (fun _ : G => k) g) ∘ₗ selfEquiv.symm.toLinearMap ∘ₗ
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

omit [AddCommGroup G] in
lemma piEquiv_const (i : G) :
    piEquiv G (PowerSeriesModule.const (k := k) (Pi.basisFun k G i)) = Pi.single i 1 :=
  funext fun g => PowerSeries.ext fun n => by
    simp only [piEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coeff_selfEquiv, coeff_hmap, coeff_const, Pi.basisFun_apply,
      LinearMap.proj_apply]
    by_cases hg : g = i
    · subst hg
      simp only [Pi.single_eq_same, PowerSeries.coeff_one, apply_ite (fun f : G → k => f g)]
      split_ifs <;> rfl
    · split_ifs <;> simp only [Pi.single_eq_of_ne hg, Pi.zero_apply, map_zero]

omit [AddCommGroup G] in
lemma isTopologicalBasis_single :
    Module.IsTopologicalBasis (k := k) (fun i : G => (Pi.single i 1 : G → PowerSeries k)) :=
  ⟨G → k, inferInstance, inferInstance, Pi.basisFun k G, piEquiv G, piEquiv_const G⟩

omit [AddCommGroup G] in
lemma topologicallyFree_fun :Module.TopologicallyFree k (G → PowerSeries k) :=
  ⟨G → k, inferInstance, inferInstance, ⟨piEquiv G⟩⟩

omit [AddCommGroup G] in
lemma topologicalRank_fun_le : Module.topologicalRank k (G → PowerSeries k) ≤ Cardinal.aleph0 :=
  (csInf_le' (s := {c | ∃ (J : Type u) (e : J → G → PowerSeries k),
    Module.IsTopologicalBasis (k := k) e ∧ Cardinal.mk J = c})
    ⟨G, _, isTopologicalBasis_single G, rfl⟩).trans Cardinal.mk_le_aleph0

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
lemma mem_pow_smul_top_fun (n : ℕ) (x : G → PowerSeries k) :
    x ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) (G → PowerSeries k)) ↔
      ∀ g, x g ∈ (𝔥 ^ n • ⊤ : Submodule (PowerSeries k) (PowerSeries k)) := by
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  constructor
  · rintro ⟨y, rfl⟩ g
    exact ⟨y g, rfl⟩
  · intro h
    choose y hy using h
    exact ⟨y, funext hy⟩

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
lemma isAdicComplete_fun : IsAdicComplete 𝔥 (G → PowerSeries k) where
  haus' x hx := funext fun g => by
    refine IsHausdorff.haus (inferInstance : IsHausdorff 𝔥 (PowerSeries k)) (x g) fun n => ?_
    have := (mem_pow_smul_top_fun G n x).1 (SModEq.zero.1 (hx n)) g
    exact SModEq.zero.2 this
  prec' f hf := by
    have key : ∀ g, ∃ L : PowerSeries k, ∀ n, f n g ≡ L [SMOD (𝔥 ^ n • ⊤ :
        Submodule (PowerSeries k) (PowerSeries k))] := fun g =>
      IsPrecomplete.prec (inferInstance : IsPrecomplete 𝔥 (PowerSeries k)) fun {m n} hmn =>
        SModEq.sub_mem.2 ((mem_pow_smul_top_fun G m _).1 (SModEq.sub_mem.1 (hf hmn)) g)
    choose L hL using key
    exact ⟨L, fun n => SModEq.sub_mem.2 ((mem_pow_smul_top_fun G n _).2 fun g =>
      SModEq.sub_mem.1 (hL g n))⟩

end FunFree

section FunHopf

variable (G : Type u) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The topological Hopf algebra `k⟦h⟧^G` of `k⟦h⟧`-valued functions on a finite abelian group
`G` (the h-adic base change of the Hopf algebra `k^G` of functions on `G`, the dual of `k[G]`):
pointwise product, `Δ(f)(b, c) = f(b + c)`, `ε(f) = f(0)`, `S(f)(a) = f(-a)`. -/
def funHopf : TopologicalHopfAlgebra k (G → PowerSeries k) where
  topologicallyFree := topologicallyFree_fun G
  topologicalRank_le := topologicalRank_fun_le G
  isAdicComplete := isAdicComplete_fun G
  comul := ι _ ∘ₗ comul₀ G
  counit := counit₀
  antipode := antipode₀
  coassoc x := by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ (comul₀ G) LinearMap.id (fun _ => rfl)
      (fun _ => rfl), tensorMap_of_eq _ _ LinearMap.id (comul₀ G) (fun _ => rfl) (fun _ => rfl),
      map_of, LinearEquiv.coe_coe, coassoc₀]
  comul_one := by rw [LinearMap.comp_apply, comul₀_one]
  comul_mul x y := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, tensor_of_tmul_of,
      map_of, LinearMap.mul'_apply, comul₀_mul]
  counit_left x := by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ counit₀.toLinearMap LinearMap.id (fun _ => rfl)
      (fun _ => rfl), map_of, LinearEquiv.coe_coe, counit_left₀]
  counit_right x := by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ LinearMap.id counit₀.toLinearMap (fun _ => rfl)
      (fun _ => rfl), map_of, LinearEquiv.coe_coe, counit_right₀]
  antipode_left x := by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ antipode₀ LinearMap.id (fun _ => rfl)
      (fun _ => rfl), map_of, antipode_left₀]
  antipode_right x := by
    rw [LinearMap.comp_apply, tensorMap_of_eq _ _ LinearMap.id antipode₀ (fun _ => rfl)
      (fun _ => rfl), map_of, antipode_right₀]
  antipode_bijective := antipode₀_bijective

end FunHopf

lemma funHopf_comul {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : G → PowerSeries k) : (funHopf G).comul x = ι _ (comul₀ G x) := rfl

section Pullback

variable {G Q : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup Q]
  [Fintype Q] [DecidableEq Q]

/-- The pull-back `π^* : k⟦h⟧^Q → k⟦h⟧^G`, `π^*(f) = f ∘ π`, of a homomorphism `π : G → Q`,
an algebra map. -/
def pullback (π : G →+ Q) : (Q → PowerSeries k) →ₐ[PowerSeries k] (G → PowerSeries k) :=
  AlgHom.pi fun g => Pi.evalAlgHom (PowerSeries k) (fun _ : Q => PowerSeries k) (π g)

omit [Fintype G] [DecidableEq G] [Fintype Q] [DecidableEq Q] in
lemma pullback_apply (π : G →+ Q) (f : Q → PowerSeries k) (g : G) :
    pullback π f g = f (π g) := rfl

/-- The subalgebra `π^*(k⟦h⟧^Q)` of `k⟦h⟧^G`: the functions on `G` that factor through `π`, that
is, for `π` surjective, the functions constant on the cosets of `ker π`. -/
abbrev cosetFunctions (π : G →+ Q) : Subalgebra (PowerSeries k) (G → PowerSeries k) :=
  (pullback π).range

/-- The coordinates of `(π^* ⊗ π^*)(z)` are those of `z` at the images under `π`. -/
lemma coord₂_map_pullback (π : G →+ Q)
    (z : (Q → PowerSeries k) ⊗[PowerSeries k] (Q → PowerSeries k)) (c b : G) :
    coord₂ G (TensorProduct.map (pullback π).toLinearMap (pullback π).toLinearMap z) c b =
      coord₂ Q z (π c) (π b) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]
  | tmul x y => rw [TensorProduct.map_tmul, coord₂_tmul, coord₂_tmul]; rfl
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

/-- `Δ(π^* f) = (π^* ⊗ π^*)(Δ f)`: the pull-back is a map of coalgebras. -/
lemma comul₀_pullback (π : G →+ Q) (f : Q → PowerSeries k) :
    comul₀ G (pullback π f) =
      TensorProduct.map (pullback π).toLinearMap (pullback π).toLinearMap (comul₀ Q f) := by
  refine (coord₂ G).injective (funext fun c => funext fun b => ?_)
  rw [coord₂_map_pullback, coord₂_comul₀, coord₂_comul₀, pullback_apply, map_add]

omit [Fintype G] [DecidableEq G] [Fintype Q] [DecidableEq Q] in
/-- `S(π^* f) = π^*(S f)`. -/
lemma antipode₀_pullback (π : G →+ Q) (f : Q → PowerSeries k) :
    antipode₀ (pullback π f) = pullback π (antipode₀ f) :=
  funext fun a => by rw [antipode₀_apply, pullback_apply, pullback_apply, antipode₀_apply, map_neg]

omit [Fintype G] [DecidableEq G] in
/-- `S² = id` on `k⟦h⟧^G`. -/
lemma antipode₀_antipode₀ (x : G → PowerSeries k) : antipode₀ (antipode₀ x) = x :=
  funext fun a => by rw [antipode₀_apply, antipode₀_apply, neg_neg]

/-- For a surjective homomorphism `π : G → Q` of finite abelian groups, the functions on `G`
constant on the cosets of `ker π` form a topological Hopf subalgebra of `k⟦h⟧^G`: the subalgebra
is free over `k⟦h⟧` (isomorphic to `k⟦h⟧^Q` by `π^*`), `Δ(π^* f) = (π^* ⊗ π^*)(Δ f)` lies in
the image of its completed tensor square, `S(π^* f) = π^*(S f)`, and `S⁻¹ = S` keeps it too.
Catalogue: qt-def-hopf-subalgebra-topological. -/
theorem isHopfSubalgebra_cosetFunctions (π : G →+ Q) (hπ : Function.Surjective π) :
    (funHopf (k := k) G).IsHopfSubalgebra (cosetFunctions π) := by
  have hinj : Function.Injective (pullback (k := k) π) := fun f f' h =>
    hπ.injective_comp_right h
  refine ⟨⟨Q → k, inferInstance, inferInstance,
      ⟨(piEquiv Q).trans (AlgEquiv.ofInjective _ hinj).toLinearEquiv⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hx
    have hψ : (cosetFunctions (k := k) π).val.toLinearMap ∘ₗ
        (pullback (k := k) π).rangeRestrict.toLinearMap = (pullback π).toLinearMap :=
      LinearMap.ext fun _ => rfl
    refine ⟨ι _ (TensorProduct.map (pullback π).rangeRestrict.toLinearMap
      (pullback π).rangeRestrict.toLinearMap (comul₀ Q f)), ?_⟩
    rw [map_of, funHopf_comul, comul₀_pullback, ← LinearMap.comp_apply (TensorProduct.map _ _),
      ← TensorProduct.map_comp, hψ]
  · intro x hx
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hx
    exact (AlgHom.mem_range _).2 ⟨antipode₀ f, (antipode₀_pullback π f).symm⟩
  · intro x hx
    obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 hx
    refine (AlgHom.mem_range _).2 ⟨antipode₀ f, ?_⟩
    rw [← antipode₀_pullback, hf]
    exact antipode₀_antipode₀ x

end Pullback

/-- The reduction `ℤ/4 → ℤ/2`, with kernel `{0, 2}`. -/
def quotientHom : ZMod 4 →+ ZMod 2 :=
  (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

lemma quotientHom_surjective : Function.Surjective quotientHom :=
  ZMod.ringHom_surjective (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))

/-- The functions on `ℤ/4` with `f(a + 2) = f(a)` form a topological Hopf subalgebra of
`ℚ⟦h⟧^{ℤ/4}`. Catalogue: qt-def-hopf-subalgebra-topological. -/
theorem isHopfSubalgebra_zmodFour :
    (funHopf (k := ℚ) (ZMod 4)).IsHopfSubalgebra (cosetFunctions quotientHom) :=
  isHopfSubalgebra_cosetFunctions quotientHom quotientHom_surjective

/-- The Hopf subalgebra of `isHopfSubalgebra_zmodFour` is proper: the delta function `δ₀` at
`0 ∈ ℤ/4` does not lie in it (`δ₀(0) = 1 ≠ 0 = δ₀(2)`, while `0` and `2` have the same image in
`ℤ/2`). Catalogue: qt-def-hopf-subalgebra-topological. -/
theorem cosetFunctions_ne_top : cosetFunctions (k := ℚ) quotientHom ≠ ⊤ := by
  intro h
  have hmem : (Pi.single 0 1 : ZMod 4 → PowerSeries ℚ) ∈ cosetFunctions quotientHom := by
    rw [h]
    exact Algebra.mem_top
  obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 hmem
  have hq : quotientHom (2 : ZMod 4) = quotientHom 0 := by decide
  have h0 := congrFun hf 0
  have h2 := congrFun hf 2
  rw [pullback_apply, Pi.single_eq_same] at h0
  rw [pullback_apply, hq, h0, Pi.single_eq_of_ne (by decide : (2 : ZMod 4) ≠ 0)] at h2
  exact one_ne_zero h2

/-- The Hopf subalgebra of `isHopfSubalgebra_zmodFour` is not the scalars `ℚ⟦h⟧ · 1`: it holds
`δ₀ + δ₂ = π^*(δ₀)`, whose values `1` at `0` and `0` at `1` differ.
Catalogue: qt-def-hopf-subalgebra-topological. -/
theorem cosetFunctions_ne_bot : cosetFunctions (k := ℚ) quotientHom ≠ ⊥ := by
  intro h
  have hmem : pullback quotientHom (Pi.single 0 1 : ZMod 2 → PowerSeries ℚ) ∈
      cosetFunctions (k := ℚ) quotientHom := (AlgHom.mem_range _).2 ⟨_, rfl⟩
  rw [h, Algebra.mem_bot] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hq0 : quotientHom (0 : ZMod 4) = 0 := by decide
  have hq1 : quotientHom (1 : ZMod 4) = 1 := by decide
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  rw [Pi.algebraMap_apply, pullback_apply, hq0, Pi.single_eq_same] at h0
  rw [Pi.algebraMap_apply, pullback_apply, hq1, h0,
    Pi.single_eq_of_ne (by decide : (1 : ZMod 2) ≠ 0)] at h1
  exact one_ne_zero h1

/-- A near miss: the subalgebra `{f | f(1) = f(2)}` of `ℚ⟦h⟧^{ℤ/4}` is not a topological Hopf
subalgebra: it holds `δ₁ + δ₂`, but `S(δ₁ + δ₂) = δ₃ + δ₂` takes the value `0` at `1` and `1`
at `2`. Catalogue: qt-def-hopf-subalgebra-topological. -/
theorem not_isHopfSubalgebra_equalizer :
    ¬ (funHopf (k := ℚ) (ZMod 4)).IsHopfSubalgebra (AlgHom.equalizer
      (Pi.evalAlgHom (PowerSeries ℚ) (fun _ : ZMod 4 => PowerSeries ℚ) 1)
      (Pi.evalAlgHom (PowerSeries ℚ) (fun _ : ZMod 4 => PowerSeries ℚ) 2)) := by
  intro h
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have hn1 : (-1 : ZMod 4) = 3 := by decide
  have hn2 : (-2 : ZMod 4) = 2 := by decide
  have hx : (Pi.single 1 1 + Pi.single 2 1 : ZMod 4 → PowerSeries ℚ) ∈ AlgHom.equalizer
      (Pi.evalAlgHom (PowerSeries ℚ) (fun _ : ZMod 4 => PowerSeries ℚ) 1)
      (Pi.evalAlgHom (PowerSeries ℚ) (fun _ : ZMod 4 => PowerSeries ℚ) 2) := by
    change (Pi.single 1 1 + Pi.single 2 1 : ZMod 4 → PowerSeries ℚ) 1 =
      (Pi.single 1 1 + Pi.single 2 1 : ZMod 4 → PowerSeries ℚ) 2
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same,
      Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h21, zero_add, add_zero]
  have hS := h.2.2.1 _ hx
  change antipode₀ (Pi.single 1 1 + Pi.single 2 1 : ZMod 4 → PowerSeries ℚ) 1 =
    antipode₀ (Pi.single 1 1 + Pi.single 2 1 : ZMod 4 → PowerSeries ℚ) 2 at hS
  rw [antipode₀_apply, antipode₀_apply, hn1, hn2, Pi.add_apply, Pi.add_apply,
    Pi.single_eq_of_ne h31, Pi.single_eq_of_ne h32, Pi.single_eq_of_ne h21,
    Pi.single_eq_same, zero_add, zero_add] at hS
  exact zero_ne_one hS

/-- The reduction `ℤ/6 → ℤ/3`, with kernel `{0, 3}`. -/
def quotientHomSix : ZMod 6 →+ ZMod 3 :=
  (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)).toAddMonoidHom

/-- The functions on `ℤ/6` with `f(a + 3) = f(a)` form a topological Hopf subalgebra of
`ℚ⟦h⟧^{ℤ/6}`. Catalogue: qt-def-hopf-subalgebra-topological. -/
theorem isHopfSubalgebra_zmodSix :
    (funHopf (k := ℚ) (ZMod 6)).IsHopfSubalgebra (cosetFunctions quotientHomSix) :=
  isHopfSubalgebra_cosetFunctions quotientHomSix
    (ZMod.ringHom_surjective (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)))

/-- In the Hopf subalgebra of `isHopfSubalgebra_zmodSix` the antipode is not the identity: for
`x = π^*(δ₁) = δ₁ + δ₄` one has `S(x) = δ₅ + δ₂`, and `S(x)(1) = 0 ≠ 1 = x(1)`.
Catalogue: qt-def-hopf-subalgebra-topological. -/
theorem exists_antipode_ne_cosetFunctions :
    ∃ x ∈ cosetFunctions (k := ℚ) quotientHomSix, (funHopf (k := ℚ) (ZMod 6)).antipode x ≠ x := by
  refine ⟨pullback quotientHomSix (Pi.single 1 1), (AlgHom.mem_range _).2 ⟨_, rfl⟩, fun h => ?_⟩
  have h1 := congrFun h 1
  have hn : (-1 : ZMod 6) = 5 := by decide
  have hq5 : quotientHomSix 5 = 2 := by decide
  have hq1 : quotientHomSix 1 = 1 := by decide
  change pullback quotientHomSix (Pi.single 1 1 : ZMod 3 → PowerSeries ℚ) (-1) =
    pullback quotientHomSix (Pi.single 1 1 : ZMod 3 → PowerSeries ℚ) 1 at h1
  rw [hn, pullback_apply, pullback_apply, hq5, hq1, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (2 : ZMod 3) ≠ 1)] at h1
  exact zero_ne_one h1

end HopfSubalgebraExample
