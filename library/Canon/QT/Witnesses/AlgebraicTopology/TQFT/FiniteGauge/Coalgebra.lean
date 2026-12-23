import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra.Sanity

open CategoryTheory Coalgebra
open scoped TensorProduct ComplexConjugate

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra

variable (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- The function coalgebra `L²(G)` of a finite group `G` (carrier `EuclideanSpace ℂ G`). -/
abbrev FunCoalg : Type := EuclideanSpace ℂ G

/-- The basis `δ_g` of `L²(G)`. -/
abbrev delta : Module.Basis G ℂ (FunCoalg G) := PiLp.basisFun 2 ℂ G

/-- The basis `δ_h ⊗ δ_k` of `L²(G) ⊗ L²(G)`. -/
abbrev delta2 : Module.Basis (G × G) ℂ (FunCoalg G ⊗[ℂ] FunCoalg G) :=
  (delta G).tensorProduct (delta G)

/-- The coproduct `Δa = Σ_{h,k} a(hk) δ_h ⊗ δ_k` of `L²(G)`. -/
def funComul : FunCoalg G →ₗ[ℂ] FunCoalg G ⊗[ℂ] FunCoalg G :=
  (delta2 G).equivFun.symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℂ ℂ (fun p : G × G => p.1 * p.2) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (G → ℂ)).toLinearMap

/-- The counit `ε(a) = a(1)` of `L²(G)`. -/
def funCounit : FunCoalg G →ₗ[ℂ] ℂ :=
  LinearMap.proj (1 : G) ∘ₗ (WithLp.linearEquiv 2 ℂ (G → ℂ)).toLinearMap

omit [DecidableEq G] in
theorem delta2_equivFun_funComul (a : FunCoalg G) (p : G × G) :
    (delta2 G).equivFun (funComul G a) p = a (p.1 * p.2) := by
  simp only [funComul, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

omit [Group G] [DecidableEq G] in
theorem delta2_equivFun_tmul (x y : FunCoalg G) (p : G × G) :
    (delta2 G).equivFun (x ⊗ₜ y) p = y p.2 * x p.1 := by
  obtain ⟨h, k⟩ := p
  simp [Module.Basis.equivFun_apply]

theorem funComul_single (g : G) :
    funComul G (PiLp.single 2 g 1) =
      ∑ h : G, PiLp.single 2 h (1 : ℂ) ⊗ₜ PiLp.single 2 (h⁻¹ * g) (1 : ℂ) := by
  apply (delta2 G).equivFun.injective
  funext p
  rw [delta2_equivFun_funComul, map_sum, Finset.sum_apply]
  simp only [delta2_equivFun_tmul, PiLp.single_apply]
  rw [Finset.sum_eq_single p.1]
  · simp [eq_inv_mul_iff_mul_eq]
  · intro h _ hh
    simp [Ne.symm hh]
  · simp

omit [Fintype G] in
theorem funCounit_single (g : G) :
    funCounit G (PiLp.single 2 g 1) = if (1 : G) = g then 1 else 0 := by
  simp [funCounit, PiLp.single_apply]

/-- `L²(G)` with `Δ` and `ε` is a coalgebra. -/
instance instCoalgebra : Coalgebra ℂ (FunCoalg G) where
  comul := funComul G
  counit := funCounit G
  coassoc := by
    refine (delta G).ext fun g => ?_
    simp only [PiLp.basisFun_apply, LinearMap.comp_apply, funComul_single, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulLeft k)]
    simp [mul_assoc]
  rTensor_counit_comp_comul := by
    refine (delta G).ext fun g => ?_
    simp only [PiLp.basisFun_apply, LinearMap.comp_apply, funComul_single, map_sum,
      LinearMap.rTensor_tmul, funCounit_single, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro h _ hh
      simp [Ne.symm hh]
    · simp
  lTensor_counit_comp_comul := by
    refine (delta G).ext fun g => ?_
    simp only [PiLp.basisFun_apply, LinearMap.comp_apply, funComul_single, map_sum,
      LinearMap.lTensor_tmul, funCounit_single, LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hh
      have : (1 : G) ≠ h⁻¹ * g := fun e => hh (by rw [eq_inv_mul_iff_mul_eq, mul_one] at e; exact e)
      simp [this]
    · simp

theorem comul_apply_eq (a : FunCoalg G) : comul (R := ℂ) a = funComul G a := rfl

/-- The conjugate-linear `ā(g) = conj a(g⁻¹)` of `L²(G)`. -/
def funBar : FunCoalg G →ₗ⋆[ℂ] FunCoalg G where
  toFun a := WithLp.toLp 2 fun g => conj (a g⁻¹)
  map_add' a b := by ext g; simp
  map_smul' c a := by ext g; simp

omit [Fintype G] [DecidableEq G] in
@[simp] theorem funBar_apply (a : FunCoalg G) (g : G) : funBar G a g = conj (a g⁻¹) := rfl

/-- `ā(g) = conj a(g⁻¹)` is an antiinvolution of the function coalgebra `L²(G)`. -/
def funAntiinvolution : Coalgebra.Antiinvolution (FunCoalg G) where
  bar := funBar G
  bar_bar a := by ext g; simp
  comul_bar a n x y h := by
    rw [comul_apply_eq] at h ⊢
    apply (delta2 G).equivFun.injective
    funext p
    have hp := congrArg (fun t => (delta2 G).equivFun t (p.2⁻¹, p.1⁻¹)) h
    simp only [delta2_equivFun_funComul, map_sum, Finset.sum_apply, delta2_equivFun_tmul] at hp
    simp only [delta2_equivFun_funComul, map_sum, Finset.sum_apply, delta2_equivFun_tmul,
      funBar_apply, mul_inv_rev, hp, map_sum, map_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem inner_funComul_tmul (a b c : FunCoalg G) :
    inner ℂ (funComul G a) (b ⊗ₜ[ℂ] c) = ∑ p : G × G, conj (a (p.1 * p.2)) * (b p.1 * c p.2) := by
  conv_lhs => rw [← (delta2 G).sum_equivFun (funComul G a)]
  simp only [sum_inner, inner_smul_left, delta2_equivFun_funComul,
    Module.Basis.tensorProduct_apply', TensorProduct.inner_tmul, PiLp.basisFun_apply]
  simp only [← EuclideanSpace.single.eq_def, EuclideanSpace.inner_single_left, map_one, one_mul]

theorem inner_tmul_funComul (a b c : FunCoalg G) :
    inner ℂ (a ⊗ₜ[ℂ] b) (funComul G c) =
      ∑ p : G × G, c (p.1 * p.2) * (conj (a p.1) * conj (b p.2)) := by
  conv_lhs => rw [← (delta2 G).sum_equivFun (funComul G c)]
  simp only [inner_sum, inner_smul_right, delta2_equivFun_funComul,
    Module.Basis.tensorProduct_apply', TensorProduct.inner_tmul, PiLp.basisFun_apply]
  simp only [← EuclideanSpace.single.eq_def, EuclideanSpace.inner_single_right, one_mul]

/-- The function coalgebra `L²(G)` with `ā(g) = conj a(g⁻¹)` is unitary (A.3). -/
def funUnitaryStructure : Coalgebra.UnitaryStructure (FunCoalg G) :=
  { funAntiinvolution G with
    inner_comul_left := fun a b c => by
      change inner ℂ (funComul G a) (b ⊗ₜ[ℂ] c) = inner ℂ (a ⊗ₜ[ℂ] funBar G c) (funComul G b)
      rw [inner_funComul_tmul, inner_tmul_funComul,
        ← Equiv.sum_comp (Function.Involutive.toPerm (fun p : G × G => (p.1 * p.2, p.2⁻¹))
          fun p => by simp)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, funBar_apply,
        Complex.conj_conj, mul_inv_cancel_right]
      ring
    inner_comul_right := fun a b c => by
      change inner ℂ (funComul G a) (b ⊗ₜ[ℂ] c) = inner ℂ (funBar G b ⊗ₜ[ℂ] a) (funComul G c)
      rw [inner_funComul_tmul, inner_tmul_funComul,
        ← Equiv.sum_comp (Function.Involutive.toPerm (fun p : G × G => (p.1⁻¹, p.1 * p.2))
          fun p => by simp)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.Involutive.toPerm, Equiv.coe_fn_mk, funBar_apply,
        Complex.conj_conj, inv_mul_cancel_left]
      ring }

/-- The function coalgebra `L²(S₃)` of the symmetric group on three letters (six-dimensional,
not cocommutative) with the antiinvolution `ā(g) = conj a(g⁻¹)`: Freed–Quinn's `A_S` (3.28),
(3.29) for the one-object groupoid with automorphisms `S₃`, untwisted.
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §A, p. 36, formula (A.3). -/
def s3Antiinvolution : Coalgebra.Antiinvolution (FunCoalg (Equiv.Perm (Fin 3))) :=
  funAntiinvolution (Equiv.Perm (Fin 3))

/-- The function coalgebra `L²(S₃)` with `ā(g) = conj a(g⁻¹)` as a unitary coalgebra (A.3).
See more: Freed–Quinn, Chern–Simons theory with finite gauge group, §A, p. 36, formula (A.3). -/
def s3UnitaryStructure : Coalgebra.UnitaryStructure (FunCoalg (Equiv.Perm (Fin 3))) :=
  funUnitaryStructure (Equiv.Perm (Fin 3))

/-- `L²(S₃)` is six-dimensional. -/
theorem finrank_funCoalg_s3 : Module.finrank ℂ (FunCoalg (Equiv.Perm (Fin 3))) = 6 := by
  simp [Fintype.card_perm, Nat.factorial]

/-- `ā(g) = conj a(g⁻¹)` is not the identity on `L²(S₃)`: `i δ_e ↦ -i δ_e`. -/
theorem s3Antiinvolution_bar_ne :
    s3Antiinvolution.bar (PiLp.single 2 1 Complex.I) ≠ PiLp.single 2 1 Complex.I := by
  intro h
  have h1 := congrArg (fun x : FunCoalg (Equiv.Perm (Fin 3)) => x 1) h
  simp [s3Antiinvolution, funAntiinvolution, Complex.ext_iff] at h1
  norm_num at h1

end QT.Witnesses.AlgebraicTopology.TQFT.FiniteGauge.Coalgebra

