import Canon.RepresentationTheory.GeometricLanglands.Oper.RegularGroupoid
import Mathlib.Tactic.FinCases

noncomputable section

universe u v w

open scoped PowerSeries TensorProduct
open PowerSeries AlgebraicGeometry CategoryTheory CliffordAlgebra

namespace OperRegularGroupoidSanity

/-- Test (rt-def-group-automorphisms-formal-disc): every rescaling `φ(t) = a t`, `a ≠ 0`, is in
`Aut O` (the identity is `a = 1`). -/
theorem exists_mem_autDisc_X_eq_C_mul {k : Type u} [Field k] (a : k) (ha : a ≠ 0) :
    ∃ φ ∈ autDisc k, φ X = C a * X := by
  let _ : WithIdeal k⟦X⟧ := ⟨Ideal.span {X}⟩
  have hc (b : k) : Continuous (rescale b) :=
    (WithIdeal.uniformContinuous_of_map_le (f := rescale b) (by
      show Ideal.map (rescale b) (Ideal.span {X}) ≤ Ideal.span {X}
      rw [Ideal.map_span, Set.image_singleton, rescale_X, Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self X))).continuous
  let φ : k⟦X⟧ ≃ₐ[k] k⟦X⟧ :=
    { toFun := rescale a
      invFun := rescale a⁻¹
      left_inv := fun f => by
        rw [rescale_rescale, mul_inv_cancel₀ ha, rescale_one, RingHom.id_apply]
      right_inv := fun f => by
        rw [rescale_rescale, inv_mul_cancel₀ ha, rescale_one, RingHom.id_apply]
      map_mul' := map_mul _
      map_add' := map_add _
      commutes' := fun r => by
        ext n
        simp only [algebraMap_eq, coeff_rescale, coeff_C]
        split_ifs with h <;> simp [h] }
  exact ⟨φ, ⟨hc a, hc a⁻¹⟩, rescale_X a⟩

/-- Test (rt-def-group-automorphisms-formal-disc): `φ(t) = t²` (`a₁ = 0`) is not in `Aut O`. -/
theorem not_exists_mem_autDisc_X_eq_X_sq (k : Type u) [Field k] :
    ¬ ∃ φ ∈ autDisc k, φ X = X ^ 2 := by
  rintro ⟨φ, -, hφ⟩
  obtain ⟨g, hg⟩ := φ.surjective X
  rw [eq_shift_mul_X_add_const g, map_add, map_mul, hφ,
    show φ (C (constantCoeff g)) = C (constantCoeff g) from φ.commutes _] at hg
  have := congrArg (coeff 1) hg
  simp [coeff_mul_X_pow', coeff_X] at this

/-- Any `k`-algebra automorphism of `k⟦t⟧` sends `t` into the maximal ideal `(t)`. -/
theorem X_dvd_map_X {k : Type u} [Field k] (φ : k⟦X⟧ ≃ₐ[k] k⟦X⟧) : (X : k⟦X⟧) ∣ φ X := by
  rw [X_dvd_iff]
  by_contra hc
  have hu : IsUnit (X - algebraMap k k⟦X⟧ (constantCoeff (φ X))) := by
    rw [isUnit_iff_constantCoeff]; simpa using hc
  have := hu.map φ
  rw [map_sub, AlgEquiv.commutes, isUnit_iff_constantCoeff] at this
  simp at this

/-- Characterisation (rt-def-group-automorphisms-formal-disc): over a field every `k`-algebra
automorphism of `k⟦t⟧` is `t`-adically bicontinuous, so `Aut O` is all of `k⟦t⟧ ≃ₐ[k] k⟦t⟧`. -/
theorem autDisc_eq_top (k : Type u) [Field k] : autDisc k = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  rw [mem_autDisc]
  let _ : WithIdeal k⟦X⟧ := ⟨Ideal.span {X}⟩
  have key : ∀ ψ : k⟦X⟧ ≃ₐ[k] k⟦X⟧, Continuous ψ := fun ψ =>
    (WithIdeal.uniformContinuous_of_map_le (f := (ψ : k⟦X⟧ →+* k⟦X⟧)) (by
      show Ideal.map _ (Ideal.span {X}) ≤ Ideal.span {X}
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_span_singleton]
      exact X_dvd_map_X ψ)).continuous
  exact ⟨key φ, key φ.symm⟩

/-- Agreement (rt-def-groupoid-isom-reg-op-g-regular-opers-disc): a gauge transformation
`u ∈ GL₂(R⟦t⟧)` with `M' = u M u⁻¹ - (∂u) u⁻¹` gives the isomorphism `Ad u : ∂ + M ⟶ ∂ + M'`. -/
theorem exists_hom_eq_conj {R : Type u} [CommRing R] (F F' : SlTwoOperForm R⟦X⟧)
    (u : (Matrix (Fin 2) (Fin 2) R⟦X⟧)ˣ)
    (h : F'.form = (u : Matrix (Fin 2) (Fin 2) R⟦X⟧) * F.form *
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧) -
      (u : Matrix (Fin 2) (Fin 2) R⟦X⟧).map (derivative R) *
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧)) :
    ∃ φ : @Quiver.Hom (IsomRegOpers R) _ F F', ∀ Y : Matrix (Fin 2) (Fin 2) R⟦X⟧,
      φ.toAlgEquiv Y = (u : Matrix (Fin 2) (Fin 2) R⟦X⟧) * Y *
        (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧) := by
  set D := derivative R
  have hL (P Q : Matrix (Fin 2) (Fin 2) R⟦X⟧) : (P * Q).map D = P.map D * Q + P * Q.map D := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, map_add,
      Derivation.leibniz, smul_eq_mul]
    ring
  have h1 : (1 : Matrix (Fin 2) (Fin 2) R⟦X⟧).map D = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs
    exacts [D.map_one_eq_zero, map_zero D]
  have hinv : (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧).map D = -((↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧) *
      (u : Matrix (Fin 2) (Fin 2) R⟦X⟧).map D * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧)) := by
    have e := congrArg (· * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧))
      (hL (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧) (u : Matrix (Fin 2) (Fin 2) R⟦X⟧))
    simp only [Units.inv_mul, h1, zero_mul, add_mul, mul_assoc, Units.mul_inv, mul_one] at e
    rw [eq_neg_iff_add_eq_zero, mul_assoc]
    exact e.symm
  let σ : Matrix (Fin 2) (Fin 2) R⟦X⟧ ≃ₐ[R⟦X⟧] Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
    MulSemiringAction.toAlgEquiv R⟦X⟧ _ (ConjAct.toConjAct u)
  have hσ (Y : Matrix (Fin 2) (Fin 2) R⟦X⟧) :
      σ Y = (u : Matrix (Fin 2) (Fin 2) R⟦X⟧) * Y * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧) := by
    simp [σ, ConjAct.units_smul_def]
  have hD : (discCoordinate R).deriv = D := rfl
  refine ⟨⟨σ, fun Y => ?_⟩, hσ⟩
  rw [hD, hσ, hσ, h, hL, hL, hinv]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, mul_assoc,
    Units.inv_mul_cancel_left]
  abel

/-- The regular oper `∂ₜ + f`, `f = E₁₀`, on `D_R`. -/
def operF (R : Type u) [CommRing R] : SlTwoOperForm R⟦X⟧ where
  form := !![0, 0; 1, 0]
  trace_form := by simp [Matrix.trace_fin_two]
  isUnit_form := by simp

/-- Non-instance (rt-def-groupoid-isom-reg-op-g-regular-opers-disc): `Ad(exp f)`,
`exp f = [[1, 0], [1, 1]] ∉ B`, is an automorphism of `∂ₜ + f` in `Isom^reg` that moves `e = E₀₁`
out of `𝔟`: morphisms are isomorphisms of `(F_G, ∇)`, not of opers. -/
theorem exists_hom_not_mem_borel (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ φ : @Quiver.Hom (IsomRegOpers R) _ (operF R) (operF R),
      φ.toAlgEquiv !![0, 1; 0, 0] 1 0 ≠ 0 := by
  let u : (Matrix (Fin 2) (Fin 2) R⟦X⟧)ˣ :=
    ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by
      refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two], by
      refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  obtain ⟨φ, hφ⟩ := exists_hom_eq_conj (operF R) (operF R) u (by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [u, operF, Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨φ, ?_⟩
  rw [hφ]
  simp [u, Matrix.mul_apply, Fin.sum_univ_two]

/-- `exp f = [[1, 0], [1, 1]]` as a unit of `M₂(R⟦t⟧)`. -/
def expF (R : Type u) [CommRing R] : (Matrix (Fin 2) (Fin 2) R⟦X⟧)ˣ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two], by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `exp f` fixes the oper `∂ₜ + f` under the gauge action,
`f = u f u⁻¹ - (∂u) u⁻¹` (`u` is constant and commutes with `f`). -/
theorem operF_gauge_expF (R : Type u) [CommRing R] :
    (operF R).form = ((expF R : Matrix (Fin 2) (Fin 2) R⟦X⟧) * (operF R).form *
      (↑(expF R)⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧) -
      (expF R : Matrix (Fin 2) (Fin 2) R⟦X⟧).map (derivative R) *
        (↑(expF R)⁻¹ : Matrix (Fin 2) (Fin 2) R⟦X⟧)) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [expF, operF, Matrix.mul_apply, Fin.sum_univ_two]

/-- Over `R = ℚ` (the source's `ℂ`), the gauge automorphism `Ad(exp f) : (F_G, ∇) ≃ (F_G, ∇)`
of the bundle with connection underlying the regular oper `∂ₜ + f` on `D = Spf ℚ⟦t⟧`,
`exp f = [[1, 0], [1, 1]] ∉ B`. -/
def connIsoExpF : SlTwoOperForm.ConnIso (discCoordinate ℚ) (operF ℚ) (operF ℚ) :=
  (exists_hom_eq_conj (operF ℚ) (operF ℚ) (expF ℚ) (operF_gauge_expF ℚ)).choose

/-- `connIsoExpF` is conjugation by `exp f`, `Y ↦ (exp f) Y (exp f)⁻¹`. -/
theorem connIsoExpF_apply (Y : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) :
    connIsoExpF.toAlgEquiv Y = (expF ℚ : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) * Y *
      (↑(expF ℚ)⁻¹ : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧) :=
  (exists_hom_eq_conj (operF ℚ) (operF ℚ) (expF ℚ) (operF_gauge_expF ℚ)).choose_spec Y

/-- `connIsoExpF` is not the identity morphism: it moves `e = E₀₁` out of `𝔟`. -/
theorem connIsoExpF_e_ne_zero : connIsoExpF.toAlgEquiv !![0, 1; 0, 0] 1 0 ≠ 0 := by
  rw [connIsoExpF_apply]
  simp [expF, Matrix.mul_apply, Fin.sum_univ_two]

/-- Degenerate case: over a zero ring `R` (`Subsingleton R`), `Isom^reg` has at most one object,
and there is at most one morphism between any two of its objects. -/
theorem isomRegOpers_subsingleton (R : Type u) [CommRing R] [Subsingleton R] :
    Subsingleton (IsomRegOpers R) ∧ ∀ F G : IsomRegOpers R, Subsingleton (F ⟶ G) := by
  have hM : Subsingleton (Matrix (Fin 2) (Fin 2) R⟦X⟧) :=
    ⟨fun P Q => Matrix.ext fun _ _ => PowerSeries.ext fun _ => Subsingleton.elim _ _⟩
  refine ⟨⟨fun F G => ?_⟩, fun F G => ⟨fun f g => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := F
    obtain ⟨b, hb, hb'⟩ := G
    obtain rfl : a = b := Subsingleton.elim _ _
    rfl
  · change SlTwoOperForm.ConnIso _ F G at f g
    obtain ⟨σ, hσ⟩ := f
    obtain ⟨τ, hτ⟩ := g
    obtain rfl : σ = τ := AlgEquiv.ext fun _ => Subsingleton.elim _ _
    rfl

/-- Characterisation (rt-def-r-z-g): `R_{Z_G} = π_! e` is free on one generator,
`Hom(R_{Z_G}, V) ≃ V` (`π_! ⊣ π^!`, `π^! V` the underlying space of `V`). -/
theorem centerInd_free (k : Type u) [Field k] (G : Type u) [Group G]
    [Finite (Subgroup.center G)] :
    ∃ r : Rep.centerInd k G, ∀ (V : Rep.{u} k (Subgroup.center G)) (v : V),
      ∃! f : Rep.centerInd k G ⟶ V, f.hom r = v := by
  let φ : Unit →* Subgroup.center G := 1
  refine ⟨Representation.IndV.mk φ (Rep.trivial k Unit k).ρ 1 (1 : k), fun V v => ?_⟩
  let g : Rep.trivial k Unit k ⟶ Rep.res φ V :=
    Rep.ofHom ⟨LinearMap.toSpanSingleton k V v, fun _ => by ext; simp [φ]⟩
  let e := Rep.indResHomEquiv φ (Rep.trivial k Unit k) V
  have he (f : Rep.centerInd k G ⟶ V) (x : k) :
      (e f).hom x = f.hom (Representation.IndV.mk φ (Rep.trivial k Unit k).ρ 1 x) := rfl
  refine ⟨e.symm g, ?_, fun f hf => e.injective ?_⟩
  · have h₁ := he (e.symm g) 1
    rw [e.apply_symm_apply] at h₁
    exact h₁.symm.trans (by simp [g])
  · rw [e.apply_symm_apply]
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
    have hx : Representation.IndV.mk φ (Rep.trivial k Unit k).ρ 1 x =
        x • Representation.IndV.mk φ (Rep.trivial k Unit k).ρ 1 (1 : k) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    have hf' : f.hom (Representation.IndV.mk φ (Rep.trivial k Unit k).ρ 1 (1 : k)) = v := hf
    have h₂ : f.hom (Representation.IndV.mk φ (Rep.trivial k Unit k).ρ 1 x) = x • v := by
      rw [hx, map_smul, hf']
    exact (he f x).trans (h₂.trans (by simp [g]))

/-- Non-instance (rt-def-r-z-g): a non-trivial central element acts non-trivially on `R_{Z_G}`, so
`R_{Z_G}` is not the line `e` with trivial action (`π^* e`, not `π_! e`). -/
theorem centerInd_ρ_ne_one (k : Type u) [Field k] (G : Type u) [Group G]
    [Finite (Subgroup.center G)] (z : Subgroup.center G) (hz : z ≠ 1) :
    (Rep.centerInd k G).ρ z ≠ 1 := by
  intro hρ
  obtain ⟨r, hr⟩ := centerInd_free k G
  obtain ⟨f, hf, -⟩ := hr (Rep.leftRegular k (Subgroup.center G))
    (MonoidAlgebra.single (1 : Subgroup.center G) (1 : k))
  have hc := Rep.hom_comm_apply f z r
  rw [hρ, Module.End.one_apply, hf] at hc
  simp only [Rep.leftRegular, Representation.ofMulAction_single, smul_eq_mul,
    mul_one] at hc
  exact hz ((MonoidAlgebra.single_left_inj one_ne_zero).mp hc).symm

/-- `R_{Z_G}` is the regular representation, so `dim R_{Z_G} = |Z_G|`. -/
theorem finrank_centerInd (k : Type u) [Field k] (G : Type u) [Group G]
    [Finite (Subgroup.center G)] :
    Module.finrank k (Rep.centerInd k G) = Nat.card (Subgroup.center G) := by
  let Z := Subgroup.center G
  have _ := Fintype.ofFinite Z
  have hker : Representation.Coinvariants.ker (Representation.tprod
      ((Representation.leftRegular k Z).comp (1 : Unit →* Z)) (Rep.trivial k Unit k).ρ) = ⊥ := by
    rw [Representation.Coinvariants.ker, Submodule.span_eq_bot]
    rintro _ ⟨⟨u, v⟩, rfl⟩
    obtain rfl : u = 1 := rfl
    dsimp only
    rw [map_one, Module.End.one_apply, sub_self]
  let e : Rep.centerInd k G ≃ₗ[k] TensorProduct k (MonoidAlgebra k Z) k :=
    Submodule.quotEquivOfEqBot _ hker
  rw [e.finrank_eq, (TensorProduct.rid k _).finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis Z k), Nat.card_eq_fintype_card]

/-- Degenerate case (rt-def-r-z-g): for a group with trivial centre, `R_{Z_G}` is the trivial
one-dimensional representation: `dim R_{Z_G} = 1` and `Z_G` acts trivially. -/
theorem centerInd_of_subsingleton_center (k : Type u) [Field k] (G : Type u) [Group G]
    [Subsingleton (Subgroup.center G)] :
    Module.finrank k (Rep.centerInd k G) = 1 ∧ (Rep.centerInd k G).ρ = 1 := by
  refine ⟨?_, MonoidHom.ext fun z => ?_⟩
  · rw [finrank_centerInd]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
  · rw [Subsingleton.elim z 1, map_one, MonoidHom.one_apply]

variable {k : Type u} [Field k] {g : Type v} [AddCommGroup g] [Module k g]
  {M : Type w} [AddCommGroup M] [Module k M]

/-- Test (rt-def-clifford-module-m-dr-m-spin): `1 ∈ Λ(𝔤*)` is the vacuum, killed by `i_r(x)`. -/
theorem deRhamContraction_tmul_one (x : g) (m : M) :
    deRhamContraction k g M (ExteriorAlgebra.ι k x) (m ⊗ₜ 1) = 0 := by
  simp [deRhamContraction, spinAction, ← QuadraticMap.Isometry.coe_toLinearMap,
    TensorProduct.liftAux_tmul]

/-- Test (rt-def-clifford-module-m-dr-m-spin): `i_r(x)` contracts a one-form, `ι_x φ = φ(x)`. -/
theorem deRhamContraction_tmul_ι (x : g) (φ : Module.Dual k g) (m : M) :
    deRhamContraction k g M (ExteriorAlgebra.ι k x) (m ⊗ₜ ExteriorAlgebra.ι k φ) =
      m ⊗ₜ algebraMap k (ExteriorAlgebra k (Module.Dual k g)) (φ x) := by
  simp [deRhamContraction, spinAction, ← QuadraticMap.Isometry.coe_toLinearMap,
    TensorProduct.liftAux_tmul]

/-- Test (rt-def-clifford-module-m-dr-m-spin): `i_r*(φ)` is left exterior multiplication. -/
theorem deRhamWedge_tmul (φ : Module.Dual k g) (m : M) (ω : ExteriorAlgebra k (Module.Dual k g)) :
    deRhamWedge k g M (ExteriorAlgebra.ι k φ) (m ⊗ₜ ω) = m ⊗ₜ (ExteriorAlgebra.ι k φ * ω) := by
  simp [deRhamWedge, spinAction, ← QuadraticMap.Isometry.coe_toLinearMap,
    TensorProduct.liftAux_tmul]

/-- Characterisation (rt-def-clifford-module-m-dr-m-spin): `i(a ⊗ x) = a · i_r(x)` on `T(G)`. -/
theorem vectorFieldAction_tmul (O : Type*) [CommRing O] [Algebra k O] [Module O M]
    [IsScalarTower k O M] (a : O) (x : g) (φ : Module.Dual k g) (m : M) :
    vectorFieldAction k g M O (a ⊗ₜ x) (m ⊗ₜ ExteriorAlgebra.ι k φ) =
      (a • m) ⊗ₜ algebraMap k (ExteriorAlgebra k (Module.Dual k g)) (φ x) := by
  simp [vectorFieldAction, deRhamContraction, spinAction, ← QuadraticMap.Isometry.coe_toLinearMap,
    TensorProduct.liftAux_tmul]

end OperRegularGroupoidSanity
