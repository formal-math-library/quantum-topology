import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly
import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly.Sanity
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct MvPolynomial
open HopfAlgebra RelativeAnomalySanity

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.Anomaly

/-- The character `t^n` of `𝔾_m`, a group-like element of `ℚ[ℤ]`. -/
abbrev tpow (n : ℤ) : Gm := AddMonoidAlgebra.single n 1

theorem comul_tpow (n : ℤ) : Coalgebra.comul (R := ℚ) (tpow n) = tpow n ⊗ₜ tpow n := by
  simp [tpow]

theorem counit_tpow (n : ℤ) : Coalgebra.counit (R := ℚ) (tpow n) = 1 := by
  simp [tpow]

theorem scaling_X0 : scaling (X 0) = tpow 1 ⊗ₜ X 0 := by simp [scaling]

theorem scaling_X1 : scaling (X 1) = tpow (-1) ⊗ₜ X 1 := by simp [scaling]

/-- `(Δ ⊗ id) ∘ ρ`, an algebra map. -/
def coassocLeft : R2 →ₐ[ℚ] (Gm ⊗[ℚ] Gm) ⊗[ℚ] R2 :=
  (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ Gm) (AlgHom.id ℚ R2)).comp scaling

/-- `assoc⁻¹ ∘ (id ⊗ ρ) ∘ ρ`, an algebra map. -/
def coassocRight : R2 →ₐ[ℚ] (Gm ⊗[ℚ] Gm) ⊗[ℚ] R2 :=
  (Algebra.TensorProduct.assoc ℚ ℚ ℚ Gm Gm R2).symm.toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℚ Gm) scaling).comp scaling)

theorem coassocLeft_eq_right : coassocLeft = coassocRight := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [coassocLeft, coassocRight, scaling_X0]
  · simp [coassocLeft, coassocRight, scaling_X1]

/-- `(ε ⊗ id) ∘ ρ`, an algebra map. -/
def counitComp : R2 →ₐ[ℚ] R2 :=
  (Algebra.TensorProduct.lid ℚ R2).toAlgHom.comp
    ((Algebra.TensorProduct.map (Bialgebra.counitAlgHom ℚ Gm) (AlgHom.id ℚ R2)).comp scaling)

theorem counitComp_eq_id : counitComp = AlgHom.id ℚ R2 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp [counitComp, scaling_X0]
  · simp [counitComp, scaling_X1]

/-- The `𝔾_m`-variety `T*𝔸¹ = Spec ℚ[x, y]`, `t · (x, y) = (t x, t⁻¹ y)`: the coaction
`x ↦ t ⊗ x`, `y ↦ t⁻¹ ⊗ y`. -/
def scalingComodule : ComoduleAlgebra ℚ Gm R2 where
  coaction := scaling
  coassoc := by
    refine LinearMap.ext fun f => ?_
    exact congrArg (fun φ : R2 →ₐ[ℚ] (Gm ⊗[ℚ] Gm) ⊗[ℚ] R2 => φ f) coassocLeft_eq_right
  counit := by
    refine LinearMap.ext fun f => ?_
    exact congrArg (fun φ : R2 →ₐ[ℚ] R2 => φ f) counitComp_eq_id

/-- Mixed partial derivatives commute. -/
lemma pderiv_comm {σ : Type*} (i j : σ) (f : MvPolynomial σ ℚ) :
    pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : σ) (q : Prop) [Decidable q],
      pderiv m (if q then (1 : MvPolynomial σ ℚ) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- The Darboux Poisson bracket of `T*𝔸¹`, `{x, y} = 1`. -/
def darboux : PoissonAlgebra ℚ R2 where
  bracket := LinearMap.mk₂ ℚ darbouxFun
    (fun f f' g => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f g g' => by simp only [darbouxFun, map_add]; ring)
    (fun c f g => by simp only [darbouxFun, smul_eq_C_mul, pderiv_C_mul]; ring)
  bracket_self f := by simp only [LinearMap.mk₂_apply, darbouxFun]; ring
  leibniz f g h := by simp only [LinearMap.mk₂_apply, darbouxFun, pderiv_mul]; ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply]
    simp only [darbouxFun, pderiv_mul, map_sub, pderiv_comm (σ := Fin 2) 1 0]
    ring

theorem darboux_apply (f g : R2) : darboux.bracket f g = darbouxFun f g := rfl

/-- The Darboux bracket is nondegenerate: `dx ↦ ∂_y`, `dy ↦ -∂_x`. -/
theorem darboux_nondegenerate : darboux.Nondegenerate := by
  classical
  set L := darboux.hamiltonianDerivation.liftKaehlerDifferential
  set s : Fin 2 → R2 := X
  have hs : Algebra.adjoin ℚ (Set.range s) = ⊤ := MvPolynomial.adjoin_range_X
  have hP : ∀ i j,
      darboux.bracket (s i) (s j) = (![![0, 1], ![-1, 0]] : Fin 2 → Fin 2 → R2) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s, darboux_apply, darbouxFun, pderiv_X]
  have hL : ∀ f g, L (KaehlerDifferential.D ℚ R2 f) g = darboux.bracket f g := fun f g => by
    simp only [L, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  have hspan : Submodule.span R2 (Set.range fun i => KaehlerDifferential.D ℚ R2 (s i)) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have hf : f ∈ Algebra.adjoin ℚ (Set.range s) := hs ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  have key : ∀ (c : Fin 2 → R2) j, L (∑ i, c i • KaehlerDifferential.D ℚ R2 (s i)) (s j) =
      ∑ i, c i * darboux.bracket (s i) (s j) := by
    intro c j
    simp only [Fin.sum_univ_two, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply,
      hL, smul_eq_mul]
  refine ⟨(injective_iff_map_eq_zero L).mpr fun ω hω => ?_, fun δ => ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R2).mp
      (hspan ▸ Submodule.mem_top : ω ∈ Submodule.span R2 _)
    have h : ∀ j, ∑ i, c i * darboux.bracket (s i) (s j) = 0 := fun j => by
      rw [← key, hω, Derivation.zero_apply]
    have h0 := h 0
    have h1 := h 1
    simp only [Fin.sum_univ_two, hP] at h0 h1
    simp at h0 h1
    simp [Fin.sum_univ_two, h0, h1]
  · refine ⟨∑ i, ![δ (s 1), -δ (s 0)] i • KaehlerDifferential.D ℚ R2 (s i), ?_⟩
    refine Derivation.ext_of_adjoin_eq_top _ hs ?_
    rintro _ ⟨j, rfl⟩
    rw [key]
    fin_cases j <;> simp [Fin.sum_univ_two, hP]

/-- `Φ_φ = (φ ⊗ id)` followed by `k ⊗ A ≅ A`. -/
abbrev contract {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A]
    [Algebra k A] (φ : H →ₗ[k] k) : H ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A

/-- The product rule for contraction with an `ε`-derivation. -/
theorem contract_mul {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A]
    [Algebra k A] (ξ : tangentAtOne k H) (Y Z : H ⊗[k] A) :
    contract (ξ : H →ₗ[k] k) (Y * Z) = contract Coalgebra.counit Y * contract (ξ : H →ₗ[k] k) Z +
      contract Coalgebra.counit Z * contract (ξ : H →ₗ[k] k) Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | add Y Y' hY hY' => simp only [add_mul, map_add, hY, hY']; ring
  | tmul h a =>
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | add Z Z' hZ hZ' => simp only [mul_add, map_add, hZ, hZ']; ring
    | tmul h' a' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, contract, LinearMap.coe_comp,
        LinearEquiv.coe_coe, Function.comp_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        (mem_tangentAtOne k H).1 ξ.2, Algebra.smul_def, map_add, map_mul]
      ring

/-- The infinitesimal action `f ↦ (ξ ⊗ id) ρ f` of `ξ ∈ Lie 𝔾_m` on `ℚ[x, y]`, a derivation. -/
def actionDerivation (ξ : tangentAtOne ℚ Gm) : Derivation ℚ R2 R2 :=
  Derivation.mk' (contract (ξ : Gm →ₗ[ℚ] ℚ) ∘ₗ scaling.toLinearMap) fun f g => by
    have hε : ∀ f, contract Coalgebra.counit (scaling f) = f := fun f =>
      LinearMap.congr_fun scalingComodule.counit f
    change contract (ξ : Gm →ₗ[ℚ] ℚ) (scaling (f * g)) =
      f • contract (ξ : Gm →ₗ[ℚ] ℚ) (scaling g) + g • contract (ξ : Gm →ₗ[ℚ] ℚ) (scaling f)
    rw [map_mul, contract_mul, hε, hε, smul_eq_mul, smul_eq_mul]

theorem xi_tpow_neg_one (ξ : tangentAtOne ℚ Gm) :
    (ξ : Gm →ₗ[ℚ] ℚ) (tpow (-1)) = -(ξ : Gm →ₗ[ℚ] ℚ) (tpow 1) := by
  have h := (mem_tangentAtOne ℚ Gm).1 ξ.2 (tpow 1) (tpow (-1))
  have h1 : tpow 1 * tpow (-1) = 1 := by
    rw [tpow, tpow, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
      AddMonoidAlgebra.one_def]
  rw [h1, apply_one_eq_zero, counit_tpow, counit_tpow] at h
  linear_combination -h

/-- The comoment map `μ* ξ = ξ(t) · xy` (moment map `μ(x, y) = xy`). -/
def comoment : tangentAtOne ℚ Gm →ₗ[ℚ] R2 where
  toFun ξ := (ξ : Gm →ₗ[ℚ] ℚ) (tpow 1) • (X 0 * X 1)
  map_add' ξ η := by simp [add_smul]
  map_smul' c ξ := by simp [mul_smul]

theorem convBracket_tpow (ξ η : Gm →ₗ[ℚ] ℚ) : convBracket ℚ Gm ξ η (tpow 1) = 0 := by
  simp [convBracket, mul_comm]

/-- The Hamiltonian `𝔾_m`-space `T*𝔸¹ = Spec ℚ[x, y]`: scaling action `(t x, t⁻¹ y)`, Darboux
bracket `{x, y} = 1`, moment map `μ(x, y) = xy`. -/
def scalingHamiltonian : HamiltonianSpace ℚ Gm R2 where
  toComoduleAlgebra := scalingComodule
  poisson := darboux
  nondegenerate := darboux_nondegenerate
  symplectic a b := by
    obtain ⟨M, hρ, hb, -⟩ := exists_hamiltonianSpace_scaling
    have h : M.poisson.bracket = darboux.bracket := LinearMap.ext₂ fun f g => hb f g
    have e := M.symplectic a b
    rw [hρ, h] at e
    exact e
  comoment := comoment
  isMoment ξ f := by
    have e : darboux.hamiltonian (comoment ξ) = -actionDerivation ξ := by
      refine MvPolynomial.derivation_ext fun i => ?_
      fin_cases i
      · simp [actionDerivation, PoissonAlgebra.hamiltonian, comoment, darboux_apply, darbouxFun,
          scaling_X0, pderiv_X]
      · have h : (ξ : Gm →ₗ[ℚ] ℚ) (LaurentPolynomial.T (-1)) =
            -(ξ : Gm →ₗ[ℚ] ℚ) (LaurentPolynomial.T 1) := xi_tpow_neg_one ξ
        simp [actionDerivation, PoissonAlgebra.hamiltonian, comoment, darboux_apply, darbouxFun,
          scaling_X1, pderiv_X, h]
    exact congrArg (fun D : Derivation ℚ R2 R2 => D f) e
  equivariant ξ η ζ h := by
    have hζ : (ζ : Gm →ₗ[ℚ] ℚ) (tpow 1) = 0 := by rw [h]; exact convBracket_tpow _ _
    simp only [comoment, LinearMap.coe_mk, AddHom.coe_mk, hζ, zero_smul, map_smul,
      LinearMap.smul_apply, darboux.bracket_self, smul_zero]
  equivariant_point R _ _ g ξ t h := by
    obtain ⟨M, hρ, -, hc⟩ := exists_hamiltonianSpace_scaling
    have hm : M.comoment = comoment := LinearMap.ext fun η => hc η
    have e := M.equivariant_point R g ξ t h
    rw [hρ, hm] at e
    exact e

theorem scalingHamiltonian_comoment_ne (ξ : tangentAtOne ℚ Gm)
    (hξ : (ξ : Gm →ₗ[ℚ] ℚ) (AddMonoidAlgebra.single 1 1) = 1) :
    scalingHamiltonian.comoment ξ ≠ -(X 0 * X 1) :=
  comoment_ne_neg_xy scalingHamiltonian rfl (fun _ _ => rfl) ξ hξ

namespace SheafModel

open ShriekSheafFormalism

/-- An additive monoid `M` as an additive monoid object of `Type`. -/
instance addMonObjOfAddMonoid (M : Type) [AddMonoid M] : AddMonObj M where
  zero := ↾fun _ => 0
  add := ↾fun p => p.1 + p.2
  zero_add := by ext ⟨_, x⟩; exact zero_add x
  add_zero := by ext ⟨x, _⟩; exact add_zero x
  add_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.add_assoc x y z

/-- An object of the model over `X`: a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by simp) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on finite sets (sheaf–function dictionary):
`D(X)` is degrees and trace functions, `⊗` adds degrees and multiplies functions, `f^*`
precomposes, `f_!` sums over the fibres. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))

/-- The additive character `ψ(x) = (−1)^x` of `𝔽₂`. -/
def psi : Fin 2 → ℚ := fun x => if x = 0 then 1 else -1

theorem psi_add (a b : Fin 2) : psi (a + b) = psi a * psi b := by
  fin_cases a <;> fin_cases b
  all_goals norm_num [psi]
  all_goals rfl

/-- The Artin–Schreier sheaf `L_ψ` on `G_a = 𝔽₂` in the model. -/
def psiSheaf : model.NontrivialCharacterSheaf (Fin 2) where
  obj := (⟨(1, psi)⟩ : Discrete _)
  addIso := eqToIso (Discrete.ext (Prod.ext (mul_one 1).symm (funext fun p =>
    show psi (p.1 + p.2) = psi p.1 * psi p.2 from psi_add p.1 p.2)))
  zeroIso := eqToIso (Discrete.ext (Prod.ext rfl (funext fun _ => rfl)))
  nontrivial := ⟨fun e => by
    have h := congrFun (congrArg _root_.Prod.snd (Discrete.eq_of_hom e.hom)) 1
    change psi 1 = 1 at h
    norm_num [psi] at h⟩

/-- The projection `π = pr₁ : 𝔽₂ × 𝔽₂ → 𝔽₂`. -/
def proj : Fin 2 ⊗ Fin 2 ⟶ Fin 2 := ↾fun p => p.1

/-- The twisting `ev(x, a) = xa`. -/
def ev : Fin 2 ⊗ Fin 2 ⟶ Fin 2 := ↾fun p => p.1 * p.2

/-- The period sheaf `2 δ₀` on `𝔽₂`, in degree `0`. -/
def periodSheaf : model.D (Fin 2) := (⟨(1, fun x => if x = 0 then 2 else 0)⟩ : Discrete _)

theorem pushShriek_pull_psi :
    (model.pushShriek proj).obj ((model.pull ev).obj psiSheaf.obj) = periodSheaf := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  change ∑ᶠ p ∈ {p : Fin 2 × Fin 2 | p.1 = y}, psi (p.1 * p.2) = if y = 0 then 2 else 0
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  fin_cases y <;> norm_num [Fin.sum_univ_two, Set.indicator, psi]

end SheafModel

open RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.Anomaly.SheafModel in
/-- A twisted polarization datum over `Bun_G = 𝔽₂` with `G_a = 𝔽₂`, in the category of types:
`Bun_G^X = 𝔽₂ × 𝔽₂`, `π = pr₁`, `ev(x, a) = xa` (the pairing). In the function-level sheaf
formalism its period sheaf `π_!ev^*L_ψ`, `ψ(x) = (-1)^x`, is `2 δ₀`
(`pairingQuantization_periodSheaf`). -/
def pairingQuantization : TwistedPolarization (Fin 2) (Fin 2) where
  BunGX := Fin 2 ⊗ Fin 2
  proj := proj
  ev := ev

open RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.Anomaly.SheafModel in
/-- The period sheaf of `pairingQuantization` is `2 δ₀`. -/
theorem pairingQuantization_periodSheaf :
    pairingQuantization.periodSheaf model psiSheaf = periodSheaf :=
  pushShriek_pull_psi

end RT.Witnesses.RepresentationTheory.GeometricLanglands.Relative.Anomaly
