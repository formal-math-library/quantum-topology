import Canon.RepresentationTheory.Endoscopy.Stabilization.Conjugacy
import Canon.RepresentationTheory.Endoscopy.Kappa.Sanity
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Instances.ZMod

universe u

open CategoryTheory Multiplicative

noncomputable section

namespace StabilizationConjugacySanity

/-- The group `ℤ/2 = {1, s}`, written multiplicatively. -/
abbrev C2 := Multiplicative (ZMod 2)

theorem c2_cases : ∀ σ : C2, σ = 1 ∨ σ = ofAdd 1 := by decide

theorem c2_ne : (ofAdd 1 : C2) ≠ 1 := by decide

theorem c2_sq : (ofAdd 1 : C2) * ofAdd 1 = 1 := by decide

/-- The action of `ℤ/2` through an involution `θ`. -/
def involutionHom {A : Type*} [Group A] (θ : MulAut A) (hθ : θ * θ = 1) : C2 →* MulAut A where
  toFun σ := if σ = 1 then 1 else θ
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases c2_cases a with rfl | rfl <;> rcases c2_cases b with rfl | rfl <;>
      simp only [c2_sq, c2_ne, mul_one, one_mul, hθ, ↓reduceIte]

theorem involutionHom_one {A : Type*} [Group A] (θ : MulAut A) (hθ : θ * θ = 1) (x : A) :
    involutionHom θ hθ 1 x = x := by
  rw [map_one]; rfl

theorem involutionHom_gen {A : Type*} [Group A] (θ : MulAut A) (hθ : θ * θ = 1) (x : A) :
    involutionHom θ hθ (ofAdd 1) x = θ x := by
  simp only [involutionHom, MonoidHom.coe_mk, OneHom.coe_mk, c2_ne, ↓reduceIte]

theorem bot_fixes : ∀ t ∈ (⊥ : Subgroup ℚˣ), ∀ X ∈ (Set.univ : Set ℚ), t • X = X := by
  intro t ht X _; rw [Subgroup.mem_bot.1 ht, one_smul]

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def swapV4 : MulAut V4 := AddEquiv.toMultiplicative (AddEquiv.prodComm)

theorem swapV4_sq : swapV4 * swapV4 = 1 := MulEquiv.ext fun _ => rfl

def diagV4 : Subgroup V4 where
  carrier := {x | x = 1 ∨ x = ofAdd (1, 1)}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    change a = 1 ∨ a = ofAdd (1, 1) at ha; change b = 1 ∨ b = ofAdd (1, 1) at hb
    change a * b = 1 ∨ a * b = ofAdd (1, 1); revert a b; decide
  inv_mem' {a} ha := by
    change a = 1 ∨ a = ofAdd (1, 1) at ha; change a⁻¹ = 1 ∨ a⁻¹ = ofAdd (1, 1); revert a; decide

theorem swapV4_diag (σ : C2) : involutionHom swapV4 swapV4_sq σ (ofAdd (1, 1)) = ofAdd (1, 1) := by
  rcases c2_cases σ with rfl | rfl
  · exact involutionHom_one _ _ _
  · rw [involutionHom_gen]; rfl

/-- The cocycle `t(1) = 1`, `t(s) = d = (1, 1)`, valued in the diagonal. -/
def tFun (σ : C2) : V4 := if σ = 1 then 1 else ofAdd (1, 1)

theorem tFun_mem : tFun ∈ GaloisCohomology.cocycles (involutionHom swapV4 swapV4_sq) diagV4 := by
  refine ⟨IsLocallyConstant.of_discrete _, fun σ => ?_, fun σ τ => ?_⟩
  · change tFun σ = 1 ∨ tFun σ = ofAdd (1, 1)
    rcases c2_cases σ with rfl | rfl <;> decide
  · rcases c2_cases σ with rfl | rfl
    · rw [involutionHom_one]; rcases c2_cases τ with rfl | rfl <;> decide
    · rw [involutionHom_gen]; rcases c2_cases τ with rfl | rfl <;> decide

theorem one_mem_cocycles_diag : (1 : C2 → V4) ∈
    GaloisCohomology.cocycles (involutionHom swapV4 swapV4_sq) diagV4 :=
  ⟨IsLocallyConstant.of_discrete _, fun _ => diagV4.one_mem, fun σ τ => by
    simp only [Pi.one_apply, map_one, mul_one]⟩

abbrev Z4 := Multiplicative (ZMod 4)

def invZ4 : MulAut Z4 := MulEquiv.inv Z4

theorem invZ4_sq : invZ4 * invZ4 = 1 := MulEquiv.ext fun x => inv_inv x

def twoZ4 : Subgroup Z4 where
  carrier := {x | x = 1 ∨ x = ofAdd 2}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    change a = 1 ∨ a = ofAdd 2 at ha; change b = 1 ∨ b = ofAdd 2 at hb
    change a * b = 1 ∨ a * b = ofAdd 2; revert a b; decide
  inv_mem' {a} ha := by
    change a = 1 ∨ a = ofAdd 2 at ha; change a⁻¹ = 1 ∨ a⁻¹ = ofAdd 2; revert a; decide

theorem invZ4_apply (σ : C2) (x : Z4) :
    involutionHom invZ4 invZ4_sq σ x = if σ = 1 then x else x⁻¹ := by
  rcases c2_cases σ with rfl | rfl
  · rw [involutionHom_one, if_pos rfl]
  · rw [involutionHom_gen, if_neg c2_ne]; rfl

theorem z4_key : ∀ x z : Z4, (z = 1 ∨ z = ofAdd 2) → x⁻¹ * x⁻¹ = z⁻¹ * z⁻¹ →
    x = 1 ∨ x = ofAdd 2 := by decide

theorem z4_sq_mem : ∀ x : Z4, x⁻¹ * x⁻¹ = 1 ∨ x⁻¹ * x⁻¹ = ofAdd 2 := by decide

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Test object: the diagonal Cartan subalgebra `𝔱 ⊆ 𝔤𝔩₂(ℚ)`. -/
def diagT : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {a} ha := ⟨by simp [ha.1], by simp [ha.2]⟩
  lie_mem' {a b} ha hb := ⟨by simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1],
    by simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, ha.2, hb.2]⟩

/-- Test object: the off-diagonal entries, `𝔤𝔩₂ → ℚ²`, with kernel `𝔱`. -/
def offDiag : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun M := ![M 0 1, M 1 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

theorem offDiag_surjective : Function.Surjective offDiag := fun w =>
  ⟨!![0, w 0; w 1, 0], by ext i; fin_cases i <;> simp [offDiag]⟩

theorem ker_offDiag : LinearMap.ker offDiag = diagT.toSubmodule := by
  ext M
  change ![M 0 1, M 1 0] = 0 ↔ (M 0 1 = 0 ∧ M 1 0 = 0)
  refine ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => ?_⟩
  ext i; fin_cases i <;> simp [h.1, h.2]

/-- `𝔤𝔩₂/𝔱 ≅ ℚ²` through the off-diagonal entries. -/
def quotDiagEquiv : (Matrix (Fin 2) (Fin 2) ℚ ⧸ diagT.toSubmodule) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  (Submodule.quotEquivOfEq _ _ ker_offDiag.symm).trans
    (offDiag.quotKerEquivOfSurjective offDiag_surjective)

theorem diag_mem (a b : ℚ) : Matrix.diagonal ![a, b] ∈ diagT :=
  ⟨Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_ne _ (by decide)⟩

/-- `ℤ` with the trivial action of `ℤ/2` is a discrete module. -/
theorem isDiscrete_trivialZ : (Rep.trivial ℤ C2 ℤ).IsDiscrete := by
  let _ : TopologicalSpace ℤ := ⊥
  exact continuous_snd

/-- `H¹(ℤ/2, ℤ) = Hom(ℤ/2, ℤ) = 0` (trivial action, continuous cochains): a cocycle `x` has
`x(1) = 0` and `2 x(s) = x(s²) = 0`. -/
theorem cohomology_one_trivialZ_subsingleton :
    Subsingleton (DiscreteRep.cohomology
      (⟨Rep.trivial ℤ C2 ℤ, isDiscrete_trivialZ⟩ : DiscreteRep ℤ C2) 1) := by
  let A := Rep.trivial ℤ C2 ℤ
  let _ : TopologicalSpace A := ⊥
  have _ : DiscreteTopology A := ⟨rfl⟩
  have _ : ContinuousConstSMul ℤ A := ⟨fun _ => continuous_of_discreteTopology⟩
  let K := ContinuousCohomology.inhomogeneousCochains A isDiscrete_trivialZ
  have hex : K.ExactAt 1 := by
    rw [HomologicalComplex.exactAt_iff' K 0 1 2 (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro (x : C(Fin 1 → C2, A)) hx
    refine ⟨0, ?_⟩
    have hd : ∀ g h : C2, (_root_.inhomogeneousCochains.d A 1).hom (⇑x) ![g, h] = 0 := fun g h =>
      congrArg (fun c : C(Fin 2 → C2, A) => c ![g, h]) hx
    have e : ∀ g h : C2, x ![h] - x ![g * h] + x ![g] = 0 := fun g h => by
      have e1 : (fun i : Fin 1 => (![g, h] : Fin 2 → C2) i.succ) = ![h] := by
        funext i; fin_cases i; rfl
      have e2 : Fin.contractNth 0 (· * ·) (![g, h] : Fin 2 → C2) = ![g * h] := by
        funext i; fin_cases i; rfl
      have e3 : Fin.contractNth 1 (· * ·) (![g, h] : Fin 2 → C2) = ![g] := by
        funext i; fin_cases i; rfl
      have := hd g h
      rw [_root_.inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two, e1, e2, e3] at this
      simpa [sub_eq_add_neg, add_assoc] using this
    have h1 : x ![1] = 0 := by simpa using e 1 1
    have hs : x ![ofAdd 1] = 0 := by
      have := e (ofAdd 1) (ofAdd 1)
      rw [c2_sq, h1, sub_zero] at this
      have key : ∀ n : ℤ, n + n = 0 → n = 0 := by omega
      exact key _ this
    rw [map_zero]
    refine (ContinuousMap.ext fun g => ?_ : (0 : C(Fin 1 → C2, A)) = x)
    obtain ⟨σ, rfl⟩ : ∃ σ : C2, g = ![σ] := ⟨g 0, by ext i; fin_cases i; rfl⟩
    rcases c2_cases σ with rfl | rfl
    · exact h1.symm
    · exact hs.symm
  exact ModuleCat.isZero_iff_subsingleton.1 ((K.exactAt_iff_isZero_homology 1).1 hex)

/-- A unit of `k[ℤ] = k[t, t⁻¹]` (`k` a field) is a monomial `c tⁿ`: with `TwoUniqueProds ℤ`, two
supports with more than one product would give two distinct unique products, both equal to `1`. -/
theorem eq_single_of_mul_eq_one {k : Type u} [Field k]
    {x y : MonoidAlgebra k (Multiplicative ℤ)} (hxy : x * y = 1) :
    ∃ g, x = MonoidAlgebra.single g (x.coeff g) := by
  classical
  have hne : ∀ z : MonoidAlgebra k (Multiplicative ℤ), IsUnit z → z.coeff.support.Nonempty :=
    fun z hz => Finsupp.support_nonempty_iff.2 fun h =>
      hz.ne_zero (MonoidAlgebra.coeff_injective (h.trans rfl))
  have hS := hne x (IsUnit.of_mul_eq_one y hxy)
  have hT := hne y (IsUnit.of_mul_eq_one x ((mul_comm y x).trans hxy))
  have key : ∀ a ∈ x.coeff.support, ∀ b ∈ y.coeff.support,
      UniqueMul x.coeff.support y.coeff.support a b → a * b = 1 := by
    intro a ha b hb hu
    have h := MonoidAlgebra.coeff_mul_mul_of_uniqueMul hu
    rw [hxy] at h
    by_contra hab
    rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hab] at h
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha) (Finsupp.mem_support_iff.1 hb) h.symm
  have hcard : x.coeff.support.card * y.coeff.support.card ≤ 1 := by
    by_contra hlt
    obtain ⟨p1, hp1, p2, hp2, hne12, hu1, hu2⟩ :=
      TwoUniqueProds.uniqueMul_of_one_lt_card (not_le.1 hlt)
    rw [Finset.mem_product] at hp1 hp2
    have e1 := key _ hp1.1 _ hp1.2 hu1
    have e2 := key _ hp2.1 _ hp2.2 hu2
    exact hne12 (Prod.ext (hu1 hp2.1 hp2.2 (e2.trans e1.symm)).1.symm
      (hu1 hp2.1 hp2.2 (e2.trans e1.symm)).2.symm)
  have h1 : x.coeff.support.card = 1 := by
    have := hS.card_pos; have := hT.card_pos; nlinarith
  obtain ⟨g, hg⟩ := Finset.card_eq_one.1 h1
  refine ⟨g, MonoidAlgebra.coeff_injective ?_⟩
  rw [MonoidAlgebra.coeff_single]
  exact Finsupp.ext fun h => by
    by_cases hh : h = g
    · subst hh; rw [Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hh]
      exact Finsupp.notMem_support_iff.1 fun hm => hh (Finset.mem_singleton.1 (hg ▸ hm))

open AlgebraicGeometry.AffineGroupScheme in
/-- The characters of `𝔾_m` over a field are `t ↦ tⁿ` (on `k`-points): by Yoneda `χ` is the unit
`u = χ(t)` of `k[t, t⁻¹]`, a monomial `c tⁿ` (`eq_single_of_mul_eq_one`), and `χ(1) = 1` gives
`c = 1`. -/
theorem multiplicativeGroup_app_eq_zpow {k : Type u} [Field k]
    (χ : multiplicativeGroup k ⟶ multiplicativeGroup k) :
    ∃ n : ℤ, ∀ a : (multiplicativeGroup k).obj (.of k k), (χ.app (.of k k)).hom a = a ^ n := by
  let E := multiplicativeGroupCorepresentableBy k
  let K := CommAlgCat.of k (MonoidAlgebra k (Multiplicative ℤ))
  let u : (MonoidAlgebra k (Multiplicative ℤ))ˣ := (χ.app K).hom (E.homEquiv (𝟙 K))
  obtain ⟨g, hg⟩ := eq_single_of_mul_eq_one u.mul_inv
  have hval : ∀ a : (multiplicativeGroup k).obj (.of k k),
      Units.val (α := k) ((χ.app (.of k k)).hom a) =
      (u : MonoidAlgebra k (Multiplicative ℤ)).coeff g *
        (Units.val (α := k) a) ^ (Multiplicative.toAdd g) := by
    intro a
    let φ : K ⟶ CommAlgCat.of k k := (E.homEquiv (Y := CommAlgCat.of k k)).symm a
    have h1 : a = E.homEquiv (𝟙 K ≫ φ) := by
      rw [Category.id_comp, Equiv.apply_symm_apply]
    rw [E.homEquiv_comp] at h1
    have h2 := congrArg
      (fun f : (multiplicativeGroup k).obj K ⟶ (multiplicativeGroup k).obj (.of k k) =>
        Units.val (α := k) (f.hom (E.homEquiv (𝟙 K)))) (χ.naturality φ)
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at h2
    nth_rewrite 1 [h1]
    change Units.val (α := k) ((χ.app (.of k k)).hom ((multiplicativeGroup k).map φ |>.hom _)) = _
    rw [h2]
    change φ.hom (u : MonoidAlgebra k (Multiplicative ℤ)) = _
    generalize (u : MonoidAlgebra k (Multiplicative ℤ)).coeff g = c at hg ⊢
    rw [hg]
    change MonoidAlgebra.lift k k (Multiplicative ℤ)
      ((Units.coeHom k).comp (zpowersHom kˣ a)) (MonoidAlgebra.single g c) = _
    rw [MonoidAlgebra.lift_single, smul_eq_mul]
    congr 1
    exact Units.val_zpow_eq_zpow_val _ _
  have hc := hval 1
  rw [map_one] at hc
  change ((1 : kˣ) : k) = _ * ((1 : kˣ) : k) ^ _ at hc
  rw [Units.val_one, one_zpow, mul_one] at hc
  refine ⟨Multiplicative.toAdd g, fun a => Units.ext ?_⟩
  rw [hval a, ← hc, one_mul]
  exact (Units.val_zpow_eq_zpow_val _ _).symm

/-- `{x ∈ kˣ | v(x - 1) < 1}` is closed under integer powers. -/
theorem val_zpow_sub_one_lt {k : Type u} [Field k] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation k Γ₀) (x : kˣ) (hx : v ((x : k) - 1) < 1)
    (n : ℤ) : v (((x ^ n : kˣ) : k) - 1) < 1 := by
  let S : Subgroup kˣ :=
    { carrier := {y | v ((y : k) - 1) < 1}
      one_mem' := by
        show v (((1 : kˣ) : k) - 1) < 1
        rw [Units.val_one, sub_self, map_zero]; exact zero_lt_one
      mul_mem' := fun {a b} (ha : v ((a : k) - 1) < 1) (hb : v ((b : k) - 1) < 1) => by
        show v (((a * b : kˣ) : k) - 1) < 1
        have h1 := v.map_one_add_of_lt ha
        rw [add_sub_cancel] at h1
        rw [Units.val_mul, show (a : k) * b - 1 = a * (b - 1) + (a - 1) by ring]
        refine v.map_add_lt ?_ ha
        rwa [map_mul, h1, one_mul]
      inv_mem' := fun {a} (ha : v ((a : k) - 1) < 1) => by
        show v (((a⁻¹ : kˣ) : k) - 1) < 1
        have h1 := v.map_one_add_of_lt ha
        rw [add_sub_cancel] at h1
        rw [Units.val_inv_eq_inv_val, show (a : k)⁻¹ - 1 = -((a : k)⁻¹ * (a - 1)) by
          rw [mul_sub, inv_mul_cancel₀ a.ne_zero, mul_one, neg_sub], Valuation.map_neg, map_mul,
          map_inv₀, h1, inv_one, one_mul]
        exact ha }
  exact S.zpow_mem hx n

section Beta

variable {G L : Type*} [Group G] [MulAction G L]

/-- `β(1, X) = X`. -/
theorem cosetConjMap_one (T : Subgroup G) (𝔱 : Set L) (h : ∀ t ∈ T, ∀ X ∈ 𝔱, t • X = X) (X : 𝔱) :
    T.cosetConjMap 𝔱 h (Quotient.mk'' 1, X) = X := by
  show (1 : G)⁻¹ • (X : L) = X; rw [inv_one, one_smul]

/-- Characterisation: `β` is `G`-equivariant, `β(Tgk, X) = k⁻¹ • β(Tg, X)`. -/
theorem cosetConjMap_mul (T : Subgroup G) (𝔱 : Set L) (h : ∀ t ∈ T, ∀ X ∈ 𝔱, t • X = X)
    (g k : G) (X : 𝔱) :
    T.cosetConjMap 𝔱 h (Quotient.mk'' (g * k), X) =
      k⁻¹ • T.cosetConjMap 𝔱 h (Quotient.mk'' g, X) := by
  show (g * k)⁻¹ • (X : L) = k⁻¹ • g⁻¹ • (X : L); rw [mul_inv_rev, mul_smul]

end Beta

/-- For `ℚˣ` acting on `ℚ`, `β(T·2, 1) = 2⁻¹ · 1 = 1/2`. -/
theorem cosetConjMap_two : (⊥ : Subgroup ℚˣ).cosetConjMap Set.univ bot_fixes
    (Quotient.mk'' (Units.mk0 2 two_ne_zero), ⟨1, trivial⟩) = 1 / 2 := by
  show ((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) • (1 : ℚ) = 1 / 2
  rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, mul_one, one_div]

/-- Agreement with `LinearMap.det`: `D(diag(a, b))` is the determinant of `diag(a - b, b - a)`
acting on `ℚ² ≅ 𝔤𝔩₂/𝔱` (not of `ad X` on all of `𝔤𝔩₂`, which is `0`). -/
theorem weylDiscriminant_diag (a b : ℚ) :
    diagT.weylDiscriminant ⟨_, diag_mem a b⟩ =
      LinearMap.det (Matrix.toLin' (Matrix.diagonal ![a - b, b - a])) := by
  unfold LieSubalgebra.weylDiscriminant
  rw [← LinearMap.det_conj _ quotDiagEquiv]
  congr 1
  refine LinearMap.ext fun w => ?_
  obtain ⟨q, rfl⟩ := quotDiagEquiv.surjective w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  erw [Submodule.mapQ_apply]
  simp only [quotDiagEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  ext i
  fin_cases i <;> simp [offDiag, Matrix.mulVec_diagonal, Ring.lie_def, Matrix.mul_apply,
    Matrix.diagonal_apply] <;> ring

/-- `D(diag(a, b)) = (a - b)(b - a) = -(a - b)²`. -/
theorem weylDiscriminant_diag_eq (a b : ℚ) :
    diagT.weylDiscriminant ⟨_, diag_mem a b⟩ = -(a - b) ^ 2 := by
  rw [weylDiscriminant_diag, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two]
  show (a - b) * (b - a) = _
  ring

/-- Test (catalogue): a central `X = a · 1` has `D(X) = 0`, `𝔤/𝔱` being nonzero. -/
theorem weylDiscriminant_central (a : ℚ) : diagT.weylDiscriminant ⟨_, diag_mem a a⟩ = 0 := by
  rw [weylDiscriminant_diag_eq]; ring

section DE

open GaloisCohomology

variable {Γ 𝒢 : Type*} [Group Γ] [TopologicalSpace Γ] [Group 𝒢] (ρ : Γ →* MulAut 𝒢)

/-- Degenerate case `T = G`: `D(G) = ker(H¹(k, G) → H¹(k, G))` is the base point alone. -/
theorem kernelToGroup_top_subsingleton (x y : H1 ρ ⊤) (hx : x ∈ kernelToGroup ρ ⊤)
    (hy : y ∈ kernelToGroup ρ ⊤) : x = y := by
  have key : ∀ z : H1 ρ ⊤, H1.map ρ (le_top : (⊤ : Subgroup 𝒢) ≤ ⊤) z = z :=
    fun z => Quotient.inductionOn z fun _ => rfl
  rw [← key x, ← key y]; exact Eq.trans hx (Eq.symm hy)

/-- Characterisation: the cocycle `t(σ) = g σ(g)⁻¹` of `γ = g⁻¹ δ g`, valued in `T`, lies in
`D(T)`. -/
theorem coboundary_mem_kernelToGroup (T : Subgroup 𝒢) (g : 𝒢)
    (ht : (fun σ => g * (ρ σ g)⁻¹) ∈ cocycles ρ T) :
    Quotient.mk _ ⟨_, ht⟩ ∈ kernelToGroup ρ T :=
  Quotient.sound ⟨g, trivial, fun σ => by show (1 : 𝒢) = g⁻¹ * (g * (ρ σ g)⁻¹) * ρ σ g; group⟩

/-- Degenerate case `G_sc = G`, `π = id`: `E(T) = H¹(k, T)`. -/
theorem imageFromSimplyConnected_id (T : Subgroup 𝒢) (x : H1 ρ T) :
    x ∈ imageFromSimplyConnected ρ (ρsc := ρ) (MonoidHom.id 𝒢) (fun _ _ => rfl) T :=
  Quotient.inductionOn x fun c => ⟨Quotient.mk _ c, rfl⟩

end DE

/-- In the swap example the class of `t` is nontrivial in `H¹(Γ, T)`. -/
theorem tClass_ne_one : (Quotient.mk _ ⟨tFun, tFun_mem⟩ :
    GaloisCohomology.H1 (involutionHom swapV4 swapV4_sq) diagV4) ≠
      Quotient.mk _ ⟨1, one_mem_cocycles_diag⟩ := by
  intro h
  obtain ⟨a, ha, e⟩ := Quotient.exact h
  have e1 := e (ofAdd 1)
  rcases ha with rfl | rfl <;> rw [involutionHom_gen] at e1 <;> revert e1 <;> decide

/-- The nontrivial class `t` lies in `D(T)`: `t(σ) = g σ(g)⁻¹` for `g = (1, 0) ∈ G(k̄)`. -/
theorem tClass_mem_kernelToGroup : (Quotient.mk _ ⟨tFun, tFun_mem⟩ :
    GaloisCohomology.H1 (involutionHom swapV4 swapV4_sq) diagV4) ∈
      GaloisCohomology.kernelToGroup (involutionHom swapV4 swapV4_sq) diagV4 :=
  Quotient.sound ⟨ofAdd (1, 0), trivial, fun σ => by
    rcases c2_cases σ with rfl | rfl
    · rw [involutionHom_one]; decide
    · rw [involutionHom_gen]; decide⟩

/-- With `π = id`, the nontrivial class `t` lies in `E(T)`. -/
theorem tClass_mem_imageFromSimplyConnected : (Quotient.mk _ ⟨tFun, tFun_mem⟩ :
    GaloisCohomology.H1 (involutionHom swapV4 swapV4_sq) diagV4) ∈
      GaloisCohomology.imageFromSimplyConnected _ (ρsc := involutionHom swapV4 swapV4_sq)
        (MonoidHom.id V4) (fun _ _ => rfl) diagV4 :=
  imageFromSimplyConnected_id _ diagV4 _

/-- Non-instance: with `π = 1` every pushed-forward cocycle is `1`, so `E(T)` is the base point
alone and the nontrivial class `t` is not in it (`E(T)` is a proper subset of `H¹(k, T)`). -/
theorem tClass_not_mem_imageFromSimplyConnected_one : (Quotient.mk _ ⟨tFun, tFun_mem⟩ :
    GaloisCohomology.H1 (involutionHom swapV4 swapV4_sq) diagV4) ∉
      GaloisCohomology.imageFromSimplyConnected _ (ρsc := involutionHom swapV4 swapV4_sq)
        (1 : V4 →* V4) (fun σ _ => (map_one (involutionHom swapV4 swapV4_sq σ)).symm) diagV4 := by
  rintro ⟨y, hy⟩
  induction y using Quotient.inductionOn with
  | h c => exact tClass_ne_one (hy.symm.trans rfl)

/-- Test object: `ℤ → ℤ ⊕ ℤ`, `a ↦ (a, a)`. -/
abbrev locZ : Fin 2 → ℤ →ₗ[ℤ] ℤ := fun _ => LinearMap.id

/-- `(1, 0)` is not a diagonal image, so it is nonzero in `coker(ℤ → ℤ²) ≅ ℤ`. -/
theorem diagonalCoker_single_ne_zero :
    (Submodule.Quotient.mk (DirectSum.of (fun _ : Fin 2 => ℤ) 0 1) :
      DirectSum.diagonalCoker locZ) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
  rintro ⟨a, ha⟩
  have h0 : a = 1 := by
    have := congrFun ha 0
    rwa [LinearMap.pi_apply, DirectSum.coeFnLinearMap_apply, DirectSum.of_eq_same] at this
  have h1 : a = 0 := by
    have := congrFun ha 1
    rwa [LinearMap.pi_apply, DirectSum.coeFnLinearMap_apply,
      DirectSum.of_eq_of_ne _ _ _ (by decide)] at this
  omega

/-- The diagonal `(1, 1)` is zero in the cokernel. -/
theorem diagonalCoker_diag_eq_zero :
    (Submodule.Quotient.mk (DirectSum.of (fun _ : Fin 2 => ℤ) 0 1 + DirectSum.of _ 1 1) :
      DirectSum.diagonalCoker locZ) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
  refine ⟨1, funext fun i => ?_⟩
  fin_cases i
  · show (1 : ℤ) =
      ((DirectSum.of (fun _ : Fin 2 => ℤ) 0 1 + DirectSum.of _ 1 1 :
        DirectSum (Fin 2) fun _ => ℤ)) 0
    rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide),
      add_zero]
  · show (1 : ℤ) =
      ((DirectSum.of (fun _ : Fin 2 => ℤ) 0 1 + DirectSum.of _ 1 1 :
        DirectSum (Fin 2) fun _ => ℤ)) 1
    rw [DirectSum.add_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide),
      zero_add]

/-- Characterisation: `x` is zero in `coker(A → ⊕_v B_v)` iff it is the localisation of one
`a ∈ A`, i.e. `loc_v a = x_v` for every `v`. -/
theorem diagonalCoker_mk_eq_zero_iff {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    {B : V → Type*} [∀ v, AddCommGroup (B v)] [∀ v, Module R (B v)] (loc : ∀ v, A →ₗ[R] B v)
    (x : DirectSum V B) :
    (Submodule.Quotient.mk x : DirectSum.diagonalCoker loc) = 0 ↔ ∃ a, ∀ v, loc v a = x v := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, LinearMap.mem_range]
  exact exists_congr fun a => funext_iff

section Coker

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {V : Type*}
  {Γv : V → Type} [∀ v, Group (Γv v)] [∀ v, TopologicalSpace (Γv v)]
  [∀ v, IsTopologicalGroup (Γv v)] (M : DiscreteRep ℤ Γ) (Mv : ∀ v, DiscreteRep ℤ (Γv v))
  (f : ∀ v, Γv v →ₜ* Γ) (φ : ∀ v, Rep.res (f v).toMonoidHom M.obj ⟶ (Mv v).obj)

/-- Degenerate case: with no places, `coker¹(F, T) = 0`. -/
theorem cokerOne_subsingleton_of_isEmpty [IsEmpty V] :
    Subsingleton (GaloisCohomology.cokerOne M Mv f φ) :=
  ⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
    congrArg (Quot.mk _) (DFinsupp.ext fun v => isEmptyElim v)⟩

/-- Characterisation: a family `x ∈ ⊕_v H¹(F_v, T)` is zero in `coker¹(F, T)` iff it is the
localisation of one global class of `H¹(F, T)`. `Quot.mk _ x` is `Submodule.Quotient.mk x`
unfolded: it is `diagonalCoker_mk_eq_zero_iff` with `R := ℤ` found by unification (synthesising
`Module ℤ (⨁ v, H¹)` would give `AddCommGroup.toIntModule`, not the `ModuleCat` structure). -/
theorem cokerOne_mk_eq_zero_iff (x : DirectSum V fun v => DiscreteRep.cohomology (Mv v) 1) :
    @Eq (GaloisCohomology.cokerOne M Mv f φ) (Quot.mk _ x) 0 ↔
      ∃ a, ∀ v, (DiscreteRep.cohomologyMap (f v) (φ v) 1).hom a = x v :=
  diagonalCoker_mk_eq_zero_iff _ x

end Coker

/-- Test (degree one): one place with `Γ_v = ℤ/2` and `T(F̄_v) = ℤ` with trivial action, any
global `Γ`, `M`, `f`, `φ`: `coker¹ = 0`, since `H¹(ℤ/2, ℤ) = Hom(ℤ/2, ℤ) = 0`. In degree two it is
not (`H²(ℤ/2, ℤ) = ℤ/2`, e.g. for `Γ = 1`). -/
theorem cokerOne_trivialZ_subsingleton {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (M : DiscreteRep ℤ Γ) (f : Unit → C2 →ₜ* Γ)
    (φ : ∀ v, Rep.res (f v).toMonoidHom M.obj ⟶ Rep.trivial ℤ C2 ℤ) :
    Subsingleton (GaloisCohomology.cokerOne M
      (fun _ => (⟨Rep.trivial ℤ C2 ℤ, isDiscrete_trivialZ⟩ : DiscreteRep ℤ C2)) f φ) :=
  have := cohomology_one_trivialZ_subsingleton
  ⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ =>
    congrArg (Quot.mk _) (DFinsupp.ext fun _ => Subsingleton.elim _ _)⟩

/-- `x⁻¹ σ(x)` for `x = 1 ∈ ℤ/4` and `σ` the inversion is `-2 = 2`. -/
theorem dualCoboundary_gen :
    Endoscopy.dualCoboundary (involutionHom invZ4 invZ4_sq) (ofAdd 1) (ofAdd 1) = ofAdd 2 := by
  show (ofAdd 1 : Z4)⁻¹ * involutionHom invZ4 invZ4_sq (ofAdd 1) (ofAdd 1) = ofAdd 2
  rw [invZ4_apply, if_neg c2_ne]; decide

/-- Agreement with `Subgroup.map`: `(T̂/Z)^Γ` is all of `T̂/Z` (the image of `⊤`), though
only `Z` is fixed in `T̂`: `1 ∈ ℤ/4` is not fixed but `x⁻¹ σ(x) = 2 ∈ Z`. -/
theorem fixedQuotient_eq :
    Endoscopy.fixedQuotient (involutionHom invZ4 invZ4_sq) twoZ4 =
      Subgroup.map (QuotientGroup.mk' twoZ4) ⊤ := by
  refine le_antisymm (fun y _ => ?_) (Subgroup.map_le_iff_le_comap.2 fun x _ => ?_)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨x, trivial, rfl⟩
  · refine ⟨x, fun σ _ => ?_, rfl⟩
    show x⁻¹ * involutionHom invZ4 invZ4_sq σ x ∈ twoZ4
    rw [invZ4_apply]
    split_ifs
    · exact Or.inl (inv_mul_cancel x)
    · exact z4_sq_mem x

/-- Agreement with `Subgroup.map`: `K(T/F_v) = 1` (the image of `⊥`) in the `ℤ/4`
example: `x̄ = 1̄` is fixed but its class `σ ↦ 2` in `H¹(Γ, Z)` is not a coboundary. -/
theorem kottwitzK_eq :
    Endoscopy.kottwitzK (involutionHom invZ4 invZ4_sq) twoZ4 (fun _ : Unit => ⊤) =
      Subgroup.map (QuotientGroup.mk' _) ⊥ := by
  rw [Subgroup.map_bot, eq_bot_iff]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, ⟨-, hx2⟩, hxe⟩ := hy
  have h := Subgroup.mem_iInf.1 hx2 ()
  rw [Subgroup.mem_comap, Subgroup.mem_sup] at h
  obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, e⟩ := h
  have hw1 : w (ofAdd 1) = 1 := Subgroup.mem_bot.1 ((Subgroup.mem_pi _).1 hw _ trivial)
  have e1 := congrFun e (ofAdd 1)
  change z⁻¹ * involutionHom invZ4 invZ4_sq (ofAdd 1) z * w (ofAdd 1) =
    x⁻¹ * involutionHom invZ4 invZ4_sq (ofAdd 1) x at e1
  rw [hw1, mul_one, invZ4_apply, invZ4_apply, if_neg c2_ne, if_neg c2_ne] at e1
  have hx1 : (QuotientGroup.mk' twoZ4 x) = 1 :=
    (QuotientGroup.eq_one_iff x).2 (z4_key x z hz e1.symm)
  have hy1 : y = 1 := Subtype.ext (hxe.symm.trans hx1)
  rw [hy1, map_one]; exact Subgroup.one_mem _

/-- Degenerate case (no places, `V = Empty`): `K = π₀((T̂/Z)^Γ)`, here `T̂/Z ≅ ℤ/2` (discrete),
so `K ≠ 1`: the class of `x̄ = 1̄` is a nontrivial member. -/
theorem kottwitzK_empty_ne_bot :
    Endoscopy.kottwitzK (involutionHom invZ4 invZ4_sq) twoZ4 (fun v : Empty => v.elim) ≠ ⊥ := by
  have : DiscreteTopology (Z4 ⧸ twoZ4) := QuotientGroup.discreteTopology (isOpen_discrete _)
  intro h
  have hx : QuotientGroup.mk' twoZ4 (ofAdd 1) ∈
      Endoscopy.fixedQuotient (involutionHom invZ4 invZ4_sq) twoZ4 := by
    rw [fixedQuotient_eq]; exact ⟨_, trivial, rfl⟩
  have hmem : QuotientGroup.mk' _ (⟨_, hx⟩ : Endoscopy.fixedQuotient _ _) ∈
      Endoscopy.kottwitzK (involutionHom invZ4 invZ4_sq) twoZ4 (fun v : Empty => v.elim) := by
    refine ⟨⟨_, hx⟩, ⟨ofAdd 1, ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · intro σ _
      show (ofAdd 1 : Z4)⁻¹ * involutionHom invZ4 invZ4_sq σ (ofAdd 1) ∈ twoZ4
      rw [invZ4_apply]; split_ifs
      · exact Or.inl (inv_mul_cancel _)
      · exact z4_sq_mem _
    · exact Subgroup.mem_iInf.2 fun v => v.elim
  rw [h, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  change _ ∈ connectedComponent _ at hmem
  rw [connectedComponent_eq_singleton, Set.mem_singleton_iff, Subtype.ext_iff,
    OneMemClass.coe_one] at hmem
  have h2 : (ofAdd 1 : Z4) ∈ twoZ4 := (QuotientGroup.eq_one_iff _).1 hmem
  change (ofAdd 1 : Z4) = 1 ∨ (ofAdd 1 : Z4) = ofAdd 2 at h2
  revert h2; decide

open AlgebraicGeometry.AffineGroupScheme in
/-- Characterisation (identity character of `𝔾_m`): `a ∈ A(R)^+` forces `v(a - 1) < 1`. -/
theorem val_sub_one_lt_of_mem {k : Type u} [Field k] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation k Γ₀)
    (a : (multiplicativeGroup k).obj (.of k k))
    (ha : a ∈ deeperCongruenceSubgroup (multiplicativeGroup k) v) :
    v (Units.val (α := k) a - 1) < 1 :=
  ha (𝟙 _)

open AlgebraicGeometry.AffineGroupScheme in
/-- `2 ∈ 𝔾_m(ℚ)` is not in `A(R)^+` for any valuation (`ν(2 - 1) = ν(1) = 0`). -/
theorem two_not_mem_deeperCongruenceSubgroup {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation ℚ Γ₀) :
    (Units.mk0 2 two_ne_zero : ℚˣ) ∉ deeperCongruenceSubgroup (multiplicativeGroup ℚ) v :=
  fun h => by
    have h2 := val_sub_one_lt_of_mem v _ h
    norm_num at h2

open AlgebraicGeometry.AffineGroupScheme in
/-- Test (catalogue, rank-one core of `SL₂`): for `A = 𝔾_m`, `A(R)^+ = 1 + ℘`, i.e.
`a ∈ A(R)^+ ↔ v(a - 1) < 1` (every character is `t ↦ tⁿ`). -/
theorem mem_deeperCongruenceSubgroup_multiplicativeGroup_iff {k : Type u} [Field k] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation k Γ₀)
    (a : (multiplicativeGroup k).obj (.of k k)) :
    a ∈ deeperCongruenceSubgroup (multiplicativeGroup k) v ↔
      v (Units.val (α := k) a - 1) < 1 := by
  refine ⟨val_sub_one_lt_of_mem v a, fun ha χ => ?_⟩
  obtain ⟨n, hn⟩ := multiplicativeGroup_app_eq_zpow χ
  rw [hn a]
  exact val_zpow_sub_one_lt v a ha n

open AlgebraicGeometry.AffineGroupScheme in
/-- Degenerate case (trivial valuation `v = 1`): `a ∈ A(R)^+` iff `χ(a) = 1` for every character. -/
theorem mem_deeperCongruenceSubgroup_one_iff {k : Type u} [Field k]
    [DecidablePred fun x : k => x = 0] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (A : CommAlgCat.{u} k ⥤ GrpCat.{u}) (a : A.obj (.of k k)) :
    a ∈ deeperCongruenceSubgroup A (1 : Valuation k Γ₀) ↔
      ∀ χ : A ⟶ multiplicativeGroup k, (χ.app (.of k k)).hom a = 1 := by
  refine forall_congr' fun χ => ?_
  rw [Valuation.one_apply_lt_one_iff, sub_eq_zero]
  exact Units.val_eq_one

end StabilizationConjugacySanity
