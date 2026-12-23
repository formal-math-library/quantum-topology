import Canon.RingTheory.FormalGroup.OneDimensional
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

noncomputable section

namespace FormalGroup.Sanity

open FormalGroup

variable {R : Type*} [CommRing R]

/-- `G_a(a, b) = a + b`. -/
theorem additive_subst {σ : Type*} (a b : MvPowerSeries σ R) (ha : PowerSeries.HasSubst a)
    (hb : PowerSeries.HasSubst b) : (𝔾ₐ : FormalGroup R).toPowerSeries.subst ![a, b] = a + b := by
  have h : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun s ↦ by fin_cases s <;> simpa
  simp [MvPowerSeries.subst_add h, MvPowerSeries.subst_X h]

/-- `G_m(a, b) = a + b + ab`. -/
theorem multiplicative_subst {σ : Type*} (a b : MvPowerSeries σ R) (ha : PowerSeries.HasSubst a)
    (hb : PowerSeries.HasSubst b) :
    (𝔾ₘ : FormalGroup R).toPowerSeries.subst ![a, b] = a + b + a * b := by
  have h : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun s ↦ by fin_cases s <;> simpa
  simp [MvPowerSeries.subst_add h, MvPowerSeries.subst_mul h, MvPowerSeries.subst_X h]

theorem hasSubst_of_zero {σ : Type*} {a : MvPowerSeries σ R} (h : a.constantCoeff = 0) :
    PowerSeries.HasSubst a :=
  PowerSeries.HasSubst.of_constantCoeff_zero h

theorem hasSubst_of_zero' {a : PowerSeries R} (h : PowerSeries.constantCoeff a = 0) :
    PowerSeries.HasSubst a :=
  PowerSeries.HasSubst.of_constantCoeff_zero' h

/-- `F(X, Y) = X + Y` is the power series of a formal group law over `R`, namely the
additive formal group law `𝔾ₐ`. -/
theorem exists_formalGroup_X_add_Y :
    ∃ F : FormalGroup R, F.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 :=
  ⟨𝔾ₐ, rfl⟩

/-- Non-instance: `F(X, Y) = X + Y + X²` is not a formal group law over `ℤ`, since
`F(X, 0) = X + X² ≠ X` (against `FormalGroup.Xzero_eq_X`). -/
theorem not_exists_formalGroup_X_add_Y_add_X_sq :
    ¬ ∃ F : FormalGroup ℤ,
      F.toPowerSeries = MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 ^ 2 := by
  rintro ⟨F, hF⟩
  have h := F.Xzero_eq_X
  have hs : MvPowerSeries.HasSubst ![(PowerSeries.X : PowerSeries ℤ), 0] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun s ↦ by
      fin_cases s
      exacts [PowerSeries.constantCoeff_X, map_zero _]
  simp only [FormalGroup.Xzero, hF, MvPowerSeries.subst_add hs, MvPowerSeries.subst_pow hs,
    MvPowerSeries.subst_X hs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  have h2 := congrArg (PowerSeries.coeff 2) h
  simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at h2

/-- In `𝒞(G_a)` the sum of two curves is their ordinary sum. -/
theorem curves_additive_add (γ δ : (𝔾ₐ : FormalGroup R).curves) :
    ((γ + δ : (𝔾ₐ : FormalGroup R).curves) : (𝔾ₐ : FormalGroup R).Point Unit).val =
      (γ : (𝔾ₐ : FormalGroup R).Point Unit).val + (δ : (𝔾ₐ : FormalGroup R).Point Unit).val :=
  additive_subst _ _ (γ : (𝔾ₐ : FormalGroup R).Point Unit).prop
    (δ : (𝔾ₐ : FormalGroup R).Point Unit).prop

/-- The curve `γ(t) = t` in `G_m` over `ℤ`. -/
def tCurve : (𝔾ₘ : FormalGroup ℤ).curves :=
  ⟨⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩, PowerSeries.constantCoeff_X⟩

/-- Characterisation (curve addition is `F(γ₁, γ₂)`): `t +_{G_m} t = 2t + t²` in `𝒞(G_m)`. -/
theorem tCurve_add_tCurve :
    ((tCurve + tCurve : (𝔾ₘ : FormalGroup ℤ).curves) : (𝔾ₘ : FormalGroup ℤ).Point Unit).val =
      2 * PowerSeries.X + PowerSeries.X ^ 2 := by
  refine (multiplicative_subst _ _ PowerSeries.HasSubst.X' PowerSeries.HasSubst.X').trans ?_
  change (PowerSeries.X : PowerSeries ℤ) + PowerSeries.X + PowerSeries.X * PowerSeries.X = _
  ring

/-- Non-instance: the constant series `2` over `ℤ/4` is a point of `G_a` (its constant term is
nilpotent) but not a curve: curves have no constant term. -/
theorem const_two_not_mem_curves :
    (⟨MvPowerSeries.C (σ := Unit) (2 : ZMod 4), ⟨2, by decide⟩⟩ : (𝔾ₐ : FormalGroup (ZMod 4)).Point
      Unit) ∉ (𝔾ₐ : FormalGroup (ZMod 4)).curves := by
  intro h
  change MvPowerSeries.constantCoeff (MvPowerSeries.C (σ := Unit) (2 : ZMod 4)) = 0 at h
  rw [MvPowerSeries.constantCoeff_C] at h
  exact absurd h (by decide)

/-- Test (the inverse in `𝒞(G_m)`): the formal inverse `ι` of `G_m` over `ℚ` satisfies
`(1 + X) ι(X) = -X`, i.e. `ι(X) = -X/(1 + X)`. -/
theorem multiplicative_inverse :
    (1 + PowerSeries.X) * ((𝔾ₘ : FormalGroup ℚ).inverse : PowerSeries ℚ) = -PowerSeries.X := by
  have key (ι : {ι : PowerSeries ℚ // ι.constantCoeff = 0}) :
      (𝔾ₘ : FormalGroup ℚ).toPowerSeries.subst ![PowerSeries.X, ι.1] = (0 : PowerSeries ℚ) ↔
        (1 + PowerSeries.X) * ι.1 = -PowerSeries.X := by
    rw [multiplicative_subst _ _ PowerSeries.HasSubst.X' (hasSubst_of_zero ι.2)]
    constructor <;> intro h <;> linear_combination h
  have hu : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) ≠ 0 := by simp
  have hex : ∃ ι : {ι : PowerSeries ℚ // ι.constantCoeff = 0},
      (𝔾ₘ : FormalGroup ℚ).toPowerSeries.subst ![PowerSeries.X, ι.1] = (0 : PowerSeries ℚ) :=
    ⟨⟨-PowerSeries.X * (1 + PowerSeries.X)⁻¹, by simp⟩, (key _).mpr (by
      rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hu, mul_one])⟩
  exact (key _).mp (Classical.epsilon_spec hex)

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [UniformSpace B]

/-- For `G_a`, `x +_F y = x + y` in any complete topological algebra. -/
theorem evalAdd_additive (x y : B) : (𝔾ₐ : FormalGroup A).evalAdd x y = x + y := by
  have e : ((𝔾ₐ : FormalGroup A).map (algebraMap A B)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) B) :
        MvPowerSeries (Fin 2) B) := by simp
  rw [FormalGroup.evalAdd, e, MvPowerSeries.eval₂_coe]
  simp

/-- For `G_m`, `x +_F y = x + y + xy`, i.e. `1 + (x +_F y) = (1 + x)(1 + y)`. -/
theorem evalAdd_multiplicative (x y : B) :
    (𝔾ₘ : FormalGroup A).evalAdd x y = x + y + x * y := by
  have e : ((𝔾ₘ : FormalGroup A).map (algebraMap A B)).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) B) : MvPowerSeries (Fin 2) B) := by simp
  rw [FormalGroup.evalAdd, e, MvPowerSeries.eval₂_coe]
  simp

/-- On the ideal itself: in `I` with the operation of `G_m`, `p +_F q = p + q + pq`. -/
theorem idealPoint_add_multiplicative [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsLinearTopology B B] [CompleteSpace B] [T2Space B] (I : Ideal B) [Fact (IsAdic I)]
    (p q : (𝔾ₘ : FormalGroup A).IdealPoint I) : (p + q).val = p.val + q.val + p.val * q.val :=
  evalAdd_multiplicative p.val q.val

/-- Degenerate case, for an arbitrary formal group law `F` (through the convergent sum of
`eval₂`, not its polynomial case): `0 +_F 0 = 0` in `I`. -/
theorem idealPoint_zero_add_zero [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsLinearTopology B B] [CompleteSpace B] [T2Space B] (F : FormalGroup A) (I : Ideal B)
    [Fact (IsAdic I)] : (0 + 0 : F.IdealPoint I) = 0 := by
  ext
  change F.evalAdd 0 0 = 0
  have h0 : (![0, 0] : Fin 2 → B) = 0 := by ext i; fin_cases i <;> rfl
  rw [FormalGroup.evalAdd, h0,
    MvPowerSeries.eval₂_eq_tsum continuous_id MvPowerSeries.HasEval.zero]
  refine (tsum_congr fun d ↦ ?_).trans tsum_zero
  by_cases hd : d = 0
  · simp [hd, F.zero_constantCoeff]
  · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hd
    rw [Finsupp.prod, Finset.prod_eq_zero hs (by simp [Finsupp.mem_support_iff.mp hs]), mul_zero]

/-- The endomorphism `α(X) = uX` of `G_a`. -/
def additiveSmul (u : R) : (𝔾ₐ : FormalGroup R).Hom 𝔾ₐ where
  toPowerSeries := u • PowerSeries.X
  constantCoeff_eq_zero := by simp
  map_add := by
    have h0 : (𝔾ₐ : FormalGroup R).toPowerSeries.constantCoeff = 0 := 𝔾ₐ.zero_constantCoeff
    rw [PowerSeries.subst_smul (hasSubst_of_zero h0), PowerSeries.subst_X (hasSubst_of_zero h0)]
    simp_rw [PowerSeries.subst_smul (PowerSeries.HasSubst.X _),
      PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
    rw [show (fun i : Fin 2 ↦ u • (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) =
      ![u • MvPowerSeries.X 0, u • MvPowerSeries.X 1] from funext fun i ↦ by fin_cases i <;> rfl,
      additive_subst _ _ (hasSubst_of_zero (by simp)) (hasSubst_of_zero (by simp))]
    simp [smul_add]

/-- `α(X) = uX` is a homomorphism `G_a → G_a` for every `u ∈ R`. -/
theorem exists_hom_additive_smul (u : R) :
    ∃ α : (𝔾ₐ : FormalGroup R).Hom 𝔾ₐ, α.toPowerSeries = u • PowerSeries.X :=
  ⟨additiveSmul u, rfl⟩

/-- Non-instance: `α(X) = X` is not a homomorphism `G_a → G_m` over `ℤ` (`X + Y ≠ X + Y + XY`). -/
theorem not_exists_hom_X_additive_multiplicative :
    ¬ ∃ α : (𝔾ₐ : FormalGroup ℤ).Hom 𝔾ₘ, α.toPowerSeries = PowerSeries.X := by
  rintro ⟨α, hα⟩
  have h := α.map_add
  have h0 : (𝔾ₐ : FormalGroup ℤ).toPowerSeries.constantCoeff = 0 := 𝔾ₐ.zero_constantCoeff
  rw [hα, PowerSeries.subst_X (hasSubst_of_zero h0)] at h
  simp only [PowerSeries.subst_X (PowerSeries.HasSubst.X _), MvPowerSeries.subst_self, id,
    𝔾ₐ_toPowerSeries, 𝔾ₘ_toPowerSeries] at h
  have h2 : ((MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) :
      MvPowerSeries (Fin 2) ℤ) = 0 := by
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X]
    linear_combination -h
  rw [MvPolynomial.coe_eq_zero_iff] at h2
  simp at h2

/-- The identity homomorphism is a strict isomorphism. -/
theorem id_isStrictIso (F : FormalGroup R) : (Hom.id F).IsStrictIso :=
  PowerSeries.coeff_one_X

/-- Non-instance: `α(X) = -X` is an isomorphism `G_a → G_a` over `ℤ` (its Jacobian is a
unit) but not a strict one. -/
theorem neg_isIsomorphism_not_isStrictIso :
    (additiveSmul (-1 : ℤ)).IsIsomorphism ∧ ¬ (additiveSmul (-1 : ℤ)).IsStrictIso := by
  have hj : (additiveSmul (-1 : ℤ)).jacobian = -1 := by simp [Hom.jacobian, additiveSmul]
  refine ⟨?_, ?_⟩
  · rw [Hom.IsIsomorphism, hj]; exact isUnit_one.neg
  · rw [Hom.IsStrictIso, hj]; decide

/-- Non-instance: `α(X) = 2X` is an endomorphism of `G_a` over `ℤ` but not an isomorphism. -/
theorem two_not_isIsomorphism : ¬ (additiveSmul (2 : ℤ)).IsIsomorphism := by
  have hj : (additiveSmul (2 : ℤ)).jacobian = 2 := by simp [Hom.jacobian, additiveSmul]
  rw [Hom.IsIsomorphism, hj, Int.isUnit_iff]
  decide

/-- `G_a^n(a, b) = a + b` for all `n`-tuples `a`, `b`. -/
theorem subst₂_additive {n : ℕ} {τ : Type*} (a b : Fin n → MvPowerSeries τ R) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive R n).toFun a b = a + b := by
  funext i
  have e : (MvFormalGroup.additive R n).toFun i =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin n) R) :
        MvPowerSeries (Fin 2 × Fin n) R) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
    rfl
  simp only [MvFormalGroup.subst₂]
  rw [e, MvPowerSeries.subst_coe]
  simp

/-- `G_a^n` is commutative. -/
theorem additive_isComm (n : ℕ) : (MvFormalGroup.additive R n).IsComm :=
  ⟨by rw [subst₂_additive]; funext i; exact add_comm _ _⟩

/-- The linear homomorphism `α(X) = MX : G_a^m → G_a^n` of a matrix `M`. -/
def linearHom {m n : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    MvFormalGroup.Hom (MvFormalGroup.additive R m) (MvFormalGroup.additive R n) where
  toFun i := ∑ j, M i j • MvPowerSeries.X j
  constantCoeff_eq_zero i := by simp
  map_add := by
    rw [subst₂_additive]
    have hA : MvPowerSeries.HasSubst (MvFormalGroup.additive R m).toFun :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun j ↦ by simp [MvFormalGroup.additive]
    have hX (c : Fin 2) : MvPowerSeries.HasSubst
        fun j : Fin m ↦ (MvPowerSeries.X (c, j) : MvPowerSeries (Fin 2 × Fin m) R) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ MvPowerSeries.constantCoeff_X _
    funext i
    simp only [Pi.add_apply, ← MvPowerSeries.coe_substAlgHom hA,
      ← MvPowerSeries.coe_substAlgHom (hX 0), ← MvPowerSeries.coe_substAlgHom (hX 1), map_sum,
      AlgHom.map_smul_of_tower, MvPowerSeries.substAlgHom_X]
    simp [MvFormalGroup.additive, smul_add, Finset.sum_add_distrib]

/-- Characterisation (`α(X) ≡ J(α)X` modulo degree `2`): the Jacobian matrix of `α(X) = MX` is
`M`. -/
theorem jacobian_linearHom {m n : ℕ} (M : Matrix (Fin n) (Fin m) R) :
    (linearHom M).jacobian = M := by
  ext i k
  simp [MvFormalGroup.Hom.jacobian, linearHom, MvPowerSeries.coeff_X, Finsupp.single_left_inj]

/-- The identity homomorphism of an `n`-dimensional law is a strict isomorphism. -/
theorem mv_id_isStrictIso {n : ℕ} (F : MvFormalGroup R n) :
    (MvFormalGroup.Hom.id F).IsStrictIso := by
  ext i j
  simp [MvFormalGroup.Hom.jacobian, MvFormalGroup.Hom.id, MvPowerSeries.coeff_X, Matrix.one_apply,
    Finsupp.single_left_inj, eq_comm]

/-- Non-instance: `α(X) = -X` on `G_a²` over `ℤ` is an isomorphism (its Jacobian matrix
`-1` is invertible) but not a strict one. -/
theorem mv_neg_isIsomorphism_not_isStrictIso :
    (linearHom (-1 : Matrix (Fin 2) (Fin 2) ℤ)).IsIsomorphism ∧
      ¬ (linearHom (-1 : Matrix (Fin 2) (Fin 2) ℤ)).IsStrictIso := by
  refine ⟨?_, ?_⟩
  · rw [MvFormalGroup.Hom.IsIsomorphism, jacobian_linearHom]; exact isUnit_one.neg
  · rw [MvFormalGroup.Hom.IsStrictIso, jacobian_linearHom]
    intro h
    have := congrFun (congrFun h 0) 0
    simp at this

/-- Non-instance: over a nontrivial ring the zero endomorphism of `G_a^(n+1)` is not an
isomorphism. -/
theorem mv_zero_not_isIsomorphism [Nontrivial R] {n : ℕ} :
    ¬ (linearHom (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)).IsIsomorphism := by
  rw [MvFormalGroup.Hom.IsIsomorphism, jacobian_linearHom]
  exact not_isUnit_zero

/-- Every object of `FG_A` is a commutative formal group law: `F(X, Y) = F(Y, X)`. -/
theorem fgCat_comm (F : FGCat R) :
    F.toFormalGroup.toPowerSeries = F.toFormalGroup.toPowerSeries.subst
      ![MvPowerSeries.X 1, MvPowerSeries.X 0] :=
  F.isComm.comm

/-- `G_a` over `ℤ` as an object of `FG_ℤ`. -/
def gaObj : FGCat ℤ := ⟨𝔾ₐ⟩

/-- The morphism `2X : G_a ⟶ G_a` of `FG_ℤ`. -/
def twoHom : gaObj ⟶ gaObj := additiveSmul 2

/-- Characterisation (isomorphism in `FG_A` forces an invertible Jacobian), easiest instance:
`2X : G_a → G_a` has no inverse in `FG_ℤ`. -/
theorem two_not_isIso_fgCat : ¬ CategoryTheory.IsIso twoHom := by
  intro h
  have e := congrArg (fun f : gaObj ⟶ gaObj ↦ Hom.toPowerSeries f)
    (CategoryTheory.IsIso.hom_inv_id twoHom)
  change PowerSeries.subst ((2 : ℤ) • PowerSeries.X)
    (Hom.toPowerSeries (CategoryTheory.inv twoHom)) = PowerSeries.X at e
  rw [← PowerSeries.rescale_eq_subst] at e
  have e1 := congrArg (PowerSeries.coeff 1) e
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_one_X, pow_one] at e1
  omega

/-- The morphism `-X : G_a ⟶ G_a` of `FG_ℤ`. -/
def negHom : gaObj ⟶ gaObj := additiveSmul (-1)

open CategoryTheory in
/-- `-X : G_a → G_a` is an isomorphism of `FG_ℤ` (its own inverse), not the identity. -/
theorem negHom_isIso_fgCat : IsIso negHom := by
  have h : negHom ≫ negHom = 𝟙 gaObj := by
    apply Hom.ext
    change PowerSeries.subst ((-1 : ℤ) • PowerSeries.X) ((-1 : ℤ) • PowerSeries.X) =
      (PowerSeries.X : PowerSeries ℤ)
    rw [← PowerSeries.rescale_eq_subst]
    ext k
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_smul, PowerSeries.coeff_X]
    split_ifs with hk
    · subst hk; norm_num
    · simp
  exact ⟨⟨_, h, h⟩⟩

/-- `G_a^n` over `ℤ` as an object of `FG_ℤ`. -/
def mvGaObj (n : ℕ) : MvFormalGroup.FGCat ℤ :=
  @MvFormalGroup.FGCat.mk ℤ _ n (MvFormalGroup.additive ℤ n) (additive_isComm n)

/-- Characterisation (`FG_A` has objects of every finite dimension and morphisms between
different dimensions): the projection `α(X₁, X₂) = X₁` is a morphism `G_a² ⟶ G_a` of `FG_ℤ`,
with Jacobian matrix `(1 0)`. -/
theorem exists_fgCat_hom_two_one :
    ∃ α : mvGaObj 2 ⟶ mvGaObj 1, MvFormalGroup.Hom.jacobian α = !![1, 0] :=
  ⟨linearHom !![1, 0], jacobian_linearHom _⟩

open CategoryTheory in
/-- Test (composition in `FG_A` is `β(α(X))`): in `FG_ℤ` the composite of the linear morphisms
`MX : G_a^m ⟶ G_a^n` and `NX : G_a^n ⟶ G_a^k` is `(NM)X`. -/
theorem linearHom_comp_fgCat {m n k : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (N : Matrix (Fin k) (Fin n) ℤ) :
    (show mvGaObj m ⟶ mvGaObj n from linearHom M) ≫
        (show mvGaObj n ⟶ mvGaObj k from linearHom N) =
      show mvGaObj m ⟶ mvGaObj k from linearHom (N * M) := by
  have hM : MvPowerSeries.HasSubst (linearHom M).toFun :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (linearHom M).constantCoeff_eq_zero
  apply MvFormalGroup.Hom.ext
  funext (i : Fin k)
  change MvPowerSeries.subst (linearHom M).toFun (∑ j, N i j • MvPowerSeries.X j) =
    ∑ l, (N * M) i l • MvPowerSeries.X l
  rw [← MvPowerSeries.coe_substAlgHom hM, map_sum]
  simp only [AlgHom.map_smul_of_tower, MvPowerSeries.substAlgHom_X, linearHom, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
  rfl

/-- `[1]_F(X) = X` for every formal group law `F`. -/
theorem nsmulSeries_one (F : FormalGroup R) : F.nsmulSeries 1 = PowerSeries.X :=
  F.add_zero PowerSeries.HasSubst.X'

/-- The formal inverse of `G_a` is `-X`. -/
theorem additive_inverse : ((𝔾ₐ : FormalGroup R).inverse : PowerSeries R) = -PowerSeries.X := by
  have key (ι : {ι : PowerSeries R // ι.constantCoeff = 0}) :
      (𝔾ₐ : FormalGroup R).toPowerSeries.subst ![PowerSeries.X, ι.1] = (0 : PowerSeries R) ↔
        ι.1 = -PowerSeries.X := by
    rw [additive_subst _ _ PowerSeries.HasSubst.X' (hasSubst_of_zero ι.2)]
    constructor <;> intro h <;> linear_combination h
  have hex : ∃ ι : {ι : PowerSeries R // ι.constantCoeff = 0},
      (𝔾ₐ : FormalGroup R).toPowerSeries.subst ![PowerSeries.X, ι.1] = (0 : PowerSeries R) :=
    ⟨⟨-PowerSeries.X, by simp⟩, (key _).mpr rfl⟩
  exact (key _).mp (Classical.epsilon_spec hex)

/-- Test (negation in `𝒞(G_a)`): the negative `-γ = ι(γ)` of a curve is its ordinary negative,
since `ι(X) = -X` for `G_a`. -/
theorem curves_additive_neg (γ : (𝔾ₐ : FormalGroup R).curves) :
    (-(γ : (𝔾ₐ : FormalGroup R).Point Unit)).val = -(γ : (𝔾ₐ : FormalGroup R).Point Unit).val := by
  have hs := (γ : (𝔾ₐ : FormalGroup R).Point Unit).prop
  change ((𝔾ₐ : FormalGroup R).inverse : PowerSeries R).subst
    (γ : (𝔾ₐ : FormalGroup R).Point Unit).val = _
  rw [additive_inverse, ← PowerSeries.coe_substAlgHom hs, map_neg, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hs]

/-- `[n]_{G_a}(X) = nX` for every `n ∈ ℤ`. -/
theorem zsmulSeries_additive (n : ℤ) :
    (𝔾ₐ : FormalGroup R).zsmulSeries n = (n : R) • PowerSeries.X := by
  have hn (k : ℕ) : (𝔾ₐ : FormalGroup R).nsmulSeries k = (k : R) • PowerSeries.X := by
    induction k with
    | zero => simp [nsmulSeries]
    | succ k ih =>
      rw [nsmulSeries, ih, additive_subst _ _ PowerSeries.HasSubst.X' (hasSubst_of_zero' (by simp))]
      push_cast
      rw [add_smul, one_smul, add_comm]
  cases n with
  | ofNat k => simpa [zsmulSeries] using hn k
  | negSucc k =>
    have hs := hasSubst_of_zero' (a := (𝔾ₐ : FormalGroup R).nsmulSeries (k + 1))
      (by rw [hn]; simp)
    rw [zsmulSeries, additive_inverse, ← PowerSeries.coe_substAlgHom hs, map_neg,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs, hn, Int.cast_negSucc, neg_smul]

/-- `[n]_{G_m}(X) = (1 + X)ⁿ - 1` for every `n ∈ ℕ`. -/
theorem nsmulSeries_multiplicative (n : ℕ) :
    (𝔾ₘ : FormalGroup R).nsmulSeries n = (1 + PowerSeries.X) ^ n - 1 := by
  induction n with
  | zero => simp [nsmulSeries]
  | succ k ih =>
    rw [nsmulSeries, ih, multiplicative_subst _ _ PowerSeries.HasSubst.X'
      (hasSubst_of_zero' (by simp))]
    ring

/-- Agreement with Mathlib: for `n ∈ ℕ`, `[n]_F(X)` is `n • X` in Mathlib's `AddMonoid`
`F.Point Unit` (`nsmulRec`, recursion `F([n - 1], X)`; here `F(X, [n - 1])`). -/
theorem nsmulSeries_eq_nsmul (F : FormalGroup R) (n : ℕ) :
    F.nsmulSeries n =
      (n • (show F.Point Unit from ⟨PowerSeries.X, PowerSeries.HasSubst.X'⟩)).val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nsmulSeries, ih, succ_nsmul']; rfl

end FormalGroup.Sanity
