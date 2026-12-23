import Canon.RepresentationTheory.HarishChandraBimodule.Kostant
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.SmashUnique
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Additive
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

open Polynomial UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra.reesAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace UniversalEnvelopingAlgebra.KostantSanity

section General

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The defining relation of `Uℏ`: `x̃ ỹ - ỹ x̃ = ℏ ⁅x, y⁆~`. -/
theorem gen_mul_sub_gen (a b : L) :
    gen R a * gen R b - gen R b * gen R a = hbar R L * gen R ⁅a, b⁆ := by
  have hX : ∀ p q : (UniversalEnvelopingAlgebra R L)[X], p * X * (q * X) = p * q * X * X :=
    fun p q => by rw [mul_assoc p X, ← mul_assoc X q X, X_mul, ← mul_assoc, ← mul_assoc]
  refine Subtype.ext
    (?_ : C (ι R a) * X * (C (ι R b) * X) - C (ι R b) * X * (C (ι R a) * X) = _)
  show _ = X * (C (ι R ⁅a, b⁆) * X)
  rw [hX, hX, LieHom.map_lie, LieRing.of_associative_ring_bracket, C_sub, C_mul, C_mul,
    ← mul_assoc, X_mul]
  noncomm_ring

/-- In `Mℏ(−ρ)`, `ñ` kills the generator `1 ⊗ 1`. -/
theorem universalVerma_gen_smul_mk_one {𝔫 : LieSubalgebra R L} {x : L} (hx : x ∈ 𝔫) :
    gen R x • (Submodule.Quotient.mk 1 : UniversalVerma 𝔫) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- Universal property of `Mℏ(−ρ)` as a `Uℏ`-module: a vector killed by `ñ` is the image of `1`. -/
theorem universalVerma_exists_lift (𝔫 : LieSubalgebra R L) {N : Type*} [AddCommGroup N]
    [Module (reesAlgebra R L) N] (v : N) (hv : ∀ x ∈ 𝔫, gen R x • v = 0) :
    ∃ φ : UniversalVerma 𝔫 →ₗ[reesAlgebra R L] N, φ (Submodule.Quotient.mk 1) = v := by
  refine ⟨Submodule.liftQ _ (LinearMap.toSpanSingleton _ N v) (Submodule.span_le.2 ?_), ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact hv x hx
  · rw [Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

variable {M : Type*} [AddCommGroup M] [Module R M] [Module (reesAlgebra R L) M]
  [Module (reesAlgebra R L)ᵐᵒᵖ M]

/-- In `κℏ(M)`, the second copy of `ỹ` acts by `ψ(y)`: `[m ỹ] = -ψ(y) [m]`. -/
theorem desymmetrizedKostant_mk_op_gen_smul (𝔫 𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') (y : 𝔫') (m : M) :
    (Submodule.Quotient.mk (MulOpposite.op (gen R (y : L)) • m) : DesymmetrizedKostant M 𝔫 𝔫' ψ) =
      -ψ y • Submodule.Quotient.mk m := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, neg_smul, sub_neg_eq_add]
  exact Submodule.subset_span (Or.inr ⟨y, m, rfl⟩)

/-- In `κℏ(M)`, `ñ` acts by zero through the first copy (the Verma factor). -/
theorem desymmetrizedKostant_mk_gen_smul (𝔫 𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') {x : L} (hx : x ∈ 𝔫) (m : M) :
    (Submodule.Quotient.mk (gen R x • m) : DesymmetrizedKostant M 𝔫 𝔫' ψ) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Or.inl ⟨x, hx, m, rfl⟩)

/-- In `Dℏ ⊗_{Uℏ(ň⁻)₂} (−ψ)`, right multiplication by `ỹ` is multiplication by `ψ(y)`. -/
theorem whittakerRelations_mk_mul_reduced (Dh : HbarDiffOperators R L) (𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') (y : 𝔫') (b : Dh.D) :
    (Submodule.Quotient.mk (b * Dh.reduced (gen R (y : L))) :
      Dh.D ⧸ Dh.whittakerRelations 𝔫' ψ) = ψ y • Submodule.Quotient.mk b := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨y, b, rfl⟩

/-- The unit class `[1]` of `Dℏ` lies in `K` (it is `Ň⁻`-invariant). -/
theorem one_mem_kostantIndAlgebra (Dh : HbarDiffOperators R L) (𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') :
    Submodule.Quotient.mk 1 ∈ Dh.kostantIndAlgebra 𝔫' ψ := by
  simp only [HbarDiffOperators.kostantIndAlgebra, Submodule.mem_iInf, LinearMap.mem_ker]
  intro y
  have h := Dh.ad_mul y 1 1
  rw [one_mul, mul_one] at h
  have h1 : Dh.ad (y : L) 1 = 0 := by simpa using h
  show Submodule.Quotient.mk (Dh.ad (y : L) 1) = 0
  rw [h1, Submodule.Quotient.mk_zero]

/-- `0̃ = 0`. -/
theorem gen_zero : gen R (0 : L) = 0 :=
  Subtype.ext (show C (ι R (0 : L)) * X = 0 by rw [map_zero, C_0, zero_mul])

/-- Degenerate case `ň⁻ = 0`: there are no Whittaker relations, and every class is
`Ň⁻`-invariant, so `K` is all of `Dℏ`. -/
theorem kostantIndAlgebra_bot (Dh : HbarDiffOperators R L)
    (ψ : LieAlgebra.LieCharacter R (⊥ : LieSubalgebra R L)) :
    Dh.whittakerRelations ⊥ ψ = ⊥ ∧ Dh.kostantIndAlgebra ⊥ ψ = ⊤ := by
  have hy : ∀ y : (⊥ : LieSubalgebra R L), (y : L) = 0 := fun y => (LieSubalgebra.mem_bot _).1 y.2
  refine ⟨eq_bot_iff.2 (Submodule.span_le.2 ?_), eq_top_iff.2 fun x _ => ?_⟩
  · rintro _ ⟨y, b, rfl⟩
    have hy0 : y = 0 := Subtype.ext (hy y)
    subst hy0
    simp [gen_zero]
  · obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine HbarDiffOperators.mk_mem_kostantIndAlgebra_iff.2 fun y => ?_
    rw [hy y, map_zero, LinearMap.zero_apply]
    exact zero_mem _

/-- Unit law of `K`: the unit `[residual 1] = [1]` is a two-sided unit for `[a] [a'] = [a a']`. -/
theorem kostantMul_kostantUnit_one (Dh : HbarDiffOperators R L) (𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') (k : Dh.kostantIndAlgebra 𝔫' ψ) :
    Dh.kostantMul 𝔫' ψ (Dh.kostantUnit 𝔫' ψ 1) k = k ∧
      Dh.kostantMul 𝔫' ψ k (Dh.kostantUnit 𝔫' ψ 1) = k := by
  obtain ⟨x, hx⟩ := k
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · show Submodule.Quotient.mk (Dh.residual 1 * d) = Submodule.Quotient.mk d
    rw [map_one, one_mul]
  · show Submodule.Quotient.mk (d * Dh.residual 1) = Submodule.Quotient.mk d
    rw [map_one, mul_one]

/-- Residual compatibility of `K`: `a (k k') b = (a k) (k' b)`, and the residual bimodule
actions are multiplication by the unit, `a k = [a] k` and `k b = k [b]`. -/
theorem residualAction_kostantMul (Dh : HbarDiffOperators R L) (𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') (a b : reesAlgebra R L) (k k' : Dh.kostantIndAlgebra 𝔫' ψ) :
    Dh.residualAction 𝔫' ψ a b (Dh.kostantMul 𝔫' ψ k k') =
        Dh.kostantMul 𝔫' ψ (a • k) (MulOpposite.op b • k') ∧
      a • k = Dh.kostantMul 𝔫' ψ (Dh.kostantUnit 𝔫' ψ a) k ∧
      MulOpposite.op b • k = Dh.kostantMul 𝔫' ψ k (Dh.kostantUnit 𝔫' ψ b) := by
  obtain ⟨x, hx⟩ := k
  obtain ⟨x', hx'⟩ := k'
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨d', rfl⟩ := Submodule.Quotient.mk_surjective _ x'
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · show Submodule.Quotient.mk (Dh.residual a * (d * d' * Dh.residual b)) =
      Submodule.Quotient.mk (Dh.residual a * (d * Dh.residual 1) *
        (Dh.residual 1 * (d' * Dh.residual b)))
    simp [mul_assoc]
  · show Submodule.Quotient.mk (Dh.residual a * (d * Dh.residual 1)) =
      Submodule.Quotient.mk (Dh.residual a * d)
    rw [map_one, mul_one]
  · show Submodule.Quotient.mk (Dh.residual 1 * (d * Dh.residual b)) =
      Submodule.Quotient.mk (d * Dh.residual b)
    rw [map_one, one_mul]

/-- The residual `Ǧ`-action on `K`: `dρ'(x) [ỹ] = [⁅x, y⁆~]` on the residual copy, and
`[ℏ] dρ'(x) k = [x̃] k - k [x̃]` in `K`. -/
theorem kostantResidualAd_spec (Dh : HbarDiffOperators R L) (𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') (ρ' : Dh.ResidualAd) (x y : L)
    (k : Dh.kostantIndAlgebra 𝔫' ψ) :
    Dh.kostantResidualAd 𝔫' ψ ρ' x (Dh.kostantUnit 𝔫' ψ (gen R y)) =
        Dh.kostantUnit 𝔫' ψ (gen R ⁅x, y⁆) ∧
      Dh.kostantMul 𝔫' ψ (Dh.kostantUnit 𝔫' ψ (hbar R L)) (Dh.kostantResidualAd 𝔫' ψ ρ' x k) =
        Dh.kostantMul 𝔫' ψ (Dh.kostantUnit 𝔫' ψ (gen R x)) k -
          Dh.kostantMul 𝔫' ψ k (Dh.kostantUnit 𝔫' ψ (gen R x)) := by
  obtain ⟨z, hz⟩ := k
  obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · show Submodule.Quotient.mk (ρ'.toLieHom x (Dh.residual (gen R y))) =
      Submodule.Quotient.mk (Dh.residual (gen R ⁅x, y⁆))
    rw [ρ'.map_residual]
  · show Submodule.Quotient.mk (Dh.residual (hbar R L) * ρ'.toLieHom x d) =
      Submodule.Quotient.mk (Dh.residual (gen R x) * d) -
        Submodule.Quotient.mk (d * Dh.residual (gen R x))
    rw [ρ'.hbar_mul, Submodule.Quotient.mk_sub]

/-- `ℏ` is central in `Uℏ`. -/
theorem hbar_mem_center : hbar R L ∈ Subalgebra.center R (reesAlgebra R L) :=
  Subalgebra.mem_center_iff.2 fun g => (Subtype.ext X_mul : hbar R L * g = g * hbar R L).symm

/-- The antipode of `Uℏ`: `S(x̃) = -x̃` and `S(ℏ) = ℏ`. -/
theorem antipode_gen_hbar (x : L) :
    reesAlgebra.antipode R L (gen R x) = MulOpposite.op (-gen R x) ∧
      reesAlgebra.antipode R L (hbar R L) = MulOpposite.op (hbar R L) := by
  refine ⟨MulOpposite.unop_injective (Subtype.ext ?_), MulOpposite.unop_injective
    (Subtype.ext ?_)⟩
  · have e : ((opRingEquiv _).symm ((C (ι R x) * X).map
        (lift R (antipodeLieHom R L)).toRingHom)).unop = -(C (ι R x) * X) := by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul, opRingEquiv_symm_C,
        opRingEquiv_symm_X, ← MulOpposite.op_mul, MulOpposite.unop_op, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, lift_ι_apply, ← X_mul, ← mul_neg, ← C_neg]
      rfl
    rw [MulOpposite.unop_op, NegMemClass.coe_neg]
    exact e
  · have e : ((opRingEquiv _).symm ((X : (UniversalEnvelopingAlgebra R L)[X]).map
        (lift R (antipodeLieHom R L)).toRingHom)).unop = X := by
      rw [Polynomial.map_X, opRingEquiv_symm_X, MulOpposite.unop_op]
    rw [MulOpposite.unop_op]
    exact e

/-- The pairing `[u] ⊗ m ↦ [S(u) m]` of `Mℏ(−ρ) ⊗_{Uℏ} M` vanishes on `Uℏ ñ ⊗ M`. -/
theorem mk_antipode_smul_eq_zero (𝔫 𝔫' : LieSubalgebra R L) (ψ : LieAlgebra.LieCharacter R 𝔫')
    {u : reesAlgebra R L} (hu : u ∈ Submodule.span (reesAlgebra R L) (gen R '' (𝔫 : Set L))) :
    ∀ m : M, (Submodule.Quotient.mk ((reesAlgebra.antipode R L u).unop • m) :
      DesymmetrizedKostant M 𝔫 𝔫' ψ) = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, hx, rfl⟩ := hv
    intro m
    rw [(antipode_gen_hbar x).1, MulOpposite.unop_op,
      show (-gen R x) • m = -(gen R x • m) from neg_smul _ _, Submodule.Quotient.mk_neg,
      desymmetrizedKostant_mk_gen_smul 𝔫 𝔫' ψ hx, neg_zero]
  | zero =>
    intro m
    rw [map_zero, MulOpposite.unop_zero, zero_smul, Submodule.Quotient.mk_zero]
  | add a b _ _ ha hb =>
    intro m
    rw [map_add, MulOpposite.unop_add, add_smul, Submodule.Quotient.mk_add, ha, hb, add_zero]
  | smul a b _ hb =>
    intro m
    rw [smul_eq_mul, map_mul, MulOpposite.unop_mul, mul_smul]
    exact hb _

/-- Test (the `−ρ` shift through the antipode): the pairing `[u] ⊗ m ↦ [S(u) m]` of
`Mℏ(−ρ) ⊗_{Uℏ} M` onto `κℏ(M)` intertwines `UniversalVerma.cartanAction` with
`DesymmetrizedKostant.cartanAction`: for every representative `w` of `[u] · t`,
`[S(w) m] = t · [S(u) m]`. -/
theorem desymmetrizedKostant_cartanAction_antipode [IsScalarTower R (reesAlgebra R L) M]
    [IsScalarTower R (reesAlgebra R L)ᵐᵒᵖ M]
    [SMulCommClass (reesAlgebra R L) (reesAlgebra R L)ᵐᵒᵖ M] (𝔫 𝔱 𝔫' : LieSubalgebra R L)
    [IsLieAbelian 𝔱] (ψ : LieAlgebra.LieCharacter R 𝔫') (h : ∀ t ∈ 𝔱, ∀ x ∈ 𝔫, ⁅t, x⁆ ∈ 𝔫)
    (ρ : 𝔱 →ₗ[R] R) (t : 𝔱) (u w : reesAlgebra R L) (m : M)
    (hw : (Submodule.Quotient.mk w : UniversalVerma 𝔫) =
      UniversalVerma.cartanAction 𝔫 𝔱 h ρ t (Submodule.Quotient.mk u)) :
    (Submodule.Quotient.mk ((reesAlgebra.antipode R L w).unop • m) :
        DesymmetrizedKostant M 𝔫 𝔫' ψ) =
      DesymmetrizedKostant.cartanAction M 𝔫 𝔱 𝔫' ψ h ρ t
        (Submodule.Quotient.mk ((reesAlgebra.antipode R L u).unop • m)) := by
  have hw' : (Submodule.Quotient.mk w : UniversalVerma 𝔫) =
      Submodule.Quotient.mk (u * (gen R (t : L) + ρ t • hbar R L)) := hw
  have e := mk_antipode_smul_eq_zero 𝔫 𝔫' ψ ((Submodule.Quotient.eq _).1 hw') m
  rw [map_sub, MulOpposite.unop_sub, sub_smul, Submodule.Quotient.mk_sub, sub_eq_zero] at e
  have hv : (reesAlgebra.antipode R L (gen R (t : L) + ρ t • hbar R L)).unop =
      -gen R (t : L) + ρ t • hbar R L := by
    rw [map_add, map_smul, (antipode_gen_hbar (t : L)).1, (antipode_gen_hbar (t : L)).2,
      MulOpposite.unop_add, MulOpposite.unop_smul, MulOpposite.unop_op, MulOpposite.unop_op]
  rw [e, map_mul, MulOpposite.unop_mul, mul_smul, hv]
  rfl

/-- The centre acts through the antipode (the source's second copy, `m ↦ m S(z)`): a central
generator `x̃` acts on `κℏ(M)` by `[m] ↦ -[m x̃]`. -/
theorem desymmetrizedKostant_centerAction_gen [IsScalarTower R (reesAlgebra R L)ᵐᵒᵖ M]
    [SMulCommClass (reesAlgebra R L) (reesAlgebra R L)ᵐᵒᵖ M] (𝔫 𝔫' : LieSubalgebra R L)
    (ψ : LieAlgebra.LieCharacter R 𝔫') (x : L)
    (hz : gen R x ∈ Subalgebra.center R (reesAlgebra R L)) (m : M) :
    DesymmetrizedKostant.centerAction M 𝔫 𝔫' ψ ⟨gen R x, hz⟩ (Submodule.Quotient.mk m) =
      -Submodule.Quotient.mk (MulOpposite.op (gen R x) • m) := by
  show Submodule.Quotient.mk (reesAlgebra.antipode R L (gen R x) • m) = _
  rw [(antipode_gen_hbar x).1, MulOpposite.op_neg,
    show (-MulOpposite.op (gen R x)) • m = -(MulOpposite.op (gen R x) • m) from neg_smul _ _,
    Submodule.Quotient.mk_neg]

/-- The `Z(Uℏ)`-action on `κℏ(M)` commutes with the `O(ť*)`-action (so `κℏ(M)` is an
`O(ť* × ť*/W × A¹)`-module). -/
theorem desymmetrizedKostant_centerAction_comm {N : Type*} [AddCommGroup N] [Module R N]
    [Module (reesAlgebra R L) N] [Module (reesAlgebra R L)ᵐᵒᵖ N]
    [IsScalarTower R (reesAlgebra R L) N] [IsScalarTower R (reesAlgebra R L)ᵐᵒᵖ N]
    [SMulCommClass (reesAlgebra R L) (reesAlgebra R L)ᵐᵒᵖ N] (𝔫 𝔱 𝔫' : LieSubalgebra R L)
    [IsLieAbelian 𝔱] (ψ : LieAlgebra.LieCharacter R 𝔫') (h : ∀ t ∈ 𝔱, ∀ x ∈ 𝔫, ⁅t, x⁆ ∈ 𝔫)
    (ρ : 𝔱 →ₗ[R] R) (t : 𝔱) (z : Subalgebra.center R (reesAlgebra R L)) :
    (DesymmetrizedKostant.centerAction N 𝔫 𝔫' ψ z).comp
        (DesymmetrizedKostant.cartanAction N 𝔫 𝔱 𝔫' ψ h ρ t) =
      (DesymmetrizedKostant.cartanAction N 𝔫 𝔱 𝔫' ψ h ρ t).comp
        (DesymmetrizedKostant.centerAction N 𝔫 𝔫' ψ z) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun m => congrArg Submodule.Quotient.mk
    (smul_comm _ (reesAlgebra.antipode R L (z : reesAlgebra R L)) m).symm)

end General

section Model

/-- The augmentation `U(ℚ) → ℚ`, `ι x ↦ x`. -/
abbrev ε : UniversalEnvelopingAlgebra ℚ ℚ →ₐ[ℚ] ℚ := lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)

/-- The character `χ_b : Uℏ(ℚ) → ℚ`, `x̃ ↦ x b`, `ℏ ↦ b` (evaluation at `ℏ = b`). -/
def chi (b : ℚ) : reesAlgebra ℚ ℚ →ₐ[ℚ] ℚ :=
  ((eval₂RingHom' (ε : UniversalEnvelopingAlgebra ℚ ℚ →+* ℚ) b fun _ => Commute.all _ _).comp
    (reesAlgebra ℚ ℚ).val.toRingHom).toRatAlgHom

theorem chi_gen (b y : ℚ) : chi b (gen ℚ y) = y * b := by
  show eval₂ (ε : UniversalEnvelopingAlgebra ℚ ℚ →+* ℚ) b (C (ι ℚ y) * X) = y * b
  rw [eval₂_mul_X, eval₂_C]
  simp [ε]

theorem chi_hbar (b : ℚ) : chi b (hbar ℚ ℚ) = b := by
  show eval₂ (ε : UniversalEnvelopingAlgebra ℚ ℚ →+* ℚ) b X = b
  rw [eval₂_X]

/-- `ℚ` as a `Uℏ(ℚ)`-bimodule through `χ_b` on both sides. -/
def CharMod (_b : ℚ) : Type := ℚ

/-- The element `q` of `CharMod b`. -/
def CharMod.of (b q : ℚ) : CharMod b := q

/-- The rational number underlying `m : CharMod b`. -/
def CharMod.val {b : ℚ} (m : CharMod b) : ℚ := m

variable (b : ℚ)

instance : AddCommGroup (CharMod b) := inferInstanceAs (AddCommGroup ℚ)
instance : Module ℚ (CharMod b) := inferInstanceAs (Module ℚ ℚ)
instance : Module (reesAlgebra ℚ ℚ) (CharMod b) := Module.compHom _ (chi b).toRingHom
instance : Module (reesAlgebra ℚ ℚ)ᵐᵒᵖ (CharMod b) :=
  Module.compHom _ ((chi b).toRingHom.fromOpposite fun _ _ => Commute.all _ _)
instance : IsScalarTower ℚ (reesAlgebra ℚ ℚ) (CharMod b) :=
  ⟨fun c u m => show chi b (c • u) * m.val = c * (chi b u * m.val) by
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
instance : IsScalarTower ℚ (reesAlgebra ℚ ℚ)ᵐᵒᵖ (CharMod b) :=
  ⟨fun c u m => show chi b (c • u.unop) * m.val = c * (chi b u.unop * m.val) by
    rw [map_smul, smul_eq_mul, mul_assoc]⟩
instance : SMulCommClass (reesAlgebra ℚ ℚ) (reesAlgebra ℚ ℚ)ᵐᵒᵖ (CharMod b) :=
  ⟨fun u v m => show chi b u * (chi b v.unop * m.val) = chi b v.unop * (chi b u * m.val) by
    ring⟩

/-- `ψ₀ = id`, the character of `ň⁻ = ℚ`. -/
abbrev ψ₀ : LieAlgebra.LieCharacter ℚ (⊤ : LieSubalgebra ℚ ℚ) := (⊤ : LieSubalgebra ℚ ℚ).incl

/-- `ρ₀ = id` on `ť = ℚ`. -/
abbrev ρ₀ : (⊤ : LieSubalgebra ℚ ℚ) →ₗ[ℚ] ℚ := (⊤ : LieSubalgebra ℚ ℚ).incl.toLinearMap

/-- `ť = ℚ` is abelian. -/
instance : IsLieAbelian (⊤ : LieSubalgebra ℚ ℚ) :=
  ⟨fun x y => Subtype.ext (show (x : ℚ) * y - y * x = 0 by ring)⟩

theorem top_normalizes_bot :∀ t ∈ (⊤ : LieSubalgebra ℚ ℚ), ∀ x ∈ (⊥ : LieSubalgebra ℚ ℚ),
    ⁅t, x⁆ ∈ (⊥ : LieSubalgebra ℚ ℚ) := by
  intro t _ x hx
  rw [LieSubalgebra.mem_bot] at hx ⊢
  rw [hx, lie_zero]

theorem relations_model_eq_bot :
    desymmetrizedKostantRelations (CharMod (-1)) ⊥ ⊤ ψ₀ = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ (⟨x, hx, m, rfl⟩ | ⟨y, m, rfl⟩) <;> rw [SetLike.mem_coe, Submodule.mem_bot]
  · have hx0 : x = 0 := by simpa using hx
    subst hx0
    show chi (-1) (gen ℚ 0) * m.val = 0
    rw [chi_gen, zero_mul, zero_mul]
  · show chi (-1) (gen ℚ (y : ℚ)) * m.val + (y : ℚ) * m.val = 0
    rw [chi_gen]
    ring

/-- Test (sign of `ψ`): with `ℏ ↦ -1`, `x̃ ↦ -x` on both sides and `ψ = id`, `κℏ` is nonzero
(`m ỹ + ψ(y) m = 0`); with the relation `m ỹ - ψ(y) m` it would vanish. -/
theorem desymmetrizedKostant_model_nontrivial :
    Nontrivial (DesymmetrizedKostant (CharMod (-1)) ⊥ ⊤ ψ₀) := by
  refine ⟨⟨Submodule.Quotient.mk (CharMod.of (-1) 1), 0, fun h => ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero, relations_model_eq_bot, Submodule.mem_bot] at h
  exact one_ne_zero (α := ℚ) h

/-- Test (the `−ρ` shift through the antipode): in the model, `t = 1 ∈ O(ť*)` acts on `κℏ` by
`χ(S(t̃ + ℏρ(t))) = χ(-t̃ + ℏρ(t)) = 1 - 1 = 0`. -/
theorem desymmetrizedKostant_model_cartanAction :
    DesymmetrizedKostant.cartanAction (CharMod (-1)) ⊥ ⊤ ⊤ ψ₀ top_normalizes_bot ρ₀ ⟨1, trivial⟩
      (Submodule.Quotient.mk (CharMod.of (-1) 1)) = Submodule.Quotient.mk (CharMod.of (-1) 0) :=
  congrArg Submodule.Quotient.mk (show chi (-1) (-gen ℚ 1 + (1 : ℚ) • hbar ℚ ℚ) * (1 : ℚ) = 0 by
    rw [map_add, map_smul, show chi (-1) (-gen ℚ 1) = -chi (-1) (gen ℚ 1) from map_neg _ _,
      chi_gen, chi_hbar]; norm_num)

/-- Test (the `−ρ` shift on `Mℏ(−ρ)`): the map `Mℏ(−ρ) → χ_{-1}` with `[1] ↦ 1` sends
`[1] · t` (`t = 1`) to `χ(t̃ + ℏρ(t)) = -2`. -/
theorem universalVerma_model_cartanAction :
    ∃ φ : UniversalVerma (⊥ : LieSubalgebra ℚ ℚ) →ₗ[reesAlgebra ℚ ℚ] CharMod (-1),
      φ (Submodule.Quotient.mk 1) = CharMod.of (-1) 1 ∧
      φ (UniversalVerma.cartanAction ⊥ ⊤ top_normalizes_bot ρ₀ ⟨1, trivial⟩
        (Submodule.Quotient.mk 1)) = CharMod.of (-1) (-2) := by
  refine ⟨Submodule.liftQ _ (LinearMap.toSpanSingleton _ _ (CharMod.of (-1) 1))
    (Submodule.span_le.2 ?_), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    show chi (-1) (gen ℚ 0) * (1 : ℚ) = 0
    rw [chi_gen]; ring
  · show chi (-1) 1 * (1 : ℚ) = 1
    rw [map_one, one_mul]
  · show chi (-1) (1 * (gen ℚ 1 + (1 : ℚ) • hbar ℚ ℚ)) * (1 : ℚ) = -2
    rw [one_mul, map_add, map_smul, chi_gen, chi_hbar]; norm_num

/-- Test (the `Z(Uℏ)`-action): in the model, the central `ℏ` acts on `κℏ(ℚ)` by
`χ(S(ℏ)) = χ(ℏ) = -1`. -/
theorem desymmetrizedKostant_model_centerAction :
    DesymmetrizedKostant.centerAction (CharMod (-1)) ⊥ ⊤ ψ₀ ⟨hbar ℚ ℚ, hbar_mem_center⟩
      (Submodule.Quotient.mk (CharMod.of (-1) 1)) = Submodule.Quotient.mk (CharMod.of (-1) (-1)) :=
  congrArg Submodule.Quotient.mk
    (show chi (-1) (reesAlgebra.antipode ℚ ℚ (hbar ℚ ℚ)).unop * (1 : ℚ) = -1 by
      rw [(antipode_gen_hbar (R := ℚ) (L := ℚ) 0).2, MulOpposite.unop_op, chi_hbar]; norm_num)

end Model

section Independent

open TensorProduct

variable {R : Type*} {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (Dh : HbarDiffOperators R L)

/-- The fields of the second copy are independent over the functions: `Uℏ → Dℏ` is injective. -/
theorem residual_injective : Function.Injective Dh.residual := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h := Dh.bijective_functions_residual.1 (a₁ := 1 ⊗ₜ u) (a₂ := 0) (by simp [hu])
  have e := congrArg (fun t => TensorProduct.lid R _
    ((Coalgebra.counit (R := R) (A := Dh.O)).rTensor (reesAlgebra R L) t)) h
  simpa using e

/-- `Dℏ` is not the zero ring. -/
theorem hbarDiffOperators_nontrivial [Nontrivial R] : Nontrivial Dh.D := by
  refine ⟨0, 1, fun h => ?_⟩
  have h1 := residual_injective Dh ((map_zero _).trans (h.trans (map_one Dh.residual).symm))
  have h2 := congrArg (fun u : reesAlgebra R L =>
    lift R (0 : L →ₗ⁅R⁆ R) ((u : (UniversalEnvelopingAlgebra R L)[X]).coeff 0)) h1
  simp at h2

/-- Over a field `Dℏ` is determined by the group. -/
theorem exists_algEquiv {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (Dh : HbarDiffOperators.{0, 0, 0} k L) [Module.Finite k (HopfAlgebra.PointDerivation k Dh.O)] :
    ∃ Φ : Dh.D ≃ₐ[k] (ComplementaryLemmas.HbarOperators.smash Dh.lie).D,
      (∀ f, Φ (Dh.functions f) = (ComplementaryLemmas.HbarOperators.smash Dh.lie).functions f) ∧
      (∀ u, Φ (Dh.residual u) = (ComplementaryLemmas.HbarOperators.smash Dh.lie).residual u) ∧
      (∀ u, Φ (Dh.reduced u) = (ComplementaryLemmas.HbarOperators.smash Dh.lie).reduced u) ∧
      ∀ x d, Φ (Dh.ad x d) = (ComplementaryLemmas.HbarOperators.smash Dh.lie).ad x (Φ d) :=
  ComplementaryLemmas.HbarOperators.exists_algEquiv_smash Dh

end Independent

section AdditiveGroup

open ComplementaryLemmas ComplementaryLemmas.RegularFunctions ComplementaryLemmas.HbarOperators TensorProduct

/-- The Lie algebra of the additive group has dimension one. -/
instance : Module.Finite ℚ (HopfAlgebra.PointDerivation ℚ (additive ℚ).Ring) :=
  Module.Finite.equiv (additiveLieEquiv ℚ).symm.toLinearEquiv

/-- The `ℏ`-differential operators on the additive group over `ℚ`. -/
def hbarAdditive : HbarDiffOperators ℚ ℚ := smash (additiveLieEquiv ℚ).symm

/-- A function on the additive group, as an operator. -/
def functionOperator : (additive ℚ).Ring →ₐ[ℚ] hbarAdditive.D := hbarAdditive.functions

/-- The coordinate `t` of the additive group, as an operator. -/
def coordinateOperator : hbarAdditive.D := functionOperator (additiveCoordinate ℚ)

/-- The coordinate is additive. -/
theorem comul_additiveCoordinate : Coalgebra.comul (R := ℚ) (additiveCoordinate ℚ) =
    additiveCoordinate ℚ ⊗ₜ 1 + 1 ⊗ₜ additiveCoordinate ℚ :=
  eval₂_ext fun x y => by
    refine ((additive ℚ).eval₂_comulAlgHom _ x y).trans ?_
    rw [map_add, eval₂_tmul, eval₂_tmul, map_one, map_one, mul_one, one_mul]
    rfl

/-- The vector field of `x` sends the coordinate to `x`. -/
theorem invariantDerivation_additiveCoordinate (x : ℚ) :
    Published3.invariantDerivation ℚ _ ((additiveLieEquiv ℚ).symm x) (additiveCoordinate ℚ) =
      algebraMap ℚ _ x := by
  change TensorProduct.rid ℚ _ ((HopfAlgebra.PointDerivation.toForm ℚ _
    ((additiveLieEquiv ℚ).symm x)).lTensor _ (Coalgebra.comul (R := ℚ) (additiveCoordinate ℚ))) = _
  have h := additiveLieEquiv_apply ((additiveLieEquiv ℚ).symm x)
  rw [LieEquiv.apply_symm_apply] at h
  rw [comul_additiveCoordinate, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← h,
    HopfAlgebra.PointDerivation.toForm_one, TensorProduct.tmul_zero, zero_add,
    TensorProduct.rid_tmul, Algebra.algebraMap_eq_smul_one]

/-- The commutator of `ℏ ∂/∂t` and `t` is `ℏ`. -/
theorem residual_coordinateOperator : hbarAdditive.residual (gen ℚ 1) * coordinateOperator -
    coordinateOperator * hbarAdditive.residual (gen ℚ 1) = hbarAdditive.residual (hbar ℚ ℚ) := by
  refine (hbarAdditive.residual_functions 1 _).trans ?_
  change _ * functionOperator (Published3.invariantDerivation ℚ _
    ((additiveLieEquiv ℚ).symm 1) (additiveCoordinate ℚ)) = _
  rw [invariantDerivation_additiveCoordinate, map_one, map_one, mul_one]

/-- The derivative of the translations `f ↦ f(t - s)` at `s = 0` sends `t` to `-1`. -/
theorem ad_coordinateOperator : hbarAdditive.ad 1 coordinateOperator = -1 := by
  refine (hbarAdditive.ad_functions 1 _).trans ?_
  have h : HopfAlgebra.antipode ℚ (additiveCoordinate ℚ) = -additiveCoordinate ℚ := rfl
  change functionOperator (HopfAlgebra.antipode ℚ (Published3.invariantDerivation ℚ _
    ((additiveLieEquiv ℚ).symm 1) (HopfAlgebra.antipode ℚ (additiveCoordinate ℚ)))) = _
  rw [h, map_neg, invariantDerivation_additiveCoordinate, map_one, map_neg,
    HopfAlgebra.antipode_one, map_neg, map_one]

/-- The additive group is commutative. -/
instance : Coalgebra.IsCocomm ℚ (additive ℚ).Ring where
  comm_comp_comul := LinearMap.ext fun f => eval₂_ext fun x y => by
    have h (t : (additive ℚ).Ring ⊗[ℚ] (additive ℚ).Ring) :
        (additive ℚ).eval₂ x y (TensorProduct.comm ℚ _ _ t) = (additive ℚ).eval₂ y x t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
      | tmul a b => rw [TensorProduct.comm_tmul, eval₂_tmul, eval₂_tmul, mul_comm]
    refine (h _).trans ?_
    rw [eval₂_comul, eval₂_comul, mul_comm]

/-- The right-invariant fields are the left-invariant fields with the other sign. -/
theorem reduced_gen_hbarAdditive (x : ℚ) :
    hbarAdditive.reduced (gen ℚ x) = -hbarAdditive.residual (gen ℚ x) :=
  smash_reduced_gen _ x

/-- For `ψ = 0` the relations do not contain the unit. -/
theorem one_notMem_whittakerRelations : 1 ∉ hbarAdditive.whittakerRelations ⊤ 0 := by
  let β := LinearEquiv.ofBijective _ hbarAdditive.bijective_functions_residual
  let φ : hbarAdditive.D →ₗ[ℚ] ℚ := TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    (Coalgebra.counit (R := ℚ) (A := hbarAdditive.O)) (chi 0).toLinearMap) ∘ₗ β.symm.toLinearMap
  have h (f : hbarAdditive.O) (u : reesAlgebra ℚ ℚ) :
      φ (hbarAdditive.functions f * hbarAdditive.residual u) =
        Coalgebra.counit (R := ℚ) f * chi 0 u := by
    have : β.symm (hbarAdditive.functions f * hbarAdditive.residual u) = f ⊗ₜ u :=
      β.symm_apply_apply (f ⊗ₜ u)
    change TensorProduct.lift _ (β.symm _) = _
    rw [this]
    rfl
  have h0 (y : ℚ) (d : hbarAdditive.D) : φ (d * hbarAdditive.reduced (gen ℚ y)) = 0 := by
    obtain ⟨s, rfl⟩ := β.surjective d
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, add_mul, map_add, hs, ht, add_zero]
    | tmul f u =>
      change φ (hbarAdditive.functions f * hbarAdditive.residual u * _) = 0
      rw [reduced_gen_hbarAdditive, mul_neg, mul_assoc, ← map_mul, map_neg, h, map_mul, chi_gen]
      simp
  have hφ : hbarAdditive.whittakerRelations ⊤ 0 ≤ LinearMap.ker φ := Submodule.span_le.2 <| by
    rintro _ ⟨y, b, rfl⟩
    rw [LieHom.zero_apply, zero_smul, sub_zero]
    exact h0 y b
  intro h1
  have h2 := h 1 1
  rw [map_one, map_one, mul_one, show φ 1 = 0 from hφ h1, Bialgebra.counit_one, one_mul,
    map_one] at h2
  exact zero_ne_one h2

/-- The coordinate `t` is not invariant under translations: its class is not in `K`. -/
theorem mk_coordinateOperator_notMem : Submodule.Quotient.mk coordinateOperator ∉
    hbarAdditive.kostantIndAlgebra ⊤ 0 := fun h => by
  have h1 := HbarDiffOperators.mk_mem_kostantIndAlgebra_iff.1 h ⟨1, trivial⟩
  change hbarAdditive.ad 1 _ ∈ _ at h1
  rw [ad_coordinateOperator, neg_mem_iff] at h1
  exact one_notMem_whittakerRelations h1

/-- The vector field `∂/∂t` sends the class of `t` to the class of `1`. -/
theorem kostantResidualAd_coordinateOperator :
    (hbarAdditive.kostantResidualAd ⊥ 0 (smashResidualAd (additiveLieEquiv ℚ).symm) 1
      ⟨Submodule.Quotient.mk coordinateOperator, by
        rw [(kostantIndAlgebra_bot _ 0).2]; trivial⟩).1 = Submodule.Quotient.mk 1 := by
  refine congrArg Submodule.Quotient.mk ((smashResidualAd_functions _ 1 _).trans ?_)
  change functionOperator (Published3.invariantDerivation ℚ _ ((additiveLieEquiv ℚ).symm 1)
    (additiveCoordinate ℚ)) = 1
  rw [invariantDerivation_additiveCoordinate, map_one, map_one]

end AdditiveGroup

end UniversalEnvelopingAlgebra.KostantSanity

