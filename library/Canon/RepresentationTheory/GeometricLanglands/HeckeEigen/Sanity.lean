import Canon.RepresentationTheory.GeometricLanglands.HeckeEigen
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u

noncomputable section

open CategoryTheory MonoidalCategory Polynomial TensorProduct

namespace HeckeEigenSanity

/-- For `k[X]` acting through `f`, an eigenvector with eigenvalue `p ↦ p(μ)` is exactly an
eigenvector of `f` with eigenvalue `μ` (Mathlib's `Module.End.HasEigenvector`).
Catalogue: rt-def-eigenvector-eigenvalue. -/
theorem hasEigenvector_aeval_iff {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    (f : Module.End k W) (μ : k) (w : W) :
    Algebra.HasEigenvector (aeval μ) (Module.AEval'.of f w) ↔ f.HasEigenvector μ w := by
  constructor
  · rintro ⟨hw, hne⟩
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h => hne (by rw [h, map_zero])⟩
    have h1 : (X : k[X]) • Module.AEval'.of f w = aeval μ X • Module.AEval'.of f w := hw X
    rw [Module.AEval'.X_smul_of, aeval_X, ← map_smul] at h1
    exact (Module.AEval'.of f).injective h1
  · rintro ⟨hw, hne⟩
    refine ⟨fun p => ?_, fun h => hne ((Module.AEval'.of f).injective (by rw [h, map_zero]))⟩
    have h1 : f w = μ • w := Module.End.mem_eigenspace_iff.1 hw
    calc p • Module.AEval'.of f w = Module.AEval'.of f (aeval f p w) :=
          (Module.AEval.of_aeval_smul ..).symm
      _ = Module.AEval'.of f (p.eval μ • w) := by
          rw [Module.End.aeval_apply_of_mem_apply_eq_smul h1]
      _ = aeval μ p • Module.AEval'.of f w := by rw [map_smul, coe_aeval_eq_eval]

/-- Degenerate case `A = k`: the only point of `Spec k` is the identity, whose eigenspace is all
of `W`.
Catalogue: rt-def-eigenvector-eigenvalue. -/
theorem eigenspace_self {k W : Type*} [Field k] [AddCommGroup W] [Module k W] :
    Algebra.eigenspace W (AlgHom.id k k) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => rfl

/-- For an abelian group `KtK = tK`, so the Hecke operator is `ρ(t)` on `K`-fixed vectors.
Catalogue: rt-def-hecke-eigenvalue. -/
theorem heckeOperator_apply_of_comm {k G V : Type*} [CommRing k] [CommGroup G] [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (K : Subgroup G) (t : G) (v : V)
    (hv : v ∈ Representation.invariants (ρ.comp K.subtype)) :
    ρ.heckeOperator K t v = ρ t v := by
  have hS : Representation.heckeCosets K t = {(QuotientGroup.mk t : G ⧸ K)} := by
    ext q
    simp only [Representation.heckeCosets, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [QuotientGroup.eq, mul_inv_rev, mul_comm t⁻¹ a⁻¹, inv_mul_cancel_right]
      exact K.inv_mem ha
    · rintro rfl
      exact ⟨1, K.one_mem, by rw [one_mul]⟩
  rw [Representation.heckeOperator, hS, finsum_mem_singleton]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K t
  rw [hh, map_mul, Module.End.mul_apply]
  exact congrArg (ρ t) (hv h)

/-- `Multiplicative ℤ` acting on `ℚ` by `n ↦ 2ⁿ`. -/
def twoPow : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun n := ((2 : ℚ) ^ Multiplicative.toAdd n) • LinearMap.id
  map_one' := by
    ext
    simp only [toAdd_one, zpow_ofNat, pow_zero, one_smul, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' m n := by
    ext
    simp only [toAdd_mul, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, mul_comm, one_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, Module.End.mul_apply]

/-- `K = 1`, `t = 1 ∈ ℤ`, `ρ(n) = 2ⁿ`: the Hecke eigenvalue is `h = 2` (not `2⁻¹`, which the double
coset of `t⁻¹` would give).
Catalogue: rt-def-hecke-eigenvalue. -/
theorem isHeckeEigenvalue_twoPow_iff (h : ℚ) :
    twoPow.IsHeckeEigenvalue ⊥ (Multiplicative.ofAdd 1) h ↔ h = 2 := by
  have hinv : ∀ v : ℚ, v ∈ Representation.invariants (twoPow.comp (⊥ : Subgroup _).subtype) := by
    rintro v ⟨g, hg⟩
    rw [Subgroup.mem_bot] at hg
    subst hg
    simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, map_one,
      Module.End.one_apply]
  constructor
  · rintro ⟨v, _, hne, hT⟩
    rw [heckeOperator_apply_of_comm _ _ _ _ (hinv v)] at hT
    simp only [twoPow, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul] at hT
    exact (mul_right_cancel₀ hne hT).symm
  · rintro rfl
    refine ⟨1, hinv 1, one_ne_zero, ?_⟩
    rw [heckeOperator_apply_of_comm _ _ _ _ (hinv 1)]
    simp only [twoPow, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_ofNat, pow_one,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]

/-- Degenerate case `K = G` (here `G = ℤ`, trivial action): `KtK/K` is one coset, the Hecke operator
is the identity on `K`-fixed vectors, and the eigenvalue is `1`.
Catalogue: rt-def-hecke-eigenvalue. -/
theorem isHeckeEigenvalue_top_trivial :
    (Representation.trivial ℚ (Multiplicative ℤ) ℚ).IsHeckeEigenvalue ⊤
      (Multiplicative.ofAdd 1) 1 := by
  have hinv : (1 : ℚ) ∈ Representation.invariants
      ((Representation.trivial ℚ (Multiplicative ℤ) ℚ).comp (⊤ : Subgroup _).subtype) :=
    fun g => by
      simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
        Representation.isTrivial_def, LinearMap.id_coe, id_eq]
  refine ⟨1, hinv, one_ne_zero, ?_⟩
  rw [heckeOperator_apply_of_comm _ _ _ _ hinv]
  simp only [Representation.isTrivial_def, LinearMap.id_coe, id_eq, smul_eq_mul, mul_one]

/-- When the `K`-fixed vectors form a line, the Hecke eigenvalue does not depend on the
chosen fixed vector.
Catalogue: rt-def-hecke-eigenvalue. -/
theorem isHeckeEigenvalue_unique {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (K : Subgroup G) (t : G)
    (hK : Module.finrank k (Representation.invariants (ρ.comp K.subtype)) = 1) {h h' : k}
    (hh : ρ.IsHeckeEigenvalue K t h) (hh' : ρ.IsHeckeEigenvalue K t h') : h = h' := by
  obtain ⟨v, hv, hv0, hTv⟩ := hh
  obtain ⟨w, hw, hw0, hTw⟩ := hh'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : Representation.invariants
    (ρ.comp K.subtype)) (fun e => hv0 (congrArg Subtype.val e))).1 hK ⟨w, hw⟩
  have hc' : c • v = w := congrArg Subtype.val hc
  have hsw : h • w = h' • w := by rw [← hTw, ← hc', map_smul, hTv, smul_comm]
  exact smul_left_injective k hw0 hsw

/-- Test (Frenkel, p. 22): `h_{1,p}` is independent of the choice of the `GL₂(ℤ_p)`-fixed vector
`v_p`, which is unique up to a nonzero scalar.
Catalogue: rt-def-hecke-eigenvalue. -/
theorem isLocalHeckeEigenvalue_unique (p : ℕ) [Fact p.Prime] {k V : Type*} [Field k]
    [AddCommGroup V] [Module k V] (ρ : Representation k (GL (Fin 2) ℚ_[p]) V)
    (hK : Module.finrank k (Representation.invariants
      (ρ.comp (Matrix.GeneralLinearGroup.padicIntSubgroup p).subtype)) = 1) {h h' : k}
    (hh : ρ.IsLocalHeckeEigenvalue p h) (hh' : ρ.IsLocalHeckeEigenvalue p h') : h = h' :=
  isHeckeEigenvalue_unique ρ _ _ hK hh hh'

/-- `H_{1,p}` is the operator of the double coset of `diag(p, 1)`, of determinant valuation one:
`‖det diag(p, 1)‖_p = p⁻¹` (not `p`, which `diag(p⁻¹, 1)` would give).
Catalogue: rt-def-hecke-eigenvalue. -/
theorem norm_det_diagPrimeOne (p : ℕ) [Fact p.Prime] :
    ‖((Matrix.GeneralLinearGroup.diagPrimeOne p : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = (p : ℝ)⁻¹ := by
  have h : ((Matrix.GeneralLinearGroup.diagPrimeOne p : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]) = Matrix.diagonal ![(p : ℚ_[p]), 1] := rfl
  rw [h]
  simp only [Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, Padic.norm_p]

/-- Agreement with Mathlib: `heckeCosets K t` is the image in `G ⧸ K` of the double coset
`DoubleCoset.doubleCoset t K K = KtK`.
Catalogue: rt-def-hecke-eigenvalue. -/
theorem heckeCosets_eq_image_doubleCoset {G : Type*} [Group G] (K : Subgroup G) (t : G) :
    Representation.heckeCosets K t =
      (QuotientGroup.mk : G → G ⧸ K) '' DoubleCoset.doubleCoset t K K := by
  ext q
  simp only [Representation.heckeCosets, Set.mem_ofPred_eq, Set.mem_image,
    DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a * t * 1, ⟨a, ha, 1, K.one_mem, rfl⟩, by rw [mul_one]⟩
  · rintro ⟨g, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, QuotientGroup.eq.2 (by rwa [inv_mul_cancel_left])⟩

/-- Every element of `GL₂(ℤ_p)` has a determinant of `p`-adic norm one. -/
theorem norm_det_of_mem_padicIntSubgroup (p : ℕ) [Fact p.Prime] {g : GL (Fin 2) ℚ_[p]}
    (hg : g ∈ Matrix.GeneralLinearGroup.padicIntSubgroup p) :
    ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ = 1 := by
  obtain ⟨g', rfl⟩ := hg
  have h := congrArg Units.val
    (Matrix.GeneralLinearGroup.map_det (PadicInt.Coe.ringHom (p := p)) g')
  rw [Matrix.GeneralLinearGroup.val_det_apply, Units.coe_map] at h
  rw [h]
  change ‖((Matrix.GeneralLinearGroup.det g' : ℤ_[p]) : ℚ_[p])‖ = 1
  rw [PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_units]

/-- `diag(p, 1) ∉ GL₂(ℤ_p)`: its determinant `p` is not a `p`-adic unit.
Catalogue: rt-def-hecke-eigenvalue. -/
theorem diagPrimeOne_notMem_padicIntSubgroup (p : ℕ) [Fact p.Prime] :
    Matrix.GeneralLinearGroup.diagPrimeOne p ∉ Matrix.GeneralLinearGroup.padicIntSubgroup p :=
  fun h => by
    have h1 := norm_det_of_mem_padicIntSubgroup p h
    rw [norm_det_diagPrimeOne, inv_eq_one, Nat.cast_eq_one] at h1
    exact (Fact.out : p.Prime).one_lt.ne' h1

/-- The unipotent `[[1, 1], [0, 1]]` of `GL₂(ℚ_p)`. -/
def upperUnipotent (p : ℕ) [Fact p.Prime] : GL (Fin 2) ℚ_[p] :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by
    simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, one_ne_zero,
      not_false_eq_true])

/-- `[[1, 1], [0, 1]]` is a non-identity element of `GL₂(ℤ_p)`.
Catalogue: rt-def-hecke-eigenvalue. -/
theorem upperUnipotent_mem_padicIntSubgroup (p : ℕ) [Fact p.Prime] :
    upperUnipotent p ∈ Matrix.GeneralLinearGroup.padicIntSubgroup p ∧ upperUnipotent p ≠ 1 := by
  refine ⟨⟨⟨!![1, 1; 0, 1], !![1, -1; 0, 1], ?_, ?_⟩, Units.ext ?_⟩, fun h => ?_⟩
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_one, mul_zero, add_zero, mul_neg, neg_add_cancel, neg_zero, zero_add]
  · rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    simp only [mul_one, mul_zero, add_zero, zero_add, add_neg_cancel]
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · have h01 := congrArg (fun g : GL (Fin 2) ℚ_[p] => (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1) h
    exact one_ne_zero h01

/-- `∑ᶠ i ∈ s, c = |s| • c` (both sides `0` when `s` is infinite). -/
theorem finsum_mem_const {α M : Type*} [AddCommMonoid M] (s : Set α) (c : M) :
    ∑ᶠ _ ∈ s, c = s.ncard • c := by
  rcases s.finite_or_infinite with hs | hs
  · rw [finsum_mem_eq_finite_toFinset_sum _ hs, Finset.sum_const, Set.ncard_eq_toFinset_card s hs]
  · rw [hs.ncard, zero_smul]
    by_cases hc : c = 0
    · rw [hc, finsum_mem_zero]
    · exact finsum_mem_eq_zero_of_infinite (by rwa [Function.support_const hc, Set.inter_univ])

/-- `g ↦ ‖det g‖_p` on `ℝ`: a one-dimensional representation of `GL₂(ℚ_p)`, trivial on `GL₂(ℤ_p)`
and equal to `p⁻¹` on `GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p)`. -/
def normDet (p : ℕ) [Fact p.Prime] : Representation ℝ (GL (Fin 2) ℚ_[p]) ℝ where
  toFun g := ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ • LinearMap.id
  map_one' := by
    rw [Units.val_one, Matrix.det_one, norm_one, one_smul, Module.End.one_eq_id]
  map_mul' g h := by
    ext
    simp only [Units.val_mul, Matrix.det_mul, norm_mul, LinearMap.smul_apply, LinearMap.id_apply,
      Module.End.mul_apply, smul_eq_mul, mul_assoc]

/-- `normDet p g = ‖det g‖_p • id`. -/
theorem normDet_apply (p : ℕ) [Fact p.Prime] (g : GL (Fin 2) ℚ_[p]) :
    normDet p g = ‖(g : Matrix (Fin 2) (Fin 2) ℚ_[p]).det‖ • LinearMap.id :=
  rfl

/-- For `ρ = ‖det‖_p`, which is trivial on `GL₂(ℤ_p)`, the local Hecke eigenvalue is
`|GL₂(ℤ_p) diag(p, 1) GL₂(ℤ_p) / GL₂(ℤ_p)| · p⁻¹` (not the value `1` of `t = 1`, nor the
`|⋯| · p` of `t = diag(p, 1)⁻¹`).
Catalogue: rt-def-hecke-eigenvalue. -/
theorem isLocalHeckeEigenvalue_normDet_iff (p : ℕ) [Fact p.Prime] (h : ℝ) :
    (normDet p).IsLocalHeckeEigenvalue p h ↔
      h = (Representation.heckeCosets (Matrix.GeneralLinearGroup.padicIntSubgroup p)
        (Matrix.GeneralLinearGroup.diagPrimeOne p)).ncard * (p : ℝ)⁻¹ := by
  set K := Matrix.GeneralLinearGroup.padicIntSubgroup p
  set t := Matrix.GeneralLinearGroup.diagPrimeOne p
  set c : ℝ := (Representation.heckeCosets K t).ncard * (p : ℝ)⁻¹
  have hinv : ∀ v : ℝ, v ∈ Representation.invariants ((normDet p).comp K.subtype) := fun v g => by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, normDet_apply,
      norm_det_of_mem_padicIntSubgroup p g.2, one_smul,
      LinearMap.id_apply]
  have hout : ∀ q ∈ Representation.heckeCosets K t,
      normDet p (Quotient.out q) = (p : ℝ)⁻¹ • LinearMap.id := by
    rintro q ⟨a, ha, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (a * t)
    rw [hk, normDet_apply, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, norm_mul,
      norm_mul, norm_det_of_mem_padicIntSubgroup p ha, norm_det_of_mem_padicIntSubgroup p k.2,
      norm_det_diagPrimeOne, one_mul, mul_one]
  have hT : ∀ v : ℝ, (normDet p).heckeOperator K t v = c • v := fun v => by
    rw [Representation.heckeOperator, finsum_mem_congr rfl hout, finsum_mem_const,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, LinearMap.smul_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨v, _, hne, hv⟩
    rw [hT, smul_eq_mul, smul_eq_mul] at hv
    exact (mul_right_cancel₀ hne hv).symm
  · rintro rfl
    exact ⟨1, hinv 1, one_ne_zero, hT 1⟩

/-- `oblvHecke` is given by right adjoint data: maps `m → oblvHecke(h)` are maps
`m ⊗ O_Z → oblv_{Hecke,Z}(h)`.
Catalogue: rt-con-forgetful-functor-oblv-hecke-hecke-m. -/
theorem oblvHecke_homEquiv {H M MZ : Type*} [Category H] [Category M] [Category MZ]
    (oblvZ : H ⥤ MZ) (unitZ : M ⥤ MZ) [unitZ.IsLeftAdjoint] (m : M) (x : H) :
    Nonempty ((m ⟶ (oblvHecke oblvZ unitZ).obj x) ≃ (unitZ.obj m ⟶ oblvZ.obj x)) :=
  ⟨((Adjunction.ofIsLeftAdjoint unitZ).homEquiv m (oblvZ.obj x)).symm⟩

/-- Take `Z = Spec S` affine and `M = Mod_R`, and replace `Hecke(Z, M)` by
`M ⊗ QCoh(Z) = Mod_S` itself. Then `oblvHecke` is the global sections functor, which is
restriction of scalars along `R → S`.
Catalogue: rt-con-forgetful-functor-oblv-hecke-hecke-m. -/
theorem oblvHecke_extendScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    Nonempty (oblvHecke (𝟭 (ModuleCat.{u} S)) (ModuleCat.extendScalars.{u, u, u} f) ≅
      ModuleCat.restrictScalars.{u} f) :=
  ⟨Functor.leftUnitor _ ≪≫
    (Adjunction.ofIsLeftAdjoint _).rightAdjointUniq (ModuleCat.extendRestrictScalarsAdj f)⟩

section Gamma

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} (L : F.NonUnitalLaxBraided)

/-- `Γ_!(Ỹ, O_Ỹ)` is commutative: the multiplication is invariant under the braiding.
Catalogue: rt-con-commutative-algebra-structure-module-structure. -/
theorem unitMul_comm : (β_ _ _).hom ≫ L.unitMul = L.unitMul := by
  simp only [Functor.NonUnitalLaxBraided.unitMul]
  rw [← Category.assoc, ← L.braided, Category.assoc, ← F.map_comp, braiding_leftUnitor,
    ← unitors_equal]

/-- `Γ_!(Ỹ, M)` is a module: `(a b) m = a (b m)`.
Catalogue: rt-con-commutative-algebra-structure-module-structure. -/
theorem unitSmul_assoc (M : C) :
    L.unitMul ▷ F.obj M ≫ L.unitSmul M =
      (α_ _ _ _).hom ≫ F.obj (𝟙_ C) ◁ L.unitSmul M ≫ L.unitSmul M := by
  simp only [Functor.NonUnitalLaxBraided.unitMul, Functor.NonUnitalLaxBraided.unitSmul,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (L.μ_natural_left (λ_ (𝟙_ C)).hom M),
    reassoc_of% (L.μ_natural_right (𝟙_ C) (λ_ M).hom),
    ← reassoc_of% (L.associativity (𝟙_ C) (𝟙_ C) M), ← F.map_comp, ← F.map_comp, ← F.map_comp]
  congr 3
  monoidal

end Gamma

/-- `Γ(Spec S, -) = restrictScalars f : Mod_S → Mod_R` with `μ : M ⊗_R N → M ⊗_S N`. -/
def gammaAffine {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (ModuleCat.restrictScalars.{u} f).NonUnitalLaxBraided where
  μ := Functor.LaxMonoidal.μ _
  μ_natural_left g X' := Functor.LaxMonoidal.μ_natural_left _ g X'
  μ_natural_right X' g := Functor.LaxMonoidal.μ_natural_right _ X' g
  associativity X Y Z := Functor.LaxMonoidal.associativity _ X Y Z
  braided X Y := ModuleCat.MonoidalCategory.tensor_ext fun x y => by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [ModuleCat.restrictScalars_μ_tmul]

/-- `Γ(Spec ℚ, -) : Mod_ℚ → Mod_ℤ` is non-unital lax braided.
Catalogue: rt-con-commutative-algebra-structure-module-structure. -/
theorem nonUnitalLaxBraided_restrictScalars_nonempty :
    Nonempty (Functor.NonUnitalLaxBraided (ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ))) :=
  ⟨gammaAffine _⟩

/-- In the affine model the algebra `Γ(Spec S, O) = S` has the ring multiplication of `S`.
Catalogue: rt-con-commutative-algebra-structure-module-structure. -/
theorem gammaAffine_unitMul_tmul {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (s s' : S) :
    (gammaAffine f).unitMul.hom
      ((show (ModuleCat.restrictScalars.{u} f).obj (𝟙_ (ModuleCat.{u} S)) from s) ⊗ₜ[R]
        (show (ModuleCat.restrictScalars.{u} f).obj (𝟙_ (ModuleCat.{u} S)) from s')) = s * s' := by
  simp only [Functor.NonUnitalLaxBraided.unitMul, gammaAffine, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  erw [ModuleCat.restrictScalars_μ_tmul, ModuleCat.restrictScalars.map_apply,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  rfl

end HeckeEigenSanity
