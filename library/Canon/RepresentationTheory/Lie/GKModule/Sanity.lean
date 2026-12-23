import Canon.RepresentationTheory.Lie.GKModule
import Canon.Lemmas.RepresentationTheory.ContinuousIrrepUnitary
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Rank

section GKModule

open MeasureTheory
open scoped Manifold ContDiff

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section Helpers

variable {K : Type*} [Group K]

private theorem equiv_map_apply {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂]
    [Module ℂ W₂] {ρ : Representation ℂ K W₁} {σ : Representation ℂ K W₂} (φ : ρ.Equiv σ)
    (g : K) (v : W₁) : φ (ρ g v) = σ g (φ v) :=
  LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g) v

private theorem eq_zero_of_eq_neg {n : ℕ} {x : Fin n → ℂ} (h : x = -x) : x = 0 :=
  funext fun i => by
    have := congrFun h i
    simp only [Pi.neg_apply] at this
    simp only [Pi.zero_apply]
    linear_combination (1 / 2 : ℂ) * this

/-- Every representation on a one-dimensional space is irreducible. -/
private theorem isIrreducible_of_finrank_eq_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K W) (h : Module.finrank ℂ W = 1) : ρ.IsIrreducible := by
  have hs : IsSimpleOrder (Submodule ℂ W) :=
    (isSimpleModule_iff ..).mp (isSimpleModule_iff_finrank_eq_one.mpr h)
  refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun s => ?_ }
  · exact (bot_ne_top : (⊥ : Submodule ℂ W) ≠ ⊤) (congrArg Subrepresentation.toSubmodule e)
  · rcases hs.eq_bot_or_eq_top s.toSubmodule with h | h
    · exact Or.inl (Subrepresentation.ext h)
    · exact Or.inr (Subrepresentation.ext h)

variable (K) in
/-- The trivial character of `K` on `ℂ¹`. -/
abbrev trivialIrrep [TopologicalSpace K] : ContinuousIrrep K where
  n := 1
  rep := Representation.trivial ℂ K (Fin 1 → ℂ)
  continuous_apply _ := continuous_const
  isIrreducible := isIrreducible_of_finrank_eq_one _ (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_unique])

variable (K) in
/-- The class of the trivial character in `K̂`. -/
abbrev trivialClass [TopologicalSpace K] [CompactSpace K] : UnitaryDual K :=
  Quotient.mk _ (trivialIrrep K)

/-- The sign character `u ↦ u` of `ℤˣ = {±1}` on `ℂ¹`. -/
def signRep : Representation ℂ ℤˣ (Fin 1 → ℂ) where
  toFun u := ((u : ℤ) : ℂ) • LinearMap.id
  map_one' := LinearMap.ext fun v => by simp only [Units.val_one, Int.cast_one, one_smul,
      LinearMap.id_coe, id_eq, Module.End.one_apply]
  map_mul' a b := LinearMap.ext fun v => by
    simp only [Units.val_mul, Int.cast_mul, mul_smul, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq]

/-- The sign character of `ℤˣ` as a continuous irreducible representation. -/
abbrev signIrrep : ContinuousIrrep ℤˣ where
  n := 1
  rep := signRep
  continuous_apply v :=
    (continuous_of_discreteTopology (f := fun n : ℤ => ((n : ℂ) • v : Fin 1 → ℂ))).comp
      Units.continuous_val
  isIrreducible := isIrreducible_of_finrank_eq_one _ (by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_unique])

/-- `ℤˣ = {±1}` with the indiscrete topology: compact, and its sign character is not continuous. -/
def IndiscreteIntUnits : Type := ℤˣ

instance : Group IndiscreteIntUnits := inferInstanceAs (Group ℤˣ)

instance : TopologicalSpace IndiscreteIntUnits := ⊤

instance : Finite IndiscreteIntUnits := inferInstanceAs (Finite ℤˣ)

/-- The sign character of `ℤˣ` on `ℂ¹`, for the indiscrete topology. -/
def signRepIndiscrete : Representation ℂ IndiscreteIntUnits (Fin 1 → ℂ) := signRep

/-- The character `t ↦ e^{it}` of `ℝ` (written multiplicatively) on `ℂ`. -/
noncomputable def expChar : Representation ℂ (Multiplicative ℝ) ℂ where
  toFun t := Complex.exp (((Multiplicative.toAdd t : ℝ) : ℂ) * Complex.I) • LinearMap.id
  map_one' := LinearMap.ext fun v => by simp only [toAdd_one, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul, LinearMap.id_coe, id_eq, Module.End.one_apply]
  map_mul' s t := LinearMap.ext fun v => by
    simp only [toAdd_mul, Complex.ofReal_add, add_mul, Complex.exp_add, LinearMap.smul_apply,
      LinearMap.id_coe, id_eq, smul_eq_mul, Module.End.mul_apply]
    ring

end Helpers

section UnitaryDual

/-- The trivial and the sign character of `ℤˣ` are distinct points of `K̂`. -/
theorem trivialClass_ne_sign : trivialClass ℤˣ ≠ Quotient.mk _ signIrrep := by
  intro h
  obtain ⟨e⟩ := Quotient.exact h
  have h1 : e (fun _ => 1) = signRep (-1) (e (fun _ => 1)) := equiv_map_apply e (-1) _
  have h2 : e (fun _ => 1) = 0 := eq_zero_of_eq_neg (by simpa only [signRep, MonoidHom.coe_mk,
      OneHom.coe_mk, Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, neg_smul, one_smul] using h1)
  have h3 := congrFun (EquivLike.injective e (h2.trans (map_zero e).symm)) ⟨0, Nat.one_pos⟩
  exact one_ne_zero h3

end UnitaryDual

namespace ContinuousIrrep

/-- Continuity excludes: for the indiscrete topology on a group, the only continuous irreducible
representations are trivial, so a sign character is none of them. -/
theorem rep_eq_one_of_indiscrete {K : Type} [Group K] [TopologicalSpace K]
    (hK : ∀ U : Set K, IsOpen U → U = ∅ ∨ U = Set.univ) (σ : ContinuousIrrep K) (k : K) :
    σ.rep k = 1 := by
  refine LinearMap.ext fun v => ?_
  by_contra h
  obtain ⟨U, W, hU, -, hkU, h1W, hd⟩ := t2_separation h
  rcases hK _ (hU.preimage (σ.continuous_apply v)) with e | e
  · exact Set.eq_empty_iff_forall_notMem.mp e k hkU
  · have h1 : (1 : K) ∈ (fun k => σ.rep k v) ⁻¹' U := e ▸ Set.mem_univ _
    rw [Set.mem_preimage, map_one] at h1
    exact Set.disjoint_left.mp hd h1 h1W

end ContinuousIrrep

section UnitaryModels

open Matrix

namespace ContinuousIrrep

/-- Every class of the unitary dual of a compact group has a model by unitary matrices. -/
theorem exists_unitary_model {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] (c : UnitaryDual K) :
    ∃ τ : ContinuousIrrep K, (Quotient.mk _ τ : UnitaryDual K) = c ∧
      ∀ k, LinearMap.toMatrix' (τ.rep k) ∈ unitaryGroup (Fin τ.n) ℂ := by
  refine Quotient.inductionOn c fun σ => ?_
  obtain ⟨τ, h, hu⟩ := exists_equiv_unitary σ
  exact ⟨τ, (Quotient.sound h).symm, hu⟩

/-- Two unitary models of one class are unitarily equivalent, so `UnitaryDual` is the set of
classes of irreducible unitary representations up to unitary equivalence. -/
theorem exists_unitary_intertwiner {K : Type*} [Group K] [TopologicalSpace K]
    {σ τ : ContinuousIrrep K} (hσ : ∀ k, LinearMap.toMatrix' (σ.rep k) ∈ unitaryGroup (Fin σ.n) ℂ)
    (hτ : ∀ k, LinearMap.toMatrix' (τ.rep k) ∈ unitaryGroup (Fin τ.n) ℂ) (h : σ ≈ τ) :
    ∃ U : Matrix (Fin τ.n) (Fin σ.n) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      ∀ k, U * LinearMap.toMatrix' (σ.rep k) = LinearMap.toMatrix' (τ.rep k) * U := by
  obtain ⟨e⟩ := h
  set M : Matrix (Fin τ.n) (Fin σ.n) ℂ := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap with hM
  set N : Matrix (Fin σ.n) (Fin τ.n) ℂ := LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap
    with hN
  have hMN : M * N = 1 := by
    rw [hM, hN, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hNM : N * M = 1 := by
    rw [hM, hN, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hi (k : K) : M * LinearMap.toMatrix' (σ.rep k) = LinearMap.toMatrix' (τ.rep k) * M := by
    rw [hM, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    exact congrArg _ (e.isIntertwining' k)
  have hi' : ∀ k, Mᴴ * LinearMap.toMatrix' (τ.rep k) = LinearMap.toMatrix' (σ.rep k) * Mᴴ := by
    intro k
    have h1 := congrArg conjTranspose (hi k)
    rw [conjTranspose_mul, conjTranspose_mul] at h1
    have hA : LinearMap.toMatrix' (σ.rep k) * (LinearMap.toMatrix' (σ.rep k))ᴴ = 1 :=
      mem_unitaryGroup_iff.1 (hσ k)
    have hB : (LinearMap.toMatrix' (τ.rep k))ᴴ * LinearMap.toMatrix' (τ.rep k) = 1 :=
      mem_unitaryGroup_iff'.1 (hτ k)
    calc Mᴴ * LinearMap.toMatrix' (τ.rep k)
        = LinearMap.toMatrix' (σ.rep k) * (LinearMap.toMatrix' (σ.rep k))ᴴ * Mᴴ *
            LinearMap.toMatrix' (τ.rep k) := by rw [hA, Matrix.one_mul]
      _ = LinearMap.toMatrix' (σ.rep k) * Mᴴ * ((LinearMap.toMatrix' (τ.rep k))ᴴ *
            LinearMap.toMatrix' (τ.rep k)) := by
          rw [Matrix.mul_assoc _ (LinearMap.toMatrix' (σ.rep k))ᴴ, h1]
          simp only [Matrix.mul_assoc]
      _ = LinearMap.toMatrix' (σ.rep k) * Mᴴ := by rw [hB, Matrix.mul_one]
  let L : σ.rep.IntertwiningMap σ.rep :=
    { toLinearMap := Matrix.toLin' (Mᴴ * M)
      isIntertwining' := fun k => by
        refine LinearMap.toMatrix'.injective ?_
        rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
          Matrix.mul_assoc, hi, ← Matrix.mul_assoc, hi', Matrix.mul_assoc] }
  have := σ.isIrreducible
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := σ.rep)).2 L
  have hP : Mᴴ * M = c • 1 := by
    have h1 := congrArg (fun f => LinearMap.toMatrix' f.toLinearMap) hc
    simp only [Representation.IntertwiningMap.algebraMap_apply, L,
      LinearMap.toMatrix'_toLin'] at h1
    rw [← h1, Representation.IntertwiningMap.toLinearMap_smul, map_smul]
    exact congrArg (c • ·) LinearMap.toMatrix'_id
  have hne : Nonempty (Fin σ.n) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    obtain ⟨a, b, hab⟩ := exists_pair_ne (Subrepresentation σ.rep)
    exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨i⟩ := hne
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ (r : ℂ) = c := by
    refine ⟨∑ j, Complex.normSq (M j i), ?_, ?_⟩
    · refine Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ?_
      by_contra hz
      push Not at hz
      have h1 := congrFun (congrFun hNM i) i
      rw [mul_apply, one_apply_eq] at h1
      refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun j hj => ?_))
      rw [Complex.normSq_eq_zero.1 (le_antisymm (hz j hj) (Complex.normSq_nonneg _)), mul_zero]
    · have h1 := congrFun (congrFun hP i) i
      simp only [mul_apply, conjTranspose_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one] at h1
      rw [← h1]
      push_cast
      exact Finset.sum_congr rfl fun j _ => Complex.normSq_eq_conj_mul_self
  have hQ : M * Mᴴ = (r : ℂ) • 1 := by
    have h1 : Mᴴ = (r : ℂ) • N := by
      have := congrArg (· * N) hP
      simpa [Matrix.mul_assoc, hMN] using this
    rw [h1, Matrix.mul_smul, hMN]
  have hsq : ((√r : ℂ))⁻¹ * (√r : ℂ)⁻¹ * r = 1 := by
    have h1 : (√r : ℂ) * (√r : ℂ) = r := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    have h0 : (√r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr).ne'
    rw [← h1]
    field_simp
  refine ⟨(√r : ℂ)⁻¹ • M, ?_, ?_, fun k => by rw [Matrix.smul_mul, Matrix.mul_smul, hi]⟩
  · rw [conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, hP, smul_smul, smul_smul, hsq, one_smul]
  · rw [conjTranspose_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, hQ, smul_smul, smul_smul, hsq, one_smul]

/-- A faithful example of dimension two: the standard representation of `SU(2)`, which is unitary
and inequivalent to every character. -/
theorem exists_two_dim_specialUnitary :
    ∃ σ : ContinuousIrrep (specialUnitaryGroup (Fin 2) ℂ),
      (∃ e : (Fin σ.n → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ), ∀ g v, e (σ.rep g v) = g.1 *ᵥ e v) ∧
      ∀ τ : ContinuousIrrep (specialUnitaryGroup (Fin 2) ℂ), τ.n = 1 → ¬σ ≈ τ :=
  exists_standard_specialUnitary

/-- The trivial representation on `ℂ²` is none: it is reducible. -/
theorem rep_ne_trivial_of_n_eq_two {K : Type*} [Group K] [TopologicalSpace K]
    (σ : ContinuousIrrep K) (hn : σ.n = 2) : ¬ ∀ k, σ.rep k = 1 := by
  intro h1
  let e : Submodule ℂ (Fin σ.n → ℂ) ≃o Subrepresentation σ.rep :=
    { toFun s := ⟨s, fun g v hv => by rw [h1 g]; exact hv⟩
      invFun s := s.toSubmodule
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }
  have : IsSimpleOrder (Submodule ℂ (Fin σ.n → ℂ)) := e.isSimpleOrder_iff.mpr σ.isIrreducible
  have h := isSimpleModule_iff_finrank_eq_one.mp ((isSimpleModule_iff ..).mpr this)
  rw [Module.finrank_fin_fun] at h
  omega

/-- Over a commutative group the representations are the continuous characters: they have
dimension one. So an indecomposable representation of dimension two of the integers is none. -/
theorem n_eq_one_of_isMulCommutative {K : Type} [Group K] [IsMulCommutative K]
    [TopologicalSpace K] (σ : ContinuousIrrep K) : σ.n = 1 := by
  have := σ.isIrreducible
  rw [← Module.finrank_fin_fun ℂ (n := σ.n)]
  exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative σ.rep

/-- The zero representation is none: an irreducible representation has positive dimension. -/
theorem n_pos {K : Type} [Group K] [TopologicalSpace K] (σ : ContinuousIrrep K) : 0 < σ.n := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have hs : Subsingleton (Fin σ.n → ℂ) := by
    rw [h]
    infer_instance
  have := σ.isIrreducible
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Subrepresentation σ.rep)
  exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

end ContinuousIrrep

end UnitaryModels

section Vectors

/-- Degenerate case: the unitary dual of the trivial group is a single point. -/
theorem UnitaryDual.subsingleton_unit_and_nonempty :
    Subsingleton (UnitaryDual Unit) ∧ Nonempty (UnitaryDual Unit) := by
  refine ⟨⟨fun a b => Quotient.inductionOn₂ a b fun σ τ => Quotient.sound ?_⟩,
    ⟨trivialClass Unit⟩⟩
  have hrep : ∀ (ρ : ContinuousIrrep Unit) g, ρ.rep g = 1 := fun ρ g => by
    rw [Subsingleton.elim g 1, map_one]
  have hn : ∀ ρ : ContinuousIrrep Unit, ρ.n = 1 := fun ρ => by
    let e : Submodule ℂ (Fin ρ.n → ℂ) ≃o Subrepresentation ρ.rep :=
      { toFun s := ⟨s, fun g v hv => by rw [hrep ρ g]; exact hv⟩
        invFun s := s.toSubmodule
        left_inv _ := rfl
        right_inv _ := rfl
        map_rel_iff' := Iff.rfl }
    have : IsSimpleOrder (Submodule ℂ (Fin ρ.n → ℂ)) := e.isSimpleOrder_iff.mpr ρ.isIrreducible
    have h := isSimpleModule_iff_finrank_eq_one.mp ((isSimpleModule_iff ..).mpr this)
    rwa [Module.finrank_fin_fun] at h
  have e := LinearEquiv.ofFinrankEq (Fin σ.n → ℂ) (Fin τ.n → ℂ) (by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun, hn σ, hn τ])
  exact ⟨Representation.Equiv.mk e fun g => by rw [hrep σ g, hrep τ g]; rfl⟩

/-- The isotypic subspace of the trivial `K`-type is the space of `K`-invariant vectors. -/
theorem Representation.isotypicSubspace_trivialClass {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V) :
    ρ.isotypicSubspace (trivialClass K) = ρ.invariants := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro U ⟨τ, h, hτ, ⟨e⟩⟩ u hu
    obtain ⟨f⟩ := Quotient.exact hτ
    refine (ρ.mem_invariants u).mpr fun k => ?_
    have h2 : (e.trans f) (ρ.subrepresentation U h k ⟨u, hu⟩) = (e.trans f) ⟨u, hu⟩ :=
      equiv_map_apply (e.trans f) k ⟨u, hu⟩
    exact congrArg Subtype.val (EquivLike.injective _ h2)
  · intro v hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact zero_mem _
    have hfix : ∀ k, ∀ u ∈ ℂ ∙ v, ρ k u = u := by
      intro k u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [map_smul, (ρ.mem_invariants v).mp hv k]
    have h : ∀ k, (ℂ ∙ v) ≤ (ℂ ∙ v).comap (ρ k) := fun k u hu => by
      rw [Submodule.mem_comap, hfix k u hu]; exact hu
    have e := LinearEquiv.ofFinrankEq (ℂ ∙ v) (Fin 1 → ℂ)
      (by rw [finrank_span_singleton hv0, Module.finrank_fin_fun])
    have hU : (ℂ ∙ v) ≤ ρ.isotypicSubspace (trivialClass K) := by
      refine le_sSup ?_
      exact ⟨trivialIrrep K, h, rfl, ⟨Representation.Equiv.mk e fun k =>
        LinearMap.ext fun u => congrArg e (Subtype.ext (hfix k u u.2))⟩⟩
    exact hU (Submodule.mem_span_singleton_self v)

/-- Non-instance: in a trivial representation of `ℤˣ` the sign-isotypic subspace is zero. -/
theorem Representation.isotypicSubspace_trivial_sign {V : Type*} [AddCommGroup V] [Module ℂ V] :
    (Representation.trivial ℂ ℤˣ V).isotypicSubspace (Quotient.mk _ signIrrep) = ⊥ := by
  refine eq_bot_iff.mpr (sSup_le ?_)
  rintro U ⟨τ, h, hτ, ⟨e⟩⟩ u hu
  obtain ⟨f⟩ := Quotient.exact hτ
  have h1 : (e.trans f) ⟨u, hu⟩ = signRep (-1) ((e.trans f) ⟨u, hu⟩) :=
    equiv_map_apply (e.trans f) (-1) ⟨u, hu⟩
  have h2 := eq_zero_of_eq_neg (by simpa only [signRep, MonoidHom.coe_mk, OneHom.coe_mk,
      Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one,
      LinearMap.smul_apply, LinearMap.id_coe, id_eq, neg_smul, one_smul] using h1)
  have h3 := EquivLike.injective (e.trans f) (h2.trans (map_zero _).symm)
  exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val h3)

/-- If every vector is `K`-invariant, every vector is `K`-finite. -/
theorem Representation.kFiniteVectors_eq_top_of_invariants {K : Type*} [Group K]
    [TopologicalSpace K] [CompactSpace K] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (h : ρ.invariants = ⊤) : ρ.kFiniteVectors = ⊤ :=
  eq_top_iff.mpr ((h ▸ ρ.isotypicSubspace_trivialClass).ge.trans (le_iSup _ (trivialClass K)))

/-- Degenerate case: for the trivial group every vector is `K`-finite. -/
theorem Representation.kFiniteVectors_unit {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Unit V) : ρ.kFiniteVectors = ⊤ :=
  ρ.kFiniteVectors_eq_top_of_invariants (eq_top_iff.mpr fun v _ =>
    (ρ.mem_invariants v).mpr fun k => by rw [Subsingleton.elim k 1, map_one]; rfl)

/-- The sign representation of `ℤˣ` (no nonzero invariant vector) consists of `K`-finite
vectors. -/
theorem kFiniteVectors_signRep : signRep.kFiniteVectors = ⊤ := by
  refine eq_top_iff.mpr (le_trans ?_ (le_iSup _ (Quotient.mk _ signIrrep)))
  refine le_sSup ?_
  exact ⟨signIrrep, fun _ _ _ => Submodule.mem_top, rfl,
    ⟨Representation.Equiv.mk Submodule.topEquiv fun _ => LinearMap.ext fun _ => rfl⟩⟩

/-- Non-instance: for `ℤˣ` with the indiscrete topology (a compact group) acting on `ℂ¹` by its
sign, no nonzero vector is `K`-finite: the only continuous representations of an indiscrete group
are trivial, and the sign character is not. So `V_fin ≠ V`. -/
theorem kFiniteVectors_signRepIndiscrete_ne_top : signRepIndiscrete.kFiniteVectors ≠ ⊤ := by
  have hbot : signRepIndiscrete.kFiniteVectors = ⊥ := by
    refine eq_bot_iff.mpr (iSup_le fun σ => sSup_le ?_)
    rintro U ⟨τ, h, -, ⟨e⟩⟩ u hu
    let m : IndiscreteIntUnits := (-1 : ℤˣ)
    have hτ : ∀ v, τ.rep m v = v := fun v => by
      have hc : IsClosed {k : IndiscreteIntUnits | τ.rep k v = τ.rep 1 v} :=
        isClosed_eq (τ.continuous_apply v) continuous_const
      rcases (TopologicalSpace.isOpen_top_iff _).mp hc.isOpen_compl with h0 | h0
      · have hm : m ∈ {k : IndiscreteIntUnits | τ.rep k v = τ.rep 1 v} :=
          Set.compl_empty_iff.mp h0 ▸ Set.mem_univ m
        rw [hm, map_one]; rfl
      · exact absurd rfl (show (1 : IndiscreteIntUnits) ∈
          {k : IndiscreteIntUnits | τ.rep k v = τ.rep 1 v}ᶜ from h0 ▸ Set.mem_univ _)
    have h2 : signRepIndiscrete.subrepresentation U h m ⟨u, hu⟩ = -⟨u, hu⟩ := by
      refine Subtype.ext ?_
      show (((-1 : ℤˣ) : ℤ) : ℂ) • u = -u
      simp only [Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_smul,
          one_smul]
    have h1 : e (-⟨u, hu⟩) = e ⟨u, hu⟩ := h2 ▸ (equiv_map_apply e m ⟨u, hu⟩).trans (hτ _)
    rw [map_neg] at h1
    have h3 := eq_zero_of_eq_neg h1.symm
    exact (Submodule.mem_bot ℂ).mpr
      (congrArg Subtype.val (EquivLike.injective e (h3.trans (map_zero e).symm)))
  rw [hbot]
  exact bot_ne_top

/-- The pair `(𝔤, K) = (ℝ, 1)` with `𝔨 = 𝔤`. -/
abbrev TrivialPairModule (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  GKModule ℝ Unit (Representation.trivial ℝ Unit ℝ) ⊤ (fun _ => ()) V

/-- `ℂ` with the zero action of `𝔤` and the trivial action of `K` is a `(𝔤, K)`-module. -/
theorem GKModule.nonempty_trivial : Nonempty (TrivialPairModule ℂ) := by
  refine ⟨⟨0, ?_, Representation.trivial ℂ Unit ℂ, ?_, ?_, ?_, ?_⟩⟩
  · intro _ _; simp only [LinearMap.zero_apply, mul_zero, sub_self]
  · intro _ _; exact continuous_of_discreteTopology
  · refine ⟨fun i => if i = 0 then ⊤ else ⊥, ?_, ?_, fun i => ⟨inferInstance, fun _ x hx => ?_⟩⟩
    · intro i
      rcases eq_or_ne i 0 with rfl | hi
      · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => (if_neg hj).le)
      · simp only [hi, ↓reduceIte, ne_eq, disjoint_bot_left]
    · exact eq_top_iff.mpr (le_iSup_of_le 0 (by simp only [↓reduceIte, Std.le_refl]))
    · simpa only [Representation.isTrivial_def, Submodule.comap_id] using hx
  · intro _ v ℓ; simpa only [Representation.isTrivial_def, LinearMap.id_coe, id_eq,
      LinearMap.zero_apply, map_zero] using hasDerivAt_const (0 : ℝ) (ℓ v)
  · intro _ _; simp only [Representation.isTrivial_def, LinearMap.zero_apply, mul_zero,
      PUnit.inv_eq, zero_mul, LinearMap.id_coe, id_eq]

/-- Non-instance: `𝔤 = ℝ` acting on `ℂ` by `X ↦ X` does not differentiate the trivial `K`. -/
theorem GKModule.not_lie_eq_scalar (M : TrivialPairModule ℂ) :
    ¬ ∀ (X : ℝ) (v : ℂ), M.lie X v = (X : ℂ) * v := by
  intro hM
  have h := M.hasDerivAt ⟨1, LieSubalgebra.mem_top _⟩ 1 LinearMap.id
  have hc : (fun t : ℝ => (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (M.rep ((fun _ => ()) (t • (⟨1, LieSubalgebra.mem_top _⟩ : (⊤ : LieSubalgebra ℝ ℝ)))) 1))
      = fun _ => 1 := funext fun _ => by simp only [show M.rep () = 1 from M.rep.map_one,
          Module.End.one_apply, LinearMap.id_coe, id_eq]
  rw [hc] at h
  have := h.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  simp only [hM, Complex.ofReal_one, mul_one, LinearMap.id_coe, id_eq, one_ne_zero] at this

/-- Non-instance: a `(𝔤, K)`-module with trivial `K`-action on an infinite-dimensional space is
not admissible (its trivial isotypic subspace is everything). -/
theorem GKModule.not_isAdmissible_of_rep_eq_trivial {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {Ad : Representation ℝ K 𝔤}
    {𝔨 : LieSubalgebra ℝ 𝔤} {exp : 𝔨 → K} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : GKModule 𝔤 K Ad 𝔨 exp V) (hM : M.rep = Representation.trivial ℂ K V)
    (hV : ¬ FiniteDimensional ℂ V) : ¬ M.IsAdmissible := by
  intro h
  have h1 := h (trivialClass K)
  have hinv : M.rep.invariants = ⊤ := eq_top_iff.mpr fun v _ =>
    (M.rep.mem_invariants v).mpr fun k => by rw [hM]; rfl
  rw [M.rep.isotypicSubspace_trivialClass, hinv] at h1
  exact hV (Submodule.topEquiv.finiteDimensional)

/-- Degenerate case: a `(𝔤, K)`-module on a finite-dimensional space is admissible. -/
theorem GKModule.isAdmissible_of_finiteDimensional {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {Ad : Representation ℝ K 𝔤}
    {𝔨 : LieSubalgebra ℝ 𝔤} {exp : 𝔨 → K} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (M : GKModule 𝔤 K Ad 𝔨 exp V) : M.IsAdmissible :=
  fun _ => inferInstance

/-- Non-instance (nt-def-admissible-representation): the trivial representation on an
infinite-dimensional space is not admissible. -/
theorem Representation.not_isKAdmissible_trivial {G : Type*} [Group G] [TopologicalSpace G]
    (K : Subgroup G) [CompactSpace K] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : ¬ FiniteDimensional ℂ V) : ¬ (Representation.trivial ℂ G V).IsKAdmissible K := by
  intro h
  have h1 := h (trivialClass K)
  have hinv : Representation.invariants ((Representation.trivial ℂ G V).comp K.subtype) = ⊤ :=
    eq_top_iff.mpr fun v _ => (Representation.mem_invariants _ v).mpr fun _ => rfl
  rw [Representation.isotypicSubspace_trivialClass, hinv] at h1
  exact hV (Submodule.topEquiv.finiteDimensional)

/-- Degenerate case (nt-def-admissible-representation): on a finite-dimensional space every
representation is admissible. -/
theorem Representation.isKAdmissible_of_finiteDimensional {G : Type*} [Group G]
    [TopologicalSpace G] (K : Subgroup G) [CompactSpace K] {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : ρ.IsKAdmissible K :=
  fun _ => inferInstance

/-- `δ₁` is a Haar measure on the trivial group. -/
instance isHaarMeasure_dirac_top_unit :
    (Measure.dirac (1 : (⊤ : Subgroup Unit))).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  map_mul_left_eq_self g := by
    rw [show (fun x => g * x) = id from funext fun _ => Subsingleton.elim _ _, Measure.map_id]
  open_pos U _ hU := by
    obtain ⟨x, hx⟩ := hU
    rw [Measure.dirac_apply_of_mem (Subsingleton.elim x 1 ▸ hx)]
    exact one_ne_zero

/-- Non-instance (nt-def-admissible-representation-2): for `K = G = 1` and the Haar measure
`μ = δ₁`, `π(1_triv) = id`, so the trivial representation on an infinite-dimensional Hilbert space
is not admissible. -/
theorem Representation.not_isAdmissibleViaIdempotents_trivial {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (hV : ¬ FiniteDimensional ℂ V) :
    ¬ (Representation.trivial ℂ Unit V).IsAdmissibleViaIdempotents (⊤ : Subgroup Unit)
      (Measure.dirac 1) := by
  rintro ⟨-, -, h⟩
  have := h (trivialIrrep _)
  have key : ∀ v : V, (∫ k, fundamentalIdempotent (Measure.dirac 1)
      (trivialIrrep (⊤ : Subgroup Unit)).rep k • (Representation.trivial ℂ Unit V) (k : Unit) v
        ∂(Measure.dirac 1)) = v := by
    intro v
    rw [integral_dirac]
    simp only [fundamentalIdempotent, Module.finrank_fintype_fun_eq_card, Fintype.card_unique,
        Nat.cast_one, probReal_univ, Complex.ofReal_one, ne_eq, one_ne_zero, not_false_eq_true,
        div_self, inv_one, isTrivial_def, LinearMap.trace_id, mul_one, OneMemClass.coe_one,
        PUnit.one_eq, LinearMap.id_coe, id_eq, one_smul]
  have hle : (⊤ : Submodule ℂ V) ≤ Submodule.span ℂ (Set.range fun v : V =>
      ∫ k, fundamentalIdempotent (Measure.dirac 1) (trivialIrrep (⊤ : Subgroup Unit)).rep k •
        (Representation.trivial ℂ Unit V) (k : Unit) v ∂(Measure.dirac 1)) :=
    fun v _ => Submodule.subset_span ⟨v, key v⟩
  have := Submodule.finiteDimensional_of_le hle
  exact hV (Submodule.topEquiv.finiteDimensional)

/-- Degenerate case (nt-def-admissible-representation-2): on a finite-dimensional Hilbert space a
representation is admissible exactly when its orbit maps are continuous (every `ρ g` is then
bounded, being a linear map of a finite-dimensional space). -/
theorem Representation.isAdmissibleViaIdempotents_iff_of_finiteDimensional {G : Type*} [Group G]
    [TopologicalSpace G] (K : Subgroup G) [MeasurableSpace K] [BorelSpace K] (μ : Measure K)
    [μ.IsHaarMeasure] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.IsAdmissibleViaIdempotents K μ ↔ ∀ v : V, Continuous fun g => ρ g v :=
  ⟨fun h => h.1, fun h => ⟨h, fun g => LinearMap.continuous_of_finiteDimensional (ρ g),
    fun _ => inferInstance⟩⟩

/-- For `K = 1` every vector is `K`-finite. -/
private theorem kFiniteVectors_comp_bot {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    Representation.kFiniteVectors (ρ.comp (⊥ : Subgroup G).subtype) = ⊤ :=
  Representation.kFiniteVectors_eq_top_of_invariants _ (eq_top_iff.mpr fun v _ =>
    (Representation.mem_invariants _ v).mpr fun k => by rw [Subsingleton.elim k 1, map_one]; rfl)

/-- `t ↦ e^{it}` is infinitesimally equivalent to itself through the non-identity isomorphism
`T = 2` (`G = ℝ`, `K = 1`, `exp = id`): `T` commutes with `K` and carries each derivative
`(d/dt) e^{it} v |₀ = i v` to `(d/dt) e^{it} (2v) |₀ = 2 i v`. -/
theorem Representation.infinitesimallyEquivalent_expChar_two :
    expChar.InfinitesimallyEquivalent ⊥ Multiplicative.ofAdd expChar := by
  refine ⟨LinearEquiv.smulOfNeZero ℂ _ 2 two_ne_zero, fun k v w h => ?_, fun X v w => ?_⟩
  · show (2 : ℂ) • (w : ℂ) = expChar k ((2 : ℂ) • (v : ℂ))
    rw [h, map_smul]
  · show _ ↔ HasDerivAt (fun t : ℝ => expChar _ ((2 : ℂ) • (v : ℂ))) ((2 : ℂ) • (w : ℂ)) 0
    simp only [map_smul]
    refine ⟨fun h => h.const_smul (2 : ℂ), fun h => ?_⟩
    have := h.const_smul (2⁻¹ : ℂ)
    simp only [Pi.smul_def, smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] at this
    exact this

/-- Non-instance (the `K`-clause cannot decide it): for `G = ℝ`, `K = 1` and `exp = id`, the
trivial character and `t ↦ e^{it}` on `ℂ` have isomorphic `K`-modules `V_fin = ℂ`, but the
derivative of `t ↦ e^{it} T(1)` at `0` is `i T(1) ≠ 0 = T(0)`. -/
theorem Representation.not_infinitesimallyEquivalent_trivial_expChar :
    ¬ (Representation.trivial ℂ (Multiplicative ℝ) ℂ).InfinitesimallyEquivalent ⊥
      Multiplicative.ofAdd expChar := by
  rintro ⟨T, -, hT⟩
  have hv : (1 : ℂ) ∈ Representation.kFiniteVectors
      ((Representation.trivial ℂ (Multiplicative ℝ) ℂ).comp
        (⊥ : Subgroup (Multiplicative ℝ)).subtype) := by
    rw [kFiniteVectors_comp_bot]; exact Submodule.mem_top
  have h := (hT (1 : ℝ) ⟨1, hv⟩ 0).mp (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  set c : ℂ := (T ⟨1, hv⟩ : ℂ)
  have hd : HasDerivAt (fun t : ℝ => expChar (Multiplicative.ofAdd (t • (1 : ℝ))) c)
      (Complex.I * c) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp.mul_const c
    simpa only [expChar, smul_eq_mul, mul_one, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
        LinearMap.smul_apply, LinearMap.id_coe, id_eq, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, Complex.ofReal_one, one_mul] using this
  have h0 := h.unique hd
  rw [map_zero, ZeroMemClass.coe_zero] at h0
  have hc : c = 0 := (mul_eq_zero.mp h0.symm).resolve_left Complex.I_ne_zero
  have hT0 : T ⟨1, hv⟩ = 0 := Subtype.ext hc
  rw [LinearEquiv.map_eq_zero_iff] at hT0
  exact one_ne_zero (congrArg Subtype.val hT0)

/-- Non-instance: the trivial representations on `ℂ` and on `ℂ²` are not infinitesimally
equivalent (their spaces of `K`-finite vectors have dimensions 1 and 2). -/
theorem Representation.not_infinitesimallyEquivalent_one_two :
    ¬ (Representation.trivial ℂ Unit ℂ).InfinitesimallyEquivalent (⊤ : Subgroup Unit)
      (fun _ : ℝ => ()) (Representation.trivial ℂ Unit (EuclideanSpace ℂ (Fin 2))) := by
  rintro ⟨T, -⟩
  have h := T.finrank_eq
  rw [Representation.kFiniteVectors_eq_top_of_invariants _ (eq_top_iff.mpr fun v _ =>
      (Representation.mem_invariants _ v).mpr fun _ => rfl),
    Representation.kFiniteVectors_eq_top_of_invariants _ (eq_top_iff.mpr fun v _ =>
      (Representation.mem_invariants _ v).mpr fun _ => rfl), finrank_top, finrank_top,
    Module.finrank_self, finrank_euclideanSpace_fin] at h
  exact absurd h (by norm_num)

end Vectors

section Hecke

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [LieGroup I ∞ G]

/-- The Dirac distribution `δ_a : f ↦ f(a)`. -/
def diracDistribution (a : G) : smoothComplexFunctions I G →ₗ[ℂ] ℂ where
  toFun f := f.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `δ_a` lies in `H(G, K)` for `a ∈ K` if `K` is finite. -/
theorem diracDistribution_mem {K : Subgroup G} [Finite K] {a : G} (ha : a ∈ K) :
    diracDistribution (I := I) a ∈ archimedeanHeckeAlgebra I G K :=
  ⟨fun _ ⟨_, hU, hf⟩ => hf a (subset_of_mem_nhdsSet hU ha), fun f => f.2.comp contMDiff_mul_right⟩

/-- The point masses of a Lie group are linearly independent. -/
theorem linearIndependent_diracDistribution [FiniteDimensional ℝ E] [T2Space G] :
    LinearIndependent ℂ (diracDistribution (I := I) (G := G)) := by
  classical
  refine linearIndependent_iff'.2 fun s c hc b hb => ?_
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) b).mem_iff.1
    ((s.erase b).finite_toSet.isClosed.isOpen_compl.mem_nhds (s.notMem_erase b))
  have h := LinearMap.congr_fun hc ⟨fun x => (f x : ℂ),
    Complex.ofRealCLM.contMDiff.comp f.contMDiff⟩
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem b hb fun d hd hdb => ?_] at h
  · simpa [diracDistribution] using h
  · have : f d = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hf h (Finset.mem_erase.2 ⟨hdb, hd⟩)
    simp [diracDistribution, this]

/-- If `H(G, K)` contains the point mass at `a ∈ K`, then `K` is finite: the translates of the point
mass are the `δ_b` for `b ∈ K`, which are linearly independent. In particular `δ_1` is no unit of
`H(G, K)` for infinite `K`. -/
theorem finite_of_mem_archimedeanHeckeAlgebra [FiniteDimensional ℝ E] [T2Space G] {K : Subgroup G}
    [CompactSpace K] {T : smoothComplexFunctions I G →ₗ[ℂ] ℂ}
    (h : T ∈ archimedeanHeckeAlgebra I G K) {a : G} (ha : a ∈ K) (hT : ∀ f, T f = f.1 a) :
    Finite K := by
  obtain ⟨w, hw⟩ := h.isKFinite.fg_span
  refine ((linearIndependent_diracDistribution (I := I) (G := G)).comp ((↑) : K → G)
    Subtype.val_injective).finite_of_le_span_finite _ (w : Set _) ?_
  rintro _ ⟨b, rfl⟩
  rw [hw]
  refine Submodule.subset_span ⟨(b * ⟨a, ha⟩⁻¹, 1), LinearMap.ext fun f => (hT _).trans
    (congrArg f.1 ?_)⟩
  simp

/-- `δ_a` for `a ∈ K` lies in `H(G, K)` exactly if `K` is finite. -/
theorem diracDistribution_mem_iff [FiniteDimensional ℝ E] [T2Space G] {K : Subgroup G}
    [CompactSpace K] {a : G} (ha : a ∈ K) :
    diracDistribution (I := I) a ∈ archimedeanHeckeAlgebra I G K ↔ Finite K :=
  ⟨fun h => finite_of_mem_archimedeanHeckeAlgebra h ha fun _ => rfl, fun _ =>
    diracDistribution_mem ha⟩

/-- `δ_a * δ_b = δ_{ab}` in `H(G, K)` for a finite group `K`. -/
theorem diracDistribution_convolution {K : Subgroup G} [Finite K] {a b : G} (ha : a ∈ K)
    (hb : b ∈ K) :
    (⟨_, diracDistribution_mem (I := I) ha⟩ * ⟨_, diracDistribution_mem hb⟩ :
      archimedeanHeckeAlgebra I G K) = ⟨_, diracDistribution_mem (K.mul_mem ha hb)⟩ :=
  Subtype.ext (LinearMap.ext fun _ => rfl)

end Hecke

section Weights

/-- The locally constant function on `ℝˣ` equal to `1` on negative units and `0` on positive ones
is smooth. -/
private theorem contMDiff_negUnitsIndicator :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun u : ℝˣ => if (u : ℝ) < 0 then (1 : ℂ) else 0) := by
  intro u
  rcases lt_or_gt_of_ne u.ne_zero with h | h
  · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Units.continuous_val continuous_const).mem_nhds h] with v hv
    exact if_pos hv
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const Units.continuous_val).mem_nhds h] with v hv
    exact if_neg (not_lt.mpr (le_of_lt hv))

/-- Non-membership: in `ℝˣ` with `K = 1`, the Dirac distribution at `-1 ∉ K` is not supported on
`K` (it does not kill the smooth function vanishing on the positive units). -/
theorem diracDistribution_neg_one_not_mem :
    diracDistribution (I := 𝓘(ℝ, ℝ)) (-1 : ℝˣ) ∉ archimedeanHeckeAlgebra 𝓘(ℝ, ℝ) ℝˣ ⊥ := by
  intro hT
  let f : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ :=
    ⟨fun u : ℝˣ => if (u : ℝ) < 0 then (1 : ℂ) else 0, contMDiff_negUnitsIndicator⟩
  have hU : {v : ℝˣ | 0 < (v : ℝ)} ∈ nhdsSet ((⊥ : Subgroup ℝˣ) : Set ℝˣ) := by
    refine (isOpen_lt continuous_const Units.continuous_val).mem_nhdsSet.mpr fun x hx => ?_
    rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
    simp only [hx, Set.mem_ofPred_eq, Units.val_one, zero_lt_one]
  have h := hT.1 f ⟨_, hU, fun x hx => if_neg (not_lt.mpr (le_of_lt hx))⟩
  simp only [diracDistribution, LinearMap.coe_mk, AddHom.coe_mk, Units.val_neg, Units.val_one,
      Left.neg_neg_iff, zero_lt_one, ↓reduceIte, one_ne_zero, f] at h

open Matrix.orthogonalGroup in
/-- `ξ_k(1) = d(σ) χ_σ(1) = 4` for `k ≠ 0`. -/
theorem weightIdempotent_one {k : ℤ} (hk : k ≠ 0) : weightIdempotent k 1 = 4 := by
  simp only [weightIdempotent, OneMemClass.coe_one, Matrix.det_one, ↓reduceIte, hk, Fin.isValue,
      Matrix.one_apply_eq, Polynomial.Chebyshev.T_eval_one, Complex.ofReal_one, mul_one]

open Matrix.orthogonalGroup in
/-- Degenerate case `k = 0`: `ξ_0 = 1 + det` (the idempotent of `Ind = 1 ⊕ det`), so
`ξ_0(1) = 2`. -/
theorem weightIdempotent_zero_one : weightIdempotent 0 1 = 2 := by
  simp only [weightIdempotent, OneMemClass.coe_one, Matrix.det_one, ↓reduceIte]

open Matrix.orthogonalGroup in
/-- `ξ_k` vanishes on the reflection `diag(1, -1)`. -/
theorem weightIdempotent_reflection (k : ℤ) :
    weightIdempotent k ⟨!![1, 0; 0, -1], by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
          Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_two, mul_one,
          Matrix.cons_val_one, mul_zero, add_zero, Matrix.one_apply_eq, Fin.mk_one, mul_neg,
          neg_zero, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero,
          neg_neg, zero_add]⟩ = 0 := by
  simp only [weightIdempotent, Matrix.det_fin_two_of, mul_neg, mul_one, mul_zero, sub_zero,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Polynomial.Chebyshev.T_eval_one, Complex.ofReal_one,
      ite_eq_right_iff]; norm_num

open Matrix.orthogonalGroup in
/-- `ξ_k(r_θ) = 4 cos kθ` at the rotation `r_θ`, for `k ≠ 0`. -/
theorem weightIdempotent_rotation {k : ℤ} (hk : k ≠ 0) (θ : ℝ) :
    weightIdempotent k ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.transpose_apply,
            Fin.sum_univ_two, Matrix.cons_val_one, mul_neg, neg_mul, neg_neg, Matrix.one_apply_eq,
            Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero]
            <;> nlinarith [Real.sin_sq_add_cos_sq θ]⟩ =
      4 * Real.cos (k * θ) := by
  have hdet : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  simp only [weightIdempotent, Matrix.det_fin_two_of, neg_mul, sub_neg_eq_add, hdet, ↓reduceIte,
      hk, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Polynomial.Chebyshev.T_real_cos, Complex.ofReal_cos,
      Complex.ofReal_mul, Complex.ofReal_intCast]

open Matrix.orthogonalGroup in
/-- `ξ_k ∈ H(GL₂(ℝ), O(2))` applied to the constant test function `1` is `∫_{O(2)} ξ_k dμ`
(a helper: it unfolds the definition). -/
theorem weightIdempotentHecke_apply_one (k : ℤ) [MeasurableSpace (Matrix.orthogonalGroup (Fin 2) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin 2) ℝ)] (μ : Measure (Matrix.orthogonalGroup (Fin 2) ℝ))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    (weightIdempotentHecke k μ).1 ⟨fun _ => 1, contMDiff_const⟩ = ∫ g, weightIdempotent k g ∂μ := by
  simp only [weightIdempotentHecke, LinearMap.coe_mk, AddHom.coe_mk, mul_one]

open Matrix.orthogonalGroup in
/-- `ξ_0 ∈ H_∞` applied to the constant `1` is `∫ (1 + det) dμ = 2 μ(SO(2)) = 1`: left
multiplication by the reflection `diag(1, -1)` swaps `SO(2)` and its complement, so Haar
invariance gives `μ(SO(2)) = 1/2`. In particular `ξ_0 ≠ 0`. -/
theorem weightIdempotentHecke_zero_apply_one
    [MeasurableSpace (Matrix.orthogonalGroup (Fin 2) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin 2) ℝ)] (μ : Measure (Matrix.orthogonalGroup (Fin 2) ℝ))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    (weightIdempotentHecke 0 μ).1 ⟨fun _ => 1, contMDiff_const⟩ = 1 := by
  classical
  let r : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨!![1, 0; 0, -1], by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue,
          Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Matrix.transpose_apply, Fin.sum_univ_two, mul_one,
          Matrix.cons_val_one, mul_zero, add_zero, Matrix.one_apply_eq, Fin.mk_one, mul_neg,
          neg_zero, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, one_ne_zero,
          neg_neg, zero_add]⟩
  have hr : (r : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
    simp only [r, Matrix.det_fin_two_of]; norm_num
  have hdet : ∀ g : Matrix.orthogonalGroup (Fin 2) ℝ, (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∨
      (g : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := fun g => by
    have h := Unitary.star_mul_self_of_mem
      (Matrix.det_of_mem_unitary (A := (g : Matrix (Fin 2) (Fin 2) ℝ)) g.2)
    exact mul_self_eq_one_iff.mp (by simpa only [star_trivial] using h)
  let S : Set (Matrix.orthogonalGroup (Fin 2) ℝ) := {g | (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1}
  have hSm : MeasurableSet S :=
    (isClosed_eq (continuous_subtype_val.matrix_det) continuous_const).measurableSet
  have hpre : (fun h => r * h) ⁻¹' S = Sᶜ := by
    ext h
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, Submonoid.coe_mul,
      Matrix.det_mul, hr]
    rcases hdet h with h1 | h1 <;> rw [h1] <;> norm_num
  have hμ : μ Sᶜ = μ S := by rw [← hpre]; exact measure_preimage_mul μ r S
  have hsum : μ S + μ Sᶜ = 1 := by rw [measure_add_measure_compl hSm, measure_univ]
  have hS : μ.real S = 1 / 2 := by
    rw [hμ, ← two_mul] at hsum
    have : μ S = 2⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at hsum)
    rw [measureReal_def, this, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  have hind : (fun g => weightIdempotent 0 g) = S.indicator fun _ => (2 : ℂ) := funext fun g => by
    simp only [weightIdempotent, ↓reduceIte, Set.indicator, S, Set.mem_ofPred_eq]
  rw [weightIdempotentHecke_apply_one, hind, integral_indicator_const _ hSm, hS]
  norm_num

open Matrix.orthogonalGroup in
/-- `ξ_{-k} = ξ_k` in `H_∞`: the induced representations `Ind_{SO(2)}^{O(2)}(e^{±ikθ})` are
equivalent (conjugation by a reflection), and `cos(-kθ) = cos kθ`. -/
theorem weightIdempotentHecke_neg (k : ℤ) [MeasurableSpace (Matrix.orthogonalGroup (Fin 2) ℝ)]
    [BorelSpace (Matrix.orthogonalGroup (Fin 2) ℝ)] (μ : Measure (Matrix.orthogonalGroup (Fin 2) ℝ))
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] :
    weightIdempotentHecke (-k) μ = weightIdempotentHecke k μ := by
  have h : weightIdempotent (-k) = weightIdempotent k := funext fun g => by
    simp only [weightIdempotent, neg_eq_zero, Polynomial.Chebyshev.T_neg]
  exact Subtype.ext (LinearMap.ext fun f => by
    simp only [weightIdempotentHecke, LinearMap.coe_mk, AddHom.coe_mk, h])

end Weights

end GKModule

namespace GKModuleSanity

/-- The representations that `K̂` classifies are one-dimensional if `K` is commutative: each element
of `K` acts by a scalar. -/
theorem n_eq_one_of_isMulCommutative {K : Type} [Group K] [IsMulCommutative K]
    [TopologicalSpace K] (σ : ContinuousIrrep K) : σ.n = 1 := by
  have := σ.isIrreducible
  simpa using Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative σ.rep

end GKModuleSanity
