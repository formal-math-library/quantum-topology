import Canon.RepresentationTheory.HarishChandraBimodule.Basic
import Canon.RepresentationTheory.Lie.HarishChandraIsomorphism.Sanity
import Canon.RepresentationTheory.Lie.HarishChandraModule.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

universe w w'

open UniversalEnvelopingAlgebra Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra.HarishChandraModuleSanity

/-- `U(ℚ)`. -/
abbrev U1 := UniversalEnvelopingAlgebra ℚ ℚ

/-- The character `ι x ↦ x` of `U(ℚ)`. -/
noncomputable abbrev χ1 : U1 →ₐ[ℚ] ℚ := lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)

/-- The augmentation `ι x ↦ 0` of `U(ℚ)`. -/
noncomputable abbrev ε1 : U1 →ₐ[ℚ] ℚ := lift ℚ (0 : ℚ →ₗ⁅ℚ⁆ ℚ)

/-- The Lie morphism `ℚ → ℚ[X]`, `x ↦ x X`. -/
noncomputable def xLie : ℚ →ₗ⁅ℚ⁆ ℚ[X] :=
  { toLinearMap := LinearMap.toSpanSingleton ℚ ℚ[X] X
    map_lie' := fun {x y} => by
      simp only [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]
      exact (map_zero (LinearMap.toSpanSingleton ℚ ℚ[X] X)).trans
        (sub_eq_zero.mpr (mul_comm _ _)).symm }

theorem xLie_apply (c : ℚ) : xLie c = c • X := rfl

/-- `U(ℚ) → ℚ[X]`, `ι x ↦ x X`. -/
noncomputable abbrev φX : U1 →ₐ[ℚ] ℚ[X] := lift ℚ xLie

/-- The line `ℚ` with `U(ℚ)` acting through a character `f`. -/
def CharLine (_f : U1 →ₐ[ℚ] ℚ) : Type := ℚ

variable (f : U1 →ₐ[ℚ] ℚ)

noncomputable instance : AddCommGroup (CharLine f) := inferInstanceAs (AddCommGroup ℚ)
noncomputable instance : Module ℚ (CharLine f) := inferInstanceAs (Module ℚ ℚ)
noncomputable instance : Module U1 (CharLine f) := Module.compHom ℚ f.toRingHom
instance : IsScalarTower ℚ U1 (CharLine f) :=
  IsScalarTower.of_algebraMap_smul fun r x => by
    change f (algebraMap ℚ U1 r) * (show ℚ from x) = r * (show ℚ from x)
    simp

/-- `ℚ[X]` as a `U(ℚ)`-module through `φX`. -/
noncomputable instance : Module U1 ℚ[X] := Module.compHom ℚ[X] φX.toRingHom

/-- `ℚ[X]` as a `ℚ[X]`-bimodule: left multiplication, right action through evaluation at `0`. -/
def TwistLine : Type := ℚ[X]

noncomputable instance : AddCommGroup TwistLine := inferInstanceAs (AddCommGroup ℚ[X])
noncomputable instance : Module ℚ TwistLine := inferInstanceAs (Module ℚ ℚ[X])
noncomputable instance : Module ℚ[X] TwistLine := inferInstanceAs (Module ℚ[X] ℚ[X])
noncomputable instance : Module ℚ[X]ᵐᵒᵖ TwistLine :=
  Module.compHom ℚ[X]
    (C.comp ((evalRingHom 0).comp (RingEquiv.toOpposite ℚ[X]).symm.toRingHom))

/-- The generator `ι 1` of `U(ℚ)` is central. -/
theorem ι_one_mem_center : ι ℚ (1 : ℚ) ∈ Subalgebra.center ℚ U1 := by
  rw [Subalgebra.mem_center_iff]
  intro u
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℚ ℚ t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | ι x =>
    change ι ℚ x * ι ℚ 1 = ι ℚ 1 * ι ℚ x
    have h := (ι ℚ (L := ℚ)).map_lie x 1
    simp only [LieRing.of_associative_ring_bracket, mul_one, one_mul, sub_self, map_zero] at h
    exact sub_eq_zero.mp h.symm
  | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]

/-- No finite-dimensional subspace of `ℚ[X]` contains every power of `X`. -/
theorem not_forall_X_pow_mem (S : Submodule ℚ ℚ[X]) (hS : FiniteDimensional ℚ S) :
    ¬ ∀ n : ℕ, (X ^ n : ℚ[X]) ∈ S := by
  intro hmem
  have := hS
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℚ)
    (fun n : ℕ => (⟨X ^ n, hmem n⟩ : S)) ?_
  apply LinearIndependent.of_comp S.subtype
  show LinearIndependent ℚ (fun n : ℕ => (X ^ n : ℚ[X]))
  rw [show (fun n : ℕ => (X ^ n : ℚ[X])) = ⇑(basisMonomials ℚ) by
    rw [coe_basisMonomials]; funext n; exact X_pow_eq_monomial n]
  exact (basisMonomials ℚ).linearIndependent

/-- `U/⊤·U = 0`: reducing by the unit ideal of the centre kills `U(𝔤)`. -/
theorem centralReduction_top_subsingleton : Subsingleton (CentralReduction ℚ ℚ ⊤) := by
  have h : ((1 : U1) : CentralReduction ℚ ℚ ⊤) = ((0 : U1) : CentralReduction ℚ ℚ ⊤) := by
    rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero]
    exact TwoSidedIdeal.subset_span ⟨1, Submodule.mem_top, rfl⟩
  rw [RingCon.coe_one, RingCon.coe_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

/-- `U/0·U = U`: the projection `U → U/⊥·U` is injective. -/
theorem centralReduction_bot_injective (u : U1)
    (hu : (centralIdeal ℚ ℚ ⊥).ringCon.mkₐ ℚ u = 0) : u = 0 := by
  change (u : CentralReduction ℚ ℚ ⊥) = ((0 : U1) : _) at hu
  rw [RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero] at hu
  refine (TwoSidedIdeal.mem_bot U1).mp (TwoSidedIdeal.mem_span_iff.mp hu ⊥ ?_)
  rintro _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_bot] at hz
  subst hz
  exact (TwoSidedIdeal.mem_bot U1).mpr rfl

/-- The ideal `(ι 1)` of `Z(U(ℚ))`. -/
noncomputable abbrev J1 : Ideal (Subalgebra.center ℚ U1) :=
  Ideal.span {⟨ι ℚ 1, ι_one_mem_center⟩}

theorem J1_ne_bot : J1 ≠ ⊥ := by
  intro h
  have hc : (⟨ι ℚ 1, ι_one_mem_center⟩ : Subalgebra.center ℚ U1) ∈ J1 := Ideal.subset_span rfl
  rw [h, Ideal.mem_bot] at hc
  have h2 := congrArg (fun z : Subalgebra.center ℚ U1 => χ1 z) hc
  simp [χ1] at h2

theorem centralIdeal_J1_le_ker : centralIdeal ℚ ℚ J1 ≤ TwoSidedIdeal.ker ε1 := by
  intro x hx
  refine TwoSidedIdeal.mem_span_iff.mp hx _ ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
  simp [ε1]

theorem one_ne_zero_J1 : (1 : CentralReduction ℚ ℚ J1) ≠ 0 := by
  intro h
  rw [← RingCon.coe_one, ← RingCon.coe_zero, RingCon.eq, TwoSidedIdeal.rel_iff, sub_zero] at h
  have := (TwoSidedIdeal.mem_ker ε1).mp (centralIdeal_J1_le_ker h)
  simp at this

open Classical in
/-- The limit is not the whole product: over `{⊥ ≤ (ι 1)}` the family `(0, 1)` is incompatible. -/
theorem not_mem_centralCompletion :
    (fun I : ({⊥, J1} : Set (Ideal (Subalgebra.center ℚ U1))) =>
      if I.1 = ⊥ then (0 : CentralReduction ℚ ℚ I) else 1) ∉
      centralCompletion ℚ ℚ {⊥, J1} := by
  intro h
  obtain ⟨u, hu, hu'⟩ := h ⟨⊥, Set.mem_insert _ _⟩ ⟨J1, Set.mem_insert_of_mem _ rfl⟩ bot_le
  dsimp only at hu hu'
  rw [if_pos rfl] at hu
  rw [if_neg J1_ne_bot] at hu'
  obtain rfl := centralReduction_bot_injective u hu
  rw [map_zero] at hu'
  exact one_ne_zero_J1 hu'.symm

/-- Every vector of a finite-dimensional `U(𝔤)`-module is `Z(𝔤)`-finite. -/
theorem isLocallyCenterFinite_of_finiteDimensional (K L M : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
    [FiniteDimensional K M] : IsLocallyCenterFinite K L M := fun _ => by
  unfold IsCenterFinite; infer_instance

/-- `1 ∈ ℚ[X]`, `ι 1` acting by `X`, is not `Z`-finite: `Z·1` contains every `Xⁿ`. -/
theorem not_isCenterFinite_one : ¬ IsCenterFinite ℚ ℚ (1 : ℚ[X]) := by
  intro h
  refine not_forall_X_pow_mem _ h fun n => Submodule.subset_span
    ⟨⟨ι ℚ 1, ι_one_mem_center⟩ ^ n, ?_⟩
  change φX ((ι ℚ (1 : ℚ)) ^ n) * (1 : ℚ[X]) = X ^ n
  simp [φX, xLie_apply]

/-- The zero bimodule is Harish-Chandra. -/
theorem isHarishChandraBimoduleOver_punit :
    IsHarishChandraBimoduleOver ℚ ℚ (AlgHom.id ℚ U1) PUnit :=
  ⟨⟨∅, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩, fun _ => ⟨⊥, (Submodule.mem_bot ℚ).mpr
    (Subsingleton.elim _ _), inferInstance, fun _ _ _ => (Submodule.mem_bot ℚ).mpr
      (Subsingleton.elim _ _)⟩⟩

/-- `ℚ^(ℕ)` over `ε₁ : U(ℚ) → ℚ` is not finitely generated over `U(ℚ)`, so not Harish-Chandra. -/
theorem not_isHarishChandraBimoduleOver_finsupp :
    ¬ IsHarishChandraBimoduleOver ℚ ℚ ε1 (ℕ →₀ ℚ) := by
  rintro ⟨⟨s, hs⟩, -⟩
  have htop : Submodule.span ℚ (s : Set (ℕ →₀ ℚ)) = ⊤ := by
    refine eq_top_iff.mpr fun m _ => ?_
    obtain ⟨c, rfl⟩ := hs m
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span hx)
  have : Module.Finite ℚ (ℕ →₀ ℚ) := ⟨⟨s, htop⟩⟩
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℚ) _
    (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)).linearIndependent

/-- `TwistLine` over `φX` is not Harish-Chandra: `ad(1)` is multiplication by `X`. -/
theorem not_isHarishChandraBimoduleOver_twistLine :
    ¬ IsHarishChandraBimoduleOver ℚ ℚ φX TwistLine := by
  rintro ⟨-, had⟩
  obtain ⟨V, h1, hV, hstab⟩ := had (1 : ℚ[X])
  have key : ∀ p : ℚ[X], p ∈ V → X * p ∈ V := fun p hp => by
    have := hstab 1 p hp
    convert this using 1
    change X * p = φX (ι ℚ 1) * p - C (eval 0 (φX (ι ℚ 1))) * p
    simp [φX, xLie_apply]
  refine not_forall_X_pow_mem V hV fun n => ?_
  induction n with
  | zero => rw [pow_zero]; exact h1
  | succ n ih => rw [pow_succ']; exact key _ ih

/-- At `A = U(𝔤)`, `φ = id`, the predicate is the `IsHarishChandraBimodule` (`HC`). -/
theorem isHarishChandraBimoduleOver_id_iff (K L M : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup M] [Module K M] [Module (UniversalEnvelopingAlgebra K L) M]
    [Module (UniversalEnvelopingAlgebra K L)ᵐᵒᵖ M] :
    IsHarishChandraBimoduleOver K L (AlgHom.id K (UniversalEnvelopingAlgebra K L)) M ↔
      IsHarishChandraBimodule K L M := by
  unfold IsHarishChandraBimoduleOver IsHarishChandraBimodule
  simp only [AlgHom.id_apply]
  refine and_congr_left' ⟨fun ⟨s, hs⟩ => ⟨⟨s, eq_top_iff.mpr fun m _ => ?_⟩⟩,
    fun ⟨⟨s, hs⟩⟩ => ⟨s, fun m => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := hs m
    exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span hx)
  · have hm : m ∈ Submodule.span (UniversalEnvelopingAlgebra K L) (s : Set M) :=
      hs ▸ Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hm
    exact ⟨c, hc.symm⟩

/-- Every `ι x` is central in `U(ℚ)`. -/
theorem ι_mem_center (x : ℚ) : ι ℚ x ∈ Subalgebra.center ℚ U1 := by
  have h : ι ℚ x = x • ι ℚ (1 : ℚ) := by rw [← map_smul, smul_eq_mul, mul_one]
  rw [h]
  exact Subalgebra.smul_mem _ ι_one_mem_center x

/-- The regular bimodule `U/(ι 1)·U` (nonzero, `one_ne_zero_J1`) over `U(ℚ) → U/(ι 1)·U` is
Harish-Chandra. -/
theorem isHarishChandraBimoduleOver_centralReduction_J1 :
    IsHarishChandraBimoduleOver ℚ ℚ ((centralIdeal ℚ ℚ J1).ringCon.mkₐ ℚ)
      (CentralReduction ℚ ℚ J1) := by
  refine ⟨⟨{1}, fun m => ?_⟩, fun m => ⟨ℚ ∙ m, Submodule.mem_span_singleton_self m,
    inferInstance, fun x v _ => ?_⟩⟩
  · obtain ⟨u, rfl⟩ : ∃ u, (centralIdeal ℚ ℚ J1).ringCon.mkₐ ℚ u = m :=
      RingCon.mkₐ_surjective _ m
    exact ⟨fun _ => u, by simp⟩
  · obtain ⟨u, rfl⟩ : ∃ u, (centralIdeal ℚ ℚ J1).ringCon.mkₐ ℚ u = v :=
      RingCon.mkₐ_surjective _ v
    have hc := Subalgebra.mem_center_iff.mp (ι_mem_center x) u
    rw [smul_eq_mul, op_smul_eq_mul, ← map_mul, ← map_mul, hc, sub_self]
    exact zero_mem _

/-- The Lie endomorphism `x ↦ 2x` of the abelian Lie algebra `ℚ`. -/
noncomputable def twice : ℚ →ₗ⁅ℚ⁆ ℚ :=
  { toLinearMap := (2 : ℚ) • LinearMap.id
    map_lie' := fun {x y} => by
      simp only [LieRing.of_associative_ring_bracket, mul_comm x y, sub_self]
      exact (map_zero ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ)).trans
        (sub_eq_zero.mpr (mul_comm _ _)).symm }

theorem twice_apply (c : ℚ) : twice c = 2 * c := rfl

/-- With no group acting, `Z = U(𝔤)`. -/
theorem adInvariants_empty :
    adInvariants ℚ ℚ (Empty.elim : Empty → ℚ →ₗ⁅ℚ⁆ ℚ) = ⊤ := iInf_of_empty _

/-- `ι 1` is central in `U(ℚ)` but not invariant under `x ↦ 2x`. -/
theorem ι_one_not_mem_adInvariants_twice :
    ι ℚ (1 : ℚ) ∉ adInvariants ℚ ℚ (fun _ : Unit => twice) := by
  intro h
  have h' := Algebra.mem_iInf.mp h ()
  rw [AlgHom.mem_equalizer, AlgHom.id_apply, lift_ι_apply] at h'
  have := congrArg χ1 h'
  norm_num [χ1, twice_apply] at this

/-- On the trivial line `ℚ` (`ι x ↦ 0`) with `e = χ₁`, the two actions of `Z` differ. -/
theorem zActionViaAlgebra_ne_zActionIntrinsic :
    zActionViaAlgebra (CharLine ε1) (χ1.comp (adInvariants ℚ ℚ (Empty.elim : Empty → _)).val) ≠
      zActionIntrinsic (CharLine ε1) := by
  intro h
  have hz : ι ℚ (1 : ℚ) ∈ adInvariants ℚ ℚ (Empty.elim : Empty → ℚ →ₗ⁅ℚ⁆ ℚ) := by
    rw [adInvariants_empty]; exact Algebra.mem_top
  have := LinearMap.congr_fun (DFunLike.congr_fun h ⟨ι ℚ 1, hz⟩) (1 : ℚ)
  change χ1 (ι ℚ 1) * (1 : ℚ) = ε1 (ι ℚ 1) * 1 at this
  simp [χ1, ε1] at this

/-- The character `ψ = id` of `𝔫 = ⊤ ⊆ ℚ`. -/
noncomputable abbrev ψ1 : (⊤ : LieSubalgebra ℚ ℚ) →ₗ⁅ℚ⁆ ℚ := (⊤ : LieSubalgebra ℚ ℚ).incl

/-- The line on which `x` acts by `ψ(x)` is `(𝔫, ψ)`-twisted. -/
theorem isTwistedHarishChandra_charLine :
    isTwistedHarishChandra ℚ ℚ ⊤ ψ1 (ModuleCat.of U1 (CharLine χ1)) := by
  intro x m
  refine ⟨1, ?_⟩
  change χ1 ((ι ℚ (x : ℚ) - algebraMap ℚ U1 (ψ1 x)) ^ 1) * (show ℚ from m) = 0
  simp [χ1, ψ1]
  exact zero_mul (show ℚ from m)

/-- The trivial line is not `(𝔫, ψ)`-twisted for `ψ ≠ 0`. -/
theorem not_isTwistedHarishChandra_trivial :
    ¬ isTwistedHarishChandra ℚ ℚ ⊤ ψ1 (ModuleCat.of U1 (CharLine ε1)) := by
  intro h
  obtain ⟨k, hk⟩ := h ⟨1, LieSubalgebra.mem_top 1⟩ (1 : ℚ)
  change ε1 ((ι ℚ (1 : ℚ) - algebraMap ℚ U1 (ψ1 ⟨1, LieSubalgebra.mem_top 1⟩)) ^ k) * 1 = 0 at hk
  simp [ε1, ψ1] at hk

/-- Every zero object of `D(U(𝔤))` is in `𝔤-mod^{N,ψ}`. -/
theorem twistedHarishChandraDerived_of_isZero (K L : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] [HasDerivedCategory.{w'} (ModuleCat.{w} (UniversalEnvelopingAlgebra K L))]
    (n : LieSubalgebra K L) (ψ : n →ₗ⁅K⁆ K)
    {X : DerivedCategory (ModuleCat.{w} (UniversalEnvelopingAlgebra K L))}
    (hX : CategoryTheory.Limits.IsZero X) : twistedHarishChandraDerived K L n ψ X := by
  intro i x m
  have : Subsingleton ((DerivedCategory.homologyFunctor
      (ModuleCat.{w} (UniversalEnvelopingAlgebra K L)) i).obj X) :=
    ModuleCat.isZero_iff_subsingleton.mp ((DerivedCategory.homologyFunctor _ i).map_isZero hX)
  exact ⟨0, Subsingleton.elim _ _⟩

/-- The complex `CharLine ε₁[0]` (the trivial line in degree `0`) is not in `𝔤-mod^{N,ψ₁}`:
its `H⁰` is the trivial line. -/
theorem not_twistedHarishChandraDerived_single [HasDerivedCategory.{w'} (ModuleCat.{0} U1)] :
    ¬ twistedHarishChandraDerived ℚ ℚ ⊤ ψ1
      ((DerivedCategory.singleFunctor (ModuleCat.{0} U1) 0).obj
        (ModuleCat.of U1 (CharLine ε1))) := by
  intro h
  apply not_isTwistedHarishChandra_trivial
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} U1) 0).app
    (ModuleCat.of U1 (CharLine ε1))
  intro x m
  obtain ⟨k, hk⟩ := h 0 x (e.inv.hom m)
  refine ⟨k, ?_⟩
  have h2 : e.hom.hom (e.inv.hom m) = m := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id]; rfl
  have := congrArg e.hom.hom hk
  rwa [map_smul, map_zero, h2] at this

end UniversalEnvelopingAlgebra.HarishChandraModuleSanity

namespace LieAlgebra.IsKilling.HarishChandraModuleSanity

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] (b : (rootSystem H).Base)

/-- `Z_λ` is BFO's (dot normalisation): granted the unique Harish-Chandra projection of central
elements (`hPBW`, PBW), every element of `Z_λ` kills every functional `f` vanishing on `𝔫V` with
`𝔥`-weight `λ + 2ρ`, i.e. every contragredient highest-weight covector of weight `-λ - 2ρ` (BFO's
`Z_λ ↦ Z_{-λ-2ρ}` under the principal antiautomorphism). Miličić's indexing would give `λ + ρ`. -/
theorem centralCharIdeal_covector {V : Type*} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra K L) V] [Module K V]
    [IsScalarTower K (UniversalEnvelopingAlgebra K L) V] (l : Module.Dual K H)
    (hPBW : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L),
      ∃! u : UniversalEnvelopingAlgebra K H,
        (z : UniversalEnvelopingAlgebra K L) - lift K ((ι K).comp H.incl) u ∈
          (⨆ (i : H.root) (_ : b.IsPos i), (rootSpace H (i : Weight K H L)).toSubmodule).map
            (ι K).toLinearMap * ⊤)
    (f : V →ₗ[K] K)
    (hf : ∀ i : H.root, b.IsPos i → ∀ x ∈ rootSpace H (i : Weight K H L), ∀ v : V,
      f (ι K x • v) = 0)
    (hh : ∀ (h : H) (w : V), f (ι K (h : L) • w) = (l + 2 • b.rho) h * f w)
    {z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)} (hz : z ∈ centralCharIdeal H b l)
    (v : V) : f ((z : UniversalEnvelopingAlgebra K L) • v) = 0 := by
  have hh' : ∀ (h : H) (w : V), f (ι K (h : L) • w) = (l + b.rho + b.rho) h * f w := by
    rwa [add_assoc, ← two_smul ℕ]
  revert v
  unfold centralCharIdeal at hz
  refine Submodule.span_induction
    (p := fun (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) _ =>
      ∀ v : V, f ((z : UniversalEnvelopingAlgebra K L) • v) = 0) ?_ ?_ ?_ ?_ hz
  · intro y hy v
    exact HarishChandraIsomorphism.Sanity.infinitesimalCharacterKernel_covector H b (l + b.rho)
      y (hPBW y) hy f hf hh' v
  · intro v; simp
  · intro y y' _ _ hy hy' v
    rw [Subalgebra.coe_add, add_smul, map_add, hy, hy', add_zero]
  · intro a y _ hy v
    rw [smul_eq_mul, mul_comm, Subalgebra.coe_mul, mul_smul]
    exact hy _

end LieAlgebra.IsKilling.HarishChandraModuleSanity
