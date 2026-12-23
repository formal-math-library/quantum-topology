/-
Tests for integral forms of the modules of a quantum group.
-/
import Canon.Published3.QuantumGroup.ModuleIntegralForm
import Canon.Lemmas.Links3.QuantumGroup.ModuleIntegralForm
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.Tilting.RankOneTensor
import Canon.Lemmas.Tilting.Ribbon.SpecializationTensorHom
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Mathlib.Tactic

/-!
# Tests for integral forms of modules

* A module with an integral form is finitely generated and the sum of its weight spaces; over the
  field of fractions it is the extension of scalars of the integral form.
* The lattice of a Weyl module: it is an integral form, free, and in rank one the vectors with
  coordinates in `A`.
* The Weyl module with the basis `v`, `F v`: the lattice spanned by `v` and `p F v` is an integral
  form only if `p` is invertible.
-/

namespace Published3

open _root_.QuantumGroup Tilting

section General

variable {I B V : Type*} [CommRing B] [AddCommGroup V] [Module B V] {C : CartanDatum I} {ζ : Bˣ}
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V} {A : Subring B}
  {M : Submodule A V}

/-- A module with an integral form is finitely generated. -/
theorem IsIntegralForm.finite (h : IsIntegralForm ρ M) : Module.Finite B V := by
  obtain ⟨s, hs⟩ := h.fg
  refine ⟨⟨s, ?_⟩⟩
  rw [← h.span_eq_top, ← hs, Submodule.span_span_of_tower]

/-- A module with an integral form is of type 1: it is the sum of its weight spaces. -/
theorem IsIntegralForm.isTypeOne (h : IsIntegralForm ρ M) : RestrictedUq.IsTypeOne ρ := by
  refine eq_top_iff.2 (h.span_eq_top ▸ Submodule.span_le.2 fun m hm => ?_)
  refine Submodule.iSup_induction _ (motive := fun w => w ∈ ⨆ x, RestrictedUq.weightSpace ρ x)
    (h.le_iSup_weightSpace hm) (fun x w hw => Submodule.mem_iSup_of_mem x hw.2)
    (Submodule.zero_mem _) fun _ _ => Submodule.add_mem _

end General

/-- Over the field of fractions of `A`, a module is the extension of scalars of its integral forms.
-/
theorem IsIntegralForm.isBaseChange {I K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {C : CartanDatum I} {ζ : Kˣ} {ρ : RestrictedUq (RootDatum.rootLattice C) K ζ →ₐ[K] Module.End K V}
    {A : Subring K} [IsFractionRing A K] {M : Submodule A V} (h : IsIntegralForm ρ M) :
    IsBaseChange K M.subtype :=
  (isBaseChange_subtype_iff A M).2 h.span_eq_top

/-! ### Weyl modules -/

section Weyl

variable {I B : Type*} [CommRing B] {A : Subring B} {ζ : Bˣ} (C : CartanDatum I) (x : I → ℤ)

/-- The Weyl modules of a quantum group of finite type with a dominant highest weight have an
integral form over every ring that contains `ζ` and its inverse: the highest weight vector generates
it. -/
theorem weylLattice_isIntegralForm [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hx : C.IsDominant x) (hζ : (ζ : B) ∈ A) (hζ' : ((ζ⁻¹ : Bˣ) : B) ∈ A) :
    IsIntegralForm (WeylModule.action C B ζ x) (weylLattice C A ζ x) :=
  isIntegralForm_weylLattice C x hC hx hζ hζ'

/-- It is a free module over `A`. -/
theorem free_weylLattice [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (hx : C.IsDominant x) (hζ : (ζ : B) ∈ A) (hζ' : ((ζ⁻¹ : Bˣ) : B) ∈ A) :
    Module.Free A (weylLattice C A ζ x) := by
  obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, x = fun i => (n i : ℤ) :=
    ⟨fun i => (x i).toNat, funext fun i => (Int.toNat_of_nonneg (hx i)).symm⟩
  have := WeylModule.IntegralForm.free C n hC
  let b := WeylModule.latticeBasis C B ζ _ (Module.Free.chooseBasis (laurentSubalgebra ℤ ℚ)
    (WeylModule.IntegralForm C fun i => (n i : ℤ)))
  rw [weylLattice_eq_span_latticeBasis C _ hζ hζ']
  exact Module.Free.of_basis (Module.Basis.span (b.linearIndependent.restrict_scalars
    (R := A) fun a a' h => Subtype.ext (by simpa [Subring.smul_def] using h)))

/-- Over `B` itself the highest weight vector generates the whole Weyl module. -/
theorem weylLattice_top : weylLattice C ⊤ ζ x = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w ∈ Submodule.span (RestrictedUq (RootDatum.rootLattice C) B ζ)
      {WeylModule.highestWeightVector C B ζ x} := by
    rw [WeylModule.span_highestWeightVector]
    exact Submodule.mem_top
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hw
  have hu : u ∈ Submodule.span B
      (Set.range (RestrictedUq.ofLusztigForm (RootDatum.rootLattice C) B ζ)) := by
    rw [RestrictedUq.span_range_ofLusztigForm]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨u, rfl⟩ := hu
    exact Submodule.subset_span ⟨u, rfl⟩
  | zero =>
    rw [zero_smul]
    exact Submodule.zero_mem _
  | add u u' _ _ h h' =>
    rw [add_smul]
    exact Submodule.add_mem _ (h trivial (Submodule.mem_span_singleton.2 ⟨u, rfl⟩))
      (h' trivial (Submodule.mem_span_singleton.2 ⟨u', rfl⟩))
  | smul b u _ h =>
    rw [smul_assoc]
    exact Submodule.smul_mem _ (⟨b, trivial⟩ : (⊤ : Subring B))
      (h trivial (Submodule.mem_span_singleton.2 ⟨u, rfl⟩))

end Weyl

section RankOne

variable {I B : Type*} [Unique I] [CommRing B] {A : Subring B} {ζ : Bˣ} (C : CartanDatum I)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

/-- In rank one the lattice consists of the combinations of the vectors `F^(a) v` with coefficients
in `A`. -/
theorem mem_weylLattice_iff (hζ : (ζ : B) ∈ A) (hζ' : ((ζ⁻¹ : Bˣ) : B) ∈ A)
    (w : WeylModule C B ζ x) :
    w ∈ weylLattice C A ζ x ↔ ∀ j, WeylModule.rankOneCoord C B ζ x n hx w j ∈ A := by
  constructor
  · let N : Submodule A (WeylModule C B ζ x) :=
      { carrier := {w | ∀ j, WeylModule.rankOneCoord C B ζ x n hx w j ∈ A}
        add_mem' := fun {v w} hv hw j => by
          rw [map_add]
          exact A.add_mem (hv j) (hw j)
        zero_mem' := fun j => by
          rw [map_zero]
          exact A.zero_mem
        smul_mem' := fun a w hw j => by
          rw [show a • w = (a : B) • w from rfl, map_smul]
          exact A.mul_mem a.2 (hw j) }
    have hd : ((ζ ^ C.d default : Bˣ) : B) ∈ A := by
      rw [Units.val_pow_eq_pow_val]
      exact A.pow_mem hζ _
    have hd' : (((ζ ^ C.d default)⁻¹ : Bˣ) : B) ∈ A := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]
      exact A.pow_mem hζ' _
    refine fun hw => weylLattice_le C x hζ hζ' N ?_ (fun i r w hw j => ?_) (fun i r w hw j => ?_)
      (fun μ w hw j => ?_) hw
    · intro j
      rw [WeylModule.rankOneCoord_highestWeightVector, Pi.single_apply]
      split_ifs
      exacts [A.one_mem, A.zero_mem]
    · rw [WeylModule.rankOneCoord_E_smul, Matrix.mulVec, dotProduct]
      exact A.sum_mem fun j' _ => A.mul_mem (Sl2Weyl.EDiv_apply_mem A _ n hd hd' r j j') (hw j')
    · rw [WeylModule.rankOneCoord_F_smul, Matrix.mulVec, dotProduct]
      exact A.sum_mem fun j' _ => A.mul_mem (Sl2Weyl.FDiv_apply_mem A _ n hd hd' r j j') (hw j')
    · rw [WeylModule.rankOneCoord_K_smul]
      exact A.mul_mem (val_zpow_mem A ζ hζ hζ' _) (hw j)
  · intro h
    rw [eq_sum_smul_weylVec C B ζ x n hx w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (⟨_, h j⟩ : A) ?_
    exact action_mem_weylLattice C x _ (highestWeightVector_mem_weylLattice C x)

/-- In the Weyl module with the basis `v`, `F v`, the lattice spanned by `v` and `p F v` is an
integral form only if `p` is invertible in `A`. -/
theorem isUnit_of_isIntegralForm (hx : x default = 1) (p : A)
    (h : IsIntegralForm (WeylModule.action C B ζ x)
      (Submodule.span A {weylVec C B ζ x 0, p • weylVec C B ζ x 1})) : IsUnit p := by
  have h1 := h.map_mem ⟨_, Uq.dividedPower_F_mem_lusztigForm default 1⟩ (weylVec C B ζ x 0)
    (Submodule.subset_span (Or.inl rfl))
  have e : WeylModule.action C B ζ x (RestrictedUq.ofLusztigForm _ B ζ
      ⟨_, Uq.dividedPower_F_mem_lusztigForm default 1⟩) (weylVec C B ζ x 0) = weylVec C B ζ x 1 := by
    rw [weylVec_zero]
    rfl
  rw [e] at h1
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h1
  have h0 : WeylModule.rankOneCoord C B ζ x 1 hx (weylVec C B ζ x 0) = Pi.single 0 1 := by
    rw [weylVec_zero, WeylModule.rankOneCoord_highestWeightVector]
  have h1 : WeylModule.rankOneCoord C B ζ x 1 hx (weylVec C B ζ x 1) = Pi.single 1 1 := by
    have := F_smul_highestWeightVector_eq_symm_single C B ζ x 1 hx default 1
    rw [weylVec, ← LinearEquiv.eq_symm_apply]
    exact this
  have hc := congrArg (fun w => WeylModule.rankOneCoord C B ζ x 1 hx w 1) hab
  simp only [map_add, Subring.smul_def, map_smul, h0, h1] at hc
  refine IsUnit.of_mul_eq_one b (Subtype.ext ?_)
  simpa [mul_comm] using hc

end RankOne

/-! ### Examples over the integers, at `ζ = 1` -/

/-- The lattice of the Weyl module with the basis `v`, `F v` contains `F v`. -/
theorem F_smul_mem_weylLattice :
    weylVec (CartanDatum.typeA 1) ℚ 1 (fun _ => 1) 1 ∈
      weylLattice (CartanDatum.typeA 1) (Int.castRingHom ℚ).range 1 fun _ => 1 :=
  action_mem_weylLattice _ _ _ (highestWeightVector_mem_weylLattice _ _)

/-- It does not contain half of the highest weight vector. -/
theorem half_smul_notMem_weylLattice :
    (1 / 2 : ℚ) • weylVec (CartanDatum.typeA 1) ℚ 1 (fun _ => 1) 0 ∉
      weylLattice (CartanDatum.typeA 1) (Int.castRingHom ℚ).range 1 fun _ => 1 := by
  intro h
  have h' := (mem_weylLattice_iff (CartanDatum.typeA 1) (fun _ => 1) 1 rfl (Subring.one_mem _)
    (by rw [inv_one]; exact Subring.one_mem _) _).1 h 0
  rw [map_smul, weylVec_zero, WeylModule.rankOneCoord_highestWeightVector] at h'
  obtain ⟨n, hn⟩ := h'
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast
    simp at hn
    linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The lattice spanned by `v` and `2 F v` is not an integral form. -/
theorem not_isIntegralForm_two :
    ¬ IsIntegralForm (WeylModule.action (CartanDatum.typeA 1) ℚ 1 fun _ => 1)
      (Submodule.span (Int.castRingHom ℚ).range {weylVec (CartanDatum.typeA 1) ℚ 1 (fun _ => 1) 0,
        (2 : (Int.castRingHom ℚ).range) • weylVec (CartanDatum.typeA 1) ℚ 1 (fun _ => 1) 1}) := by
  intro h
  obtain ⟨⟨_, n, rfl⟩, hb⟩ := (isUnit_of_isIntegralForm _ _ rfl 2 h).exists_right_inv
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
    push_cast
    exact congrArg Subtype.val hb
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-! ### Modules without an integral form -/

/-- The one-dimensional module over `ℚ` at `ζ = 1` on which `K` is `-1`. -/
noncomputable def signRep : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) ℚ 1 →ₐ[ℚ]
    Module.End ℚ ℚ :=
  (Algebra.lmul ℚ ℚ).comp (RestrictedUq.signHom _ ℚ 1 (Finsupp.applyAddHom 0))

/-- It has no vector with a weight, so no integral form over any ring. -/
theorem not_isIntegralForm_signRep (A : Subring ℚ) (M : Submodule A ℚ) :
    ¬ IsIntegralForm signRep M := by
  intro h
  have key : ∀ x, RestrictedUq.weightSpace signRep x = ⊥ := by
    intro x
    refine eq_bot_iff.2 fun v hv => ?_
    have h1 := (hv 0).1
    rw [one_pow, one_zpow, Units.val_one, one_smul] at h1
    change RestrictedUq.signHom _ ℚ 1 (Finsupp.applyAddHom 0) (RestrictedUq.K _ ℚ 1 _) * v = v at h1
    rw [RestrictedUq.signHom_K] at h1
    have h2 : (Finsupp.applyAddHom (0 : Fin 1))
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0) = (1 : ℤ) := by
      simp [RootDatum.rootLattice]
    rw [h2] at h1
    simp at h1
    rw [Submodule.mem_bot]
    linarith
  have h1 := h.isTypeOne
  rw [RestrictedUq.IsTypeOne] at h1
  simp only [key, iSup_bot] at h1
  exact bot_ne_top h1

end Published3
