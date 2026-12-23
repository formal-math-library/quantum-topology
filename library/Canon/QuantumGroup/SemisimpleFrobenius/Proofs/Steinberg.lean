/-
The tensor product theorem for a given quantum Frobenius homomorphism.
-/
import Canon.QuantumGroup.SimpleHighestWeight
import Canon.RootSystem.Alcove
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.SerreAction
import Canon.Lemmas.QuantumGroup.SmallFrobenius.RootOrder
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergClassical
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergTensor

/-!
# Simple modules and the tensor product theorem

Let `C` be the Cartan datum of a semisimple Lie algebra `𝔤` and `q` a primitive root of unity of
odd order `l > 1`, prime to `3` with a factor of type `G₂`.

* `QuantumGroup.CartanDatum.exists_isSimpleLieModule`: the simple `𝔤`-module of every dominant
  weight, found inside Lusztig's quantum group.
* `QuantumGroup.CartanDatum.exists_linearEquiv_tensorRep_comp`: for a surjective quantum
  Frobenius homomorphism `Fr`, the simple module of highest weight `x₀ + l x₁` is the tensor
  product of that of `x₀` and the pullback of that of `x₁`.
-/

noncomputable section

open scoped TensorProduct
open Canon.SerreAlgebra

namespace QuantumGroup.CartanDatum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {l : ℕ} {q : ℂˣ}

namespace IsQuantumFrobenius

variable {Fr : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping}

variable (hFr : C.IsQuantumFrobenius q Fr) (hq : IsPrimitiveRoot (q : ℂ) l)
include hFr hq

/-- The value on `E_i^(l)`. -/
theorem map_E_order (hl1 : 1 < l) (i : I) :
    Fr (RestrictedUq.E (RootDatum.rootLattice C) ℂ q i l) = Enveloping.e C i := by
  have hord : orderOf q = l := ((IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf).symm
  refine (hFr.1 i l).trans ?_
  rw [hord, if_pos dvd_rfl, Nat.div_self (by omega), Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, pow_one]

/-- The value on `F_i^(l)`. -/
theorem map_F_order (hl1 : 1 < l) (i : I) :
    Fr (RestrictedUq.F (RootDatum.rootLattice C) ℂ q i l) = Enveloping.f C i := by
  have hord : orderOf q = l := ((IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf).symm
  refine (hFr.2 i l).trans ?_
  rw [hord, if_pos dvd_rfl, Nat.div_self (by omega), Nat.factorial_one, Nat.cast_one, inv_one,
    one_smul, pow_one]

variable (hK : ∀ μ, Fr (RestrictedUq.K (RootDatum.rootLattice C) ℂ q μ) = 1) (hodd : Odd l)
  (hl1 : 1 < l) (hprim : ∀ i, IsPrimitiveRoot (q ^ C.d i) l)
include hK hodd hl1 hprim

/-- A quantum Frobenius homomorphism kills the first divided powers. -/
theorem killsSmall :
    RestrictedUq.KillsSmall
      (Fr.toAlgHom : RestrictedUq (RootDatum.rootLattice C) ℂ q →ₐ[ℂ] C.Enveloping) l := by
  have hord : orderOf q = l := ((IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf).symm
  refine ⟨hl1, hodd, hprim, fun i => ?_, fun i => ?_, hK⟩
  · refine (hFr.1 i 1).trans (if_neg ?_)
    rw [hord, Nat.dvd_one]
    omega
  · refine (hFr.2 i 1).trans (if_neg ?_)
    rw [hord, Nat.dvd_one]
    omega

/-- The value on `[K_i; 0 choose l]`. -/
theorem map_kBinomial_order (i : I) :
    Fr (RestrictedUq.kBinomial (RootDatum.rootLattice C) ℂ q i 0 l) = Enveloping.h C i := by
  have h := (hFr.killsSmall hq hK hodd hl1 hprim).e_mul_f i
  have hE := hFr.map_E_order hq hl1 i
  have hF := hFr.map_F_order hq hl1 i
  have hef : Enveloping.e C i * Enveloping.f C i = Enveloping.f C i * Enveloping.e C i +
      Fr (RestrictedUq.kBinomial (RootDatum.rootLattice C) ℂ q i 0 l) :=
    ((congrArg₂ (· * ·) hE.symm hF.symm).trans h).trans
      (congrArg₂ (· + ·) (congrArg₂ (· * ·) hF hE) rfl)
  have h' := (isSerreFamily_gen (k := ℂ) (A := C.cartan)).lie_E_F_self i
  have h'' := congrArg (UniversalEnvelopingAlgebra.ι ℂ) h'
  rw [LieHom.map_lie, Ring.lie_def] at h''
  refine Eq.trans ?_ h''
  exact eq_sub_of_add_eq' hef.symm

end IsQuantumFrobenius

variable [Fintype I]

/-- For every dominant weight there is a simple `𝔤`-module with that highest weight. -/
theorem exists_isSimpleLieModule (hC : C.IsSemisimple) (hodd : Odd l) (hl1 : 1 < l)
    (hG2 : C.HasFactorG2 → ¬3 ∣ l) (hq : IsPrimitiveRoot (q : ℂ) l) {x : I → ℤ}
    (hx : C.IsDominant x) :
    ∃ (m : ℕ) (π : C.Enveloping →ₐ[ℂ] Module.End ℂ (Fin m → ℂ)),
      C.IsSimpleLieModule π x := by
  obtain ⟨m, φ, w, hirr, hφ, hw0, hwE, hwh⟩ := RestrictedUq.exists_killsSmall_irreducible (ζ := q)
    hC.1 hl1 hodd (hC.isPrimitiveRoot_units_pow_d hodd hG2 hq) (IsSemisimple.units_pow_eq_one hq)
    (fun i j hij => hC.serreExp_le hodd hG2 hl1 hij) hx
  let π : C.Enveloping →ₐ[ℂ] Module.End ℂ (Fin m → ℂ) :=
    UniversalEnvelopingAlgebra.lift ℂ hφ.lieHom
  have he : ∀ i, π (Enveloping.e C i) = φ (RestrictedUq.E _ ℂ q i l) := fun i =>
    (UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _).trans (hφ.lieHom_genE i)
  have hf : ∀ i, π (Enveloping.f C i) = φ (RestrictedUq.F _ ℂ q i l) := fun i =>
    (UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _).trans (hφ.lieHom_genF i)
  have hh : ∀ i, π (Enveloping.h C i) = φ (RestrictedUq.kBinomial _ ℂ q i 0 l) := fun i =>
    (UniversalEnvelopingAlgebra.lift_ι_apply ℂ _ _).trans (hφ.lieHom_genH i)
  refine ⟨m, π, inferInstance, ⟨hirr.1, fun P hP => hirr.2 P fun a u hu => ?_⟩, w, hw0,
    fun i => by rw [hh]; exact hwh i, fun i => by rw [he]; exact hwE i⟩
  refine RestrictedUq.map_mem_of_generators _ ℂ q φ P (fun i n u hu => ?_) (fun i n u hu => ?_)
    (fun μ u hu => by rwa [hφ.map_K]) a hu
  · by_cases hn : l ∣ n
    · obtain ⟨r, rfl⟩ := hn
      rw [hφ.map_E_mul, ← he, ← map_pow, ← map_smul]
      exact hP _ u hu
    · rw [hφ.map_E_of_not_dvd i hn, LinearMap.zero_apply]
      exact P.zero_mem
  · by_cases hn : l ∣ n
    · obtain ⟨r, rfl⟩ := hn
      rw [hφ.map_F_mul, ← hf, ← map_pow, ← map_smul]
      exact hP _ u hu
    · rw [hφ.map_F_of_not_dvd i hn, LinearMap.zero_apply]
      exact P.zero_mem

omit [DecidableEq I] in
/-- For every dominant weight there is a simple type 1 module with that highest weight. -/
theorem exists_isSimpleTypeOneModule (hC : C.IsSemisimple) (q : ℂˣ) {x : I → ℤ}
    (hx : C.IsDominant x) :
    ∃ (m : ℕ) (ρ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ (Fin m → ℂ)),
      C.IsSimpleTypeOneModule q ρ x := by
  obtain ⟨m, σ, w, hirr, htype, hw0, hw, hE⟩ :=
    RestrictedUq.exists_irreducible_of_isDominant hC.1 q hx
  exact ⟨m, σ, inferInstance, hirr, htype, w, hw0, hw,
    fun i n hn => hE i n (Nat.pos_iff_ne_zero.1 hn)⟩

omit [DecidableEq I] in
/-- Simple type 1 modules of the same highest weight are isomorphic. -/
theorem IsSimpleTypeOneModule.exists_linearEquiv (hC : C.IsSemisimple) {V V' : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {ρ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V}
    {ρ' : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V'} {x : I → ℤ}
    (h : C.IsSimpleTypeOneModule q ρ x) (h' : C.IsSimpleTypeOneModule q ρ' x) :
    ∃ φ : V ≃ₗ[ℂ] V', Hopf.IsRepHom ρ ρ' φ.toLinearMap := by
  obtain ⟨v, hv0, hv, hE⟩ := h.exists_highest
  obtain ⟨v', hv0', hv', hE'⟩ := h'.exists_highest
  have := h.finite
  have := h'.finite
  exact RestrictedUq.exists_linearEquiv_of_irreducible (C := C) (ζ := q) hC.1
    h.irreducible h'.irreducible hv hv0 (fun i r hr => hE i r (Nat.pos_of_ne_zero hr))
    hv' hv0' (fun i r hr => hE' i r (Nat.pos_of_ne_zero hr))

omit [DecidableEq I] [Fintype I] in
/-- A weight is `x₀ + l x₁` for exactly one restricted `x₀` and one dominant `x₁` when it is
dominant. -/
theorem existsUnique_restricted_add_smul (hl1 : 1 < l) {x : I → ℤ} (hx : C.IsDominant x) :
    ∃! p : (I → ℤ) × (I → ℤ),
      C.IsRestrictedWeight l p.1 ∧ C.IsDominant p.2 ∧ x = p.1 + (l : ℤ) • p.2 := by
  have hl : (0 : ℤ) < l := by exact_mod_cast (show 0 < l by omega)
  refine ⟨(fun i => x i % l, fun i => x i / l),
    ⟨fun i => ⟨Int.emod_nonneg _ hl.ne', Int.emod_lt_of_pos _ hl⟩,
      fun i => Int.ediv_nonneg (hx i) hl.le,
      funext fun i => (Int.emod_add_mul_ediv (x i) l).symm⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, -, rfl⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (ha i).1 (ha i).2]
  · rw [Int.add_mul_ediv_left _ _ hl.ne', Int.ediv_eq_zero_of_lt (ha i).1 (ha i).2, zero_add]

/-- **The tensor product theorem** for a surjective quantum Frobenius homomorphism. -/
theorem exists_linearEquiv_tensorRep_comp (hC : C.IsSemisimple) (hodd : Odd l) (hl1 : 1 < l)
    (hG2 : C.HasFactorG2 → ¬3 ∣ l) (hq : IsPrimitiveRoot (q : ℂ) l)
    {Fr : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping} (hFr : C.IsQuantumFrobenius q Fr)
    (hK : ∀ μ, Fr (RestrictedUq.K (RootDatum.rootLattice C) ℂ q μ) = 1)
    (hsurj : Function.Surjective Fr) {x x₀ x₁ : I → ℤ} (hx₀ : C.IsRestrictedWeight l x₀)
    (hx : x = x₀ + (l : ℤ) • x₁) {V V₀ W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀]
    [Module ℂ V₀] [AddCommGroup W] [Module ℂ W]
    {ρ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V}
    {ρ₀ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V₀}
    {π : C.Enveloping →ₐ[ℂ] Module.End ℂ W} (h : C.IsSimpleTypeOneModule q ρ x)
    (h₀ : C.IsSimpleTypeOneModule q ρ₀ x₀) (hπ : C.IsSimpleLieModule π x₁) :
    ∃ φ : V ≃ₗ[ℂ] V₀ ⊗[ℂ] W,
      Hopf.IsRepHom ρ (Hopf.tensorRep ρ₀ (π.comp Fr.toAlgHom)) φ.toLinearMap := by
  have hprim := hC.isPrimitiveRoot_units_pow_d hodd hG2 hq
  obtain ⟨v, hv0, hv, hE⟩ := h₀.exists_highest
  obtain ⟨w, hw0, hwh, hwe⟩ := hπ.exists_highest
  have := h₀.finite
  have := hπ.finite
  let σ : RestrictedUq (RootDatum.rootLattice C) ℂ q →ₐ[ℂ] Module.End ℂ W :=
    π.comp Fr.toAlgHom
  have hks := hFr.killsSmall hq hK hodd hl1 hprim
  have hσ : RestrictedUq.KillsSmall σ l := ⟨hl1, hodd, hprim,
    fun i => (congrArg π (hks.map_E_one i)).trans (map_zero π),
    fun i => (congrArg π (hks.map_F_one i)).trans (map_zero π),
    fun μ => (congrArg π (hks.map_K μ)).trans (map_one π)⟩
  have hσirr : Hopf.IsIrreducibleRep σ := ⟨hπ.irreducible.1, fun P hP =>
    hπ.irreducible.2 P fun a u hu => by
      obtain ⟨z, rfl⟩ := hsurj a
      exact hP z u hu⟩
  have hwE : ∀ i, σ (RestrictedUq.E _ ℂ q i l) w = 0 := fun i =>
    (congrArg (fun a => π a w) (hFr.map_E_order hq hl1 i)).trans (hwe i)
  have hwH : ∀ i, σ (RestrictedUq.kBinomial _ ℂ q i 0 l) w = (x₁ i : ℂ) • w := fun i =>
    (congrArg (fun a => π a w) (hFr.map_kBinomial_order hq hK hodd hl1 hprim i)).trans (hwh i)
  have hEr : ∀ i (r : ℕ), r ≠ 0 →
      ρ₀ (RestrictedUq.E (RootDatum.rootLattice C) ℂ q i r) v = 0 :=
    fun i r hr => hE i r (Nat.pos_of_ne_zero hr)
  have hirr := RestrictedUq.isIrreducibleRep_tensorRep (C := C) (ζ := q) (ρ := ρ₀) (σ := σ) hv hv0
    hEr hσ hw0 hwE hwH hC.1 h₀.irreducible (fun i j hij => hC.serreExp_le hodd hG2 hl1 hij)
    (fun i => (hx₀ i).2) hσirr
  obtain ⟨hmem, hne, hkill⟩ := RestrictedUq.tmul_highest (C := C) (ζ := q) (ρ := ρ₀) (σ := σ)
    hv hv0 hEr hσ hw0 hwE hwH
  obtain ⟨u, hu0, hu, hEu⟩ := h.exists_highest
  have := h.finite
  exact RestrictedUq.exists_linearEquiv_of_irreducible (C := C) (ζ := q) hC.1 h.irreducible hirr
    hu hu0 (fun i r hr => hEu i r (Nat.pos_of_ne_zero hr)) (hx ▸ hmem) hne hkill

end QuantumGroup.CartanDatum

end
