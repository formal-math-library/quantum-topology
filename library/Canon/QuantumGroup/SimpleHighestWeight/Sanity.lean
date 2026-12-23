/-
Tests for simple modules of a given highest weight and for restricted weights.
-/
import Canon.QuantumGroup.SimpleHighestWeight
import Canon.Hopf.Irreducible.Sanity
import Canon.QuantumGroup.SemisimpleFrobenius.Sanity
import Canon.QuantumGroup.RestrictedWeight.Sanity
import Canon.QuantumGroup.SerreEnveloping.Sanity
import Canon.RootSystem.Alcove
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.QuantumGroup.SimpleHighestWeightInfinite
import Canon.Lemmas.QuantumGroup.SimpleHighestWeightModules
import Canon.Lemmas.QuantumGroup.SmallFrobenius.TypeAOne

/-!
# Tests for `IsSimpleTypeOneModule`, `IsSimpleLieModule` and `IsRestrictedWeight`

* The restricted weights are the box `0 ≤ x i < l`; they are dominant.
* Quantum `𝔰𝔩₂` at any parameter: the two-dimensional Weyl module is simple of type 1 of highest
  weight `1`, and of no other sign of weight; the trivial module on a plane is not simple.
* `𝔰𝔩₂`: the natural module is simple of highest weight `1`, not of highest weight `-1` or `3`;
  the trivial line is simple of highest weight `0`, the trivial plane is not simple.
* At a root of unity of order `l` the Frobenius pullback of the natural module has highest weight
  `l` and not `-l`, although every vector in it is killed by `E`.
* The highest weight of a simple module of `𝔰𝔩₂`, and of a simple type 1 module of quantum `𝔰𝔩₂`
  at any parameter, is not negative, by finite dimension.
* The trivial module has highest weight `0` and not `1`; a dominant weight is uniquely a restricted
  one plus `l` times a dominant one.
-/

noncomputable section

namespace QuantumGroup.CartanDatum.SimpleHighestWeightSanity

open RestrictedWeightSanity SemisimpleFrobeniusSanity SerreEnvelopingSanity

section Restricted

variable {I : Type*} (C : CartanDatum I)

/-- The restricted weights form the box `[0, l) ^ I`. -/
theorem setOf_isRestrictedWeight (l : ℕ) :
    {x | C.IsRestrictedWeight l x} = Set.univ.pi fun _ => Set.Ico (0 : ℤ) l := by
  ext x
  simp [IsRestrictedWeight]

/-- The weight `2` of `𝔰𝔩₂` is `3`-restricted. -/
theorem isRestrictedWeight_typeA_one : (typeA 1).IsRestrictedWeight 3 fun _ => 2 :=
  fun _ => by norm_num

/-- For `l = 1` only the weight `0` is restricted. -/
theorem isRestrictedWeight_one_iff (x : I → ℤ) : C.IsRestrictedWeight 1 x ↔ x = 0 :=
  ⟨fun h => funext fun i => by have := h i; simp only [Pi.zero_apply]; omega,
    fun h i => by subst h; simp⟩

/-- In type `A₂` for `l = 3`: `(2, 0)` is restricted; `(3, 0)` and `(-1, 1)` are not. -/
theorem isRestrictedWeight_typeA_two :
    (typeA 2).IsRestrictedWeight 3 ![2, 0] ∧ ¬ (typeA 2).IsRestrictedWeight 3 ![3, 0] ∧
      ¬ (typeA 2).IsRestrictedWeight 3 ![-1, 1] := by
  refine ⟨fun i => by fin_cases i <;> simp, fun h => ?_, fun h => ?_⟩ <;>
    simpa using h 0

end Restricted

/-- An operator algebra on the plane that contains the two nilpotent matrix units acts
irreducibly. -/
theorem isIrreducibleRep_plane {A : Type*} [Ring A] [Algebra ℂ A]
    (ρ : A →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ)) {a b : A} (ha : ∀ v, ρ a v = ![v 1, 0])
    (hb : ∀ v, ρ b v = ![0, v 0]) : Hopf.IsIrreducibleRep ρ := by
  refine ⟨inferInstance, fun W hW => or_iff_not_imp_left.2 fun hne => ?_⟩
  obtain ⟨v, hv, hv0⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have h0 : ∃ c : ℂ, c ≠ 0 ∧ ![c, 0] ∈ W := by
    rcases eq_or_ne (v 1) 0 with h | h
    · exact ⟨v 0, fun h' => hv0 (funext fun i => by fin_cases i <;> assumption),
        (show v = ![v 0, 0] from funext fun i => by fin_cases i <;> simp [h]) ▸ hv⟩
    · exact ⟨v 1, h, ha v ▸ hW a v hv⟩
  obtain ⟨c, hc, h1⟩ := h0
  have h2 : ![0, c] ∈ W := by simpa [hb] using hW b _ h1
  refine eq_top_iff.2 fun w _ => ?_
  have : w = (w 0 / c) • ![c, 0] + (w 1 / c) • ![0, c] := by
    funext i; fin_cases i <;> simp [hc]
  exact this ▸ W.add_mem (W.smul_mem _ h1) (W.smul_mem _ h2)

/-- The scalar action on a plane is not irreducible. -/
theorem not_isIrreducibleRep_scalar {A : Type*} [Ring A] [Algebra ℂ A] (χ : A →ₐ[ℂ] ℂ) :
    ¬ Hopf.IsIrreducibleRep ((Algebra.ofId ℂ (Module.End ℂ (Fin 2 → ℂ))).comp χ) := by
  intro h
  rcases h.2 (ℂ ∙ ![1, 0]) (fun a w hw => by
    simpa [Module.algebraMap_end_apply] using Submodule.smul_mem _ (χ a) hw) with h0 | h1
  · have := Submodule.span_singleton_eq_bot.1 h0
    simpa using congrFun this 0
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h1 ▸ Submodule.mem_top : (![0, 1] : Fin 2 → ℂ) ∈ ℂ ∙ ![1, 0])
    simpa using congrFun hc 1

section Quantum

variable (q : ℂˣ)

/-- `E^(1)` and `F^(1)` on the two-dimensional Weyl module. -/
theorem weyl_E_F (v : Fin 2 → ℂ) :
    weylEnd ℂ q 1 (RestrictedUq.E (RootDatum.rootLattice (typeA 1)) ℂ q 0 1) v = ![v 1, 0] ∧
      weylEnd ℂ q 1 (RestrictedUq.F (RootDatum.rootLattice (typeA 1)) ℂ q 0 1) v = ![0, v 0] := by
  rw [weylEnd_apply, weylEnd_apply, RestrictedUq.weylRep_E, RestrictedUq.weylRep_F]
  constructor <;> funext a <;> fin_cases a <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Sl2Weyl.EDiv_apply, Sl2Weyl.FDiv_apply,
      qBinomial]

/-- The two-dimensional Weyl module of quantum `𝔰𝔩₂` is simple of type 1 of highest weight `1`. -/
theorem isSimpleTypeOneModule_natural :
    (typeA 1).IsSimpleTypeOneModule q
      ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
        (RestrictedUq.weylRep ℂ q 1)) ![1] := by
  show (typeA 1).IsSimpleTypeOneModule q (weylEnd ℂ q 1) ![1]
  refine ⟨inferInstance, isIrreducibleRep_plane _ (fun v => (weyl_E_F q v).1)
    (fun v => (weyl_E_F q v).2), isTypeOne_weylEnd ℂ q 1, Pi.single 0 1, by simp,
    single_mem_weightSpace_weylEnd ℂ q 1 0 _ (by simp), fun i n hn => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change weylEnd ℂ q 1 (RestrictedUq.E (RootDatum.rootLattice (typeA 1)) ℂ q 0 n) _ = 0
  rw [weylEnd_single, RestrictedUq.weylRep_E]
  funext a
  rw [Sl2Weyl.EDiv_apply, if_neg]
  · rfl
  · simp only [Fin.val_zero]; omega

/-- It is not of highest weight `-1`. -/
theorem not_isSimpleTypeOneModule_natural :
    ¬ (typeA 1).IsSimpleTypeOneModule q
      ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
        (RestrictedUq.weylRep ℂ q 1)) ![-1] := by
  show ¬ (typeA 1).IsSimpleTypeOneModule q (weylEnd ℂ q 1) ![-1]
  rintro ⟨-, -, -, v, hv0, hv, hE⟩
  have h := congrFun ((hv 0).2 1) 0
  rw [weylEnd_kBinomial_one] at h
  have h1 : v 0 = 0 := by
    simp [qBinomialInt_one_right, qInt_neg, qInt_one] at h
    linear_combination h / 2
  have h2 := congrFun ((weyl_E_F q v).1.symm.trans (hE 0 1 one_pos)) 0
  exact hv0 (funext fun i => by fin_cases i <;> simp_all)

/-- The trivial action on a plane is not a simple module of highest weight `0`. -/
theorem not_isSimpleTypeOneModule_trivial_plane :
    ¬ (typeA 1).IsSimpleTypeOneModule q ((Algebra.ofId ℂ (Module.End ℂ (Fin 2 → ℂ))).comp
      (Bialgebra.counitAlgHom ℂ _)) 0 :=
  fun h => not_isIrreducibleRep_scalar _ h.irreducible

end Quantum

section Lie

/-- The natural module of `𝔰𝔩₂` is simple of highest weight `1`, and of highest weight neither
`-1` nor `3`. -/
theorem exists_isSimpleLieModule_natural :
    ∃ π : (typeA 1).Enveloping →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ),
      (typeA 1).IsSimpleLieModule π ![1] ∧ ¬ (typeA 1).IsSimpleLieModule π ![-1] ∧
        ¬ (typeA 1).IsSimpleLieModule π ![3] := by
  obtain ⟨π₀, hh, he, hf⟩ := exists_sl2_matrices
  let π := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp π₀
  have E : ∀ v, π (Enveloping.e _ 0) v = ![v 1, 0] := fun v => by
    funext a; fin_cases a <;> simp [π, he, Matrix.mulVec, dotProduct]
  have F : ∀ v, π (Enveloping.f _ 0) v = ![0, v 0] := fun v => by
    funext a; fin_cases a <;> simp [π, hf, Matrix.mulVec, dotProduct]
  have H : ∀ v, π (Enveloping.h _ 0) v = ![v 0, -v 1] := fun v => by
    funext a; fin_cases a <;> simp [π, hh, Matrix.mulVec, dotProduct]
  have top : ∀ {x : ℤ}, (typeA 1).IsSimpleLieModule π ![x] → x = 1 := by
    rintro x ⟨-, -, v, hv0, hh', he'⟩
    have h1 := congrFun ((E v).symm.trans (he' 0)) 0
    have h0 := congrFun ((H v).symm.trans (hh' 0)) 0
    simp at h1 h0
    have : v 0 ≠ 0 := fun h => hv0 (funext fun i => by fin_cases i <;> assumption)
    exact_mod_cast (mul_eq_right₀ this).1 h0.symm
  refine ⟨π, ⟨inferInstance, isIrreducibleRep_plane π E F, ![1, 0], by simp,
    fun i => ?_, fun i => ?_⟩, fun h => ?_, fun h => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [H]; simp
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [E]; simp
  · have := top h; omega
  · have := top h; omega

/-- The trivial line is simple of highest weight `0`; the trivial plane is not simple. -/
theorem isSimpleLieModule_trivial :
    (typeA 1).IsSimpleLieModule
        ((Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (Bialgebra.counitAlgHom ℂ _)) 0 ∧
      ¬ (typeA 1).IsSimpleLieModule ((Algebra.ofId ℂ (Module.End ℂ (Fin 2 → ℂ))).comp
        (Bialgebra.counitAlgHom ℂ _)) 0 := by
  refine ⟨⟨inferInstance, Hopf.isIrreducibleRep_of_finrank_eq_one
    (Module.finrank_self ℂ) _, 1, one_ne_zero, fun i => ?_, fun i => ?_⟩,
    fun h => not_isIrreducibleRep_scalar _ h.irreducible⟩
  · simp [show Coalgebra.counit (R := ℂ) (Enveloping.h (typeA 1) i) = 0
      from UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι ℂ _ _]
  · simp [(generators_primitive (typeA 1) i _ (Or.inl rfl)).2.1]


end Lie

end QuantumGroup.CartanDatum.SimpleHighestWeightSanity

namespace QuantumGroup.SimpleHighestWeightSanity

open CartanDatum

/-- A dominant weight is `x₀ + l x₁` with `x₀` restricted and `x₁` dominant in exactly one
way. -/
theorem existsUnique_decomposition {I : Type*} (C : CartanDatum I) {l : ℕ} (hl : 0 < l)
    (x : I → ℤ) (hx : C.IsDominant x) :
    ∃! p : (I → ℤ) × (I → ℤ),
      C.IsRestrictedWeight l p.1 ∧ C.IsDominant p.2 ∧ x = p.1 + (l : ℤ) • p.2 := by
  refine ⟨(fun i => x i % l, fun i => x i / l), ⟨fun i => ⟨Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega)⟩, fun i => Int.ediv_nonneg (hx i) (by omega), ?_⟩, ?_⟩
  · funext i
    exact (Int.emod_add_mul_ediv _ _).symm
  · rintro ⟨a, b⟩ ⟨ha, -, h⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h' : x i = a i + (l : ℤ) * b i := congrFun h i
      change a i = x i % (l : ℤ)
      rw [h', Int.add_mul_emod_self_left, Int.emod_eq_of_lt (ha i).1 (ha i).2]
    · have h' : x i = a i + (l : ℤ) * b i := congrFun h i
      change b i = x i / (l : ℤ)
      rw [h', Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (ha i).1 (ha i).2,
        zero_add]

/-- The trivial module of `𝔰𝔩₂`'s quantum group has no other highest weight: not `1` at
`q = 2`. -/
theorem not_isSimpleTypeOneModule_trivial_one :
    ∀ ρ : (typeA 1).lusztigQuantumGroup ℂ (Units.mk0 2 two_ne_zero) →ₐ[ℂ] Module.End ℂ ℂ,
      (∀ a v, ρ a v = Coalgebra.counit (R := ℂ) a * v) →
        ¬(typeA 1).IsSimpleTypeOneModule (Units.mk0 2 two_ne_zero) ρ fun _ => 1 := by
  rintro ρ hρ ⟨-, -, -, v, hv, hw, -⟩
  have h := (hρ _ v).symm.trans (hw 0).1
  erw [RestrictedUq.counit_K] at h
  have hd : (typeA 1).d 0 = 1 := rfl
  rw [one_mul, hd, pow_one, zpow_one, Units.val_mk0, smul_eq_mul] at h
  exact hv (by linear_combination -h)

/-- The trivial module of `𝔰𝔩₂` does not have highest weight `1`. -/
theorem not_isSimpleLieModule_trivial_one :
    ∀ π : (typeA 1).Enveloping →ₐ[ℂ] Module.End ℂ ℂ,
      (∀ a v, π a v = Coalgebra.counit (R := ℂ) a * v) →
        ¬(typeA 1).IsSimpleLieModule π fun _ => 1 := by
  rintro π hπ ⟨-, -, v, hv, hh, -⟩
  have h := hh 0
  rw [hπ, Enveloping.h_eq, Enveloping.counit_ι, zero_mul, Int.cast_one, one_smul] at h
  exact hv h.symm

/-- The standard module of `𝔰𝔩₂` is simple of highest weight `1`. -/
theorem isSimpleLieModule_standard :
    ∀ π : (typeA 1).Enveloping →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ),
      (∀ v, π (Enveloping.h (typeA 1) 0) v = !![(1 : ℂ), 0; 0, -1].mulVec v) →
      (∀ v, π (Enveloping.e (typeA 1) 0) v = !![(0 : ℂ), 1; 0, 0].mulVec v) →
      (∀ v, π (Enveloping.f (typeA 1) 0) v = !![(0 : ℂ), 0; 1, 0].mulVec v) →
        (typeA 1).IsSimpleLieModule π fun _ => 1 := by
  intro π hh he hf
  refine ⟨inferInstance, Hopf.isIrreducibleRep_plane π _ _ he hf, Pi.single 0 1, ?_,
    fun i => ?_, fun i => ?_⟩
  · intro h
    simpa using congrFun h 0
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hh]
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [he]
    funext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The Weyl module of highest weight `1` of quantum `𝔰𝔩₂` at `2` is simple of highest
weight `1`. -/
theorem isSimpleTypeOneModule_weyl_one :
    (typeA 1).IsSimpleTypeOneModule (Units.mk0 2 two_ne_zero)
      ((Matrix.toLinAlgEquiv' : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
        (RestrictedUq.weylRep ℂ (Units.mk0 2 two_ne_zero) 1))
      (fun _ => 1) := by
  set ζ : ℂˣ := Units.mk0 2 two_ne_zero
  set ρ : (typeA 1).lusztigQuantumGroup ℂ ζ →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
      (RestrictedUq.weylRep ℂ ζ 1)
  have hd : (typeA 1).d 0 = 1 := rfl
  have happ : ∀ u v, ρ u v = (RestrictedUq.weylRep ℂ ζ 1 u).mulVec v := fun _ _ => rfl
  have hE : ∀ v, ρ (lusztigQuantumGroup.E (typeA 1) ℂ ζ 0 1) v =
      !![(0 : ℂ), 1; 0, 0].mulVec v := fun v =>
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.mulVec v) (RestrictedUq.weylRep_one_E ζ)
  have hF : ∀ v, ρ (lusztigQuantumGroup.F (typeA 1) ℂ ζ 0 1) v =
      !![(0 : ℂ), 0; 1, 0].mulVec v := fun v =>
    congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.mulVec v) (RestrictedUq.weylRep_one_F ζ)
  have hwt := RestrictedUq.single_mem_weightSpace_weylRep_one ζ
  refine ⟨inferInstance, Hopf.isIrreducibleRep_plane ρ _ _ hE hF, ?_, Pi.single 0 1, ?_, ?_,
    fun i n hn => ?_⟩
  · refine eq_top_iff.2 fun v _ => ?_
    rw [show v = v 0 • (Pi.single 0 1 : Fin 2 → ℂ) + v 1 • Pi.single 1 1 by
      funext i
      fin_cases i <;> simp]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (hwt 0)))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (hwt 1)))
  · intro h
    simpa using congrFun h 0
  · have h := hwt 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h
    exact h
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine (happ _ _).trans ?_
    rw [show RestrictedUq.weylRep ℂ ζ 1 (lusztigQuantumGroup.E (typeA 1) ℂ ζ 0 n) =
      Sl2Weyl.EDiv ζ 1 n from RestrictedUq.weylRep_E ℂ ζ 1 n, Matrix.mulVec_single_one]
    funext j
    rw [Matrix.col_apply, Sl2Weyl.EDiv_apply, if_neg (by simp; omega)]
    rfl

/-- At a primitive root of unity of odd order `l` the Frobenius pullback of the natural module of
`𝔰𝔩₂`, on which `E` is zero, is simple of highest weight `l`. -/
theorem exists_isSimpleTypeOneModule_frobenius {l : ℕ} (hl : Odd l) (hl1 : 1 < l) (q : ℂˣ)
    (hq : IsPrimitiveRoot (q : ℂ) l) :
    ∃ (m : ℕ) (φ : (typeA 1).lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ (Fin m → ℂ)),
      φ (lusztigQuantumGroup.E (typeA 1) ℂ q 0 1) = 0 ∧
        (typeA 1).IsSimpleTypeOneModule q φ fun _ => (l : ℤ) := by
  obtain ⟨m, φ, w, _, hirr, hφ, htype, hw0, hw, hE, -, -⟩ :=
    RestrictedUq.exists_killsSmall_natural hl hl1 hq
  exact ⟨m, φ, hφ.map_E_one 0, inferInstance, hirr, htype, w, hw0, hw,
    fun i n hn => hE i n hn.ne'⟩

/-- Its lower vector, of weight `-l`, is not a highest one: no module that kills `E` and `F` has
highest weight `-l`. -/
theorem not_isSimpleTypeOneModule_frobenius {l : ℕ} {q : ℂˣ} {m : ℕ}
    {φ : RestrictedUq (RootDatum.rootLattice (typeA 1)) ℂ q →ₐ[ℂ] Module.End ℂ (Fin m → ℂ)}
    (hφ : RestrictedUq.KillsSmall φ l) :
    ¬(typeA 1).IsSimpleTypeOneModule q φ fun _ => -(l : ℤ) := by
  rintro ⟨-, -, -, v, hv0, hv, hE⟩
  have h := (hv 0).2 l
  have := hφ.nonneg_of_eigen hv0 (hE 0 l (by have := hφ.one_lt; omega)) (a := -1) (by
    refine h.trans ?_
    rw [show -(l : ℤ) = (l : ℤ) * -1 by ring,
      qBinomialInt_mul_order_self (hφ.primitive 0) hφ.one_lt hφ.odd])
  omega

/-- A simple module of `𝔰𝔩₂` has a non-negative highest weight. -/
theorem nonneg_of_isSimpleLieModule {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : (typeA 1).Enveloping →ₐ[ℂ] Module.End ℂ V) (x : Fin 1 → ℤ)
    (h : (typeA 1).IsSimpleLieModule π x) : 0 ≤ x 0 := by
  obtain ⟨hfin, -, v, hv, hh, he⟩ := h
  exact Enveloping.nonneg_of_highest π hv (hh 0) (he 0)

/-- A simple type 1 module of quantum `𝔰𝔩₂`, at any parameter, has a non-negative highest
weight. -/
theorem nonneg_of_isSimpleTypeOneModule {V : Type} [AddCommGroup V] [Module ℂ V] (q : ℂˣ)
    (ρ : (typeA 1).lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V) (x : Fin 1 → ℤ)
    (h : (typeA 1).IsSimpleTypeOneModule q ρ x) : 0 ≤ x 0 := by
  obtain ⟨hfin, -, -, v, hv, hw, hE⟩ := h
  exact RestrictedUq.nonneg_of_highest ρ hv hw fun r hr => hE 0 r (Nat.pos_of_ne_zero hr)

end QuantumGroup.SimpleHighestWeightSanity

end
