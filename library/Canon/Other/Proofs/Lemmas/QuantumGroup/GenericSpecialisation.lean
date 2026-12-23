import Canon.Other.Proofs.Lemmas.QuantumGroup.NaturalSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule
import Canon.Other.Proofs.QuantumGroup.SpecialisationModule
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Specialisations at transcendental parameters

At a `ζ` that satisfies no polynomial over `ℚ` the evaluation `q ↦ ζ` extends to `ℚ(q)`, and the
map from the integral form to the specialisation extends to the whole quantum group over `ℚ(q)`.
So relations in `U_q(g)` act on every module of the specialisation, and weight vectors are told
apart by the `K i` alone.

## Main definitions

* `Canon.ratHom`: the map `ℚ(q) → k`, `q ↦ ζ`.
* `Canon.LusztigSpecialisation.genericHom`: the map `U_q(g) → U_ζ`.
* `Canon.LusztigSpecialisation.genericAction`: its action on a module.
-/

noncomputable section

open TensorProduct Polynomial

namespace Canon

section RatHom

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

/-- The evaluation `q ↦ ζ` of rational functions, at a transcendental `ζ`. -/
def ratHom (hζ : Function.Injective (evalLaurent ζ)) : RatFunc ℚ →+* k :=
  RatFunc.liftRingHom ((evalLaurent ζ).comp Polynomial.toLaurent)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (hζ.comp Polynomial.toLaurent_injective))

variable (hζ : Function.Injective (evalLaurent ζ))

@[simp] lemma ratHom_qVar : ratHom hζ (qVar : RatFunc ℚ) = ζ := by
  simp [ratHom, RatFunc.liftRingHom_X]

lemma ratHom_rationalLaurentHom (c : LaurentPolynomial ℚ) :
    ratHom hζ (rationalLaurentHom c) = evalLaurent ζ c := by
  obtain ⟨n, p, hp⟩ := c.exists_T_pow
  have e := congrArg (fun f => ratHom hζ (rationalLaurentHom f)) hp
  simp only [map_mul, rationalLaurentHom_toLaurent] at e
  rw [ratHom, RatFunc.liftRingHom_algebraMap, RingHom.comp_apply] at e
  rw [hp, map_mul, rationalLaurentHom_T, evalLaurent_T, ← ratHom] at e
  have hn : ratHom hζ ((qVar ^ (n : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((ζ ^ (n : ℤ) : kˣ) : k) := by
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, map_pow, ratHom_qVar]
  rw [hn] at e
  exact (mul_right_cancel₀ (Units.ne_zero _) e).symm

lemma map_qVar_zpow (n : ℤ) :
    ratHom hζ ((qVar ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = ((ζ ^ n : kˣ) : k) := by
  rw [← rationalLaurentHom_T, ratHom_rationalLaurentHom, evalLaurent_T]

lemma map_qFactorial_qVar (d n : ℕ) :
    ratHom hζ (qFactorial (qVar ^ d : (RatFunc ℚ)ˣ) n) = qFactorial (ζ ^ d) n := by
  rw [map_qFactorial, map_pow]
  congr 2
  exact Units.ext (ratHom_qVar hζ)

include hζ in
lemma zpow_injective_of_evalLaurent : Function.Injective fun n : ℤ => ζ ^ n := fun m n h => by
  have e := hζ (a₁ := LaurentPolynomial.T m) (a₂ := LaurentPolynomial.T n)
    (by simp only [evalLaurent_T]; exact congrArg Units.val h)
  exact (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℚ))).1 e

/-- Evaluation at a positive power of the variable is injective. -/
lemma evalLaurent_qVar_pow_injective {L : ℕ} (hL : 0 < L) :
    Function.Injective (evalLaurent (qVar ^ L)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have h0 : evalLaurent (qVar ^ L) p.toLaurent = 0 := by rw [hp, map_mul, hf, zero_mul]
  have e : (evalLaurent (qVar ^ L)).comp Polynomial.toLaurent =
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (expand ℚ L).toRingHom :=
    Polynomial.ringHom_ext' (RingHom.ext_rat _ _) (by
      simp [evalLaurent, RatFunc.algebraMap_X, Units.val_pow_eq_pow_val])
  rw [← RingHom.comp_apply, e, RingHom.comp_apply, FaithfulSMul.algebraMap_eq_zero_iff] at h0
  have hp0 : p = 0 := (expand_eq_zero hL).1 h0
  rw [hp0, map_zero] at hp
  exact ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero).1 hp.symm

end RatHom

namespace LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I}

/-- `ℚ(q)` as an algebra over `ℚ[q, q⁻¹]`, used for the base change of the integral form. -/
local instance laurentRatFuncAlgebra : Algebra (LaurentPolynomial ℚ) (RatFunc ℚ) :=
  rationalLaurentHom.toAlgebra

/-- The multiplication `ℚ(q) ⊗ U_A → U_q(g)`. -/
def formBaseChange (D : CartanDatum I) :
    RatFunc ℚ ⊗[LaurentPolynomial ℚ] lusztigForm D →ₐ[LaurentPolynomial ℚ] GenericQuantumGroup D :=
  Algebra.TensorProduct.lift
    { algebraMap (RatFunc ℚ) (GenericQuantumGroup D) with commutes' := fun _ => rfl }
    (lusztigForm D).val fun c u => Algebra.commutes c (u : GenericQuantumGroup D)

lemma formBaseChange_tmul (c : RatFunc ℚ) (u : lusztigForm D) :
    formBaseChange D (c ⊗ₜ u) = c • (u : GenericQuantumGroup D) :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (Algebra.smul_def c _).symm

/-- The integral form spans `U_q(g)` freely over `ℚ(q)`. -/
lemma formBaseChange_bijective : Function.Bijective (formBaseChange D) := by
  have hden : ∀ c : RatFunc ℚ, ∃ r p : LaurentPolynomial ℚ, r ≠ 0 ∧
      rationalLaurentHom r * c = rationalLaurentHom p := fun c => by
    refine ⟨c.denom.toLaurent, c.num.toLaurent,
      (map_ne_zero_iff _ Polynomial.toLaurent_injective).2 c.denom_ne_zero, ?_⟩
    rw [rationalLaurentHom_toLaurent, rationalLaurentHom_toLaurent]
    have h := c.num_div_denom
    rw [div_eq_iff (RatFunc.algebraMap_ne_zero c.denom_ne_zero)] at h
    rw [mul_comm, ← h]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, hr, u, hu⟩ : ∃ r : LaurentPolynomial ℚ, r ≠ 0 ∧ ∃ u : lusztigForm D,
        r • z = (1 : RatFunc ℚ) ⊗ₜ u := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
      | tmul c u =>
        obtain ⟨r, p, hr, h⟩ := hden c
        refine ⟨r, hr, p • u, ?_⟩
        rw [smul_tmul', ← smul_tmul, Algebra.smul_def, Algebra.smul_def, mul_one]
        exact congrArg (· ⊗ₜ[LaurentPolynomial ℚ] u) h
      | add x y hx hy =>
        obtain ⟨r, hr, u, hu⟩ := hx
        obtain ⟨r', hr', u', hu'⟩ := hy
        refine ⟨r * r', mul_ne_zero hr hr', r' • u + r • u', ?_⟩
        rw [smul_add, tmul_add, tmul_smul, tmul_smul, ← hu, ← hu', smul_smul, smul_smul,
          mul_comm r']
    have h0 : (u : GenericQuantumGroup D) = 0 := by
      have e := congrArg (formBaseChange D) hu
      rwa [map_smul, hz, smul_zero, formBaseChange_tmul, one_smul, eq_comm] at e
    rw [show u = 0 from Subtype.ext h0, tmul_zero] at hu
    have hr0 : rationalLaurentHom r ≠ 0 := fun h =>
      hr (rationalLaurentHom_injective (by rw [h, map_zero]))
    rw [← algebraMap_smul (RatFunc ℚ) r z] at hu
    exact (smul_eq_zero.1 hu).resolve_left hr0
  · intro x
    have hx : x ∈ Algebra.adjoin (RatFunc ℚ)
        (Set.range (QuantumGroup.E (R := D.rootLattice) (q := qVar)) ∪
          Set.range QuantumGroup.F ∪ Set.range QuantumGroup.K) := by
      rw [QuantumGroup.adjoin_generators]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
      · exact ⟨1 ⊗ₜ lusztigForm.dividedE D i 1, by
          simp [formBaseChange_tmul, lusztigForm.dividedE, QuantumGroup.dividedE,
            qFactorial, qInt, qNat]⟩
      · exact ⟨1 ⊗ₜ lusztigForm.dividedF D i 1, by
          simp [formBaseChange_tmul, lusztigForm.dividedF, QuantumGroup.dividedF,
            qFactorial, qInt, qNat]⟩
      · exact ⟨1 ⊗ₜ lusztigForm.K D γ, by simp [formBaseChange_tmul, lusztigForm.K]⟩
    | algebraMap c => exact ⟨c ⊗ₜ 1, by simp [formBaseChange_tmul, Algebra.smul_def]⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', map_add _ _ _⟩
    | mul a b _ _ ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' * b', map_mul _ _ _⟩

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

variable (D) in
/-- The map `U_q(g) → U_ζ` that extends the map of the integral form. -/
def genericHom (hζ : Function.Injective (evalLaurent ζ)) : GenericQuantumGroup D →+*
    LusztigSpecialisation D ζ :=
  letI := (evalLaurent ζ).toAlgebra
  ((Algebra.TensorProduct.map
      { ratHom hζ with commutes' := ratHom_rationalLaurentHom hζ }
      (AlgHom.id (LaurentPolynomial ℚ) (lusztigForm D))).comp
    ((AlgEquiv.ofBijective (formBaseChange D) formBaseChange_bijective).symm.toAlgHom) :
    GenericQuantumGroup D →ₐ[LaurentPolynomial ℚ] k ⊗[LaurentPolynomial ℚ] lusztigForm D).toRingHom

variable (hζ : Function.Injective (evalLaurent ζ))

lemma genericHom_smul_coe (c : RatFunc ℚ) (u : lusztigForm D) :
    genericHom D hζ (c • (u : GenericQuantumGroup D)) = ratHom hζ c • ofForm D ζ u := by
  let := (evalLaurent ζ).toAlgebra
  rw [← formBaseChange_tmul]
  change Algebra.TensorProduct.map _ _
    ((AlgEquiv.ofBijective (formBaseChange D) formBaseChange_bijective).symm
      (AlgEquiv.ofBijective (formBaseChange D) formBaseChange_bijective (c ⊗ₜ u))) = _
  rw [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul]
  change ratHom hζ c ⊗ₜ[LaurentPolynomial ℚ] u =
    ratHom hζ c • ((1 : k) ⊗ₜ[LaurentPolynomial ℚ] u)
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- The extension agrees with the map of the integral form. -/
@[simp] lemma genericHom_coe (u : lusztigForm D) :
    genericHom D hζ (u : GenericQuantumGroup D) = ofForm D ζ u := by
  simpa using genericHom_smul_coe hζ 1 u

lemma genericHom_smul (c : RatFunc ℚ) (x : GenericQuantumGroup D) :
    genericHom D hζ (c • x) = ratHom hζ c • genericHom D hζ x := by
  have e : c • x = c • ((1 : lusztigForm D) : GenericQuantumGroup D) * x := by simp
  rw [e, map_mul, genericHom_smul_coe, map_one, smul_one_mul]

variable (V : Type*) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

variable (D) in
/-- The action of `U_q(g)` on a module of the specialisation. -/
def genericAction : GenericQuantumGroup D →+* Module.End k V :=
  (Algebra.lsmul k k V).toRingHom.comp (genericHom D hζ)

variable {V}

lemma genericAction_apply (x : GenericQuantumGroup D) (v : V) :
    genericAction D hζ V x v = genericHom D hζ x • v := rfl

lemma genericAction_smul (c : RatFunc ℚ) (x : GenericQuantumGroup D) :
    genericAction D hζ V (c • x) = ratHom hζ c • genericAction D hζ V x :=
  LinearMap.ext fun v => by
    rw [genericAction_apply, genericHom_smul, smul_assoc]; rfl

@[simp] lemma genericAction_coe (u : lusztigForm D) (v : V) :
    genericAction D hζ V (u : GenericQuantumGroup D) v = ofForm D ζ u • v := by
  rw [genericAction_apply, genericHom_coe]

lemma genericAction_E (i : I) (v : V) :
    genericAction D hζ V (QuantumGroup.E i) v = ofForm D ζ (lusztigForm.dividedE D i 1) • v := by
  rw [← genericAction_coe hζ]
  congr 2
  simp [lusztigForm.dividedE, QuantumGroup.dividedE, qFactorial, qInt, qNat]

lemma genericAction_F (i : I) (v : V) :
    genericAction D hζ V (QuantumGroup.F i) v = ofForm D ζ (lusztigForm.dividedF D i 1) • v := by
  rw [← genericAction_coe hζ]
  congr 2
  simp [lusztigForm.dividedF, QuantumGroup.dividedF, qFactorial, qInt, qNat]

lemma genericAction_K (γ : I →₀ ℤ) (v : V) :
    genericAction D hζ V (QuantumGroup.K γ) v = ofForm D ζ (lusztigForm.K D γ) • v := by
  rw [← genericAction_coe hζ]
  rfl

/-- On a weight vector `K γ` is `ζ` to the pairing of the weight with `γ`. -/
lemma genericAction_K_apply {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) (γ : I →₀ ℤ) :
    genericAction D hζ V (QuantumGroup.K γ) v = ((ζ ^ D.weightPairing μ γ : kˣ) : k) • v := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [← QuantumGroup.K_mul_K, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul,
      map_add, zpow_add, Units.val_mul, mul_comm]
  | single i n =>
    have h1 : genericAction D hζ V (QuantumGroup.K (Finsupp.single i 1)) v =
        ((ζ ^ ((D.d i : ℤ) * μ i) : kˣ) : k) • v := by
      rw [genericAction_K, (mem_weightSpace.1 hv).1 i, zpow_mul, zpow_natCast]
    have hneg : genericAction D hζ V (QuantumGroup.K (-Finsupp.single i 1)) v =
        ((ζ ^ (-((D.d i : ℤ) * μ i)) : kˣ) : k) • v := by
      have e : genericAction D hζ V (QuantumGroup.K (-Finsupp.single i 1))
          (genericAction D hζ V (QuantumGroup.K (Finsupp.single i 1)) v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, QuantumGroup.K_neg_mul_K, map_one,
          Module.End.one_apply]
      rw [h1, map_smul] at e
      conv_rhs => rw [← e]
      rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    rw [D.weightPairing_single]
    induction n using Int.induction_on with
    | zero => simp
    | succ a ha =>
      rw [Finsupp.single_add, ← QuantumGroup.K_mul_K, map_mul, Module.End.mul_apply, h1, map_smul,
        ha, smul_smul, ← Units.val_mul, ← zpow_add]
      congr 3
      ring
    | pred a ha =>
      rw [sub_eq_add_neg, Finsupp.single_add, Finsupp.single_neg (a := i) (b := (1 : ℤ)),
        ← QuantumGroup.K_mul_K, map_mul,
        Module.End.mul_apply, hneg, map_smul, ha, smul_smul, ← Units.val_mul, ← zpow_add]
      congr 3
      ring

include hζ in
/-- In a basis of weight vectors only vectors of weight `μ` occur in one on which every `K i` is
`ζ_i ^ μ i`. -/
lemma eq_of_repr_ne_zero {ι : Type*} (b : Module.Basis ι k V) {wt : ι → I → ℤ}
    (hb : ∀ a, b a ∈ weightSpace D ζ V (wt a)) {μ : I → ℤ} {v : V}
    (hv : ∀ i, ofForm D ζ (lusztigForm.K D (Finsupp.single i 1)) • v =
      (((ζ ^ D.d i) ^ μ i : kˣ) : k) • v) {a : ι} (ha : b.repr v a ≠ 0) : wt a = μ := by
  funext i
  have hcoord : (b.coord a).comp
      (Algebra.lsmul k k V (ofForm D ζ (lusztigForm.K D (Finsupp.single i 1)))) =
        (((ζ ^ D.d i) ^ wt a i : kˣ) : k) • b.coord a := by
    refine b.ext fun c => ?_
    simp only [LinearMap.comp_apply, Algebra.lsmul_coe, (mem_weightSpace.1 (hb c)).1 i,
      map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
    rcases eq_or_ne c a with rfl | h
    · rfl
    · simp [h]
  have e := LinearMap.congr_fun hcoord v
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, hv i, map_smul, LinearMap.smul_apply,
    Module.Basis.coord_apply, smul_eq_mul] at e
  have h := (Units.ext (mul_right_cancel₀ ha e) : (ζ ^ D.d i) ^ μ i = (ζ ^ D.d i) ^ wt a i)
  rw [← zpow_natCast ζ (D.d i), ← zpow_mul, ← zpow_mul] at h
  exact (mul_left_cancel₀ (by exact_mod_cast (D.d_pos i).ne')
    (zpow_injective_of_evalLaurent hζ h)).symm

variable (D ζ V) in
/-- A finite-dimensional module of type one has a finite basis of weight vectors. -/
lemma exists_weightBasis [FiniteDimensional k V] (hV : IsTypeOne D ζ V) :
    ∃ (s : Set V) (_ : Fintype s) (b : Module.Basis s k V) (wt : s → I → ℤ),
      ∀ a, b a ∈ weightSpace D ζ V (wt a) := by
  classical
  have hspan : Submodule.span k (⋃ μ, (weightSpace D ζ V μ : Set V)) = ⊤ := by
    rw [← Submodule.iSup_eq_span]; exact hV
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent k (⋃ μ, (weightSpace D ζ V μ : Set V))
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, hspan])
  have : Finite s := hli.finite
  have : Fintype s := Fintype.ofFinite s
  choose wt hwt using fun a : s => Set.mem_iUnion.1 (hs a.2)
  exact ⟨s, this, b, wt, fun a => by rw [Module.Basis.mk_apply]; exact hwt a⟩

include hζ in
/-- In a module of type one the `K i` determine the weight spaces. -/
lemma mem_weightSpace_of_K_smul [FiniteDimensional k V] (hV : IsTypeOne D ζ V) {μ : I → ℤ}
    {v : V} (hv : ∀ i, ofForm D ζ (lusztigForm.K D (Finsupp.single i 1)) • v =
      (((ζ ^ D.d i) ^ μ i : kˣ) : k) • v) : v ∈ weightSpace D ζ V μ := by
  obtain ⟨ι, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  rw [← b.sum_repr v]
  refine Submodule.sum_mem _ fun a _ => ?_
  rcases eq_or_ne (b.repr v a) 0 with h | h
  · simp [h]
  · rw [← eq_of_repr_ne_zero hζ b hb hv h]
    exact Submodule.smul_mem _ _ (hb a)

/-- An element of degree `ν` shifts weights by `ν`. -/
lemma genericAction_mem_weightSpace [FiniteDimensional k V] (hV : IsTypeOne D ζ V)
    {x : GenericQuantumGroup D} {ν : I →₀ ℤ}
    (hx : ∀ i, QuantumGroup.K (Finsupp.single i 1) * x =
      ((qVar ^ ((D.d i : ℤ) * D.weightLattice.rootHom ν i) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (x * QuantumGroup.K (Finsupp.single i 1)))
    {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D ζ V μ) :
    genericAction D hζ V x v ∈ weightSpace D ζ V (μ + D.weightLattice.rootHom ν) := by
  refine mem_weightSpace_of_K_smul hζ hV fun i => ?_
  rw [← genericAction_K hζ, ← Module.End.mul_apply, ← map_mul, hx i, genericAction_smul,
    LinearMap.smul_apply, map_mul, Module.End.mul_apply, genericAction_K_apply hζ hv,
    map_smul, smul_smul, map_qVar_zpow, ← Units.val_mul, ← zpow_add, D.weightPairing_single,
    ← zpow_natCast ζ (D.d i), ← zpow_mul, Pi.add_apply]
  congr 3
  ring

end LusztigSpecialisation

end Canon

end
