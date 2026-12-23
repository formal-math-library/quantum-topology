/-
Proof of the braid relations of Lusztig's quantum Weyl group operators.
-/
import Canon.QuantumGroup.QuantumWeylGroup.Statements
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.QuantumGroup.QuantumWeyl.QuantumWeylT
import Mathlib.Algebra.Group.Pi.Units

/-!
# Proof of the braid relations of the quantum Weyl group
-/

namespace QuantumGroup

namespace Uq

/-- Lusztig's operators `T_i = T''_{i,-1}` over `ℂ(q)` map the vectors of weight `μ` to vectors of
weight `s_i μ`, are invertible on every `V_λ`, and satisfy the braid relations, so that they give a
homomorphism from the braid group of the Weyl group to the units of the completion.

Route: the source cites Lusztig, Introduction to Quantum Groups, 39.4.3, which is
`QuantumGroup.Uq.quantumWeylT_alternating` (the inverses, 5.2.3 there, and the relations on every
`V_λ`); the weights are `QuantumGroup.Uq.quantumWeylT_mem_weightSpace`.  For the alternating words
`b` of two indices with `b α_l = α_m`, `T_b E_l = E_m` and `T_b F_l = F_m` in the algebra
(`QuantumGroup.Uq.braidWord_E_F_eq_of_map_X`).  Departures: on the modules the relations follow from
this by conjugation, `T_b` carrying `T_l` to `T_m`
(`QuantumGroup.Uq.prod_map_braidElt_alternating`), so that the quantum Verma identities, by which
Lusztig compares both products on an extremal vector, are not used; the scalar in `T_b E_l = c E_m`
is read off the extremal vectors of the fundamental module of `l` over `ℚ(q)` and moved to `ℂ(q)`
along `ℚ(q) → ℂ(q)`; and `T''_{i,-1}` is treated as `T''_{i,1}` at the parameter `q⁻¹`. -/
theorem quantumWeylT_braid_relations_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (q : (RatFunc ℂ)ˣ)
    (hq : (q : RatFunc ℂ) = RatFunc.X) (T : I → Completion (RatFunc ℂ) q C)
    (hT : ∀ (i : I) (x : {x : I → ℤ // C.IsDominant x}), T i x =
      quantumWeylT q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) i) :
    (∀ (i : I) (x : {x : I → ℤ // C.IsDominant x}) (μ : (I →₀ ℤ) →+ ℤ),
      ∀ v ∈ weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) μ,
        T i x v ∈ weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x))
            (μ.comp (C.rootLatticeReflection i))) ∧
    (∀ (i : I) (x : {x : I → ℤ // C.IsDominant x}), IsUnit (T i x)) ∧
    (∀ i j, i ≠ j → C.coxeterMatrix.BraidRelationHolds T i j) ∧
    ∃ f : C.coxeterMatrix.BraidGroup →* (Completion (RatFunc ℂ) q C)ˣ,
      ∀ i, (f (C.coxeterMatrix.braidGenerator i) : Completion (RatFunc ℂ) q C) = T i := by
  have htr : Transcendental ℚ (q : RatFunc ℂ) := by
    rw [hq, transcendental_iff]
    intro p hp
    refine (Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).mp
      (transcendental_iff.mp RatFunc.transcendental_X _ ?_)
    rw [Polynomial.aeval_def] at hp ⊢
    rw [Polynomial.eval₂_map, ← hp]
    congr 1
    exact RingHom.ext_rat _ _
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X htr
  have hq' := pow_ne_one_of_map_X hσ
  have hfin := fun x : {x : I → ℤ // C.IsDominant x} =>
    finiteDimensional_simpleModule (k := RatFunc ℂ) (q := q) hC hq' x.2
  have hsup := fun x : {x : I → ℤ // C.IsDominant x} =>
    iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_simpleModule (k := RatFunc ℂ) (q := q)
      (C := C) x.1)
  have halt := fun x => @quantumWeylT_alternating _ _ _ _ _
    (SimpleModule q (RootDatum.rootLattice C) (C.weight (x : {x : I → ℤ // C.IsDominant x}).1))
    _ _ _ _ (hfin x) _ _ _ hC htr (hsup x)
  have hunit : ∀ i, IsUnit (T i) := fun i => by
    rw [Pi.isUnit_iff]
    intro x
    rw [hT]
    exact (halt x).1 i
  -- the relations, for both orders of the two indices
  have hrel : ∀ i j, i ≠ j → C.coxeterMatrix.BraidRelationHolds T i j := by
    intro i j hij
    have hm : C.coxeterMatrix i j = _ := Matrix.of_apply _ i j
    rw [if_neg hij] at hm
    rw [CoxeterMatrix.BraidRelationHolds, hm]
    funext x
    obtain ⟨h0, h1, h2, h3⟩ := (halt x).2 i j hij
    rcases CartanDatum.IsFiniteType.cartan_mul_cartan_cases C hC hij with h | h | h | h
    · rw [if_pos h]
      simpa [CoxeterMatrix.alternatingWordFrom, hT, mul_assoc] using h0 h
    · rw [if_neg (by omega), if_pos h]
      simpa [CoxeterMatrix.alternatingWordFrom, hT, mul_assoc] using h1 h
    · rw [if_neg (by omega), if_neg (by omega), if_pos h]
      simpa [CoxeterMatrix.alternatingWordFrom, hT, mul_assoc] using h2 h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]
      simpa [CoxeterMatrix.alternatingWordFrom, hT, mul_assoc] using h3 h
  refine ⟨fun i x μ v hv => ?_, fun i x => ?_, hrel, ?_⟩
  · have := hfin x
    rw [hT]
    exact quantumWeylT_mem_weightSpace hC hq' (hsup x) i hv
  · rw [hT]
    exact (halt x).1 i
  have hwell : ∀ r ∈ C.coxeterMatrix.braidRelationsSet,
      FreeGroup.lift (fun i => (hunit i).unit) r = 1 := by
    rintro r ⟨⟨i, j⟩, rfl⟩
    rw [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
      mul_inv_eq_one, map_list_prod, map_list_prod, List.map_map, List.map_map]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
    by_cases hij : i = j
    · subst hij
      rfl
    refine Units.ext ?_
    rw [← Units.coeHom_apply, ← Units.coeHom_apply, map_list_prod, map_list_prod, List.map_map,
      List.map_map]
    simp only [Function.comp_def, Units.coeHom_apply, IsUnit.unit_spec]
    have h := hrel i j hij
    rw [CoxeterMatrix.BraidRelationHolds] at h
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, C.coxeterMatrix.symmetric j i]
    have hm : C.coxeterMatrix i j = _ := Matrix.of_apply _ i j
    rw [if_neg hij] at hm
    rw [hm] at h ⊢
    split_ifs at h ⊢ <;>
      simp only [CoxeterSystem.alternatingWord, CoxeterMatrix.alternatingWordFrom,
        List.concat_eq_append, List.nil_append, List.cons_append, List.map_cons,
        List.map_nil] at h ⊢ <;>
      first | exact h | exact h.symm
  refine ⟨PresentedGroup.toGroup hwell, fun i => ?_⟩
  exact (congrArg Units.val (PresentedGroup.toGroup.of hwell)).trans (hunit i).unit_spec

end Uq

end QuantumGroup
