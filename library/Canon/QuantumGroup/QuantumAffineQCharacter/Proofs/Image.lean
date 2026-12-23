import Canon.Lemmas.QuantumAffine.ScreeningConverse
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple
import Canon.QuantumGroup.QuantumAffineQCharacter.Statements

/-!
# The image of the q-character

The common kernel of the screening operators is spanned by the q-characters of the simple
modules of the dominant monomials.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

/-- A dominant monomial is a product of variables at each node. -/
theorem exists_sum_variablesAt {I : Type*} [Fintype I] {m : I × ℂˣ →₀ ℤ} (hm : IsDominant m) :
    ∃ μ : I → Multiset ℂˣ, ∑ i, variablesAt i (μ i) = m := by
  classical
  refine ⟨fun i => ∑ p ∈ m.support.filter (·.1 = i), Multiset.replicate (m p).toNat p.2, ?_⟩
  have hvar : ∀ (i : I) (s : Finset (I × ℂˣ)), (∀ p ∈ s, p.1 = i) →
      variablesAt i (∑ p ∈ s, Multiset.replicate (m p).toNat p.2) =
        ∑ p ∈ s, Finsupp.single p (m p) := by
    intro i s hs
    induction s using Finset.induction with
    | empty => simp [variablesAt]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, Finset.sum_insert hp,
        ← ih fun p' hp' => hs p' (Finset.mem_insert_of_mem hp')]
      simp only [variablesAt, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate,
        Multiset.sum_replicate, Finsupp.smul_single, nsmul_one, Int.toNat_of_nonneg (hm p)]
      rw [show (i, p.2) = p from Prod.ext (hs p (Finset.mem_insert_self p s)).symm rfl]
  rw [Finset.sum_congr rfl fun i _ => hvar i _ fun p hp => (Finset.mem_filter.1 hp).2]
  exact (Finset.sum_fiberwise m.support (·.1) fun p => Finsupp.single p (m p)).trans
    (Finsupp.sum_single m)

/-- The image of the q-character is the common kernel of the screening operators.

Route: as in Frenkel and Mukhin, q-characters lie in the kernels by restriction to each node
(`screeningOperator_qCharacter`): a module decomposes along the quantum affine `sl₂` of the node
(`LoopAction.exists_node_decomposition`), the characters of its simple modules come from products of
fundamental ones (`RankOne.exists_mult_of_isSimple`; they cite Frenkel and Reshetikhin), and these
lift to elements that the operator kills (`exists_lift_of_mem_rankOneSpan`). A common kernel element
is brought to zero by subtracting q-characters of simple modules
(`mem_of_screeningOperator_eq_zero`), because its highest monomials are dominant. Departures: the
last point is shown without their description of the kernel of one operator
(`exists_higher_monomial`), and the simple module with a given dominant monomial, for which they
cite Chari and Pressley, is built from lowering words modulo a radical
(`exists_simple_typeOne_of_points`). -/
theorem qCharacter_range_eq_ker_screeningOperator_proved {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (q : ℂˣ) (hfin : C.IsFiniteType) (_hsimple : C.IsIndecomposable)
    (_hcoprime : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) :
    ∃ φ : RepGroup C q →+ QCharacterRing I,
      (∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) ∧
      ∀ P : QCharacterRing I, (∃ x, φ x = P) ↔ ∀ i, screeningOperator C q i P = 0 := by
  refine range_eq_ker_of_exists_simple hfin hq fun m hm => ?_
  obtain ⟨μ, hμ⟩ := exists_sum_variablesAt hm
  let b : ∀ i, Fin (μ i).toList.length → ℂˣ := fun i j => (μ i).toList.get j
  obtain ⟨W, _, _, _, _, hf, hs, h1, v, hv⟩ := exists_simple_typeOne_of_points.{0} hfin
    (fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, h⟩))
    (fun i j => (b i j : ℂ) * (qPow C q i : ℂ))
    fun i j => mul_ne_zero (b i j).ne_zero (qPow C q i).ne_zero
  refine ⟨@TypeOneModule.mk _ C q W _ _ _ _ hf h1, hs, v, hv.1, fun y => ?_, hv.2.2.1⟩
  rw [← hμ]
  refine cartan_eq_of_isHighestLWeightVector h1.1 (qPow_sub_inv_ne_zero hq) (fun i => ?_) hv y
  conv_rhs => rw [← Multiset.coe_toList (μ i), Multiset.map_coe, Multiset.prod_coe]
  rw [LoweringWord.pointPolynomial]
  simp only [mul_div_assoc, div_self (qPow C q i).ne_zero, mul_one]
  rw [← List.prod_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun k hk _ => by simp [b]

end QuantumGroup.QuantumAffine
