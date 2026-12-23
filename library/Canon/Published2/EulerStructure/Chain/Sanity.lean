/-
Tests for Euler chains and the Euler structures that they represent.
-/
import Canon.Published2.EulerStructure.Chain
import Canon.AlgebraicTopology.CombinatorialEulerStructure
import Canon.Lemmas.EulerStructure.CircleArc

/-!
# Tests for Euler chains and Euler structures

For a finite CW complex `X`:

* two Euler chains represent the same Euler structure exactly when they are related, and every Euler
  structure is represented by an Euler chain;
* the Euler structure `[ξ]` is the one of the library, also under the name
  `Topology.CombinatorialEulerStructure`;
* the Euler chain `ξ + z` has the points of `ξ`; the class of the cycle `z` sends `[ξ]` to
  `[ξ + z]`, and `[ξ + z] = [ξ]` exactly when `z` is null-homologous;
* the quotient of `[ξ]` by `[η]` is the quotient of the Euler chains `ξ` and `η`; it is trivial
  exactly when the two Euler structures are equal, it is multiplicative, and the quotient of `h e`
  by `e` is `h`.

On the circle with one vertex and one edge, the segments of the line from a point `s` of the open
interval `(0, 1)` to an integer `m` give Euler chains:

* the Euler chains of `(s, m)` and `(t, n)` define the same Euler structure exactly when `m = n`;
* the quotient of their Euler structures has winding number `m - n`;
* adding a loop of winding number `k` to the Euler chain of `(s, m)` gives the Euler structure of
  `(s, m + k)`.
-/

namespace Published2.EulerStructure.ChainSanity

universe u

open Topology Topology.CWComplex AlgebraicTopology

section General

variable {X : Type u} [TopologicalSpace X] [cw : CWComplex (Set.univ : Set X)]
  [fin : CWComplex.Finite (Set.univ : Set X)]

/-- Two Euler chains represent the same Euler structure exactly when they are related. -/
theorem ofChain_eq_ofChain_iff (ξ η : EulerChain X) :
    ofChain ξ = ofChain η ↔ chainSetoid X ξ η :=
  EulerStructure.mk_eq_mk_iff ξ η

/-- Every Euler structure is represented by an Euler chain. -/
theorem surjective_ofChain : Function.Surjective (ofChain : EulerChain X → EulerStructure X) :=
  EulerStructure.exists_mk_eq

/-- The Euler structure represented by an Euler chain is the one of the library. -/
theorem ofChain_eq_mk (ξ : EulerChain X) : ofChain ξ = EulerStructure.mk ξ :=
  rfl

/-- The set of Euler structures has a second name in the library, and the Euler structures of an
Euler chain agree under the two names. -/
theorem exists_equiv_combinatorialEulerStructure :
    ∃ e : EulerStructure X ≃ CombinatorialEulerStructure X,
      ∀ ξ, e (ofChain ξ) = CombinatorialEulerStructure.mk ξ :=
  ⟨Equiv.refl _, fun _ => rfl⟩

/-- The sum of an Euler chain and a cycle is the one of the library. -/
theorem addCycle_eq (ξ : EulerChain X) (z : (singularChainComplexB ℤ X).cycles 1) :
    addCycle ξ z = ξ.addCycle z :=
  rfl

/-- The Euler chain `ξ + z` has the points of `ξ`. -/
theorem point_addCycle (ξ : EulerChain X) (z : (singularChainComplexB ℤ X).cycles 1) :
    (addCycle ξ z).point = ξ.point :=
  rfl

/-- The chain of `ξ + z` is the sum of the chain of `ξ` and of the cycle `z`. -/
theorem chain_addCycle (ξ : EulerChain X) (z : (singularChainComplexB ℤ X).cycles 1) :
    (addCycle ξ z).chain = ξ.chain + ((singularChainComplexB ℤ X).iCycles 1).hom z :=
  rfl

/-- The homology class of a cycle `z` sends the Euler structure `[ξ]` to `[ξ + z]`. -/
theorem homologyπ_vadd_ofChain (ξ : EulerChain X) (z : (singularChainComplexB ℤ X).cycles 1)
    {h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (hz : ((singularChainComplexB ℤ X).homologyπ 1).hom z = h) :
    h +ᵥ ofChain ξ = ofChain (addCycle ξ z) :=
  EulerStructure.vadd_mk ξ z hz

/-- Adding a cycle `z` to an Euler chain keeps its Euler structure exactly when `z` is
null-homologous. -/
theorem ofChain_addCycle_eq_iff (ξ : EulerChain X) (z : (singularChainComplexB ℤ X).cycles 1) :
    ofChain (addCycle ξ z) = ofChain ξ ↔ ((singularChainComplexB ℤ X).homologyπ 1).hom z = 0 := by
  rw [ofChain_eq_ofChain_iff]
  exact ⟨fun h => (ξ.isQuotient_addCycle z rfl).unique h, fun h => ξ.isQuotient_addCycle z h⟩

/-- The quotient `e / e'` sends `e'` to `e`. -/
theorem quotient_vadd (e e' : EulerStructure X) : quotient e e' +ᵥ e' = e :=
  (EulerStructure.existsUnique_vadd_eq e' e).choose_spec.1

/-- A class `h` is the quotient `e / e'` exactly when it sends `e'` to `e`. -/
theorem quotient_eq_iff (e e' : EulerStructure X)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    quotient e e' = h ↔ h +ᵥ e' = e :=
  ⟨fun hh => hh ▸ quotient_vadd e e', fun hh =>
    (EulerStructure.existsUnique_vadd_eq e' e).unique (quotient_vadd e e') hh⟩

/-- The quotient of the Euler structures of two Euler chains is the quotient of these chains. -/
theorem quotient_ofChain_eq_iff (ξ η : EulerChain X)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    quotient (ofChain ξ) (ofChain η) = h ↔ ξ.IsQuotient η h :=
  (quotient_eq_iff _ _ h).trans (EulerStructure.vadd_mk_eq_mk_iff ξ η h)

/-- The quotient of two Euler structures is trivial exactly when they are equal. -/
theorem quotient_eq_zero_iff (e e' : EulerStructure X) : quotient e e' = 0 ↔ e = e' := by
  rw [quotient_eq_iff, zero_vadd, eq_comm]

/-- The quotient is multiplicative: `e / e'' = (e / e') (e' / e'')`. -/
theorem quotient_add_quotient (e e' e'' : EulerStructure X) :
    quotient e e' + quotient e' e'' = quotient e e'' := by
  rw [eq_comm, quotient_eq_iff, add_vadd, quotient_vadd, quotient_vadd]

/-- The quotient of `h e` by `e` is `h`. -/
theorem quotient_vadd_self (e : EulerStructure X)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    quotient (h +ᵥ e) e = h := by
  rw [quotient_eq_iff]

end General

section Circle

open UnitAddCircle

attribute [local instance] UnitAddCircle.cwComplex UnitAddCircle.finite_cwComplex

/-- On the circle with one vertex and one edge, the Euler chains given by the segments of the line
from `s` to `m` and from `t` to `n` define the same Euler structure exactly when `m = n`. -/
theorem chainSetoid_arcEulerChain_iff {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (m n : ℤ) :
    chainSetoid UnitAddCircle (arcEulerChain s hs m) (arcEulerChain t ht n) ↔ m = n := by
  have hq := isQuotient_arcEulerChain hs ht m n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := hq.unique h
    rwa [LinearEquiv.map_eq_zero_iff, sub_eq_zero] at h0
  · rw [h, sub_self, map_zero] at hq
    rw [h]
    exact hq

/-- On the circle with one vertex and one edge, the quotient of the Euler structures given by the
segments of the line from `s` to `m` and from `t` to `n` has winding number `m - n`. -/
theorem homologyOneEquiv_quotient_arcEulerChain {s t : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (m n : ℤ) :
    homologyOneEquiv (quotient (ofChain (arcEulerChain s hs m)) (ofChain (arcEulerChain t ht n))) =
      m - n := by
  rw [(quotient_ofChain_eq_iff _ _ _).2 (isQuotient_arcEulerChain hs ht m n),
    LinearEquiv.apply_symm_apply]

/-- On the circle with one vertex and one edge, adding a loop of winding number `k` to the Euler
chain given by the segment of the line from `s` to `m` gives the Euler structure of the segment from
`s` to `m + k`. -/
theorem ofChain_addCycle_arcEulerChain {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (m k : ℤ)
    (z : (singularChainComplexB ℤ UnitAddCircle).cycles 1)
    (hz : homologyOneEquiv (((singularChainComplexB ℤ UnitAddCircle).homologyπ 1).hom z) = k) :
    ofChain (addCycle (arcEulerChain s hs m) z) = ofChain (arcEulerChain s hs (m + k)) := by
  have hq := isQuotient_arcEulerChain hs hs (m + k) m
  rw [add_sub_cancel_left] at hq
  exact (homologyπ_vadd_ofChain _ z ((LinearEquiv.eq_symm_apply _).2 hz)).symm.trans
    ((quotient_eq_iff _ _ _).1 ((quotient_ofChain_eq_iff _ _ _).2 hq))

end Circle

end Published2.EulerStructure.ChainSanity
