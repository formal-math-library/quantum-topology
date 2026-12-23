import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Product
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Curve.PeriodicLift
import Canon.Other.Proofs.Lemmas.Skein.StackComm
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Simple diagrams as exponents

A simple diagram is recorded by the number of its components in each isotopy class of curves.
These exponents form a lower set, they determine the class of the flat lift as a product over the
classes of curves, and they separate multicurves that differ in them.
-/

noncomputable section

open scoped Manifold ContDiff
open Finsupp (single toMultiset)

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The isotopy classes of simple closed curves. -/
abbrev SimpleClosedCurve.IsotopyClass (I : ModelWithCorners ℝ E H) (F : Type*) [TopologicalSpace F]
    [ChartedSpace H F] := Quot (SimpleClosedCurve.IsIsotopic (I := I) (F := F))

namespace SimpleDiagram

/-- The number of components of a diagram in each isotopy class of curves. -/
def exponent (D : SimpleDiagram I F) : SimpleClosedCurve.IsotopyClass I F →₀ ℕ :=
  ∑ i, single (Quot.mk _ (D.component i)) 1

lemma exponent_apply (D : SimpleDiagram I F) (q : SimpleClosedCurve.IsotopyClass I F) :
    D.exponent q = Nat.card {i // Quot.mk _ (D.component i) = q} := by
  classical
  rw [exponent, Finsupp.finsetSum_apply, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => Finsupp.single_apply

/-- Isotopic diagrams have the same exponent. -/
theorem IsIsotopic.exponent_eq [T2Space F] {D D' : SimpleDiagram I F} (h : D.IsIsotopic D') :
    D.exponent = D'.exponent := by
  ext q
  rw [exponent_apply, exponent_apply]
  exact h.card_components_eq (P := fun γ => (Quot.mk _ γ : SimpleClosedCurve.IsotopyClass I F) = q)
    fun γ δ hγ => by rw [Quot.sound hγ]

/-- The exponents of diagrams form a lower set. -/
theorem isLowerSet_range_exponent : IsLowerSet (Set.range (exponent (I := I) (F := F))) := by
  classical
  suffices h : ∀ (k : ℕ) (D : SimpleDiagram I F), D.numComponents = k →
      ∀ n ≤ D.exponent, n ∈ Set.range (exponent (I := I) (F := F)) by
    rintro _ n hn ⟨D, rfl⟩
    exact h _ D rfl n hn
  intro k
  induction k with
  | zero =>
    intro D hD n hn
    have : IsEmpty (Fin D.numComponents) := by rw [hD]; infer_instance
    refine ⟨D, (le_antisymm hn ?_).symm⟩
    simp [exponent]
  | succ k ih =>
    rintro ⟨m, c, hd, hb⟩ (rfl : m = k + 1) n hn
    by_cases hne : n = exponent ⟨k + 1, c, hd, hb⟩
    · exact ⟨_, hne.symm⟩
    obtain ⟨q, hq⟩ := DFunLike.ne_iff.1 hne
    have hlt := lt_of_le_of_ne (hn q) hq
    rw [exponent_apply] at hlt
    obtain ⟨⟨i, hi⟩⟩ : Nonempty {i // Quot.mk _ (c i) = q} :=
      (Nat.card_pos_iff.1 (Nat.zero_lt_of_lt hlt)).1
    let D' : SimpleDiagram I F := ⟨k, c ∘ i.succAbove,
      hd.comp_of_injective Fin.succAbove_right_injective, fun j => hb _⟩
    have hD' : exponent ⟨k + 1, c, hd, hb⟩ = single q 1 + D'.exponent := by
      rw [exponent, Fin.sum_univ_succAbove _ i, ← hi]
      rfl
    refine ih D' rfl n fun q' => ?_
    have := hn q'
    rw [hD', Finsupp.add_apply] at this
    by_cases hqq : q = q'
    · subst hqq
      rw [← exponent_apply, hD', Finsupp.add_apply, Finsupp.single_eq_same] at hlt
      omega
    · rwa [Finsupp.single_eq_of_ne (Ne.symm hqq), zero_add] at this

/-- The components of a diagram, sorted by isotopy class. -/
lemma toMultiset_exponent (D : SimpleDiagram I F) :
    toMultiset D.exponent =
      Finset.univ.val.map fun i => (Quot.mk _ (D.component i) : SimpleClosedCurve.IsotopyClass I F) := by
  rw [exponent, map_sum]
  simp only [Finsupp.toMultiset_single, one_nsmul]
  rw [Finset.sum_eq_multiset_sum]
  refine Eq.trans ?_ (Multiset.sum_map_singleton _)
  rw [Multiset.map_map]
  rfl

end SimpleDiagram

namespace SkeinAlgebra

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] (o : ManifoldOrientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein of an isotopy class of curves. -/
def classSkein : SimpleClosedCurve.IsotopyClass I F → SkeinAlgebra o R A :=
  Quot.lift (fun γ => SkeinAlgebra.mk o R A γ.flatLift) fun _ _ h =>
    mk_eq_of_isIsotopic o R A h.flatLift

/-- The monomial in the skeins of isotopy classes of curves with a given exponent. -/
def monomial (n : SimpleClosedCurve.IsotopyClass I F →₀ ℕ) : SkeinAlgebra o R A :=
  ((toMultiset n).toList.map (classSkein o R A)).prod

lemma monomial_zero : monomial o R A 0 = 1 := by simp [monomial]

lemma monomial_single (γ : SimpleClosedCurve I F) :
    monomial o R A (single (Quot.mk _ γ) 1) = SkeinAlgebra.mk o R A γ.flatLift := by
  simp [monomial, classSkein]

omit [T2Space F] in
/-- The skeins of the components of a diagram commute. -/
lemma commute_mk_component (D : SimpleDiagram I F) (i j : Fin D.numComponents) :
    Commute (SkeinAlgebra.mk o R A (D.component i).flatLift)
      (SkeinAlgebra.mk o R A (D.component j).flatLift) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  show _ * _ = _ * _
  rw [SkeinAlgebra.mk_mul_mk, SkeinAlgebra.mk_mul_mk]
  refine mk_eq_of_isIsotopic o R A (FramedLink.stack_comm_of_disjoint _ _ ?_)
  rw [Set.disjoint_left]
  rintro x ⟨-, ⟨p, hp, rfl⟩, rfl⟩ ⟨-, ⟨p', hp', rfl⟩, hpp'⟩
  obtain ⟨_, t, rfl⟩ := Set.mem_iUnion.1 hp
  obtain ⟨_, t', rfl⟩ := Set.mem_iUnion.1 hp'
  exact Set.disjoint_left.1 (D.disjoint hij) ⟨t, rfl⟩ ⟨t', hpp'⟩

lemma perm_classSkein (D : SimpleDiagram I F) :
    ((toMultiset D.exponent).toList.map (classSkein o R A)).Perm
      (List.ofFn fun i => SkeinAlgebra.mk o R A (D.component i).flatLift) := by
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, Multiset.coe_toList,
    SimpleDiagram.toMultiset_exponent, Multiset.map_map, Fin.univ_val_map]
  rfl

lemma pairwise_commute_classSkein {n : SimpleClosedCurve.IsotopyClass I F →₀ ℕ}
    (hn : n ∈ Set.range SimpleDiagram.exponent) :
    ((toMultiset n).toList.map (classSkein o R A)).Pairwise Commute := by
  obtain ⟨D, rfl⟩ := hn
  rw [(perm_classSkein o R A D).pairwise_iff fun h => Commute.symm h, List.pairwise_ofFn]
  exact fun i j _ => commute_mk_component o R A D i j

/-- The monomial of the exponent of a diagram is the class of its flat lift. -/
theorem monomial_exponent (D : SimpleDiagram I F) :
    monomial o R A D.exponent = SkeinAlgebra.mk o R A D.flatLift := by
  rw [D.mk_flatLift_eq_prod o R A]
  exact (perm_classSkein o R A D).prod_eq' (pairwise_commute_classSkein o R A ⟨D, rfl⟩)

/-- Monomials multiply on the exponents of diagrams. -/
theorem monomial_add {n n' : SimpleClosedCurve.IsotopyClass I F →₀ ℕ}
    (h : n + n' ∈ Set.range SimpleDiagram.exponent) :
    monomial o R A (n + n') = monomial o R A n * monomial o R A n' := by
  rw [monomial, monomial, monomial, ← List.prod_append, ← List.map_append]
  refine List.Perm.prod_eq' ((List.Perm.map _ ?_)) (pairwise_commute_classSkein o R A h)
  rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList,
    Multiset.coe_toList, map_add]

/-- Monomials of distinct exponents of diagrams are independent when distinct multicurves have
independent flat lifts. -/
theorem linearIndepOn_monomial
    (hind : LinearIndependent R fun q : Multicurve I F =>
      SkeinAlgebra.mk o R A (Quot.out q).flatLift) :
    LinearIndepOn R (monomial o R A) (Set.range SimpleDiagram.exponent) := by
  have key : ∀ n : Set.range (SimpleDiagram.exponent (I := I) (F := F)),
      (Quot.out (Multicurve.mk n.2.choose)).exponent = n.1 := fun n => by
    refine Eq.trans (SimpleDiagram.IsIsotopic.exponent_eq ?_) n.2.choose_spec
    exact SimpleDiagram.isIsotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact (Quot.out_eq _))
  have hinj : Function.Injective fun n : Set.range (SimpleDiagram.exponent (I := I) (F := F)) =>
      Multicurve.mk n.2.choose := fun n n' h => by
    refine Subtype.ext ?_
    rw [← key n, ← key n']
    exact congrArg (fun q => (Quot.out q).exponent) h
  show LinearIndependent R fun n : Set.range SimpleDiagram.exponent => monomial o R A n.1
  convert hind.comp _ hinj using 1
  funext n
  show monomial o R A n.1 = SkeinAlgebra.mk o R A _
  rw [← key n, monomial_exponent]

/-- Monomials of exponents of diagrams span when flat lifts of diagrams do. -/
theorem span_monomial
    (hspan : Submodule.span R (Set.range fun D : SimpleDiagram I F =>
      SkeinAlgebra.mk o R A D.flatLift) = ⊤) :
    Submodule.span R (monomial o R A '' Set.range SimpleDiagram.exponent) = ⊤ := by
  rw [← hspan, ← Set.range_comp]
  exact congrArg (fun f => Submodule.span R (Set.range f)) (funext (monomial_exponent o R A))

end SkeinAlgebra

end Canon

end
