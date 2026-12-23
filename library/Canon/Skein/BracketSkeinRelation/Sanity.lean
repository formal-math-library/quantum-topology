/-
Tests and examples for the Kauffman bracket skein relation of a skein triple.
-/
import Canon.Skein.BracketSkeinRelation
import Canon.Skein.SkeinRelated.Sanity
import Canon.Skein.SkeinRelation.Sanity

/-!
# Tests for `Skein.IsBracketSkeinRelation`

* Skein triples.  The expression `L - A L₀ - A⁻¹ L∞` of every skein triple is a Kauffman bracket
  skein relation; the relations are the expressions `c - A c₀ - A⁻¹ ci` of Kauffman skein
  related classes (`Skein.LinkClass.IsSkeinRelated`).
* The skein module.  A Kauffman bracket skein relation is one of the two kinds of skein
  relations (`Skein.IsSkeinRelation`), it lies in the submodule of skein relations and its class
  in the Kauffman bracket skein module is zero.
* Coefficients.  The sum of the coefficients is `1 - A - A⁻¹`, and the coefficient of the empty
  link is zero.  For the Hopf link of `ℝ³` and the two framed knots smoothing its crossing, three
  different classes, the coefficients are `1`, `-A` and `-A⁻¹`.
* What is not a Kauffman bracket skein relation.  The zero element, in a Hausdorff manifold over
  a ring which is not zero; anything at all outside dimension three; at a primitive twelfth root
  of unity, the expression `L - A⁻¹ L₀ - A L∞` of a skein triple of `ℝ³`, with `A` and `A⁻¹`
  exchanged.
* The orientation.  The Kauffman bracket skein relations at `A` for the reversed orientation are
  those at `A⁻¹` for the orientation.
-/

namespace Skein.BracketSkeinRelationSanity

open scoped Manifold ContDiff
open Skein.ModuleSanity Skein.SkeinRelatedSanity Skein.SkeinRelationSanity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section General

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The expression `L - A L₀ - A⁻¹ L∞` of a skein triple is a Kauffman bracket skein
relation. -/
theorem isBracketSkeinRelation_of_isSkeinTriple {L L0 Li : FramedLink I M}
    (h : IsSkeinTriple o L L0 Li) :
    IsBracketSkeinRelation o R A
      (Finsupp.single (classOf L) 1 - (A : R) • Finsupp.single (classOf L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (classOf Li) 1) :=
  ⟨L, L0, Li, h, rfl⟩

/-- The Kauffman bracket skein relations are the expressions `c - A c₀ - A⁻¹ ci` of ordered
triples of Kauffman skein related classes of framed links. -/
theorem isBracketSkeinRelation_iff_isSkeinRelated (x : LinkClass I M →₀ R) :
    IsBracketSkeinRelation o R A x ↔
      ∃ c c0 ci : LinkClass I M, LinkClass.IsSkeinRelated o c c0 ci ∧
        x = Finsupp.single c 1 - (A : R) • Finsupp.single c0 1 -
          ((A⁻¹ : Rˣ) : R) • Finsupp.single ci 1 := by
  constructor
  · rintro ⟨L, L0, Li, h, rfl⟩
    exact ⟨_, _, _, isSkeinRelated_of_isSkeinTriple o h, rfl⟩
  · rintro ⟨c, c0, ci, hrel, rfl⟩
    obtain ⟨L, L0, Li, h, rfl, rfl, rfl⟩ :=
      (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 hrel
    exact ⟨L, L0, Li, h, rfl⟩

/-- A Kauffman bracket skein relation is a skein relation of the first of the two kinds by
which the Kauffman bracket skein module is defined. -/
theorem isSkeinRelation_of_isBracketSkeinRelation {x : LinkClass I M →₀ R}
    (h : IsBracketSkeinRelation o R A x) : IsSkeinRelation o R A x :=
  Or.inl h

/-- A Kauffman bracket skein relation lies in the submodule of skein relations. -/
theorem mem_skeinSubmodule_of_isBracketSkeinRelation {x : LinkClass I M →₀ R}
    (h : IsBracketSkeinRelation o R A x) : x ∈ skeinSubmodule o R A :=
  mem_skeinSubmodule_of_isSkeinRelation o R A (Or.inl h)

/-- A Kauffman bracket skein relation has the class zero in the Kauffman bracket skein module,
the quotient of the free module by the submodule of skein relations. -/
theorem mkQ_eq_zero_of_isBracketSkeinRelation {x : LinkClass I M →₀ R}
    (h : IsBracketSkeinRelation o R A x) : (skeinSubmodule o R A).mkQ x = 0 :=
  mkQ_eq_zero_of_isSkeinRelation o R A (Or.inl h)

/-- The sum of the coefficients of a Kauffman bracket skein relation is `1 - A - A⁻¹`.  The sum
of the coefficients is the value of the linear form on the free module which is `1` on every
basis element. -/
theorem sum_coeff_of_isBracketSkeinRelation {x : LinkClass I M →₀ R}
    (h : IsBracketSkeinRelation o R A x) :
    Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R)) x =
      1 - (A : R) - ((A⁻¹ : Rˣ) : R) := by
  have e : ∀ (c : LinkClass I M) (r : R),
      Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R)) (Finsupp.single c r) = r :=
    fun c r => by rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have e1 : ∀ a b c : LinkClass I M,
      Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R))
        (Finsupp.single a 1 - (A : R) • Finsupp.single b 1 -
          ((A⁻¹ : Rˣ) : R) • Finsupp.single c 1) = 1 - (A : R) - ((A⁻¹ : Rˣ) : R) :=
    fun a b c => by
      rw [map_sub, map_sub, map_smul, map_smul, e, e, e, smul_eq_mul, smul_eq_mul, mul_one,
        mul_one]
  obtain ⟨L, L0, Li, -, rfl⟩ := h
  exact e1 _ _ _

/-- The empty link does not occur in a Kauffman bracket skein relation: its coefficient is
zero. -/
theorem apply_empty_of_isBracketSkeinRelation [T2Space M] {x : LinkClass I M →₀ R}
    (h : IsBracketSkeinRelation o R A x) : x (classOf ∅) = 0 := by
  classical
  obtain ⟨L, L0, Li, h, rfl⟩ := h
  have key : ∀ K : FramedLink I M, (K : Set M).Nonempty → classOf K ≠ classOf ∅ := by
    intro K hK e
    have := (FramedLink.IsotopicB.coe_eq_empty_iff (Quotient.exact e)).2 rfl
    rw [this] at hK
    exact Set.not_nonempty_empty hK
  have e1 : ∀ a b c : LinkClass I M, a ≠ classOf ∅ → b ≠ classOf ∅ → c ≠ classOf ∅ →
      (Finsupp.single a 1 - (A : R) • Finsupp.single b 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single c 1 : LinkClass I M →₀ R) (classOf ∅) = 0 :=
    fun a b c ha hb hc => by
      rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg ha, if_neg hb,
        if_neg hc, smul_zero, smul_zero, sub_zero, sub_zero]
  exact e1 _ _ _ (key L h.nonempty.1) (key L0 h.nonempty.2.1) (key Li h.nonempty.2.2)

/-- The zero element is not a Kauffman bracket skein relation, in a Hausdorff manifold and over
a ring which is not zero. -/
theorem not_isBracketSkeinRelation_zero [T2Space M] [Nontrivial R] :
    ¬IsBracketSkeinRelation o R A 0 :=
  fun h => not_isSkeinRelation_zero o R A (Or.inl h)

/-- Outside dimension three nothing is a Kauffman bracket skein relation. -/
theorem not_isBracketSkeinRelation_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (x : LinkClass I M →₀ R) : ¬IsBracketSkeinRelation o R A x :=
  fun hx => not_isSkeinRelation_of_finrank_ne o R A h x (Or.inl hx)

/-- Reversing the orientation of the manifold exchanges `A` and `A⁻¹`: the Kauffman bracket
skein relations at `A` for the reversed orientation are the Kauffman bracket skein relations at
`A⁻¹` for the orientation. -/
theorem isBracketSkeinRelation_neg (x : LinkClass I M →₀ R) :
    IsBracketSkeinRelation (-o) R A x ↔ IsBracketSkeinRelation o R A⁻¹ x := by
  have e : ∀ a b c : LinkClass I M,
      (Finsupp.single a 1 - (A : R) • Finsupp.single b 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single c 1 : LinkClass I M →₀ R) =
      Finsupp.single a 1 - ((A⁻¹ : Rˣ) : R) • Finsupp.single c 1 -
        ((A⁻¹⁻¹ : Rˣ) : R) • Finsupp.single b 1 :=
    fun a b c => by rw [inv_inv, sub_right_comm]
  constructor
  · rintro ⟨L, L0, Li, h, rfl⟩
    exact ⟨L, Li, L0, (isSkeinTriple_neg o).1 h, e _ _ _⟩
  · rintro ⟨L, Li, L0, h, rfl⟩
    exact ⟨L, L0, Li, (isSkeinTriple_neg o).2 h, (e _ _ _).symm⟩

end General

section Euclidean

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The Kauffman bracket skein relation of the Hopf link.  In `ℝ³` there are a framed link `L`
with two components and two framed knots `L0`, `Li`, a crossing of the Hopf link and its two
smoothings, whose three classes are different, such that `x = L - A L0 - A⁻¹ Li` is a Kauffman
bracket skein relation; its coefficients at the three classes are `1`, `-A` and `-A⁻¹`. -/
theorem exists_isBracketSkeinRelation_hopf_euclidean :
    ∃ (L L0 Li : Link3) (x : LinkClass (𝓡 3) E3 →₀ R),
      Nat.card (ConnectedComponents (L : Set E3)) = 2 ∧
      Nat.card (ConnectedComponents (L0 : Set E3)) = 1 ∧
      Nat.card (ConnectedComponents (Li : Set E3)) = 1 ∧
      classOf L0 ≠ classOf Li ∧
      IsBracketSkeinRelation (Manifold.Orientation.euclidean 3) R A x ∧
      x = Finsupp.single (classOf L) 1 - (A : R) • Finsupp.single (classOf L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (classOf Li) 1 ∧
      x (classOf L) = 1 ∧ x (classOf L0) = -(A : R) ∧ x (classOf Li) = -((A⁻¹ : Rˣ) : R) := by
  classical
  obtain ⟨L, L0, Li, h, hp, h0, hi⟩ := exists_isSkeinTriple_euclidean
  have hne : classOf L0 ≠ classOf Li :=
    ne_of_isSkeinRelated_euclidean (isSkeinRelated_of_isSkeinTriple _ h)
  have hp0 : classOf L ≠ classOf L0 := fun e => by
    have := (Quotient.exact e : L.IsotopicB L0).numComponents_eq
    change Nat.card (ConnectedComponents (L : Set E3)) =
      Nat.card (ConnectedComponents (L0 : Set E3)) at this
    omega
  have hpi : classOf L ≠ classOf Li := fun e => by
    have := (Quotient.exact e : L.IsotopicB Li).numComponents_eq
    change Nat.card (ConnectedComponents (L : Set E3)) =
      Nat.card (ConnectedComponents (Li : Set E3)) at this
    omega
  refine ⟨L, L0, Li, _, hp, h0, hi, hne, isBracketSkeinRelation_of_isSkeinTriple _ R A h, rfl,
    ?_, ?_, ?_⟩
  · simp [hp0.symm, hpi.symm]
  · simp [hp0, hne.symm]
  · simp [hpi, hne]

/-- The Kauffman bracket skein relation tells `A` from `A⁻¹`.  Let `A` be a primitive twelfth
root of unity of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  Then for every skein triple of `ℝ³`
the expression `L - A⁻¹ L₀ - A L∞`, with `A` and `A⁻¹` exchanged, is not a Kauffman bracket
skein relation. -/
theorem not_isBracketSkeinRelation_swapped_euclidean (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0)
    (h6 : (A : R) ^ 6 ≠ 1) {L L0 Li : Link3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) L L0 Li) :
    ¬IsBracketSkeinRelation (Manifold.Orientation.euclidean 3) R A
      (Finsupp.single (classOf L) 1 - ((A⁻¹ : Rˣ) : R) • Finsupp.single (classOf L0) 1 -
        (A : R) • Finsupp.single (classOf Li) 1) :=
  fun hx => not_isSkeinRelation_swapped_euclidean R A hA h6 h (Or.inl hx)

end Euclidean

end

end Skein.BracketSkeinRelationSanity
