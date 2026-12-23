/-
Tests and examples for the framing relation.
-/
import Canon.Skein.UnknotFramingRelation
import Canon.Skein.BracketSkeinRelation.Sanity

/-!
# Tests for `Skein.IsFramingRelation`

* Without an orientation.  The sum of the coefficients of a framing relation is `1 + A² + A⁻²`;
  outside dimension three there are no framing relations.
* In an oriented manifold.  The unions with an unlinked unknot of framing zero are the unions
  with a trivial framed knot by which the Kauffman bracket skein module is defined
  (`isUnknotUnion_iff_isTrivialUnion`), whatever the orientation; such a union has one component
  more.  The skein relations of the module (`Skein.IsSkeinRelation`) are the Kauffman bracket
  skein relations of skein triples together with the framing relations
  (`isSkeinRelation_iff_isBracketSkeinRelation_or_isFramingRelation`).  A framing relation lies
  in the submodule of skein relations, so `[L ⊔ O] = -(A² + A⁻²) [L]` in the Kauffman bracket
  skein module.  The zero element is not a framing relation.
* Examples in `ℝ³`.  The standard flat annulus `O` gives the framing relation `O + (A² + A⁻²) ∅`
  of the empty link, with coefficient `1` at `O` and `A² + A⁻²` at `∅`; the element `O + c ∅` is
  a framing relation exactly for `c = A² + A⁻²`.  A trivial framed knot and its union with a
  second one give the framing relation of a link which is not empty.
-/

namespace Skein.UnknotFramingRelationSanity

open scoped Manifold ContDiff
open Skein.ModuleSanity Skein.SkeinRelatedSanity Skein.SkeinRelationSanity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Unoriented

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The sum of the coefficients of a framing relation is `1 + A² + A⁻²`.  The sum of the
coefficients is the value of the linear form on the free module which is `1` on every basis
element. -/
theorem sum_coeff_of_isFramingRelation {x : LinkClass I M →₀ R} (h : IsFramingRelation R A x) :
    Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R)) x =
      1 + (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 := by
  have e : ∀ (c : LinkClass I M) (r : R),
      Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R)) (Finsupp.single c r) = r :=
    fun c r => by rw [Finsupp.linearCombination_single, smul_eq_mul, mul_one]
  have e2 : ∀ a b : LinkClass I M,
      Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R))
        (Finsupp.single b 1 + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • Finsupp.single a 1) =
          1 + (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 :=
    fun a b => by rw [map_add, map_smul, e, e, smul_eq_mul, mul_one, add_assoc]
  obtain ⟨L, L', -, rfl⟩ := h
  exact e2 _ _

/-- Framing relations exist only in manifolds of dimension three: a coordinate ball is a map of
`ℝ³` with invertible differential. -/
theorem finrank_eq_three_of_isFramingRelation {x : LinkClass I M →₀ R}
    (h : IsFramingRelation R A x) : Module.finrank ℝ E = 3 := by
  obtain ⟨L, L', ⟨φ, -, hbij, -⟩, -⟩ := h
  have e := (LinearEquiv.ofBijective
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ 0).toLinearMap (hbij 0)).finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E at e
  rw [← e, finrank_euclideanSpace_fin]

end Unoriented

section Oriented

variable [IsManifold I ∞ M] (o : Manifold.Orientation I M)

/-- In an oriented manifold, the unions with an unlinked unknot of framing zero are the unions
with a trivial framed knot of the Kauffman bracket skein module, for which the coordinate ball
is asked to preserve the orientation: a ball which reverses it becomes one which preserves it
after a reflection, which maps the standard flat annulus onto itself. -/
theorem isUnknotUnion_iff_isTrivialUnion {L L' : FramedLink I M} :
    IsUnknotUnion L L' ↔ IsTrivialUnion o L L' := by
  constructor
  · rintro ⟨φ, hφ, hbij, hinj, hdisj, hL'⟩
    have hprop : ∀ o' : Manifold.Orientation I M,
        (Manifold.Orientation.euclidean 3).PreservesAt o' φ 0 →
          (Manifold.Orientation.euclidean 3).Preserves o' φ := fun o' h x =>
      h.of_isPreconnected isPreconnected_univ (fun y _ => (hφ y).of_le (by simp))
        (fun y _ => hbij y) (Set.mem_univ 0) (Set.mem_univ x)
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o (hbij 0)
      with h | h
    · exact ⟨φ, ⟨hφ, hprop o h, hinj⟩, hdisj, hL'⟩
    · exact IsTrivialUnion.of_neg ⟨φ, ⟨hφ, hprop (-o) h, hinj⟩, hdisj, hL'⟩
  · rintro ⟨φ, ⟨h1, h2, h3⟩, hdisj, hL'⟩
    refine ⟨φ, h1, fun x => ?_, h3, hdisj, hL'⟩
    obtain ⟨B, hB, -⟩ := h2 x
    have : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) = ⇑B := funext fun v => (hB v).symm
    rw [this]
    exact B.bijective

include o in
/-- In an oriented Hausdorff manifold, a union with an unlinked unknot has one component
more. -/
theorem card_connectedComponents_of_isUnknotUnion [T2Space M] {L L' : FramedLink I M}
    (h : IsUnknotUnion L L') :
    Nat.card (ConnectedComponents (L' : Set M)) =
      Nat.card (ConnectedComponents (L : Set M)) + 1 :=
  isTrivialUnion_card_connectedComponents ((isUnknotUnion_iff_isTrivialUnion o).1 h)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- For a framed link `L` and its union `L'` with a trivial framed knot, the expression
`L' + (A² + A⁻²) L` is a framing relation. -/
theorem isFramingRelation_of_isTrivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    IsFramingRelation R A
      (Finsupp.single (classOf L') 1 +
        ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • Finsupp.single (classOf L) 1) :=
  ⟨L, L', (isUnknotUnion_iff_isTrivialUnion o).2 h, rfl⟩

/-- The two kinds of skein relations.  In an oriented manifold, the skein relations by which
the Kauffman bracket skein module is defined are the Kauffman bracket skein relations of skein
triples together with the framing relations. -/
theorem isSkeinRelation_iff_isBracketSkeinRelation_or_isFramingRelation
    (x : LinkClass I M →₀ R) :
    IsSkeinRelation o R A x ↔ IsBracketSkeinRelation o R A x ∨ IsFramingRelation R A x := by
  constructor
  · rintro (h | ⟨L, L', h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨L, L', (isUnknotUnion_iff_isTrivialUnion o).2 h, rfl⟩
  · rintro (h | ⟨L, L', h, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨L, L', (isUnknotUnion_iff_isTrivialUnion o).1 h, rfl⟩

/-- A framing relation lies in the submodule of skein relations of an oriented manifold. -/
theorem mem_skeinSubmodule_of_isFramingRelation {x : LinkClass I M →₀ R}
    (h : IsFramingRelation R A x) : x ∈ skeinSubmodule o R A :=
  mem_skeinSubmodule_of_isSkeinRelation o R A
    ((isSkeinRelation_iff_isBracketSkeinRelation_or_isFramingRelation o R A x).2 (Or.inr h))

/-- The framing relation in the Kauffman bracket skein module of an oriented manifold: if `L'`
is the union of `L` with an unlinked unknot of framing zero, then `[L'] = -(A² + A⁻²) [L]`. -/
theorem mk_eq_of_isUnknotUnion {L L' : FramedLink I M} (h : IsUnknotUnion L L') :
    SkeinModule.mk o R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A L) :=
  mk_eq_of_isTrivialUnion o R A ((isUnknotUnion_iff_isTrivialUnion o).1 h)

include o in
/-- The zero element is not a framing relation, in an oriented Hausdorff manifold and over a
ring which is not zero. -/
theorem not_isFramingRelation_zero [T2Space M] [Nontrivial R] :
    ¬IsFramingRelation R A (0 : LinkClass I M →₀ R) :=
  fun h => not_isSkeinRelation_zero o R A
    ((isSkeinRelation_iff_isBracketSkeinRelation_or_isFramingRelation o R A 0).2 (Or.inr h))

end Oriented

section Euclidean

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The framing relation of the empty link in `ℝ³`: the standard flat annulus is a framed link
`O`, the unknot with framing zero, and `O + (A² + A⁻²) ∅` is a framing relation; its
coefficients at the class of `O` and at the class of the empty link, two different classes, are
`1` and `A² + A⁻²`. -/
theorem exists_isFramingRelation_annulus_euclidean :
    ∃ (O : Link3) (x : LinkClass (𝓡 3) E3 →₀ R), (O : Set E3) = standardAnnulus ∧
      IsFramingRelation R A x ∧
      x = Finsupp.single (classOf O) 1 +
        ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • Finsupp.single (classOf ∅) 1 ∧
      classOf O ≠ classOf ∅ ∧
      x (classOf O) = 1 ∧ x (classOf ∅) = (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 := by
  classical
  obtain ⟨O, hO, h, -⟩ := exists_isTrivialUnion_euclidean R A
  have hne : classOf O ≠ classOf (∅ : Link3) := by
    intro e
    have h0 := (FramedLink.IsotopicB.coe_eq_empty_iff (Quotient.exact e)).2 rfl
    have h1 : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ (O : Set E3) := by
      rw [hO]
      simp [standardAnnulus]
    rw [h0] at h1
    exact h1
  refine ⟨O, _, hO, isFramingRelation_of_isTrivialUnion _ R A h, rfl, hne, ?_, ?_⟩
  · simp [hne]
  · simp [hne.symm]

/-- The coefficient of the framing relation.  For a framed link `O` of `ℝ³` whose underlying set
is the standard flat annulus and a scalar `c`, the element `O + c ∅` is a framing relation
exactly when `c = A² + A⁻²`. -/
theorem isFramingRelation_annulus_add_smul_iff {O : Link3} (hO : (O : Set E3) = standardAnnulus)
    (c : R) :
    IsFramingRelation R A
        (Finsupp.single (classOf O) 1 + c • Finsupp.single (classOf ∅) 1) ↔
      c = (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 := by
  rw [← isSkeinRelation_annulus_add_smul_iff R A hO c]
  constructor
  · intro h
    exact (isSkeinRelation_iff_isBracketSkeinRelation_or_isFramingRelation _ R A _).2 (Or.inr h)
  · intro h
    rw [isSkeinRelation_annulus_add_smul_iff R A hO c] at h
    rw [h]
    exact isFramingRelation_of_isTrivialUnion _ R A
      ⟨id, isOrientedBall_id_euclidean, by simp, by simp [hO]⟩

/-- The framing relation of a link which is not empty.  In `ℝ³` there are a trivial framed knot
`O'` and a union `O₂` of `O'` with a second trivial framed knot, with one and with two
components, such that `O₂ + (A² + A⁻²) O'` is a framing relation. -/
theorem exists_isFramingRelation_knot_euclidean :
    ∃ O' O₂ : Link3,
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O' ∧
      Nat.card (ConnectedComponents (O' : Set E3)) = 1 ∧
      Nat.card (ConnectedComponents (O₂ : Set E3)) = 2 ∧
      IsFramingRelation R A
        (Finsupp.single (classOf O₂) 1 +
          ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • Finsupp.single (classOf O') 1) := by
  obtain ⟨K, K0, Ki, O, O', O₂, -, -, -, -, -, hO', hO₂, -, -⟩ := exists_isSkeinTriple_knot
  have h1 := isTrivialUnion_card_connectedComponents hO'
  have h2 := isTrivialUnion_card_connectedComponents hO₂
  have h0 : Nat.card (ConnectedComponents ((∅ : Link3) : Set E3)) = 0 :=
    FramedLink.numComponents_empty
  exact ⟨O', O₂, hO', by omega, by omega, isFramingRelation_of_isTrivialUnion _ R A hO₂⟩

end Euclidean

end

end Skein.UnknotFramingRelationSanity
