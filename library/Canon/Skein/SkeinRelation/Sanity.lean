/-
Tests and examples for Kauffman bracket skein relations.
-/
import Canon.Skein.SkeinRelation
import Canon.Skein.Module.Sanity

/-!
# Tests for `Skein.IsSkeinRelation`

* The two kinds.  The skein expression of every skein triple and the expression of every union
  with a trivial framed knot are skein relations.
* The submodule.  The skein relations are the generators `Skein.skeinRelators` of the submodule
  of skein relations `Skein.skeinSubmodule`, which they span; so a linear map on the free module
  vanishes on the skein relations exactly when it vanishes on that submodule, and the skein
  relations have the class zero in the skein module.
* Examples in `ℝ³`.  The Hopf link, with two components, and the two framed knots obtained by
  smoothing its crossing give a skein relation of the first kind; the standard flat annulus `O`
  gives the skein relation `O + (A² + A⁻²) ∅` of the second kind.
* What is not a skein relation.  The zero element, in a Hausdorff manifold over a ring which is
  not zero, although it lies in the submodule; any element at all, outside dimension three; the
  generator of the empty link, for `A³ = -1`.
* The coefficients.  The sum of the coefficients of a skein relation is `1 - A - A⁻¹` or
  `1 + A² + A⁻²`.  At a primitive twelfth root of unity the expression `L₊ - A⁻¹ L₀ - A L∞` of a
  skein triple of `ℝ³`, with `A` and `A⁻¹` exchanged, is not a skein relation.  For the standard
  flat annulus `O` of `ℝ³` the element `O + c ∅` is a skein relation exactly for
  `c = A² + A⁻²`.
-/

namespace Skein.SkeinRelationSanity

open scoped Manifold ContDiff
open Skein.ModuleSanity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section General

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein expression `L₊ - A L₀ - A⁻¹ L∞` of a skein triple is a skein relation. -/
theorem isSkeinRelation_of_isSkeinTriple {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    IsSkeinRelation o R A
      (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Lp) 1 -
        (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L0) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) Li) 1) :=
  Or.inl ⟨Lp, L0, Li, h, rfl⟩

/-- For a framed link `L` and its union `L'` with a trivial framed knot, the expression
`L' + (A² + A⁻²) L` is a skein relation. -/
theorem isSkeinRelation_of_isTrivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    IsSkeinRelation o R A
      (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L') 1 +
        ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) L) 1) :=
  Or.inr ⟨L, L', h, rfl⟩

/-- The skein relations are the generators of the submodule of skein relations, the set
`Skein.skeinRelators` by which `Skein.skeinSubmodule` is defined. -/
theorem isSkeinRelation_iff_mem_skeinRelators (x : LinkClass I M →₀ R) :
    IsSkeinRelation o R A x ↔ x ∈ skeinRelators o R A := by
  unfold IsSkeinRelation skeinRelators
  simp only [pow_two, Set.mem_union, Set.mem_ofPred_eq]

/-- The skein relations span the submodule of skein relations, by which the Kauffman bracket
skein module is the quotient of the free module. -/
theorem span_isSkeinRelation :
    Submodule.span R {x : LinkClass I M →₀ R | IsSkeinRelation o R A x} = skeinSubmodule o R A := by
  have h : {x : LinkClass I M →₀ R | IsSkeinRelation o R A x} = skeinRelators o R A :=
    Set.ext fun x => isSkeinRelation_iff_mem_skeinRelators o R A x
  rw [h]
  rfl

/-- A skein relation lies in the submodule of skein relations. -/
theorem mem_skeinSubmodule_of_isSkeinRelation {x : LinkClass I M →₀ R}
    (h : IsSkeinRelation o R A x) : x ∈ skeinSubmodule o R A :=
  Submodule.subset_span ((isSkeinRelation_iff_mem_skeinRelators o R A x).mp h)

/-- A skein relation has the class zero in the Kauffman bracket skein module, the quotient of
the free module by the submodule of skein relations. -/
theorem mkQ_eq_zero_of_isSkeinRelation {x : LinkClass I M →₀ R} (h : IsSkeinRelation o R A x) :
    (skeinSubmodule o R A).mkQ x = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (mem_skeinSubmodule_of_isSkeinRelation o R A h)

/-- A linear map on the free module vanishes on every skein relation exactly when it vanishes on
the submodule of skein relations, that is, when it induces a linear map on the skein module. -/
theorem forall_isSkeinRelation_iff_le_ker {N : Type*} [AddCommGroup N] [Module R N]
    (f : (LinkClass I M →₀ R) →ₗ[R] N) :
    (∀ x, IsSkeinRelation o R A x → f x = 0) ↔ skeinSubmodule o R A ≤ LinearMap.ker f := by
  rw [← span_isSkeinRelation, Submodule.span_le]
  rfl

/-- The sum of the coefficients of a skein relation is `1 - A - A⁻¹`, for a relation of the
first kind, or `1 + A² + A⁻²`, for a relation of the second kind.  The sum of the coefficients
is the value of the linear form on the free module which is `1` on every basis element. -/
theorem sum_coeff_of_isSkeinRelation {x : LinkClass I M →₀ R} (h : IsSkeinRelation o R A x) :
    Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R)) x =
        1 - (A : R) - ((A⁻¹ : Rˣ) : R) ∨
      Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R)) x =
        1 + (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 := by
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
  have e2 : ∀ a b : LinkClass I M,
      Finsupp.linearCombination R (fun _ : LinkClass I M => (1 : R))
        (Finsupp.single b 1 + ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • Finsupp.single a 1) =
          1 + (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 :=
    fun a b => by rw [map_add, map_smul, e, e, smul_eq_mul, mul_one, add_assoc]
  rcases h with ⟨Lp, L0, Li, -, rfl⟩ | ⟨L, L', -, rfl⟩
  · exact Or.inl (e1 _ _ _)
  · exact Or.inr (e2 _ _)

/-- The zero element is not a skein relation, in a Hausdorff manifold and over a ring which is
not zero: the three links of a skein triple do not all lie in one isotopy class, and a union
with a trivial framed knot is not isotopic to the link it contains.  The zero element does lie
in the submodule spanned by the skein relations. -/
theorem not_isSkeinRelation_zero [T2Space M] [Nontrivial R] : ¬IsSkeinRelation o R A 0 := by
  classical
  have hA : (A : R) ≠ 0 := A.ne_zero
  have hA' : ((A⁻¹ : Rˣ) : R) ≠ 0 := (A⁻¹).ne_zero
  have key1 : ∀ a b c : LinkClass I M, ¬(b = a ∧ c = a) →
      (0 : LinkClass I M →₀ R) ≠ Finsupp.single a 1 - (A : R) • Finsupp.single b 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single c 1 := by
    intro a b c hnot hx
    have key : ∀ d : LinkClass I M, (0 : R) = Finsupp.single a (1 : R) d -
        (A : R) * Finsupp.single b (1 : R) d - ((A⁻¹ : Rˣ) : R) * Finsupp.single c (1 : R) d :=
      fun d => by
        have := DFunLike.congr_fun hx d
        rw [Finsupp.sub_apply, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
          Finsupp.zero_apply, smul_eq_mul, smul_eq_mul] at this
        exact this
    by_cases h0 : b = a
    · have hi : c ≠ a := fun hi => hnot ⟨h0, hi⟩
      have := key c
      rw [h0, Finsupp.single_apply, if_neg (Ne.symm hi), Finsupp.single_apply, if_pos rfl] at this
      exact hA' (by linear_combination this)
    · by_cases hi : c = a
      · have := key b
        rw [hi, Finsupp.single_apply, if_neg (Ne.symm h0), Finsupp.single_apply, if_pos rfl] at this
        exact hA (by linear_combination this)
      · have := key a
        rw [Finsupp.single_apply, if_pos rfl, Finsupp.single_apply, if_neg h0,
          Finsupp.single_apply, if_neg hi] at this
        exact zero_ne_one (by linear_combination this)
  have key2 : ∀ a a' : LinkClass I M, a ≠ a' →
      (0 : LinkClass I M →₀ R) ≠ Finsupp.single a' 1 +
        ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • Finsupp.single a 1 := by
    intro a a' hne hx
    have := DFunLike.congr_fun hx a'
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, if_pos rfl,
      Finsupp.single_apply, if_neg hne, Finsupp.zero_apply, smul_zero, add_zero] at this
    exact zero_ne_one this
  rintro (⟨Lp, L0, Li, h, hx⟩ | ⟨L, L', h, hx⟩)
  · exact key1 _ _ _
      (fun hh => not_isotopic_of_isSkeinTriple h ⟨Quotient.exact hh.1, Quotient.exact hh.2⟩) hx
  · refine key2 _ _ (fun hLL => ?_) hx
    have h1 := (Quotient.exact hLL : L.IsotopicB L').numComponents_eq
    have h2 := isTrivialUnion_card_connectedComponents h
    change L.numComponentsB = L'.numComponentsB at h1
    change L'.numComponentsB = L.numComponentsB + 1 at h2
    omega

/-- Outside dimension three nothing is a skein relation: there are no coordinate balls of the
standard three-dimensional kind, hence neither skein triples nor trivial framed knots. -/
theorem not_isSkeinRelation_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (x : LinkClass I M →₀ R) : ¬IsSkeinRelation o R A x := by
  rintro (⟨Lp, L0, Li, h', -⟩ | ⟨L, L', ⟨φ, hφ, -⟩, -⟩)
  · exact h (finrank_eq_three_of_isSkeinTriple h')
  · exact h (finrank_eq_three_of_isOrientedBall hφ)

/-- If `A³ = -1` and the ring is not zero, the generator of the empty link is not a skein
relation of a Hausdorff oriented manifold; it is not even a combination of skein relations. -/
theorem not_isSkeinRelation_single_empty [T2Space M] [Nontrivial R] (hA : (A : R) ^ 3 = -1) :
    ¬IsSkeinRelation o R A (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid I M) ∅) 1) :=
  fun h => single_empty_notMem_skeinSubmodule o R A hA
    (mem_skeinSubmodule_of_isSkeinRelation o R A h)

end General

section Euclidean

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A skein relation of the first kind in `ℝ³`: the Hopf link `L₊`, with two components, and the
two framed knots `L₀` and `L∞` obtained by smoothing one of its crossings give the skein
relation `L₊ - A L₀ - A⁻¹ L∞`. -/
theorem exists_isSkeinRelation_hopf_euclidean :
    ∃ Lp L0 Li : Link3,
      Nat.card (ConnectedComponents (Lp : Set E3)) = 2 ∧
      Nat.card (ConnectedComponents (L0 : Set E3)) = 1 ∧
      Nat.card (ConnectedComponents (Li : Set E3)) = 1 ∧
      IsSkeinRelation (Manifold.Orientation.euclidean 3) R A
        (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) Lp) 1 -
          (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) L0) 1 -
          ((A⁻¹ : Rˣ) : R) •
            Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) Li) 1) := by
  obtain ⟨Lp, L0, Li, h, hp, h0, hi⟩ := exists_isSkeinTriple_euclidean
  exact ⟨Lp, L0, Li, hp, h0, hi, isSkeinRelation_of_isSkeinTriple _ R A h⟩

/-- A skein relation of the second kind in `ℝ³`: the standard flat annulus is a framed link `O`,
the trivial framed knot, and `O + (A² + A⁻²) ∅` is a skein relation. -/
theorem exists_isSkeinRelation_annulus_euclidean :
    ∃ O : Link3, (O : Set E3) = standardAnnulus ∧
      IsSkeinRelation (Manifold.Orientation.euclidean 3) R A
        (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) O) 1 +
          ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
            Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) ∅) 1) := by
  obtain ⟨O, hO, h, -⟩ := exists_isTrivialUnion_euclidean R A
  exact ⟨O, hO, isSkeinRelation_of_isTrivialUnion _ R A h⟩

/-- The skein relation tells `A` from `A⁻¹`.  Let `A` be a primitive twelfth root of unity of
the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  Then for every skein triple of `ℝ³` the expression
`L₊ - A⁻¹ L₀ - A L∞`, with `A` and `A⁻¹` exchanged, is not a skein relation: its class in the
skein module is not zero. -/
theorem not_isSkeinRelation_swapped_euclidean (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0)
    (h6 : (A : R) ^ 6 ≠ 1) {Lp L0 Li : Link3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    ¬IsSkeinRelation (Manifold.Orientation.euclidean 3) R A
      (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) Lp) 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) L0) 1 -
        (A : R) • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) Li) 1) := by
  intro hrel
  have h0 : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Lp -
      ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 -
      (A : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (mem_skeinSubmodule_of_isSkeinRelation _ R A hrel)
  rw [sub_sub, sub_eq_zero] at h0
  exact (mk_ne_of_isSkeinTriple_euclidean R A hA h6 h).2 h0

/-- The coefficient of the relation of the second kind.  For a framed link `O` of `ℝ³` whose
underlying set is the standard flat annulus and a scalar `c`, the element `O + c ∅` is a skein
relation exactly when `c = A² + A⁻²`. -/
theorem isSkeinRelation_annulus_add_smul_iff {O : Link3} (hO : (O : Set E3) = standardAnnulus)
    (c : R) :
    IsSkeinRelation (Manifold.Orientation.euclidean 3) R A
        (Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) O) 1 +
          c • Finsupp.single (Quotient.mk (FramedLink.isotopySetoid (𝓡 3) E3) ∅) 1) ↔
      c = (A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2 := by
  constructor
  · intro h
    have hmem := mem_skeinSubmodule_of_isSkeinRelation _ R A h
    have e : ∀ u v : LinkClass (𝓡 3) E3 →₀ R, u + c • v = u - (-c) • v := fun u v => by
      rw [neg_smul, sub_neg_eq_add]
    have := (single_annulus_sub_smul_mem_skeinSubmodule_iff R A hO (-c)).mp
      ((congrArg (fun y => y ∈ skeinSubmodule (Manifold.Orientation.euclidean 3) R A)
        (e _ _)).mp hmem)
    rw [neg_inj] at this
    rw [this, pow_two, pow_two]
  · rintro rfl
    exact isSkeinRelation_of_isTrivialUnion _ R A
      ⟨id, isOrientedBall_id_euclidean, by simp, by simp [hO]⟩

end Euclidean

end

end Skein.SkeinRelationSanity
