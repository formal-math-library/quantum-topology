/-
Tests and examples for Kauffman skein related classes of framed links.
-/
import Canon.Skein.SkeinRelated
import Canon.Skein.Module.Sanity

/-!
# Tests for `Skein.LinkClass.IsSkeinRelated`

* Framed links.  Classes are skein related exactly when they are the classes of a skein triple
  `Skein.IsSkeinTriple` (`isSkeinRelated_iff_exists_isSkeinTriple`), and the classes of three
  framed links are skein related exactly when some framed links isotopic to them form a skein
  triple (`isSkeinRelated_classOf_iff`): this is the relation between framed links taken up to
  isotopy.
* The skein module.  For skein related classes `c`, `c₀`, `ci` the skein expression
  `c - A c₀ - A⁻¹ ci` lies in the submodule of skein relations, so `[c] = A [c₀] + A⁻¹ [ci]` in
  the Kauffman bracket skein module, for every commutative ring and every unit `A`.
* Numbers of components.  In a Hausdorff manifold they are `(k, k - 1, k - 1)`, `(k, k + 1, k)`
  or `(k, k, k + 1)`; so no class is skein related to itself twice.
* What is not skein related.  The class of the empty link is in no skein related triple; outside
  dimension three there are none.
* The orientation.  Reversing the orientation of the manifold exchanges the two smoothings.
* Examples in `ℝ³`.  The Hopf link, with two components, and the two framed knots which smooth
  its crossing.  A framed knot crossing itself once, whose two smoothings are only isotopic to
  the standard pictures: it is skein related to the class of two unlinked trivial framed knots
  and to that of one trivial framed knot `O`, in this order, and then its class in the skein
  module is `-A³ [O]`.
* The order.  In `ℝ³` the two smoothings of skein related classes are different classes, and
  they cannot be exchanged: if `c`, `c₀`, `ci` are skein related then `c`, `ci`, `c₀` are not,
  and `c`, `c₀`, `ci` are not skein related for the reversed orientation.  At a primitive
  twelfth root of unity the skein module tells them apart: `[L] ≠ A⁻¹ [L0] + A [Li]`.
-/

namespace Skein.SkeinRelatedSanity

open scoped Manifold ContDiff
open Skein.ModuleSanity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The isotopy class of a framed link. -/
abbrev classOf (L : FramedLink I M) : LinkClass I M :=
  Quotient.mk (FramedLink.isotopySetoid I M) L

section General

variable (o : Manifold.Orientation I M)

/-- The relation in terms of skein triples.  The classes `c`, `c₀`, `ci` are skein related
exactly when they are the classes of three framed links which form a skein triple
`Skein.IsSkeinTriple`, the relation between framed links from which the Kauffman bracket skein
module is built. -/
theorem isSkeinRelated_iff_exists_isSkeinTriple (c c0 ci : LinkClass I M) :
    LinkClass.IsSkeinRelated o c c0 ci ↔
      ∃ L L0 Li : FramedLink I M, IsSkeinTriple o L L0 Li ∧
        classOf L = c ∧ classOf L0 = c0 ∧ classOf Li = ci := by
  constructor
  · rintro ⟨L, L0, Li, φ, e, e0, ei, h⟩
    exact ⟨L, L0, Li, ⟨φ, h⟩, e, e0, ei⟩
  · rintro ⟨L, L0, Li, ⟨φ, h⟩, e, e0, ei⟩
    exact ⟨L, L0, Li, φ, e, e0, ei, h⟩

/-- The isotopy classes of the three framed links of a skein triple are skein related. -/
theorem isSkeinRelated_of_isSkeinTriple {L L0 Li : FramedLink I M}
    (h : IsSkeinTriple o L L0 Li) :
    LinkClass.IsSkeinRelated o (classOf L) (classOf L0) (classOf Li) :=
  (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).2 ⟨L, L0, Li, h, rfl, rfl, rfl⟩

/-- The relation between framed links taken up to isotopy.  The classes of the framed links `L`,
`L0`, `Li` are skein related exactly when some framed links isotopic to `L`, to `L0` and to `Li`
form a skein triple. -/
theorem isSkeinRelated_classOf_iff (L L0 Li : FramedLink I M) :
    LinkClass.IsSkeinRelated o (classOf L) (classOf L0) (classOf Li) ↔
      ∃ L' L0' Li' : FramedLink I M, L'.IsotopicB L ∧ L0'.IsotopicB L0 ∧ Li'.IsotopicB Li ∧
        IsSkeinTriple o L' L0' Li' := by
  rw [isSkeinRelated_iff_exists_isSkeinTriple]
  constructor
  · rintro ⟨L', L0', Li', h, e, e0, ei⟩
    exact ⟨L', L0', Li', Quotient.exact e, Quotient.exact e0, Quotient.exact ei, h⟩
  · rintro ⟨L', L0', Li', e, e0, ei, h⟩
    exact ⟨L', L0', Li', h, Quotient.sound e, Quotient.sound e0, Quotient.sound ei⟩

/-- Skein related classes are classes of framed links: every class in a skein related triple
has a representative, and the three representatives can be taken to form a skein triple. -/
theorem exists_isSkeinTriple_of_isSkeinRelated {c c0 ci : LinkClass I M}
    (h : LinkClass.IsSkeinRelated o c c0 ci) :
    ∃ L L0 Li : FramedLink I M, c = classOf L ∧ c0 = classOf L0 ∧ ci = classOf Li ∧
      IsSkeinTriple o L L0 Li := by
  obtain ⟨L, L0, Li, h, e, e0, ei⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
  exact ⟨L, L0, Li, e.symm, e0.symm, ei.symm, h⟩

/-- The skein expression `c - A c₀ - A⁻¹ ci` of skein related classes lies in the submodule of
skein relations of the free module on the isotopy classes, for every commutative ring and every
unit `A`. -/
theorem single_sub_mem_skeinSubmodule (R : Type*) [CommRing R] (A : Rˣ) {c c0 ci : LinkClass I M}
    (h : LinkClass.IsSkeinRelated o c c0 ci) :
    Finsupp.single c 1 - (A : R) • Finsupp.single c0 1 -
        ((A⁻¹ : Rˣ) : R) • Finsupp.single ci 1 ∈ skeinSubmodule o R A := by
  obtain ⟨L, L0, Li, ht, rfl, rfl, rfl⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
  exact skeinTriple_mem_skeinSubmodule o R A ht

/-- The skein relation in the Kauffman bracket skein module: if the classes of the framed links
`L`, `L0`, `Li` are skein related, then `[L] = A [L0] + A⁻¹ [Li]`. -/
theorem mk_eq_of_isSkeinRelated (R : Type*) [CommRing R] (A : Rˣ) {L L0 Li : FramedLink I M}
    (h : LinkClass.IsSkeinRelated o (classOf L) (classOf L0) (classOf Li)) :
    SkeinModule.mk o R A L =
      (A : R) • SkeinModule.mk o R A L0 + ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A Li := by
  obtain ⟨L', L0', Li', h, e, e0, ei⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
  rw [← mk_eq_mk_of_isotopic o R A (Quotient.exact e),
    ← mk_eq_mk_of_isotopic o R A (Quotient.exact e0),
    ← mk_eq_mk_of_isotopic o R A (Quotient.exact ei)]
  exact mk_eq_of_isSkeinTriple o R A h

/-- The numbers of components of skein related classes.  In a Hausdorff manifold, if the class
of `L` is skein related to the classes of `L0` and `Li` and `L` has `k` components, then either
`L0` and `Li` both have `k - 1`, or `L0` has `k + 1` and `Li` has `k`, or `L0` has `k` and `Li`
has `k + 1`. -/
theorem isSkeinRelated_card_connectedComponents [T2Space M] {L L0 Li : FramedLink I M}
    (h : LinkClass.IsSkeinRelated o (classOf L) (classOf L0) (classOf Li)) :
    (Nat.card (ConnectedComponents (L0 : Set M)) + 1 =
          Nat.card (ConnectedComponents (L : Set M)) ∧
        Nat.card (ConnectedComponents (Li : Set M)) + 1 =
          Nat.card (ConnectedComponents (L : Set M))) ∨
      (Nat.card (ConnectedComponents (L0 : Set M)) =
          Nat.card (ConnectedComponents (L : Set M)) + 1 ∧
        Nat.card (ConnectedComponents (Li : Set M)) =
          Nat.card (ConnectedComponents (L : Set M))) ∨
      (Nat.card (ConnectedComponents (L0 : Set M)) =
          Nat.card (ConnectedComponents (L : Set M)) ∧
        Nat.card (ConnectedComponents (Li : Set M)) =
          Nat.card (ConnectedComponents (L : Set M)) + 1) := by
  obtain ⟨L', L0', Li', h, e, e0, ei⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
  have h1 := (Quotient.exact e : L'.IsotopicB L).numComponents_eq
  have h2 := (Quotient.exact e0 : L0'.IsotopicB L0).numComponents_eq
  have h3 := (Quotient.exact ei : Li'.IsotopicB Li).numComponents_eq
  have h4 := h.numComponents_cases
  change (L0.numComponentsB + 1 = L.numComponentsB ∧ Li.numComponentsB + 1 = L.numComponentsB) ∨
    (L0.numComponentsB = L.numComponentsB + 1 ∧ Li.numComponentsB = L.numComponentsB) ∨
    (L0.numComponentsB = L.numComponentsB ∧ Li.numComponentsB = L.numComponentsB + 1)
  omega

/-- In a Hausdorff manifold no class is skein related to itself and itself. -/
theorem not_isSkeinRelated_self [T2Space M] (c : LinkClass I M) :
    ¬LinkClass.IsSkeinRelated o c c c := by
  intro h
  obtain ⟨L, L0, Li, h, e, e0, ei⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
  have h0 := (Quotient.exact (e0.trans e.symm) : L0.IsotopicB L).numComponents_eq
  have hi := (Quotient.exact (ei.trans e.symm) : Li.IsotopicB L).numComponents_eq
  have h4 := h.numComponents_cases
  omega

/-- The class of the empty link is in no skein related triple, in any of the three places. -/
theorem not_isSkeinRelated_empty [T2Space M] (c c' : LinkClass I M) :
    ¬LinkClass.IsSkeinRelated o (classOf ∅) c c' ∧
      ¬LinkClass.IsSkeinRelated o c (classOf ∅) c' ∧
      ¬LinkClass.IsSkeinRelated o c c' (classOf ∅) := by
  have key : ∀ L : FramedLink I M, (L : Set M).Nonempty → classOf L ≠ classOf ∅ := by
    intro L hL e
    have := (FramedLink.IsotopicB.coe_eq_empty_iff (Quotient.exact e)).2 rfl
    rw [this] at hL
    exact Set.not_nonempty_empty hL
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨L, L0, Li, h, e, -, -⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
    exact key L h.nonempty.1 e
  · obtain ⟨L, L0, Li, h, -, e, -⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
    exact key L0 h.nonempty.2.1 e
  · obtain ⟨L, L0, Li, h, -, -, e⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
    exact key Li h.nonempty.2.2 e

/-- Skein related classes exist only in manifolds of dimension three. -/
theorem finrank_eq_three_of_isSkeinRelated {c c0 ci : LinkClass I M}
    (h : LinkClass.IsSkeinRelated o c c0 ci) : Module.finrank ℝ E = 3 := by
  obtain ⟨L, L0, Li, h, -⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
  exact finrank_eq_three_of_isSkeinTriple h

/-- Reversing the orientation of the manifold exchanges the two smoothings: `c`, `c₀`, `ci` are
skein related for the reversed orientation exactly when `c`, `ci`, `c₀` are skein related for
the orientation. -/
theorem isSkeinRelated_neg {c c0 ci : LinkClass I M} :
    LinkClass.IsSkeinRelated (-o) c c0 ci ↔ LinkClass.IsSkeinRelated o c ci c0 := by
  rw [isSkeinRelated_iff_exists_isSkeinTriple, isSkeinRelated_iff_exists_isSkeinTriple]
  constructor
  · rintro ⟨L, L0, Li, h, e, e0, ei⟩
    exact ⟨L, Li, L0, (isSkeinTriple_neg o).1 h, e, ei, e0⟩
  · rintro ⟨L, Li, L0, h, e, ei, e0⟩
    exact ⟨L, L0, Li, (isSkeinTriple_neg o).2 h, e, e0, ei⟩

/-- The framing relation from skein related classes.  Let `O` be a trivial framed knot and `O₂`
the union of a trivial framed knot with a second trivial framed knot.  If the class of the
framed link `K` is skein related to the classes of `O₂` and of `O`, in this order, then
`[K] = -A³ [O]` in the skein module. -/
theorem mk_eq_neg_pow_three_smul_of_isSkeinRelated [T2Space M] (R : Type*) [CommRing R] (A : Rˣ)
    {K O O' O₂ : FramedLink I M} (hO : IsTrivialUnion o ∅ O) (hO' : IsTrivialUnion o ∅ O')
    (hO₂ : IsTrivialUnion o O' O₂)
    (h : LinkClass.IsSkeinRelated o (classOf K) (classOf O₂) (classOf O)) :
    SkeinModule.mk o R A K = -((A : R) ^ 3 • SkeinModule.mk o R A O) := by
  obtain ⟨L, L0, Li, h, e, e0, ei⟩ := (isSkeinRelated_iff_exists_isSkeinTriple o _ _ _).1 h
  rw [← mk_eq_mk_of_isotopic o R A (Quotient.exact e)]
  exact mk_eq_neg_pow_three_smul o R A h hO hO' hO₂ (Quotient.exact e0) (Quotient.exact ei)

end General

section Euclidean

/-- Skein related classes in `ℝ³`: the class of a framed link with two components, the Hopf
link, is skein related to the classes of the two framed knots which smooth one of its
crossings. -/
theorem exists_isSkeinRelated_hopf_euclidean :
    ∃ L L0 Li : Link3,
      LinkClass.IsSkeinRelated (Manifold.Orientation.euclidean 3)
        (classOf L) (classOf L0) (classOf Li) ∧
      Nat.card (ConnectedComponents (L : Set E3)) = 2 ∧
      Nat.card (ConnectedComponents (L0 : Set E3)) = 1 ∧
      Nat.card (ConnectedComponents (Li : Set E3)) = 1 := by
  obtain ⟨L, L0, Li, h, hp, h0, hi⟩ := exists_isSkeinTriple_euclidean
  exact ⟨L, L0, Li, isSkeinRelated_of_isSkeinTriple _ h, hp, h0, hi⟩

/-- A knot crossing itself.  In `ℝ³` there are a framed knot `K`, a trivial framed knot `O` and
a union `O₂` of two trivial framed knots such that the class of `K` is skein related to the
class of `O₂` and the class of `O`, in this order.  The smoothings of the crossing of `K` are
only isotopic to `O₂` and to `O`. -/
theorem exists_isSkeinRelated_knot_euclidean :
    ∃ K O O' O₂ : Link3,
      Nat.card (ConnectedComponents (K : Set E3)) = 1 ∧
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O ∧
      IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ O' ∧
      IsTrivialUnion (Manifold.Orientation.euclidean 3) O' O₂ ∧
      LinkClass.IsSkeinRelated (Manifold.Orientation.euclidean 3)
        (classOf K) (classOf O₂) (classOf O) := by
  obtain ⟨K, K0, Ki, O, O', O₂, h, hK, -, -, hO, hO', hO₂, h0, hi⟩ := exists_isSkeinTriple_knot
  exact ⟨K, O, O', O₂, hK, hO, hO', hO₂, (isSkeinRelated_iff_exists_isSkeinTriple _ _ _ _).2
    ⟨K, K0, Ki, h, rfl, Quotient.sound h0, Quotient.sound hi⟩⟩

/-- The two smoothings are different.  If the classes `c`, `c₀`, `ci` of framed links of `ℝ³`
are skein related, then `c₀ ≠ ci`. -/
theorem ne_of_isSkeinRelated_euclidean {c c0 ci : LinkClass (𝓡 3) E3}
    (h : LinkClass.IsSkeinRelated (Manifold.Orientation.euclidean 3) c c0 ci) : c0 ≠ ci := by
  obtain ⟨L, L0, Li, ht, -, rfl, rfl⟩ := (isSkeinRelated_iff_exists_isSkeinTriple _ _ _ _).1 h
  intro e
  let A : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩
  exact (mk_ne_of_isSkeinTriple_euclidean (ZMod 13) A (by decide) (by decide) ht).1
    (mk_eq_mk_of_isotopic _ (ZMod 13) A (Quotient.exact e))

/-- The skein module tells the two smoothings of skein related classes apart.  Let `A` be a
primitive twelfth root of unity of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  If the classes of
the framed links `L`, `L0`, `Li` of `ℝ³` are skein related, then the skein relation with `A` and
`A⁻¹` exchanged fails: `[L] ≠ A⁻¹ [L0] + A [Li]`. -/
theorem mk_ne_of_isSkeinRelated_euclidean (R : Type*) [CommRing R] (A : Rˣ)
    (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0) (h6 : (A : R) ^ 6 ≠ 1) {L L0 Li : Link3}
    (h : LinkClass.IsSkeinRelated (Manifold.Orientation.euclidean 3)
      (classOf L) (classOf L0) (classOf Li)) :
    SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L ≠
      ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 +
        (A : R) • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li := by
  obtain ⟨L', L0', Li', h, e, e0, ei⟩ := (isSkeinRelated_iff_exists_isSkeinTriple _ _ _ _).1 h
  rw [← mk_eq_mk_of_isotopic _ R A (Quotient.exact e),
    ← mk_eq_mk_of_isotopic _ R A (Quotient.exact e0),
    ← mk_eq_mk_of_isotopic _ R A (Quotient.exact ei)]
  exact (mk_ne_of_isSkeinTriple_euclidean R A hA h6 h).2

/-- The order matters.  If the classes `c`, `c₀`, `ci` of framed links of `ℝ³` with its standard
orientation are skein related, then `c`, `ci`, `c₀`, with the two smoothings exchanged, are not
skein related, and `c`, `c₀`, `ci` are not skein related for the reversed orientation. -/
theorem not_isSkeinRelated_swap_euclidean {c c0 ci : LinkClass (𝓡 3) E3}
    (h : LinkClass.IsSkeinRelated (Manifold.Orientation.euclidean 3) c c0 ci) :
    ¬LinkClass.IsSkeinRelated (Manifold.Orientation.euclidean 3) c ci c0 ∧
      ¬LinkClass.IsSkeinRelated (-Manifold.Orientation.euclidean 3) c c0 ci := by
  have key : ¬LinkClass.IsSkeinRelated (Manifold.Orientation.euclidean 3) c ci c0 := by
    obtain ⟨L, L0, Li, ht, rfl, rfl, rfl⟩ :=
      (isSkeinRelated_iff_exists_isSkeinTriple _ _ _ _).1 h
    intro h'
    let A : (ZMod 13)ˣ := ⟨2, 7, by decide, by decide⟩
    have h1 := mk_eq_of_isSkeinRelated (Manifold.Orientation.euclidean 3) (ZMod 13) A h'
    rw [add_comm] at h1
    exact (mk_ne_of_isSkeinTriple_euclidean (ZMod 13) A (by decide) (by decide) ht).2 h1
  exact ⟨key, fun h' => key ((isSkeinRelated_neg _).1 h')⟩

end Euclidean

end

end Skein.SkeinRelatedSanity
