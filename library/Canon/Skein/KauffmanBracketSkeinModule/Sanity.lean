/-
Tests and examples for the Kauffman bracket skein module defined by its skein relations.
-/
import Canon.Skein.KauffmanBracketSkeinModule
import Canon.Skein.SkeinRelation.Sanity
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Skein.Kauffman.Sanity

/-!
# Tests for `Skein.KauffmanBracketSkeinModule`

* The link with `Skein.SkeinModule`.  The two quotients of the free module on the isotopy
  classes of framed links are the same module: a linear equivalence carries the class of every
  framed link to its class (`exists_linearEquiv_skeinModule`).
* The relations.  Isotopic framed links have the same class; `[L₊] = A [L₀] + A⁻¹ [L∞]` for
  every skein triple; `[L ⊔ O] = -(A² + A⁻²) [L]` for every union with a trivial framed knot.
  The classes of framed links span the module, and the module is universal for these relations.
* The skein module of `ℝ³`.  It is free of rank one on the class of the empty link, for every
  commutative ring and every unit `A`; the standard flat annulus has the class
  `-(A² + A⁻²) [∅]`; the Hopf link has the class `A [L₀] + A⁻¹ [L∞]` of its two smoothings.
* Which smoothing carries `A`.  The kink, whose `0`-smoothing is two unlinked circles, has the
  class `A³ (A² + A⁻²) [∅]`, and a positive full twist of the framing of the unknot multiplies
  its class by `-A³`.
* What the module tells apart.  At a primitive twelfth root of unity the relation with `A` and
  `A⁻¹` exchanged fails for every skein triple of `ℝ³`; for `A³ = -1` the class of the empty
  link is not zero; for `A + A⁻¹ = 1` a linear form takes the value `1` on every framed link of
  `ℝ³`; outside dimension three, where there are no skein relations, framed links with the same
  class are isotopic.
-/

namespace Skein.KauffmanBracketSkeinModuleSanity

open scoped Manifold ContDiff
open Skein.ModuleSanity Skein.SkeinRelationSanity Skein.HopfTriple

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section General

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- The comparison with `Skein.SkeinModule`: the identity of the free module on the isotopy
classes of framed links induces a linear equivalence of the two quotients, because the skein
relations span the submodule `Skein.skeinSubmodule`. -/
def toSkeinModule : KauffmanBracketSkeinModule o R A ≃ₗ[R] SkeinModule o R A :=
  Submodule.quotEquivOfEq _ _ (span_isSkeinRelation o R A)

/-- The comparison with `Skein.SkeinModule` carries the class of a framed link to its class. -/
theorem toSkeinModule_mk (L : FramedLink I M) :
    toSkeinModule o R A (KauffmanBracketSkeinModule.mk o R A L) = SkeinModule.mk o R A L :=
  rfl

/-- The Kauffman bracket skein module defined by the skein relations is the module
`Skein.SkeinModule`: there is a linear equivalence between them which carries the class of every
framed link to its class. -/
theorem exists_linearEquiv_skeinModule :
    ∃ e : KauffmanBracketSkeinModule o R A ≃ₗ[R] SkeinModule o R A,
      ∀ L : FramedLink I M,
        e (KauffmanBracketSkeinModule.mk o R A L) = SkeinModule.mk o R A L :=
  ⟨toSkeinModule o R A, toSkeinModule_mk o R A⟩

/-- Isotopic framed links have the same class in the skein module. -/
theorem mk_eq_mk_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    KauffmanBracketSkeinModule.mk o R A L = KauffmanBracketSkeinModule.mk o R A L' :=
  (toSkeinModule o R A).injective (SkeinModule.mk_eq_of_isotopic o R A h)

/-- The skein relation `[L₊] = A [L₀] + A⁻¹ [L∞]` holds in the skein module for every skein
triple. -/
theorem mk_eq_of_isSkeinTriple {Lp L0 Li : FramedLink I M} (h : IsSkeinTriple o Lp L0 Li) :
    KauffmanBracketSkeinModule.mk o R A Lp =
      (A : R) • KauffmanBracketSkeinModule.mk o R A L0 +
        ((A⁻¹ : Rˣ) : R) • KauffmanBracketSkeinModule.mk o R A Li := by
  apply (toSkeinModule o R A).injective
  rw [map_add, map_smul, map_smul]
  exact SkeinModule.mk_skeinTriple o R A h

/-- The relation `[L ⊔ O] = -(A² + A⁻²) [L]` holds in the skein module for every union with a
trivial framed knot. -/
theorem mk_eq_of_isTrivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    KauffmanBracketSkeinModule.mk o R A L' =
      -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • KauffmanBracketSkeinModule.mk o R A L) := by
  apply (toSkeinModule o R A).injective
  rw [map_neg, map_smul, pow_two, pow_two]
  exact SkeinModule.mk_trivialUnion o R A h

/-- The classes of framed links span the skein module. -/
theorem span_range_mk_eq_top :
    Submodule.span R (Set.range (KauffmanBracketSkeinModule.mk o R A :
      FramedLink I M → KauffmanBracketSkeinModule o R A)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : toSkeinModule o R A x ∈ Submodule.span R
      (Set.range (SkeinModule.mk o R A : FramedLink I M → SkeinModule o R A)) := by
    rw [SkeinModule.span_range_mk]
    trivial
  have key : ∀ y ∈ Submodule.span R
      (Set.range (SkeinModule.mk o R A : FramedLink I M → SkeinModule o R A)),
      (toSkeinModule o R A).symm y ∈ Submodule.span R
        (Set.range (KauffmanBracketSkeinModule.mk o R A :
          FramedLink I M → KauffmanBracketSkeinModule o R A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L, rfl⟩ := hy
      exact Submodule.subset_span ⟨L, by
        rw [← toSkeinModule_mk, LinearEquiv.symm_apply_apply]⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  have := key _ hx
  rwa [LinearEquiv.symm_apply_apply] at this

/-- The skein module is the universal module with the skein relations.  A function on framed
links with values in an `R`-module which is constant on isotopy classes, satisfies the skein
relation for every skein triple and the relation for every union with a trivial framed knot, is
the composition of the class map with exactly one linear map on the skein module. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module R N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hskein : ∀ Lp L0 Li : FramedLink I M, IsSkeinTriple o Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • f L)) :
    ∃! g : KauffmanBracketSkeinModule o R A →ₗ[R] N,
      ∀ L, g (KauffmanBracketSkeinModule.mk o R A L) = f L := by
  obtain ⟨g, hg, huniq⟩ := Skein.ModuleSanity.existsUnique_linearMap o R A f hiso hskein
    (fun L L' h => by rw [← pow_two, ← pow_two]; exact htriv L L' h)
  refine ⟨g ∘ₗ (toSkeinModule o R A).toLinearMap, fun L => hg L, fun g' hg' => ?_⟩
  have h1 := huniq (g' ∘ₗ (toSkeinModule o R A).symm.toLinearMap) fun L => by
    rw [← toSkeinModule_mk o R A L]
    simpa using hg' L
  rw [← h1]
  ext x
  simp

/-- If `A³ = -1` and the ring is not zero, the class of the empty link in the skein module of a
Hausdorff oriented manifold is not zero. -/
theorem mk_empty_ne_zero [T2Space M] [Nontrivial R] (hA : (A : R) ^ 3 = -1) :
    KauffmanBracketSkeinModule.mk o R A (∅ : FramedLink I M) ≠ 0 := fun h =>
  Skein.ModuleSanity.mk_empty_ne_zero o R A hA (by
    rw [← toSkeinModule_mk, h, map_zero])

/-- Outside dimension three there are no skein relations and the skein module is the free
module on the isotopy classes of framed links: over a ring which is not zero, two framed links
with the same class are isotopic. -/
theorem isotopic_of_mk_eq_of_finrank_ne [Nontrivial R] (h : Module.finrank ℝ E ≠ 3)
    {L L' : FramedLink I M}
    (hL : KauffmanBracketSkeinModule.mk o R A L = KauffmanBracketSkeinModule.mk o R A L') :
    L.IsotopicB L' :=
  Skein.ModuleSanity.isotopic_of_mk_eq_of_finrank_ne o R A h (by
    rw [← toSkeinModule_mk, hL, toSkeinModule_mk])

end General

section Euclidean

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein module of `ℝ³` is free of rank one on the class of the empty link, for every
commutative ring `R` and every unit `A`: there is a linear equivalence of the skein module with
`R` which sends the class of the empty link to `1`. -/
theorem exists_linearEquiv_euclidean :
    ∃ e : KauffmanBracketSkeinModule (Manifold.Orientation.euclidean 3) R A ≃ₗ[R] R,
      e (KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) = 1 := by
  obtain ⟨e, he⟩ := Skein.ModuleSanity.exists_linearEquiv_euclidean R A
  exact ⟨(toSkeinModule _ R A).trans e, he⟩

/-- The trivial framed knot of `ℝ³`: the standard flat annulus is a framed link `O`, and its
class in the skein module is `-(A² + A⁻²) [∅]`. -/
theorem exists_mk_standardAnnulus_euclidean :
    ∃ O : Link3, (O : Set E3) = standardAnnulus ∧
      KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A O =
        -(((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
          KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅) := by
  obtain ⟨O, hO, h, -⟩ := exists_isTrivialUnion_euclidean R A
  exact ⟨O, hO, mk_eq_of_isTrivialUnion _ R A h⟩

/-- In the skein module of `ℝ³` the class of the Hopf link, which has two components, is `A`
times the class of one of its smoothings plus `A⁻¹` times the class of the other; the two
smoothings are framed knots. -/
theorem exists_mk_hopf_euclidean :
    ∃ Lp L0 Li : Link3,
      Nat.card (ConnectedComponents (Lp : Set E3)) = 2 ∧
      Nat.card (ConnectedComponents (L0 : Set E3)) = 1 ∧
      Nat.card (ConnectedComponents (Li : Set E3)) = 1 ∧
      KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A Lp =
        (A : R) • KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 +
          ((A⁻¹ : Rˣ) : R) •
            KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li := by
  obtain ⟨Lp, L0, Li, h, hp, h0, hi⟩ := exists_isSkeinTriple_euclidean
  exact ⟨Lp, L0, Li, hp, h0, hi, mk_eq_of_isSkeinTriple _ R A h⟩

/-- **The kink pins the smoothing that carries `A`.**  The kink of `ℝ³` is the first link of a
skein triple whose `0`-smoothing has two trivial components and whose `∞`-smoothing has one, and
its class is `A³ (A² + A⁻²) [∅]`; with the smoothings exchanged it would be `A⁻³ (A² + A⁻²) [∅]`. -/
theorem mk_kink_euclidean :
    IsSkeinTriple (Manifold.Orientation.euclidean 3) Kink.kink Kink.kinkZero Kink.kinkInfty ∧
      KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A Kink.kink =
        ((A : R) ^ 3 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)) •
          KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅ := by
  refine ⟨Kink.isSkeinTriple_kink, (toSkeinModule _ R A).injective ?_⟩
  rw [map_smul, toSkeinModule_mk, toSkeinModule_mk, pow_two, pow_two]
  exact Kink.mk_kink R A

/-- **A positive twist of the framing multiplies by `-A³`.**  There are two framed knots of `ℝ³`,
the second obtained from the first by one right-handed full turn of the framing, such that the
class of the second is `-A³` times that of the first. -/
theorem exists_mk_framingTwist_euclidean :
    ∃ L L' : Link3, IsFramingTwist (Manifold.Orientation.euclidean 3) L L' ∧
      KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A L' =
        -((A : R) ^ 3 •
          KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) := by
  obtain ⟨L, L', h, e⟩ := exists_isFramingTwist_mk_eq_neg_pow_three_smul R A
  refine ⟨L, L', h, (toSkeinModule _ R A).injective ?_⟩
  rw [map_neg, map_smul, toSkeinModule_mk, toSkeinModule_mk]
  exact e

/-- The skein module of `ℝ³` tells `A` from `A⁻¹`.  Let `A` be a primitive twelfth root of unity
of the ring: `A⁴ - A² + 1 = 0` and `A⁶ ≠ 1`.  Then for every skein triple of `ℝ³` the skein
relation with `A` and `A⁻¹` exchanged fails: `[L₊] ≠ A⁻¹ [L₀] + A [L∞]`. -/
theorem mk_ne_of_isSkeinTriple_euclidean (hA : (A : R) ^ 4 - (A : R) ^ 2 + 1 = 0)
    (h6 : (A : R) ^ 6 ≠ 1) {Lp L0 Li : Link3}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A Lp ≠
      ((A⁻¹ : Rˣ) : R) • KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A L0 +
        (A : R) • KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A Li := by
  intro heq
  refine (Skein.ModuleSanity.mk_ne_of_isSkeinTriple_euclidean R A hA h6 h).2 ?_
  have := congrArg (toSkeinModule (Manifold.Orientation.euclidean 3) R A) heq
  rwa [map_add, map_smul, map_smul] at this

/-- In `ℝ³`: if `A + A⁻¹ = 1`, there is a linear form on the skein module taking the value `1`
on every framed link. -/
theorem exists_linearMap_eq_one_euclidean (h : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ f : KauffmanBracketSkeinModule (Manifold.Orientation.euclidean 3) R A →ₗ[R] R,
      ∀ L : Link3, f (KauffmanBracketSkeinModule.mk (Manifold.Orientation.euclidean 3) R A L) =
        1 := by
  obtain ⟨f, hf⟩ := Skein.ModuleSanity.exists_linearMap_eq_one_euclidean R A h
  exact ⟨f ∘ₗ (toSkeinModule _ R A).toLinearMap, fun L => hf L⟩

end Euclidean

end

end Skein.KauffmanBracketSkeinModuleSanity
