/-
Framed links in a smooth manifold, their isotopy and their isotopy classes.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Logic.Relation

/-!
# Framed links

A framed link in a manifold `M` is a finite disjoint union of smoothly embedded closed annuli
(bands) in the interior of `M`.  It is recorded as a subset of `M`, so it carries neither an
orientation nor an ordering of its components; the empty set is the empty link.

An isotopy of framed links is a smooth one-parameter family of framed links, and two framed links
are isotopic when a finite chain of such isotopies joins them.

## Main definitions

* `Skein.IsBandFamily I b`: the maps `b i : ℝ × ℝ → M` parametrise pairwise disjoint embedded
  closed annuli in the interior of `M`; `Skein.bandSet b` is their union.
* `Skein.FramedLink I M`: the type of framed links in `M`.  The empty link is `∅`.
* `Skein.FramedLink.BandIsotopic`: two framed links are joined by a smooth family of bands.
* `Skein.FramedLink.IsotopicB`, `Skein.FramedLink.isotopySetoid`, `Skein.LinkClass I M`: isotopy
  of framed links and the type of isotopy classes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The maps `b i : ℝ × ℝ → M`, `i : Fin n`, parametrise `n` pairwise disjoint smoothly embedded
closed annuli in the interior of `M`.  The `i`-th annulus is the image of the strip
`ℝ × [-1, 1]`; the first coordinate is read modulo `1`, so the strip covers the annulus
`(ℝ / ℤ) × [-1, 1]`.  The conditions are: each `b i` is smooth; it has period `1` in the first
variable; its differential is injective at every point of the strip; two points of strips have
the same image only if they lie in the same strip, have the same second coordinate and first
coordinates differing by an integer; and every point of every strip is sent to an interior point
of `M`. -/
def IsBandFamily {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) ∧
  (∀ i s t, b i (s + 1, t) = b i (s, t)) ∧
  (∀ i s t, |t| ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t))) ∧
  (∀ i j s t s' t', |t| ≤ 1 → |t'| ≤ 1 → b i (s, t) = b j (s', t') →
    i = j ∧ t = t' ∧ ∃ k : ℤ, s' = s + k) ∧
  ∀ i s t, |t| ≤ 1 → I.IsInteriorPoint (b i (s, t))

/-- The subset of `M` swept out by a family of bands: the union of the images of the strips
`ℝ × [-1, 1]`. -/
def bandSet {n : ℕ} (b : Fin n → ℝ × ℝ → M) : Set M :=
  {x | ∃ i s t, |t| ≤ 1 ∧ b i (s, t) = x}

variable (M) in
/-- A framed link in the Hausdorff smooth manifold `M`: a subset of `M` which is the union of
finitely many (possibly zero) pairwise disjoint smoothly embedded closed annuli lying in the
interior of `M`.  The ambient space is part of the notion, as for `Knot.Link`: `M` is a smooth
manifold and a Hausdorff space (the fields `isManifold` and `t2Space`; a space that is not one
carries no framed link, not even the empty one), so that smoothness of a band does not depend on
the charts and an injective immersion of compact annuli is an embedding.  A framed link is
unoriented and its components are not ordered; the empty set is the empty link.

See more: frohman-gelca-torus p.2
See more: fkl-unicity p.11
Convention: a framed link is the unoriented subset swept out by its annuli; sources that orient the annuli get the same isotopy classes, since turning a band over about its core is an isotopy. The manifold is smooth and Hausdorff, of any dimension and any model, and links avoid its boundary. -/
structure FramedLink where
  /-- The ambient space is a smooth manifold: its charts are smoothly compatible. -/
  [isManifold : IsManifold I ∞ M]
  /-- The ambient space is a Hausdorff space. -/
  [t2Space : T2Space M]
  /-- The union of the annuli. -/
  carrier : Set M
  /-- The carrier is swept out by a family of pairwise disjoint embedded annuli. -/
  exists_bands : ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ carrier = bandSet b

namespace FramedLink

variable {I}

instance : SetLike (FramedLink I M) M where
  coe := FramedLink.carrier
  coe_injective L L' h := by
    cases L
    cases L'
    congr

/-- Framed links with the same underlying subset are equal. -/
theorem ext {L L' : FramedLink I M} (h : (L : Set M) = L') : L = L' :=
  SetLike.coe_injective h

/-- The empty framed link of a Hausdorff smooth manifold, the link with no components, is
written `∅`. -/
instance [IsManifold I ∞ M] [T2Space M] : EmptyCollection (FramedLink I M) where
  emptyCollection :=
    { carrier := ∅
      exists_bands := by
        refine ⟨0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
        ext x
        simp only [Set.mem_empty_iff_false, bandSet, Set.mem_ofPred_eq, false_iff]
        rintro ⟨i, -⟩
        exact i.elim0 }

/-- The empty framed link has no points. -/
@[simp]
theorem coe_empty [IsManifold I ∞ M] [T2Space M] : ((∅ : FramedLink I M) : Set M) = ∅ :=
  rfl

end FramedLink

variable {I}

namespace FramedLink

/-- Two framed links `L` and `L'` are joined by an isotopy of bands: there is a family of bands
`F u i : ℝ × ℝ → M`, depending smoothly on the real parameter `u` jointly with the two variables
of the band, which is a family of pairwise disjoint embedded annuli for every `u` in `[0, 1]`,
sweeps out `L` for `u = 0` and sweeps out `L'` for `u = 1`. -/
def BandIsotopic (L L' : FramedLink I M) : Prop :=
  ∃ (n : ℕ) (F : ℝ → Fin n → ℝ × ℝ → M),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 i p.2) ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, IsBandFamily I (F u)) ∧
    (L : Set M) = bandSet (F 0) ∧ (L' : Set M) = bandSet (F 1)

/-- Two framed links in `M` are isotopic: they are joined by a finite chain of framed links in
which each link and the next are joined by an isotopy of bands, a smooth one-parameter family of
framed links, in one direction or the other.  Since a framed link is the unoriented, unordered
union of its annuli, this is isotopy of unoriented framed links; the empty link is isotopic only
to itself.

See more: frohman-gelca-torus p.2
See more: fkl-unicity p.11
Convention: an isotopy is a smooth one-parameter family of framed links, and isotopy is the equivalence relation it generates; by the isotopy extension theorem this is ambient isotopy, for framed links are compact and lie in the interior of the manifold. -/
def IsotopicB : FramedLink I M → FramedLink I M → Prop :=
  Relation.EqvGen BandIsotopic

/-- Framed links joined by an isotopy of bands are isotopic. -/
theorem BandIsotopic.isotopic {L L' : FramedLink I M} (h : BandIsotopic L L') : IsotopicB L L' :=
  Relation.EqvGen.rel _ _ h

variable (I M) in
/-- Isotopy of framed links as an equivalence relation. -/
def isotopySetoid : Setoid (FramedLink I M) where
  r := IsotopicB
  iseqv := Relation.EqvGen.is_equivalence _

end FramedLink

variable (I M) in
/-- The set of isotopy classes of unoriented framed links in `M`, the class of the empty link
included: the quotient of the type of framed links by isotopy (`Skein.FramedLink.IsotopicB`).

See more: przytycki-fundamentals-kbsm p.4
See more: frohman-gelca-torus p.2 -/
def LinkClass : Type _ :=
  Quotient (FramedLink.isotopySetoid I M)

end Skein
