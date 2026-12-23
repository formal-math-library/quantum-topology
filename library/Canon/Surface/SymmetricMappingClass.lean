/-
Symmetric mapping class groups, after Birman and Hilden.
-/
import Canon.Surface.Homeotopy

/-!
# Symmetric mapping class groups

Let `p : S → X` be a covering of surfaces, possibly branched, where `S` has an orientation and
possibly a boundary and marked points.  A homeomorphism of `S` is *symmetric*, or *fibre
preserving*, when it takes fibres of `p` to fibres of `p`.  The symmetric mapping class group
consists of the mapping classes of `S` that have a symmetric representative.  An isotopy between
symmetric homeomorphisms is not asked to be symmetric.

Only the partition of `S` into fibres enters, so `p` is any map here.  The deck transformations
need not belong to the group of homeomorphisms: they may move the boundary or the marked points.

## Main definitions

* `Surface.fibrePreserving o P p`: the homeomorphisms that take fibres of `p` to fibres of `p`.
* `Surface.symmetricMod o P p`: the classes with such a representative, as a subgroup of the
  mapping class group.
-/

open scoped Manifold

namespace Surface

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) (P : Set S) {X : Type*} (p : S → X)

/-- The members that take every fibre of `p` onto a fibre of `p`: two points are in one fibre
exactly when their images are. -/
def fibrePreserving : Subgroup (homeoGroup o P) where
  carrier := {f | ∀ x y : S, p ((f : S ≃ₜ S) x) = p ((f : S ≃ₜ S) y) ↔ p x = p y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {f g} hf hg x y =>
    (hf ((g : S ≃ₜ S) x) ((g : S ≃ₜ S) y)).trans (hg x y)
  inv_mem' := fun {f} hf x y => by
    have h := (hf ((f⁻¹ : S ≃ₜ S) x) ((f⁻¹ : S ≃ₜ S) y)).symm
    simpa using h

/-- The **symmetric mapping class group** of a covering `p : S → X`, possibly branched: the
mapping classes of `S` that have a representative taking fibres of `p` to fibres of `p`.  It is
the image of `Surface.fibrePreserving o P p` in the mapping class group, so two symmetric
homeomorphisms have one class as soon as they are isotopic, the isotopy not being asked to
preserve fibres.

See more: margalit-winarski-birman-hilden-theory p.4
See more: margalit-winarski-birman-hilden-theory p.2
Convention: only the fibres of `p` enter, so `p` is any map (source: a covering of surfaces, possibly branched, preimages of branch points unmarked, so `P = ∅` there); marked points of `S` may be permuted and the boundary is fixed pointwise; neither is asked of deck transformations. -/
def symmetricMod : Subgroup (HomeoMod o P) :=
  (fibrePreserving o P p).map (QuotientGroup.mk' _)

end Symmetric

end Surface
