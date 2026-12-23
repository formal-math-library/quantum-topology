import Canon.Surface.NielsenThurstonTypes

/-!
# Reduction systems

A mapping class of a surface is reducible when it preserves a family of disjoint essential curves up
to isotopy, possibly permuting them. The family is then a reduction system for the mapping class:
cutting the surface along its curves reduces the mapping class to classes of simpler surfaces.

## Main definition

* `Published2.IsReductionSystem f 𝒞`: the curves in `𝒞` are a reduction system for `f`.
-/

namespace Published2

/-- The family `𝒞` of disjoint essential curves of a surface is a **reduction system** for the
homeomorphism `f`: it is preserved up to isotopy, which means that `f` carries each curve of the
family to a curve isotopic to one of the family.

See more: birman-brendle-braids-survey p.72
Convention: a mapping class is given by a homeomorphism, which may also reverse the orientation; isotopic homeomorphisms have the same reduction systems. The family is finite and not empty and has no parallel curves; the surface has no boundary, and its punctures are not points of it. -/
structure IsReductionSystem {S : Type*} [TopologicalSpace S] (f : S ≃ₜ S) (𝒞 : Set (Set S)) :
    Prop where
  /-- The curves are essential and disjoint, and stand for distinct isotopy classes. -/
  isEssentialMulticurve : Surface.IsEssentialMulticurve 𝒞
  /-- The image of a curve is isotopic to a curve of the family. -/
  exists_isotopicB : ∀ C ∈ 𝒞, ∃ D ∈ 𝒞, Surface.IsotopicB (f '' C) D

end Published2
