import Canon.Topology.FiberBundle.Principal

universe u

/-- May's principal `G`-bundle: a principal `G`-bundle over `B` whose trivializing cover is
numerable.
See more: may-concise, §8, unnumbered, prose (p. 200), where principal `G`-bundles are defined
as bundles with a free `G`-action, locally trivial over a numerable cover.
Regime: `G` is a topological group (`IsTopologicalGroup G`) and `B` any topological space.
May's standing hypothesis that all spaces are compactly generated (p. 43) is dropped, as in
`PrincipalBundle`; so `U × G` here is the ordinary product, which can differ from May's
compactly generated product when `G` is not locally compact.
May's numerable-cover clause (p. 200) is carried by the field `isNumerable`, in the
partition-of-unity form of `PrincipalBundle.IsNumerable` rather than the printed cover form of
p. 51 (a locally finite cover by the sets `λ_U⁻¹(0, 1]`).
This is our reading, not the source's: the cover and the trivializations are asserted to
exist, not chosen; the free action, the orbit space and the quotient map are consequences of
`PrincipalBundle`, not fields. The universe of the total space is the level parameter `u`, as in
`PrincipalBundle.{u} G B`.
Catalogue: ht-def-principal-bundle-3. -/
structure NumerablePrincipalBundle (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (B : Type*) [TopologicalSpace B] extends PrincipalBundle.{u} G B where
  /-- May's numerable trivializing cover, in the partition-of-unity form. -/
  isNumerable : toPrincipalBundle.IsNumerable
