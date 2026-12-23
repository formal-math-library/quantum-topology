/-
Two-chains on a surface with several families of curves, with prescribed corners, and the domains of
Whitney polygons.
-/
import Canon.Published2.Domains.Basic

/-!
# Domains in a Heegaard multi-diagram

Several families of curves cut a surface into regions.  The boundary of an integer combination of
regions runs along the curves; its part on one family may have end points where this family crosses
another one.  A polygon with its sides on the families has such a combination as its domain, and the
end points on a side are its two vertices.

## Main definitions

* `Published2.Domains.IsMultiDomain C w c f`: the two-chain `f` is zero at the basepoints `w`, and
  its boundary has the end points `c i` on the family `C i`.
* `Published2.Domains.IsPolygonDomain e w x y f`: the two-chain `f` has the corners of a Whitney
  polygon that connects `x_1, …, x_m` and `y`.
-/

open Set

open FloerAnalysis (curveUnion)

namespace Published2.Domains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The function `f` is a *domain with the corners `c`* in a multi-diagram, a surface with several
families of curves, whose sets of points are the `C i`: it is a two-chain of the regions of all the
curves, it vanishes at the points of `w`, and for every family the end points on `C i` of its
boundary, where `C i` crosses the other families, are the zero-chain `c i`.

With `c = 0` these are the multi-periodic domains.  For a combination of polygons with vertices at
generators, `c i` is the corresponding combination of vertices.

See more: sarkar-wang-algorithm-heegaard-floer p.3 ; ozsvath-szabo-holomorphic-disks p.60
Convention: the first source has two families and the ends of a disk, the second periodic domains of three families; here the ends are any zero-chains on any number of families. -/
def IsMultiDomain {ι : Type*} (C : ι → Set S) (w : Set S) (c : ι → S → ℤ) (f : S → ℤ) : Prop :=
  IsTwoChain (⋃ i, C i) f ∧ (∀ p ∈ w, f p = 0) ∧
    ∀ i, HasEndpoints (C i) (⋃ j ∈ {j | j ≠ i}, C j) f (c i)

open Classical in
/-- The function `f` is a *domain of Whitney polygons* with `m + 1` sides that connect `x_1, …, x_m`
and `y`, for the families `e_0, …, e_m` of curves and the basepoints `w`: it is a two-chain of the
regions of all the curves that vanishes at the points of `w`, and its boundary has the corners of
such a polygon.  Around the boundary the vertices are, clockwise, `y, x_1, …, x_m` and `y` again,
and the side of index `j` goes from the vertex of index `j` to the next; so counterclockwise, as the
boundary is oriented, its part on the curves of `e_j` ends at the vertex of index `j` and starts at
the next.

For two sides these are the domains from `x_1` to `y`.

See more: standard notion (the domains that connect generators, S. Sarkar, Maslov index formulas for Whitney n-gons)
See more: ozsvath-szabo-holomorphic-disks p.61 ; ozsvath-szabo-branched-double-covers p.21
Convention: the source asks for paths on the tori that join the vertices and for a two-chain which they bound; here the corners of the two-chain are prescribed, as for disks (Sarkar–Wang p. 3). -/
def IsPolygonDomain {m d : ℕ} (e : Fin (m + 1) → Fin d → Set S) (w : Set S)
    (x : Fin m → SymmetricProductSpace S d) (y : SymmetricProductSpace S d) (f : S → ℤ) : Prop :=
  let v : Fin (m + 2) → SymmetricProductSpace S d := Fin.cons y (Fin.snoc x y : Fin (m + 1) → _)
  IsMultiDomain (fun j => curveUnion (e j)) w
    (fun j p => (SymmetricProductSpace.points (v j.castSucc)).count p -
      (SymmetricProductSpace.points (v j.succ)).count p) f

end Published2.Domains
