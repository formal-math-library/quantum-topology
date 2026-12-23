import Canon.Lemmas.Links2.GroupVonNeumann.Factor

/-!
# The subfactor of a subgroup

For an inclusion of groups with infinite conjugacy classes the inclusion of the group von Neumann
algebras is a subfactor. Its index is that of the subgroup.

## Main definition

* `Published2.GroupVonNeumann.subgroupSubfactor`: the subfactor `L(K) ⊆ L(G)`.
-/

namespace Published2.GroupVonNeumann

open _root_.GroupVonNeumann (GroupL2)

universe u

variable {G : Type u} [Group G]

/-- The subfactor `L(K) ⊆ L(G)` of an ICC subgroup `K` of an ICC group `G`: the pair of the von
Neumann algebras on `ℓ²(G)` that the translations by the elements of `K`, and by all elements of
`G`, generate.

See more: banica-principles-operator-algebras p.246
Convention: the trivial subgroup is allowed and gives the scalars, a factor that is not of type II₁. -/
noncomputable def subgroupSubfactor (K : Subgroup G) (hK : IsICC K) (hG : IsICC G) :
    {p : VonNeumannAlgebra (GroupL2 G) × VonNeumannAlgebra (GroupL2 G) //
      Subfactor.IsSubfactor p.1 p.2} :=
  ⟨(subgroupAlgebra K, algebra G), isSubfactor hK hG⟩

end Published2.GroupVonNeumann
