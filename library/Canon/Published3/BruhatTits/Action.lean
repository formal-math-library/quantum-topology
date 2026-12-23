import Canon.BruhatTits.Tree

/-!
# Groups that act on the Bruhat–Tits tree through a representation

Let `R` be a discrete valuation ring with fraction field `K`. A representation `ρ` of a group `π`
in `SL₂(K)` makes `π` act on the Bruhat–Tits tree `BruhatTitsB.tree R K`: an element `γ` moves a
vertex `v` to `ρ γ • v`. In the theory of Culler and Shalen `K` is the function field of a curve
of representations and `R` the valuation ring of a point of its smooth projective model. What
matters there is which subgroups of `π` fix a vertex or an edge of the tree, and that the whole
group fixes none.

## Main definitions

* `Published3.BruhatTits.FixesVertex R ρ H`: the subgroup `H` of `π` fixes a vertex.
* `Published3.BruhatTits.FixesEdge R ρ H`: the subgroup `H` of `π` fixes an edge.
* `Published3.BruhatTits.IsNontrivialAction R ρ`: the isotropy group of every vertex is a proper
  subgroup of `π`.
-/

namespace Published3.BruhatTits

open BruhatTitsB Matrix

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
variable {π : Type*} [Group π]

/-- The subgroup `H` of `π` fixes a vertex of the Bruhat–Tits tree of `SL₂` over `K` and `R`, for
the action of `π` through the representation `ρ`: a single vertex is fixed by every element
of `H`.

Original citation: Serre, Trees.
See more: Garden and Tillmann, An invitation to Culler-Shalen theory in arbitrary characteristic,
arXiv:2411.06859, §3.2; Corollary 27
See more: standard textbooks
See more: hara-kitayama-character-varieties-splittings p.21 -/
def FixesVertex (ρ : π →* SpecialLinearGroup (Fin 2) K) (H : Subgroup π) : Prop :=
  ∃ v : Vertex R K, ∀ γ ∈ H, ρ γ • v = v

/-- The subgroup `H` of `π` fixes an edge of the Bruhat–Tits tree of `SL₂` over `K` and `R`, for
the action of `π` through the representation `ρ`: both ends of one edge are fixed by every
element of `H`.

Original citation: Serre, Trees.
See more: Garden and Tillmann, An invitation to Culler-Shalen theory in arbitrary characteristic,
arXiv:2411.06859, §3.2; Corollary 27
See more: hara-kitayama-character-varieties-splittings p.19
Convention: an edge is fixed when both of its ends are; as matrices of determinant one never exchange the ends of an edge, it is the same to ask that the edge be mapped to itself. -/
def FixesEdge (ρ : π →* SpecialLinearGroup (Fin 2) K) (H : Subgroup π) : Prop :=
  ∃ v w : Vertex R K, (tree R K).Adj v w ∧ ∀ γ ∈ H, ρ γ • v = v ∧ ρ γ • w = w

/-- The action of `π` on the Bruhat–Tits tree of `SL₂` over `K` and `R` through the representation
`ρ` is nontrivial: the isotropy group of every vertex `v`, the subgroup of the elements `γ` with
`ρ γ • v = v`, is a proper subgroup of `π`.

See more: standard textbooks
See more: hara-kitayama-character-varieties-splittings p.22 -/
def IsNontrivialAction (ρ : π →* SpecialLinearGroup (Fin 2) K) : Prop :=
  ∀ v : Vertex R K, (MulAction.stabilizer (SpecialLinearGroup (Fin 2) K) v).comap ρ ≠ ⊤

end Published3.BruhatTits
