import Canon.AlgebraicTopology.FactorizationHomology.CharacterStack

noncomputable section

universe u

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k] [IsAlgClosed k]

section Group

variable (Γ : Type u) [Group Γ] (G : Subgroup (GL n k))

/-- The good locus `Ch^{fr,good}_G ⊆ Hom(Γ, G)` of the framed character variety: the
representations `ρ` whose orbit under change of framing is Zariski closed and whose stabilizer,
the centraliser of `ρ(Γ)` in `G`, is the centre of `G`. For a closed surface `S`, `Γ = π₁(S)`.
See more: ganev-jordan-safronov, §4.3, unnumbered, prose, p. 40.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
def framedGoodLocus : Set (Γ →* G) :=
  {ρ | IsPolystableRep ρ ∧ repCentralizer ρ = Subgroup.center G}

/-- The good locus `Ch^good_G ⊆ Ch_G = Hom(Γ, G) // G` of the character variety: the image of the
framed good locus `framedGoodLocus Γ G` under the quotient map `ρ ↦ [ρ]`.
See more: ganev-jordan-safronov, §4.3, unnumbered, prose, p. 40.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
def goodCharacterLocus : Set (characterVariety Γ G) :=
  characterVariety.ofRep '' framedGoodLocus Γ G

end Group

section Space

variable (G : Subgroup (GL n k)) (S : Type u) [TopologicalSpace S] [PathConnectedSpace S]

/-- The good locus `Ch^{fr,good}_G(S)` of the framed character variety `Hom(π₁(S), G)` of a
path-connected space `S`, framed at the base point of `π₁(S)`; the source's `S` is a closed
surface.
See more: ganev-jordan-safronov, §4.3, unnumbered, prose, p. 40.
Catalogue: qt-def-good-locus-of-a-character-variety-2. -/
abbrev framedGoodLocusOfSpace : Set (PathConnectedSpace.FundamentalGroup S →* G) :=
  framedGoodLocus (PathConnectedSpace.FundamentalGroup S) G

end Space

end Matrix.GeneralLinearGroup
