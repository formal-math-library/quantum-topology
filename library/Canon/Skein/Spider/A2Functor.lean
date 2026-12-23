/-
Functors from the A2 spider to representations of `U_q(sl_3)`.
-/
import Canon.QuantumGroup.ExteriorPower
import Canon.QuantumGroup.GlCartan
import Canon.Skein.Spider.A2Web
import Canon.Skein.Spider.TensorWord

/-!
# Functors on the A2 spider

The sign `+` stands for the natural module `V` of `U_q(sl_3)` and `-` for its dual.

## Main definitions

* `Skein.A2.strandRep q`: `V` or `V*`, by the sign.
* `Skein.A2.SpiderFunctor q`: the linear monoidal functors with these values on signs and
  non-zero values on the two vertices.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.A2

open PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The module of a sign: the natural three-dimensional module `V` of `U_q(sl_3)`, of highest
weight `ω₁`, for `1`, and its dual for `-1`.

See more: kuperberg-spiders p.19
Convention: `V` is the first quantum exterior power, and the dual module is given by the antipode. -/
def strandRep (e : signature.Colour) :
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3))) :=
  if e = 1 then exteriorPower 3 q 1
  else Hopf.FDRep.dual (exteriorPower 3 q 1)

/-- An interpretation of A2 webs: a linear monoidal functor from the spider to representations
of `U_q(sl_3)` with identifications of `+` with `V` and of `-` with `V*` that does not kill
either vertex.

See more: kuperberg-spiders p.19
Convention: the page's Φ, a morphism of spiders in categorical form (join is ⊗, stitch and rotation are composites with cups and caps, so a linear monoidal functor preserves them), in the standard special setting of generic `q` (no root of unity), where the page takes the vertices' tensors in `U_q(A_2)` with the same `q` and where its Theorem 5.1 holds; that such a Φ exists is claimed by the theorems. Normalisations are free; cups and caps are non-zero, their zigzags being identities. -/
structure SpiderFunctor where
  /-- The functor. -/
  functor : Spider q ⥤
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 3)))
  /-- Its monoidal structure. -/
  [monoidal : functor.Monoidal]
  /-- It is additive. -/
  [additive : functor.Additive]
  /-- It is linear. -/
  [linear : functor.Linear K]
  /-- The values on signs. -/
  strandIso (e : signature.Colour) :
    functor.obj (PlanarWebCategory.ofColour _ e) ≅ strandRep q e
  /-- Neither vertex goes to zero. -/
  map_vertex_ne_zero (e : signature.Vertex) :
    functor.map (PlanarWebCategory.vertex (relations q) e) ≠ 0

/-- The monoidal structure of an interpretation. -/
instance (Φ : SpiderFunctor q) : Φ.functor.Monoidal :=
  Φ.monoidal

/-- An interpretation is additive. -/
instance (Φ : SpiderFunctor q) : Φ.functor.Additive :=
  Φ.additive

/-- An interpretation is linear. -/
instance (Φ : SpiderFunctor q) : Φ.functor.Linear K :=
  Φ.linear

end

end Skein.A2
