import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RootOfUnity

/-!
# Trivalent vertices in the Temperley–Lieb category

Three bundles of `c` points at the bottom and of `a` and `b` points side by side on the top, each
carrying its Jones–Wenzl idempotent, meet in the vertex whose strands are split as `a = x + y`,
`b = y + z` and `c = x + z`: `x` strands join the first bundle with the bottom, `z` the second one
with the bottom and `y` nested arcs join the two top bundles.

## Main definitions

* `Canon.PlanarMatching.vertexMatching`
* `Canon.TL.vertexUp`, `Canon.TL.vertexDown`
-/

noncomputable section

open CategoryTheory MonoidalCategory Polynomial

namespace Canon

namespace PlanarMatching

/-- The matching of a vertex: `x` straight strands, `y` nested cups and `z` straight strands. -/
def vertexMatching (x y z : ℕ) {a b c : ℕ} (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    PlanarMatching c (a + b) :=
  (((PlanarMatching.id x).tensor (nestedCup y)).tensor (PlanarMatching.id z)).cast (by omega)
    (by omega)

end PlanarMatching

namespace TL

variable {R : Type*} [CommRing R] (δ : R) {a b c : ℕ}

/-- The vertex with `c` strands below and the bundles of `a` and of `b` strands above. -/
def vertexUp (x y z : ℕ) (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    TLCat.of δ c ⟶ TLCat.of δ (a + b) :=
  (jonesWenzl δ c).asHom ≫ diagram δ (PlanarMatching.vertexMatching x y z ha hb hc) ≫
    tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom

/-- The vertex with the bundles of `a` and of `b` strands below and `c` strands above. -/
def vertexDown (x y z : ℕ) (ha : x + y = a) (hb : y + z = b) (hc : x + z = c) :
    TLCat.of δ (a + b) ⟶ TLCat.of δ c :=
  tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom ≫
    diagram δ (PlanarMatching.vertexMatching x y z ha hb hc).reflect ≫ (jonesWenzl δ c).asHom

end TL

end Canon

end
