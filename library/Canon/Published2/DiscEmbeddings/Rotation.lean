/-
The action of the circle on embeddings of planes by conjugation with rotations.
-/
import Canon.FactorizationHomology.Coefficient

/-!
# Rotation of embeddings of planes

The rotations act on the little discs, and on all embeddings of planes in planes, by conjugation.
The framed little discs are the semidirect product of the little discs with the circle, which acts
in this way.

## Main definition

* `Published2.DiscEmbeddings.rotate θ f`: the embedding `f` with its source planes turned by `-θ`
  and its target planes by `θ`.
-/

open FactorizationHomology.Disk2Op

noncomputable section

namespace Published2.DiscEmbeddings

variable {m n : ℕ}

/-- The **rotation** by the angle `θ` of an embedding `f` of `m` planes in `n` planes: each of the
`m` planes is turned back by `θ` about its origin, then embedded by `f`, and then each of the `n`
planes is turned counterclockwise by `θ`. So the image of a small disc moves around the origin by
the angle `θ`.

See more: Salvatore and Wahl, Framed discs operads and Batalin–Vilkovisky algebras (2003)
See more: bzbj-quantum-character-varieties p.11
See more: blumberg-hill-operadic-norms p.9
Convention: the circle acts, in place of any group of isometries, on the smooth oriented embeddings of planes, which contain the little discs. -/
def rotate (θ : ℝ) (f : PlanesEmbedding m n) : PlanesEmbedding m n :=
  (turn m (-θ)).comp (f.comp (turn n θ))

end Published2.DiscEmbeddings
