import Canon.Lemmas.Links2.Paragroup.EmbeddingTrace
import Canon.Lemmas.Links2.Paragroup.JonesTransport
import Canon.Lemmas.Links2.Paragroup.PhasedConnection
import Canon.Published2.Paragroup.ConnectionEmbedding

/-!
# Tests of the embedding of string algebras given by a connection

The embedding is injective, preserves the trace and sends Jones projections to Jones projections. On
strings with one edge it is given by the values of the connection, and an example is computed.
-/

namespace Published2.Paragroup.BiunitaryConnection.EmbeddingSanity

open scoped ComplexConjugate

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {K : StringGraph V} {L : WeightedGraph W} (α : BiunitaryConnection K.toWeightedGraph L)

/-- The embedding on strings with one edge. -/
theorem transport_one_apply (x : K.Level 1) {a a' : V} {c c' d : W} (s : K.Start a)
    (s' : K.Start a') (m : α.Edge a c) (m' : α.Edge a' c') (l : Fin (L.graph.adj c d))
    (l' : Fin (L.graph.adj c' d)) :
    α.transport 1 x d (.snoc ⟨c, l⟩ (.start ⟨a, s, m⟩)) (.snoc ⟨c', l'⟩ (.start ⟨a', s', m'⟩)) =
      ∑ b, ∑ k : Fin (K.graph.adj a b), ∑ n : α.Edge b d, ∑ k' : Fin (K.graph.adj a' b),
        α.value k m n l * (x b (.snoc ⟨a, k⟩ (.start s)) (.snoc ⟨a', k'⟩ (.start s')) *
          conj (α.value k' m' n l')) :=
  α.amp_one_mul_extend_apply x s s' m m' l l'

/-- The embedding sends the Jones projections of `K` to those of `L`. -/
theorem transport_jonesProj (n : ℕ) : α.transport (n + 2) (K.jonesProj n) = α.large.jonesProj n :=
  BiunitaryConnection.transport_jonesProj α n

/-- The embedding preserves the trace of a level. -/
theorem levelTrace_transport {n : ℕ} (x : K.Level n) :
    α.large.levelTrace n (α.transport n x) = K.levelTrace n x :=
  BiunitaryConnection.levelTrace_transport α x

/-- The embedding agrees on every level with that of the level. -/
theorem embedding_ofLevel (n : ℕ) (x : K.Level n) :
    α.embedding (K.ofLevel n x) = α.large.ofLevel n (α.transport n x) :=
  rfl

/-- The embedding preserves the trace. -/
theorem tr_embedding (x : K.Alg) : α.large.tr (α.embedding x) = K.tr x :=
  BiunitaryConnection.tr_embedding α x

/-- The embedding is injective. -/
theorem injective_embedding : Function.Injective α.embedding :=
  BiunitaryConnection.injective_embedding α

open Phased in
/-- An example: two vertices with two edges, of which the second has the phase `u` in the
connection. The string made of the first and the second edge is multiplied by the conjugate of
`u`. -/
theorem embedding_string (u : Circle) :
    (phased u).embedding (graph.ofLevel 1 (StringGraph.string (edge 0) (edge 1))) =
      conj (u : ℂ) • (phased u).large.ofLevel 1
        (StringGraph.string (largeEdge u 0) (largeEdge u 1)) :=
  (congrArg ((phased u).large.ofLevel 1) (funext (conjExtend_string u))).trans (map_smul ..)

end Published2.Paragroup.BiunitaryConnection.EmbeddingSanity
