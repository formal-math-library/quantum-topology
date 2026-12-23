import Canon.Other.Proofs.Lemmas.Skein.TangleSupport
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# Parts of a tangle

Some of the loops of a tangle, with some of its arcs, form a tangle. It is an embedded diagram
when the whole tangle is one.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Tangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] (T : Tangle F) {n m : ℕ}

/-- The tangle of the chosen loops and arcs, in the chosen numbering. -/
@[reducible] def restrict (f : Fin n → Fin T.numLoops) (g : Fin m → Fin T.numArcs)
    (hf : Function.Injective f) (hg : Function.Injective g) : Tangle F where
  numLoops := n
  numArcs := m
  loop i := T.loop (f i)
  arc i := T.arc (g i)
  isTangleBand :=
    have h := T.isTangleBand
    { loops := ⟨fun _ => h.loops.smooth _, fun _ => h.loops.periodic _,
        fun _ _ s t e => (h.loops.injective _ _ s t e).imp_left fun e' => hf e',
        fun _ => h.loops.independent _⟩
      smooth := fun _ => h.smooth _
      injective := fun _ _ s hs t ht e => (h.injective _ _ s hs t ht e).imp_left fun e' => hg e'
      disjoint := fun _ _ => h.disjoint _ _
      loop_height := fun _ => h.loop_height _
      arc_height := fun _ => h.arc_height _
      loop_interior := fun _ => h.loop_interior _
      arc_interior := fun _ => h.arc_interior _
      end_boundary := fun _ => h.end_boundary _
      transverse := fun _ => h.transverse _
      independent := fun _ => h.independent _
      vertical := fun _ => h.vertical _
      heights_ne := fun p q hpq => h.heights_ne (g p.1, p.2) (g q.1, q.2) fun e =>
        hpq (Prod.ext (hg (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2) }

variable {T} {f : Fin n → Fin T.numLoops} {g : Fin m → Fin T.numArcs}
  {hf : Function.Injective f} {hg : Function.Injective g}

/-- A part of an embedded diagram is one. -/
lemma IsEmbeddedDiagram.restrict (h : T.IsEmbeddedDiagram) :
    (T.restrict f g hf hg).IsEmbeddedDiagram :=
  ⟨fun _ => h.1 _, fun _ => h.2.1 _,
    fun _ _ s t e => (h.2.2.1 _ _ s t e).imp_left fun e' => hf e',
    fun _ _ => h.2.2.2.1 _ _,
    fun _ _ s hs t ht e => (h.2.2.2.2 _ _ s hs t ht e).imp_left fun e' => hg e'⟩

end Canon.Skein.Tangle

end
