import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PortAngle
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Squeeze
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsPairing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The ports of a vertex in counterclockwise order and diagrams on a graph model

The ports at a vertex are numbered by their directions, read counterclockwise from the zero angle.
A diagram with given numbers of strands along the edges is a crossingless matching, at every
vertex, of the strands arriving there, read in the same order. Along an edge the order across the
strands turns round: the strand in the place `k` at one end is in the reversed place at the other.
-/

noncomputable section

open Real
open scoped Manifold ContDiff

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

open scoped Classical in
/-- The number of ends of edges at a vertex. -/
def degree (Γ : GraphModel o) (v : Γ.Vertex) : ℕ :=
  Fintype.card {x : Γ.Edge × Bool // Γ.endPoint x = v}

variable (Γ : GraphModel o)

open scoped Classical in
/-- The ports at a vertex, numbered counterclockwise from the zero angle. -/
def portOrder (v : Γ.Vertex) : Fin (Γ.degree v) ≃ {x : Γ.Edge × Bool // Γ.endPoint x = v} :=
  let e := (Fintype.equivFin {x : Γ.Edge × Bool // Γ.endPoint x = v}).symm
  (Tuple.sort fun i => Γ.portAngle (e i).1).trans e

/-- The numbering of the ports follows their angles. -/
theorem portAngle_portOrder_strictMono (v : Γ.Vertex) :
    StrictMono fun i => Γ.portAngle (Γ.portOrder v i).1 := by
  classical
  refine Monotone.strictMono_of_injective ?_ fun i j h => (Γ.portOrder v).injective
    (Subtype.ext (Γ.eq_of_portAngle_eq ((Γ.portOrder v i).2.trans (Γ.portOrder v j).2.symm) h))
  exact Tuple.monotone_sort
    (fun i => Γ.portAngle ((Fintype.equivFin _).symm i : {x // Γ.endPoint x = v}).1)

/-- The sizes of the bundles of strands at a vertex, in the order of its ports. -/
abbrev portSizes (a : Γ.Edge → ℕ) (v : Γ.Vertex) : Fin (Γ.degree v) → ℕ :=
  fun i => a (Γ.portOrder v i).1.1

/-- A diagram with `a e` strands along each edge: at every vertex a crossingless matching of the
strands arriving there. -/
abbrev Diagram (a : Γ.Edge → ℕ) : Type :=
  ∀ v, PlanarMatching 0 (∑ i, Γ.portSizes a v i)

/-- The ends of the strands. -/
abbrev StrandEnd (a : Γ.Edge → ℕ) : Type :=
  Σ x : Γ.Edge × Bool, Fin (a x.1)

/-- The other end of a strand. -/
def otherEnd {a : Γ.Edge → ℕ} (z : Γ.StrandEnd a) : Γ.StrandEnd a :=
  ⟨(z.1.1, !z.1.2), z.2.rev⟩

/-- The end of the strand at a place of the row of a vertex. -/
def endAt {a : Γ.Edge → ℕ} (v : Γ.Vertex) (i : Fin (∑ j, Γ.portSizes a v j)) :
    Γ.StrandEnd a :=
  ⟨(Γ.portOrder v (finSigmaFinEquiv.symm i).1).1, (finSigmaFinEquiv.symm i).2⟩

/-- The end at the place of a port and a number in its bundle. -/
theorem endAt_finSigmaFinEquiv {a : Γ.Edge → ℕ} (v : Γ.Vertex)
    (q : Σ j, Fin (Γ.portSizes a v j)) :
    Γ.endAt v (finSigmaFinEquiv q) = ⟨(Γ.portOrder v q.1).1, q.2⟩ :=
  congrArg (fun q : Σ j, Fin (Γ.portSizes a v j) =>
    (⟨(Γ.portOrder v q.1).1, q.2⟩ : Γ.StrandEnd a)) (finSigmaFinEquiv.symm_apply_apply q)

/-- The ends of the strands are the places in the rows of the vertices. -/
theorem bijective_endAt (a : Γ.Edge → ℕ) :
    Function.Bijective fun p : Σ v, Fin (∑ j, Γ.portSizes a v j) => Γ.endAt p.1 p.2 := by
  have hv : ∀ v (i : Fin (∑ j, Γ.portSizes a v j)), Γ.endPoint (Γ.endAt v i).1 = v :=
    fun v i => (Γ.portOrder v _).2
  constructor
  · rintro ⟨v, i⟩ ⟨v', i'⟩ h
    obtain rfl : v = v' := by rw [← hv v i, ← hv v' i']; exact congrArg _ (congrArg Sigma.fst h)
    refine Sigma.ext rfl (heq_of_eq (finSigmaFinEquiv.symm.injective ?_))
    have key : Function.Injective fun p : Σ j, Fin (Γ.portSizes a v j) =>
        (⟨(Γ.portOrder v p.1).1, p.2⟩ : Γ.StrandEnd a) := fun p q h => by
      obtain ⟨j, k⟩ := p
      obtain ⟨j', k'⟩ := q
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl : j = j' := (Γ.portOrder v).injective (Subtype.ext h₁)
      exact congrArg _ (eq_of_heq h₂)
    exact key h
  · rintro ⟨x, k⟩
    have hrow : ∀ v (p : {x : Γ.Edge × Bool // Γ.endPoint x = v}) (k : Fin (a p.1.1)),
        ∃ i, Γ.endAt v i = ⟨p.1, k⟩ := fun v p k => by
      obtain ⟨j, rfl⟩ := (Γ.portOrder v).surjective p
      exact ⟨finSigmaFinEquiv ⟨j, k⟩, Γ.endAt_finSigmaFinEquiv v ⟨j, k⟩⟩
    obtain ⟨i, hi⟩ := hrow _ ⟨x, rfl⟩ k
    exact ⟨⟨_, i⟩, hi⟩

end GraphModel

end Canon.Skein
