import Canon.Topology.Knot.FiniteType.ChordDiagram.Tree

noncomputable section

open JacobiDiagram (HalfEdge)

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

def HalfEdge.mapLabel {Y' : Type*} (f : Y → Y') : HalfEdge X Y → HalfEdge X Y'
  | .inner v k => .inner v k
  | .leg y n => .leg (f y) n
  | .foot j t => .foot j t

open Classical in
/-- `F`, with `c` trivial circles, is what the pairing `p` of half-edges becomes when the half-edges
that the involution `j` moves are joined: `ν` places the half-edges of `F`, the open chains are
the edges of `F`, and `c` counts the chains that close up.

Convention: `c` is `Nat.card` of the closed chains, so `0` when they are infinitely many; the source's diagrams are finite, and so are their chains. -/
def IsJoin {H : Type*} (p j : H → H) (ν : HalfEdge X Y → H) (F : JacobiDiagram X Y) (c : ℕ) :
    Prop :=
  let walk := fun h => if j h = h then h else p (j h)
  Function.Injective ν ∧ (∀ h, j (j h) = h) ∧ (∀ h, j h ≠ h → p h ≠ h) ∧
    (∀ h, p h ≠ h → j h = h → ∃ e, ν e = h) ∧
    (∀ e, e ∈ F.ends ↔ p (ν e) ≠ ν e ∧ j (ν e) = ν e) ∧
    (∀ e ∈ F.ends, ∃ k, walk^[k] (p (ν e)) = ν (F.pair e)) ∧
    c = Nat.card (Quot fun a b : {h // j h ≠ h ∧ ∀ k, j (walk^[k] h) ≠ walk^[k] h} =>
      b.1 = j a.1 ∨ b.1 = p a.1)

def legJoin {m : ℕ} (π : Equiv.Perm (Fin m)) : HalfEdge X (Y ⊕ Fin m) → HalfEdge X (Y ⊕ Fin m)
  | .leg (.inr i) 0 => .leg (.inr (π i)) 0
  | e => e

def IsIsolatedChord (D : JacobiDiagram X Y) (j : Fin X.circles ⊕ Fin X.arcs) (t t' : ℕ) : Prop :=
  t < t' ∧ D.pair (.foot j t) = .foot j t' ∧ ((∀ s, t < s → s < t' → .foot j s ∉ D.ends) ∨
    j.isLeft ∧ ∀ s, (s < t ∨ t' < s) → .foot j s ∉ D.ends)

def IsConnectedVacuum (D : JacobiDiagram (.twist 0) Empty) : Prop :=
  D.ends.Nonempty ∧ ∀ e ∈ D.ends, ∀ e' ∈ D.ends, Relation.ReflTransGen
    (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e'

end JacobiDiagram

abbrev CircledJacobiSpace (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*) : Type _ :=
  ((JacobiDiagram X Y × ℕ) →₀ R) ⧸ Submodule.span R
    {x | ∃ r c, JacobiDiagram.Relator R true r ∧ x = r.mapDomain (·, c)}

namespace CircledJacobiSpace

variable (R : Type*) [CommRing R] {X : TangleSkeleton} {Y : Type*}

def diagram (D : JacobiDiagram X Y) (c : ℕ) : CircledJacobiSpace R X Y :=
  Submodule.Quotient.mk (.single (D, c) 1)

variable (X Y)
def gradedPart (n : ℕ) : Submodule R (CircledJacobiSpace R X Y) :=
  Submodule.span R {x | ∃ (D : JacobiDiagram X Y) (c : ℕ), D.degree = n ∧ x = diagram R D c}

abbrev Completion : Type _ := ∀ n : ℕ, ↥(gradedPart R X Y n)

def pairingRelation (n : ℕ) : Submodule R (CircledJacobiSpace R X Y) :=
  Submodule.span R {x | ∃ (E : JacobiDiagram X (Y ⊕ Fin (2 * n)))
    (F : Equiv.Perm (Fin (2 * n)) → JacobiDiagram X Y) (c : Equiv.Perm (Fin (2 * n)) → ℕ) (c₀ : ℕ),
    (∀ i k, HalfEdge.leg (.inr i) k ∈ E.ends ↔ k = 0) ∧ (∀ π : Equiv.Perm _,
      (∀ i, π (π i) = i ∧ π i ≠ i) → JacobiDiagram.IsJoin E.pair (JacobiDiagram.legJoin π)
        (HalfEdge.mapLabel Sum.inl) (F π) (c π)) ∧
    x = ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm _ => ∀ i, π (π i) = i ∧ π i ≠ i),
      diagram R (F π) (c π + c₀)}

/-- The relation `P_n` on the completion: the series all of whose homogeneous components lie in
`pairingRelation n`, the span of the sums, over all pairings of the `2n` free ends of a diagram, of
the diagrams obtained by joining the ends pairwise. Two series are `P_n`-equivalent when their
difference lies in this submodule.

Convention: the source defines P_n for positive n only; n = 0 is a default outside its domain, where the only pairing is the empty one, every diagram is such a sum and the relation is the whole space. -/
def completedPairingRelation (n : ℕ) : Submodule R (Completion R X Y) :=
  Submodule.pi Set.univ fun d => (pairingRelation R X Y n).comap (gradedPart R X Y d).subtype

def fewFeetRelation (n : ℕ) : Submodule R (CircledJacobiSpace R X Y) :=
  Submodule.span R {x | ∃ (D : JacobiDiagram X Y) (c : ℕ) (i : Fin X.circles),
    (D.ends.preimage (JacobiDiagram.HalfEdge.foot (.inl i))
      fun _ _ _ _ h => (JacobiDiagram.HalfEdge.foot.inj h).2).card < 2 * n ∧ x = diagram R D c}

def trivialCircleRelation (n : ℕ) : Submodule R (CircledJacobiSpace R X Y) :=
  Submodule.span R {x | ∃ (D : JacobiDiagram X Y) (c : ℕ),
    x = diagram R D (c + 1) + (2 * n : R) • diagram R D c}

end CircledJacobiSpace

namespace JacobiAlgebra

variable (R : Type*) [CommRing R]

def connectedPart : Submodule R (JacobiAlgebra R Empty) :=
  Submodule.span R ((fun D => RingQuot.mkAlgHom R (JacobiDiagram.AlgRel R Empty)
    (FreeAlgebra.ι R D)) '' {D | D.IsConnectedVacuum})

def completedConnectedPart : Submodule R (VacuumJacobiAlgebra R) :=
  (Submodule.pi Set.univ fun n => (connectedPart R).map
    (Ideal.Quotient.mkₐ R (degreeIdeal R Empty n)).toLinearMap).comap
      (completionSubalgebra R Empty).val.toLinearMap

end JacobiAlgebra
