import Canon.Topology.Knot.FiniteType.ChordDiagram.Operations


noncomputable section

namespace Equiv.Perm

/-- The descent number `r(τ)` of a permutation `τ` of `Fin k`: the number of positions `j` with
`j + 1 < k` at which the value drops, `τ (j + 1) < τ j`.

See more: le-murakami-ohtsuki p.13
Convention: positions and values are numbered from `0`, so `j : Fin k` stands for the index `j + 1` of a permutation of `{1, …, k}`. -/
def descentCount {k : ℕ} (τ : Equiv.Perm (Fin k)) : ℕ :=
  (Finset.univ.filter fun j : Fin k => ∃ h : j.1 + 1 < k, τ ⟨j.1 + 1, h⟩ < τ j).card

end Equiv.Perm

namespace JacobiDiagram

open HalfEdge

variable {X : TangleSkeleton} {Y : Type*} [DecidableEq Y]

def IsTree (D : JacobiDiagram X Y) : Prop :=
  (∀ e ∈ D.ends, ∀ e' ∈ D.ends, Relation.ReflTransGen
    (fun a b => b = D.pair a ∨ ∃ v k k', a = .inner v k ∧ b = .inner v k') e e') ∧
    (D.ends.filter (!·.isInner)).card = (D.ends.filter (·.isInner)).card / 3 + 2

def caterpillarPair {n : ℕ} (f : Fin (n + 2) → Y) : HalfEdge X Y → HalfEdge X Y
  | .inner v k => if h : v < n then
      if k = 0 then (if v = 0 then .leg (f ⟨0, by omega⟩) 0 else .inner (v - 1) 2)
      else if k = 1 then .leg (f ⟨v + 1, by omega⟩) (v + 1)
      else if v + 1 = n then .leg (f ⟨n + 1, by omega⟩) (n + 1) else .inner (v + 1) 0
    else .inner v k
  | .leg y p => if h : p < n + 2 then if f ⟨p, h⟩ = y then
      (if p = 0 then (if n = 0 then .leg (f ⟨n + 1, by omega⟩) (n + 1) else .inner 0 0)
      else if p = n + 1 then (if n = 0 then .leg (f ⟨0, by omega⟩) 0 else .inner (n - 1) 2)
      else .inner (p - 1) 1) else .leg y p else .leg y p
  | .foot j t => .foot j t

def caterpillar {n : ℕ} (f : Fin (n + 2) → Y) : JacobiDiagram X Y where
  ends := (Finset.range n ×ˢ Finset.univ).image (fun x : ℕ × Fin 3 => inner x.1 x.2) ∪
    Finset.univ.image fun p : Fin (n + 2) => leg (f p) p.1
  pair := caterpillarPair f
  pair_pair := by
    rintro (⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩) <;> (try fin_cases k) <;> grind [caterpillarPair]
  pair_eq_self := by
    rintro (⟨v, k⟩ | ⟨y, p⟩ | ⟨j, t⟩) <;> (try fin_cases k) <;> simp [caterpillarPair] <;> grind
  inner_mem := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, inner.injEq, Prod.exists, exists_and_left, ↓existsAndEq,
      exists_eq_right, reduceCtorEq, and_false, exists_const, or_false, imp_self, implies_true]

def treeLabels {k : ℕ} (τ : Equiv.Perm (Fin k)) (p : Fin (k + 2)) : Fin (k + 2) :=
  if h : p.1 = 0 ∨ p.1 = k + 1 then p else (τ ⟨p.1 - 1, by have := p.2; omega⟩).succ.castSucc

def basisT {k : ℕ} (τ : Equiv.Perm (Fin k)) : JacobiDiagram (.twist 0) (Fin (k + 2)) :=
  caterpillar (treeLabels τ)

def basisS {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) : JacobiDiagram (.twist 0) (Fin (k + 3)) :=
  caterpillar (n := k + 1) fun p : Fin (k + 3) => if p.1 = 0 then Fin.last _ else
    if h : p.1 ≤ k + 1 then (σ ⟨p.1 - 1, by omega⟩).castLE (by omega) else ⟨k + 1, by omega⟩

def HalfEdge.castSucc {m : ℕ} : HalfEdge X (Fin m) → HalfEdge X (Fin (m + 1))
  | .inner v k => .inner v k
  | .leg y n => .leg y.castSucc n
  | .foot j t => .foot j t

def IsBranchAddition {m : ℕ} (D : JacobiDiagram X (Fin (m + 1)))
    (E : JacobiDiagram X (Fin (m + 2))) : Prop :=
  ∃ v i i' : ℕ, .leg (Fin.last m) i ∈ D.ends ∧ (∀ k, .inner v k ∉ D.ends) ∧
    E.ends = D.ends.image HalfEdge.castSucc ∪
      {.inner v 0, .inner v 1, .inner v 2, .leg (Fin.last (m + 1)) i'} ∧
    E.pair (D.pair (.leg (Fin.last m) i)).castSucc = .inner v 0 ∧
    E.pair (.inner v 1) = .leg (Fin.last m).castSucc i ∧
    E.pair (.inner v 2) = .leg (Fin.last (m + 1)) i' ∧
    ∀ e ∈ D.ends, e ≠ .leg (Fin.last m) i → e ≠ D.pair (.leg (Fin.last m) i) →
      E.pair e.castSucc = (D.pair e).castSucc

def pointTrees (m : ℕ) : Set (JacobiDiagram (.twist 0) (Fin m)) := {D | D.IsOnPoints ∧ D.IsTree}

def treeCoeff {k : ℕ} (τ : Equiv.Perm (Fin k)) : ℚ :=
  (-1) ^ τ.descentCount / ((k + 1) * k.choose τ.descentCount)

end JacobiDiagram

open JacobiDiagram

namespace JacobiSpace

def treePart (R : Type*) [CommRing R] (m : ℕ) : Submodule R (JacobiSpace R (.twist 0) (Fin m)) :=
  Submodule.span R ((fun D => Submodule.Quotient.mk (Finsupp.single D 1)) '' pointTrees m)

def IsAddBranch (R : Type*) [CommRing R] (m : ℕ)
    (f : treePart R (m + 1) →ₗ[R] treePart R (m + 2)) : Prop :=
  ∀ (D : JacobiDiagram (.twist 0) (Fin (m + 1))) (E : JacobiDiagram (.twist 0) (Fin (m + 2)))
    (hD : D ∈ pointTrees (m + 1)), D.IsBranchAddition E →
      (f ⟨_, Submodule.subset_span ⟨D, hD, rfl⟩⟩ : JacobiSpace R (.twist 0) (Fin (m + 2))) =
        Submodule.Quotient.mk (Finsupp.single E 1)

def addBranch (R : Type*) [CommRing R] (m : ℕ) : treePart R (m + 1) →ₗ[R] treePart R (m + 2) :=
  Classical.epsilon (IsAddBranch R m)

def circleTree (R : Type*) [Field R] [CharZero R] (k : ℕ) :
    JacobiSpace R (.twist 0) (Fin (k + 2)) :=
  ∑ τ : Equiv.Perm (Fin k),
    (treeCoeff τ : R) • Submodule.Quotient.mk (Finsupp.single (basisT τ) 1)

end JacobiSpace

namespace JacobiAlgebra

def placedTree (R : Type*) [Field R] [CharZero R] {m k : ℕ} (e : Fin (k + 2) → Fin m) :
    JacobiAlgebra R (Fin m) :=
  ∑ τ : Equiv.Perm (Fin k), (treeCoeff τ : R) •
    RingQuot.mkAlgHom R (AlgRel R (Fin m)) (FreeAlgebra.ι R (caterpillar (e ∘ treeLabels τ)))

/-- `T^n_m ∈ A(m)`: over the partitions of the `m` points into `n` blocks of two or more points,
the product of the trees `T_k` laid on the blocks in increasing order; it is `0` if `m < 2n`.

See more: le-murakami-ohtsuki p.18
See more: le-murakami-ohtsuki p.19
Convention: the source takes `n ≥ 1`. As a default outside that domain, `n = 0` gives `1` for `m = 0` and `0` otherwise. Only `m ≥ 0` is covered: for a negative `m` the source's value is `0`, and `A(m)` has no counterpart here.
-/
def circleForest (R : Type*) [Field R] [CharZero R] (n m : ℕ) : JacobiAlgebra R (Fin m) :=
  ∑ P ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin m)))).filter
      (fun P => P.parts.card = n ∧ ∀ B ∈ P.parts, 2 ≤ B.card),
    ∏ B ∈ P.parts, ∑ k ∈ Finset.range m,
      if h : B.card = k + 2 then placedTree R (B.orderEmbOfFin h) else 0

end JacobiAlgebra
