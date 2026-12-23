import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Relation

structure GridDiagram (n : ℕ) where
  O : Equiv.Perm (Fin n)
  X : Equiv.Perm (Fin n)
  ne : ∀ i, O i ≠ X i

namespace GridDiagram

variable {n : ℕ}

def next (G : GridDiagram n) : Equiv.Perm (Fin n) :=
  G.O.trans G.X.symm

def Component (G : GridDiagram n) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid G.next)

def componentOf (G : GridDiagram n) (i : Fin n) : G.Component :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid G.next) i

instance instDecidableEqComponent (G : GridDiagram n) : DecidableEq G.Component :=
  @Quotient.decidableEq _ _ fun a b => inferInstanceAs (Decidable (G.next.SameCycle a b))

instance instFintypeComponent (G : GridDiagram n) : Fintype G.Component :=
  @Quotient.fintype _ _ _ fun a b => inferInstanceAs (Decidable (G.next.SameCycle a b))

def columns (G : GridDiagram n) : G.Component → Finset (Fin n) :=
  Quotient.lift (fun i => Finset.univ.filter (G.next.SameCycle i))
    (fun _ _ (h : G.next.SameCycle _ _) => Finset.filter_congr fun _ _ => ⟨h.symm.trans, h.trans⟩)

def oMarkings (G : GridDiagram n) (c : G.Component) : Finset (Fin n × Fin n) :=
  (G.columns c).image fun i => (i, G.O i)

def xMarkings (G : GridDiagram n) (c : G.Component) : Finset (Fin n × Fin n) :=
  (G.columns c).image fun i => (i, G.X i)

def rotateColumns (G : GridDiagram n) : GridDiagram n where
  O := (finRotate n).symm.trans G.O
  X := (finRotate n).symm.trans G.X
  ne _ := G.ne _

def rotateRows (G : GridDiagram n) : GridDiagram n where
  O := G.O.trans (finRotate n)
  X := G.X.trans (finRotate n)
  ne i h := G.ne i ((finRotate n).injective h)

def transpose (G : GridDiagram n) : GridDiagram n where
  O := G.O.symm
  X := G.X.symm
  ne r h := G.ne (G.O.symm r) (by rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply])

def ColumnsCommute {m : ℕ} (G : GridDiagram (m + 1)) (c : Fin m) : Prop :=
  G.O c.succ ≠ G.X c.castSucc ∧ G.X c.succ ≠ G.O c.castSucc ∧
    ((min (G.O c.castSucc) (G.X c.castSucc) < G.O c.succ ∧
        G.O c.succ < max (G.O c.castSucc) (G.X c.castSucc)) ↔
      (min (G.O c.castSucc) (G.X c.castSucc) < G.X c.succ ∧
        G.X c.succ < max (G.O c.castSucc) (G.X c.castSucc)))

def commuteColumns {m : ℕ} (G : GridDiagram (m + 1)) (c : Fin m) : GridDiagram (m + 1) where
  O := (Equiv.swap c.castSucc c.succ).trans G.O
  X := (Equiv.swap c.castSucc c.succ).trans G.X
  ne _ := G.ne _

def IsStabilization (G : GridDiagram n) (H : GridDiagram (n + 1)) (r : Fin n) (c : Fin (n + 1)) :
    Prop :=
  (∀ i, G.O i ≠ r → H.O (c.succAbove i) = r.succ.succAbove (G.O i)) ∧
  (∀ i, G.X i ≠ r → H.X (c.succAbove i) = r.succ.succAbove (G.X i)) ∧
  ({H.O (c.succAbove (G.O.symm r)), H.X (c.succAbove (G.X.symm r))} : Finset (Fin (n + 1))) =
    {r.castSucc, r.succ} ∧
  H.O c = H.X (c.succAbove (G.X.symm r)) ∧ H.X c = H.O (c.succAbove (G.O.symm r))

inductive Move : (Σ n, GridDiagram n) → (Σ n, GridDiagram n) → Prop
  | rotateColumns {n : ℕ} (G : GridDiagram n) : Move ⟨n, G⟩ ⟨n, G.rotateColumns⟩
  | rotateRows {n : ℕ} (G : GridDiagram n) : Move ⟨n, G⟩ ⟨n, G.rotateRows⟩
  | commuteColumns {m : ℕ} (G : GridDiagram (m + 1)) (c : Fin m) (h : G.ColumnsCommute c) :
      Move ⟨m + 1, G⟩ ⟨m + 1, G.commuteColumns c⟩
  | commuteRows {m : ℕ} (G : GridDiagram (m + 1)) (c : Fin m) (h : G.transpose.ColumnsCommute c) :
      Move ⟨m + 1, G⟩ ⟨m + 1, (G.transpose.commuteColumns c).transpose⟩
  | stabilize {n : ℕ} (G : GridDiagram n) (H : GridDiagram (n + 1)) (r : Fin n) (c : Fin (n + 1))
      (h : G.IsStabilization H r c) : Move ⟨n, G⟩ ⟨n + 1, H⟩

def Equivalent : (Σ n, GridDiagram n) → (Σ n, GridDiagram n) → Prop :=
  Relation.EqvGen Move

end GridDiagram
