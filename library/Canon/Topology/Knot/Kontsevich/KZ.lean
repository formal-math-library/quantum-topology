import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

noncomputable section

open Function Set
open scoped Manifold

def TangleSkeleton.orientedVertical {m : ℕ} (up : Fin m → Bool) : TangleSkeleton where
  circles := 0
  arcs := m
  top := m
  bottom := m
  ends :=
    { toFun := fun p => if p.2 = up p.1 then .inl p.1 else .inr p.1
      invFun := Sum.elim (fun j => (j, up j)) fun j => (j, !up j)
      left_inv := fun ⟨j, b⟩ => by
        cases b <;> cases h : up j <;>
          simp only [h, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
            Bool.true_eq_false, Bool.not_true, Bool.not_false]
      right_inv := fun s => by
        rcases s with j | j <;> cases h : up j <;>
          simp only [h, ↓reduceIte, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true,
            Bool.true_eq_false, Bool.not_true, Bool.not_false] }

abbrev NamedKZDiagram {m : ℕ} (up : Fin m → Bool) : Type :=
  {D : JacobiDiagram (.orientedVertical up) Empty // D.IsBoundaryConnected}

def KZDiagram {m : ℕ} (up : Fin m → Bool) : Type :=
  Quotient ((JacobiDiagram.isoSetoid _ _).comap (Subtype.val : NamedKZDiagram up → _))

def KZDiagram.mk {m : ℕ} {up : Fin m → Bool} (D : NamedKZDiagram up) : KZDiagram up :=
  Quotient.mk _ D

def JacobiDiagram.IsStack {m : ℕ} {up : Fin m → Bool}
    (D E F : JacobiDiagram (.orientedVertical up) Empty) : Prop :=
  D.IsDisjUnion E F ∧ ∀ (a : Fin m) (s t : ℕ), HalfEdge.foot (.inr a) s ∈ D.ends →
    HalfEdge.foot (.inr a) t ∈ E.ends → if up a then t < s else s < t

inductive KZDiagram.Rel (R : Type*) [CommRing R] {m : ℕ} (up : Fin m → Bool) :
    FreeAlgebra R (NamedKZDiagram up) → FreeAlgebra R (NamedKZDiagram up) → Prop
  | stack {D E F : NamedKZDiagram up} : D.1.IsStack E.1 F.1 →
      KZDiagram.Rel R up (.ι R D * .ι R E) (.ι R F)
  | empty {D : NamedKZDiagram up} : D.1.ends = ∅ → KZDiagram.Rel R up (.ι R D) 1
  | relator {r : NamedKZDiagram up →₀ R} :
      JacobiDiagram.Relator R false (r.mapDomain Subtype.val) →
        KZDiagram.Rel R up (Finsupp.linearCombination R (FreeAlgebra.ι R) r) 0

abbrev KZAlgebra (R : Type*) [CommRing R] {m : ℕ} (up : Fin m → Bool) : Type _ :=
  RingQuot (KZDiagram.Rel R up)

def KZAlgebra.upDown (n : ℕ) : Fin (2 * n) → Bool := fun i => decide (i.val < n)

namespace KZAlgebra

variable (R : Type*) [CommRing R] {m : ℕ} (up : Fin m → Bool)

instance [TopologicalSpace R] : TopologicalSpace (KZAlgebra R up) := moduleTopology R _

def gradedPart (d : ℕ) : Submodule R (KZAlgebra R up) :=
  Submodule.span R ((fun D => RingQuot.mkAlgHom R _ (FreeAlgebra.ι R D)) ''
    {D : NamedKZDiagram up | D.1.degree = d})

variable {R up}

def chordDiagram (i j : Fin m) : NamedKZDiagram up :=
  ⟨{ ends := {.foot (.inr i) 0, .foot (.inr j) 1}
     pair := Equiv.swap (.foot (.inr i) 0) (.foot (.inr j) 1)
     pair_pair := Equiv.swap_apply_self _ _
     pair_eq_self := fun e => by
       rw [← not_iff_not, not_not, ← ne_eq, Equiv.swap_apply_ne_self_iff]
       simp only [ne_eq, JacobiDiagram.HalfEdge.foot.injEq, zero_ne_one, and_false,
         not_false_eq_true, true_and, Finset.mem_insert, Finset.mem_singleton]
     inner_mem := fun v k _ h => by
       simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, or_self] at h },
    fun e he => ⟨e, by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> rfl, .refl⟩⟩

variable (R) in
def chord (i j : Fin m) : KZAlgebra R up :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R (chordDiagram i j))

end KZAlgebra

def strandSign {m : ℕ} (up : Fin m → Bool) (i : Fin m) : ℂ := if up i then 1 else -1
