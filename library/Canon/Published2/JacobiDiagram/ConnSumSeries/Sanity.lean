import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Published2.JacobiDiagram.ConnSumSeries

/-!
# Tests for the connected sums of series of Jacobi diagrams

The connected sum of two diagrams, the product of the algebra of closed diagrams, the terms of low
degree, the connected sums along all the components for one and for two components, and a chord put
on one of two circles.
-/

namespace Published2.JacobiDiagram.ConnSumSeriesSanity

open Jacobi

/-- The series with the class of the diagram `D` as its only term. -/
noncomputable def diagramSeries (k : Type) [CommRing k] {S : Type} (κ : S → SiteKind) (D : TangleDiagram S) :
    GradedCompletion.space (TangleSpace.degreePart k κ) :=
  ⟨fun d => if d = D.degree then TangleSpace.of k κ D else 0, fun d => by
    dsimp only
    split_ifs with h
    · exact h ▸ TangleSpace.of_mem_degreePart k κ D
    · exact Submodule.zero_mem _⟩

variable (k : Type) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  {κ : S → SiteKind}

/-- The series of closed diagrams with the class of `D` as its only term. -/
noncomputable def closedSeries (D : TangleDiagram Unit) :
    GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle) :=
  GradedCompletion.ofHomogeneous _ D.degree ⟨_, TangleSpace.of_mem_degreePart k _ D⟩

/-- On two diagrams it is their connected sum. -/
theorem connSumSeries_diagramSeries {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) (D : TangleDiagram Unit)
    (E : TangleDiagram S) :
    connSumSeries k s hs (closedSeries k D) (diagramSeries k κ E) =
      diagramSeries k κ (TangleDiagram.unionAt s D E) := by
  refine Subtype.ext <| funext fun d => ?_
  have h (p : ℕ × ℕ) : TangleSpace.connSum k κ s hs
      (GradedCompletion.component _ p.1 (closedSeries k D)) ((diagramSeries k κ E).1 p.2) =
        if p = (D.degree, E.degree) then TangleSpace.of k κ (TangleDiagram.unionAt s D E)
        else 0 := by
    rw [closedSeries, GradedCompletion.component_ofHomogeneous]
    by_cases h1 : p.1 = D.degree <;> by_cases h2 : p.2 = E.degree <;>
      simp [diagramSeries, Prod.ext_iff, h1, h2]
  rw [connSumSeries_apply, Finset.sum_congr rfl fun p _ => h p, Finset.sum_ite_eq']
  simp only [Finset.mem_antidiagonal, diagramSeries, TangleDiagram.degree_unionAt, eq_comm]

/-- For one circle it is the product of the algebra of series of closed diagrams. -/
theorem connSumSeries_circle
    (a b : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) :
    (connSumSeries k () (Or.inr rfl) a ⟨fun d => GradedCompletion.component _ d b, b.2⟩).1 =
      fun d => GradedCompletion.component _ d (a * b) :=
  funext fun d => (GradedCompletion.component_mul d a b).symm

/-- The term of degree zero of the connected sum. -/
theorem connSumSeries_term_zero {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (x : GradedCompletion.space (TangleSpace.degreePart k κ)) :
    (connSumSeries k s hs a x).1 0 =
      TangleSpace.connSum k κ s hs (GradedCompletion.component _ 0 a) (x.1 0) := by
  rw [connSumSeries_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

/-- The term of degree one of the connected sum. -/
theorem connSumSeries_term_one {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (x : GradedCompletion.space (TangleSpace.degreePart k κ)) :
    (connSumSeries k s hs a x).1 1 =
      TangleSpace.connSum k κ s hs (GradedCompletion.component _ 0 a) (x.1 1) +
      TangleSpace.connSum k κ s hs (GradedCompletion.component _ 1 a) (x.1 0) := by
  rw [connSumSeries_apply, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
    Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton]
  rfl

/-- A chord put on one of two circles and a chord put on the other are different. -/
theorem connSumSeries_strut_ne [Nontrivial k] :
    connSumSeries k (κ := fun _ : Fin 2 => SiteKind.circle) 0 (Or.inr rfl)
        (closedSeries k SmallDiagram.strut) (diagramSeries k _ (TangleDiagram.empty (Fin 2))) ≠
      connSumSeries k (κ := fun _ : Fin 2 => SiteKind.circle) 1 (Or.inr rfl)
        (closedSeries k SmallDiagram.strut) (diagramSeries k _ (TangleDiagram.empty (Fin 2))) := by
  rw [connSumSeries_diagramSeries, connSumSeries_diagramSeries]
  intro h
  have hd (s : Fin 2) :
      1 = (TangleDiagram.unionAt s SmallDiagram.strut (TangleDiagram.empty (Fin 2))).degree := by
    rw [TangleDiagram.degree_unionAt, TangleDiagram.degree_empty]
    rfl
  have h1 := congrFun (congrArg Subtype.val h) 1
  simp only [diagramSeries, ← hd, if_true] at h1
  refine TangleSpace.of_ne_of_numLegs_ne k _ _ _ ?_ ?_ (fun h2 => ?_) h1
  · rfl
  · rfl
  · exact absurd (congrFun h2 0) (by decide)

variable {k} [Fintype S] (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle)

/-- The connected sums with a family of series of which all but one are `1` are the connected sum
along the remaining component. -/
theorem connSumAll_mulSingle (s : S)
    (a : GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle)) :
    connSumAll k hκ (Pi.mulSingle s a) = connSumSeries k s (hκ s) a :=
  MonoidHom.noncommPiCoprod_mulSingle (fun s => (connSumSeries k s (hκ s)).toMonoidHom) s a

/-- On a skeleton with two components it is the connected sum along the first after the one along
the second. -/
theorem connSumAll_two {κ : Fin 2 → SiteKind}
    (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (a : Fin 2 → GradedCompletion (TangleSpace.degreePart k fun _ : Unit => SiteKind.circle))
    (x : GradedCompletion.space (TangleSpace.degreePart k κ)) :
    connSumAll k hκ a x = connSumSeries k 0 (hκ 0) (a 0) (connSumSeries k 1 (hκ 1) (a 1) x) := by
  have h : a = Pi.mulSingle 0 (a 0) * Pi.mulSingle 1 (a 1) := by
    funext i
    fin_cases i <;> simp [Pi.mulSingle]
  rw [h, map_mul, connSumAll_mulSingle, connSumAll_mulSingle]
  simp [Module.End.mul_apply]

end Published2.JacobiDiagram.ConnSumSeriesSanity
