import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions
import Mathlib.Data.Fintype.EquivFin

/-!
# Connectedness of spaces of injective tuples

In an infinite space which stays preconnected when finitely many points are removed, the tuples of
distinct points form a preconnected space: a tuple is carried to one avoiding it by moving one
point at a time.
-/

open Set Function

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Tuples of distinct points form a preconnected set when the complements of finite sets are
preconnected. -/
theorem isPreconnected_injective_tuples [Infinite X]
    (hX : ∀ F : Set X, F.Finite → IsPreconnected Fᶜ) {ι : Type*} [Finite ι] :
    IsPreconnected {p : ι → X | Injective p} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set C : Set (ι → X) := {p | Injective p}
  have hstep : ∀ p ∈ C, ∀ (i : ι), ∀ x ∈ (p '' {i}ᶜ)ᶜ,
      connectedComponentIn C (update p i x) = connectedComponentIn C p := by
    intro p hp i x hx
    have hpre : IsPreconnected (update p i '' (p '' {i}ᶜ)ᶜ) :=
      (hX _ ((toFinite _).image p)).image _
        (Continuous.update (continuous_const (y := p)) i continuous_id).continuousOn
    have hsub : update p i '' (p '' {i}ᶜ)ᶜ ⊆ C := by
      rintro _ ⟨y, hy, rfl⟩ a b h
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb]
      · subst ha; rw [update_self, update_of_ne hb] at h
        exact absurd ⟨b, hb, h.symm⟩ hy
      · subst hb; rw [update_self, update_of_ne ha] at h
        exact absurd ⟨a, ha, h⟩ hy
      · rw [update_of_ne ha, update_of_ne hb] at h
        exact hp h
    have hpm : p ∈ update p i '' (p '' {i}ᶜ)ᶜ :=
      ⟨p i, fun ⟨b, hb, e⟩ => hb (hp e), update_eq_self i p⟩
    exact (connectedComponentIn_eq
      (hpre.subset_connectedComponentIn hpm hsub ⟨x, hx, rfl⟩)).symm
  have hreach : ∀ p ∈ C, ∀ z ∈ C, Disjoint (range p) (range z) →
      connectedComponentIn C z = connectedComponentIn C p := by
    intro p hp z hz hd
    have key : ∀ s : Finset ι, s.piecewise z p ∈ C ∧
        connectedComponentIn C (s.piecewise z p) = connectedComponentIn C p := by
      intro s
      have hinj : ∀ t : Finset ι, t.piecewise z p ∈ C := fun t a b h => by
        by_cases ha : a ∈ t <;> by_cases hb : b ∈ t <;> simp [ha, hb] at h
        · exact hz h
        · exact absurd ⟨a, h⟩ (disjoint_left.1 hd ⟨b, rfl⟩)
        · exact absurd ⟨b, h.symm⟩ (disjoint_left.1 hd ⟨a, rfl⟩)
        · exact hp h
      refine ⟨hinj s, ?_⟩
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.piecewise_insert, hstep _ (hinj s) i (z i) fun ⟨b, hb, e⟩ => ?_, ih]
        by_cases hs : b ∈ s <;> simp [hs] at e
        · exact hb (hz e)
        · exact disjoint_left.1 hd ⟨b, rfl⟩ ⟨i, e.symm⟩
    simpa using (key Finset.univ).2
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  obtain ⟨z, hz⟩ : ∃ z : ι → ↥(range p ∪ range q)ᶜ, Injective z := by
    have := ((finite_range p).union (finite_range q)).infinite_compl.to_subtype
    exact ⟨_, ((Fintype.equivFin ι).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding _))).injective⟩
  have hzC : (fun i => (z i : X)) ∈ C := Subtype.val_injective.comp hz
  have hdp : Disjoint (range p) (range fun i => (z i : X)) := disjoint_left.2 fun x hx ⟨i, e⟩ =>
    (z i).2 (.inl (by subst e; exact hx))
  have hdq : Disjoint (range q) (range fun i => (z i : X)) := disjoint_left.2 fun x hx ⟨i, e⟩ =>
    (z i).2 (.inr (by subst e; exact hx))
  refine ⟨connectedComponentIn C p, connectedComponentIn_subset _ _, mem_connectedComponentIn hp,
    ?_, isPreconnected_connectedComponentIn⟩
  rw [← hreach p hp _ hzC hdp, hreach q hq _ hzC hdq]
  exact mem_connectedComponentIn hq

end Canon
