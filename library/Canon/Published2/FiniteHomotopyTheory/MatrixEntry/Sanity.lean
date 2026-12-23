/-
Tests for the matrix entries of the finite homotopy theories.
-/
import Canon.Published2.FiniteHomotopyTheory.MatrixEntry
import Canon.Topology.Homotopy.HomotopyCardinality.Sanity
import Canon.Lemmas.HomotopyFinite.Weight
import Mathlib.Topology.UnitInterval

/-!
# Tests for the matrix entries of the finite homotopy theories

* For a finite discrete target the entry is the number of the maps with the given boundary values.
* For such a target the cylinder has the entries of the identity matrix, and a component without
  ends multiplies all entries by the number of colours.
* A closed manifold, as a bordism with empty ends, has as entry the homotopy cardinality of the
  space of maps.
* The weights count the homotopy that is trivial on the outgoing end: for the classifying space of
  a group of order two, the point as a bordism from a point to nothing has the entry `1/2`, and as
  a bordism from nothing to a point it has the entry `1`.
-/

namespace Published2.FiniteHomotopyTheory.MatrixEntrySanity

open Topology

variable {M N W X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace W]
  [TopologicalSpace X]

/-- The space of maps from a compact space to a discrete one is discrete. -/
theorem discreteTopology_continuousMap [CompactSpace W] [DiscreteTopology X] :
    DiscreteTopology C(W, X) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun Φ => ?_
  have hfin : (Set.range Φ).Finite := (isCompact_range Φ.continuous).finite_of_discrete
  have h : ({Φ} : Set C(W, X)) =
      ⋂ x ∈ Set.range Φ, {Ψ : C(W, X) | Set.MapsTo Ψ (Φ ⁻¹' {x}) {x}} := by
    ext Ψ
    simp only [Set.mem_singleton_iff, Set.mem_iInter]
    refine ⟨fun h x _ w hw => h ▸ hw, fun h => ContinuousMap.ext fun w => ?_⟩
    exact h (Φ w) ⟨w, rfl⟩ rfl
  rw [h]
  exact hfin.isOpen_biInter fun x _ => ContinuousMap.isOpen_setOfPred_mapsTo
    ((isClosed_discrete {x}).preimage Φ.continuous).isCompact (isOpen_discrete {x})

/-- Homotopic maps to a discrete space are equal. -/
theorem homotopic_iff_eq [DiscreteTopology X] {f g : C(M, X)} : f.Homotopic g ↔ f = g := by
  refine ⟨fun ⟨H⟩ => ContinuousMap.ext fun a => ?_, fun h => h ▸ ContinuousMap.Homotopic.refl _⟩
  have h1 := PreconnectedSpace.constant (Y := X) (f := fun t : unitInterval => H (t, a))
    inferInstance (by fun_prop) (x := 0) (y := 1)
  simpa using h1

/-- The entry depends only on which maps are counted. -/
theorem homotopyCardinality_congr {p q : X → Prop} (h : ∀ x, p x ↔ q x) :
    homotopyCardinality {x // p x} = homotopyCardinality {x // q x} := by
  obtain rfl : p = q := funext fun x => propext (h x)
  rfl

/-- Homeomorphic spaces have the same homotopy cardinality. -/
theorem homotopyCardinality_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    homotopyCardinality X = homotopyCardinality Y := by
  rw [HomotopyFinite.homotopyCardinality_eq_weightSum,
    HomotopyFinite.homotopyCardinality_eq_weightSum]
  exact HomotopyFinite.weightSum_comp_pi0Map (HomotopyFinite.isPiBijective_homeomorph e)
    fun _ => (1 : ℚ)

/-- **Colourings.** For a discrete target the entry of a compact bordism is the number of the
locally constant maps with the given boundary values, if there are finitely many. -/
theorem matrixEntry_eq_card [CompactSpace W] [DiscreteTopology X] (i : C(M, W)) (j : C(N, W))
    (f : C(M, X)) (g : C(N, X)) [Finite {Φ : C(W, X) // Φ.comp i = f ∧ Φ.comp j = g}] :
    matrixEntry i j f g = Nat.card {Φ : C(W, X) // Φ.comp i = f ∧ Φ.comp j = g} := by
  have := discreteTopology_continuousMap (W := W) (X := X)
  rw [matrixEntry, homotopyCardinality_congr fun Φ => and_congr_left' homotopic_iff_eq]
  exact HomotopyCardinalitySanity.homotopyCardinality_of_discrete

open Classical in
/-- For a discrete target the cylinder has the entries of the identity matrix. -/
theorem matrixEntry_cylinder [CompactSpace M] [DiscreteTopology X] (f g : C(M, X)) :
    matrixEntry (W := M × unitInterval) ⟨fun a => (a, 0), by fun_prop⟩ ⟨fun a => (a, 1), by fun_prop⟩
      f g = if f = g then 1 else 0 := by
  have key : ∀ Φ : C(M × unitInterval, X), ∀ a t, Φ (a, t) = Φ (a, 1) := fun Φ a t =>
    PreconnectedSpace.constant (Y := X) (f := fun t : unitInterval => Φ (a, t)) inferInstance
      (by fun_prop)
  have hs : Subsingleton {Φ : C(M × unitInterval, X) // Φ.comp ⟨fun a => (a, 0), by fun_prop⟩ = f ∧
      Φ.comp ⟨fun a => (a, 1), by fun_prop⟩ = g} := by
    refine ⟨fun Φ Ψ => Subtype.ext (ContinuousMap.ext fun p => ?_)⟩
    obtain ⟨a, t⟩ := p
    rw [key Φ.1, key Ψ.1]
    exact (DFunLike.congr_fun Φ.2.2 a).trans (DFunLike.congr_fun Ψ.2.2 a).symm
  rw [matrixEntry_eq_card]
  split_ifs with h
  · subst h
    rw [Nat.card_eq_one_iff_unique.2 ⟨hs, ⟨⟨f.comp ContinuousMap.fst, rfl, rfl⟩⟩⟩, Nat.cast_one]
  · have : IsEmpty {Φ : C(M × unitInterval, X) // Φ.comp ⟨fun a => (a, 0), by fun_prop⟩ = f ∧
        Φ.comp ⟨fun a => (a, 1), by fun_prop⟩ = g} := by
      refine ⟨fun Φ => h (ContinuousMap.ext fun a => ?_)⟩
      exact (DFunLike.congr_fun Φ.2.1 a).symm.trans
        ((key Φ.1 a 0).trans (DFunLike.congr_fun Φ.2.2 a))
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- Three components, one with an incoming end, one with an outgoing end and one without ends: the
colour of the last is free. -/
theorem matrixEntry_three_components (n : ℕ) (f g : C(Unit, Fin n)) :
    matrixEntry (W := Fin 3) (.const Unit 0) (.const Unit 1) f g = n := by
  let e : {Φ : C(Fin 3, Fin n) // Φ.comp (.const Unit 0) = f ∧ Φ.comp (.const Unit 1) = g} ≃
      Fin n :=
    { toFun := fun Φ => Φ.1 2
      invFun := fun x => ⟨⟨![f (), g (), x], continuous_of_discreteTopology⟩, rfl, rfl⟩
      left_inv := fun Φ => by
        refine Subtype.ext (ContinuousMap.ext fun w => ?_)
        fin_cases w
        exacts [(DFunLike.congr_fun Φ.2.1 ()).symm, (DFunLike.congr_fun Φ.2.2 ()).symm, rfl]
      right_inv := fun _ => rfl }
  have := Finite.of_equiv _ e.symm
  rw [matrixEntry_eq_card, Nat.card_congr e, Nat.card_fin]

/-- A closed manifold has as entry the homotopy cardinality of the space of maps. -/
theorem matrixEntry_closed [IsEmpty M] [IsEmpty N] (i : C(M, W)) (j : C(N, W)) (f : C(M, X))
    (g : C(N, X)) : matrixEntry i j f g = homotopyCardinality C(W, X) := by
  have h : ∀ Φ : C(W, X), (Φ.comp i).Homotopic f ∧ Φ.comp j = g := fun Φ =>
    ⟨Subsingleton.elim (Φ.comp i) f ▸ ContinuousMap.Homotopic.refl _, Subsingleton.elim _ _⟩
  rw [matrixEntry, homotopyCardinality_congr (q := fun _ => True) fun Φ => iff_true_intro (h Φ)]
  exact homotopyCardinality_homeomorph (Homeomorph.Set.univ C(W, X))

/-- The point as a bordism from a point to nothing: the automorphisms count. -/
theorem matrixEntry_point_to_empty (i : C(Unit, Unit)) (j : C(Empty, Unit))
    (f : C(Unit, MilnorJoin.Base (Multiplicative (ZMod 2)))) (g) :
    matrixEntry i j f g = 1 / 2 := by
  have h : ∀ Φ : C(Unit, MilnorJoin.Base (Multiplicative (ZMod 2))),
      (Φ.comp i).Homotopic f ∧ Φ.comp j = g := fun Φ => by
    refine ⟨?_, Subsingleton.elim _ _⟩
    let γ := PathConnectedSpace.somePath (Φ ()) (f ())
    exact ⟨⟨⟨fun p => γ p.1, by fun_prop⟩, fun _ => γ.source, fun _ => γ.target⟩⟩
  rw [matrixEntry, homotopyCardinality_congr (q := fun _ => True) fun Φ => iff_true_intro (h Φ),
    ← HomotopyCardinalitySanity.homotopyCardinality_base_zmod_two.2]
  exact homotopyCardinality_homeomorph
    ((Homeomorph.Set.univ _).trans Homeomorph.continuousMapOfUnique.symm)

/-- The point as a bordism from nothing to a point: no homotopy is trivial on the outgoing end. -/
theorem matrixEntry_empty_to_point (i : C(Empty, Unit)) (g : C(Unit, X)) (f) :
    matrixEntry i (ContinuousMap.id Unit) f g = 1 := by
  have h : ∀ Φ : C(Unit, X), (Φ.comp i).Homotopic f ∧ Φ.comp (ContinuousMap.id Unit) = g ↔
      Φ = g := fun Φ =>
    ⟨fun h => h.2, fun h => ⟨Subsingleton.elim (Φ.comp i) f ▸ ContinuousMap.Homotopic.refl _, h⟩⟩
  rw [matrixEntry, homotopyCardinality_congr h, HomotopyCardinalitySanity.homotopyCardinality_of_discrete,
    Nat.card_unique, Nat.cast_one]

end Published2.FiniteHomotopyTheory.MatrixEntrySanity
