import Canon.Other.Proofs.Lemmas.Manifold.DisjointUnionProduct
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence
import Canon.Other.Proofs.QuantumInvariant.RTInvariant.DisjointUnion

/-!
# Values on manifolds that need not be connected

The Reshetikhin–Turaev values of disjoint unions are determined by those of connected manifolds:
if every connected manifold has a value by surgery, and these values agree along
orientation-preserving homeomorphisms, then every manifold has exactly one multiplicative value.

## Main results

* `IsMultiplicativeReshetikhinTuraevValue.exists_of_connected`: existence.
* `IsMultiplicativeReshetikhinTuraevValue.unique`: uniqueness.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open CategoryTheory MonoidalCategory ClosedOrientedManifold

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [∀ s : SimpleClass C, HasScalarEnd_o k s.rep]
  [Finite (SimpleClass C)] [IsModularCategory k C] {D : k}

/-- A manifold with a value by surgery is connected. -/
theorem IsReshetikhinTuraevValue.connectedSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {y : k} (h : IsReshetikhinTuraevValue k C D o y) :
    ConnectedSpace M := by
  obtain ⟨-, L, _, _, _, hL, -⟩ := h
  exact hL.connectedSpace

/-- A manifold with a value by surgery is not empty. -/
theorem IsReshetikhinTuraevValue.nonempty {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {y : k} (h : IsReshetikhinTuraevValue k C D o y) :
    Nonempty M :=
  h.connectedSpace.toNonempty

namespace IsMultiplicativeReshetikhinTuraevValue

/-- The values are invariant under orientation-preserving homeomorphisms. -/
theorem of_areOrientedHomeomorphic {M M' : ClosedOrientedManifold 3} {x : k}
    (h : IsMultiplicativeReshetikhinTuraevValue k C D M x)
    (e : AreOrientedHomeomorphic M.orientation M'.orientation) :
    IsMultiplicativeReshetikhinTuraevValue k C D M' x := by
  obtain ⟨hD, n, N, y, hM, hN, rfl⟩ := h
  exact ⟨hD, n, N, y, hM.trans e, hN, rfl⟩

/-- A value given by surgery is a value. -/
theorem of_isValue {M : ClosedOrientedManifold 3} {x : k}
    (h : IsReshetikhinTuraevValue k C D M.orientation x) :
    IsMultiplicativeReshetikhinTuraevValue k C D M x :=
  ⟨h.1, 1, fun _ => M, fun _ => x, AreOrientedHomeomorphic.disjointUnion_empty M, fun _ => h,
    by simp⟩

/-- An empty manifold has the value `1`. -/
theorem of_isEmpty (hD : D ^ 2 = sphericalDim k C) (M : ClosedOrientedManifold 3)
    [IsEmpty M.carrier] : IsMultiplicativeReshetikhinTuraevValue k C D M 1 :=
  have he : IsEmpty (ClosedOrientedManifold.empty 3).carrier := inferInstanceAs (IsEmpty Empty)
  ⟨hD, 0, Fin.elim0, Fin.elim0,
    ⟨Homeomorph.empty (X := (ClosedOrientedManifold.empty 3).carrier),
      ⟨(Homeomorph.empty (X := (ClosedOrientedManifold.empty 3).carrier)).continuous,
        fun p _ => he.elim p⟩⟩,
    fun i => i.elim0, by simp⟩

/-- An empty manifold has no value other than `1`. -/
theorem eq_one_of_isEmpty {M : ClosedOrientedManifold 3} [IsEmpty M.carrier] {x : k}
    (h : IsMultiplicativeReshetikhinTuraevValue k C D M x) : x = 1 := by
  obtain ⟨-, n, N, y, ⟨f, -⟩, hN, rfl⟩ := h
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨p⟩ := (hN 0).nonempty
    rw [List.ofFn_succ, List.foldr_cons] at f
    exact isEmptyElim (f (Sum.inl p))

/-- A value by surgery and a value have their product as a value of the disjoint union. -/
theorem disjointUnion {Y Z : ClosedOrientedManifold 3} {y z : k}
    (hy : IsReshetikhinTuraevValue k C D Y.orientation y)
    (hz : IsMultiplicativeReshetikhinTuraevValue k C D Z z) :
    IsMultiplicativeReshetikhinTuraevValue k C D (Y.disjointUnion Z) (y * z) := by
  obtain ⟨hD, n, N, v, hZ, hN, rfl⟩ := hz
  let N' : Fin (n + 1) → ClosedOrientedManifold 3 := Fin.cons Y N
  refine ⟨hD, n + 1, N', Fin.cons y v, ?_, ?_, by simp [Fin.prod_univ_succ]⟩
  · have hN' : (List.ofFn N').foldr ClosedOrientedManifold.disjointUnion (empty 3) =
        Y.disjointUnion ((List.ofFn N).foldr ClosedOrientedManifold.disjointUnion (empty 3)) := by
      simp [N', List.ofFn_succ]
    have key : ∀ P : ClosedOrientedManifold 3,
        P = Y.disjointUnion ((List.ofFn N).foldr ClosedOrientedManifold.disjointUnion (empty 3)) →
          AreOrientedHomeomorphic P.orientation (Y.disjointUnion Z).orientation := by
      rintro _ rfl
      exact (AreOrientedHomeomorphic.refl Y.orientation).disjointUnion hZ
    exact key _ hN'
  · exact Fin.cases hy hN

/-- If every connected manifold is orientation-preservingly homeomorphic to one with a value by
surgery, then every manifold has a value. -/
theorem exists_of_connected (hD : D ^ 2 = sphericalDim k C)
    (hex : ∀ Y : ClosedOrientedManifold 3, ConnectedSpace Y.carrier →
      ∃ (N : ClosedOrientedManifold 3) (y : k),
        AreOrientedHomeomorphic N.orientation Y.orientation ∧
          IsReshetikhinTuraevValue k C D N.orientation y)
    (M : ClosedOrientedManifold 3) :
    ∃ x, IsMultiplicativeReshetikhinTuraevValue k C D M x := by
  obtain ⟨n, N, hN, hc⟩ := exists_disjointUnion_connected M
  choose N' y hN' hy using fun i => hex (N i) (hc i)
  exact ⟨_, hD, n, N', y, (areOrientedHomeomorphic_foldr hN').trans hN, hy, rfl⟩

/-- If orientation-preservingly homeomorphic manifolds have equal values by surgery, then no
manifold has two values, so the choice of summands and presentations is immaterial. -/
theorem unique (hU : ∀ (N N' : ClosedOrientedManifold 3) (y y' : k),
      AreOrientedHomeomorphic N.orientation N'.orientation →
      IsReshetikhinTuraevValue k C D N.orientation y →
      IsReshetikhinTuraevValue k C D N'.orientation y' → y = y')
    {M : ClosedOrientedManifold 3} {x x' : k}
    (h : IsMultiplicativeReshetikhinTuraevValue k C D M x)
    (h' : IsMultiplicativeReshetikhinTuraevValue k C D M x') : x = x' := by
  obtain ⟨-, n, N, y, hM, hN, rfl⟩ := h
  obtain ⟨-, n', N', y', hM', hN', rfl⟩ := h'
  exact prod_eq_of_disjointUnion
    (P := fun N y => IsReshetikhinTuraevValue k C D N.orientation y)
    (fun h => h.connectedSpace) hU (hM.trans hM'.symm) hN hN'

end IsMultiplicativeReshetikhinTuraevValue

end Canon

end
