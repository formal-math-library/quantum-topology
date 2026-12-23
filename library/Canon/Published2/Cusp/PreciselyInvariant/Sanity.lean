import Canon.Hyperbolic.CompactCore
import Canon.Published2.Cusp.PreciselyInvariant
import Mathlib.Algebra.Group.Action.End

/-!
# Tests of precisely invariant sets
-/

namespace Published2.PreciselyInvariantTests

open scoped Pointwise

/-! ### The quotient -/

variable {G X ι : Type*} [Group G] [MulAction G X] {J : ι → Subgroup G} {B : ι → Set X}

/-- An element of the group that moves a point of one of the sets into one of them belongs to the
subgroup of this set. -/
theorem eq_and_mem (h : IsPreciselyInvariant J B) {i j : ι} {g : G} {x : X} (hx : x ∈ B i)
    (hg : g • x ∈ B j) : i = j ∧ g ∈ J i := by
  have e : i = j := by
    by_contra hij
    exact Set.disjoint_left.1 (h.disjoint_smul_of_ne i j hij g) (Set.smul_mem_smul_set hx) hg
  subst e
  refine ⟨rfl, ?_⟩
  by_contra hgJ
  exact Set.disjoint_left.1 (h.disjoint_smul i g hgJ) (Set.smul_mem_smul_set hx) hg

/-- The quotient of a precisely invariant set by its subgroup is embedded in the quotient of the
space: two points of the set are equivalent under the group exactly if they are equivalent under
the subgroup. -/
theorem mem_orbit_iff (h : IsPreciselyInvariant J B) {i : ι} {x y : X} (hx : x ∈ B i)
    (hy : y ∈ B i) : y ∈ MulAction.orbit G x ↔ y ∈ MulAction.orbit (J i) x := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨⟨g, (eq_and_mem h hx hy).2⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩

/-- The subgroup of a nonempty set is its stabiliser. -/
theorem eq_stabilizer (h : IsPreciselyInvariant J B) {i : ι} (hi : (B i).Nonempty) :
    J i = MulAction.stabilizer G (B i) := by
  ext g
  refine ⟨h.smul_eq i g, fun hg => ?_⟩
  obtain ⟨x, hx⟩ := hi
  exact (eq_and_mem h hx (hg.subset (Set.smul_mem_smul_set hx))).2

/-! ### Finite examples -/

/-- One of three points is precisely invariant under the permutations that fix it. -/
theorem isPreciselyInvariant_singleton (x : Fin 3) :
    IsPreciselyInvariant (fun _ : Unit => MulAction.stabilizer (Equiv.Perm (Fin 3)) x)
      fun _ => {x} where
  smul_eq _ g hg := by rw [Set.smul_set_singleton, MulAction.mem_stabilizer_iff.1 hg]
  disjoint_smul _ g hg := by
    rw [Set.smul_set_singleton, Set.disjoint_singleton]
    exact hg
  disjoint_smul_of_ne _ _ h := absurd rfl h

/-- The subgroup may not be larger: a point is not precisely invariant under all permutations. -/
theorem not_isPreciselyInvariant_top :
    ¬ IsPreciselyInvariant (fun _ : Unit => (⊤ : Subgroup (Equiv.Perm (Fin 2))))
      fun _ => {(0 : Fin 2)} := by
  intro h
  have h1 := (h.smul_eq () (Equiv.swap 0 1) (Subgroup.mem_top _)).subset
    (Set.smul_mem_smul_set rfl)
  exact absurd h1 (by decide)

/-- Two points that a permutation exchanges are not precisely invariant as a family. -/
theorem not_isPreciselyInvariant_pair (J : Fin 2 → Subgroup (Equiv.Perm (Fin 2))) :
    ¬ IsPreciselyInvariant J fun i => {i} := fun h =>
  absurd (eq_and_mem h (i := 0) (j := 1) (g := Equiv.swap 0 1) (x := (0 : Fin 2)) rfl
    (by simp)).1 (by decide)

/-- Two of three points are not precisely invariant, as a permutation can keep one of them and
move the other. -/
theorem not_isPreciselyInvariant_overlap (J : Subgroup (Equiv.Perm (Fin 3))) :
    ¬ IsPreciselyInvariant (fun _ : Unit => J) fun _ => ({0, 1} : Set (Fin 3)) := by
  intro h
  have h1 : Equiv.swap 1 2 ∈ J :=
    (eq_and_mem h (i := ()) (j := ()) (g := Equiv.swap 1 2) (x := (0 : Fin 3)) (by simp)
      (by decide)).2
  have h2 := (h.smul_eq () _ h1).subset
    (Set.smul_mem_smul_set (show (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) from Or.inr rfl))
  exact absurd h2 (by decide)

/-! ### Horoballs -/

open Hyperbolic

/-- Disjoint embedded horoball neighbourhoods of the cusps of a hyperbolic manifold come from
horoballs that are precisely invariant under the groups of the cusps. -/
theorem isPreciselyInvariant_closedHoroball {X : Type*} [TopologicalSpace X]
    {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
    {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ} (h : B.IsHoroballSystem g) :
    IsPreciselyInvariant (fun i => Subgroup.closure {B.meridian i, B.longitude i})
      fun i => closedHoroball (g i) := by
  have hmem : ∀ i j (γ : S.Γ), ((γ • closedHoroball (g i)) ∩ closedHoroball (g j)).Nonempty →
      i = j ∧ γ ∈ Subgroup.closure {B.meridian i, B.longitude i} := by
    intro i j γ hγ
    obtain ⟨hij, hc⟩ := h.2.1 i j γ γ.2 hγ
    refine ⟨hij, ?_⟩
    have e := MonoidHom.map_closure S.Γ.subtype {B.meridian i, B.longitude i}
    rw [Set.image_pair] at e
    obtain ⟨δ, hδ, hδγ⟩ := Subgroup.mem_map.1 (e.symm ▸ hc)
    exact Subtype.ext hδγ ▸ hδ
  have hshift : ∀ i (γ : S.Γ) (a : ℂ), (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • p) =
      g i • UpperHalfSpace.shift a p) → γ • closedHoroball (g i) = closedHoroball (g i) := by
    intro i γ a ha
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨UpperHalfSpace.shift a p, hp, (ha p).symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨_, ⟨UpperHalfSpace.shift (-a) p, hp, rfl⟩, (ha _).trans ?_⟩
      simp only [UpperHalfSpace.shift, UpperHalfSpace.mk_z, neg_add_cancel_right]
      rfl
  refine ⟨fun i γ hγ => ?_, fun i γ hγ => ?_, fun i j hij γ => ?_⟩
  · obtain ⟨a, b, -, ha, hb⟩ := h.1 i
    refine (Subgroup.closure_le (MulAction.stabilizer S.Γ (closedHoroball (g i)))).2 ?_ hγ
    rintro _ (rfl | rfl)
    exacts [hshift i _ a ha, hshift i _ b hb]
  · exact Set.disjoint_iff_inter_eq_empty.2
      (Set.not_nonempty_iff_eq_empty.1 fun hne => hγ (hmem i i γ hne).2)
  · exact Set.disjoint_iff_inter_eq_empty.2
      (Set.not_nonempty_iff_eq_empty.1 fun hne => hij (hmem i j γ hne).1)

end Published2.PreciselyInvariantTests
