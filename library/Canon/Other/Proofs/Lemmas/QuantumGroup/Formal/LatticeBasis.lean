import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module

/-!
# Bases of lattices adapted to independent subspaces

Over a principal ideal domain `R` with fraction field `K`, finitely many vectors, each lying in one
of a family of independent subspaces of a `K`-vector space that they span, generate a lattice with
a basis of the same kind.
-/

open Module Submodule

namespace Canon

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {K : Type*} [Field K]
  [Algebra R K] [IsFractionRing R K] {V : Type*} [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V]

variable (R K) in
/-- A finite set spans over `R` the same module as a linearly independent finite family; when it
is a single non-zero vector, that vector occurs in the family. -/
lemma exists_linearIndependent_span_eq {G : Set V} (hG : G.Finite) :
    ∃ (n : ℕ) (β : Fin n → V), LinearIndependent K β ∧ span R (Set.range β) = span R G ∧
      ∀ x, x ≠ 0 → G = {x} → ∃ a, β a = x := by
  by_cases h : ∃ x, x ≠ 0 ∧ G = {x}
  · obtain ⟨x, hx, rfl⟩ := h
    refine ⟨1, fun _ => x, linearIndependent_unique_iff.2 hx, by rw [Set.range_const], ?_⟩
    rintro y - hy
    exact ⟨0, Set.singleton_injective hy⟩
  · have : Module.Finite R (span R G) := Module.Finite.span_of_finite R hG
    have : IsTorsionFree R V := by
      have : IsTorsionFree R K := inferInstance
      exact IsTorsionFree.trans K
    let e := Module.finBasis R (span R G)
    refine ⟨_, fun a => (e a : V), ?_, ?_, fun x hx hG => absurd ⟨x, hx, hG⟩ h⟩
    · rw [← LinearIndependent.iff_fractionRing (R := R)]
      exact e.linearIndependent.map' (span R G).subtype (ker_subtype _)
    · rw [Set.range_comp' Subtype.val e]
      refine (span_image (span R G).subtype (s := Set.range e)).trans ?_
      rw [e.span_eq, Submodule.map_top, range_subtype]

/-- The vectors of `G s` lie in the independent subspaces `W s` and span over `K`: there is a
basis with each member in some `W s` whose `R`-span is that of all the `G s`; a `G s` that is a
single non-zero vector contributes that vector. -/
theorem exists_basis_span_eq {ι : Type*} [Finite ι] (W : ι → Submodule K V) (hW : iSupIndep W)
    (G : ι → Set V) (hG : ∀ s, (G s).Finite) (hGW : ∀ s, G s ⊆ W s)
    (htop : span K (⋃ s, G s) = ⊤) :
    ∃ (n : ℕ) (b : Basis (Fin n) K V) (part : Fin n → ι), (∀ a, b a ∈ W (part a)) ∧
      span R (Set.range b) = span R (⋃ s, G s) ∧
      ∀ s x, x ≠ 0 → G s = {x} → ∃ a, b a = x := by
  have := Fintype.ofFinite ι
  choose n β hli hspan hsing using fun s => exists_linearIndependent_span_eq R K (hG s)
  have hβW : ∀ s a, β s a ∈ W s := fun s a => by
    have : β s a ∈ span R (G s) := hspan s ▸ subset_span ⟨a, rfl⟩
    exact span_le.2 (show G s ⊆ ((W s).restrictScalars R : Set V) from hGW s) this
  let γ : (Σ s, Fin (n s)) → V := fun x => β x.1 x.2
  have hγli : LinearIndependent K γ := by
    refine linearIndependent_iUnion_finite hli fun s t _ hs => (hW s).mono ?_ ?_
    · exact span_le.2 (Set.range_subset_iff.2 (hβW s))
    · refine iSup₂_le fun u hu => (span_le.2 (Set.range_subset_iff.2 (hβW u))).trans ?_
      exact le_iSup₂_of_le u (fun e => hs (e ▸ hu)) le_rfl
  have hγR : span R (Set.range γ) = span R (⋃ s, G s) := by
    rw [show Set.range γ = ⋃ s, Set.range (β s) by ext; simp [γ], span_iUnion, span_iUnion]
    exact iSup_congr hspan
  have hγK : ⊤ ≤ span K (Set.range γ) := by
    rw [← htop, ← span_span_of_tower R K (Set.range γ), hγR, span_span_of_tower]
  let e := (Fintype.equivFin (Σ s, Fin (n s))).symm
  refine ⟨_, (Basis.mk hγli hγK).reindex e.symm, fun a => (e a).1, fun a => ?_, ?_, ?_⟩
  · simpa [γ] using hβW _ _
  · rw [Basis.range_reindex, Basis.coe_mk, hγR]
  · intro s x hx hs
    obtain ⟨a, ha⟩ := hsing s x hx hs
    refine ⟨e.symm ⟨s, a⟩, ?_⟩
    rw [Basis.reindex_apply, Equiv.symm_symm, Basis.mk_apply, e.apply_symm_apply]
    exact ha

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] in
/-- The coordinates of a vector of the lattice of a basis come from `R`. -/
lemma repr_mem_range_algebraMap {ι : Type*} [Fintype ι] (b : Basis ι K V) {x : V}
    (hx : x ∈ span R (Set.range b)) (a : ι) : ∃ r : R, algebraMap R K r = b.repr x a := by
  classical
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun R).1 hx
  refine ⟨c a, ?_⟩
  rw [Finset.sum_congr rfl fun j _ => (algebraMap_smul K (c j) (b j)).symm,
    b.repr_sum_self]

end Canon
