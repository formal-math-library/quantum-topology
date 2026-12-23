/-
Residual finiteness of orientable surface groups.
-/
import Canon.Other.Proofs.Lemmas.GroupTheory.SurfaceGroupPairs
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Orientable surface groups are residually finite

A free group embeds into integral matrices of determinant one, so finite quotients separate it, and
an orientable surface group is separated by homomorphisms to a free group.

* `NormalSurfaces.Conjugacy.residuallyFinite_of_separated`: homomorphisms to finite groups that
  separate the identity give residual finiteness.
* `NormalSurfaces.Conjugacy.residuallyFinite_orientableWord`: orientable surface groups are
  residually finite.
-/

namespace NormalSurfaces.Conjugacy

/-- Homomorphisms to finite groups that separate the identity give residual finiteness. -/
theorem residuallyFinite_of_separated {G : Type*} [Group G]
    (h : ∀ w : G, w ≠ 1 → ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : G →* H), f w ≠ 1) :
    Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_forall_finiteIndexNormalSubgroup]
  intro w hw
  by_contra hne
  obtain ⟨H, _, _, f, hf⟩ := h w hne
  exact hf (MonoidHom.mem_ker.1 (hw (FiniteIndexNormalSubgroup.ofSubgroup f.ker)))

/-- Finite groups separate a free group on a countable type. -/
theorem separated_freeGroup {α : Type*} [Countable α] {w : FreeGroup α} (hw : w ≠ 1) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : FreeGroup α →* H), f w ≠ 1 := by
  obtain ⟨n, hn, p, hp⟩ := Canon.exists_hom_finite_ne_one hw
  exact ⟨_, inferInstance, Finite.of_fintype _, p, hp⟩

open Canon in
/-- Orientable surface groups are residually finite. -/
theorem residuallyFinite_orientableWord (g : ℕ) :
    Group.ResiduallyFinite (PresentedGroup {SurfaceWord.orientableWord g}) :=
  residuallyFinite_of_separated fun _ hw => by
    obtain ⟨f, hf⟩ := SurfaceWord.exists_hom_freeGroup_orientableWord g hw
    obtain ⟨H, _, _, p, hp⟩ := separated_freeGroup hf
    exact ⟨H, inferInstance, inferInstance, p.comp f, hp⟩

end NormalSurfaces.Conjugacy
