/-
The mapping class group of a closed surface of genus three or more is perfect.
-/
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Surface.Wajnryb.Proofs.HomeoConjugation
import Canon.Surface.Wajnryb.Proofs.Relations.ModelPresentation
import Canon.Surface.Wajnryb.Proofs.Stabiliser.ModelGeneration
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Perfectness of the mapping class group

On the standard surface of genus three or more the twists about Humphries' curves generate, they
satisfy the braid relations of that configuration and the lantern relation. In a commutative
quotient the braid relations make them equal and the lantern relation equates the third power of
their common value with the fourth, so the quotient is trivial. Every closed oriented surface of
that genus is diffeomorphic to the standard one, orientation preserved, and so has the same group.
Completeness of Wajnryb's relations plays no part.

## Main results

* `Surface.Wajnryb.Relations.map_eq_one`: such generators die in every commutative quotient.
* `Surface.ClosedOriented.commutator_homeoMod_eq_top`: perfectness, for homeomorphisms.
* `Surface.ClosedOriented.commutator_mod_eq_top`: perfectness, for diffeomorphisms.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace Wajnryb

variable {G A : Type*} [Group G] [CommGroup A] {g : ℕ} {x : ℕ → G}

/-- A homomorphism to a commutative group sends two elements that braid to one element. -/
theorem map_eq_of_braid (f : G →* A) {a b : G} (h : a * b * a = b * a * b) : f a = f b := by
  have h := congrArg f h
  rw [map_mul, map_mul, map_mul, map_mul, mul_comm (f b) (f a)] at h
  exact mul_left_cancel h

/-- Wajnryb's relations kill the generators in every commutative quotient. -/
theorem Relations.map_eq_one (R : Relations g x) (f : G →* A) {n : ℕ} (hn : n ≤ 2 * g) :
    f (x n) = 1 := by
  have hchain : ∀ k, 1 ≤ k → k ≤ 2 * g → f (x k) = f (x 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ k hk ih =>
      exact fun hk' => (map_eq_of_braid f (R.braid k hk hk')).symm.trans (ih (by omega))
  have hg := R.three_le
  have h0 : f (x 0) = f (x 1) :=
    (map_eq_of_braid f R.braid_zero).trans (hchain 4 (by omega) (by omega))
  have hword : ∀ k, f (lanternWord x k) = f (x 1) := fun k => by
    fin_cases k <;> simp [lanternWord, mul_inv_cancel_comm, h0]
  have hl := congrArg f R.lantern
  simp only [map_mul, hword, h0, hchain 3 (by omega) (by omega),
    hchain 5 (by omega) (by omega)] at hl
  have h1 : f (x 1) = 1 := left_eq_mul.1 hl
  rcases Nat.eq_zero_or_pos n with rfl | h
  · exact h0.trans h1
  · exact (hchain n h hn).trans h1

end Wajnryb

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- On the standard surface of genus three or more every homomorphism from the mapping class
group to a commutative group is trivial. -/
theorem standard_hom_eq_one (hg : 3 ≤ g) {A : Type*} [CommGroup A]
    (f : HomeoMod (Canon.StandardSurface.leftOrientation g)
      (∅ : Set (Canon.HandlebodyProfile.Surface g)) →* A) : f = 1 := by
  obtain ⟨D⟩ := Canon.StandardSurface.exists_twistPairs (g := g) (by omega)
  refine MonoidHom.eq_of_eqOn_dense (Canon.StandardSurface.closure_twists_stdCurve_eq_top
    (T := fun i : Fin (2 * g + 1) => D.twist i) (by omega)
    fun i => D.isLeftDehnTwist i (by omega)) ?_
  rintro _ ⟨i, rfl⟩
  exact (D.relations hg).map_eq_one f (by omega)

/-- **Powell's theorem.** In genus three and more the mapping class group of a closed oriented
surface is perfect. -/
theorem ClosedOriented.commutator_homeoMod_eq_top (Sg : ClosedOriented S g) (hg : 3 ≤ g) :
    commutator (HomeoMod Sg.orientation (∅ : Set S)) = ⊤ := by
  obtain ⟨Φ, hΦ⟩ := (Canon.StandardSurface.closedOriented g).exists_diffeomorph_preserves Sg
  set E := homeoModEquiv (h := Φ.toHomeomorph)
    (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => Φ.mdifferentiable (by simp) x) fun x _ => hΦ x)
  have h : Abelianization.of.comp E.toMonoidHom = 1 := standard_hom_eq_one hg _
  rw [← Abelianization.ker_of, eq_top_iff]
  intro x _
  obtain ⟨y, rfl⟩ := E.surjective x
  exact DFunLike.congr_fun h y

/-- In genus three and more the group of diffeomorphisms modulo smooth isotopy of a closed
oriented surface is perfect. -/
theorem ClosedOriented.commutator_mod_eq_top (Sg : ClosedOriented S g) (hg : 3 ≤ g) :
    commutator (Mod Sg.orientation (∅ : Set S)) = ⊤ := by
  obtain ⟨hinj, hsurj⟩ := Sg.bijective_toHomeoMod (g := g) (by omega)
  apply Subgroup.map_injective hinj
  rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hsurj,
    ← commutator_def, Sg.commutator_homeoMod_eq_top hg]

end Surface

end
