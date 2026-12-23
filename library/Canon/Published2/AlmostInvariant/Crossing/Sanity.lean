import Canon.Lemmas.Links2.AlmostInvariant.Crossing
import Canon.Lemmas.Links2.AlmostInvariant.LastPlace
import Canon.Published2.AlmostInvariant.Crossing
import Canon.Published2.AlmostInvariant.Nontrivial.Sanity
import Canon.Published3.GroupTheory.Wall

/-!
# Tests for crossing almost invariant sets

On the group itself, sets over `H` and `K` cross exactly if each of their four corners has an
infinite image in the quotient of the group by `H`. Crossing is symmetric, and a set may be replaced
by its complement or by a translate of both. In the group of the integral translations of the plane,
a vertical and a horizontal half-plane cross, and two vertical ones do not. Two almost invariant
sets of integers may meet in all four corners and still not cross, because two of the corners are
finite.
-/

namespace Published2.AlmostInvariant.CrossingSanity

open Set
open RelativeEnds RelativeEnds.HFiniteSanity
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] {H K : Subgroup G} {A B : Set X}

/-- **The definition on the group itself**: of two nontrivial almost invariant subsets over `H` and
`K`, each of the four corners has an infinite image in the set of right cosets of `H`. -/
theorem crosses_iff_infinite_image {A B : Set G} (hA : IsNontrivial H A) (hB : IsNontrivial K B) :
    Crosses H K A B ↔ ∀ C ∈ ({A ∩ B, A ∩ Bᶜ, Aᶜ ∩ B, Aᶜ ∩ Bᶜ} : Set (Set G)),
      (Quotient.mk (QuotientGroup.rightRel H) '' C).Infinite := by
  have e (C : Set G) : {g : G | g • (1 : G) ∈ C} = C := by simp
  simp only [crosses_iff hA hB 1, e, isHFinite_iff_finite_image, mem_insert_iff, mem_singleton_iff,
    forall_eq_or_imp, forall_eq, Set.Infinite, compl_union, sdiff_eq, inter_comm B]

/-- Crossing is symmetric. -/
theorem crosses_comm : Crosses H K A B ↔ Crosses K H B A :=
  ⟨Crosses.symm, Crosses.symm⟩

/-- **The subgroups do not matter**: sets that are nontrivial over other subgroups as well cross
over these, too. -/
theorem crosses_iff_of_isNontrivial {H' K' : Subgroup G} (hA : IsNontrivial H A)
    (hA' : IsNontrivial H' A) (hB : IsNontrivial K B) (hB' : IsNontrivial K' B) :
    Crosses H K A B ↔ Crosses H' K' A B :=
  ⟨fun h => h.of_isNontrivial hA' hB', fun h => h.of_isNontrivial hA hB⟩

/-- A set may be replaced by its complement. -/
theorem crosses_compl_left : Crosses H K Aᶜ B ↔ Crosses H K A B :=
  ⟨fun h => compl_compl A ▸ h.compl_left, Crosses.compl_left⟩

/-- Both sets may be translated, with the conjugate subgroups. -/
theorem crosses_smul_iff (g : G) :
    Crosses (H.map (MulAut.conj g).toMonoidHom) (K.map (MulAut.conj g).toMonoidHom) (g • A)
      (g • B) ↔ Crosses H K A B := by
  refine ⟨fun h => ?_, fun h => h.smul g⟩
  have e (L : Subgroup G) :
      (L.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = L := by
    ext k
    simp [Subgroup.mem_map, mul_assoc]
  have h' := h.smul g⁻¹
  rwa [e, e, inv_smul_smul, inv_smul_smul] at h'

/-- Crossing sets are half-spaces of crossing walls: none of their four corners is empty. -/
theorem wallsCross_of_crosses (h : Crosses H K A B) : Published3.WallsCross A B :=
  h.wallsCross

/-- **Crossing half-planes.** In the plane, a vertical half-plane and a horizontal one cross, over
the groups of the translations along their edges. -/
theorem crosses_halfPlane (k l : ℤ) :
    Crosses (AddMonoidHom.fst ℤ ℤ).toMultiplicative.ker (AddMonoidHom.snd ℤ ℤ).toMultiplicative.ker
      {p : ℤ × ℤ | k ≤ p.1} {p : ℤ × ℤ | l ≤ p.2} :=
  crosses_fst_snd k l

/-- Two vertical half-planes do not cross, over any subgroups. -/
theorem not_crosses_parallel (H K : Subgroup (Multiplicative (ℤ × ℤ))) (k l : ℤ) :
    ¬ Crosses H K {p : ℤ × ℤ | k ≤ p.1} {p : ℤ × ℤ | l ≤ p.1} :=
  not_crosses_fst_fst H K k l

/-- A half-plane does not cross a line, which is not a nontrivial almost invariant set over any
subgroup. -/
theorem not_crosses_line (H K : Subgroup (Multiplicative (ℤ × ℤ))) :
    ¬ Crosses H K {p : ℤ × ℤ | 0 ≤ p.1} {p : ℤ × ℤ | p.2 = 0} := by
  rintro ⟨-, hB, -⟩
  refine hB.not_isHFinite 0 ((hB.isHFinite 0 (0, 1)).mono fun g hg => ⟨hg, fun h => ?_⟩)
  have h₁ : g.toAdd.2 + 0 = 0 := hg
  have h₂ : g.toAdd.2 + 1 = 0 := h
  omega

/-- **The subgroups have to fit.** The half-planes that cross over the translations along their
edges do not cross over the trivial group, over which they are not almost invariant. -/
theorem not_crosses_bot :
    ¬ Crosses (⊥ : Subgroup (Multiplicative (ℤ × ℤ))) (AddMonoidHom.snd ℤ ℤ).toMultiplicative.ker
      {p : ℤ × ℤ | 0 ≤ p.1} {p : ℤ × ℤ | 0 ≤ p.2} := by
  rintro ⟨hA, -, -⟩
  refine infinite_range_of_injective (f := fun n : ℕ => Multiplicative.ofAdd ((0 : ℤ), (n : ℤ)))
    (fun m n h => by simpa using h) ((isHFinite_bot.1 (hA.isHFinite 0 (-1, 0))).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨show (0 : ℤ) ≤ 0 + 0 by simp, show ¬ (0 : ℤ) ≤ 0 + -1 by simp⟩

/-- **Three large corners are not enough.** In the group of the finite sequences of zeros and ones,
take the sequences whose last one is not at a place divisible by three, and those for which the
place does not leave the remainder one. They meet in infinitely many sequences, and each has
infinitely many outside the other, but together they are everything, and so they do not cross. -/
theorem not_crosses_lastPlace :
    ¬ Crosses (⊥ : Subgroup (Multiplicative (ℕ →₀ ZMod 2))) ⊥
      {f : ℕ →₀ ZMod 2 | lastPlace f % 3 ≠ 0} {f : ℕ →₀ ZMod 2 | lastPlace f % 3 ≠ 1} := by
  intro h
  obtain ⟨f, hf⟩ := (wallsCross_of_crosses h).2.2.2
  simp only [mem_inter_iff, mem_compl_iff, mem_ofPred, not_not] at hf
  omega

/-- **Inessential intersections do not count.** The sets `{0, 1, 2, …}` and `{-1, 1, 2, …}` of
integers are nontrivial almost invariant sets over the trivial group. None of their four corners is
empty, but two of them have one element only, and so the sets do not cross. -/
theorem not_crosses_inessential :
    IsNontrivial (⊥ : Subgroup (Multiplicative ℤ)) (Ici (0 : ℤ)) ∧
      IsNontrivial (⊥ : Subgroup (Multiplicative ℤ)) (insert (-1) (Ici 1) : Set ℤ) ∧
      Published3.WallsCross (Ici 0) (insert (-1) (Ici 1) : Set ℤ) ∧
      ∀ H K : Subgroup (Multiplicative ℤ), ¬ Crosses H K (Ici 0) (insert (-1) (Ici 1) : Set ℤ) := by
  have h₀ : (Ici 1 : Set ℤ) ⊆ Ici 0 ∧ (Ici 0 : Set ℤ) ⊆ Ici (-1) := by simp
  have h₁ : (Ici 1 : Set ℤ) ⊆ insert (-1) (Ici 1) := subset_insert _ _
  have h₂ : (insert (-1) (Ici 1) : Set ℤ) ⊆ Ici (-1) := by simp [insert_subset_iff]
  exact ⟨isNontrivial_of_subset h₀.1 h₀.2, isNontrivial_of_subset h₁ h₂,
    ⟨⟨1, by simp⟩, ⟨0, by simp⟩, ⟨-1, by simp⟩, ⟨-2, by simp⟩⟩,
    fun H K => not_crosses_of_subset H K h₀.1 h₀.2 h₁ h₂⟩

end Published2.AlmostInvariant.CrossingSanity
