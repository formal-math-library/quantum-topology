/-
Tests for the double of a manifold with boundary.
-/
import Canon.Bordism.Reverse
import Canon.Manifold.Double
import Canon.Published2.Collar.Double
import Canon.Published2.Collar.GluedManifold.Sanity

/-!
# Tests for the double

The double contains two copies of the manifold, it has a diffeomorphism that exchanges them and
reverses the orientation, and for a manifold that is given with its boundary it is the double of the
library.  The double of the ball is the sphere, and that of a closed manifold the disjoint union of
two copies.
-/

namespace Published2.Collar.DoubleSanity

open Set Function Metric
open scoped Manifold ContDiff

section General

variable {E₁ H₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F] [IsManifold J₁ ∞ F]
  {oF : Manifold.Orientation J₁ F} {n : ℕ}
  {A : Type} [TopologicalSpace A] [T2Space A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
  [IsManifold (𝓡 n) ∞ A] {oA : Manifold.Orientation (𝓡 n) A}
  {a : F × ℝ → A} (ha : IsBoundaryCollar oF oA a)

/-- The double is glued from the manifold and a copy with the opposite orientation. -/
theorem exists_isOrientedGluing_double :
    ∃ i j : A → (double ha).carrier, IsOrientedGluing oA (-oA) (double ha).orientation a a
      (Diffeomorph.refl J₁ F ∞) i j :=
  GluedManifoldSanity.exists_isOrientedGluing_gluedManifold _ _ _

/-- The double has an orientation-reversing diffeomorphism that exchanges the two copies. -/
theorem exists_exchange :
    ∃ (i j : A → (double ha).carrier) (Φ : (double ha).carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (double ha).carrier),
      IsOrientedGluing oA (-oA) (double ha).orientation a a (Diffeomorph.refl J₁ F ∞) i j ∧
      (double ha).orientation.Reverses (double ha).orientation Φ ∧ (∀ x, Φ (i x) = j x) ∧
        ∀ x, Φ (j x) = i x := by
  obtain ⟨i, j, h⟩ := exists_isOrientedGluing_double ha
  have h' : IsOrientedGluing oA (-oA) (-(double ha).orientation) a a (Diffeomorph.refl J₁ F ∞)
      j i := by
    refine ⟨⟨h.isEndCollar_right, h.isEndCollar_left, h.isLocalDiffeomorph_right,
      h.isLocalDiffeomorph_left, h.injective_right, h.injective_left,
      (union_comm _ _).trans h.range_union_range, fun x y => ?_⟩, ?_, ?_⟩
    · rw [eq_comm, h.apply_eq_apply_iff]
      constructor <;> rintro ⟨p, t, h1, h2⟩ <;> exact ⟨p, -t, h2, by simpa using h1⟩
    · exact Manifold.Orientation.neg_preserves_iff.1 h.preserves_right
    · exact Manifold.Orientation.preserves_neg_neg_iff.2 h.preserves_left
  obtain ⟨Φ, hΦ, h1, h2⟩ := h.exists_diffeomorph h'
  exact ⟨i, j, Φ, h, hΦ, h1, h2⟩

/-- **The double of the library.**  When a compact oriented manifold `N` with boundary is the part
of the open manifold up to the height `0` of the collar, the double is the double of `N`. -/
theorem exists_isDouble {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] [IsManifold I' 1 N] [CompactSpace N] {oN : Manifold.Orientation I' N}
    {k : N → A} (hk : Continuous k) (hk' : Injective k) (hkd : MDifferentiable I' (𝓡 n) k)
    (hko : oN.Preserves oA k) (hr : range k = (a '' {p | 0 < p.2})ᶜ)
    (hb : ∀ x, x ∈ I'.boundary N ↔ k x ∈ a '' {p | p.2 = 0}) :
    ∃ j₀ j₁ : N → (double ha).carrier, Manifold.IsDouble oN (double ha).orientation j₀ j₁ := by
  obtain ⟨i, j, h⟩ := exists_isOrientedGluing_double ha
  have hi := h.isLocalDiffeomorph_left.contMDiff.continuous
  have hj := h.isLocalDiffeomorph_right.contMDiff.continuous
  have hmem : ∀ p t, a (p, t) ∈ range k ↔ t ≤ 0 := fun p t => by
    rw [hr, mem_compl_iff, h.isEndCollar_left.injective.mem_set_image]
    exact not_lt (a := (0 : ℝ))
  have hcover : ∀ x, x ∉ range k → ∃ p t, 0 ≤ t ∧ a (p, t) = x := fun x hx => by
    rw [hr, notMem_compl_iff] at hx
    obtain ⟨⟨p, t⟩, ht, rfl⟩ := hx
    exact ⟨p, t, le_of_lt ht, rfl⟩
  refine ⟨i ∘ k, j ∘ k, ⟨(hi.comp hk).isClosedEmbedding (h.injective_left.comp hk'),
    (hj.comp hk).isClosedEmbedding (h.injective_right.comp hk'), ?_, fun x y => ?_⟩, ?_, ?_⟩
  · refine eq_univ_of_forall fun z => ?_
    rw [range_comp, range_comp]
    rcases h.exists_eq z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> by_cases hx : x ∈ range k
    · exact Or.inl ⟨x, hx, rfl⟩
    · obtain ⟨p, t, ht, rfl⟩ := hcover x hx
      exact Or.inr ⟨a (p, -t), (hmem p (-t)).2 (by simpa using ht),
        ((h.apply_eq_apply_iff _ _).2 ⟨p, t, rfl, rfl⟩).symm⟩
    · exact Or.inr ⟨x, hx, rfl⟩
    · obtain ⟨p, t, ht, rfl⟩ := hcover x hx
      exact Or.inl ⟨a (p, -t), (hmem p (-t)).2 (by simpa using ht),
        (h.apply_eq_apply_iff _ _).2 ⟨p, -t, rfl, by simp⟩⟩
  · rw [comp_apply, comp_apply, h.apply_eq_apply_iff, hb]
    constructor
    · rintro ⟨p, t, h1, h2⟩
      have ht : t = 0 := le_antisymm ((hmem p t).1 (h1 ▸ mem_range_self x))
        (by simpa using (hmem p (-t)).1 (h2 ▸ mem_range_self y))
      subst ht
      exact ⟨hk' (h1.symm.trans (by simpa using h2)), (p, 0), rfl, h1⟩
    · rintro ⟨rfl, ⟨p, t⟩, ht, h1⟩
      obtain rfl : t = 0 := ht
      exact ⟨p, 0, h1, by simpa using h1⟩
  · exact fun x => (h.preserves_left (k x)).comp (hko x)
      (h.isLocalDiffeomorph_left.contMDiff.mdifferentiable (by simp) _) (hkd x)
  · exact fun x => (Manifold.Orientation.neg_preserves_iff.1 h.preserves_right (k x)).comp (hko x)
      (h.isLocalDiffeomorph_right.contMDiff.mdifferentiable (by simp) _) (hkd x)

/-- A closed manifold, which has the empty boundary, has as its double the disjoint union of itself
and a copy with the opposite orientation. -/
theorem exists_diffeomorph_sum [IsEmpty F] {M : BordismB.ClosedOrientedManifold n}
    {a : F × ℝ → M.carrier} (ha : IsBoundaryCollar oF M.orientation a) :
    ∃ Φ : (double ha).carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ (M.sum M.reverse).carrier,
      (double ha).orientation.Preserves (M.sum M.reverse).orientation Φ :=
  GluedManifoldSanity.exists_diffeomorph_sum _ (N := M.reverse) ha _

end General

/-- The double of the ball is the 3-sphere. -/
theorem exists_diffeomorph_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (oS : Manifold.Orientation (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (ha : IsBoundaryCollar oS oE WRT.Hemisphere.polar)
      (Φ : (double ha).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (double ha).orientation.Preserves o Φ :=
  let ⟨oS, oE, ha, _, _, Φ, hΦ⟩ := GluedManifoldSanity.exists_diffeomorph_sphere o
  ⟨oS, oE, ha, Φ, hΦ⟩

end Published2.Collar.DoubleSanity
