/-
Checks of the associator of the vertical gluing of bordisms.
-/
import Canon.Lemmas.Links2.TwoBordism.TorusPiece
import Canon.Lemmas.Links2.TwoBordism.VerticalAssociator
import Canon.Published2.TwoBordism.VerticalAssociator

/-!
# Checks of the associator of the vertical gluing of bordisms

The associator exists and is unique, preserves orientation and is the identity near the source and
near the target.  It is the identity for suitable gluings of any three bordisms.  For a closed
3-torus between two empty manifolds it is the identity and no other diffeomorphism of the torus.
-/

namespace Published2.TwoBordism.VerticalAssociatorSanity

open scoped Manifold ContDiff
open Set BordismB BordismB.TwoBordism

section General

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U V : BordismB M N}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₃ : TwoBordism U V}
  {X : TwoBordism S U} {X' : TwoBordism T V} {Z Z' : TwoBordism S V}
  {i₁ : W₁.carrier → X.carrier} {i₂ : W₂.carrier → X.carrier}
  {k : X.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}
  {l₂ : W₂.carrier → X'.carrier} {l₃ : W₃.carrier → X'.carrier}
  {r₁ : W₁.carrier → Z'.carrier} {r : X'.carrier → Z'.carrier}

/-- There is exactly one associator for any two gluings of three stacked bordisms, the one with the
first two glued first and the other with the last two glued first. -/
theorem existsUnique_isVerticalAssociator
    (hX : IsVerticalGluing W₁ W₂ X i₁ i₂) (hZ : IsVerticalGluing X W₃ Z k k₃)
    (hX' : IsVerticalGluing W₂ W₃ X' l₂ l₃) (hZ' : IsVerticalGluing W₁ X' Z' r₁ r) :
    ∃! a : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier,
      IsVerticalAssociator i₁ i₂ k k₃ l₂ l₃ r₁ r a := by
  obtain ⟨a, -, h₁, h₂, h₃⟩ := hX.exists_associator hZ hX' hZ'
  refine ⟨a, ⟨⟨hX, hZ⟩, ⟨hX', hZ'⟩, h₁, h₂, h₃⟩, fun b hb => ?_⟩
  obtain ⟨-, -, g₁, g₂, g₃⟩ := hb
  refine Diffeomorph.ext fun z => ?_
  have hz : z ∈ range k ∪ range k₃ := hZ.1.2.2.1.1 ▸ mem_univ z
  rcases hz with ⟨x, rfl⟩ | ⟨w, rfl⟩
  · have hx : x ∈ range i₁ ∪ range i₂ := hX.1.2.2.1.1 ▸ mem_univ x
    rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (g₁ w).trans (h₁ w).symm
    · exact (g₂ w).trans (h₂ w).symm
  · exact (g₃ w).trans (h₃ w).symm

/-- The associator preserves orientation. -/
theorem preserves_of_isVerticalAssociator
    {a : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier}
    (h : IsVerticalAssociator i₁ i₂ k k₃ l₂ l₃ r₁ r a) :
    Z.orientation.Preserves Z'.orientation a := by
  obtain ⟨b, hb, h₁, h₂, h₃⟩ := h.1.1.exists_associator h.1.2 h.2.1.1 h.2.1.2
  rwa [(existsUnique_isVerticalAssociator h.1.1 h.1.2 h.2.1.1 h.2.1.2).unique h
    ⟨h.1, h.2.1, h₁, h₂, h₃⟩]

/-- The associator is the identity near the source and near the target: it carries the collars of
the one gluing to those of the other. -/
theorem exists_collar_of_isVerticalAssociator
    {a : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier}
    (h : IsVerticalAssociator i₁ i₂ k k₃ l₂ l₃ r₁ r a) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
        a (Z.sourceCollar p) = Z'.sourceCollar p) ∧
      ∀ p : EuclideanHalfSpace 1 × V.carrier, p.1.1 0 < ε →
        a (Z.targetCollar p) = Z'.targetCollar p := by
  obtain ⟨⟨hX, hZ⟩, ⟨hX', hZ'⟩, h₁, -, h₃⟩ := h
  obtain ⟨ε₁, hε₁, e₁⟩ := hX.2.1
  obtain ⟨ε₂, hε₂, e₂⟩ := hZ.2.1
  obtain ⟨ε₃, hε₃, e₃⟩ := hZ'.2.1
  obtain ⟨δ₁, hδ₁, d₁⟩ := hZ.2.2.1
  obtain ⟨δ₂, hδ₂, d₂⟩ := hX'.2.2.1
  obtain ⟨δ₃, hδ₃, d₃⟩ := hZ'.2.2.1
  refine ⟨min (min ε₁ (min ε₂ ε₃)) (min δ₁ (min δ₂ δ₃)), by positivity, fun p hp => ?_,
    fun p hp => ?_⟩
  · simp only [lt_min_iff] at hp
    rw [← e₂ p hp.1.2.1, ← e₁ p hp.1.1, h₁, e₃ p hp.1.2.2]
  · simp only [lt_min_iff] at hp
    rw [← d₁ p hp.2.1, h₃, d₂ p hp.2.2.1, d₃ p hp.2.2.2]

/-- Any three stacked bordisms have gluings whose associator is the identity. -/
theorem exists_isVerticalAssociator_refl (W₁ : TwoBordism S T) (W₂ : TwoBordism T U)
    (W₃ : TwoBordism U V) :
    ∃ (X : TwoBordism S U) (X' : TwoBordism T V) (Z : TwoBordism S V)
      (i₁ : W₁.carrier → X.carrier) (i₂ : W₂.carrier → X.carrier)
      (k : X.carrier → Z.carrier) (k₃ : W₃.carrier → Z.carrier)
      (l₂ : W₂.carrier → X'.carrier) (l₃ : W₃.carrier → X'.carrier)
      (r₁ : W₁.carrier → Z.carrier) (r : X'.carrier → Z.carrier),
      IsVerticalAssociator i₁ i₂ k k₃ l₂ l₃ r₁ r (Diffeomorph.refl _ _ _) := by
  obtain ⟨X, X', Z, i₁, i₂, l₂, l₃, k, k₃, d, hX, hX', hZ, hZ', h₂, h₃⟩ :=
    exists_isVerticalGluing_assoc W₁ W₂ W₃
  exact ⟨X, X', Z, i₁, i₂, k, k₃, l₂, l₃, k ∘ i₁, d, ⟨hX, hZ⟩, ⟨hX', hZ'⟩, fun _ => rfl,
    fun w => (h₂ w).symm, fun w => (h₃ w).symm⟩

end General

/-- The 3-torus glued to the empty manifold before and after it is the torus, in both ways, and the
associator is the identity. -/
theorem isVerticalAssociator_torus_iff
    (a : torusPiece.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      torusPiece.carrier) :
    IsVerticalAssociator (W₁ := emptyPiece) (W₂ := torusPiece) (W₃ := emptyPiece)
      (X := torusPiece) (X' := torusPiece) (fun w => isEmptyElim w) id id
      (fun w => isEmptyElim w) id (fun w => isEmptyElim w) (fun w => isEmptyElim w) id a ↔
      a = Diffeomorph.refl _ _ _ :=
  ⟨fun h => Diffeomorph.ext h.2.2.2.1, fun h =>
    ⟨⟨isVerticalGluing_empty_torus, isVerticalGluing_torus_empty⟩,
      ⟨isVerticalGluing_torus_empty, isVerticalGluing_empty_torus⟩, fun w => isEmptyElim w,
      fun _ => by rw [h]; rfl, fun w => isEmptyElim w⟩⟩

/-- Some diffeomorphism between the two gluings is not their associator. -/
theorem exists_not_isVerticalAssociator :
    ∃ a : torusPiece.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
        torusPiece.carrier,
      ¬ IsVerticalAssociator (W₁ := emptyPiece) (W₂ := torusPiece) (W₃ := emptyPiece)
        (X := torusPiece) (X' := torusPiece) (fun w => isEmptyElim w) id id
        (fun w => isEmptyElim w) id (fun w => isEmptyElim w) (fun w => isEmptyElim w) id a :=
  exists_torusPiece_ne_refl.imp fun a h ha => h ((isVerticalAssociator_torus_iff a).1 ha)

end Published2.TwoBordism.VerticalAssociatorSanity
