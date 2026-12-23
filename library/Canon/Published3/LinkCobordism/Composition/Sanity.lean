/-
Tests for the identity cobordism and the composition of link cobordisms.
-/
import Canon.Knot.CobordismCategory
import Canon.Lemmas.Checks.LinkCobordism.EulerFunctor
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Published3.LinkCobordism.Composition

/-!
# Tests for the composition of link cobordisms

* The identity cobordism is the product `L × [0, 1]`; its orientation is positive on (direction of
  the link, upward vector).
* The composite shows the slices of the first cobordism at double speed, and then those of the
  second one.
* Example: a disc that is born and ends in the round circle, followed by a disc that begins there
  and dies, is a sphere with its poles at the heights `1/4` and `3/4` and its equator at the height
  `1/2`.
* The identity cobordisms are neutral for the composition up to isotopy, which is associative up to
  isotopy; the classes of cobordisms form the category `Knot.LinkCob`.
* The Euler characteristic of a composite is the sum of the Euler characteristics, and the identity
  cobordism has Euler characteristic zero.
* The composite of two discs to a sphere is not the identity of the empty link.
-/

namespace Published3.LinkCobordism
namespace Sanity

open scoped Manifold ContDiff
open CategoryTheory

variable {n n₀ n₁ n₂ n₃ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  {L₃ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₃}

/-- Value: the surface of the identity cobordism is the product of the link with the interval, and
its orientation is positive on (direction of the link, upward vector). -/
theorem surface_identity
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    (identity L).surface = L.carrier ×ˢ Set.Icc (0 : ℝ) 1 ∧
      ∀ i s t, 0 < Knot.wedge ((identity L).coframe (L i s, t)) (deriv (L i) s, 0) (0, 1) := by
  refine ⟨Set.ext fun _ => Iff.rfl, fun i s t => ?_⟩
  show 0 < Knot.wedge (Knot.collarCoframe (L.velocityAt (L i s))) (deriv (L i) s, 0) (0, 1)
  rw [L.velocityAt_apply]
  exact Knot.wedge_collarCoframe_pos (L.deriv_ne_zero i s)

/-- Value: the composite shows the slices of the first cobordism in the first half of the time, and
those of the second one in the second half. -/
theorem mem_surface_comp (S : Knot.LinkCobordism L₀ L₁) (S' : Knot.LinkCobordism L₁ L₂)
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((x, t / 2) ∈ (comp S S').surface ↔ (x, t) ∈ S.surface) ∧
      ((x, (t + 1) / 2) ∈ (comp S S').surface ↔ (x, t) ∈ S'.surface) := by
  obtain ⟨h0, h1⟩ := ht
  have e1 := ((Knot.LinkCobordism.stack_isPieceOn_left S S') (t / 2)
    (show t / 2 ≤ 1 / 2 by linarith) x).1
  have e2 := ((Knot.LinkCobordism.stack_isPieceOn_right S S') ((t + 1) / 2)
    (show 1 / 2 ≤ (t + 1) / 2 by linarith) x).1
  rw [show 2 * (t / 2) + 0 = t by ring] at e1
  rw [show 2 * ((t + 1) / 2) + -1 = t by ring] at e2
  exact ⟨⟨fun h => ⟨e1.1 h.1, h0, h1⟩, fun h => ⟨e1.2 h.1, by constructor <;> linarith⟩⟩,
    ⟨fun h => ⟨e2.1 h.1, h0, h1⟩, fun h => ⟨e2.2 h.1, by constructor <;> linarith⟩⟩⟩

/-- Example: a disc that is born at the height `1/2` and ends in the round circle, followed by a
disc that begins there and dies at the height `1/2`, is a sphere: its poles are at the heights `1/4`
and `3/4`, and its equator is the round circle at the height `1/2`. -/
theorem mem_comp_discs (x : EuclideanSpace ℝ (Fin 3)) :
    ((x, 1 / 4) ∈ (comp Knot.capCobordism Knot.cupCobordism).surface ↔ x = 0) ∧
    ((x, 1 / 2) ∈ (comp Knot.capCobordism Knot.cupCobordism).surface ↔ x ∈ Knot.unknot.carrier) ∧
    ((x, 3 / 4) ∈ (comp Knot.capCobordism Knot.cupCobordism).surface ↔ x = 0) := by
  have hx : x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = Knot.capProfile (1 / 2) ↔ x = 0 := by
    have hρ : Knot.capProfile (1 / 2) = 0 := by
      rw [Knot.capProfile_of_le (by norm_num)]
      norm_num
    rw [hρ]
    constructor
    · rintro ⟨h2, h⟩
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      ext i
      fin_cases i <;> assumption
    · rintro rfl
      simp
  have hh : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨ε, hε, ht⟩ := Knot.capCobordism.top'
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 / 4 : ℝ) = 1 / 2 / 2 by norm_num, (mem_surface_comp _ _ x hh).1, ← hx]
    exact ⟨fun h => h.1, fun h => ⟨h, hh⟩⟩
  · rw [(mem_surface_comp _ _ x (Set.right_mem_Icc.2 zero_le_one)).1, ← (ht 1 (by linarith)).1 x]
    exact ⟨fun h => h.1, fun h => ⟨h, zero_le_one, le_rfl⟩⟩
  · rw [show (3 / 4 : ℝ) = (1 / 2 + 1) / 2 by norm_num, (mem_surface_comp _ _ x hh).2, ← hx]
    have h := Knot.mem_image_capFlip_iff x (1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
    exact ⟨fun h' => h.1 h'.1, fun h' => ⟨h.2 h', hh⟩⟩

/-- Property: the identity cobordisms are neutral for the composition, up to isotopy. -/
theorem isotopic_comp_identity (S : Knot.LinkCobordism L₀ L₁) :
    (comp (identity L₀) S).IsotopicB S ∧ (comp S (identity L₁)).IsotopicB S :=
  ⟨(Knot.LinkCobordism.isotopic_cylinder_stack S).symm,
    (Knot.LinkCobordism.isotopic_stack_cylinder S).symm⟩

/-- Property: the composition is associative up to isotopy. -/
theorem isotopic_comp_assoc (S₁ : Knot.LinkCobordism L₀ L₁) (S₂ : Knot.LinkCobordism L₁ L₂)
    (S₃ : Knot.LinkCobordism L₂ L₃) :
    (comp (comp S₁ S₂) S₃).IsotopicB (comp S₁ (comp S₂ S₃)) :=
  Knot.LinkCobordism.isotopic_stack_assoc S₁ S₂ S₃

/-- Property: the classes of the identity cobordisms and of the composites are the identities and
the composites of the category of link cobordisms. -/
theorem homMk_comp (X Y Z : Knot.LinkCob) (S : Knot.LinkCobordism X.2 Y.2)
    (S' : Knot.LinkCobordism Y.2 Z.2) :
    (Knot.LinkCob.homMk (identity X.2) : X ⟶ X) = 𝟙 X ∧
      (Knot.LinkCob.homMk (comp S S') : X ⟶ Z) =
        (Knot.LinkCob.homMk S : X ⟶ Y) ≫ (Knot.LinkCob.homMk S' : Y ⟶ Z) :=
  ⟨rfl, rfl⟩

/-- Property: the Euler characteristic is additive under composition. -/
theorem eulerCharacteristic_comp (S : Knot.LinkCobordism L₀ L₁) (S' : Knot.LinkCobordism L₁ L₂) :
    AlgebraicTopology.eulerCharacteristic (comp S S').surface =
      AlgebraicTopology.eulerCharacteristic S.surface +
        AlgebraicTopology.eulerCharacteristic S'.surface :=
  Knot.LinkCobordism.eulerCharacteristic_surface_stack S S'

/-- Value: the Euler characteristic of an identity cobordism is zero. -/
theorem eulerCharacteristic_identity
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    AlgebraicTopology.eulerCharacteristic (identity L).surface = 0 :=
  Checks.LinkCobordism.euler_id ⟨n, L⟩

end Sanity
end Published3.LinkCobordism
