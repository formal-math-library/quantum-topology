import Canon.Published3.Manifold.LocalDegree.Sanity
import Canon.TopManifold.ROrientation.Sanity
import Canon.Topology.OrientationPreserving.TranslationOrientation

/-!
# Tests for the translation-invariant orientation

* At the origin the value is the given generator, and translations carry the values to each other.
* These two properties determine the orientation, and on `ℝⁿ` every orientation is of this kind.  So
  `ℝⁿ` has exactly two of them, and a family that changes its sign at one point is none.
* The opposite generator gives the opposite orientation, and a reflection exchanges the two.
-/

namespace ComparisonTheorems.LocalDegree.TranslationOrientationSanity

open AlgebraicTopology CategoryTheory Set TopManifold

universe u

section Normed

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- **Value.**  At the origin the orientation is the given generator. -/
theorem translationOrientation_zero (μ₀ : LocalOrientation ℤ n E 0) :
    ((translationOrientation μ₀).toFun 0).val = μ₀.val := by
  have h : translationMap ℤ (0 : E) n = 𝟙 _ :=
    (relativeHomology.map_congr ℤ (g := ContinuousMap.id E) (ContinuousMap.ext add_zero) _ _ _ _
      (mapsTo_univ _ _) (mapsTo_id _) n).trans (relativeHomology.map_id ℤ _ _ _ n)
  exact congrArg (fun φ => φ.hom μ₀.val) h

/-- **Invariance.**  The translation by `w` carries the value at `z` to the value at `z + w`. -/
theorem map_translationOrientation (μ₀ : LocalOrientation ℤ n E 0) (z w : E) :
    (homologyAlong.map ℤ (fun y => y + w) (continuous_id.add continuous_const)
      (add_left_injective w) z n).hom ((translationOrientation μ₀).toFun z).val =
        ((translationOrientation μ₀).toFun (z + w)).val := by
  have h := relativeHomology.map_comp ℤ
    (⟨fun y => y + z, continuous_id.add continuous_const⟩ : C(E, E))
    (⟨fun y => y + w, continuous_id.add continuous_const⟩ : C(E, E)) (subset_univ {0}ᶜ)
    (subset_univ {z}ᶜ) (subset_univ {z + w}ᶜ) (mapsTo_univ _ _)
    (fun _ hy h => hy (add_eq_right.1 h)) (mapsTo_univ _ _)
    (fun _ hy h => hy (add_left_injective w h)) n
  have h' := relativeHomology.map_congr ℤ
    (f := (⟨fun y => y + w, continuous_id.add continuous_const⟩ : C(E, E)).comp
      ⟨fun y => y + z, continuous_id.add continuous_const⟩)
    (g := (⟨fun y => y + (z + w), continuous_id.add continuous_const⟩ : C(E, E)))
    (ContinuousMap.ext fun y => add_assoc y z w) (subset_univ {0}ᶜ) (subset_univ {z + w}ᶜ)
    (mapsTo_univ _ _) (fun _ hy h => hy (by
      have : _ + z + w = z + w := h
      simpa using this)) (mapsTo_univ _ _) (fun _ hy h => hy (add_eq_right.1 h)) n
  exact congrArg (fun φ => φ.hom μ₀.val) (h.symm.trans h')

/-- **Value.**  With respect to it translations have the local degree `1` at every point. -/
theorem hasLocalDegree_translation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ₀ : LocalOrientation ℤ n E 0) (w x : E) :
    Published3.HasLocalDegree (translationOrientation μ₀) (translationOrientation μ₀)
      (fun y => y + w) x 1 :=
  (Published3.HasLocalDegreeSanity.hasLocalDegree_iff
    (⟨fun y => y + w, continuous_id.add continuous_const⟩ : C(E, E))
    fun _ hy h => hy (add_left_injective w h)).2
      ((map_translationOrientation μ₀ x w).trans (one_zsmul _).symm)

end Normed

section Euclidean

variable {n : ℕ}

/-- **Example.**  The group `H_n(ℝⁿ, ℝⁿ ∖ {0}; ℤ)` has a generator, so `ℝⁿ` has a
translation-invariant orientation. -/
theorem nonempty_localOrientation :
    Nonempty (LocalOrientation ℤ n (EuclideanSpace ℝ (Fin n)) 0) :=
  nonempty_localOrientation_of_mem_source (OpenPartialHomeomorph.refl _) ℤ (mem_univ 0)

/-- **Characterisation.**  Every orientation of `ℝⁿ` is translation-invariant: it is the one that
belongs to its value at the origin. -/
theorem eq_translationOrientation (μ : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))) :
    μ = translationOrientation (μ.toFun 0) :=
  rOrientation_eq_of_val_eq (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩) _ _
    (translationOrientation_zero _).symm

/-- **Value.**  There are exactly two translation-invariant orientations of `ℝⁿ`. -/
theorem natCard_range_translationOrientation :
    Nat.card (range (translationOrientation (E := EuclideanSpace ℝ (Fin n)) (n := n))) = 2 := by
  rw [range_eq_univ.2 fun μ => ⟨_, (eq_translationOrientation μ).symm⟩, Nat.card_univ,
    natCard_rOrientation_int_euclideanSpace]

/-- **Opposite.**  The opposite generator gives the opposite orientation. -/
theorem translationOrientation_neg {μ₀ ν₀ : LocalOrientation ℤ n (EuclideanSpace ℝ (Fin n)) 0}
    (h : ν₀.val = -μ₀.val) (z : EuclideanSpace ℝ (Fin n)) :
    ((translationOrientation ν₀).toFun z).val = -((translationOrientation μ₀).toFun z).val := by
  show (translationMap ℤ z n).hom ν₀.val = -(translationMap ℤ z n).hom μ₀.val
  rw [h, map_neg]

/-- **Non-example.**  A family that has the value `μ_z` at all points `z` but one, where it has the
opposite value, is not the translation-invariant orientation of any generator. -/
theorem translationOrientation_ne_flip [NeZero n]
    (μ₀ ν₀ : LocalOrientation ℤ n (EuclideanSpace ℝ (Fin n)) 0) (x : EuclideanSpace ℝ (Fin n)) :
    ¬(((translationOrientation ν₀).toFun x).val = -((translationOrientation μ₀).toFun x).val ∧
      ∀ y, y ≠ x → ((translationOrientation ν₀).toFun y).val =
        ((translationOrientation μ₀).toFun y).val) := fun h =>
  not_exists_rOrientation_flip (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
    (translationOrientation μ₀) (x₀ := x) (x₁ := x + EuclideanSpace.single 0 1)
    (fun h' => by simpa using congrArg (fun v => v 0) h') ⟨_, h⟩

/-- **Value.**  A reflection in a hyperplane has the local degree `-1`. -/
theorem hasLocalDegree_reflect [NeZero n] (μ₀ : LocalOrientation ℤ n (EuclideanSpace ℝ (Fin n)) 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    Published3.HasLocalDegree (translationOrientation μ₀) (translationOrientation μ₀)
      (DoubleModels.reflect n) x (-1) :=
  Published3.HasLocalDegreeSanity.hasLocalDegree_reflect _ x

end Euclidean

end ComparisonTheorems.LocalDegree.TranslationOrientationSanity
