/-
Tests for the relation between closures of braids that differ by a pure braid.
-/
import Canon.Braid.ShortCircuit.Sanity
import Canon.Lemmas.Braid.GammaGroup.Goussarov
import Canon.Lemmas.Vassiliev.KnotDegreeTwo
import Canon.Published3.Braid.ClosureGamma

/-!
# Tests for `Published3.Braid.ClosureGammaEquivalent`

* **Stanford's theorem**: the relation for `n` holds exactly if all Vassiliev invariants of order at
  most `n` agree on the two knots.  It is the `γ_{n+1}`-equivalence `Braid.GammaEquivalent`, which
  is defined with the short-circuit closure in place of the closed braid.
* It is an equivalence relation which contains isotopy and becomes finer as `n` grows.
* Examples: any two knots are related for `n = 0` and for `n = 1`.
* Non-examples: the unknot and the left trefoil are not related for `n = 2`, and the two trefoils
  are not related for `n = 3`.
-/

namespace Published3.Braid.ClosureGammaSanity

open scoped Manifold
open _root_.Braid _root_.Braid.ShortCircuitSanity Knot

variable {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The relation for `n` is the `γ_{n+1}`-equivalence of knots. -/
theorem closureGammaEquivalent_iff (n : ℕ) :
    ClosureGammaEquivalent n K₁ K₂ ↔ GammaEquivalent (n + 1) K₁ K₂ := by
  rw [gammaEquivalent_eq_closureGammaRel n.succ_pos]
  rfl

/-- **Stanford's theorem.**  Two knots are the closures of braids that differ by an element of the
`(n + 1)`-st term of the lower central series of the pure braid group if and only if no Vassiliev
invariant of order at most `n` tells them apart. -/
theorem closureGammaEquivalent_iff_forall_isVassilievOfOrderLE (n : ℕ) :
    ClosureGammaEquivalent n K₁ K₂ ↔ ∀ (A : Type) [AddCommGroup A]
      (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A),
      Link.IsVassilievOfOrderLE n v → v K₁ = v K₂ :=
  (closureGammaEquivalent_iff n).trans gammaEquivalent_succ_iff_forall_isVassilievOfOrderLE

/-- It is an equivalence relation. -/
theorem closureGammaEquivalent_equivalence (n : ℕ) : Equivalence (ClosureGammaEquivalent n) := by
  rw [show ClosureGammaEquivalent n = GammaEquivalent (n + 1) from
    funext fun _ => funext fun _ => propext (closureGammaEquivalent_iff n)]
  exact GammaEquivalent.equivalence n.succ_pos

/-- Isotopic knots are related. -/
theorem closureGammaEquivalent_of_isotopic (n : ℕ) (h : K₁.IsotopicB K₂) :
    ClosureGammaEquivalent n K₁ K₂ :=
  (closureGammaEquivalent_iff n).2
    (gammaEquivalent_of_isotopic (gammaEquivalent_refl _ K₁) (.refl K₁) h)

/-- The relation becomes finer as `n` grows. -/
theorem closureGammaEquivalent_of_le {m n : ℕ} (hmn : m ≤ n) (h : ClosureGammaEquivalent n K₁ K₂) :
    ClosureGammaEquivalent m K₁ K₂ := by
  obtain ⟨k, b, p, hp, h₁, h₂⟩ := h
  exact ⟨k, b, p, (PureBraidGroup k).lowerCentralSeries_antitone hmn hp, h₁, h₂⟩

/-- Example. Any two knots are the closures of braids that differ by a pure braid. -/
theorem closureGammaEquivalent_zero
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ClosureGammaEquivalent 0 K₁ K₂ :=
  (closureGammaEquivalent_iff 0).2 (gammaEquivalent_one K₁ K₂)

/-- Example. Any two knots are the closures of braids that differ by an element of the commutator
subgroup of the pure braid group. -/
theorem closureGammaEquivalent_one
    (K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ClosureGammaEquivalent 1 K₁ K₂ :=
  (closureGammaEquivalent_iff_forall_isVassilievOfOrderLE 1).2 fun A _ v hv =>
    (closureGammaEquivalent_iff_forall_isVassilievOfOrderLE 0).1
      (closureGammaEquivalent_zero K₁ K₂) A v (Vassiliev.isVassilievOfOrderLE_zero_of_one hv)

/-- Non-example. The unknot and the left trefoil are not related for `n = 2`. -/
theorem not_closureGammaEquivalent_unknot_leftTrefoil :
    ¬ ClosureGammaEquivalent 2 unknot leftTrefoil := fun h =>
  not_gammaEquivalent_unknot_leftTrefoil le_rfl ((closureGammaEquivalent_iff 2).1 h)

/-- Non-example. The two trefoils are not related for `n = 3`. -/
theorem not_closureGammaEquivalent_leftTrefoil_rightTrefoil :
    ¬ ClosureGammaEquivalent 3 leftTrefoil rightTrefoil := fun h =>
  not_gammaEquivalent_leftTrefoil_rightTrefoil le_rfl ((closureGammaEquivalent_iff 3).1 h)

end Published3.Braid.ClosureGammaSanity
