import Canon.Topology.Knot.Invariant.Basic.BridgeNumber
import Canon.Lemmas.Knot.BridgeNumberCircle

/-!
# Tests for the bridge number of a knot type

* The link with the Morse form: `KnotType.bridgeNumber` of the type of a knot is
  `Knot.bridgeNumber` of the knot, the least number of maxima of the height on a Morse knot of
  the isotopy class.  So the minimum over all closed curves and all projections is the minimum
  over those for which the projection is a Morse function on the knot, and it is attained there.
* Values: the plane circle has bridge number `1`, the two trefoils have bridge number `2`.
* Properties: the bridge number is a positive integer, never `⊤`; it is `1` exactly for the
  trivial knot type.
* What the minimum is for: on the plane circle the projection to the vertical axis is constant
  and has infinitely many local maxima, above the bridge number `1`.
-/

namespace KnotType

open scoped Manifold ContDiff

/-! ### The link with the bridge number of periodic curves -/

/-- **The two bridge numbers agree.**  The bridge number of the type of a map `k` of the circle
is the bridge number `Knot.bridgeNumber` of its periodic curve, the least number of maxima of
the height on a Morse knot of the isotopy class. -/
theorem bridgeNumber_mk (k : ParametrizedKnot) :
    (mk k).bridgeNumber = (Knot.bridgeNumber k.toLink : ℕ∞) :=
  Knot.iInf_encard_isLocalMax_eq_bridgeNumber k

/-- The bridge number of the type of a periodic curve is the bridge number of the curve. -/
theorem bridgeNumber_knotType
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.knotType.bridgeNumber = (Knot.bridgeNumber K : ℕ∞) := by
  rw [Knot.Link.knotType, bridgeNumber_mk, Knot.Link.toParametrizedKnot_toLink]

/-- **The minimum may be taken over Morse functions.**  The bridge number is the least number
of local maxima of `ℓ ∘ k` over the closed curves `k` of the type and the projections `ℓ ≠ 0`
for which `ℓ ∘ k` has only non-degenerate critical points. -/
theorem bridgeNumber_eq_iInf_morse (k : ParametrizedKnot) :
    (mk k).bridgeNumber =
      ⨅ (k' : ParametrizedKnot) (_ : mk k' = mk k) (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
        (_ : ℓ ≠ 0)
        (_ : ∀ t, deriv (fun s => ℓ (k' (Circle.exp s))) t = 0 →
          deriv (deriv fun s => ℓ (k' (Circle.exp s))) t ≠ 0),
        {z : Circle | IsLocalMax (fun w => ℓ (k' w)) z}.encard := by
  rw [bridgeNumber_mk, Knot.iInf_encard_isLocalMax_morse_eq_bridgeNumber]

/-- **The minimum is attained**, by a closed curve of the type and a projection that is a Morse
function on it. -/
theorem exists_encard_eq_bridgeNumber (K : KnotType) :
    ∃ k : ParametrizedKnot, mk k = K ∧ ∃ ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
      (∀ t, deriv (fun s => ℓ (k (Circle.exp s))) t = 0 →
        deriv (deriv fun s => ℓ (k (Circle.exp s))) t ≠ 0) ∧
      {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard = K.bridgeNumber := by
  obtain ⟨k₀, rfl⟩ := mk_surjective K
  obtain ⟨k, hiso, ℓ, hℓ, hM, hcard⟩ := Knot.exists_encard_eq_bridgeNumber k₀.toLink
  exact ⟨k, mk_eq_mk_iff.2 (ParametrizedKnot.toLink_isotopicB_iff.1 hiso.symm), ℓ, hℓ, hM,
    hcard.trans (bridgeNumber_mk k₀).symm⟩

/-- Every nonzero projection of every closed curve of a type has at least bridge number many
local maxima, whether or not it is a Morse function on the curve. -/
theorem bridgeNumber_le_encard (k : ParametrizedKnot) {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) :
    (mk k).bridgeNumber ≤ {z : Circle | IsLocalMax (fun w => ℓ (k w)) z}.encard := by
  rw [bridgeNumber_mk]
  exact Knot.bridgeNumber_toLink_le_encard k hℓ

/-! ### Values -/

/-- The plane circle has bridge number `1`. -/
theorem bridgeNumber_unknot : unknot.bridgeNumber = 1 := by
  rw [← Knot.knotType_unknot, bridgeNumber_knotType, Knot.bridgeNumber_unknot]
  rfl

/-- The trefoil has bridge number `2`. -/
theorem bridgeNumber_trefoil : (mk ParametrizedKnot.trefoil).bridgeNumber = 2 := by
  rw [← Knot.knotType_leftTrefoil, bridgeNumber_knotType, Knot.bridgeNumber_leftTrefoil]
  rfl

/-- The mirror image of the trefoil has bridge number `2`. -/
theorem bridgeNumber_rightTrefoil : Knot.rightTrefoil.knotType.bridgeNumber = 2 := by
  rw [bridgeNumber_knotType, Knot.bridgeNumber_rightTrefoil]
  rfl

/-! ### Properties -/

/-- The bridge number is at least `1`. -/
theorem one_le_bridgeNumber (K : KnotType) : 1 ≤ K.bridgeNumber := by
  obtain ⟨k, rfl⟩ := mk_surjective K
  rw [bridgeNumber_mk]
  exact_mod_cast Knot.one_le_bridgeNumber k.toLink

/-- The bridge number is finite: the value `⊤` that the type `ℕ∞` allows is not taken. -/
theorem bridgeNumber_ne_top (K : KnotType) : K.bridgeNumber ≠ ⊤ := by
  obtain ⟨k, rfl⟩ := mk_surjective K
  rw [bridgeNumber_mk]
  exact ENat.natCast_ne_top _

/-- **The knots of bridge number one are the trivial knots.** -/
theorem bridgeNumber_eq_one_iff (K : KnotType) : K.bridgeNumber = 1 ↔ K = unknot := by
  obtain ⟨k, rfl⟩ := mk_surjective K
  rw [bridgeNumber_mk, ← Knot.Link.knotType_toLink k, Knot.knotType_eq_unknot_iff,
    ← Knot.bridgeNumber_eq_one_iff]
  exact_mod_cast Iff.rfl

/-- The trefoil is not of bridge number one: it is not a trivial knot. -/
theorem bridgeNumber_trefoil_ne_one : (mk ParametrizedKnot.trefoil).bridgeNumber ≠ 1 := by
  rw [bridgeNumber_trefoil]
  decide

/-! ### Counts above the minimum -/

/-- On the plane circle the projection to the vertical axis is constant, and every point is a
local maximum: this count is infinite. -/
theorem encard_isLocalMax_standardCircle_vertical :
    {z : Circle | IsLocalMax (fun w => (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
      (ParametrizedKnot.standardCircle w)) z}.encard = ⊤ :=
  Knot.encard_isLocalMax_const 0

/-- The count of local maxima of one projection of one closed curve need not be the bridge
number: on the plane circle the vertical projection has more local maxima than the bridge
number. -/
theorem bridgeNumber_unknot_lt_encard_vertical :
    unknot.bridgeNumber < {z : Circle | IsLocalMax (fun w =>
      (EuclideanSpace.proj (2 : Fin 3)).toLinearMap (ParametrizedKnot.standardCircle w))
        z}.encard := by
  rw [encard_isLocalMax_standardCircle_vertical, bridgeNumber_unknot]
  exact ENat.one_lt_top

end KnotType
