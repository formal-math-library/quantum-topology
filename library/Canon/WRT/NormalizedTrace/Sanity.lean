/-
Tests for the normalised trace of a banded link in the cyclotomic field of its level.
-/
import Canon.WRT.NormalizedTrace
import Canon.WRT.LinkTrace.Sanity
import Canon.Lemmas.WRT.CyclotomicField

/-!
# Tests for `WRT.IsNormalizedTrace`

* The level: a value exists only for `r ≥ 3`, the source's `p = 2r ≥ 6`.
* The field: the class `A` of the variable in `K_p` is a primitive `2p`-th root of unity, there
  is exactly one unit of `K_p` with that value, and the normalised trace is the trace
  `WRT.IsLinkTrace` at that unit.
* A surface times a circle, `S² × S¹`: the empty link has the trace `1` and no other; an unknot
  in a ball has the trace `-A ^ 2 - A ^ (-2)`, its Kauffman bracket, which is `-1` at `p = 6`; a
  circle fibre has the trace `0`.
* The 3-sphere, outside the family of the source: the empty link has the trace `1` and no other,
  and the great circle with the band of framing `f` has the trace
  `(-A ^ 3) ^ f (-A ^ 2 - A ^ (-2))`.
* A banded link in a manifold that is not compact has no trace.
-/

namespace WRT.NormalizedTraceSanity

open scoped Manifold ContDiff
open Metric Polynomial

/-- Property. A normalised trace exists only at a level of the source, `p = 2r ≥ 6`: at the
level `p = 4`, where the trace `WRT.IsLinkTrace` has values, there is none. -/
theorem three_le_of_isNormalizedTrace :
    ∀ (r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (t : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)), IsNormalizedTrace r o TK t → 3 ≤ r := by
  intro r M _ _ _ o k K TK t h
  exact h.1

/-- Property. The field of values is the source's `K_p`: the class of the variable is a
primitive root of unity of order `2p = 4r`, and exactly one unit of `K_p` has it as its value. -/
theorem existsUnique_unit_eq_root :
    ∀ r : ℕ, 0 < r →
      IsPrimitiveRoot (AdjoinRoot.root (cyclotomic (2 * (2 * r)) ℚ)) (4 * r) ∧
        ∃! A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ,
          (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ := by
  intro r hr
  obtain ⟨A, hA⟩ := exists_unit_eq_root hr
  exact ⟨isPrimitiveRoot_root hr, A, hA, fun B hB => Units.ext (hB.trans hA.symm)⟩

/-- Link. At a level `p = 2r ≥ 6` the normalised trace is the trace `WRT.IsLinkTrace` over the
field `K_p` at the unit `A` whose value is the class of the variable. -/
theorem isNormalizedTrace_iff_isLinkTrace :
    ∀ (r : ℕ), 3 ≤ r → ∀ (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ),
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
        (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
        (t : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)),
        IsNormalizedTrace r o TK t ↔ IsLinkTrace A r o TK t := by
  intro r hr A hA M _ _ _ o k K TK t
  constructor
  · rintro ⟨-, B, hB, h⟩
    have hBA : B = A := Units.ext (hB.trans hA.symm)
    exact hBA ▸ h
  · exact fun h => ⟨hr, A, hA, h⟩

/-- Value. In the 3-sphere the empty banded link has exactly one normalised trace, the number
`1`, at every level `p = 2r ≥ 6`. -/
theorem isNormalizedTrace_sphere_fin_zero_iff :
    ∀ (r : ℕ), 3 ≤ r →
      ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) (TK : Knot.Tube K)
        (t : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)),
        IsNormalizedTrace r (Manifold.sphereOrientation 3) TK t ↔ t = 1 := by
  intro r hr K TK t
  obtain ⟨A, hA⟩ := exists_unit_eq_root (r := r) (by omega)
  rw [isNormalizedTrace_iff_isLinkTrace r hr A hA]
  exact LinkTraceSanity.isColouredLinkTrace_sphere_fin_zero_iff _ A r (by omega)
    (by rw [hA]; exact isRoot_cyclotomic_root r) K TK _ t

/-- Example. The great circle of the 3-sphere with the band of framing `f` has the normalised
trace `(-A ^ 3) ^ f (-A ^ 2 - A ^ (-2))` at every level `p = 2r ≥ 6`, where `A` is the class of
the variable, a unit of `K_p`: the Kauffman bracket of the framed unknot. -/
theorem isNormalizedTrace_greatCircle :
    ∀ (r : ℕ), 3 ≤ r → ∀ (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ),
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ → ∀ f : ℤ,
        IsNormalizedTrace r (Manifold.sphereOrientation 3) (Knot.SphereTube.tube f)
          ((((-A ^ 3) ^ f : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ) :
              AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) *
            (-((A ^ 2 : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ) :
              AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) -
                ((A ^ 2)⁻¹ : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ))) := by
  intro r hr A hA f
  rw [isNormalizedTrace_iff_isLinkTrace r hr A hA]
  have h := LinkTraceSanity.isLinkTrace_greatCircle _ A r (by omega)
    (by rw [hA]; exact isRoot_cyclotomic_root r) f
  have hμ : twistFactor A 1 = -A ^ 3 := Units.ext (by
    rw [coe_twistFactor_one, Units.val_neg, Units.val_pow_eq_pow_val])
  rw [hμ] at h
  exact h

/-- Value. At the level `p = 6` the great circle of the 3-sphere with its band of framing `0`
has the normalised trace `-1`: there `-A ^ 2 - A ^ (-2) = -1`. -/
theorem isNormalizedTrace_greatCircle_three :
    IsNormalizedTrace 3 (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) (-1) := by
  obtain ⟨A, hA⟩ := exists_unit_eq_root (r := 3) (by omega)
  have h := isNormalizedTrace_greatCircle 3 le_rfl A hA 0
  rw [zpow_zero, Units.val_one, one_mul, neg_sq_sub_inv_sq_three A hA] at h
  exact h

/-- Value. In `S¹ × S²`, a surface times a circle as in the source, the empty banded link has
exactly one normalised trace, the number `1`, at every level `p = 2r ≥ 6`. -/
theorem isNormalizedTrace_circle_prod_sphere_fin_zero_iff :
    ∀ (r : ℕ), 3 ≤ r →
      ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
        (_ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (K : Knot.Link (𝓡 3) M 0) (TK : Knot.Tube K)
        (t : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)),
        IsNormalizedTrace r o TK t ↔ t = 1 := by
  intro r hr M _ _ _ o φ K TK t
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  obtain ⟨A, hA⟩ := exists_unit_eq_root (r := r) (by omega)
  rw [isNormalizedTrace_iff_isLinkTrace r hr A hA]
  exact LinkTraceSanity.isColouredLinkTrace_circle_prod_sphere_fin_zero_iff _ A r (by omega)
    (isPrimitiveRoot_of_eq_root (by omega) A hA) M o φ K TK _ t

/-- Example. A circle fibre of a surface times a circle: for every oriented 3-manifold `(M, o)`
with a diffeomorphism `φ` onto `S¹ × S²` there is a banded knot of `M` which `φ` carries to a
product, the point with the circle coordinate `t` and the disc coordinate `w` going to
`(e^{it}, ψ w)`, and whose normalised trace is `0` at every level `p = 2r ≥ 6`. -/
theorem isNormalizedTrace_circle_prod_sphere_fibre :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (ψ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ (t : ℝ) (w : ℂ), φ (TK 0 (t, w)) = (Circle.exp t, ψ w)) ∧
          ∀ r : ℕ, 3 ≤ r → IsNormalizedTrace r o TK 0 := by
  intro M _ _ _ o φ
  obtain ⟨K, TK, ψ, hψ, h⟩ := exists_isLinkTrace_circle_prod_sphere_fibre o φ
  refine ⟨K, TK, ψ, hψ, fun r hr => ?_⟩
  have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
    ⟨cyclotomic.irreducible_rat (by omega)⟩
  obtain ⟨A, hA⟩ := exists_unit_eq_root (r := r) (by omega)
  exact ⟨hr, A, hA, h _ A r hr (isPrimitiveRoot_of_eq_root (by omega) A hA)⟩

/-- Example. A link in a ball of a surface times a circle has its Kauffman bracket as the
normalised trace, as the source remarks: for every oriented 3-manifold `(M, o)` with a
diffeomorphism `φ` onto `S¹ × S²` there is a banded knot of `M`, an unknot which `φ` carries into
the open ball `(S¹ ∖ {1}) × (S² ∖ {v})`, whose normalised trace at every level `p = 2r ≥ 6` is
`-A ^ 2 - A ^ (-2)`, where `A` is the class of the variable; at the level `p = 6` it is `-1`. -/
theorem isNormalizedTrace_circle_prod_sphere_ball :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
      (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ∃ (K : Knot.Link (𝓡 3) M 1) (TK : Knot.Tube K)
        (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        (∀ p, (φ (TK 0 p)).1 ≠ 1 ∧ (φ (TK 0 p)).2 ≠ v) ∧
          (∀ (r : ℕ), 3 ≤ r → ∀ (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ),
            (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
            IsNormalizedTrace r o TK
              (-((A ^ 2 : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ) :
                AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) -
                  ((A ^ 2)⁻¹ : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ))) ∧
          IsNormalizedTrace 3 o TK (-1) := by
  intro M _ _ _ o φ
  obtain ⟨K, TK, v, hball, h⟩ := LinkTraceSanity.isLinkTrace_circle_prod_sphere_ball M o φ
  have key : ∀ (r : ℕ), 3 ≤ r → ∀ (A : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ),
      (A : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) = AdjoinRoot.root _ →
      IsNormalizedTrace r o TK
        (-((A ^ 2 : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ) :
          AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)) -
            ((A ^ 2)⁻¹ : (AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ))ˣ)) := by
    intro r hr A hA
    have : Fact (Irreducible (cyclotomic (2 * (2 * r)) ℚ)) :=
      ⟨cyclotomic.irreducible_rat (by omega)⟩
    exact ⟨hr, A, hA, (h _ A r (by omega) (isPrimitiveRoot_of_eq_root (by omega) A hA)).2⟩
  refine ⟨K, TK, v, hball, key, ?_⟩
  obtain ⟨A, hA⟩ := exists_unit_eq_root (r := 3) (by omega)
  have h3 := key 3 le_rfl A hA
  rw [neg_sq_sub_inv_sq_three A hA] at h3
  exact h3

/-- Non-example. A banded link in a manifold that is not compact has no normalised trace: the
manifold has no surgery presentation. -/
theorem not_isNormalizedTrace_of_noncompactSpace :
    ∀ (r : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [NoncompactSpace M] (o : Manifold.Orientation (𝓡 3) M) (k : ℕ)
      (K : Knot.Link (𝓡 3) M k) (TK : Knot.Tube K)
      (t : AdjoinRoot (cyclotomic (2 * (2 * r)) ℚ)), ¬ IsNormalizedTrace r o TK t := by
  rintro r M _ _ _ _ o k K TK t ⟨-, A, -, h⟩
  exact LinkTraceSanity.not_isColouredLinkTrace_of_noncompactSpace _ A r M o k K TK _ t h

end WRT.NormalizedTraceSanity
