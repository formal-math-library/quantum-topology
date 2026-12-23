/-
Tests for the Thurston complexity as a number.
-/
import Canon.Surface.ThurstonComplexity
import Canon.Surface.ChiMinus.Sanity

/-!
# Tests for `Surface.chiMinus`

The first part shows that the number is well defined: a compact orientable surface has exactly
one complexity in the sense of `Surface.HasChiMinus`, and `Surface.chiMinus` is that number;
a space without a complexity, such as the plane, gets `0`.

The second part computes values: a connected surface of genus `g` with `n` boundary circles has
complexity `max (2 g + n - 2) 0`; the sphere, the torus, the closed disc and the annulus have
complexity `0`; the pair of pants and the one-holed torus have complexity `1`; the closed
surface of genus `g` has complexity `2 g - 2`; the empty surface has complexity `0`.

The third part is about several components: the complexity adds up over disjoint unions, so a
sphere next to a surface of genus two has complexity `2`, not `max (-χ) 0 = 0` of the whole
surface, and surfaces of genus two and three together have complexity `6`.

The last part gives the invariance under homeomorphism and the comparison with the Euler
characteristic of singular homology, `AlgebraicTopology.eulerCharacteristic`.
-/

namespace Surface.ThurstonComplexitySanity

open Metric Surface.ChiMinusSanity

/-! ### The number is well defined -/

/-- Link with `Surface.HasChiMinus`.  If `c` is a complexity of `S`, then the Thurston
complexity of `S` is `c`. -/
theorem chiMinus_eq_of_hasChiMinus {S : Type*} [TopologicalSpace S] {c : ℕ}
    (h : HasChiMinus S c) : chiMinus S = c := by
  have hset : {c' : ℕ | HasChiMinus S c'} = {c} := Set.ext fun c' => hasChiMinus_iff_eq h c'
  unfold chiMinus
  rw [hset, csInf_singleton]

/-- Property.  On a compact orientable surface the relation `Surface.HasChiMinus` is the graph
of `Surface.chiMinus`. -/
theorem hasChiMinus_iff_eq_chiMinus {S : Type*} [TopologicalSpace S] {c : ℕ}
    (h : HasChiMinus S c) (c' : ℕ) : HasChiMinus S c' ↔ c' = chiMinus S := by
  rw [chiMinus_eq_of_hasChiMinus h]
  exact hasChiMinus_iff_eq h c'

/-- Property.  A space has a complexity exactly when `Surface.chiMinus` is one. -/
theorem hasChiMinus_chiMinus_iff (S : Type*) [TopologicalSpace S] :
    HasChiMinus S (chiMinus S) ↔ ∃ c, HasChiMinus S c :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => (chiMinus_eq_of_hasChiMinus h).symm ▸ h⟩

/-- Degenerate case.  A space without a complexity gets the value `0`. -/
theorem chiMinus_eq_zero_of_forall_not {S : Type*} [TopologicalSpace S]
    (h : ∀ c, ¬ HasChiMinus S c) : chiMinus S = 0 := by
  have hset : {c : ℕ | HasChiMinus S c} = ∅ := Set.eq_empty_of_forall_notMem h
  unfold chiMinus
  rw [hset, Nat.sInf_empty]

/-- Degenerate case.  The plane is not compact; it has no complexity and gets the value `0`. -/
theorem chiMinus_plane : chiMinus (EuclideanSpace ℝ (Fin 2)) = 0 :=
  chiMinus_eq_zero_of_forall_not not_hasChiMinus_plane

/-! ### Values -/

/-- Value.  A connected surface of genus `g` with `n` boundary circles, whose Euler
characteristic is `χ = 2 - 2 g - n`, has complexity `max (-χ) 0`. -/
theorem cast_chiMinus_of_isOfType {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : (chiMinus S : ℤ) = max (-(2 - 2 * (g : ℤ) - (n : ℤ))) 0 := by
  rw [chiMinus_eq_of_hasChiMinus (hasChiMinus_of_isOfType h), cast_chiMinusOfType]

/-- Value.  The same in natural numbers, where subtraction stops at zero: `2 g + n - 2`. -/
theorem chiMinus_of_isOfType {S : Type*} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0) : chiMinus S = 2 * g + n - 2 :=
  chiMinus_eq_of_hasChiMinus (hasChiMinus_of_isOfType h)

/-- Example.  The unit sphere of `ℝ³` has complexity `0`, although `-χ = -2`. -/
theorem chiMinus_sphere : chiMinus ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} = 0 :=
  chiMinus_eq_of_hasChiMinus hasChiMinus_sphere

/-- Example.  The torus has complexity `0`. -/
theorem chiMinus_torus : chiMinus (Circle × Circle) = 0 :=
  chiMinus_eq_of_hasChiMinus hasChiMinus_torus

/-- Example.  The closed unit disc of the complex plane has complexity `0`. -/
theorem chiMinus_closedDisc : chiMinus ↥{z : ℂ | ‖z‖ ≤ 1} = 0 :=
  chiMinus_eq_of_hasChiMinus hasChiMinus_closedDisc

/-- Example.  The closed annulus `1/2 ≤ ‖x‖ ≤ 1` of the plane has complexity `0`. -/
theorem chiMinus_annulus :
    chiMinus ↥{x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1} = 0 :=
  chiMinus_eq_of_hasChiMinus hasChiMinus_annulus

/-- Value.  The pair of pants, the closed unit disc of the plane minus two open discs of radius
`1/4`, has genus zero and three boundary circles, so `-χ = 1` and its complexity is `1`. -/
theorem chiMinus_pants :
    chiMinus ↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} = 1 :=
  chiMinus_eq_of_hasChiMinus ((hasChiMinus_pants_iff 1).2 rfl)

/-- Value.  The one-holed torus, the torus minus an open disc around `(1, 1)`, has genus one
and one boundary circle, so `-χ = 1` and its complexity is `1`. -/
theorem chiMinus_oneHoledTorus :
    chiMinus ↥{q : Circle × Circle |
      (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1} = 1 :=
  chiMinus_eq_of_hasChiMinus ((hasChiMinus_oneHoledTorus_iff 1).2 rfl)

/-- Value.  The closed orientable surface of genus `g` has complexity `2 g - 2`, which is `-χ`
for `g ≥ 1` and `0` for the sphere. -/
theorem chiMinus_standard (g : ℕ) : chiMinus (standard g) = 2 * g - 2 :=
  chiMinus_eq_of_hasChiMinus (hasChiMinus_standard g)

/-- Value.  The closed surface of genus two has complexity `2`. -/
theorem chiMinus_standard_two : chiMinus (standard 2) = 2 :=
  chiMinus_standard 2

/-- Value.  The closed surface of genus three has complexity `4`. -/
theorem chiMinus_standard_three : chiMinus (standard 3) = 4 :=
  chiMinus_standard 3

/-- Value.  The closed unit disc of the plane minus `k` open round discs, whose closures are
pairwise disjoint and lie in the open unit disc, has genus zero and `k + 1` boundary circles:
its complexity is `max (k - 1) 0`. -/
theorem chiMinus_disc_with_holes {k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin 2))
    (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (hsub : ∀ i, closedBall (c i) (r i) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :
    chiMinus ↥{x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1 ∧ ∀ i, r i ≤ dist x (c i)} = k - 1 :=
  chiMinus_eq_of_hasChiMinus ((hasChiMinus_disc_with_holes_iff c r hr hsub hdisj (k - 1)).2 rfl)

/-- Example.  The empty surface has complexity `0`. -/
theorem chiMinus_of_isEmpty (S : Type*) [TopologicalSpace S] [IsEmpty S] : chiMinus S = 0 :=
  chiMinus_eq_of_hasChiMinus (hasChiMinus_of_isEmpty S)

/-! ### Several components -/

/-- Property.  The complexity adds up over the disjoint union of two compact orientable
surfaces. -/
theorem chiMinus_sum {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {c d : ℕ}
    (hS : HasChiMinus S c) (hT : HasChiMinus T d) :
    chiMinus (S ⊕ T) = chiMinus S + chiMinus T := by
  rw [chiMinus_eq_of_hasChiMinus (hasChiMinus_sum hS hT), chiMinus_eq_of_hasChiMinus hS,
    chiMinus_eq_of_hasChiMinus hT]

/-- Value.  Two spheres side by side have complexity `0`. -/
theorem chiMinus_two_spheres :
    chiMinus (↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} ⊕
      ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) = 0 :=
  chiMinus_eq_of_hasChiMinus hasChiMinus_two_spheres

/-- Value.  A sphere next to a closed surface of genus two has complexity `2`: each component
is cut off at zero separately, so the sphere contributes `0`, not `-2`; the number
`max (-χ) 0` of the whole surface would be `0`. -/
theorem chiMinus_sphere_sum_standard_two :
    chiMinus (↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} ⊕ standard 2) = 2 :=
  chiMinus_eq_of_hasChiMinus hasChiMinus_sphere_sum_standard_two

/-- Value.  Closed surfaces of genus two and three side by side have complexity `2 + 4`. -/
theorem chiMinus_standard_two_sum_standard_three : chiMinus (standard 2 ⊕ standard 3) = 6 :=
  chiMinus_eq_of_hasChiMinus hasChiMinus_standard_two_sum_standard_three

/-- Value.  A pair of pants next to a one-holed torus has complexity `1 + 1`. -/
theorem chiMinus_pants_sum_oneHoledTorus :
    chiMinus (↥{x : EuclideanSpace ℝ (Fin 2) |
      ‖x‖ ≤ 1 ∧ 1 / 4 ≤ dist x !₂[-(1 / 2), 0] ∧ 1 / 4 ≤ dist x !₂[1 / 2, 0]} ⊕
      ↥{q : Circle × Circle |
        (q.1 : ℂ).re + (q.2 : ℂ).re + 3 * (q.1 : ℂ).re * (q.2 : ℂ).re ≤ 1}) = 2 :=
  chiMinus_eq_of_hasChiMinus ((hasChiMinus_pants_sum_oneHoledTorus_iff 2).2 rfl)

/-! ### Homeomorphisms and the Euler characteristic -/

/-- Property.  Homeomorphic spaces have the same complexity. -/
theorem chiMinus_congr {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) :
    chiMinus S = chiMinus T := by
  unfold chiMinus
  congr 1
  exact Set.ext fun c => hasChiMinus_congr e c

/-- Link with `AlgebraicTopology.eulerCharacteristic`.  If the Euler characteristic of singular
homology of a connected surface of genus `g` with `n` boundary circles is `2 - 2 g - n`, as it
is for every compact surface, then its complexity is `max (-χ) 0`. -/
theorem cast_chiMinus_eq_max_neg_eulerCharacteristic {S : Type} [TopologicalSpace S] {g n : ℕ}
    (h : IsOfType S g n 0)
    (hχ : AlgebraicTopology.eulerCharacteristic S = 2 - 2 * (g : ℤ) - (n : ℤ)) :
    (chiMinus S : ℤ) = max (-AlgebraicTopology.eulerCharacteristic S) 0 := by
  rw [cast_chiMinus_of_isOfType h, hχ]

/-- Link with `AlgebraicTopology.eulerCharacteristic`.  The sphere has Euler characteristic `2`
and complexity `max (-2) 0 = 0`. -/
theorem cast_chiMinus_sphere :
    (chiMinus ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1} : ℤ) =
      max (-AlgebraicTopology.eulerCharacteristic ↥{q : EuclideanSpace ℝ (Fin 3) | ‖q‖ = 1}) 0 := by
  rw [chiMinus_sphere, eulerCharacteristic_sphere]
  norm_num

/-- Link with `AlgebraicTopology.eulerCharacteristic`.  The annulus `S¹ × [0, 1]` has Euler
characteristic `0`: the cut-off is reached with equality and the complexity is `0`. -/
theorem cast_chiMinus_cylinder :
    (chiMinus (Circle × unitInterval) : ℤ) =
      max (-AlgebraicTopology.eulerCharacteristic (Circle × unitInterval)) 0 := by
  have h0 : HasChiMinus (Circle × unitInterval) 0 := (hasChiMinus_cylinder_iff 0).2
    (by rw [AlgebraicTopology.EulerCharacteristicSanity.eulerCharacteristic_annulus]; norm_num)
  exact (hasChiMinus_cylinder_iff _).1 ((hasChiMinus_chiMinus_iff _).2 ⟨0, h0⟩)

end Surface.ThurstonComplexitySanity
