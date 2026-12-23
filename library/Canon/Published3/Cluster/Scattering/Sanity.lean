/-
Tests for initial walls, general points and generic paths.
-/
import Canon.Cluster.Scattering.Consistent.Sanity
import Canon.Lemmas.Links3.Cluster.GeneralPoint
import Canon.Lemmas.Links3.Cluster.PlaneCovector
import Canon.Published3.Cluster.Scattering

/-!
# Tests

* The initial walls are those of the library's cluster scattering diagrams; they are incoming; the
  two initial walls of type `A₂`.
* General points of the line, the plane and of space; the walls of a diagram through a general point
  have the same normal.
* A generic path in the plane; paths that are not generic; a generic path can be used for every
  scattering diagram.
-/

namespace Published3.Cluster.ScatteringSanity

open Matrix _root_.Cluster WallSanity DiagramSanity

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]

/-! ### Initial walls -/

/-- The initial wall of `j` is the only wall with the normal `e j`, the whole hyperplane as its
support and the function `1 + X`. -/
theorem isInitial_iff (skew : ∀ i l : ex, B i l = -B l i) (injective : Function.Injective B.mulVec)
    (j : ex) (W : Wall B k) : W.IsInitial j ↔ W = initialWall skew injective j := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact Wall.eq_of_data h2 h1 h3
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩

/-- The initial walls are incoming. -/
theorem isIncoming_initialWall (skew : ∀ i l : ex, B i l = -B l i)
    (injective : Function.Injective B.mulVec) (j : ex) :
    (initialWall skew injective j : Wall B k).IsIncoming := by
  change intPairing (wallNormal (Finsupp.single j 1))
    (fun i => (wallExponent B (Finsupp.single j 1) i : ℝ)) = 0
  rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal skew, Int.cast_zero]

/-- In type `A₂` the initial wall of the first index is the line of the second coordinate, and it
carries the function `1 + X`. -/
theorem initialWall_a2 : initialWall a2B_skew a2B_injective ⟨0, Finset.mem_univ 0⟩ = a2Wall1 ∧
    (initialWall a2B_skew a2B_injective ⟨0, Finset.mem_univ 0⟩ : Wall a2B ℚ).support =
      {x | x 0 = 0} := by
  have h := ((isInitial_iff a2B_skew a2B_injective _ _).mp ConsistentSanity.a2Wall1_isInitial).symm
  exact ⟨h, h ▸ a2Wall1_support⟩

/-! ### General points -/

/-- In the plane all points but the origin are general. -/
theorem isGeneral_plane_iff (x : Fin 2 → ℝ) : IsGeneral x ↔ x ≠ 0 := by
  constructor
  · rintro h rfl
    have h1 := Set.ext_iff.1 (h ![1, 0] ![0, 1] (by decide) (by decide) (by simp [intPairing_plane])
      (by simp [intPairing_plane])) ![0, 1]
    simp [intPairing_plane] at h1
  · exact fun hx c c' hc hc' => setOf_intPairing_plane_eq hx hc hc'

/-- The point `(1, 1, 1)` of space lies on several rational planes and is not general. -/
theorem not_isGeneral_space : ¬ IsGeneral (fun _ : Fin 3 => (1 : ℝ)) := by
  intro h
  have h1 := Set.ext_iff.1 (h ![1, -1, 0] ![0, 1, -1] (by decide) (by decide)
    (by simp [intPairing, dotProduct, Fin.sum_univ_three])
    (by simp [intPairing, dotProduct, Fin.sum_univ_three])) ![0, 0, 1]
  simp [intPairing, dotProduct, Fin.sum_univ_three] at h1

/-- All walls of a scattering diagram through a general point have the same normal, so that their
functions are series in the same monomial. -/
theorem normal_eq_of_isGeneral {𝔇 : ScatteringDiagram B k} {x : ι → ℝ} (h : IsGeneral x)
    {W W' : Wall B k} (_ : W ∈ 𝔇.walls) (_ : W' ∈ 𝔇.walls) (hW : x ∈ W.support)
    (hW' : x ∈ W'.support) : W.normal = W'.normal :=
  ((isGeneral_iff_of_eq_zero (_root_.Cluster.wallNormal_ne_zero W'.normal_ne_zero')
    (W'.intPairing_eq_zero hW')).1 h).normal_eq W'.normal_primitive W.normal_primitive
      (W.intPairing_eq_zero hW)

/-! ### Generic paths -/

/-- The straight path from `(-1, √2)` to `(1, √2)` in the plane is generic. -/
theorem isGenericPath_line : IsGenericPath fun t : ℝ => ![2 * t - 1, Real.sqrt 2] := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ![2 * t - 1, Real.sqrt 2]) ![2, 0] t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
    · exact hasDerivAt_const t _
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨?_, fun t _ => ⟨?_, (isGeneral_plane_iff _).2 fun h => h2 (congrFun h 1)⟩, fun c hc =>
    ⟨?_, ?_, fun t _ h => ?_⟩⟩
  · rw [contDiff_pi]
    intro i
    fin_cases i
    · exact (contDiff_const.mul contDiff_id).sub contDiff_const
    · exact contDiff_const
  · rw [(hd t).deriv]
    exact fun h => two_ne_zero (congrFun h 0)
  · simpa using intPairing_plane_ne_zero hc (a := -1) (by decide) irrational_sqrt_two
  · have h := intPairing_plane_ne_zero hc one_ne_zero irrational_sqrt_two
    norm_num at h ⊢
    exact h
  · rw [(hd t).deriv]
    simp only [intPairing_plane, cons_val_zero, cons_val_one] at h ⊢
    intro h3
    have h0 : (c 0 : ℝ) = 0 := by linarith
    rw [h0, zero_mul, zero_add] at h
    have h1 : (c 1 : ℝ) = 0 := (mul_eq_zero.mp h).resolve_right h2
    refine hc (funext fun i => ?_)
    fin_cases i
    exacts [by exact_mod_cast h0, by exact_mod_cast h1]

/-- A path through the origin of the plane is not generic. -/
theorem not_isGenericPath_of_zero {γ : ℝ → Fin 2 → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : γ t = 0) : ¬ IsGenericPath γ :=
  fun hγ => (isGeneral_plane_iff _).1 (hγ.2.1 t ht).2 h

/-- A path that starts on a rational hyperplane is not generic. -/
theorem not_isGenericPath_of_endpoint :
    ¬ IsGenericPath fun t : ℝ => ![2 * t, Real.sqrt 2] :=
  fun h => (h.2.2 ![1, 0] (by decide)).1 (by simp [intPairing_plane])

/-- A path that touches a rational line is not generic. -/
theorem not_isGenericPath_of_tangent :
    ¬ IsGenericPath fun t : ℝ => ![(2 * t - 1) ^ 2, Real.sqrt 2 + t] := by
  intro h
  have hd : HasDerivAt (fun t : ℝ => ![(2 * t - 1) ^ 2, Real.sqrt 2 + t]) ![0, 1] (1 / 2) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have h1 := (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul (2 : ℝ)).sub_const 1).pow 2
      norm_num at h1
      exact h1
    · exact (hasDerivAt_id' (1 / 2 : ℝ)).const_add _
  refine (h.2.2 ![1, 0] (by decide)).2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
    (by norm_num [intPairing_plane]) ?_
  rw [hd.deriv]
  simp [intPairing_plane]

/-- A constant path is not generic. -/
theorem not_isGenericPath_const (x : ι → ℝ) : ¬ IsGenericPath fun _ => x :=
  fun h => (h.2.1 0 ⟨le_rfl, zero_le_one⟩).1 (deriv_const 0 x)

/-- Path-ordered products along a generic path are defined for all scattering diagrams. -/
theorem isAdmissiblePath_of_isGenericPath [DecidableEq ι] {γ : ℝ → ι → ℝ} (h : IsGenericPath γ)
    (𝔇 : ScatteringDiagram B k) : 𝔇.IsAdmissiblePath γ :=
  (isGenericPath_iff.1 h).isAdmissiblePath 𝔇

end Published3.Cluster.ScatteringSanity
