/-
Tests of the Rochlin invariant through the Casson invariant.
-/
import Canon.WRT.RochlinInvariant
import Canon.WRT.CassonInvariant.Sanity

/-!
# Tests of `WRT.IsRochlinValue`

* The class modulo `2` of a rational number that is an integer: the classes of `0`, `2`, `-1`
  and `1`; the class of an integer is `0` exactly when it is even; a number that is not an
  integer has no class, and an integer has one class only; the class of a sum is the sum of the
  classes, and a number and its negative have the same class.
* On manifolds: the definition through integers; an integer Casson value gives a Rochlin value;
  a manifold with a Rochlin value is an integral homology sphere; invariance under
  orientation-preserving diffeomorphisms; where the Casson invariant has one value only, so has
  the Rochlin invariant; Euclidean space and real projective space have no Rochlin value.
* The 3-sphere has the Rochlin value `0`.
* The Poincaré homology sphere, surgery on the left-handed trefoil with framing `-1`, has the
  Rochlin value `1`, with either orientation; the two surgeries with framing `±1` on the
  figure-eight knot have the Rochlin value `1`.
-/

namespace WRT

open scoped Manifold ContDiff
open Metric

/-! ### The class modulo `2` -/

namespace IsRochlinValue

/-- For an integer `n`, the class is that of `n` in `ℤ/2ℤ`, and no other element. -/
theorem isReduction_intCast (n : ℤ) (c : ZMod 2) : IsReduction (n : ℚ) c ↔ c = (n : ZMod 2) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Int.cast_injective hk]
  · rintro rfl
    exact ⟨n, rfl, rfl⟩

/-- Value. The class of `0` is `0`. -/
theorem isReduction_zero : IsReduction 0 0 :=
  ⟨0, by simp, by simp⟩

/-- Value. The class of `2` is `0`. -/
theorem isReduction_two : IsReduction 2 0 :=
  ⟨2, by simp, by decide⟩

/-- Value. The class of `-1` is `1`. -/
theorem isReduction_neg_one : IsReduction (-1) 1 :=
  ⟨-1, by simp, by decide⟩

/-- Value. The class of `1` is `1`. -/
theorem isReduction_one : IsReduction 1 1 :=
  ⟨1, by simp, by decide⟩

/-- Non-example. The class of `-1` is not `0`. -/
theorem not_isReduction_neg_one_zero : ¬IsReduction (-1) 0 := by
  have h := (isReduction_intCast (-1) 0).not.2 (by decide)
  simpa using h

/-- Non-example. The number `1/2` is not an integer and has no class. -/
theorem not_isReduction_half (c : ZMod 2) : ¬IsReduction (1 / 2) c := by
  rintro ⟨n, hn, -⟩
  have h2 : (2 : ℚ) * n = 1 := by rw [← hn]; norm_num
  have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
  omega

/-- A rational number has at most one class. -/
theorem IsReduction.unique {l : ℚ} {c c' : ZMod 2} (h : IsReduction l c) (h' : IsReduction l c') :
    c = c' := by
  obtain ⟨n, hn, rfl⟩ := h
  obtain ⟨n', hn', rfl⟩ := h'
  rw [Int.cast_injective (hn.symm.trans hn')]

/-- The class of an integer is `0` exactly when the integer is even. -/
theorem isReduction_zero_iff_even (n : ℤ) : IsReduction (n : ℚ) 0 ↔ Even n := by
  rw [isReduction_intCast, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  rfl

/-- The class of a sum is the sum of the classes. -/
theorem IsReduction.add {l l' : ℚ} {c c' : ZMod 2} (h : IsReduction l c)
    (h' : IsReduction l' c') : IsReduction (l + l') (c + c') := by
  obtain ⟨n, rfl, rfl⟩ := h
  obtain ⟨n', rfl, rfl⟩ := h'
  exact ⟨n + n', by push_cast; rfl, by push_cast; rfl⟩

/-- A number and its negative have the same class. -/
theorem IsReduction.neg {l : ℚ} {c : ZMod 2} (h : IsReduction l c) : IsReduction (-l) c := by
  obtain ⟨n, rfl, rfl⟩ := h
  refine ⟨-n, by push_cast; rfl, ?_⟩
  rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]

end IsRochlinValue

/-! ### Manifolds -/

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The definition through integers: `c` is a Rochlin value of `(M, o)` exactly when it is the
class modulo `2` of an integer that is a Casson value of `(M, o)`. -/
theorem isRochlinValue_iff (c : ZMod 2) :
    IsRochlinValue M o c ↔ ∃ n : ℤ, IsCassonValue M o n ∧ c = (n : ZMod 2) := by
  constructor
  · rintro ⟨-, l, hl, n, rfl, rfl⟩
    exact ⟨n, hl, rfl⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨hn.isIntegralHomologySphere, n, hn, n, rfl, rfl⟩

/-- An integer Casson value gives the Rochlin value that is its class modulo `2`. -/
theorem IsCassonValue.isRochlinValue {n : ℤ} (h : IsCassonValue M o n) :
    IsRochlinValue M o (n : ZMod 2) :=
  ⟨h.isIntegralHomologySphere, n, h, n, rfl, rfl⟩

/-- A manifold with a Rochlin value is an integral homology sphere. -/
theorem IsRochlinValue.isIntegralHomologySphere {c : ZMod 2} (h : IsRochlinValue M o c) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M := by
  exact h.1

/-- A Rochlin value of `(M, o)` is a Rochlin value of every oriented manifold related to
`(M, o)` by an orientation-preserving diffeomorphism. -/
theorem IsRochlinValue.of_diffeomorphic {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {c : ZMod 2} (h : IsRochlinValue M o c)
    (hd : o.Diffeomorphic o') : IsRochlinValue M' o' c := by
  obtain ⟨-, l, hl, hc⟩ := h
  exact ⟨(hl.of_diffeomorphic hd).isIntegralHomologySphere, l, hl.of_diffeomorphic hd, hc⟩

/-- Where the Casson invariant has one value only, the Rochlin invariant has one value only. -/
theorem IsRochlinValue.unique
    (hV : ∀ l l' : ℚ, IsCassonValue M o l → IsCassonValue M o l' → l = l') {c c' : ZMod 2}
    (h : IsRochlinValue M o c) (h' : IsRochlinValue M o c') : c = c' := by
  obtain ⟨-, l, hl, hc⟩ := h
  obtain ⟨-, l', hl', hc'⟩ := h'
  rw [hV l l' hl hl'] at hc
  exact hc.unique hc'

end Manifold

/-! ### Values -/

/-- Non-example. Euclidean space `ℝ³` is not an integral homology sphere and has no Rochlin
value. -/
theorem not_isRochlinValue_euclidean (c : ZMod 2) :
    ¬IsRochlinValue (EuclideanSpace ℝ (Fin 3)) (Manifold.Orientation.euclidean 3) c :=
  fun ⟨_, l, hl, _⟩ => not_isCassonValue_euclidean l hl

/-- Non-example. Real projective 3-space has no Rochlin value, for any orientation. -/
theorem not_isRochlinValue_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    (c : ZMod 2) : ¬IsRochlinValue (Manifold3.SphereQuotient Quaternion.signSubgroup) o c :=
  fun ⟨_, l, hl, _⟩ => not_isCassonValue_projectiveSpace o l hl

/-- Value. The 3-sphere has the Rochlin value `0`. -/
theorem isRochlinValue_sphere_zero :
    IsRochlinValue (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) 0 :=
  ⟨isCassonValue_sphere_zero.isIntegralHomologySphere, 0, isCassonValue_sphere_zero,
    IsRochlinValue.isReduction_zero⟩

/-- **The Poincaré homology sphere.**  There are a left-handed trefoil `K`, the closed braid of
`σ₀⁻³ σ₁ σ₂ σ₃` with the vertical field, and an oriented 3-manifold `(M, o)` obtained by surgery
on `K` with framing `-1`, such that `1` is a Rochlin value of `(M, o)` and of `M` with the
opposite orientation: the Casson values are `-1` and `1`. -/
theorem exists_isRochlinValue_poincare :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, false), (0, false), (0, false), (1, true), (2, true), (3, true)] :
            List (Fin (5 - 1) × Bool)) K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -1⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsRochlinValue M o 1 ∧ IsRochlinValue M (-o) 1 := by
  obtain ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, h1, h2⟩ := exists_isCassonValue_poincare
  exact ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs,
    ⟨h1.isIntegralHomologySphere, -1, h1, IsRochlinValue.isReduction_neg_one⟩,
    ⟨h2.isIntegralHomologySphere, 1, h2, IsRochlinValue.isReduction_one⟩⟩

/-- **The figure-eight knot.**  For `s = ±1` there are a figure-eight knot `K`, the closed braid
of `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` with the vertical field, and an oriented 3-manifold `(M, o)` obtained by
surgery on `K` with framing `-s`, and `1` is a Rochlin value of `(M, o)`: the Casson value is
`s`, an odd number. -/
theorem exists_isRochlinValue_figureEight (s : ℤˣ) :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M),
      Braid.IsClosedBraid
          ([(0, true), (1, false), (0, true), (1, false)] : List (Fin (3 - 1) × Bool))
          K.toLink ∧ K.IsBlackboard ∧
        Kirby.IsSurgery (⟨K.toLink.toSphere, fun _ => -((s : ℤˣ) : ℤ)⟩ :
          Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) M o ∧
        IsRochlinValue M o 1 := by
  obtain ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, h⟩ := exists_isCassonValue_figureEight s
  refine ⟨K, M, i₁, i₂, i₃, o, hK, hb, hs, ?_⟩
  have h1 := h.isRochlinValue
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa using h1
  · have e : (((-1 : ℤˣ) : ℤ) : ZMod 2) = 1 := by decide
    rwa [e] at h1

end WRT
