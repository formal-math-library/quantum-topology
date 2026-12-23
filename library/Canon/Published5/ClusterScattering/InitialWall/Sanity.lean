import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Cluster.Scattering.Consistent.Sanity
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls
import Canon.Published5.ClusterScattering.InitialWall

/-!
# Tests for the initial walls of a cluster scattering diagram

The general tests give the data of an initial wall, show that it is incoming, and compare it with
the initial walls of the library's cluster scattering diagrams: it is the only wall that satisfies
`Cluster.Wall.IsInitial`, and every cluster scattering diagram contains it.  The examples are
type `A₂`, where the initial walls are the lines `x₁ = 0` and `x₂ = 0` with the functions
`1 + z ^ (0, 1)` and `1 + z ^ (-1, 0)`, and the fixed data of rank two with any multipliers.
-/

namespace Published5.Scattering.InitialWallSanity

open Cluster

section General

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable (hB : ∀ i j : ex, B i j = -B j i) (hI : Function.Injective B.mulVec)

/-- The initial wall of `j` is supported on the whole coordinate hyperplane of `j`. -/
theorem initialWall_support (j : ex) : (initialWall hB hI k j).support = {x | x j = 0} := by
  classical
  ext x
  change ∑ i, ((wallNormal (Finsupp.single j 1) i : ℤ) : ℝ) * x i = 0 ↔ x j = 0
  rw [Finset.sum_eq_single (j : ι)]
  · simp [wallNormal]
  · intro i _ hij
    by_cases hi : i ∈ ex
    · have h := Subtype.val_injective.extend_apply
        (fun l => ((Finsupp.single j 1 : ex →₀ ℕ) l : ℤ)) (0 : ι → ℤ) ⟨i, hi⟩
      have hne : (⟨i, hi⟩ : ex) ≠ j := fun h => hij (congrArg Subtype.val h)
      rw [Finsupp.single_eq_of_ne hne] at h
      simp only [wallNormal, h]
      simp
    · have h := Function.extend_apply' (f := (Subtype.val : ex → ι))
        (fun l => ((Finsupp.single j 1 : ex →₀ ℕ) l : ℤ)) (0 : ι → ℤ) i fun ⟨l, hl⟩ => hi (hl ▸ l.2)
      simp only [wallNormal, h]
      simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The wall function of an initial wall is `1 + X`. -/
theorem initialWall_series (j : ex) : (initialWall hB hI k j).series = 1 + PowerSeries.X :=
  rfl

/-- The variable `X` stands for the monomial whose exponent `v j = p*(e j)` is the column `j` of
the matrix. -/
theorem wallExponent_initialWall_normal (j : ex) (i : ι) :
    wallExponent B (initialWall hB hI k j).normal i = B i j := by
  classical
  change ∑ l, B i l * ((Finsupp.single j 1 : ex →₀ ℕ) l : ℤ) = B i j
  simp [Finsupp.single_apply]

/-- Crossing the initial wall of `j` towards its positive side multiplies a monomial that contains
`A j ^ (-1)` by `1 + X j`, for every quantum parameter: the binomial of the exchange relation at
`j`. -/
theorem crossing_initialWall [DecidableEq ι] (q : kˣ) (j : ex) {m : ι → ℤ} (hm : m j = -1) :
    (initialWall hB hI k j).crossing q 1 m = 1 + MvPowerSeries.X j := by
  have hh : wallHeight (initialWall hB hI k j).normal m = -1 := (wallHeight_single j m).trans hm
  ext ν
  rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
  by_cases hν : ∃ i : ℕ, ν = i • (initialWall hB hI k j).normal
  · obtain ⟨i, rfl⟩ := hν
    have hi : i • (initialWall hB hI k j).normal = Finsupp.single j i := by
      change i • Finsupp.single j 1 = _
      rw [Finsupp.smul_single_one]
    rw [Wall.coeff_crossing_nsmul, hh, ConsistentSanity.crossingSeries_of_ne _ _ _ (by decide),
      ConsistentSanity.wallFactor_neg_one, PowerSeries.coeff_rescale, initialWall_series, map_add,
      PowerSeries.coeff_one, PowerSeries.coeff_X, hi, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_mul, mul_neg_one, zpow_neg, zpow_natCast, inv_mul_cancel, Units.val_one, one_mul]
    simp [(Finsupp.single_injective j).eq_iff]
  · rw [Wall.coeff_crossing_eq_zero _ _ _ _ fun i hi => hν ⟨i, hi⟩,
      if_neg fun h => hν ⟨0, by simp [h]⟩, if_neg fun h => hν ⟨1, by rw [h, one_smul]; rfl⟩,
      add_zero]

/-- The initial walls are incoming: the exponent `v j` lies on the hyperplane of `e j`. -/
theorem initialWall_isIncoming (j : ex) : (initialWall hB hI k j).IsIncoming := by
  change (Int.cast ∘ wallExponent B (initialWall hB hI k j).normal : ι → ℝ) ∈
    (initialWall hB hI k j).support
  rw [initialWall_support]
  change ((wallExponent B (initialWall hB hI k j).normal j : ℤ) : ℝ) = 0
  rw [wallExponent_initialWall_normal]
  have := hB j j
  exact_mod_cast (by omega : B j j = 0)

/-- The initial walls of two exchangeable indices are different. -/
theorem initialWall_injective : Function.Injective (initialWall hB hI k) := fun i j h =>
  (Finsupp.single_eq_single_iff _ _ _ _).1 (congrArg Wall.normal h) |>.resolve_right (by simp) |>.1

/-- The initial wall of `j` is the only wall that the library calls initial for `j`. -/
theorem isInitial_iff (W : Wall B k) (j : ex) :
    W.IsInitial j ↔ W = initialWall W.skew W.injective k j := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨_, _, _, _, _, _, _, _, _⟩ := W
    subst h₁ h₂ h₃
    rfl
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩

/-- Every cluster scattering diagram of the seed contains its initial walls, and its other walls
are outgoing. -/
theorem mem_walls_of_isClusterDiagram [DecidableEq ι] {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+}
    (h : 𝔇.IsClusterDiagram d) :
    Set.range (initialWall hB hI k) ⊆ 𝔇.walls ∧
      ∀ W ∈ 𝔇.walls, W.IsIncoming → W ∈ Set.range (initialWall hB hI k) := by
  refine ⟨?_, fun W hW hin => ?_⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨W, hW, hj⟩ := h.2.2.1 j
    rwa [(isInitial_iff W j).1 hj] at hW
  · by_contra hne
    exact h.2.2.2 W hW (fun j hj => hne ⟨j, ((isInitial_iff W j).1 hj).symm⟩) hin

end General

section TypeA2

open WallSanity

/-- The initial walls of type `A₂` over the rationals. -/
noncomputable def a2InitialWall (j : Fin 2) : Wall a2B ℚ :=
  initialWall a2B_skew a2B_injective ℚ ⟨j, Finset.mem_univ j⟩

/-- In type `A₂` the initial walls are the line `x₁ = 0` with the function `1 + A₂` and the line
`x₂ = 0` with the function `1 + A₁⁻¹`, where `A₁` and `A₂` are the monomials of exponents `(1, 0)`
and `(0, 1)`. -/
theorem a2_initialWalls :
    (a2InitialWall 0).support = {x | x 0 = 0} ∧ (a2InitialWall 1).support = {x | x 1 = 0} ∧
      (a2InitialWall 0).series = 1 + PowerSeries.X ∧ (a2InitialWall 1).series = 1 + PowerSeries.X ∧
      wallExponent a2B (a2InitialWall 0).normal = ![0, 1] ∧
      wallExponent a2B (a2InitialWall 1).normal = ![-1, 0] := by
  refine ⟨initialWall_support _ _ _, initialWall_support _ _ _, rfl, rfl, ?_, ?_⟩ <;>
    funext i <;> rw [a2InitialWall, wallExponent_initialWall_normal] <;> fin_cases i <;> rfl

/-- These are the walls `a2Wall1` and `a2Wall2` of the tests for walls. -/
theorem a2InitialWall_eq : a2InitialWall 0 = a2Wall1 ∧ a2InitialWall 1 = a2Wall2 := by
  constructor
  · exact ((isInitial_iff a2Wall1 ⟨0, Finset.mem_univ 0⟩).1
      ⟨rfl, by simp [a2Wall1, mkWall, a2e], rfl⟩).symm
  · exact ((isInitial_iff a2Wall2 ⟨1, Finset.mem_univ 1⟩).1
      ⟨rfl, by simp [a2Wall2, mkWall, a2e], rfl⟩).symm

/-- The ray of `(1, -1)` with its function `1 + X`, the third wall of type `A₂`, is no initial
wall. -/
theorem a2Wall3_ne (j : Fin 2) : a2Wall3 ≠ a2InitialWall j := by
  intro h
  have hdeg := congrArg (fun W : Wall a2B ℚ => W.normal.degree) h
  change (a2e 0 + a2e 1).degree = (Finsupp.single _ 1).degree at hdeg
  simp [a2e] at hdeg

/-- The half `x₁ = 0`, `x₂ ≥ 0` of the first line is no initial wall of type `A₂`, though a wall
with this support has the normal of the initial wall. -/
theorem a2_half_ne (W : Wall a2B ℚ) (hW : W.support = {x | x 0 = 0 ∧ 0 ≤ x 1}) (j : Fin 2) :
    W ≠ a2InitialWall j := by
  intro h
  rw [h, a2InitialWall, initialWall_support] at hW
  fin_cases j
  · have h1 : (0 : ℝ) ≤ -1 := ((Set.ext_iff.1 hW ![0, -1]).1 rfl).2
    norm_num at h1
  · exact one_ne_zero ((Set.ext_iff.1 hW ![1, 0]).1 rfl).1

end TypeA2

section RankTwo

open WallSanity

/-- The form of the fixed data of rank two with `{e₁, e₂} = 1`, for the common multiple `D` of the
multipliers. -/
def rankTwoB (D : ℕ) : Matrix (Fin 2) (Finset.univ : Finset (Fin 2)) ℤ :=
  (D : ℤ) • a2B

/-- The form is skew-symmetric. -/
theorem rankTwoB_skew (D : ℕ) (i j : (Finset.univ : Finset (Fin 2))) :
    rankTwoB D i j = -rankTwoB D j i := by
  rw [rankTwoB, Matrix.smul_apply, Matrix.smul_apply, a2B_skew, smul_neg]

/-- The form satisfies the Injectivity Assumption. -/
theorem rankTwoB_injective {D : ℕ} (hD : D ≠ 0) : Function.Injective (rankTwoB D).mulVec := by
  intro x y h
  rw [rankTwoB, Matrix.smul_mulVec, Matrix.smul_mulVec] at h
  exact a2B_injective (smul_right_injective _ (Int.natCast_ne_zero.2 hD) h)

/-- In rank two, for the multipliers `b` and `c`, the wall functions of the initial walls are
`1 + A₂ ^ c` and `1 + A₁ ^ (-b)`. -/
theorem wallExponent_rankTwo (b c : ℕ+) :
    ∃ hD : multiplierLcm ![b, c] ≠ 0, HasMultipliers (rankTwoB (multiplierLcm ![b, c])) ![b, c] ∧
      wallExponent (rankTwoB (multiplierLcm ![b, c])) (initialWall (rankTwoB_skew _)
        (rankTwoB_injective hD) ℚ ⟨0, Finset.mem_univ 0⟩).normal = dualBasisPoint ![b, c] ![0, c] ∧
      wallExponent (rankTwoB (multiplierLcm ![b, c])) (initialWall (rankTwoB_skew _)
        (rankTwoB_injective hD) ℚ ⟨1, Finset.mem_univ 1⟩).normal =
          dualBasisPoint ![b, c] ![-b, 0] := by
  have hdvd (i : Fin 2) : ((![b, c] i : ℕ+) : ℕ) ∣ multiplierLcm ![b, c] :=
    Finset.dvd_lcm (Finset.mem_univ i)
  have hD : multiplierLcm ![b, c] ≠ 0 := by
    simp [multiplierLcm, Finset.lcm_eq_zero_iff]
  refine ⟨hD, fun i j => ⟨(Dvd.intro _ rfl).mul_left _, (Dvd.intro _ rfl).mul_left _⟩, ?_, ?_⟩ <;>
    funext i <;> rw [wallExponent_initialWall_normal]
  · fin_cases i
    · simp [rankTwoB, a2B, dualBasisPoint]
    · have h := Nat.div_mul_cancel (hdvd 1)
      simp [rankTwoB, a2B, dualBasisPoint] at h ⊢
      exact_mod_cast h.symm
  · fin_cases i
    · have h := Nat.div_mul_cancel (hdvd 0)
      simp [rankTwoB, a2B, dualBasisPoint] at h ⊢
      exact_mod_cast h.symm
    · simp [rankTwoB, a2B, dualBasisPoint]

end RankTwo

end Published5.Scattering.InitialWallSanity
