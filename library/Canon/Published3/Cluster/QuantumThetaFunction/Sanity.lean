/-
Tests for the quantum theta functions of a seed.
-/
import Canon.Cluster.QuantumSeedTorus
import Canon.Cluster.Scattering.BrokenLine.Sanity
import Canon.Cluster.Scattering.ClusterDiagram.Sanity
import Canon.Cluster.Scattering.Theta.Sanity
import Canon.Lemmas.Cluster.ToricFrame
import Canon.Lemmas.Links3.Cluster.ThetaTypeA
import Canon.Published3.Cluster.QuantumThetaFunction

/-!
# Tests for the quantum theta functions of a seed

A tropical point has at most one theta function, whatever diagram is chosen, and it lies in the
quantum torus of the seed.  For the parameter `1` it is the classical theta function.  The theta
function of `0` is `1`, and those of the points of the positive chamber are the cluster monomials of
the seed.  In type `A₁` with one frozen variable the mutated cluster variable and its square are
theta functions, and the inverse of the cluster variable is not.
-/

namespace Published3.IsThetaFunction

open Cluster

section General

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {S : QuantumSeed v F ex} {m : ι → ℤ}
  {x y : F}

/-- The theta function is an element of the quantum torus of the seed. -/
theorem mem_quantumTorus (h : IsThetaFunction S m x) : x ∈ S.quantumTorus := by
  obtain ⟨-, -, θ, -, -, -, rfl⟩ := h
  exact Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _

/-- The theta functions of the points of the positive chamber are the cluster monomials. -/
theorem eq_monomial (h : IsThetaFunction S m x) (hm : ∀ i ∈ ex, 0 ≤ m i) : x = S.M m := by
  obtain ⟨d, 𝔇, θ, -, h𝔇, hθ, rfl⟩ := h
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber ex
  have : θ = Finsupp.single m 1 := by
    ext a
    rw [← hθ Q hQ hli, Finsupp.single_apply]
    rcases eq_or_ne m 0 with rfl | h0
    · rw [BrokenLineSanity.quantumTheta_zero]
      simp only [eq_comm]
    · rw [BrokenLineSanity.quantumTheta_of_mem_positiveChamber (QuantumDiagram.skew h𝔇) 𝔇 _ h0
        (fun i hi => Int.cast_nonneg (hm i hi)) fun j => ?_]
      · simp only [eq_comm]
      · rw [intPairing_wallNormal_single]
        exact pos_of_mem_interior_positiveChamber hQ hli j.2
  rw [this, Finsupp.linearCombination_single, one_smul]

/-- The theta function of `0` is `1`. -/
theorem eq_one (h : IsThetaFunction S 0 x) : x = 1 := by
  rw [h.eq_monomial fun _ _ => le_rfl]
  exact QuantumSeed.M_zero S

/-- **A tropical point has at most one theta function.** -/
theorem unique (hx : IsThetaFunction S m x) (hy : IsThetaFunction S m y) : x = y := by
  rcases isEmpty_or_nonempty ex with he | ⟨⟨i⟩⟩
  · rw [hx.eq_monomial fun i hi => he.elim ⟨i, hi⟩, hy.eq_monomial fun i hi => he.elim ⟨i, hi⟩]
  obtain ⟨d, 𝔇, θ, hd, h𝔇, hθ, rfl⟩ := hx
  obtain ⟨d', 𝔇', θ', hd', h𝔇', hθ', rfl⟩ := hy
  obtain rfl : d = d' := by
    have := (hd i i).symm.trans (hd' i i)
    simpa using this
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber ex
  congr 1
  ext a
  rw [← hθ Q hQ hli, ← hθ' Q hQ hli,
    QuantumDiagram.quantumTheta_eq h𝔇 h𝔇' (.of_linearIndependent hli)]

/-- Link.  For the parameter `1` the theta function has the coefficients of the classical theta
function `Cluster.ScatteringDiagram.theta` of every cluster scattering diagram of the seed. -/
theorem exists_theta {S : QuantumSeed (1 : kˣ) F ex} (h : IsThetaFunction S m x)
    {𝔇 : ScatteringDiagram S.B k} (h𝔇 : 𝔇.IsClusterDiagram 1) :
    ∃ θ : (ι → ℤ) →₀ k, x = Finsupp.linearCombination k S.M θ ∧
      ∀ Q ∈ interior (positiveChamber ex), LinearIndependent ℚ Q → 𝔇.theta Q m = θ := by
  obtain ⟨d, 𝔇', θ, -, h𝔇', hθ, rfl⟩ := h
  refine ⟨θ, rfl, fun Q hQ hli => ?_⟩
  rw [one_pow] at h𝔇' hθ
  rw [← hθ Q hQ hli, ThetaSanity.theta_eq_quantumTheta_one]
  exact funext fun a => QuantumDiagram.quantumTheta_eq
    ((ClusterDiagramSanity.isClusterDiagram_one_iff 𝔇).1 h𝔇) h𝔇' (.of_linearIndependent hli) m a

end General

section TypeA

open TorusModel

/-- The mutated cluster variable of type `A₁` is the theta function of `(-1, 0)`. -/
theorem mutated (v : ℚˣ) : IsThetaFunction (seedA₁ v) ![-1, 0]
    ((seedA₁ v).M ![-1, 0] + (seedA₁ v).M ![-1, 1]) := by
  obtain ⟨𝔇, h⟩ := ThetaTypeA.exists_isQuantumClusterDiagram v (v ^ 1)
  exact ⟨1, 𝔇, _, ThetaTypeA.mul_apply v, h, fun Q hQ hli => ThetaTypeA.quantumTheta_one h hli
    (pos_of_mem_interior_positiveChamber hQ hli (Finset.mem_singleton_self 0)), by simp⟩

/-- The square of the mutated cluster variable is the theta function of `(-2, 0)`.  Its two middle
terms commute up to `v ^ 2`, so that the middle coefficient is `v⁻¹ + v`. -/
theorem mutated_sq (v : ℚˣ) : IsThetaFunction (seedA₁ v) ![-2, 0]
    (((seedA₁ v).M ![-1, 0] + (seedA₁ v).M ![-1, 1]) ^ 2) := by
  obtain ⟨𝔇, h⟩ := ThetaTypeA.exists_isQuantumClusterDiagram v (v ^ 1)
  refine ⟨1, 𝔇, _, ThetaTypeA.mul_apply v, h, fun Q hQ hli => ThetaTypeA.quantumTheta_two h hli
    (pos_of_mem_interior_positiveChamber hQ hli (Finset.mem_singleton_self 0)), ?_⟩
  rw [ThetaTypeA.add_sq_eq, pow_one]

/-- The inverse of the cluster variable is not the theta function of `(-1, 0)`. -/
theorem not_inv (v : ℚˣ) :
    ¬ IsThetaFunction (seedA₁ v) ![-1, 0] ((seedA₁ v).M ![-1, 0]) := fun h =>
  (seedA₁ v).M_ne_zero ![-1, 1] (left_eq_add.1 (h.unique (mutated v)))

end TypeA

end Published3.IsThetaFunction
