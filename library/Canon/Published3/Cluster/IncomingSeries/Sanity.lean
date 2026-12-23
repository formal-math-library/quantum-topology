import Canon.Cluster.Scattering.ClusterDiagram
import Canon.Published3.Cluster.IncomingSeries
import Mathlib.Data.Finsupp.Notation

/-!
# Properties of the incoming functions

In every cluster scattering diagram the incoming walls have the functions of this notion, and each
of the functions that differ from `1` occurs, on a whole hyperplane.
-/

namespace Published3.IncomingSeriesSanity

open Published3.Cluster

/-- The function of the hyperplane of a vector of the seed. -/
theorem incomingSeries_single (k : Type*) [CommRing k] {ex : Type*} (j : ex) :
    incomingSeries k (Finsupp.single j 1) = 1 + PowerSeries.X :=
  if_pos ⟨j, rfl⟩

/-- The function is `1` exactly at the `n` that are not vectors of the seed. -/
theorem incomingSeries_eq_one_iff (k : Type*) [CommRing k] [Nontrivial k] {ex : Type*}
    (n : ex →₀ ℕ) : incomingSeries k n = 1 ↔ ∀ j, n ≠ Finsupp.single j 1 := by
  rw [incomingSeries]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    refine iff_of_false (fun h => ?_) fun h => h j rfl
    have h1 := congrArg (PowerSeries.coeff 1) h
    simp at h1
  · exact iff_of_true rfl (not_exists.1 h)

/-- In rank two the hyperplane of `e₀ + e₁` has no incoming wall; its outgoing wall in type `A₂` has
the function `1 + X`. -/
theorem incomingSeries_add :
    incomingSeries ℚ (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) = 1 ∧
      incomingSeries ℚ (Finsupp.single 0 1 : Fin 2 →₀ ℕ) = 1 + PowerSeries.X := by
  refine ⟨(incomingSeries_eq_one_iff ℚ _).2 fun j h => ?_, incomingSeries_single ℚ 0⟩
  have h1 := congrArg Finsupp.degree h
  simp at h1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
  {k : Type*} [CommRing k]

/-- An incoming wall of a cluster scattering diagram has the function of its hyperplane. -/
theorem series_eq_incomingSeries {𝔇 : _root_.Cluster.ScatteringDiagram B k} {d : ι → ℕ+}
    (h : 𝔇.IsClusterDiagram d) {W : _root_.Cluster.Wall B k} (hW : W ∈ 𝔇.walls)
    (hi : W.IsIncoming) : W.series = incomingSeries k W.normal := by
  by_contra h1
  refine h.2.2.2 W hW (fun j hj => h1 ?_) hi
  rw [hj.2.2, hj.1, incomingSeries_single]

/-- The exponent `p*(e j)` lies in the hyperplane of `e j`. -/
theorem wallExponent_mem_wallHyperplane (j : ex) (h : B j j = 0) :
    (Int.cast ∘ _root_.Cluster.wallExponent B (Finsupp.single j 1) : ι → ℝ) ∈
      _root_.Cluster.wallHyperplane (Finsupp.single j 1 : ex →₀ ℕ) := by
  have h1 : _root_.Cluster.wallNormal (Finsupp.single j 1 : ex →₀ ℕ) = Pi.single (j : ι) 1 := by
    funext i
    rw [_root_.Cluster.wallNormal]
    by_cases hi : ∃ a : ex, (a : ι) = i
    · obtain ⟨a, rfl⟩ := hi
      rw [Subtype.val_injective.extend_apply, Finsupp.single_apply, Pi.single_apply]
      simp only [Subtype.ext_iff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, eq_comm]
    · rw [Function.extend_apply' _ _ _ hi, Pi.single_eq_of_ne fun h => hi ⟨j, h.symm⟩,
        Pi.zero_apply]
  have h2 : _root_.Cluster.wallExponent B (Finsupp.single j 1) j = 0 := by
    have h3 : (Nat.cast ∘ (Finsupp.single j 1 : ex →₀ ℕ) : ex → ℤ) = Pi.single j 1 := by
      funext i
      rw [Function.comp_apply, Finsupp.single_apply, Pi.single_apply, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      simp only [eq_comm]
    rw [_root_.Cluster.wallExponent, h3, Matrix.mulVec_single_one, Matrix.col_apply, h]
  have h3 : (Int.cast ∘ (Pi.single (j : ι) 1 : ι → ℤ) : ι → ℝ) = Pi.single (j : ι) 1 := by
    funext i
    rw [Function.comp_apply, Pi.single_apply, Pi.single_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero]
  change _root_.Cluster.intPairing _ _ = 0
  rw [_root_.Cluster.intPairing, h1, h3, single_one_dotProduct, Function.comp_apply, h2,
    Int.cast_zero]

/-- Every function that differs from `1` belongs to an incoming wall, whose support is the whole
hyperplane. -/
theorem exists_wall [Nontrivial k] {𝔇 : _root_.Cluster.ScatteringDiagram B k} {d : ι → ℕ+}
    (h : 𝔇.IsClusterDiagram d) {n : ex →₀ ℕ} (hn : incomingSeries k n ≠ 1) :
    ∃ W ∈ 𝔇.walls, W.IsIncoming ∧ W.support = _root_.Cluster.wallHyperplane n ∧
      W.series = incomingSeries k n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = Finsupp.single j 1 := by
    by_contra h1
    exact hn ((incomingSeries_eq_one_iff k n).2 (not_exists.1 h1))
  obtain ⟨W, hW, h1, h2, h3⟩ := h.2.2.1 j
  refine ⟨W, hW, ?_, h2, by rw [h3, incomingSeries_single]⟩
  rw [_root_.Cluster.Wall.IsIncoming, h2, h1]
  exact wallExponent_mem_wallHyperplane j (by have := W.skew j j; omega)

end Published3.IncomingSeriesSanity
