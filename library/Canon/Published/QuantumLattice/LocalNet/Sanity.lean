/-
Tests for local nets on a lattice.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.Published.QuantumLattice.LocalAlgebra.Sanity
import Canon.Published.QuantumLattice.LocalNet
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for local nets

* The algebras of the finite sets of sites of a quantum spin system form a local net with dense
  union, and so do the local algebras of a finite system.
* A constant net of matrices is not local, a net that is larger on the empty set than elsewhere is
  not isotone, and a net of subalgebras that are not closed is no net of C*-subalgebras.
* The algebra of the empty set commutes with all local observables, and the closure of the union of
  a local net is a C*-algebra.
-/

namespace Published.QuantumLattice

namespace LocalNetSanity

open Filter Topology

variable {V A : Type*} [CStarAlgebra A]

/-- Example. The algebras of the finite sets of sites of a quantum spin system form a local net. -/
theorem isLocalNet_regionAlgebra [DecidableEq V] {d : V → ℕ}
    {ι : ∀ X : Finset V, Quantum.Lattice.VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : Quantum.Lattice.IsQuasiLocalAlgebra d ι) :
    IsLocalNet fun X : Finset V => hι.regionAlgebra (X : Set V) where
  isClosed X := hι.isClosed_regionAlgebra X
  monotone _ _ h := hι.regionAlgebra_mono (Finset.coe_subset.2 h)
  commute h _ _ ha hb := hι.commute_of_mem_regionAlgebra (Finset.disjoint_coe.2 h) ha hb

/-- The union of the algebras of the finite sets of sites of a quantum spin system is dense. -/
theorem dense_iUnion_regionAlgebra [DecidableEq V] {d : V → ℕ}
    {ι : ∀ X : Finset V, Quantum.Lattice.VolumeOp d X →⋆ₐ[ℂ] A}
    (hι : Quantum.Lattice.IsQuasiLocalAlgebra d ι) :
    Dense (⋃ X : Finset V, (hι.regionAlgebra (X : Set V) : Set A)) :=
  hι.dense.mono (Set.iUnion_mono fun X => by
    rintro _ ⟨a, rfl⟩
    exact hι.apply_mem_regionAlgebra subset_rfl a)

/-- Example. The local algebras of a finite system of sites form a local net. -/
theorem isLocalNet_localAlgebra {X : Type*} [Fintype X] [DecidableEq X] (L : X → Type*)
    [∀ x, Fintype (L x)] [∀ x, DecidableEq (L x)] :
    IsLocalNet fun S : Finset X => localAlgebra L (S : Set X) where
  isClosed S := by
    have := FiniteDimensional.finiteDimensional_submodule
      (Subalgebra.toSubmodule (localAlgebra L (S : Set X)).toSubalgebra)
    exact Submodule.closed_of_finiteDimensional
      (Subalgebra.toSubmodule (localAlgebra L (S : Set X)).toSubalgebra)
  monotone _ _ h := LocalAlgebraSanity.localAlgebra_mono (Finset.coe_subset.2 h)
  commute h _ _ ha hb := LocalAlgebraSanity.commute_of_disjoint (Finset.disjoint_coe.2 h) ha hb

/-- Example. The local algebras of one qubit form a local net: the scalars at the empty set and all
two by two matrices at the site. -/
theorem isLocalNet_qubit : IsLocalNet fun S : Finset Unit =>
    localAlgebra (fun _ => Fin 2) (S : Set Unit) :=
  isLocalNet_localAlgebra _

/-- Property. The algebra of the empty set commutes with all local observables. -/
theorem commute_of_mem_empty {𝔄 : Finset V → StarSubalgebra ℂ A} (h : IsLocalNet 𝔄) {a b : A}
    (ha : a ∈ 𝔄 ∅) {X : Finset V} (hb : b ∈ 𝔄 X) : Commute a b :=
  h.commute (Finset.disjoint_empty_left X) ha hb

/-- Property. The closure of the union of a local net is the C*-algebra that it generates. -/
theorem coe_topologicalClosure_iSup {𝔄 : Finset V → StarSubalgebra ℂ A} (h : IsLocalNet 𝔄) :
    ((⨆ X, 𝔄 X).topologicalClosure : Set A) = closure (⋃ X, (𝔄 X : Set A)) := by
  classical
  rw [StarSubalgebra.topologicalClosure_coe, StarSubalgebra.coe_iSup_of_directed
    h.monotone.directed_le]

/-- Non-example. All two by two matrices at every set of sites are not local. -/
theorem not_isLocalNet_top : ¬ IsLocalNet fun _ : Finset Unit =>
    (⊤ : StarSubalgebra ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  intro h
  have h1 := h.commute (Finset.disjoint_empty_left ∅)
    (a := Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 1; 0, 0])
    (b := Matrix.toEuclideanCLM (𝕜 := ℂ) !![0, 0; 1, 0]) trivial trivial
  have h2 := congrArg (fun O => (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm O 0 0) h1
  simp [← map_mul] at h2

/-- Non-example. A net with everything at the empty set and the scalars elsewhere is not
isotone. -/
theorem not_isLocalNet_ite : ¬ IsLocalNet fun X : Finset Unit =>
    if X = ∅ then (⊤ : StarSubalgebra ℂ (ℂ × ℂ)) else ⊥ := by
  intro h
  have h1 := h.monotone (Finset.empty_subset Finset.univ) (show ((1, 0) : ℂ × ℂ) ∈ _ by simp)
  simp [StarSubalgebra.mem_bot, Prod.ext_iff] at h1

/-- The bounded sequences that are constant from some point on. -/
def eventuallyConst : StarSubalgebra ℂ (BoundedContinuousFunction ℕ ℂ) where
  carrier := {f | ∃ c, ∀ᶠ n in atTop, f n = c}
  mul_mem' := by
    rintro f g ⟨c, hc⟩ ⟨e, he⟩
    exact ⟨c * e, (hc.and he).mono fun n hn => by simp [hn.1, hn.2]⟩
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨e, he⟩
    exact ⟨c + e, (hc.and he).mono fun n hn => by simp [hn.1, hn.2]⟩
  algebraMap_mem' r := ⟨r, Eventually.of_forall fun n => by simp⟩
  star_mem' := by
    rintro f ⟨c, hc⟩
    exact ⟨star c, hc.mono fun n hn => by simp [hn]⟩

/-- The bounded sequence `1 / (n + 1)`, set to zero from `N` on. -/
noncomputable def cutOff (N : ℕ) : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n => if n < N then (((n : ℝ) + 1)⁻¹ : ℝ) else 0) 1 fun n => by
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      · simp

/-- The bounded sequence `1 / (n + 1)`. -/
noncomputable def invSucc : BoundedContinuousFunction ℕ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun n => (((n : ℝ) + 1)⁻¹ : ℝ)) 1
    fun n => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])

/-- Non-example. The sequences that are constant from some point on are not closed. -/
theorem not_isLocalNet_eventuallyConst : ¬ IsLocalNet fun _ : Finset Unit => eventuallyConst := by
  intro h
  have hlim : Tendsto cutOff atTop (𝓝 invSucc) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun N => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun n => ?_
    simp only [cutOff, invSucc, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
    split_ifs with hn
    · rw [dist_self]
      positivity
    · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
      have : (N : ℝ) ≤ n := Nat.cast_le.2 (not_lt.1 hn)
      gcongr
  obtain ⟨c, hc⟩ := (h.isClosed ∅).mem_of_tendsto hlim (Eventually.of_forall fun N =>
    ⟨0, (eventually_ge_atTop N).mono fun n hn => if_neg (not_lt.2 hn)⟩)
  obtain ⟨n, hn⟩ := hc.exists_forall_of_atTop
  have h1 := (hn n le_rfl).trans (hn (n + 1) n.le_succ).symm
  simp only [invSucc, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete,
    Complex.ofReal_inj, inv_inj] at h1
  push_cast at h1
  linarith

end LocalNetSanity

end Published.QuantumLattice
