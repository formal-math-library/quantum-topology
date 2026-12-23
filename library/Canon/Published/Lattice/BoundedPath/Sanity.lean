/-
Tests for time-dependent interactions of finite `F`-norm.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction
import Canon.FurtherTheorems.AutomorphicEquivalence.Sanity
import Canon.Published.Lattice.BoundedPath
import Canon.StandardForms.SpectralFlow.Sanity

/-!
# Tests for time-dependent interactions of finite `F`-norm

* Sums of paths of finite `F`-norm are such paths.
* Interactions of finite range with bounded terms have finite `F`-norm for every `F`-function.
* The Ising chain in a transverse field `t` has the norm `max (|t| + 2) 4` for the function
  `(1 + r) ^ (-2)`, and it is a bounded path.
* Paths with a jump, with a term that is not self-adjoint, with terms growing along the chain, and
  with finite norms that are not bounded in time are excluded.
-/

namespace Published.Lattice

namespace BoundedPathSanity

open FurtherTheorems.AutomorphicEquivalence Quantum.Lattice Set StandardForms.SpectralFlow
open StandardForms.SpectralFlow.Sanity
open scoped ENNReal

section General

variable {V : Type*} [MetricSpace V] [DecidableEq V] {d : V → ℕ} {F : ℝ → ℝ}
  {K : ℝ}

/-- The norm of a family at one time. -/
theorem interactionNorm_eq (F : ℝ → ℝ) (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) (t : ℝ) :
    interactionNorm F {t} Φ = ⨆ (x : V) (y : V),
      (∑' Z : {Z : Finset V // x ∈ Z ∧ y ∈ Z}, (‖Φ t Z‖₊ : ℝ≥0∞)) /
        ENNReal.ofReal (F (dist x y)) :=
  interactionNorm_singleton F t Φ

/-- Example. The interactions of range at most `R` with terms of norm at most `B` have uniformly
bounded `F`-norms. -/
theorem exists_interactionNorm_le (hF : IsDecayFunction V F K) (d : V → ℕ) {R : ℝ} (hR : 0 ≤ R)
    {B : ℝ≥0∞} (hB : B < ∞) : ∃ C < ∞, ∀ (Φ : ℝ → ∀ X : Finset V, VolumeOp d X) (t : ℝ),
      (∀ X, Φ t X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ R) → (∀ X, (‖Φ t X‖₊ : ℝ≥0∞) ≤ B) →
        interactionNorm F {t} Φ ≤ C := by
  obtain ⟨C, hC⟩ := hF.exists_sum_le
  have hFR := hF.pos R hR
  obtain ⟨N, hN⟩ := exists_nat_gt (C / F R)
  have hball (x : V) (S : Finset V) (hS : ∀ y ∈ S, dist x y ≤ R) : S.card ≤ N := by
    have h1 : S.card * F R ≤ C := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact (Finset.sum_le_sum fun y hy => hF.antitoneOn dist_nonneg hR (hS y hy)).trans (hC x S)
    have h2 : (S.card : ℝ) ≤ C / F R := (le_div_iff₀ hFR).2 h1
    exact_mod_cast (h2.trans_lt hN).le
  have hfin (x : V) : (Metric.closedBall x R).Finite := by
    by_contra h
    obtain ⟨S, hS, hcard⟩ := (Set.not_finite.1 h).exists_subset_card_eq (N + 1)
    have := hball x S fun y hy => by simpa [dist_comm] using hS hy
    omega
  refine ⟨2 ^ N * B / ENNReal.ofReal (F R), ENNReal.div_lt_top
    (ENNReal.mul_lt_top (by simp) hB).ne (by simpa using hFR), fun Φ t hΦ hΦB =>
      (interactionNorm_eq F Φ t).trans_le (iSup₂_le fun x y => ?_)⟩
  let b : Finset V := (hfin x).toFinset
  have hbN : b.card ≤ N := hball x b fun y hy => by simpa [b, dist_comm] using hy
  by_cases hxy : dist x y ≤ R
  · have hle : ∑' Z : {Z : Finset V // x ∈ Z ∧ y ∈ Z}, (‖Φ t Z‖₊ : ℝ≥0∞) ≤ 2 ^ N * B := by
      calc ∑' Z : {Z : Finset V // x ∈ Z ∧ y ∈ Z}, (‖Φ t Z‖₊ : ℝ≥0∞)
          ≤ ∑' Z : {Z : Finset V // x ∈ Z ∧ y ∈ Z},
              if (Z : Finset V) ∈ b.powerset then B else 0 := by
            refine ENNReal.tsum_le_tsum fun Z => ?_
            split_ifs with h
            · exact hΦB Z
            · have : Φ t Z = 0 := by
                by_contra h0
                refine h (Finset.mem_powerset.2 fun z hz => ?_)
                simpa [b, dist_comm] using hΦ Z h0 x Z.2.1 z hz
              simp [this]
        _ ≤ ∑' Z : Finset V, if Z ∈ b.powerset then B else 0 :=
            ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
              fun Z : Finset V => if Z ∈ b.powerset then B else 0
        _ = b.powerset.card * B := by
            rw [tsum_eq_sum (s := b.powerset) fun Z hZ => if_neg hZ,
              Finset.sum_congr rfl fun Z hZ => if_pos hZ, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 ^ N * B := by
            rw [Finset.card_powerset]
            gcongr
            exact_mod_cast Nat.pow_le_pow_right two_pos hbN
    exact ENNReal.div_le_div hle (ENNReal.ofReal_le_ofReal (hF.antitoneOn dist_nonneg hR hxy))
  · have (Z : {Z : Finset V // x ∈ Z ∧ y ∈ Z}) : (‖Φ t Z‖₊ : ℝ≥0∞) = 0 := by
      by_contra h0
      exact hxy (hΦ Z (by simpa using h0) x Z.2.1 y Z.2.2)
    simp [this]

/-- Property. The paths of bounded `F`-norm are closed under addition. -/
theorem isBoundedPath_add {Φ Ψ : ℝ → ∀ X : Finset V, VolumeOp d X} (hΦ : IsBoundedPath F Φ)
    (hΨ : IsBoundedPath F Ψ) : IsBoundedPath F fun t X => Φ t X + Ψ t X where
  exists_isDecayFunction := hΦ.exists_isDecayFunction
  isSelfAdjoint t ht X := IsSelfAdjoint.add (R := VolumeOp d X) (hΦ.isSelfAdjoint t ht X)
    (hΨ.isSelfAdjoint t ht X)
  continuousOn X := (hΦ.continuousOn X).add (hΨ.continuousOn X)
  interactionNorm_lt_top := by
    have h (t : ℝ) : interactionNorm F {t} (fun t X => Φ t X + Ψ t X) ≤
        interactionNorm F {t} Φ + interactionNorm F {t} Ψ := by
      have := interactionNorm_add_le F (Φ t) (Ψ t)
      simpa only [interactionNorm_singleton] using this
    refine (iSup₂_le fun t ht => (h t).trans (add_le_add ?_ ?_)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hΦ.interactionNorm_lt_top, hΨ.interactionNorm_lt_top⟩)
    · exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) => interactionNorm F {t} Φ) t ht
    · exact le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) => interactionNorm F {t} Ψ) t ht

end General

section Chain

variable {F : ℝ → ℝ} {K : ℝ}

/-- The series of the terms that join two sites, if only finitely many of them do not vanish. -/
theorem tsum_subtype_eq_sum {p : Finset ℤ → Prop} {f : Finset ℤ → ℝ≥0∞} {S : Finset (Finset ℤ)}
    (h1 : ∀ Z ∈ S, p Z) (h2 : ∀ Z, p Z → Z ∉ S → f Z = 0) :
    ∑' Z : {Z // p Z}, f Z = ∑ Z ∈ S, f Z := by
  rw [show ∑' Z : {Z // p Z}, f Z = ∑' Z, {Z | p Z}.indicator f Z from tsum_subtype {Z | p Z} f,
    tsum_eq_sum (s := S) fun Z hZ =>
      (indicator_apply_eq_zero (s := {Z | p Z})).2 fun h => h2 Z h hZ]
  exact Finset.sum_congr rfl fun Z hZ => indicator_of_mem (h1 Z hZ) f

/-- The interaction of a chain of qubits with the multiple `a x` of the identity at the site `x` and
no other terms. -/
noncomputable def onSite (a : ℤ → ℂ) (X : Finset ℤ) : VolumeOp (fun _ : ℤ => 2) X :=
  if X.card = 1 then (∑ x ∈ X, a x) • 1 else 0

/-- The term of the site `x`. -/
theorem onSite_singleton (a : ℤ → ℂ) (x : ℤ) : onSite a {x} = a x • 1 := by
  simp [onSite]

/-- Example. The norm of an interaction on single sites is the least upper bound of the norms of the
terms, divided by `F 0`. -/
theorem interactionNorm_onSite (F : ℝ → ℝ) (a : ℝ → ℤ → ℂ) (t : ℝ) :
    interactionNorm F {t} (fun t => onSite (a t)) =
      (⨆ x, (‖a t x‖₊ : ℝ≥0∞)) / ENNReal.ofReal (F 0) := by
  have h1 (x : ℤ) :
      ∑' Z : {Z : Finset ℤ // x ∈ Z ∧ x ∈ Z}, (‖onSite (a t) Z‖₊ : ℝ≥0∞) = ‖a t x‖₊ := by
    rw [tsum_subtype_eq_sum (S := {{x}}) (f := fun Z => (‖onSite (a t) Z‖₊ : ℝ≥0∞)) (by simp)
      fun Z hZ h => ?_]
    · rw [Finset.sum_singleton, onSite_singleton, nnnorm_smul, nnnorm_one, mul_one]
    · rw [onSite, if_neg, nnnorm_zero, ENNReal.coe_zero]
      intro hc
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 hc
      exact h (by simpa using (Finset.mem_singleton.1 hZ.1).symm)
  rw [ENNReal.iSup_div, interactionNorm_eq]
  refine le_antisymm (iSup₂_le fun x y => ?_) (iSup_le fun x => ?_)
  · rcases eq_or_ne x y with rfl | hxy
    · rw [h1, dist_self]
      exact le_iSup (fun x => (‖a t x‖₊ : ℝ≥0∞) / ENNReal.ofReal (F 0)) x
    · rw [tsum_subtype_eq_sum (S := ∅) (f := fun Z => (‖onSite (a t) Z‖₊ : ℝ≥0∞)) (by simp)
        fun Z hZ _ => ?_]
      · simp
      · rw [onSite, if_neg, nnnorm_zero, ENNReal.coe_zero]
        intro hc
        obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 hc
        exact hxy ((Finset.mem_singleton.1 hZ.1).trans (Finset.mem_singleton.1 hZ.2).symm)
  · refine le_iSup₂_of_le x x ?_
    rw [h1, dist_self]

open scoped Classical in
/-- The Ising chain in the transverse field `t`: the terms are `t σˣ` on every site and `-σᶻ ⊗ σᶻ`
on every pair of neighbouring sites. -/
noncomputable def ising (t : ℝ) (X : Finset ℤ) : VolumeOp (fun _ : ℤ => 2) X :=
  if X.card = 1 then (t : ℂ) • productOp fun _ => !![0, 1; 1, 0]
  else if ∃ x, X = {x, x + 1} then -productOp fun _ => !![1, 0; 0, -1] else 0

/-- The product over the sites of a self-adjoint matrix is self-adjoint. -/
theorem isSelfAdjoint_productOp {X : Finset ℤ} {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : star u = u) :
    IsSelfAdjoint (productOp (d := fun _ : ℤ => 2) fun _ : X => u) := by
  rw [isSelfAdjoint_iff, star_productOp]
  simp_rw [hu]

/-- The product over the sites of a self-adjoint unitary matrix has norm one. -/
theorem nnnorm_productOp {X : Finset ℤ} {u : Matrix (Fin 2) (Fin 2) ℂ} (hu : star u = u)
    (hu2 : u * u = 1) : ‖productOp (d := fun _ : ℤ => 2) fun _ : X => u‖₊ = 1 := by
  have h : productOp (d := fun _ : ℤ => 2) (fun _ : X => u) ∈
      unitary (VolumeOp (fun _ : ℤ => 2) X) := by
    rw [Unitary.mem_iff, (isSelfAdjoint_productOp hu).star_eq, productOp_mul, hu2, productOp_one]
    exact ⟨rfl, rfl⟩
  exact NNReal.eq (CStarRing.norm_of_mem_unitary h)

/-- The Pauli matrix `σˣ` is a self-adjoint unitary matrix. -/
theorem sigmaX : star !![0, 1; 1, 0] = (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∧
    !![0, 1; 1, 0] * !![0, 1; 1, 0] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- The Pauli matrix `σᶻ` is a self-adjoint unitary matrix. -/
theorem sigmaZ : star !![1, 0; 0, -1] = (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∧
    !![1, 0; 0, -1] * !![1, 0; 0, -1] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- The norm of the term on one site. -/
theorem nnnorm_ising_of_card {t : ℝ} {X : Finset ℤ} (h : X.card = 1) : ‖ising t X‖₊ = ‖t‖₊ := by
  rw [ising, if_pos h, nnnorm_smul, nnnorm_productOp sigmaX.1 sigmaX.2, mul_one,
    Complex.nnnorm_real]

/-- The norm of the term on two neighbours. -/
theorem nnnorm_ising_pair (t : ℝ) (x : ℤ) : ‖ising t {x, x + 1}‖₊ = 1 := by
  rw [ising, if_neg, if_pos ⟨x, rfl⟩, nnnorm_neg, nnnorm_productOp sigmaZ.1 sigmaZ.2]
  rw [Finset.card_pair (by omega)]
  decide

/-- There are no other terms. -/
theorem eq_of_ising_ne_zero {t : ℝ} {X : Finset ℤ} (h : ising t X ≠ 0) :
    X.card = 1 ∨ ∃ x, X = {x, x + 1} := by
  unfold ising at h
  split_ifs at h with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl h

/-- The terms that contain one site. -/
theorem tsum_ising_self (t : ℝ) (x : ℤ) :
    ∑' Z : {Z : Finset ℤ // x ∈ Z ∧ x ∈ Z}, (‖ising t Z‖₊ : ℝ≥0∞) = ‖t‖₊ + 2 := by
  have h1 : ({x} : Finset ℤ) ∉ ({{x, x + 1}, {x - 1, x - 1 + 1}} : Finset (Finset ℤ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => by simpa using (Finset.ext_iff.1 h (x + 1)).2 (by simp),
      fun h => by simpa using (Finset.ext_iff.1 h (x - 1)).2 (by simp)⟩
  have h2 : ({x, x + 1} : Finset ℤ) ∉ ({{x - 1, x - 1 + 1}} : Finset (Finset ℤ)) := by
    rw [Finset.mem_singleton]
    intro h
    have := (Finset.ext_iff.1 h (x + 1)).1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    omega
  rw [tsum_subtype_eq_sum (S := {{x}, {x, x + 1}, {x - 1, x - 1 + 1}})
    (f := fun Z => (‖ising t Z‖₊ : ℝ≥0∞)) (by simp) fun Z hZ h => ?_, Finset.sum_insert h1,
    Finset.sum_insert h2, Finset.sum_singleton, nnnorm_ising_of_card (Finset.card_singleton x),
    nnnorm_ising_pair, nnnorm_ising_pair]
  · norm_num
  · by_contra h0
    refine h ?_
    rcases eq_of_ising_ne_zero (t := t) (X := Z) (fun h3 => h0 (by simp [h3])) with h3 | ⟨y, rfl⟩
    · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h3
      simp [(Finset.mem_singleton.1 hZ.1).symm]
    · have := hZ.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · simp
      · simp

/-- The terms that contain two neighbours. -/
theorem tsum_ising_succ (t : ℝ) (x : ℤ) :
    ∑' Z : {Z : Finset ℤ // x ∈ Z ∧ x + 1 ∈ Z}, (‖ising t Z‖₊ : ℝ≥0∞) = 1 := by
  rw [tsum_subtype_eq_sum (S := {{x, x + 1}}) (f := fun Z => (‖ising t Z‖₊ : ℝ≥0∞)) (by simp)
    fun Z hZ h => ?_, Finset.sum_singleton, nnnorm_ising_pair, ENNReal.coe_one]
  by_contra h0
  refine h ?_
  rcases eq_of_ising_ne_zero (t := t) (X := Z) (fun h3 => h0 (by simp [h3])) with h3 | ⟨y, rfl⟩
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h3
    have h4 := Finset.mem_singleton.1 hZ.1
    have h5 := Finset.mem_singleton.1 hZ.2
    omega
  · have h4 := hZ.1
    have h5 := hZ.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4 h5
    obtain rfl : x = y := by omega
    exact Finset.mem_singleton_self _

/-- Example. For the function `(1 + r) ^ (-2)` the Ising chain in the transverse field `t` has the
norm `max (|t| + 2) 4`: the first number comes from the terms at one site, the second one from those
on two neighbours. -/
theorem interactionNorm_ising (t : ℝ) :
    interactionNorm (fun r => ((1 + r) ^ 2)⁻¹) {t} ising = max ((‖t‖₊ : ℝ≥0∞) + 2) 4 := by
  have h4 (x : ℤ) : (∑' Z : {Z : Finset ℤ // x ∈ Z ∧ x + 1 ∈ Z}, (‖ising t Z‖₊ : ℝ≥0∞)) /
      ENNReal.ofReal ((1 + dist x (x + 1)) ^ 2)⁻¹ = 4 := by
    rw [tsum_ising_succ, Int.dist_eq, ENNReal.ofReal_inv_of_pos (by positivity), one_div, inv_inv]
    norm_num
  have h2 (x : ℤ) : (∑' Z : {Z : Finset ℤ // x ∈ Z ∧ x ∈ Z}, (‖ising t Z‖₊ : ℝ≥0∞)) /
      ENNReal.ofReal ((1 + dist x x) ^ 2)⁻¹ = ‖t‖₊ + 2 := by
    rw [tsum_ising_self, dist_self]
    norm_num
  rw [interactionNorm_eq]
  refine le_antisymm (iSup₂_le fun x y => ?_) (max_le (le_iSup₂_of_le 0 0 (h2 0).ge)
    (le_iSup₂_of_le 0 1 (h4 0).ge))
  by_cases h : x = y
  · subst h
    exact (h2 x).le.trans (le_max_left _ _)
  by_cases h' : y = x + 1
  · subst h'
    exact (h4 x).le.trans (le_max_right _ _)
  by_cases h'' : x = y + 1
  · subst h''
    refine le_trans (le_of_eq ?_) ((h4 y).le.trans (le_max_right _ _))
    rw [dist_comm, ← (Equiv.subtypeEquivRight fun Z : Finset ℤ =>
      and_comm (a := y ∈ Z) (b := y + 1 ∈ Z)).tsum_eq]
    rfl
  · rw [tsum_subtype_eq_sum (S := ∅) (f := fun Z => (‖ising t Z‖₊ : ℝ≥0∞)) (by simp)
      fun Z hZ _ => ?_]
    · simp
    · by_contra h0
      rcases eq_of_ising_ne_zero (t := t) (X := Z) (fun h3 => h0 (by simp [h3])) with h3 | ⟨z, rfl⟩
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h3
        exact h ((Finset.mem_singleton.1 hZ.1).trans (Finset.mem_singleton.1 hZ.2).symm)
      · have h5 := hZ.1
        have h6 := hZ.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h5 h6
        omega

/-- Example. On the chain `ℤ` the function `(1 + r) ^ (-2)` is an `F`-function. -/
theorem exists_isDecayFunction_int : ∃ C, IsDecayFunction ℤ (fun r => ((1 + r) ^ 2)⁻¹) C := by
  have h := Sanity.isDecayFunction_lattice 1
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have he (x y : ℤ) : dist (e x) (e y) = dist x y := by simp [e, dist_pi_def]
  obtain ⟨M, hM⟩ := h.exists_sum_le
  refine ⟨_, h.pos, h.antitoneOn, ⟨M, fun x S => ?_⟩, h.const_pos, fun x y S => ?_⟩
  · simpa [he] using hM (e x) (S.map e.toEmbedding)
  · simpa [he] using h.sum_mul_le (e x) (e y) (S.map e.toEmbedding)

/-- Example. The Ising chain in the transverse field `t`, for the times `t` between `0` and `1`, is
a path of bounded `F`-norm for every `F`-function `F` of the chain. -/
theorem isBoundedPath_ising (hF : IsDecayFunction ℤ F K) : IsBoundedPath F ising where
  exists_isDecayFunction := ⟨K, hF⟩
  isSelfAdjoint t _ X := by
    unfold ising
    split_ifs
    · exact IsSelfAdjoint.smul (Complex.conj_ofReal t) (isSelfAdjoint_productOp sigmaX.1)
    · exact IsSelfAdjoint.neg (R := VolumeOp (fun _ : ℤ => 2) X) (isSelfAdjoint_productOp sigmaZ.1)
    · exact IsSelfAdjoint.zero (VolumeOp (fun _ : ℤ => 2) X)
  continuousOn X := by
    unfold ising
    split_ifs
    · exact (Complex.continuous_ofReal.smul continuous_const).continuousOn
    · exact continuousOn_const
    · exact continuousOn_const
  interactionNorm_lt_top := by
    obtain ⟨C, hC, h⟩ := exists_interactionNorm_le hF (fun _ => 2) zero_le_one ENNReal.one_lt_top
    refine (iSup₂_le fun t ht => h ising t (fun X hX x hx y hy => ?_) fun X => ?_).trans_lt hC
    · rw [Int.dist_eq]
      rcases eq_of_ising_ne_zero hX with h3 | ⟨z, rfl⟩
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h3
        simp [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    · by_cases h0 : ising t X = 0
      · simp [h0]
      rcases eq_of_ising_ne_zero h0 with h3 | ⟨z, rfl⟩
      · rw [nnnorm_ising_of_card h3, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnnorm,
          Real.norm_of_nonneg ht.1]
        exact ht.2
      · rw [nnnorm_ising_pair, ENNReal.coe_one]

/-- Non-example. Terms that grow along the chain have no finite `F`-norm. -/
theorem not_isBoundedPath_growing (F : ℝ → ℝ) :
    ¬ IsBoundedPath F fun _ => onSite fun n => (n : ℂ) := by
  intro h
  have h1 := (le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
    interactionNorm F {t} fun _ => onSite fun n => (n : ℂ)) 0
      (by simp)).trans_lt h.interactionNorm_lt_top
  have h2 : ⨆ n : ℤ, (‖(n : ℂ)‖₊ : ℝ≥0∞) = ∞ := ENNReal.eq_top_of_forall_nnreal_le fun r => by
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine le_iSup_of_le (n : ℤ) (ENNReal.coe_le_coe.2 (hn.trans (le_of_eq (NNReal.eq ?_))))
    simp
  rw [interactionNorm_onSite F fun _ n => (n : ℂ), h2,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h1
  exact h1.ne rfl

/-- Non-example. The terms `n² t / (1 + n² t²)` at the sites `n` have finite `F`-norm at every time
`t`, but the norms are not bounded in time. -/
theorem not_isBoundedPath_pulse (hF : IsDecayFunction ℤ F K) :
    (∀ t : ℝ, interactionNorm F {t}
      (fun t => onSite fun n => (n ^ 2 * t / (1 + n ^ 2 * t ^ 2) : ℝ)) < ∞) ∧
      ¬ IsBoundedPath F fun t => onSite fun n => (n ^ 2 * t / (1 + n ^ 2 * t ^ 2) : ℝ) := by
  have h0 : ENNReal.ofReal (F 0) ≠ 0 := by simpa using hF.pos 0 le_rfl
  constructor
  · intro t
    rw [interactionNorm_onSite F fun t n => ((n ^ 2 * t / (1 + n ^ 2 * t ^ 2) : ℝ) : ℂ)]
    refine ENNReal.div_lt_top (ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := ‖t⁻¹‖₊))
      (iSup_le fun n => ENNReal.coe_le_coe.2 ?_)) h0
    rw [Complex.nnnorm_real, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs,
      Real.norm_eq_abs]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [abs_div, abs_inv, div_le_iff₀ (by positivity), abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ)),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + n ^ 2 * t ^ 2), inv_mul_eq_div,
        le_div_iff₀ (abs_pos.2 ht), mul_assoc, abs_mul_abs_self]
      nlinarith
  · intro h
    have h1 := ENNReal.mul_lt_top h.interactionNorm_lt_top (ENNReal.ofReal_lt_top (r := F 0))
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h1.ne
    refine hn.not_ge ?_
    rw [← ENNReal.div_le_iff h0 ENNReal.ofReal_ne_top]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hpos
    refine le_trans ?_ (le_iSup₂ (f := fun t (_ : t ∈ Icc (0 : ℝ) 1) =>
      interactionNorm F {t} fun t => onSite fun n => (n ^ 2 * t / (1 + n ^ 2 * t ^ 2) : ℝ))
      (2 * n : ℝ)⁻¹
      ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩)
    rw [interactionNorm_onSite F fun t n => ((n ^ 2 * t / (1 + n ^ 2 * t ^ 2) : ℝ) : ℂ)]
    refine ENNReal.div_le_div_right (le_iSup_of_le (2 * n : ℤ) ?_) _
    have : (((2 * n : ℤ) : ℝ) ^ 2 * (2 * n : ℝ)⁻¹ /
        (1 + ((2 * n : ℤ) : ℝ) ^ 2 * (2 * n : ℝ)⁻¹ ^ 2)) = n := by
      push_cast
      field_simp
      norm_num
    rw [this]
    simp

end Chain

section Site

/-- Property. For a system with a single site the `F`-norm is the norm of the term on that site,
divided by `F 0`. -/
theorem interactionNorm_unit {d : Unit → ℕ} (F : ℝ → ℝ) (Φ : ℝ → ∀ X : Finset Unit, VolumeOp d X)
    (t : ℝ) : interactionNorm F {t} Φ = ‖Φ t {()}‖₊ / ENNReal.ofReal (F 0) := by
  have (Z : {Z : Finset Unit // () ∈ Z ∧ () ∈ Z}) : Z = ⟨{()}, by simp⟩ :=
    Subtype.ext (Finset.eq_singleton_iff_unique_mem.2 ⟨Z.2.1, fun _ _ => rfl⟩)
  simp only [interactionNorm_eq, iSup_unique, dist_self]
  rw [tsum_eq_single ⟨{()}, by simp⟩ fun Z hZ => absurd (this Z) hZ]

/-- Example. The multiple `t` of the identity on a single site is a bounded path. -/
theorem isBoundedPath_site : IsBoundedPath (V := Unit) (d := fun _ => 2) (fun _ => 1)
    fun t _ => (t : ℂ) • 1 where
  exists_isDecayFunction := ⟨1, by simp, antitoneOn_const, ⟨1, fun x S => by
    simpa using Finset.card_le_univ S⟩, one_pos, fun x y S => by simpa using Finset.card_le_univ S⟩
  isSelfAdjoint t _ X := IsSelfAdjoint.smul (Complex.conj_ofReal t)
    (IsSelfAdjoint.one (VolumeOp (fun _ : Unit => 2) X))
  continuousOn X := (Complex.continuous_ofReal.smul continuous_const).continuousOn
  interactionNorm_lt_top := by
    refine (iSup₂_le fun t ht => ?_).trans_lt ENNReal.one_lt_top
    rw [interactionNorm_unit, nnnorm_smul, nnnorm_one, mul_one, ENNReal.ofReal_one, div_one,
      Complex.nnnorm_real, ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, coe_nnnorm,
      Real.norm_of_nonneg ht.1]
    exact ht.2

/-- Non-example. A term that is switched on suddenly. -/
theorem not_isBoundedPath_jump : ¬ IsBoundedPath (V := Unit) (d := fun _ => 2) (fun _ => 1)
    fun t _ => (if t < 1 / 2 then 0 else 1 : ℂ) • 1 := by
  intro h
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one (h.continuousOn {()}).norm
    (show (1 / 2 : ℝ) ∈ _ by norm_num [norm_smul])
  simp only [norm_smul, norm_one, mul_one] at ht
  split_ifs at ht <;> norm_num at ht

/-- Non-example. A term that is not self-adjoint. -/
theorem not_isBoundedPath_imaginary : ¬ IsBoundedPath (V := Unit) (d := fun _ => 2) (fun _ => 1)
    fun _ _ => Complex.I • 1 := by
  intro h
  have h1 := h.isSelfAdjoint 0 (by simp) {()}
  rw [isSelfAdjoint_iff, star_smul, star_one] at h1
  have h2 := smul_left_injective ℂ (one_ne_zero (α := VolumeOp (fun _ : Unit => 2) {()})) h1
  norm_num [Complex.ext_iff] at h2

/-- Non-example. The zero function is no `F`-function. -/
theorem not_isBoundedPath_zero : ¬ IsBoundedPath (V := Unit) (d := fun _ => 2) (fun _ => 0)
    fun _ _ => 0 := fun h => h.exists_isDecayFunction.elim fun _ hF => (hF.pos 0 le_rfl).ne rfl

end Site

end BoundedPathSanity

end Published.Lattice
