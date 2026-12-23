import Canon.RingTheory.PowerSeries.Filtration
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

noncomputable section

open PowerSeries

namespace RingFiltration

/-- There is no ring filtration on the zero ring: `v 0 = ∞` and `v` is not identically `∞`. -/
theorem isEmpty_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    IsEmpty (RingFiltration R) :=
  ⟨fun v ↦ by
    obtain ⟨a, ha⟩ := v.exists_ne_top'
    exact ha (Subsingleton.elim a 0 ▸ v.map_zero')⟩

/-- The function `v a = 1` for `a ≠ 0` on `ℤ` is not a ring filtration: `v (1 · 1) ≥ 2` fails. -/
theorem not_exists_eq_one_int : ¬ ∃ v : RingFiltration ℤ, ∀ a ≠ 0, v a = 1 := by
  rintro ⟨v, hv⟩
  have h := v.add_le_map_mul' 1 1
  change v 1 + v 1 ≤ v (1 * 1) at h
  rw [one_mul, hv 1 one_ne_zero] at h
  exact absurd h (by decide)

/-- The `X`-adic order filtration `v f = order f` on `A⟦X⟧`, for `A` nonzero. -/
def orderFiltration (A : Type*) [CommRing A] [Nontrivial A] : RingFiltration A⟦X⟧ where
  toFun := order
  map_zero' := order_zero
  exists_ne_top' := ⟨1, by simp⟩
  min_le_map_sub' a b := by simpa [sub_eq_add_neg] using min_order_le_order_add a (-b)
  add_le_map_mul' := le_order_mul

open Classical in
/-- The trivial filtration `v 0 = ∞`, `v a = 0` for `a ≠ 0`, on a nonzero ring. -/
def trivialFiltration (R : Type*) [CommRing R] [Nontrivial R] : RingFiltration R where
  toFun a := if a = 0 then ⊤ else 0
  map_zero' := if_pos rfl
  exists_ne_top' := ⟨1, by simp⟩
  min_le_map_sub' a b := by
    by_cases hab : a - b = 0
    · simp [hab]
    · have : a ≠ 0 ∨ b ≠ 0 := by
        by_contra! h
        exact hab (by simp [h.1, h.2])
      rcases this with h | h <;> simp [hab, h]
  add_le_map_mul' a b := by
    by_cases hab : a * b = 0
    · simp [hab]
    · simp [hab, left_ne_zero_of_mul hab, right_ne_zero_of_mul hab]

open Classical in
/-- The trivial filtration is `∞` at `0` and `0` elsewhere. -/
theorem trivialFiltration_apply (R : Type*) [CommRing R] [Nontrivial R] (a : R) :
    trivialFiltration R a = if a = 0 then ⊤ else 0 := rfl

/-- For the order filtration on `A⟦X⟧`, `I_n` is the ideal `(Xⁿ)`. -/
theorem orderFiltration_ideal_eq_span (A : Type*) [CommRing A] [Nontrivial A] (n : ℕ) :
    (orderFiltration A).ideal n = Ideal.span {X ^ n} := by
  ext f
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff, mem_ideal]
  change (n : ℕ∞) ≤ order f ↔ _
  exact ⟨fun h m hm ↦ coeff_of_lt_order m (lt_of_lt_of_le (by exact_mod_cast hm) h),
    nat_le_order f n⟩

/-- On the local ring `k⟦X⟧`: the order filtration is the `m`-adic filtration,
`I_n = mⁿ`. -/
theorem orderFiltration_ideal_eq_maximalIdeal_pow (k : Type*) [Field k] (n : ℕ) :
    (orderFiltration k).ideal n = IsLocalRing.maximalIdeal k⟦X⟧ ^ n := by
  rw [orderFiltration_ideal_eq_span, maximalIdeal_eq_span_X, Ideal.span_singleton_pow]

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The neighbourhoods of `a` in the filtration topology are the cosets `a + I_m`, `m ∈ ℕ`. -/
theorem hasBasis_nhds (v : RingFiltration R) (a : R) :
    (@nhds R v.topology a).HasBasis (fun _ : ℕ ↦ True) fun m ↦ {b | (m : ℕ∞) ≤ v (b - a)} := by
  unfold RingFiltration.topology SubmodulesRingBasis.topology
  exact RingSubgroupsBasis.hasBasis_nhds _ a

/-- Equal bases of ideals give equal topologies. -/
theorem topology_eq_of_basis {B₁ B₂ : ℕ → Ideal R} (h : B₁ = B₂) (h₁ : SubmodulesRingBasis B₁)
    (h₂ : SubmodulesRingBasis B₂) : h₁.topology = h₂.topology := by
  subst h; rfl

/-- The order filtration on `A⟦X⟧` induces the usual `X`-adic topology. -/
theorem orderFiltration_topology (A : Type*) [CommRing A] [Nontrivial A] :
    (orderFiltration A).topology = (Ideal.span {X} : Ideal A⟦X⟧).adicTopology := by
  unfold RingFiltration.topology Ideal.adicTopology
  apply topology_eq_of_basis
  funext n
  rw [orderFiltration_ideal_eq_span, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

/-- Degenerate case: the trivial filtration induces the discrete topology. -/
theorem trivialFiltration_discrete [Nontrivial R] :
    @DiscreteTopology R (trivialFiltration R).topology := by
  let _ := (trivialFiltration R).topology
  refine discreteTopology_iff_singleton_mem_nhds.2 fun a ↦ ?_
  refine ((trivialFiltration R).hasBasis_nhds a).mem_iff.2 ⟨1, trivial, fun b hb ↦ ?_⟩
  change ((1 : ℕ) : ℕ∞) ≤ trivialFiltration R (b - a) at hb
  rw [Nat.cast_one, trivialFiltration_apply] at hb
  split_ifs at hb with h
  · exact sub_eq_zero.1 h
  · exact absurd hb (by decide)

/-- Hazewinkel's criterion: `θ` is continuous iff `v a ≥ k` forces `w (θ a) ≥ n` for some `k`
depending on `n`. -/
theorem isContinuousHom_iff (v : RingFiltration R) (w : RingFiltration S) (θ : R →+* S) :
    v.IsContinuousHom w θ ↔ ∀ n : ℕ, ∃ k : ℕ, ∀ a, (k : ℕ∞) ≤ v a → (n : ℕ∞) ≤ w (θ a) := by
  let _ := v.topology; let _ := w.topology
  unfold IsContinuousHom
  rw [continuous_iff_continuousAt]
  constructor
  · intro h n
    obtain ⟨k, -, hk⟩ := ((v.hasBasis_nhds 0).tendsto_iff (w.hasBasis_nhds (θ 0))).1 (h 0) n trivial
    exact ⟨k, fun a ha ↦ by simpa using hk a (by simpa using ha)⟩
  · intro h a
    refine ((v.hasBasis_nhds a).tendsto_iff (w.hasBasis_nhds (θ a))).2 fun n _ ↦ ?_
    obtain ⟨k, hk⟩ := h n
    exact ⟨k, trivial, fun b hb ↦ by simpa [map_sub] using hk (b - a) hb⟩

/-- The augmentation `A⟦X⟧ → A` is continuous for the `X`-adic filtration and the trivial
filtration on `A`. -/
theorem isContinuousHom_constantCoeff (A : Type*) [CommRing A] [Nontrivial A] :
    (orderFiltration A).IsContinuousHom (trivialFiltration A) constantCoeff := by
  refine (isContinuousHom_iff _ _ _).2 fun n ↦ ⟨1, fun f hf ↦ ?_⟩
  change (1 : ℕ∞) ≤ order f at hf
  have : constantCoeff f = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_of_lt_order 0 (lt_of_lt_of_le (by decide) hf)
  rw [trivialFiltration_apply, if_pos this]
  exact le_top

/-- Non-instance: the identity of `A⟦X⟧` is not continuous from the `X`-adic filtration to the
trivial (discrete) one. -/
theorem not_isContinuousHom_id (A : Type*) [CommRing A] [Nontrivial A] :
    ¬ (orderFiltration A).IsContinuousHom (trivialFiltration A⟦X⟧) (RingHom.id _) := by
  rw [isContinuousHom_iff]
  intro h
  obtain ⟨k, hk⟩ := h 1
  have h1 := hk (X ^ k) (by change (k : ℕ∞) ≤ order (X ^ k : A⟦X⟧); simp)
  have hX : (X ^ k : A⟦X⟧) ≠ 0 := fun h ↦ by simpa using congrArg (coeff k) h
  simp [trivialFiltration_apply, hX] at h1

end RingFiltration

namespace PowerSeries

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- A distinguished polynomial `X^n + a_{n-1}X^{n-1} + ⋯ + a_0` has Weierstrass degree
`n`. -/
theorem weierstrassDegree_coe_of_isDistinguishedAt {f : Polynomial A}
    (hf : f.IsDistinguishedAt (IsLocalRing.maximalIdeal A)) :
    weierstrassDegree (f : A⟦X⟧) = f.natDegree := by
  rw [weierstrassDegree, order_eq_nat]
  simp only [coeff_map, Polynomial.coeff_coe]
  refine ⟨?_, fun i hi ↦ (IsLocalRing.residue_eq_zero_iff _).2 (hf.mem hi)⟩
  rw [hf.monic.coeff_natDegree, map_one]
  exact one_ne_zero

/-- The Weierstrass degree is `∞` exactly when every coefficient lies in `m`. -/
theorem weierstrassDegree_eq_top_iff (f : A⟦X⟧) :
    weierstrassDegree f = ⊤ ↔ ∀ i, coeff i f ∈ IsLocalRing.maximalIdeal A := by
  rw [weierstrassDegree, order_eq_top, PowerSeries.ext_iff]
  simp [coeff_map, IsLocalRing.residue_eq_zero_iff]

/-- Hazewinkel's definition: `W-degree f = n` iff `aᵢ ∈ m` for `i < n` and `aₙ` is a unit. -/
theorem weierstrassDegree_eq_nat_iff (f : A⟦X⟧) (n : ℕ) :
    weierstrassDegree f = n ↔
      (∀ i < n, coeff i f ∈ IsLocalRing.maximalIdeal A) ∧ IsUnit (coeff n f) := by
  rw [weierstrassDegree, order_eq_nat]
  simp only [coeff_map, IsLocalRing.residue_ne_zero_iff_isUnit, IsLocalRing.residue_eq_zero_iff]
  exact and_comm

/-- `Xⁿ` is a distinguished polynomial of degree `n`. -/
theorem isDistinguishedAt_X_pow (n : ℕ) :
    (Polynomial.X ^ n : Polynomial A).IsDistinguishedAt (IsLocalRing.maximalIdeal A) ∧
      (Polynomial.X ^ n : Polynomial A).natDegree = n := by
  refine ⟨⟨⟨fun {i} hi ↦ ?_⟩, Polynomial.monic_X_pow n⟩, Polynomial.natDegree_X_pow n⟩
  rw [Polynomial.natDegree_X_pow] at hi
  simp [Polynomial.coeff_X_pow, hi.ne]

end PowerSeries

namespace MvPowerSeries

/-- The Jacobian matrix of the identity of `A⟦X⟧` is the identity matrix. -/
theorem jacobianAlgHom_id (σ A : Type*) [CommRing A] [DecidableEq σ] :
    jacobianAlgHom (AlgHom.id A (MvPowerSeries σ A)) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [jacobianAlgHom, jacobian, coeff_X]
  · simp [jacobianAlgHom, jacobian, coeff_X, h,
      Finsupp.single_left_inj one_ne_zero, Ne.symm h]

/-- The Jacobian of `(Y₀ + 2Y₁, Y₁)` is `[[1, 2], [0, 1]]`: row `i` holds the linear part of the
`i`-th series (not its transpose). -/
theorem jacobian_example :
    jacobian ![(X 0 + X 1 + X 1 : MvPowerSeries (Fin 2) ℤ), X 1] = !![1, 2; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, coeff_X, Finsupp.single_left_inj one_ne_zero]

end MvPowerSeries
