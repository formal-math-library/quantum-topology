import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylGroup
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixExistence
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Weights with the same monodromy scalars

At `ζ = s ^ L` a weight `x` gives the character `η ↦ s ^ (2 (x | η))` of the weight lattice. Two
weights that differ by an element of the root lattice and whose characters have the same sums over
every Weyl orbit are in one orbit of the affine Weyl group: by the independence of characters a
Weyl translate of one has the character of the other, and a weight of the root lattice with trivial
character is a translation.

## Main statements

* `Canon.CartanDatum.IsFiniteType.exists_affineWeyl_of_orbitSum_eq`
* `Canon.CartanDatum.IsFiniteType.orbitSum_eq_of_weightedSum_eq`: the orbit sums follow from the
  sums over any invariant triangular system of multiplicities.
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] (D : CartanDatum I)

lemma weightExponent_zsmul_left (m : ℤ) (μ ν : I → ℤ) :
    D.weightExponent (m • μ) ν = m * D.weightExponent μ ν := by
  rw [← smul_eq_mul]
  exact map_zsmul
    (AddMonoidHom.mk' (fun a => D.weightExponent a ν) fun a b => weightExponent_add_left a b ν)
    m μ

lemma weightExponent_zsmul_right (m : ℤ) (μ ν : I → ℤ) :
    D.weightExponent μ (m • ν) = m * D.weightExponent μ ν := by
  rw [weightExponent_comm, weightExponent_zsmul_left, weightExponent_comm]

omit [Fintype I] in
/-- The pairing of a simple root with `2ρ` is the squared length of the root. -/
lemma IsFiniteType.weightPairing_root_twoRho {D : CartanDatum I} (h : D.IsFiniteType) (i : I) :
    D.weightPairing (D.weightLattice.root i) D.twoRho = 2 * D.d i := by
  have e := D.weightPairing_rootHom (single i 1) D.twoRho
  rw [RootDatum.rootHom_single, one_smul] at e
  rw [e, D.form_comm, form_single_one_left, h.coroot_twoRho]
  ring

variable {D}

omit [Fintype I] in
/-- Every orbit of the Weyl group on the weight lattice contains a dominant weight. -/
lemma IsFiniteType.exists_isDominant_apply (h : D.IsFiniteType) (η : I → ℤ) :
    ∃ w : D.weightLattice.weylGroup, D.weightLattice.IsDominant (w.1 η) := by
  have := h.finite_weightLattice_weylGroup
  obtain ⟨w, hw⟩ := Finite.exists_max
    fun w : D.weightLattice.weylGroup => D.weightPairing (w.1 η) D.twoRho
  refine ⟨w, fun i => ?_⟩
  have hle := hw ⟨D.weightLattice.reflection i * w.1,
    mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) w.2⟩
  change D.weightPairing (D.weightLattice.reflection i (w.1 η)) D.twoRho ≤ _ at hle
  rw [RootDatum.reflection_apply, sub_eq_add_neg, weightPairing_add_left, ← neg_smul,
    weightPairing_smul, h.weightPairing_root_twoRho] at hle
  have hd : (0 : ℤ) < D.d i := by exact_mod_cast D.d_pos i
  nlinarith

omit [Fintype I] in
/-- A dominant weight has non-negative pairing with `2ρ`. -/
lemma weightPairing_twoRho_nonneg {μ : I → ℤ} (hμ : D.weightLattice.IsDominant μ) :
    0 ≤ D.weightPairing μ D.twoRho := by
  have hT : 0 ≤ D.twoRho := finsum_mem_induction (fun x => 0 ≤ x) le_rfl
    (fun _ _ ha hb => add_nonneg ha hb) fun β hβ => hβ.2
  simp only [weightPairing, linearCombination_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hT j) (mul_nonneg (Int.natCast_nonneg _) (hμ j))

/-- The exponent of the form is invariant under the Weyl group. -/
lemma IsFiniteType.weightExponent_weylGroup (h : D.IsFiniteType)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ D.weightLattice.weylGroup) (μ ν : I → ℤ) :
    D.weightExponent (w μ) (w ν) = D.weightExponent μ ν := by
  induction hw using Subgroup.closure_induction generalizing μ ν with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    have : Nonempty I := ⟨i⟩
    have e : ∀ x, (D.symmetriserGcd : ℤ) * D.weightExponent x (D.weightLattice.root i) =
        (D.weightDenominator : ℤ) * ((D.d i : ℤ) * x i) := fun x => by
      simpa using h.gcd_mul_weightExponent_root x i
    have hg : (D.symmetriserGcd : ℤ) ≠ 0 := Int.natCast_ne_zero.2 D.symmetriserGcd_pos.ne'
    refine mul_left_cancel₀ hg ?_
    simp only [RootDatum.reflection_apply, sub_eq_add_neg, ← neg_smul, weightExponent_add_left,
      weightExponent_add_right, weightExponent_zsmul_left, weightExponent_zsmul_right]
    rw [weightExponent_comm (D.weightLattice.root i) ν]
    have hr : (D.weightLattice.root i) i = 2 := D.a_self i
    have hμ := e μ
    have hν := e ν
    have hii := e (D.weightLattice.root i)
    rw [hr] at hii
    have hc : ∀ x : I → ℤ, D.weightLattice.coroot i x = x i := fun x => rfl
    rw [hc, hc]
    linear_combination (-(ν i)) * hμ + (-(μ i)) * hν + μ i * ν i * hii
  | one => rfl
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, ha, hb]
  | inv a _ ha =>
    rw [← ha (a⁻¹ μ) (a⁻¹ ν), ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, mul_inv_cancel]
    rfl

variable {k : Type*} [Field k]

variable (D) in
/-- The character `η ↦ s ^ (2 g L (x | η))` of the weight lattice, `g` the gcd of the
symmetrisers. -/
def monodromyCharacter (s : kˣ) (x : I → ℤ) : Multiplicative (I → ℤ) →* k where
  toFun η := ((s ^ (2 * ((D.symmetriserGcd : ℤ) * D.weightExponent x η.toAdd)) : kˣ) : k)
  map_one' := by
    have : D.weightExponent x 0 = 0 := by
      simpa using D.weightExponent_zsmul_right 0 x 0
    simp [this]
  map_mul' a b := by
    rw [toAdd_mul, weightExponent_add_right, mul_add, mul_add, zpow_add, Units.val_mul]

variable (D) in
/-- The sum of the character of `x` over the orbit of `η`, with multiplicity the stabiliser. -/
def orbitSum (s : kˣ) (x η : I → ℤ) : k :=
  ∑ᶠ w : D.weightLattice.weylGroup, D.monodromyCharacter s x (.ofAdd (w.1 η))

lemma orbitSum_apply (s : kˣ) (x η : I → ℤ) {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hw : w ∈ D.weightLattice.weylGroup) : D.orbitSum s x (w η) = D.orbitSum s x η :=
  finsum_eq_of_bijective (f := fun v : D.weightLattice.weylGroup =>
      D.monodromyCharacter s x (.ofAdd (v.1 (w η))))
    (g := fun v : D.weightLattice.weylGroup => D.monodromyCharacter s x (.ofAdd (v.1 η)))
    (fun v : D.weightLattice.weylGroup => v * (⟨w, hw⟩ : D.weightLattice.weylGroup))
    (Group.mulRight_bijective _) fun v => by rw [Subgroup.coe_mul, LinearEquiv.mul_apply]

/-- Two characters with equal sums over the orbits of all dominant weights are translates of
each other by an element of the Weyl group. -/
lemma IsFiniteType.exists_monodromyCharacter_eq [CharZero k] (h : D.IsFiniteType) {s : kˣ}
    {x y : I → ℤ}
    (hsum : ∀ η, D.weightLattice.IsDominant η → D.orbitSum s x η = D.orbitSum s y η) :
    ∃ v : D.weightLattice.weylGroup,
      D.monodromyCharacter s (v.1 x) = D.monodromyCharacter s y := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  have hswap : ∀ (v : D.weightLattice.weylGroup) (z η : I → ℤ),
      D.monodromyCharacter s (v.1 z) (.ofAdd (v.1 η)) = D.monodromyCharacter s z (.ofAdd η) :=
    fun v z η => by simp [monodromyCharacter, h.weightExponent_weylGroup v.2]
  have hrep : ∀ z η, D.orbitSum s z η = ∑ v : D.weightLattice.weylGroup,
      D.monodromyCharacter s (v.1 z) (.ofAdd η) := fun z η => by
    rw [orbitSum, finsum_eq_sum_of_fintype]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun v => ?_
    rw [Equiv.inv_apply, ← hswap v⁻¹ z (v.1 η), ← LinearEquiv.mul_apply v⁻¹.1 v.1,
      ← Subgroup.coe_mul, inv_mul_cancel]
    rfl
  have hall : ∀ η, D.orbitSum s x η = D.orbitSum s y η := fun η => by
    obtain ⟨w, hw⟩ := h.exists_isDominant_apply η
    rw [← orbitSum_apply s x η w.2, ← orbitSum_apply s y η w.2, hsum _ hw]
  set χx := fun v : D.weightLattice.weylGroup => D.monodromyCharacter s (v.1 x) with hχx
  set χy := fun v : D.weightLattice.weylGroup => D.monodromyCharacter s (v.1 y) with hχy
  -- the two multisets of characters agree, by the independence of characters
  set f : (Multiplicative (I → ℤ) →* k) →₀ k :=
    ∑ v, single (χx v) (1 : k) - ∑ v, single (χy v) (1 : k) with hf
  have hf0 : f = 0 := by
    refine linearIndependent_iff.1 (linearIndependent_monoidHom (Multiplicative (I → ℤ)) k) f ?_
    rw [hf, map_sub, map_sum, map_sum]
    funext η
    simp only [linearCombination_single, one_smul, Pi.sub_apply, Finset.sum_apply, Pi.zero_apply]
    rw [← ofAdd_toAdd η]
    simp only [hχx, hχy]
    rw [← hrep, ← hrep, hall, sub_self]
  by_contra! hne
  have h1 := DFunLike.congr_fun hf0 (χy 1)
  have hy1 : χy 1 = D.monodromyCharacter s y := rfl
  simp only [hf, Finsupp.sub_apply, Finsupp.finsetSum_apply, single_apply, Finset.sum_boole,
    Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finset.filter_eq_empty_iff.2 fun v _ => by rw [hy1]; exact hne v, Finset.card_empty,
    Nat.cast_zero, zero_sub, neg_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at h1
  exact Finset.eq_empty_iff_forall_notMem.1 h1 1 (by simp)

omit [Fintype I] in
/-- A weight and its translate by the Weyl group differ by an element of the root lattice. -/
lemma exists_sub_apply_eq_rootHom {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (hg : g ∈ D.weightLattice.weylGroup) (z : I → ℤ) :
    ∃ b, z - g z = D.weightLattice.rootHom b := by
  induction hg using Subgroup.closure_induction generalizing z with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨single i (z i), by
      rw [RootDatum.reflection_apply, RootDatum.rootHom_single, sub_sub_cancel]; rfl⟩
  | one => exact ⟨0, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨p, hp⟩ := hb z
    obtain ⟨q, hq⟩ := ha (b z)
    exact ⟨p + q, by rw [map_add, ← hp, ← hq, LinearEquiv.mul_apply]; abel⟩
  | inv a _ ha =>
    obtain ⟨p, hp⟩ := ha (a⁻¹ z)
    refine ⟨-p, ?_⟩
    rw [map_neg, ← hp, ← LinearEquiv.mul_apply, mul_inv_cancel]
    simp

/-- The exponent of a fundamental weight against the root lattice reads off a coefficient. -/
lemma IsFiniteType.gcd_mul_weightExponent_rootHom_single [DecidableEq I] (h : D.IsFiniteType)
    (u : I →₀ ℤ) (j : I) :
    (D.symmetriserGcd : ℤ) * D.weightExponent (D.weightLattice.rootHom u) (Pi.single j 1) =
      (D.weightDenominator : ℤ) * ((D.d j : ℤ) * u j) := by
  induction u using Finsupp.induction_linear with
  | zero =>
    have h0 := D.weightExponent_zsmul_left 0 0 (Pi.single j 1)
    simp only [smul_zero, zero_mul] at h0
    simp [h0]
  | add u w hu hw => rw [map_add, weightExponent_add_left, mul_add, hu, hw]; simp; ring
  | single i n =>
    rw [RootDatum.rootHom_single, weightExponent_zsmul_left, weightExponent_comm]
    have := h.gcd_mul_weightExponent_root (Pi.single j 1) i
    rw [RootDatum.rootHom_single, one_smul] at this
    rcases eq_or_ne i j with rfl | hij
    · rw [Pi.single_eq_same, mul_one] at this
      rw [single_eq_same]; linear_combination n * this
    · rw [Pi.single_eq_of_ne hij] at this
      rw [single_eq_of_ne hij.symm]; linear_combination n * this

/-- If `ζ ^ (2 d b) = 1` then `l'` divides `b d / g`, for `l` the order of `ζ ^ g`. -/
lemma reducedOrder_orderOf_dvd {G : Type*} [Group G] {u : G} {n : ℤ} (hn : u ^ (2 * n) = 1) :
    (reducedOrder (orderOf u) : ℤ) ∣ n := by
  have hdvd := orderOf_dvd_iff_zpow_eq_one.2 hn
  rw [reducedOrder]
  rcases Nat.even_or_odd (orderOf u) with ⟨r, hr⟩ | hodd
  · rw [hr, ← two_mul, Nat.gcd_eq_right (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ two_pos]
    rw [hr, Nat.cast_add, ← two_mul] at hdvd
    exact (mul_dvd_mul_iff_left two_ne_zero).1 hdvd
  · rw [Nat.coprime_iff_gcd_eq_one.1 hodd.coprime_two_right, Nat.div_one]
    have hcop : IsCoprime ((orderOf u : ℕ) : ℤ) 2 := by
      exact_mod_cast Nat.isCoprime_iff_coprime.2 hodd.coprime_two_right
    exact hcop.dvd_of_dvd_mul_left hdvd

/-- An element of the root lattice whose character at `ζ = s ^ L` is trivial is a translation of
the affine Weyl group at the order of `ζ ^ g`, `g` the gcd of the symmetrisers. -/
lemma IsFiniteType.rootHom_mem_affineTranslations (h : D.IsFiniteType) {s ζ : kˣ}
    (hs : s ^ D.weightDenominator = ζ) {b : I →₀ ℤ}
    (hb : D.monodromyCharacter s (D.weightLattice.rootHom b) = 1) :
    D.weightLattice.rootHom b ∈ D.affineTranslations (orderOf (ζ ^ D.symmetriserGcd)) := by
  classical
  rw [← sum_single b, map_finsuppSum]
  refine sum_mem fun j _ => ?_
  simp only [RootDatum.rootHom_single]
  obtain ⟨q, hq⟩ : (D.translationMultiple (orderOf (ζ ^ D.symmetriserGcd)) j : ℤ) ∣ b j := by
    refine D.translationMultiple_dvd (reducedOrder_orderOf_dvd ?_)
    have he : (s ^ (2 * ((D.symmetriserGcd : ℤ) *
        D.weightExponent (D.weightLattice.rootHom b) (Pi.single j 1))) : kˣ) = 1 :=
      Units.ext (by
        simpa [monodromyCharacter] using DFunLike.congr_fun hb (.ofAdd (Pi.single j (1 : ℤ))))
    rw [h.gcd_mul_weightExponent_rootHom_single] at he
    have hd : (D.d j : ℤ) = (D.symmetriserGcd : ℤ) * (D.d j / D.symmetriserGcd : ℕ) := by
      exact_mod_cast (Nat.mul_div_cancel' (D.symmetriserGcd_dvd j)).symm
    rw [← he, ← hs, ← pow_mul, ← zpow_natCast, ← zpow_mul, hd]
    congr 1
    push_cast
    ring
  rw [hq, mul_comm, mul_smul]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) q

/-- Two weights that differ by an element of the root lattice and have the same orbit sums at
`ζ = s ^ L` are in one orbit of the affine Weyl group at the order of `ζ ^ g`, with `g` the gcd of
the symmetrisers. -/
theorem IsFiniteType.exists_affineWeyl_of_orbitSum_eq [CharZero k] (h : D.IsFiniteType)
    {s ζ : kˣ} (hs : s ^ D.weightDenominator = ζ) {x y : I → ℤ} {c : I →₀ ℤ}
    (hc : y = x + D.weightLattice.rootHom c)
    (hsum : ∀ η, D.weightLattice.IsDominant η → D.orbitSum s x η = D.orbitSum s y η) :
    ∃ a ∈ D.affineWeylGroup (orderOf (ζ ^ D.symmetriserGcd)), a x = y := by
  obtain ⟨v, hv⟩ := h.exists_monodromyCharacter_eq hsum
  obtain ⟨b, hb⟩ := exists_sub_apply_eq_rootHom v.2 x
  have hb' : y - v.1 x = D.weightLattice.rootHom (c + b) := by rw [map_add, ← hb, hc]; abel
  have hchar : D.monodromyCharacter s (D.weightLattice.rootHom (c + b)) = 1 := by
    refine MonoidHom.ext fun η => ?_
    have e := DFunLike.congr_fun hv η
    simp only [monodromyCharacter, MonoidHom.coe_mk, OneHom.coe_mk] at e
    have hadd := weightExponent_add_left (D := D) (v.1 x) (y - v.1 x) η.toAdd
    rw [add_sub_cancel] at hadd
    rw [hadd, mul_add, mul_add, zpow_add, Units.val_mul] at e
    rw [← hb']
    exact mul_left_cancel₀ (Units.ne_zero _) (e.symm.trans (mul_one _).symm)
  have ht := h.rootHom_mem_affineTranslations hs hchar
  rw [← hb'] at ht
  exact ⟨_, mul_mem (D.constVAdd_mem_affineWeylGroup ht) (D.toAffineEquiv_mem_affineWeylGroup v.2),
    by simp⟩

/-- If for every dominant `ν` the sums of the two characters over a system of weights of `ν` agree,
the system being invariant under the Weyl group, supported below `ν` and with `ν` in its support,
then the orbit sums agree. -/
theorem IsFiniteType.orbitSum_eq_of_weightedSum_eq [CharZero k] (h : D.IsFiniteType) {s : kˣ}
    {x y : I → ℤ} (m : (I → ℤ) → (I → ℤ) →₀ ℕ)
    (hinv : ∀ ν, D.weightLattice.IsDominant ν → ∀ w ∈ D.weightLattice.weylGroup, ∀ η,
      m ν (w η) = m ν η)
    (htop : ∀ ν, D.weightLattice.IsDominant ν → m ν ν ≠ 0)
    (hbelow : ∀ ν, D.weightLattice.IsDominant ν → ∀ η, m ν η ≠ 0 →
      ∃ u : I →₀ ℤ, 0 ≤ u ∧ ν = η + D.weightLattice.rootHom u)
    (hsum : ∀ ν, D.weightLattice.IsDominant ν →
      ((m ν).sum fun η n => (n : k) * D.monodromyCharacter s x (.ofAdd η)) =
        (m ν).sum fun η n => (n : k) * D.monodromyCharacter s y (.ofAdd η)) :
    ∀ ν, D.weightLattice.IsDominant ν → D.orbitSum s x ν = D.orbitSum s y ν := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  intro ν hν
  induction hn : (D.weightPairing ν D.twoRho).toNat using Nat.strong_induction_on
    generalizing ν with
  | _ n ih =>
  have havg : ∀ z, ((m ν).sum fun η n => (n : k) * D.orbitSum s z η) =
      (Fintype.card D.weightLattice.weylGroup : k) *
        (m ν).sum fun η n => (n : k) * D.monodromyCharacter s z (.ofAdd η) := by
    intro z
    simp only [orbitSum, finsum_eq_sum_of_fintype, Finsupp.sum, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.mul_sum, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_bij' (fun η _ => w.1 η)
      (fun η _ => (w⁻¹ : D.weightLattice.weylGroup).1 η) ?_ ?_ ?_ ?_ ?_
    · intro η hη
      rwa [Finsupp.mem_support_iff, hinv ν hν _ w.2, ← Finsupp.mem_support_iff]
    · intro η hη
      rwa [Finsupp.mem_support_iff, hinv ν hν _ w⁻¹.2, ← Finsupp.mem_support_iff]
    · intro η _
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
    · intro η _
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
    · intro η _
      rw [hinv ν hν _ w.2]
  have hrest : ∀ η ∈ (m ν).support, (∀ w : D.weightLattice.weylGroup, w.1 η ≠ ν) →
      D.orbitSum s x η = D.orbitSum s y η := by
    intro η hη hne
    obtain ⟨w, hw⟩ := h.exists_isDominant_apply η
    rw [← orbitSum_apply s x η w.2, ← orbitSum_apply s y η w.2]
    obtain ⟨u, hu, hue⟩ := hbelow ν hν (w.1 η) (by
      rw [hinv ν hν _ w.2]; exact Finsupp.mem_support_iff.1 hη)
    refine ih _ ?_ _ hw rfl
    have hu0 : u ≠ 0 := fun e => hne w (by simp [hue, e])
    have hpos : 0 < D.weightPairing (D.weightLattice.rootHom u) D.twoRho := by
      rw [weightPairing_rootHom, D.form_comm, ← D.weightPairing_rootHom D.twoRho u]
      refine weightPairing_pos (fun i => ?_) hu hu0
      rw [weightLattice_rootHom_apply, h.coroot_twoRho]
      exact two_pos
    have h0 := weightPairing_twoRho_nonneg (D := D) hw
    rw [← hn, hue, weightPairing_add_left]
    omega
  have hdiff : ∀ η ∈ (m ν).support, (m ν η : k) * (D.orbitSum s x η - D.orbitSum s y η) =
      (if ∃ w : D.weightLattice.weylGroup, w.1 η = ν then (m ν η : k) else 0) *
        (D.orbitSum s x ν - D.orbitSum s y ν) := by
    intro η hη
    split_ifs with he
    · obtain ⟨w, rfl⟩ := he
      rw [orbitSum_apply s x η w.2, orbitSum_apply s y η w.2]
    · rw [hrest η hη fun w e => he ⟨w, e⟩, sub_self, mul_zero, zero_mul]
  have key : (∑ η ∈ (m ν).support,
      if ∃ w : D.weightLattice.weylGroup, w.1 η = ν then (m ν η : k) else 0) *
        (D.orbitSum s x ν - D.orbitSum s y ν) = 0 := by
    rw [Finset.sum_mul, ← Finset.sum_congr rfl hdiff]
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 ((havg x).trans (by rw [hsum ν hν]; exact (havg y).symm))
  refine sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left ?_)
  have hcast : (∑ η ∈ (m ν).support,
      if ∃ w : D.weightLattice.weylGroup, w.1 η = ν then (m ν η : k) else 0) =
      ((∑ η ∈ (m ν).support,
        if ∃ w : D.weightLattice.weylGroup, w.1 η = ν then m ν η else 0 : ℕ) : k) := by
    push_cast
    rfl
  rw [hcast]
  refine Nat.cast_ne_zero.2 ?_
  refine (Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero (htop ν hν)) ?_))
  calc m ν ν = if ∃ w : D.weightLattice.weylGroup, w.1 ν = ν then m ν ν else 0 :=
        (if_pos ⟨1, rfl⟩).symm
    _ ≤ _ := Finset.single_le_sum (f := fun η =>
          if ∃ w : D.weightLattice.weylGroup, w.1 η = ν then m ν η else 0)
        (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 (htop ν hν))

end Canon.CartanDatum

end
