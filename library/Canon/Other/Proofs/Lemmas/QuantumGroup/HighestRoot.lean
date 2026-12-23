import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Canon.Other.Proofs.QuantumGroup.SimpleDatum

/-!
# Dominant roots, the highest root and the highest short root

In a simple Cartan datum every positive root lies below a dominant root of the same length, a
dominant root no shorter than another one lies above it, and the ratio of two lengths of dominant
roots is at most three. Hence the highest root and the highest short root exist, they give the only
two lengths, and the ratio of their lengths is the lacing number.

## Main results

* `Canon.CartanDatum.IsSimple.exists_isHighestRoot`
* `Canon.CartanDatum.IsSimple.exists_isHighestShortRoot`
* `Canon.CartanDatum.IsSimple.form_highestShortRoot`: it is twice the gcd of the symmetrisers.
* `Canon.CartanDatum.IsSimple.form_highestRoot`: it is the lacing number times that.
* `Canon.CartanDatum.IsSimple.highestRoot_le_lacingNumber_smul`
-/

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} {D : CartanDatum I}

/-- A positive root is not zero. -/
lemma ne_zero_of_mem_positiveRoots {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) : β ≠ 0 := by
  obtain ⟨⟨g, hg, i, rfl⟩, -⟩ := hβ
  simp

/-- A positive root has positive length. -/
lemma IsFiniteType.form_self_pos (h : D.IsFiniteType) {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) :
    0 < D.form β β :=
  h.2 β (ne_zero_of_mem_positiveRoots hβ)

/-- The form, expanded in the coordinates of its first argument. -/
lemma form_eq_sum_coroot (x y : I →₀ ℤ) :
    D.form x y = x.sum fun i c => c * (D.d i * D.rootLattice.coroot i y) := by
  conv_lhs => rw [← x.sum_single]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show single i (x i) = x i • single i (1 : ℤ) by simp, map_smul, LinearMap.smul_apply,
    smul_eq_mul, form_single_one_left]

/-- A dominant element pairs non-negatively with the non-negative elements. -/
lemma form_nonneg_of_dominant {x y : I →₀ ℤ} (hx : 0 ≤ x)
    (hy : ∀ i, 0 ≤ D.rootLattice.coroot i y) : 0 ≤ D.form x y := by
  rw [form_eq_sum_coroot]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (mul_nonneg (Int.natCast_nonneg _) (hy i))

/-- A dominant positive root in a simple datum has full support. -/
lemma IsSimple.apply_pos_of_dominant (h : D.IsSimple) {γ : I →₀ ℤ} (hγ : γ ∈ D.positiveRoots)
    (hd : ∀ i, 0 ≤ D.rootLattice.coroot i γ) (i : I) : 0 < γ i := by
  classical
  by_contra hi
  have hne : (γ.support : Set I) ≠ Set.univ := fun e => by
    have : i ∈ (γ.support : Set I) := e ▸ Set.mem_univ i
    exact (mem_support_iff.1 this) (le_antisymm (not_lt.1 hi) (hγ.2 i))
  obtain ⟨p, hp, j, hj, ha⟩ := h.2.2 _
    (by simpa using support_nonempty_iff.2 (ne_zero_of_mem_positiveRoots hγ)) hne
  have hpos : 0 < γ p := lt_of_le_of_ne (hγ.2 p) (mem_support_iff.1 hp).symm
  have hneg : D.rootLattice.coroot j γ < 0 := by
    show linearCombination ℤ (D.a j) γ < 0
    rw [linearCombination_apply, Finsupp.sum]
    refine Finset.sum_neg' (fun k hk => ?_) ⟨p, hp, ?_⟩
    · exact mul_nonpos_of_nonneg_of_nonpos (hγ.2 k) (D.a_nonpos fun e => hj (e ▸ hk))
    · exact mul_neg_of_pos_of_neg hpos (lt_of_le_of_ne (D.a_nonpos fun e => hj (e ▸ hp))
        fun e => ha (D.a_eq_zero_symm e))
  exact absurd (hd j) (not_le.2 hneg)

/-- Two dominant positive roots in a simple datum have positive pairing. -/
lemma IsSimple.form_pos_of_dominant (h : D.IsSimple) {γ δ : I →₀ ℤ} (hγ : γ ∈ D.positiveRoots)
    (hγd : ∀ i, 0 ≤ D.rootLattice.coroot i γ) (hδ : δ ∈ D.positiveRoots)
    (hδd : ∀ i, 0 ≤ D.rootLattice.coroot i δ) : 0 < D.form δ γ := by
  rw [form_eq_sum_coroot]
  obtain ⟨i, hi⟩ : ∃ i, 0 < D.rootLattice.coroot i γ := by
    by_contra! hc
    have h0 := h.1.form_self_pos hγ
    rw [form_eq_sum_coroot] at h0
    exact h0.ne' (Finset.sum_eq_zero fun i _ => by simp [le_antisymm (hc i) (hγd i)])
  exact Finset.sum_pos'
    (fun j _ => mul_nonneg (hδ.2 j) (mul_nonneg (Int.natCast_nonneg _) (hγd j)))
    ⟨i, mem_support_iff.2 (h.apply_pos_of_dominant hδ hδd i).ne',
      mul_pos (h.apply_pos_of_dominant hδ hδd i) (mul_pos (by exact_mod_cast D.d_pos i) hi)⟩

/-- The length of a root divides twice its pairing with any element. -/
lemma form_self_dvd_two_mul_form {γ : I →₀ ℤ} (hγ : γ ∈ D.positiveRoots) (y : I →₀ ℤ) :
    D.form γ γ ∣ 2 * D.form γ y := by
  obtain ⟨⟨g, hg, j, rfl⟩, -⟩ := hγ
  rw [D.form_of_mem_weylGroup hg, form_single, dot_self, ← g.apply_symm_apply y,
    D.form_of_mem_weylGroup hg, form_single_one_left, one_mul, one_mul, ← mul_assoc]
  exact dvd_mul_right _ _

/-- The reflection in a positive root maps a positive root to a positive or negative root. -/
lemma IsFiniteType.sub_smul_nonneg_or_nonpos (h : D.IsFiniteType) {γ δ : I →₀ ℤ}
    (hγ : γ ∈ D.positiveRoots) (hδ : δ ∈ D.positiveRoots) {n : ℤ}
    (hn : 2 * D.form γ δ = n * D.form γ γ) : 0 ≤ δ - n • γ ∨ δ - n • γ ≤ 0 := by
  obtain ⟨⟨g, hg, j, rfl⟩, -⟩ := hγ
  obtain ⟨⟨f, hf, i, rfl⟩, -⟩ := hδ
  have hn' : D.rootLattice.coroot j (g⁻¹ (f (single i 1))) = n := by
    have hd : (2 * D.d j : ℤ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast (D.d_pos j).ne')
    refine mul_left_cancel₀ hd ?_
    rw [D.form_of_mem_weylGroup hg, form_single, dot_self, ← g.apply_symm_apply (f (single i 1)),
      D.form_of_mem_weylGroup hg, form_single_one_left] at hn
    exact ((mul_assoc _ _ _).trans hn).trans (by ring)
  have e : (g * D.simpleReflection j * g⁻¹ * f) (single i 1) =
      f (single i 1) - n • g (single j 1) := by
    rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
      simpleReflection_eq_sub_single, hn', map_sub, show single j n = n • single j (1 : ℤ) by simp,
      map_smul, ← LinearEquiv.mul_apply, mul_inv_cancel]
    rfl
  rw [← e]
  exact h.nonneg_or_nonpos (mul_mem (mul_mem (mul_mem hg (D.simpleReflection_mem_weylGroup j))
    (inv_mem hg)) hf) i

/-- A dominant root that is no longer than another one lies below it; unless the two are equal,
twice their pairing is the greater length. -/
lemma IsSimple.le_of_dominant (h : D.IsSimple) {γ δ : I →₀ ℤ} (hγ : γ ∈ D.positiveRoots)
    (hγd : ∀ i, 0 ≤ D.rootLattice.coroot i γ) (hδ : δ ∈ D.positiveRoots)
    (hδd : ∀ i, 0 ≤ D.rootLattice.coroot i δ) (hle : D.form δ δ ≤ D.form γ γ) :
    δ ≤ γ ∧ (δ ≠ γ → 2 * D.form γ δ = D.form γ γ) := by
  rcases eq_or_ne δ γ with rfl | hne
  · exact ⟨le_rfl, fun hne => absurd rfl hne⟩
  obtain ⟨n, hn⟩ := form_self_dvd_two_mul_form hγ δ
  have hp := h.form_pos_of_dominant hδ hδd hγ hγd
  have hL := h.1.form_self_pos hγ
  have hlt := h.1.2 (γ - δ) (sub_ne_zero.2 hne.symm)
  simp only [map_sub, LinearMap.sub_apply, D.form_comm δ γ] at hlt
  obtain rfl : n = 1 := by
    have h0 : 0 < n := by nlinarith
    have h2 : n < 2 := by nlinarith
    omega
  rw [mul_one] at hn
  refine ⟨?_, fun _ => hn⟩
  rcases h.1.sub_smul_nonneg_or_nonpos hγ hδ (n := 1) (by rw [one_mul]; exact hn) with h1 | h1 <;>
    rw [one_smul] at h1
  · have := form_nonneg_of_dominant h1 hγd
    simp only [map_sub, LinearMap.sub_apply, D.form_comm δ γ] at this
    omega
  · exact sub_nonpos.1 h1

/-- Every positive root lies below a dominant root of the same length. -/
lemma IsFiniteType.exists_dominant_ge (h : D.IsFiniteType) {β : I →₀ ℤ}
    (hβ : β ∈ D.positiveRoots) :
    ∃ γ ∈ D.positiveRoots, β ≤ γ ∧ D.form γ γ = D.form β β ∧
      ∀ i, 0 ≤ D.rootLattice.coroot i γ := by
  obtain ⟨γ, ⟨hγ, hle, hlen⟩, hmax⟩ :=
    (h.finite_positiveRoots.subset (fun γ hγ => hγ.1 :
      {γ | γ ∈ D.positiveRoots ∧ β ≤ γ ∧ D.form γ γ = D.form β β} ⊆ _)).exists_maximal
      ⟨β, hβ, le_rfl, rfl⟩
  refine ⟨γ, hγ, hle, hlen, fun i => not_lt.1 fun hi => ?_⟩
  have hle' : γ ≤ D.simpleReflection i γ := by
    rw [simpleReflection_eq_sub_single, le_sub_self_iff]
    exact single_nonpos.2 hi.le
  have hne : γ ≠ single i 1 := by
    rintro rfl
    rw [rootLattice_coroot_single, D.a_self] at hi
    omega
  have := hmax ⟨(h.reflection_mem_positiveRoots i hγ hne).1, hle.trans hle',
    (D.form_simpleReflection i γ γ).trans hlen⟩ hle'
  have e := DFunLike.congr_fun (le_antisymm this hle') i
  rw [simpleReflection_eq_sub_single, Finsupp.sub_apply, single_eq_same] at e
  omega

/-- A highest root is unique. -/
lemma IsHighestRoot.unique {θ θ' : I →₀ ℤ} (hθ : D.IsHighestRoot θ) (hθ' : D.IsHighestRoot θ') :
    θ = θ' :=
  le_antisymm (hθ'.2 _ hθ.1) (hθ.2 _ hθ'.1)

/-- A highest short root is unique. -/
lemma IsHighestShortRoot.unique {φ φ' : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ)
    (hφ' : D.IsHighestShortRoot φ') : φ = φ' :=
  le_antisymm (hφ'.2 _ hφ.1) (hφ.2 _ hφ'.1)

/-- A highest short root is positive. -/
lemma IsHighestShortRoot.mem_positiveRoots {φ : I →₀ ℤ} (hφ : D.IsHighestShortRoot φ) :
    φ ∈ D.positiveRoots := by
  rcases hφ.1.1 with h | h
  · exact h
  · have hle := hφ.2 (-φ) ⟨Or.inl h, fun γ hγ => by simpa using hφ.1.2 γ hγ⟩
    have h0 : -φ = 0 := le_antisymm (hle.trans (neg_nonneg.1 h.2)) h.2
    exact absurd h0 (ne_zero_of_mem_positiveRoots h)

/-- The highest root is dominant. -/
lemma IsHighestRoot.coroot_nonneg (h : D.IsFiniteType) {θ : I →₀ ℤ} (hθ : D.IsHighestRoot θ) :
    ∀ i, 0 ≤ D.rootLattice.coroot i θ := by
  obtain ⟨γ, hγ, hle, -, hd⟩ := h.exists_dominant_ge hθ.1
  rwa [le_antisymm hle (hθ.2 γ hγ)]

/-- The highest short root is dominant. -/
lemma IsHighestShortRoot.coroot_nonneg (h : D.IsFiniteType) {φ : I →₀ ℤ}
    (hφ : D.IsHighestShortRoot φ) : ∀ i, 0 ≤ D.rootLattice.coroot i φ := by
  obtain ⟨γ, hγ, hle, hlen, hd⟩ := h.exists_dominant_ge hφ.mem_positiveRoots
  rwa [le_antisymm hle (hφ.2 γ ⟨Or.inl hγ, hlen ▸ hφ.1.2⟩)]

/-- A simple datum has a highest root. -/
theorem IsSimple.exists_isHighestRoot (h : D.IsSimple) : ∃ θ, D.IsHighestRoot θ := by
  obtain ⟨i⟩ := h.2.1
  obtain ⟨β, hβ, hmax⟩ := Set.exists_max_image D.positiveRoots (fun γ => D.form γ γ)
    h.1.finite_positiveRoots ⟨_, D.single_one_mem_positiveRoots i⟩
  obtain ⟨θ, hθ, -, hlen, hθd⟩ := h.1.exists_dominant_ge hβ
  refine ⟨θ, hθ, fun γ hγ => ?_⟩
  obtain ⟨δ, hδ, hle, -, hδd⟩ := h.1.exists_dominant_ge hγ
  exact hle.trans (h.le_of_dominant hθ hθd hδ hδd (hlen ▸ hmax δ hδ)).1

/-- A simple datum has a highest short root. -/
theorem IsSimple.exists_isHighestShortRoot (h : D.IsSimple) : ∃ φ, D.IsHighestShortRoot φ := by
  obtain ⟨i⟩ := h.2.1
  obtain ⟨β, hβ, hmin⟩ := Set.exists_min_image D.positiveRoots (fun γ => D.form γ γ)
    h.1.finite_positiveRoots ⟨_, D.single_one_mem_positiveRoots i⟩
  obtain ⟨φ, hφ, -, hlen, hφd⟩ := h.1.exists_dominant_ge hβ
  refine ⟨φ, ⟨Or.inl hφ, fun γ hγ => hlen ▸ hmin γ hγ⟩, fun γ hγ => ?_⟩
  rcases hγ.1 with hpos | hneg
  · obtain ⟨δ, hδ, hle, hlen', hδd⟩ := h.1.exists_dominant_ge hpos
    exact hle.trans (h.le_of_dominant hφ hφd hδ hδd (hlen' ▸ hγ.2 φ hφ)).1
  · exact (neg_nonneg.1 hneg.2).trans hφ.2

/-- The highest root is a longest root. -/
lemma IsSimple.form_le_highestRoot (h : D.IsSimple) {θ : I →₀ ℤ} (hθ : D.IsHighestRoot θ)
    {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) : D.form β β ≤ D.form θ θ := by
  obtain ⟨γ, hγ, -, hlen, hγd⟩ := h.1.exists_dominant_ge hβ
  rcases le_total (D.form γ γ) (D.form θ θ) with hc | hc
  · rwa [← hlen]
  · rw [← hlen, le_antisymm (hθ.2 γ hγ)
      (h.le_of_dominant hγ hγd hθ.1 (hθ.coroot_nonneg h.1) hc).1]

/-- The length of a dominant root is one, two or three times that of a shorter one, and then that
multiple of the shorter one lies above it. -/
lemma IsSimple.exists_form_eq_mul (h : D.IsSimple) {γ δ : I →₀ ℤ} (hγ : γ ∈ D.positiveRoots)
    (hγd : ∀ i, 0 ≤ D.rootLattice.coroot i γ) (hδ : δ ∈ D.positiveRoots)
    (hδd : ∀ i, 0 ≤ D.rootLattice.coroot i δ) (hle : D.form δ δ ≤ D.form γ γ) :
    ∃ n : ℤ, 1 ≤ n ∧ n ≤ 3 ∧ D.form γ γ = n * D.form δ δ ∧ γ ≤ n • δ := by
  rcases eq_or_ne δ γ with rfl | hne
  · exact ⟨1, le_rfl, by norm_num, (one_mul _).symm, (one_smul ℤ δ).ge⟩
  have hn := (h.le_of_dominant hγ hγd hδ hδd hle).2 hne
  obtain ⟨n, hm⟩ := form_self_dvd_two_mul_form hδ γ
  rw [D.form_comm δ γ, hn, mul_comm] at hm
  have hL := h.1.form_self_pos hδ
  have h1 : 1 ≤ n := by nlinarith [h.1.form_self_pos hγ]
  have h4 : n ≤ 4 := by
    by_contra!
    rcases eq_or_ne (2 • δ - γ) 0 with e | e
    · obtain rfl : γ = 2 • δ := (sub_eq_zero.1 e).symm
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at hm
      nlinarith
    · have := h.1.2 _ e
      simp only [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul,
        Nat.cast_ofNat, D.form_comm δ γ] at this
      nlinarith
  have h3 : n ≤ 3 := by
    by_contra! h5
    obtain rfl : n = 4 := by omega
    have e : 2 • δ - γ = 0 := by
      by_contra e
      have := h.1.2 _ e
      simp only [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply, nsmul_eq_mul,
        Nat.cast_ofNat, D.form_comm δ γ] at this
      linarith
    obtain ⟨⟨g, hg, j, rfl⟩, -⟩ := hγ
    have := congrArg (fun x : I →₀ ℤ => (g⁻¹ x) j) (sub_eq_zero.1 e)
    simp only [map_nsmul, ← LinearEquiv.mul_apply, inv_mul_cancel] at this
    have h2 : (2 : ℤ) * (g⁻¹ δ) j = 1 := by simpa using this
    omega
  refine ⟨n, h1, h3, hm, ?_⟩
  rcases h.1.sub_smul_nonneg_or_nonpos hδ hγ (n := n)
    (by rw [D.form_comm δ γ, hn, hm]) with hs | hs
  · have := form_nonneg_of_dominant hs hδd
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
    nlinarith
  · exact sub_nonpos.1 hs

/-- A positive root is as long as the highest root or as the highest short root. -/
lemma IsSimple.form_eq_or_eq (h : D.IsSimple) {θ φ : I →₀ ℤ} (hθ : D.IsHighestRoot θ)
    (hφ : D.IsHighestShortRoot φ) {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) :
    D.form β β = D.form φ φ ∨ D.form β β = D.form θ θ := by
  obtain ⟨δ, hδ, -, hlen, hδd⟩ := h.1.exists_dominant_ge hβ
  have hφd := hφ.coroot_nonneg h.1
  have hθd := hθ.coroot_nonneg h.1
  have h1 := hφ.1.2 δ hδ
  have h2 := h.form_le_highestRoot hθ hδ
  obtain ⟨a, ha, -, ea, -⟩ := h.exists_form_eq_mul hδ hδd hφ.mem_positiveRoots hφd h1
  obtain ⟨b, hb, -, eb, -⟩ := h.exists_form_eq_mul hθ.1 hθd hδ hδd h2
  obtain ⟨c, -, hc, ec, -⟩ := h.exists_form_eq_mul hθ.1 hθd hφ.mem_positiveRoots hφd (h1.trans h2)
  rw [← hlen]
  by_contra! hne
  have ha2 : 2 ≤ a := by
    rcases ha.eq_or_lt with e | e
    · exact absurd (by rw [ea, ← e, one_mul]) hne.1
    · omega
  have hb2 : 2 ≤ b := by
    rcases hb.eq_or_lt with e | e
    · exact absurd (by rw [eb, ← e, one_mul]) hne.2
    · omega
  have hab : c = b * a := mul_right_cancel₀ (h.1.form_self_pos hφ.mem_positiveRoots).ne'
    (by rw [← ec, eb, ea, mul_assoc])
  nlinarith

/-- The length of a root is twice the symmetriser of a simple root conjugate to it. -/
lemma exists_form_eq_two_mul_d {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) :
    ∃ j, D.form β β = 2 * D.d j := by
  obtain ⟨⟨g, hg, j, rfl⟩, -⟩ := hβ
  exact ⟨j, by rw [D.form_of_mem_weylGroup hg, form_single, dot_self, one_mul, one_mul]⟩

/-- With all symmetrisers one, every positive root has squared length two. -/
lemma form_self_eq_two (hd : ∀ i, D.d i = 1) {β : I →₀ ℤ} (hβ : β ∈ D.positiveRoots) :
    D.form β β = 2 := by
  obtain ⟨i, hi⟩ := exists_form_eq_two_mul_d hβ
  simpa [hd i] using hi

/-- In finite type the product of two opposite off-diagonal Cartan entries is at most three. -/
lemma IsFiniteType.a_mul_a_lt_four (h : D.IsFiniteType) {i j : I} (hij : i ≠ j) :
    D.a i j * D.a j i < 4 := by
  have hv : single i (D.a i j) - single j 2 ≠ 0 := fun e => by
    simpa [hij.symm] using DFunLike.congr_fun e j
  have := h.2 _ hv
  simp only [map_sub, LinearMap.sub_apply, form_single, D.dot_comm j i, dot_self] at this
  rw [dot] at this
  have e := D.symmetrizable i j
  have hd : (0 : ℤ) < D.d j := by exact_mod_cast D.d_pos j
  have e' : D.a i j * D.a j i * D.d j = D.a i j * D.a i j * D.d i := by
    linear_combination (-D.a i j) * e
  nlinarith

/-- The lacing number of a datum of finite type is `1`, `2` or `3`. -/
lemma IsFiniteType.lacingNumber_mem (h : D.IsFiniteType) :
    D.lacingNumber ∈ Set.Icc 1 3 := by
  have hbd : ∀ n ∈ insert 1 {n | ∃ i j, i ≠ j ∧ (D.a i j).natAbs = n}, n ≤ 3 := by
    rintro n (rfl | ⟨i, j, hij, rfl⟩)
    · omega
    · have hab := h.a_mul_a_lt_four hij
      have ha := D.a_nonpos hij
      have hb := D.a_nonpos hij.symm
      rcases eq_or_lt_of_le hb with hb | hb
      · have hs := D.symmetrizable i j
        rw [hb, mul_zero, mul_eq_zero] at hs
        have hd : (D.d i : ℤ) ≠ 0 := by exact_mod_cast (D.d_pos i).ne'
        simp [hs.resolve_left hd]
      · have : -D.a i j ≤ D.a i j * D.a j i := by nlinarith
        omega
  exact ⟨le_csSup ⟨3, hbd⟩ (Or.inl rfl), csSup_le ⟨1, Or.inl rfl⟩ hbd⟩

/-- The lacing number of a simple datum is at most three. -/
theorem IsSimple.lacingNumber_le_three (h : D.IsSimple) : D.lacingNumber ≤ 3 :=
  h.1.lacingNumber_mem.2

section Fintype

variable [Fintype I] {φ θ : I →₀ ℤ}

/-- The squared length of the short roots is twice the gcd of the symmetrisers. -/
theorem IsSimple.form_highestShortRoot (h : D.IsSimple) (hφ : D.IsHighestShortRoot φ) :
    D.form φ φ = 2 * D.symmetriserGcd := by
  obtain ⟨θ, hθ⟩ := h.exists_isHighestRoot
  obtain ⟨j, hj⟩ := exists_form_eq_two_mul_d hφ.mem_positiveRoots
  obtain ⟨n, hn, -, en, -⟩ := h.exists_form_eq_mul hθ.1 (hθ.coroot_nonneg h.1)
    hφ.mem_positiveRoots (hφ.coroot_nonneg h.1) (hφ.1.2 θ hθ.1)
  have hdvd : ∀ i, D.d j ∣ D.d i := fun i => by
    have hi := h.form_eq_or_eq hθ hφ (D.single_one_mem_positiveRoots i)
    rw [form_single, dot_self, one_mul, one_mul, en, hj, ← mul_assoc, mul_comm n, mul_assoc] at hi
    rw [← Int.natCast_dvd_natCast]
    rcases hi with e | e <;> rw [mul_left_cancel₀ two_ne_zero e]
    exact dvd_mul_left _ _
  have hgcd : D.symmetriserGcd = D.d j :=
    Nat.dvd_antisymm (D.symmetriserGcd_dvd j) (Finset.dvd_gcd fun i _ => hdvd i)
  rw [hj, hgcd]

/-- The squared length of the long roots is the lacing number times that of the short roots. -/
theorem IsSimple.form_highestRoot (h : D.IsSimple) (hθ : D.IsHighestRoot θ)
    (hφ : D.IsHighestShortRoot φ) : D.form θ θ = D.lacingNumber * D.form φ φ := by
  classical
  obtain ⟨n, hn1, -, en, -⟩ := h.exists_form_eq_mul hθ.1 (hθ.coroot_nonneg h.1)
    hφ.mem_positiveRoots (hφ.coroot_nonneg h.1) (hφ.1.2 θ hθ.1)
  have hd : ∀ i, (D.d i : ℤ) = D.symmetriserGcd ∨ (D.d i : ℤ) = n * D.symmetriserGcd := fun i => by
    have hi := h.form_eq_or_eq hθ hφ (D.single_one_mem_positiveRoots i)
    rw [form_single, dot_self, one_mul, one_mul, en, h.form_highestShortRoot hφ, mul_left_comm]
      at hi
    rcases hi with e | e
    · exact Or.inl (mul_left_cancel₀ two_ne_zero e)
    · exact Or.inr (mul_left_cancel₀ two_ne_zero e)
  have hg : (0 : ℤ) < D.symmetriserGcd := by
    exact_mod_cast (haveI := h.2.1; D.symmetriserGcd_pos)
  suffices hl : IsGreatest (insert 1 {m | ∃ i j, i ≠ j ∧ (D.a i j).natAbs = m}) n.natAbs by
    rw [lacingNumber, hl.csSup_eq, en, Int.natAbs_of_nonneg (by omega)]
  refine ⟨?_, ?_⟩
  · by_cases hn : n = 1
    · exact Or.inl (by rw [hn]; rfl)
    obtain ⟨p, hp⟩ := exists_form_eq_two_mul_d hφ.mem_positiveRoots
    obtain ⟨t, ht⟩ := exists_form_eq_two_mul_d hθ.1
    rw [h.form_highestShortRoot hφ] at hp
    rw [en, h.form_highestShortRoot hφ] at ht
    obtain ⟨i, hi, j, hj, ha⟩ := h.2.2 {i | (D.d i : ℤ) = D.symmetriserGcd}
      ⟨p, (mul_left_cancel₀ two_ne_zero hp).symm⟩ fun e => hn (by
        have : (D.d t : ℤ) = D.symmetriserGcd := (Set.eq_univ_iff_forall.1 e t : _)
        rw [this] at ht
        exact mul_right_cancel₀ (by positivity : (2 * D.symmetriserGcd : ℤ) ≠ 0)
          (ht.trans (one_mul _).symm))
    have hne : i ≠ j := fun e => hj (e ▸ hi)
    have e := D.symmetrizable i j
    rw [show (D.d i : ℤ) = D.symmetriserGcd from hi, (hd j).resolve_left hj, mul_comm n,
      mul_assoc] at e
    have e' : D.a i j = n * D.a j i := mul_left_cancel₀ hg.ne' e
    have := h.1.a_mul_a_lt_four hne
    have h2 : D.a j i = -1 := by
      have h3 := D.a_nonpos hne.symm
      have h4 : D.a j i ≠ 0 := fun h0 => ha (D.a_eq_zero_symm h0)
      by_contra h5
      have h6 : D.a j i ≤ -2 := by omega
      rw [e'] at this
      have h7 : 4 ≤ D.a j i * D.a j i := by nlinarith
      nlinarith
    exact Or.inr ⟨i, j, hne, by rw [e', h2]; simp⟩
  · rintro m (rfl | ⟨i, j, hne, rfl⟩)
    · omega
    have e := D.symmetrizable i j
    have := h.1.a_mul_a_lt_four hne
    have h3 := D.a_nonpos hne
    have h4 := D.a_nonpos hne.symm
    rcases eq_or_ne (D.a i j) 0 with h0 | h0
    · simp [h0]
    rcases hd i with hi | hi <;> rcases hd j with hj | hj <;> rw [hi, hj] at e
    · obtain e' : D.a i j = D.a j i := mul_left_cancel₀ hg.ne' e
      rw [← e'] at this
      have : -1 ≤ D.a i j := by nlinarith
      omega
    · rw [mul_comm n, mul_assoc] at e
      have e' : D.a i j = n * D.a j i := mul_left_cancel₀ hg.ne' e
      have : D.a j i = 0 ∨ D.a j i = -1 ∨ D.a j i ≤ -2 := by omega
      rcases this with h5 | h5 | h5
      · simp [e', h5] at h0
      · rw [e', h5]; simp
      · rw [e'] at this
        nlinarith
    · rw [mul_comm n, mul_assoc] at e
      have e' : n * D.a i j = D.a j i := mul_left_cancel₀ hg.ne' e
      have : -1 ≤ D.a i j := by
        rw [← e'] at this
        nlinarith
      omega
    · obtain e' : D.a i j = D.a j i :=
        mul_left_cancel₀ (mul_pos (by omega : (0 : ℤ) < n) hg).ne' e
      rw [← e'] at this
      have : -1 ≤ D.a i j := by nlinarith
      omega

/-- The highest root is at most the lacing number times the highest short root. -/
theorem IsSimple.highestRoot_le_lacingNumber_smul (h : D.IsSimple) (hθ : D.IsHighestRoot θ)
    (hφ : D.IsHighestShortRoot φ) : θ ≤ (D.lacingNumber : ℤ) • φ := by
  obtain ⟨n, -, -, en, hle⟩ := h.exists_form_eq_mul hθ.1 (hθ.coroot_nonneg h.1)
    hφ.mem_positiveRoots (hφ.coroot_nonneg h.1) (hφ.1.2 θ hθ.1)
  rw [h.form_highestRoot hθ hφ] at en
  rwa [mul_right_cancel₀ (h.1.form_self_pos hφ.mem_positiveRoots).ne' en]

end Fintype

end Canon.CartanDatum
