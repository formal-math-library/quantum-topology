import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.TropicalCoordinates
import Canon.Skein.Cluster.FockGoncharov.MonomialMap
import Canon.Skein.Cluster.FockGoncharov.TropicalCone
import Mathlib.Algebra.Tropical.BigOperators


noncomputable section

local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

namespace AlgebraicGeometry

variable {n : ℕ}

theorem add_ne_zero_of_coeff_nonneg {a b : 𝕃 n} (h : a ≠ 0) (ha : ∀ m, 0 ≤ a.coeff m)
    (hb : ∀ m, 0 ≤ b.coeff m) : a + b ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, a.coeff m ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (AddMonoidAlgebra.coeff_eq_zero.mp (Finsupp.ext hc))
  intro e
  have h0 := congrArg (fun x : 𝕃 n => x.coeff m) e
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h0
  have hpos : 0 < a.coeff m := lt_of_le_of_ne (ha m) (Ne.symm hm)
  have h1 := add_pos_of_pos_of_nonneg hpos (hb m)
  rw [h0] at h1
  exact lt_irrefl _ (h1.trans_eq (by simp))

namespace IsPositiveFraction

variable {K : Type*} [CommRing K] {ρ : 𝕃 n →+* K} {f g : K}

theorem one : IsPositiveFraction ρ 1 := by
  have h1 : ∀ m, 0 ≤ (1 : 𝕃 n).coeff m := fun m => by
    rw [AddMonoidAlgebra.one_def]
    exact latticeTorus.coeff_single_nonneg 0 zero_le_one m
  exact ⟨1, 1, one_ne_zero, one_ne_zero, h1, h1, by simp, by simp⟩

theorem mul (hf : IsPositiveFraction ρ f) (hg : IsPositiveFraction ρ g) :
    IsPositiveFraction ρ (f * g) := by
  obtain ⟨a, b, ha, hb, ha', hb', hu, e⟩ := hf
  obtain ⟨c, d, hc, hd, hc', hd', hv, e'⟩ := hg
  refine ⟨a * c, b * d, mul_ne_zero ha hc, mul_ne_zero hb hd,
    latticeTorus.coeff_mul_nonneg_of_nonneg ha' hc',
    latticeTorus.coeff_mul_nonneg_of_nonneg hb' hd', (map_mul ρ b d).symm ▸ hu.mul hv, ?_⟩
  rw [map_mul, map_mul, ← e, ← e']
  ring

theorem add (hf : IsPositiveFraction ρ f) (hg : IsPositiveFraction ρ g) :
    IsPositiveFraction ρ (f + g) := by
  obtain ⟨a, b, ha, hb, ha', hb', hu, e⟩ := hf
  obtain ⟨c, d, hc, hd, hc', hd', hv, e'⟩ := hg
  have had := latticeTorus.coeff_mul_nonneg_of_nonneg ha' hd'
  have hcb := latticeTorus.coeff_mul_nonneg_of_nonneg hc' hb'
  refine ⟨a * d + c * b, b * d,
    add_ne_zero_of_coeff_nonneg (mul_ne_zero ha hd) had hcb,
    mul_ne_zero hb hd, fun m => ?_, latticeTorus.coeff_mul_nonneg_of_nonneg hb' hd',
    (map_mul ρ b d).symm ▸ hu.mul hv, ?_⟩
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_nonneg (had m) (hcb m)
  · rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']
    ring

theorem of_mul_eq_one (hf : IsPositiveFraction ρ f) (h : f * g = 1) :
    IsPositiveFraction ρ g := by
  obtain ⟨a, b, ha, hb, ha', hb', hu, e⟩ := hf
  refine ⟨b, a, hb, ha, hb', ha', e ▸ (IsUnit.of_mul_eq_one g h).mul hu, ?_⟩
  rw [← e, ← mul_assoc, mul_comm g f, h, one_mul]

end IsPositiveFraction

namespace PositiveAtlas

variable {X : Scheme.{0}} [IrreducibleSpace X] (A : PositiveAtlas X n)

theorem one_mem_positiveSemifield : (1 : X.functionField) ∈ A.positiveSemifield :=
  fun _ => IsPositiveFraction.one

theorem mul_mem_positiveSemifield {f g : X.functionField} (hf : f ∈ A.positiveSemifield)
    (hg : g ∈ A.positiveSemifield) : f * g ∈ A.positiveSemifield :=
  fun β => (hf β).mul (hg β)

theorem add_mem_positiveSemifield {f g : X.functionField} (hf : f ∈ A.positiveSemifield)
    (hg : g ∈ A.positiveSemifield) : f + g ∈ A.positiveSemifield :=
  fun β => (hf β).add (hg β)

theorem coordinates_single_one_mem (α : A.Index) (m : Fin n →₀ ℤ) :
    (A.chart α).coordinates (AddMonoidAlgebra.single m 1) ∈ A.positiveSemifield := by
  let S : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {m | (A.chart α).coordinates (AddMonoidAlgebra.single m 1) ∈
        A.positiveSemifield}
      add_mem' := fun {m₁ m₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        rw [← mul_one (1 : ℚ), ← AddMonoidAlgebra.single_mul_single, map_mul]
        exact A.mul_mem_positiveSemifield h₁ h₂
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        rw [← AddMonoidAlgebra.one_def, map_one]
        exact A.one_mem_positiveSemifield
      neg_mem' := fun {m} h => by
        simp only [Set.mem_ofPred_eq] at h ⊢
        refine fun β => (h β).of_mul_eq_one ?_
        rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
          ← AddMonoidAlgebra.one_def, map_one] }
  have hS : ∀ j, Finsupp.single j (1 : ℤ) ∈ S := fun j β => A.isPositiveFraction_coordinates β α j
  have hm : m ∈ S := by
    induction m using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add f g hf hg => exact S.add_mem hf hg
    | single j k =>
      have e : Finsupp.single j k = k • Finsupp.single j (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact S.zsmul_mem (hS j) k
  exact hm

theorem coordinates_single_zero_mem (α : A.Index) {c : ℚ} (hc : 0 < c) :
    (A.chart α).coordinates (AddMonoidAlgebra.single 0 c) ∈ A.positiveSemifield := by
  intro β
  have h1 : ∀ m, 0 ≤ (1 : 𝕃 n).coeff m := fun m => by
    rw [AddMonoidAlgebra.one_def]
    exact latticeTorus.coeff_single_nonneg 0 zero_le_one m
  have hne : AddMonoidAlgebra.single (0 : Fin n →₀ ℤ) c ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : 𝕃 n => x.coeff 0) h
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
    rw [h0] at hc
    simp at hc
  refine ⟨_, 1, hne, one_ne_zero, latticeTorus.coeff_single_nonneg 0 hc.le, h1,
    by rw [map_one]; exact isUnit_one, ?_⟩
  rw [map_one, mul_one]
  exact congrArg (fun φ : ℚ →+* X.functionField => φ c)
    (Subsingleton.elim ((A.chart α).coordinates.comp AddMonoidAlgebra.singleZeroRingHom)
      ((A.chart β).coordinates.comp AddMonoidAlgebra.singleZeroRingHom))

theorem coordinates_single_mem (α : A.Index) (m : Fin n →₀ ℤ) {c : ℚ} (hc : 0 < c) :
    (A.chart α).coordinates (AddMonoidAlgebra.single m c) ∈ A.positiveSemifield := by
  have e : (A.chart α).coordinates (AddMonoidAlgebra.single m c) =
      (A.chart α).coordinates (AddMonoidAlgebra.single 0 c) *
        (A.chart α).coordinates (AddMonoidAlgebra.single m 1) := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [e]
  exact A.mul_mem_positiveSemifield (A.coordinates_single_zero_mem α hc)
    (A.coordinates_single_one_mem α m)

namespace Point

variable {A} {P : Type*} [Add P] [CommGroup P]

theorem toFun_eq_one (l : A.Point P) (f : A.positiveSemifield)
    (hf : (f : X.functionField) = 1) : l.toFun f = 1 := by
  have h := l.map_mul' f f f (by rw [hf, mul_one])
  exact mul_left_cancel (a := l.toFun f) (by rw [mul_one]; exact h.symm)

theorem eq_on_monomial {l l' : A.Point P} (α : A.Index)
    (h : ∀ j, l.toFun (A.coordinate α j) = l'.toFun (A.coordinate α j)) (m : Fin n →₀ ℤ) :
    l.toFun ⟨_, A.coordinates_single_one_mem α m⟩ =
      l'.toFun ⟨_, A.coordinates_single_one_mem α m⟩ := by
  let S : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {m | l.toFun ⟨_, A.coordinates_single_one_mem α m⟩ =
        l'.toFun ⟨_, A.coordinates_single_one_mem α m⟩}
      add_mem' := fun {m₁ m₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        have e : (A.chart α).coordinates (AddMonoidAlgebra.single (m₁ + m₂) 1) =
            (A.chart α).coordinates (AddMonoidAlgebra.single m₁ 1) *
              (A.chart α).coordinates (AddMonoidAlgebra.single m₂ 1) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
        rw [l.map_mul' ⟨_, A.coordinates_single_one_mem α m₁⟩
            ⟨_, A.coordinates_single_one_mem α m₂⟩
            ⟨_, A.coordinates_single_one_mem α (m₁ + m₂)⟩ e,
          l'.map_mul' ⟨_, A.coordinates_single_one_mem α m₁⟩
            ⟨_, A.coordinates_single_one_mem α m₂⟩
            ⟨_, A.coordinates_single_one_mem α (m₁ + m₂)⟩ e, h₁, h₂]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        have e : (A.chart α).coordinates (AddMonoidAlgebra.single 0 1) = 1 := by
          rw [← AddMonoidAlgebra.one_def, map_one]
        rw [l.toFun_eq_one _ e, l'.toFun_eq_one _ e]
      neg_mem' := fun {m} hm => by
        simp only [Set.mem_ofPred_eq] at hm ⊢
        have e : (1 : X.functionField) =
            (A.chart α).coordinates (AddMonoidAlgebra.single (-m) 1) *
              (A.chart α).coordinates (AddMonoidAlgebra.single m 1) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
            ← AddMonoidAlgebra.one_def, map_one]
        have h1 := l.map_mul' ⟨_, A.coordinates_single_one_mem α (-m)⟩
          ⟨_, A.coordinates_single_one_mem α m⟩ ⟨1, A.one_mem_positiveSemifield⟩ e
        have h1' := l'.map_mul' ⟨_, A.coordinates_single_one_mem α (-m)⟩
          ⟨_, A.coordinates_single_one_mem α m⟩ ⟨1, A.one_mem_positiveSemifield⟩ e
        rw [l.toFun_eq_one _ rfl] at h1
        rw [l'.toFun_eq_one _ rfl] at h1'
        rw [eq_inv_of_mul_eq_one_left h1.symm, eq_inv_of_mul_eq_one_left h1'.symm, hm] }
  have hS : ∀ j, Finsupp.single j (1 : ℤ) ∈ S := fun j => h j
  have hm : m ∈ S := by
    induction m using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add f g hf hg => exact S.add_mem hf hg
    | single j k =>
      have e : Finsupp.single j k = k • Finsupp.single j (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact S.zsmul_mem (hS j) k
  exact hm

theorem toFun_monomial (l : A.Point P) (α : A.Index) (m : Fin n →₀ ℤ) :
    l.toFun ⟨_, A.coordinates_single_one_mem α m⟩ =
      ∏ j, l.toFun (A.coordinate α j) ^ m j := by
  let S : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {m | l.toFun ⟨_, A.coordinates_single_one_mem α m⟩ =
        ∏ j, l.toFun (A.coordinate α j) ^ m j}
      add_mem' := fun {m₁ m₂} h₁ h₂ => by
        simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
        have e : (A.chart α).coordinates (AddMonoidAlgebra.single (m₁ + m₂) 1) =
            (A.chart α).coordinates (AddMonoidAlgebra.single m₁ 1) *
              (A.chart α).coordinates (AddMonoidAlgebra.single m₂ 1) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
        rw [l.map_mul' ⟨_, A.coordinates_single_one_mem α m₁⟩
            ⟨_, A.coordinates_single_one_mem α m₂⟩
            ⟨_, A.coordinates_single_one_mem α (m₁ + m₂)⟩ e, h₁, h₂,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finsupp.add_apply, zpow_add]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        have e : (A.chart α).coordinates (AddMonoidAlgebra.single 0 1) = 1 := by
          rw [← AddMonoidAlgebra.one_def, map_one]
        rw [l.toFun_eq_one _ e]
        simp
      neg_mem' := fun {m} hm => by
        simp only [Set.mem_ofPred_eq] at hm ⊢
        have e : (1 : X.functionField) =
            (A.chart α).coordinates (AddMonoidAlgebra.single (-m) 1) *
              (A.chart α).coordinates (AddMonoidAlgebra.single m 1) := by
          rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
            ← AddMonoidAlgebra.one_def, map_one]
        have h1 := l.map_mul' ⟨_, A.coordinates_single_one_mem α (-m)⟩
          ⟨_, A.coordinates_single_one_mem α m⟩ ⟨1, A.one_mem_positiveSemifield⟩ e
        rw [l.toFun_eq_one _ rfl] at h1
        rw [eq_inv_of_mul_eq_one_left h1.symm, hm, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Finsupp.neg_apply, zpow_neg] }
  have hS : ∀ j, Finsupp.single j (1 : ℤ) ∈ S := fun j => by
    show l.toFun (A.coordinate α j) =
      ∏ i, l.toFun (A.coordinate α i) ^ (Finsupp.single j (1 : ℤ)) i
    rw [Finset.prod_eq_single j
      (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp
  have hm : m ∈ S := by
    induction m using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add f g hf hg => exact S.add_mem hf hg
    | single j k =>
      have e : Finsupp.single j k = k • Finsupp.single j (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact S.zsmul_mem (hS j) k
  exact hm

theorem eq_on_const (l l' : A.Point P) (α : A.Index) {c : ℚ} (hc : 0 < c) :
    l.toFun ⟨_, A.coordinates_single_zero_mem α hc⟩ =
      l'.toFun ⟨_, A.coordinates_single_zero_mem α hc⟩ := by
  have h1 : (0 : ℚ) < ((1 : ℕ) : ℚ) := by norm_num
  have hone : l.toFun ⟨_, A.coordinates_single_zero_mem α h1⟩ =
      l'.toFun ⟨_, A.coordinates_single_zero_mem α h1⟩ := by
    have e : (A.chart α).coordinates (AddMonoidAlgebra.single 0 ((1 : ℕ) : ℚ)) = 1 := by
      rw [Nat.cast_one, ← AddMonoidAlgebra.one_def, map_one]
    rw [l.toFun_eq_one _ e, l'.toFun_eq_one _ e]
  have hnat : ∀ k : ℕ, 1 ≤ k → ∀ hk : (0 : ℚ) < k,
      l.toFun ⟨_, A.coordinates_single_zero_mem α hk⟩ =
        l'.toFun ⟨_, A.coordinates_single_zero_mem α hk⟩ := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base => exact fun _ => hone
    | succ k hk1 ih =>
      intro hk
      have hk' : (0 : ℚ) < k := by exact_mod_cast hk1
      have e : (A.chart α).coordinates (AddMonoidAlgebra.single 0 ((k + 1 : ℕ) : ℚ)) =
          (A.chart α).coordinates (AddMonoidAlgebra.single 0 (k : ℚ)) +
            (A.chart α).coordinates (AddMonoidAlgebra.single 0 ((1 : ℕ) : ℚ)) := by
        rw [← map_add, ← AddMonoidAlgebra.single_add, Nat.cast_add]
      rw [l.map_add' ⟨_, A.coordinates_single_zero_mem α hk'⟩
          ⟨_, A.coordinates_single_zero_mem α h1⟩ ⟨_, A.coordinates_single_zero_mem α hk⟩ e,
        l'.map_add' ⟨_, A.coordinates_single_zero_mem α hk'⟩
          ⟨_, A.coordinates_single_zero_mem α h1⟩ ⟨_, A.coordinates_single_zero_mem α hk⟩ e,
        ih hk', hone]
  have hnum : 0 < c.num := Rat.num_pos.mpr hc
  have hp : ((c.num.toNat : ℕ) : ℚ) = c * c.den := by
    rw [Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
  have hp1 : 1 ≤ c.num.toNat := by omega
  have hq1 : 1 ≤ c.den := Nat.one_le_iff_ne_zero.mpr c.den_nz
  have hp0 : (0 : ℚ) < (c.num.toNat : ℕ) := by exact_mod_cast hp1
  have hq0 : (0 : ℚ) < (c.den : ℕ) := by exact_mod_cast hq1
  have e : (A.chart α).coordinates (AddMonoidAlgebra.single 0 ((c.num.toNat : ℕ) : ℚ)) =
      (A.chart α).coordinates (AddMonoidAlgebra.single 0 c) *
        (A.chart α).coordinates (AddMonoidAlgebra.single 0 ((c.den : ℕ) : ℚ)) := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_zero, hp]
  have hl := l.map_mul' ⟨_, A.coordinates_single_zero_mem α hc⟩
    ⟨_, A.coordinates_single_zero_mem α hq0⟩ ⟨_, A.coordinates_single_zero_mem α hp0⟩ e
  have hl' := l'.map_mul' ⟨_, A.coordinates_single_zero_mem α hc⟩
    ⟨_, A.coordinates_single_zero_mem α hq0⟩ ⟨_, A.coordinates_single_zero_mem α hp0⟩ e
  rw [eq_mul_inv_of_mul_eq hl.symm, eq_mul_inv_of_mul_eq hl'.symm, hnat _ hp1 hp0,
    hnat _ hq1 hq0]

theorem eq_on_single {l l' : A.Point P} (α : A.Index)
    (h : ∀ j, l.toFun (A.coordinate α j) = l'.toFun (A.coordinate α j)) (m : Fin n →₀ ℤ)
    {c : ℚ} (hc : 0 < c) :
    l.toFun ⟨_, A.coordinates_single_mem α m hc⟩ =
      l'.toFun ⟨_, A.coordinates_single_mem α m hc⟩ := by
  have e : (A.chart α).coordinates (AddMonoidAlgebra.single m c) =
      (A.chart α).coordinates (AddMonoidAlgebra.single 0 c) *
        (A.chart α).coordinates (AddMonoidAlgebra.single m 1) := by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [l.map_mul' ⟨_, A.coordinates_single_zero_mem α hc⟩
      ⟨_, A.coordinates_single_one_mem α m⟩ ⟨_, A.coordinates_single_mem α m hc⟩ e,
    l'.map_mul' ⟨_, A.coordinates_single_zero_mem α hc⟩
      ⟨_, A.coordinates_single_one_mem α m⟩ ⟨_, A.coordinates_single_mem α m hc⟩ e,
    eq_on_const l l' α hc, eq_on_monomial α h m]

theorem exists_eq_on_sum {l l' : A.Point P} (α : A.Index)
    (h : ∀ j, l.toFun (A.coordinate α j) = l'.toFun (A.coordinate α j))
    (s : Finset (Fin n →₀ ℤ)) (hs : s.Nonempty) (c : (Fin n →₀ ℤ) → ℚ)
    (hc : ∀ m ∈ s, 0 < c m) :
    ∃ hx : (A.chart α).coordinates (∑ m ∈ s, AddMonoidAlgebra.single m (c m)) ∈
        A.positiveSemifield,
      l.toFun ⟨_, hx⟩ = l'.toFun ⟨_, hx⟩ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton m =>
    rw [Finset.sum_singleton]
    exact ⟨_, eq_on_single α h m (hc m (Finset.mem_singleton_self m))⟩
  | cons m s hm hs ih =>
    obtain ⟨hx, hxe⟩ := ih fun m' h' => hc m' (Finset.mem_cons_of_mem h')
    have hm' := hc m (Finset.mem_cons_self m s)
    rw [Finset.sum_cons, map_add]
    have hy := A.add_mem_positiveSemifield (A.coordinates_single_mem α m hm') hx
    refine ⟨hy, ?_⟩
    rw [l.map_add' ⟨_, A.coordinates_single_mem α m hm'⟩ ⟨_, hx⟩ ⟨_, hy⟩ rfl,
      l'.map_add' ⟨_, A.coordinates_single_mem α m hm'⟩ ⟨_, hx⟩ ⟨_, hy⟩ rfl,
      eq_on_single α h m hm', hxe]

theorem ext_of_coordinate {l l' : A.Point P} (α : A.Index)
    (h : ∀ j, l.toFun (A.coordinate α j) = l'.toFun (A.coordinate α j)) : l = l' := by
  have hpoly : ∀ a : 𝕃 n, a ≠ 0 → (∀ m, 0 ≤ a.coeff m) →
      ∃ hx : (A.chart α).coordinates a ∈ A.positiveSemifield,
        l.toFun ⟨_, hx⟩ = l'.toFun ⟨_, hx⟩ := by
    intro a ha ha'
    have hs : a.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h0 => ha (AddMonoidAlgebra.coeff_eq_zero.mp h0))
    have key := exists_eq_on_sum α h a.coeff.support hs a.coeff
      (fun m hm => lt_of_le_of_ne (ha' m) (Ne.symm (Finsupp.mem_support_iff.mp hm)))
    have e : ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) = a :=
      AddMonoidAlgebra.sum_coeff_single a
    rw [e] at key
    exact key
  have hfun : l.toFun = l'.toFun := by
    funext f
    obtain ⟨a, b, ha, hb, ha', hb', -, e⟩ := f.2 α
    obtain ⟨hxa, hea⟩ := hpoly a ha ha'
    obtain ⟨hxb, heb⟩ := hpoly b hb hb'
    have e' : ((⟨_, hxa⟩ : A.positiveSemifield) : X.functionField) =
        f * ((⟨_, hxb⟩ : A.positiveSemifield) : X.functionField) := e.symm
    have h1 := l.map_mul' f ⟨_, hxb⟩ ⟨_, hxa⟩ e'
    have h2 := l'.map_mul' f ⟨_, hxb⟩ ⟨_, hxa⟩ e'
    rw [eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm, hea, heb]
  cases l
  cases l'
  cases hfun
  rfl

theorem coordinate_values_injective (α : A.Index) :
    Function.Injective (fun (l : A.Point P) (j : Fin n) => l.toFun (A.coordinate α j)) :=
  fun _ _ e => ext_of_coordinate α fun j => congrFun e j

end Point

theorem tropicalCoordinates_injective {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (α : A.Index) :
    Function.Injective (A.tropicalCoordinates (R := R) α) :=
  fun _ _ e => Point.ext_of_coordinate α fun j =>
    Tropical.untrop_injective (OrderDual.ofDual.injective (congrFun e j))

theorem tropicalValue_monomial {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] (l : A.laminationSpace R) (α : A.Index) (m : Fin n →₀ ℤ) :
    OrderDual.ofDual (Tropical.untrop (l.toFun ⟨_, A.coordinates_single_one_mem α m⟩)) =
      ∑ j, m j • A.tropicalCoordinates α l j := by
  rw [Point.toFun_monomial, untrop_prod]
  simp only [Tropical.untrop_zpow]
  rfl

end PositiveAtlas


section MaxPlus

variable {R : Type*} [AddCommGroup R] [LinearOrder R]

def tropEval (x : Fin n → R) (a : 𝕃 n) : WithBot R :=
  a.coeff.support.sup fun m => ((∑ j, m j • x j : R) : WithBot R)

omit [LinearOrder R] in
theorem tropEval_linear_add (x : Fin n → R) (m₁ m₂ : Fin n →₀ ℤ) :
    (∑ j, (m₁ + m₂) j • x j) = (∑ j, m₁ j • x j) + ∑ j, m₂ j • x j := by
  simp only [Finsupp.add_apply, add_smul, Finset.sum_add_distrib]

theorem support_add_of_coeff_nonneg {a b : 𝕃 n} (ha : ∀ m, 0 ≤ a.coeff m)
    (hb : ∀ m, 0 ≤ b.coeff m) :
    (a + b).coeff.support = a.coeff.support ∪ b.coeff.support := by
  classical
  ext m
  simp only [Finsupp.mem_support_iff, Finset.mem_union, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, ne_eq]
  rw [add_eq_zero_iff_of_nonneg (ha m) (hb m)]
  tauto

theorem exists_add_eq_of_mem_support_mul {a b : 𝕃 n} {m : Fin n →₀ ℤ}
    (hm : m ∈ (a * b).coeff.support) :
    ∃ p ∈ a.coeff.support, ∃ q ∈ b.coeff.support, p + q = m := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hm
  simp only [Finsupp.sum] at hm
  obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨q, hq, hq'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp'
  refine ⟨p, hp, q, hq, ?_⟩
  by_contra h
  exact hq' (if_neg h)

theorem tropEval_add (x : Fin n → R) {a b : 𝕃 n} (ha : ∀ m, 0 ≤ a.coeff m)
    (hb : ∀ m, 0 ≤ b.coeff m) : tropEval x (a + b) = tropEval x a ⊔ tropEval x b := by
  classical
  rw [tropEval, support_add_of_coeff_nonneg ha hb, Finset.sup_union]
  rfl

theorem tropEval_single (x : Fin n → R) (m : Fin n →₀ ℤ) {c : ℚ} (hc : c ≠ 0) :
    tropEval x (AddMonoidAlgebra.single m c) = ((∑ j, m j • x j : R) : WithBot R) := by
  classical
  rw [tropEval, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ hc,
    Finset.sup_singleton]

theorem tropEval_mul [IsOrderedAddMonoid R] (x : Fin n → R) {a b : 𝕃 n}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    tropEval x (a * b) = tropEval x a + tropEval x b := by
  classical
  let L : (Fin n →₀ ℤ) → WithBot R := fun m => ((∑ j, m j • x j : R) : WithBot R)
  apply le_antisymm
  · refine Finset.sup_le fun m hm => ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := exists_add_eq_of_mem_support_mul hm
    rw [tropEval_linear_add, WithBot.coe_add]
    exact add_le_add (Finset.le_sup (f := L) hp) (Finset.le_sup (f := L) hq)
  · have hsa : a.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h0 => ha0 (AddMonoidAlgebra.coeff_eq_zero.mp h0))
    have hsb : b.coeff.support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr (fun h0 => hb0 (AddMonoidAlgebra.coeff_eq_zero.mp h0))
    obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image a.coeff.support
      (fun m => ∑ j, m j • x j) hsa
    obtain ⟨q, hq, hqmax⟩ := Finset.exists_max_image b.coeff.support
      (fun m => ∑ j, m j • x j) hsb
    have hA : tropEval x a = L p :=
      le_antisymm (Finset.sup_le fun m hm => WithBot.coe_le_coe.mpr (hpmax m hm))
        (Finset.le_sup (f := L) hp)
    have hB : tropEval x b = L q :=
      le_antisymm (Finset.sup_le fun m hm => WithBot.coe_le_coe.mpr (hqmax m hm))
        (Finset.le_sup (f := L) hq)
    have hpos : 0 < a.coeff p * b.coeff q :=
      mul_pos (lt_of_le_of_ne (ha p) (Ne.symm (Finsupp.mem_support_iff.mp hp)))
        (lt_of_le_of_ne (hb q) (Ne.symm (Finsupp.mem_support_iff.mp hq)))
    have hle : a.coeff p * b.coeff q ≤ (a * b).coeff (p + q) := by
      rw [AddMonoidAlgebra.coeff_mul]
      simp only [Finsupp.sum]
      calc a.coeff p * b.coeff q
          = (if p + q = p + q then a.coeff p * b.coeff q else 0) := by rw [if_pos rfl]
        _ ≤ ∑ m₂ ∈ b.coeff.support,
              (if p + m₂ = p + q then a.coeff p * b.coeff m₂ else 0) :=
          Finset.single_le_sum
            (f := fun m₂ => if p + m₂ = p + q then a.coeff p * b.coeff m₂ else 0)
            (fun i _ => by
              split_ifs
              · exact mul_nonneg (ha p) (hb i)
              · exact le_rfl) hq
        _ ≤ ∑ m₁ ∈ a.coeff.support, ∑ m₂ ∈ b.coeff.support,
              (if m₁ + m₂ = p + q then a.coeff m₁ * b.coeff m₂ else 0) :=
          Finset.single_le_sum
            (f := fun m₁ => ∑ m₂ ∈ b.coeff.support,
              (if m₁ + m₂ = p + q then a.coeff m₁ * b.coeff m₂ else 0))
            (fun i _ => Finset.sum_nonneg fun k _ => by
              split_ifs
              · exact mul_nonneg (ha i) (hb k)
              · exact le_rfl) hp
    have hpq : p + q ∈ (a * b).coeff.support :=
      Finsupp.mem_support_iff.mpr (ne_of_gt (lt_of_lt_of_le hpos hle))
    rw [hA, hB]
    change ((∑ j, p j • x j : R) : WithBot R) + ((∑ j, q j • x j : R) : WithBot R) ≤ _
    rw [← WithBot.coe_add, ← tropEval_linear_add]
    exact Finset.le_sup (f := L) hpq

def tropValue (x : Fin n → R) (a : 𝕃 n) : R := WithBot.unbotD 0 (tropEval x a)

theorem tropEval_eq_coe (x : Fin n → R) {a : 𝕃 n} (ha0 : a ≠ 0) :
    tropEval x a = ((tropValue x a : R) : WithBot R) := by
  classical
  have hsa : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun h0 => ha0 (AddMonoidAlgebra.coeff_eq_zero.mp h0))
  obtain ⟨m, hm⟩ := hsa
  have hle : ((∑ j, m j • x j : R) : WithBot R) ≤ tropEval x a :=
    Finset.le_sup (f := fun m => ((∑ j, m j • x j : R) : WithBot R)) hm
  have hne : tropEval x a ≠ ⊥ := by
    intro h
    rw [h] at hle
    exact absurd hle (not_le.mpr (WithBot.bot_lt_coe _))
  obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hne
  simp only [tropValue, ← hr, WithBot.unbotD_coe]

theorem tropValue_mul [IsOrderedAddMonoid R] (x : Fin n → R) {a b : 𝕃 n}
    (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    tropValue x (a * b) = tropValue x a + tropValue x b := by
  have h := tropEval_mul x ha hb ha0 hb0
  rw [tropEval_eq_coe x (mul_ne_zero ha0 hb0), tropEval_eq_coe x ha0, tropEval_eq_coe x hb0,
    ← WithBot.coe_add] at h
  exact WithBot.coe_injective h

theorem tropValue_add (x : Fin n → R) {a b : 𝕃 n} (ha : ∀ m, 0 ≤ a.coeff m)
    (hb : ∀ m, 0 ≤ b.coeff m) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    tropValue x (a + b) = max (tropValue x a) (tropValue x b) := by
  have h := tropEval_add x ha hb
  rw [tropEval_eq_coe x (add_ne_zero_of_coeff_nonneg ha0 ha hb), tropEval_eq_coe x ha0,
    tropEval_eq_coe x hb0, ← WithBot.coe_max] at h
  exact WithBot.coe_injective h

theorem tropEval_map_natCast [IsOrderedAddMonoid R] (F : AddMonoidAlgebra ℕ (Fin n →₀ ℤ))
    (x : Fin n → R) :
    tropEval x (AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) (Nat.castRingHom ℚ) F) =
      F.tropicalization x := by
  classical
  have hsupp : (AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) (Nat.castRingHom ℚ) F).coeff.support =
      F.coeff.support := by
    ext m
    simp [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom]
  rw [tropEval, hsupp, AddMonoidAlgebra.tropicalization]
  congr 1
  funext v
  rw [Finsupp.sum_fintype _ _ (fun i => zero_smul ℤ (x i))]

end MaxPlus

open CategoryTheory in
theorem Scheme.PartialIso.coordinates_injective {Y : Scheme.{0}} [IrreducibleSpace Y]
    (ψ : (standardTorus n).PartialIso Y) : Function.Injective ψ.coordinates := by
  set φ := ψ.symm.toRationalMap.fromFunctionField with hφ
  have key : ∀ {R S : CommRingCat} (f : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
    intro R S f
    simp
  have hρ : ψ.coordinates = (Spec.preimage φ).hom := by
    rw [Scheme.PartialIso.coordinates, ← hφ]
    conv_lhs => rw [← Spec.map_preimage φ]
    rw [key]
  set V := ψ.target with hV
  have hη : genericPoint Y ∈ V :=
    (genericPoint_specializes _).mem_open V.2 ψ.dense_target.nonempty.choose_spec
  have : IrreducibleSpace V :=
    Subtype.irreducibleSpace ⟨⟨_, hη⟩,
      (IrreducibleSpace.isIrreducible_univ Y).isPreirreducible.open_subset V.2
        (Set.subset_univ _)⟩
  set s := V.fromSpecStalkOfMem (genericPoint Y) hη
  let cp : ↥(Spec (Y.presheaf.stalk (genericPoint Y))) := IsLocalRing.closedPoint _
  have hs : V.ι (s cp) = genericPoint Y :=
    (congrArg (fun f => f cp) (Scheme.Opens.fromSpecStalkOfMem_ι V (genericPoint Y) hη)).trans
      Scheme.fromSpecStalk_closedPoint
  have hVg : V.ι (genericPoint V) = genericPoint Y := genericPoint_eq_of_isOpenImmersion V.ι
  have hs' : s cp = genericPoint V :=
    V.ι.isOpenEmbedding.injective (hs.trans hVg.symm)
  have hgen : φ cp = genericPoint (standardTorus n) := by
    change (ψ.iso.inv ≫ ψ.source.ι) (s cp) = _
    rw [hs']
    exact genericPoint_eq_of_isOpenImmersion (ψ.iso.inv ≫ ψ.source.ι)
  rw [hρ, injective_iff_map_eq_zero]
  intro a ha
  have h1 : (Spec.map (Spec.preimage φ)) cp = genericPoint (standardTorus n) := by
    rw [Spec.map_preimage]
    exact hgen
  rw [genericPoint_eq_bot_of_affine] at h1
  have hmem : (Spec.preimage φ).hom a ∈
      PrimeSpectrum.asIdeal (IsLocalRing.closedPoint (Y.presheaf.stalk (genericPoint Y))) := by
    rw [ha]
    exact zero_mem _
  have hmem' : a ∈ PrimeSpectrum.asIdeal ((Spec.map (Spec.preimage φ)) cp) := hmem
  rw [h1] at hmem'
  exact hmem'


namespace PositiveAtlas

variable {X : Scheme.{0}} [IrreducibleSpace X] (A : PositiveAtlas X n)
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

theorem tropValue_sub_eq (α : A.Index)
    (x : Fin n → R) {f : X.functionField} {a b a' b' : 𝕃 n}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m)
    (ha0' : a' ≠ 0) (hb0' : b' ≠ 0) (ha' : ∀ m, 0 ≤ a'.coeff m) (hb' : ∀ m, 0 ≤ b'.coeff m)
    (e : f * (A.chart α).coordinates b = (A.chart α).coordinates a)
    (e' : f * (A.chart α).coordinates b' = (A.chart α).coordinates a') :
    tropValue x a - tropValue x b = tropValue x a' - tropValue x b' := by
  have key : a * b' = a' * b := (A.chart α).coordinates_injective
    (by rw [map_mul, map_mul, ← e, ← e']; ring)
  have h := congrArg (tropValue x) key
  rw [tropValue_mul x ha hb' ha0 hb0', tropValue_mul x ha' hb ha0' hb0] at h
  rw [sub_eq_sub_iff_add_eq_add]
  exact h

theorem pointValue_eq (α : A.Index)
    (x : Fin n → R) (f : A.positiveSemifield) {a b : 𝕃 n}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ∀ m, 0 ≤ a.coeff m) (hb : ∀ m, 0 ≤ b.coeff m)
    (e : (f : X.functionField) * (A.chart α).coordinates b = (A.chart α).coordinates a) :
    tropValue x (f.2 α).choose - tropValue x (f.2 α).choose_spec.choose =
      tropValue x a - tropValue x b := by
  obtain ⟨ha0', hb0', ha', hb', -, e'⟩ := (f.2 α).choose_spec.choose_spec
  exact A.tropValue_sub_eq α x ha0' hb0' ha' hb' ha0 hb0 ha hb e' e

def pointOfCoordinates (α : A.Index) (x : Fin n → R) : A.laminationSpace R where
  toFun f := Tropical.trop (OrderDual.toDual
    (tropValue x (f.2 α).choose - tropValue x (f.2 α).choose_spec.choose))
  map_add' f g h e := by
    obtain ⟨ha0, hb0, ha, hb, -, ef⟩ := (f.2 α).choose_spec.choose_spec
    obtain ⟨hc0, hd0, hc, hd, -, eg⟩ := (g.2 α).choose_spec.choose_spec
    set a := (f.2 α).choose
    set b := (f.2 α).choose_spec.choose
    set c := (g.2 α).choose
    set d := (g.2 α).choose_spec.choose
    have had := latticeTorus.coeff_mul_nonneg_of_nonneg ha hd
    have hcb := latticeTorus.coeff_mul_nonneg_of_nonneg hc hb
    have eh : (h : X.functionField) * (A.chart α).coordinates (b * d) =
        (A.chart α).coordinates (a * d + c * b) := by
      rw [e, map_mul, map_add, map_mul, map_mul, ← ef, ← eg]
      ring
    have hv := A.pointValue_eq α x h
      (add_ne_zero_of_coeff_nonneg (mul_ne_zero ha0 hd0) had hcb) (mul_ne_zero hb0 hd0)
      (fun m => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        exact add_nonneg (had m) (hcb m))
      (latticeTorus.coeff_mul_nonneg_of_nonneg hb hd) eh
    apply Tropical.untrop_injective
    rw [Tropical.untrop_add, Tropical.untrop_trop, Tropical.untrop_trop, Tropical.untrop_trop,
      ← toDual_max]
    congr 1
    rw [hv, tropValue_add x had hcb (mul_ne_zero ha0 hd0) (mul_ne_zero hc0 hb0),
      tropValue_mul x ha hd ha0 hd0, tropValue_mul x hc hb hc0 hb0,
      tropValue_mul x hb hd hb0 hd0, ← max_sub_sub_right]
    congr 1 <;> abel
  map_mul' f g h e := by
    obtain ⟨ha0, hb0, ha, hb, -, ef⟩ := (f.2 α).choose_spec.choose_spec
    obtain ⟨hc0, hd0, hc, hd, -, eg⟩ := (g.2 α).choose_spec.choose_spec
    set a := (f.2 α).choose
    set b := (f.2 α).choose_spec.choose
    set c := (g.2 α).choose
    set d := (g.2 α).choose_spec.choose
    have eh : (h : X.functionField) * (A.chart α).coordinates (b * d) =
        (A.chart α).coordinates (a * c) := by
      rw [e, map_mul, map_mul, ← ef, ← eg]
      ring
    have hv := A.pointValue_eq α x h (mul_ne_zero ha0 hc0) (mul_ne_zero hb0 hd0)
      (latticeTorus.coeff_mul_nonneg_of_nonneg ha hc)
      (latticeTorus.coeff_mul_nonneg_of_nonneg hb hd) eh
    apply Tropical.untrop_injective
    rw [Tropical.untrop_mul, Tropical.untrop_trop, Tropical.untrop_trop, Tropical.untrop_trop,
      ← toDual_add]
    congr 1
    rw [hv, tropValue_mul x ha hc ha0 hc0, tropValue_mul x hb hd hb0 hd0]
    abel

theorem tropicalCoordinates_pointOfCoordinates (α : A.Index) (x : Fin n → R) :
    A.tropicalCoordinates α (A.pointOfCoordinates α x) = x := by
  funext j
  have h1 : ∀ m, 0 ≤ (1 : 𝕃 n).coeff m := fun m => by
    rw [AddMonoidAlgebra.one_def]
    exact latticeTorus.coeff_single_nonneg 0 zero_le_one m
  have hne : AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : 𝕃 n => p.coeff (Finsupp.single j 1)) h0
    simp at this
  have e : ((A.coordinate α j : A.positiveSemifield) : X.functionField) *
      (A.chart α).coordinates 1 =
        (A.chart α).coordinates (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) 1) := by
    rw [map_one, mul_one]
    rfl
  have hv := A.pointValue_eq α x (A.coordinate α j) hne one_ne_zero
    (latticeTorus.coeff_single_nonneg _ zero_le_one) h1 e
  change OrderDual.ofDual (Tropical.untrop (Tropical.trop (OrderDual.toDual _))) = x j
  rw [Tropical.untrop_trop, OrderDual.ofDual_toDual, hv, AddMonoidAlgebra.one_def, tropValue,
    tropValue, tropEval_single x _ one_ne_zero, tropEval_single x _ one_ne_zero,
    WithBot.unbotD_coe, WithBot.unbotD_coe]
  simp [Finsupp.single_apply]

theorem tropicalCoordinates_surjective (α : A.Index) :
    Function.Surjective (A.tropicalCoordinates (R := R) α) :=
  fun x => ⟨A.pointOfCoordinates α x, A.tropicalCoordinates_pointOfCoordinates α x⟩

theorem tropicalCoordinates_bijective (α : A.Index) :
    Function.Bijective (A.tropicalCoordinates (R := R) α) :=
  ⟨A.tropicalCoordinates_injective α, A.tropicalCoordinates_surjective α⟩

theorem isConvex_iff_isSubadditive {M : Type*} [Add M] [LE M]
    (F : A.laminationSpace R → M) :
    A.IsConvex F ↔ ∀ α, Function.IsSubadditive
      (F ∘ (Equiv.ofBijective _ (A.tropicalCoordinates_bijective α)).symm) :=
  A.isConvex_iff_of_bijective F fun α => A.tropicalCoordinates_bijective α

end PositiveAtlas

end AlgebraicGeometry
