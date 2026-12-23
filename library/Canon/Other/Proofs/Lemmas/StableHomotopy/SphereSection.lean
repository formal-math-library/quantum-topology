import Canon.Other.Proofs.Lemmas.StableHomotopy.StageDatum
import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A continuous section over a hemisphere

The elements of sign one over a set of coordinates map onto its unit vectors by the row at a
coordinate `c`. Successive rotations of the planes of `c` and one other coordinate give a
continuous section over the open hemisphere around `c`, and those fixing `c` come from the other
coordinates.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open Matrix Topology Set

theorem planeTurn_apply {l : ℕ} (i j r c : Fin l) (θ : ℝ) :
    planeTurn i j θ r c = (if r = c then 1 else 0) +
      (Real.cos θ - 1) *
        ((if r = i then 1 else 0) * (if c = i then 1 else 0) +
          (if r = j then 1 else 0) * (if c = j then 1 else 0)) +
      Real.sin θ *
        ((if r = j then 1 else 0) * (if c = i then 1 else 0) -
          (if r = i then 1 else 0) * (if c = j then 1 else 0)) := by
  simp [planeTurn, planeGenerator, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
  split_ifs <;> ring

namespace StableSymmetryType

variable (P : StableSymmetryType)

theorem supportedOn_planeTurn {l : ℕ} {S : Set ℕ} {i j : Fin l} (hi : (i : ℕ) ∈ S)
    (hj : (j : ℕ) ∈ S) (θ : ℝ) : SupportedOn S (planeTurn i j θ) := by
  intro r c h
  rcases h with h | h
  · have h1 : r ≠ i := fun e => h (e ▸ hi)
    have h2 : r ≠ j := fun e => h (e ▸ hj)
    simp [planeTurn_apply, h1, h2]
  · have h1 : c ≠ i := fun e => h (e ▸ hi)
    have h2 : c ≠ j := fun e => h (e ▸ hj)
    simp [planeTurn_apply, h1, h2]

/-- A continuous choice, for one coordinate, of elements of sign one over the rotations in its
plane with the normal. -/
theorem exists_turn {T : Finset ℕ} {a : ℕ} (hT : Disjoint T (auxiliary a)) {c j : T} (hj : j ≠ c) :
    ∃ R : C(ℝ, P.extended T a), (∀ θ, P.sign _ a (R θ) = 1) ∧
      ∀ θ r k, (P.extendedRho _ a hT (R θ)).1 r k =
        (if r = k then 1 else 0) +
        (Real.cos θ - 1) *
          ((if r = c then 1 else 0) * (if k = c then 1 else 0) +
            (if r = j then 1 else 0) * (if k = j then 1 else 0)) +
        Real.sin θ *
          ((if r = j then 1 else 0) * (if k = c then 1 else 0) -
            (if r = c then 1 else 0) * (if k = j then 1 else 0)) := by
  let l := bound T
  obtain ⟨N, φ, hφ, hφi⟩ := (P.isCompactLie l).exists_faithful
  obtain ⟨F, hF, hρ, -, -⟩ := exists_planeLifts hφ (P.continuous_ρ l) hφi
    (P.specialOrthogonal_le_range l)
  let fin : T → Fin l := fun x => ⟨x, lt_bound x.2⟩
  have hne : fin (c) ≠ fin j := fun e => hj (Subtype.ext (Fin.mk.inj e)).symm
  have hfin : ∀ x y : T, fin x = fin y ↔ x = y :=
    fun x y => ⟨fun e => Subtype.ext (Fin.mk.inj e), fun e => e ▸ rfl⟩
  let g : ℝ → P.pullback T := fun θ => ⟨F (fin (c)) (fin j) θ, by
    show SupportedOn _ (P.ρ l _).1
    rw [hρ _ _ _ hne]
    exact supportedOn_planeTurn c.2 j.2 θ⟩
  refine ⟨⟨fun θ => P.toExtended _ a hT (g θ),
    (P.continuous_toExtended _ _ _).comp ((hF _ _).subtype_mk _)⟩, fun θ => rfl, fun θ r k => ?_⟩
  change (P.extendedRho _ a hT
    (P.toExtended _ a hT (g θ))).1 r k = _
  rw [P.coe_extendedRho_toExtended]
  change (P.ρ l (F (fin (c)) (fin j) θ)).1 (fin r) (fin k) = _
  rw [hρ _ _ _ hne, planeTurn_apply]
  simp only [hfin]

/-- A section of the normal row over the unit vectors with positive normal coordinate that are
supported on `J` and the normal. -/
theorem exists_section_of_subset {T : Finset ℕ} {a : ℕ} (hT : Disjoint T (auxiliary a)) (c : T)
    (J : Finset T) (hJ : c ∉ J) :
    ∃ s : (T → ℝ) → P.extended T a,
      let U : Set (T → ℝ) := {u | ∑ i, u i ^ 2 = 1 ∧ 0 < u (c) ∧
        ∀ i ∉ J, i ≠ c → u i = 0}
      ContinuousOn s U ∧ ∀ u ∈ U, P.sign _ a (s u) = 1 ∧
        (∀ y, (P.extendedRho _ a hT (s u)).1 (c) y = u y) ∧
        ∀ i ∉ J, i ≠ c → ∀ y,
          (P.extendedRho _ a hT (s u)).1 i y = if i = y then 1 else 0 := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, continuousOn_const, fun u hu => ?_⟩
    obtain ⟨hs, hp, h0⟩ := hu
    refine ⟨map_one _, fun y => ?_, fun i _ _ y => by simp [Matrix.one_apply]⟩
    have h1 : u (c) = 1 := by
      rw [Finset.sum_eq_single_of_mem (c) (Finset.mem_univ _)
        fun i _ hi => by simp [h0 i (Finset.notMem_empty i) hi]] at hs
      exact (sq_eq_one_iff.1 hs).resolve_right (by linarith)
    by_cases hy : c = y
    · subst hy; simp [h1]
    · simp [hy, h0 y (Finset.notMem_empty y) (Ne.symm hy)]
  | insert j J hjJ ih =>
    rw [Finset.mem_insert, not_or] at hJ
    obtain ⟨s, hs, hs'⟩ := ih hJ.2
    obtain ⟨R, hR, hRρ⟩ := P.exists_turn hT (Ne.symm hJ.1)
    let v : (T → ℝ) → ℝ := fun u => Real.sqrt (1 - u j ^ 2)
    let rest : (T → ℝ) → T → ℝ :=
      fun u y => if y = j then 0 else u y / v u
    refine ⟨fun u => R (-Real.arcsin (u j)) * s (rest u), ?_⟩
    intro U
    have hle : ∀ u ∈ U, u (c) ^ 2 + u j ^ 2 ≤ 1 := fun u hu => by
      rw [← hu.1, ← Finset.sum_pair (f := fun i => u i ^ 2) hJ.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => sq_nonneg (u i)
    have hv : ∀ u ∈ U, 0 < v u := fun u hu =>
      Real.sqrt_pos.2 (by nlinarith [hle u hu, hu.2.1])
    have hrest : Set.MapsTo rest U {u | ∑ i, u i ^ 2 = 1 ∧ 0 < u (c) ∧
        ∀ i ∉ J, i ≠ c → u i = 0} := fun u hu => by
      have hv2 : v u ^ 2 = 1 - u j ^ 2 := Real.sq_sqrt (by nlinarith [hle u hu])
      refine ⟨?_, ?_, fun i hi hip => ?_⟩
      · have e : ∑ i, rest u i ^ 2 = (∑ i, u i ^ 2 - u j ^ 2) / v u ^ 2 := by
          rw [← Finset.sum_erase_add Finset.univ (fun i => u i ^ 2) (Finset.mem_univ j),
            add_sub_cancel_right, ← Finset.sum_erase_add _ _ (Finset.mem_univ j), Finset.sum_div]
          simp only [rest, if_pos rfl, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            add_zero]
          exact Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi), div_pow]
        rw [e, hu.1, ← hv2, div_self (pow_ne_zero _ (hv u hu).ne')]
      · simp only [rest, if_neg hJ.1]
        exact div_pos hu.2.1 (hv u hu)
      · by_cases hij : i = j
        · simp [rest, hij]
        · simp [rest, hij, hu.2.2 i (by simp [hij, hi]) hip]
    refine ⟨?_, fun u hu => ?_⟩
    · have hr : ContinuousOn rest U := by
        refine continuousOn_pi.2 fun y => ?_
        by_cases hy : y = j
        · simp only [rest, if_pos hy]
          exact continuousOn_const
        · simp only [rest, if_neg hy]
          refine ContinuousOn.div (continuous_apply y).continuousOn
            (Continuous.continuousOn ?_) fun u hu => (hv u hu).ne'
          exact Real.continuous_sqrt.comp (continuous_const.sub ((continuous_apply j).pow 2))
      exact ((map_continuous R).comp
        (Real.continuous_arcsin.comp (continuous_apply j)).neg).continuousOn.mul
          (hs.comp hr hrest)
    obtain ⟨hsign, hrow, hfix⟩ := hs' (rest u) (hrest hu)
    refine ⟨by rw [map_mul, hR, hsign, one_mul], fun y => ?_, fun i hi hip y => ?_⟩
    · have hRp : ∀ x, (P.extendedRho _ a hT (R (-Real.arcsin (u j)))).1
          (c) x =
          (if x = c then v u else 0) + (if x = j then u j else 0) := fun x => by
        rw [hRρ, Real.cos_neg, Real.sin_neg, Real.cos_arcsin,
          Real.sin_arcsin (x := u j) (by nlinarith [hle u hu]) (by nlinarith [hle u hu])]
        by_cases hx : x = c
        · subst hx; simp [v, hJ.1]
        · by_cases hx' : x = j
          · subst hx'; simp [hx, Ne.symm hx]
          · simp [hx, Ne.symm hx, hx']
      simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply, hRp, add_mul,
        Finset.sum_add_distrib, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
        if_pos (Finset.mem_univ _), hrow, hfix j hjJ (Ne.symm hJ.1)]
      by_cases hy : y = j
      · subst hy; simp [rest]
      · simp [rest, hy, Ne.symm hy, mul_div_cancel₀ _ (hv u hu).ne']
    · obtain ⟨hij, hiJ⟩ := not_or.1 (Finset.mem_insert.not.1 hi)
      simp only [map_mul, Submonoid.coe_mul, Matrix.mul_apply, hRρ, if_neg hip, if_neg hij,
        zero_mul, sub_self, mul_zero, add_zero, ite_mul, one_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      exact hfix i hiJ hip y

/-- A continuous section of the normal row over the open hemisphere around the normal. -/
theorem exists_hemisphere_section {T : Finset ℕ} {a : ℕ} (hT : Disjoint T (auxiliary a)) (c : T) :
    ∃ s : (T → ℝ) → P.extended T a,
      let U : Set (T → ℝ) := {u | ∑ i, u i ^ 2 = 1 ∧ 0 < u (c)}
      ContinuousOn s U ∧ ∀ u ∈ U, P.sign _ a (s u) = 1 ∧
        ∀ y, (P.extendedRho _ a hT (s u)).1 (c) y = u y := by
  obtain ⟨s, hs, hs'⟩ := P.exists_section_of_subset hT c (Finset.univ.erase (c))
    (Finset.notMem_erase _ _)
  have hU : ∀ u : T → ℝ, ∑ i, u i ^ 2 = 1 → 0 < u (c) →
      u ∈ {u : T → ℝ | ∑ i, u i ^ 2 = 1 ∧ 0 < u (c) ∧
        ∀ i ∉ Finset.univ.erase (c), i ≠ c → u i = 0} :=
    fun u h1 h2 => ⟨h1, h2, fun i hi hip => absurd (Finset.mem_erase.2 ⟨hip, Finset.mem_univ i⟩) hi⟩
  exact ⟨s, hs.mono fun u hu => hU u hu.1 hu.2,
    fun u hu => ⟨(hs' u (hU u hu.1 hu.2)).1, (hs' u (hU u hu.1 hu.2)).2.1⟩⟩

/-- An element of sign one over a larger set of coordinates that fixes the one new coordinate
comes from the smaller set. -/
theorem exists_extendedMap_eq {S T : Finset ℕ} {a : ℕ} (hT : Disjoint T (auxiliary a)) (h : S ⊆ T)
    {c : T} (hc : ∀ x : T, (x : ℕ) ∉ S → x = c) (g : P.extended T a)
    (hg : g ∈ (P.normalDatum T a hT c).N) :
    ∃ k : P.extended S a, P.sign S a k = 1 ∧ P.extendedMap a h k = g := by
  obtain ⟨⟨e, x⟩, hx, hx'⟩ := g
  obtain ⟨he, hrow⟩ := hg
  change e = 1 at he
  subst he
  let L := bound (T ∪ auxiliary a)
  let l := bound (S ∪ auxiliary a)
  have hnormal : ∀ k : Fin L, (k : ℕ) = c → ∀ j, P.matrix L x k j = if k = j then 1 else 0 := by
    intro k hk j
    by_cases hj : (j : ℕ) ∈ T
    · have := hrow ⟨j, hj⟩
      change P.matrix L x ⟨c, _⟩ ⟨j, _⟩ = _ at this
      rw [show k = ⟨c, hk ▸ k.2⟩ from Fin.ext hk, show (j : Fin L) = ⟨(j : ℕ), j.2⟩ from rfl]
      refine this.trans (if_congr ?_ rfl rfl)
      simp [Subtype.ext_iff, Fin.ext_iff]
    · by_cases hj' : (j : ℕ) ∈ auxiliary a
      · rw [column_eq (P.ρ_mul_transpose _) (hx' j hj') k]
        simp
      · rw [hx k j (Or.inr (by simp [hj, hj']))]
  have hsupp : SupportedOn (↑(S ∪ auxiliary a)) (P.matrix L x) := by
    have hr : ∀ k : Fin L, (k : ℕ) ∉ S ∪ auxiliary a →
        ∀ j, P.matrix L x k j = if k = j then 1 else 0 := fun k hk j => by
      by_cases hk' : (k : ℕ) ∈ T
      · exact hnormal k (congrArg Subtype.val
          (hc ⟨k, hk'⟩ fun hs => hk (Finset.mem_union_left _ hs))) j
      · refine hx k j (Or.inl fun hm => ?_)
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_union,
          not_or] at hm hk
        exact hm.elim hk' hk.2
    intro i j h
    rcases h with h | h
    · exact hr i (by exact_mod_cast h) j
    · simpa using column_eq (ε := 1) (P.ρ_mul_transpose x)
        (fun i' => by simpa using hr j (by exact_mod_cast h) i') i
  have hl : l ≤ L := bound_mono (Finset.union_subset_union_left h)
  obtain ⟨y, hy⟩ := P.exists_incl_eq hl x fun i j h => hsupp i j
    (h.imp (fun h hm => h (lt_bound (by exact_mod_cast hm)))
      (fun h hm => h (lt_bound (by exact_mod_cast hm))))
  have hmat : ∀ i j : Fin l, P.matrix l y i j = P.matrix L x (i.castLE hl) (j.castLE hl) :=
    fun i j => by
      rw [← hy, P.matrix_incl_apply_of_lt hl y (by exact i.2) (by exact j.2)]
      rfl
  have hite : ∀ i j : Fin l, (if i.castLE hl = j.castLE hl then (1 : ℝ) else 0) =
      if i = j then 1 else 0 := fun i j =>
    if_congr (by simp [Fin.ext_iff]) rfl rfl
  refine ⟨⟨(1, y), fun i j h => ?_, fun k hk j => ?_⟩, rfl, Subtype.ext (Prod.ext rfl hy)⟩
  · rw [hmat, hsupp _ _ (by exact h), hite]
  · rw [hmat, hx' (k.castLE hl) hk]
    simp

end StableSymmetryType

end StableHomotopy

end Canon

end
