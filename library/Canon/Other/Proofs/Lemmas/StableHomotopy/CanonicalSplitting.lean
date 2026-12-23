import Canon.Other.Proofs.Lemmas.StableHomotopy.PlaneLift

/-!
# The canonical splitting of every stable symmetry type

Central lifts of a quarter turn and of double reflections exist; the product of their two
commutators is an involution over the reflection of the four coordinates and commutes with
everything that fixes these coordinates.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace StableSymmetryType

open scoped Matrix

variable (P : StableSymmetryType) {l : ℕ}

/-- Two central lifts of one matrix differ by an internal symmetry that commutes with all internal
symmetries and with both lifts. -/
theorem exists_centralLift_eq_mul {x x' : P.G l} {A : Matrix (Fin l) (Fin l) ℝ}
    (hx : P.IsCentralLift x A) (hx' : P.IsCentralLift x' A) :
    ∃ z, P.ρ l z = 1 ∧ x' = x * z ∧ ∀ w, P.ρ l w = 1 → Commute z w := by
  refine ⟨x⁻¹ * x', ?_, (mul_inv_cancel_left x x').symm, fun w hw => ?_⟩
  · rw [map_mul, map_inv, inv_mul_eq_one]
    exact Subtype.ext (hx.1.trans hx'.1.symm)
  · exact (Commute.inv_left (hx.2 w hw)).mul_left (hx'.2 w hw)

/-- The commutator of central lifts depends only on the two matrices. -/
theorem commutator_centralLift_eq {x x' y y' : P.G l} {A B : Matrix (Fin l) (Fin l) ℝ}
    (hx : P.IsCentralLift x A) (hx' : P.IsCentralLift x' A) (hy : P.IsCentralLift y B)
    (hy' : P.IsCentralLift y' B) : x' * y' * x'⁻¹ * y'⁻¹ = x * y * x⁻¹ * y⁻¹ := by
  obtain ⟨z, hz, rfl, hzc⟩ := P.exists_centralLift_eq_mul hx hx'
  obtain ⟨w, hw, rfl, -⟩ := P.exists_centralLift_eq_mul hy hy'
  have hzy : z * y = y * z := (hy.2 z hz).symm
  have hxw : Commute x w := hx.2 w hw
  have hzw : Commute z w := hzc w hw
  calc x * z * (y * w) * (x * z)⁻¹ * (y * w)⁻¹
      = x * (z * y) * (w * (z⁻¹ * x⁻¹)) * w⁻¹ * y⁻¹ := by simp [mul_assoc]
    _ = x * y * (z * z⁻¹) * (x⁻¹ * (w * w⁻¹)) * y⁻¹ := by
        rw [hzy, ← mul_assoc w, (hzw.inv_left).symm.eq, mul_assoc z⁻¹,
          hxw.inv_left.symm.eq]
        simp [mul_assoc]
    _ = _ := by simp [mul_assoc]

/-- Stabilisation takes central lifts to central lifts. -/
theorem IsCentralLift.incl {m : ℕ} (h : m ≤ l) {x : P.G m} {A : Matrix (Fin m) (Fin m) ℝ}
    (hx : P.IsCentralLift x A) : P.IsCentralLift (P.incl h x) (extendMatrix A) := by
  refine ⟨(P.matrix_incl h x).trans (congrArg extendMatrix hx.1), fun w hw => ?_⟩
  have hw' : P.matrix l w = 1 := congrArg Subtype.val hw
  obtain ⟨z, rfl⟩ := P.exists_incl_eq h w fun i j _ => (congrFun (congrFun hw' i) j).trans
    Matrix.one_apply
  have hz : P.ρ m z = 1 := Subtype.ext <| Matrix.ext fun i j => by
    have := congrFun (congrFun ((P.matrix_incl h z).symm.trans hw') (Fin.castLE h i))
      (Fin.castLE h j)
    simpa [extendMatrix, Matrix.one_apply, Fin.ext_iff] using this
  rw [← map_mul, ← map_mul, hx.2 z hz]

theorem quarterTurn_eq {i j : Fin l} (h : i ≠ j) :
    (quarterTurn i j : Matrix (Fin l) (Fin l) ℝ) = planeTurn i j (Real.pi / 2) := by
  ext r c
  have hh : (i : ℕ) ≠ j := Fin.val_ne_of_ne h
  by_cases hi : c = i
  · subst hi
    have := congrFun (planeTurn_mulVec_left h (Real.pi / 2)) r
    simp [Matrix.mulVec_single] at this
    simp [quarterTurn, this, Pi.single_apply, Fin.ext_iff]
  · by_cases hj : c = j
    · subst hj
      have := congrFun (planeTurn_mulVec_right h (Real.pi / 2)) r
      simp [Matrix.mulVec_single] at this
      simp [quarterTurn, this, Pi.single_apply, Fin.ext_iff, hh.symm]
      split_ifs <;> simp
    · have := congrFun (planeTurn_mulVec_of_ne (i := i) (j := j) hi hj (Real.pi / 2)) r
      simp [Matrix.mulVec_single] at this
      simp [quarterTurn, this, Pi.single_apply, Fin.val_ne_of_ne hi, Fin.val_ne_of_ne hj]

theorem doubleFlip_eq {i j : Fin l} (h : i ≠ j) :
    (doubleFlip i j : Matrix (Fin l) (Fin l) ℝ) = planeTurn i j Real.pi := by
  refine Matrix.ext_of_mulVec_single fun k => ?_
  by_cases hi : k = i
  · subst hi
    rw [planeTurn_mulVec_left h]
    funext r
    by_cases hr : r = k <;> simp [doubleFlip, hr]
  · by_cases hj : k = j
    · subst hj
      rw [planeTurn_mulVec_right h]
      funext r
      by_cases hr : r = k <;> simp [doubleFlip, hr]
    · rw [planeTurn_mulVec_of_ne hi hj]
      funext r
      by_cases hr : r = k <;>
        simp [doubleFlip, hr, Fin.val_ne_of_ne hi, Fin.val_ne_of_ne hj]

theorem extendMatrix_quarterTurn {m : ℕ} {i j : ℕ} (hi : i < m) (hj : j < m) :
    extendMatrix (quarterTurn i j : Matrix (Fin m) (Fin m) ℝ) =
      (quarterTurn i j : Matrix (Fin l) (Fin l) ℝ) := by
  ext r c
  simp only [extendMatrix, quarterTurn, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem extendMatrix_doubleFlip {m : ℕ} {i j : ℕ} (hi : i < m) (hj : j < m) :
    extendMatrix (doubleFlip i j : Matrix (Fin m) (Fin m) ℝ) =
      (doubleFlip i j : Matrix (Fin l) (Fin l) ℝ) := by
  ext r c
  simp only [extendMatrix, doubleFlip, Matrix.diagonal_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- For four coordinates, central lifts whose two commutators multiply to an involution that
commutes with everything fixing the four coordinate vectors. -/
theorem exists_spinLift {i₁ i₂ i₃ i₄ : Fin l} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h14 : i₁ ≠ i₄)
    (h23 : i₂ ≠ i₃) (h24 : i₂ ≠ i₄) (h34 : i₃ ≠ i₄) :
    ∃ x y x' y', P.IsCentralLift x (quarterTurn i₁ i₂) ∧
      P.IsCentralLift y (doubleFlip i₂ i₃) ∧ P.IsCentralLift x' (quarterTurn i₃ i₄) ∧
      P.IsCentralLift y' (doubleFlip i₄ i₁) ∧
      x * y * x⁻¹ * y⁻¹ * (x' * y' * x'⁻¹ * y'⁻¹) *
        (x * y * x⁻¹ * y⁻¹ * (x' * y' * x'⁻¹ * y'⁻¹)) = 1 ∧
      P.matrix l (x * y * x⁻¹ * y⁻¹ * (x' * y' * x'⁻¹ * y'⁻¹)) =
        doubleFlip i₂ i₃ * doubleFlip i₁ i₄ ∧
      ∀ g, (∀ k ∈ [i₁, i₂, i₃, i₄], P.matrix l g *ᵥ basisVector k = basisVector k) →
        Commute (x * y * x⁻¹ * y⁻¹ * (x' * y' * x'⁻¹ * y'⁻¹)) g := by
  obtain ⟨N, φ, hφ, hφi⟩ := (P.isCompactLie l).exists_faithful
  obtain ⟨F, -, hρ, hinv, hconj⟩ := exists_planeLifts hφ (P.continuous_ρ l) hφi
    (P.specialOrthogonal_le_range l)
  -- conjugation, read on coordinate vectors
  have hc : ∀ {g : P.G l} {i j k m : Fin l} (θ : ℝ) {a b : ℝ},
      P.matrix l g *ᵥ basisVector i = a • basisVector k →
      P.matrix l g *ᵥ basisVector j = b • basisVector m → a * b = 1 →
      g * F i j θ * g⁻¹ = F k m θ := fun {g i j k m} θ {a b} hi hj hab =>
    hconj _ _ _ _ _ θ (by rw [conj_planeGenerator hi hj, hab, one_smul])
  have hcent : ∀ {i j : Fin l} (θ : ℝ), i ≠ j →
      P.IsCentralLift (F i j θ) (planeTurn i j θ) := fun {i j} θ hij =>
    ⟨hρ i j θ hij, fun z hz => by
      have h1 : ∀ k, P.matrix l z *ᵥ basisVector k = (1 : ℝ) • basisVector k := fun k => by
        simp [matrix, hz, funext_iff, Matrix.one_apply, Pi.single_apply]
      have := hc θ (h1 i) (h1 j) (one_mul 1)
      exact (mul_inv_eq_iff_eq_mul.1 this).symm⟩
  have hm : ∀ {i j : Fin l} (θ : ℝ), i ≠ j → P.matrix l (F i j θ) = planeTurn i j θ :=
    fun θ hij => hρ _ _ θ hij
  -- the quarter turn and the half turn on coordinate vectors
  have hq1 : ∀ {i j : Fin l}, i ≠ j →
      planeTurn i j (Real.pi / 2) *ᵥ basisVector i = (1 : ℝ) • basisVector j := fun h => by
    simp [planeTurn_mulVec_left h]
  have hq2 : ∀ {i j : Fin l}, i ≠ j →
      planeTurn i j (Real.pi / 2) *ᵥ basisVector j = (-1 : ℝ) • basisVector i := fun h => by
    simp [planeTurn_mulVec_right h]
  have hp1 : ∀ {i j : Fin l}, i ≠ j →
      planeTurn i j Real.pi *ᵥ basisVector i = (-1 : ℝ) • basisVector i := fun h => by
    simp [planeTurn_mulVec_left h]
  have hne : ∀ {i j k : Fin l} (θ : ℝ), k ≠ i → k ≠ j →
      planeTurn i j θ *ᵥ basisVector k = (1 : ℝ) • basisVector k := fun θ hi hj => by
    simp [planeTurn_mulVec_of_ne hi hj θ]
  have hneg : ∀ {g : P.G l} {i j k m : Fin l} (θ : ℝ) {a b : ℝ},
      P.matrix l g *ᵥ basisVector i = a • basisVector k →
      P.matrix l g *ᵥ basisVector j = b • basisVector m → a * b = -1 →
      g * F i j θ * g⁻¹ = F m k θ := fun {g i j k m} θ {a b} hi hj hab =>
    hconj _ _ _ _ _ θ (by rw [conj_planeGenerator hi hj, hab, neg_one_smul, ← planeGenerator_swap])
  let f : Fin l → Fin l → P.G l := fun i j => F i j Real.pi
  set x := F i₁ i₂ (Real.pi / 2) with hx
  set x' := F i₃ i₄ (Real.pi / 2) with hx'
  set y := f i₂ i₃ with hy
  set y' := f i₄ i₁ with hy'
  refine ⟨x, y, x', y', quarterTurn_eq h12 ▸ hcent _ h12, doubleFlip_eq h23 ▸ hcent _ h23,
    quarterTurn_eq h34 ▸ hcent _ h34, doubleFlip_eq h14.symm ▸ hcent _ h14.symm, ?_⟩
  have e1 : x * y * x⁻¹ = f i₃ i₁ := hneg _
    (by rw [hx, hm _ h12]; exact hq2 h12) (by rw [hx, hm _ h12]; exact hne _ h13.symm h23.symm)
    (by norm_num)
  have e2 : x' * y' * x'⁻¹ = f i₁ i₃ := hneg _
    (by rw [hx', hm _ h34]; exact hq2 h34) (by rw [hx', hm _ h34]; exact hne _ h13 h14)
    (by norm_num)
  have e3 : (f i₁ i₃)⁻¹ * f i₃ i₂ * f i₁ i₃ = f i₂ i₃ := by
    have := hneg (g := f i₃ i₁) Real.pi (i := i₃) (j := i₂)
      (by rw [hm _ h13.symm]; exact hp1 h13.symm)
      (by rw [hm _ h13.symm]; exact hne _ h23 h12.symm) (by norm_num)
    simpa only [f, hinv i₁ i₃, inv_inv] using this
  have he : x * y * x⁻¹ * y⁻¹ * (x' * y' * x'⁻¹ * y'⁻¹) = f i₂ i₃ * f i₁ i₄ := by
    rw [e1, e2, hy, hy', show (f i₂ i₃)⁻¹ = f i₃ i₂ from (hinv _ _ _).symm,
      show (f i₄ i₁)⁻¹ = f i₁ i₄ from (hinv _ _ _).symm, show f i₃ i₁ = (f i₁ i₃)⁻¹ from hinv _ _ _,
      ← mul_assoc, e3]
  rw [he]
  have hfix : ∀ g, (∀ k ∈ [i₁, i₂, i₃, i₄], P.matrix l g *ᵥ basisVector k = basisVector k) →
      Commute (f i₂ i₃ * f i₁ i₄) g := fun g hg => by
    have key : ∀ {i j}, P.matrix l g *ᵥ basisVector i = basisVector i →
        P.matrix l g *ᵥ basisVector j = basisVector j → Commute (f i j) g := fun {i j} hi hj =>
      (mul_inv_eq_iff_eq_mul.1 (hc Real.pi (a := 1) (b := 1) (by rw [hi, one_smul])
        (by rw [hj, one_smul]) (one_mul 1))).symm
    exact (key (hg _ (by simp)) (hg _ (by simp))).mul_left (key (hg _ (by simp)) (hg _ (by simp)))
  refine ⟨?_, ?_, hfix⟩
  · have hcomm : Commute (f i₂ i₃) (f i₁ i₄) :=
      mul_inv_eq_iff_eq_mul.1 (hc Real.pi (g := f i₂ i₃) (a := 1) (b := 1)
        (by rw [hm _ h23]; exact hne _ h12 h13) (by rw [hm _ h23]; exact hne _ h24.symm h34.symm)
        (one_mul 1))
    set z := f i₁ i₄ * f i₁ i₄ with hz
    have hz1 : P.ρ l z = 1 := Subtype.ext <| by
      show P.matrix l z = 1
      rw [hz, P.matrix_mul, hm _ h14, planeTurn_mul h14]
      simp [planeTurn]
    have hzc : ∀ {i j : Fin l} (θ : ℝ), i ≠ j → F i j θ * z * (F i j θ)⁻¹ = z := fun θ hij =>
      mul_inv_eq_iff_eq_mul.2 ((hcent θ hij).2 z hz1)
    have hsq : z * z = 1 := by
      have := hneg (g := f i₄ i₂) Real.pi (i := i₁) (j := i₄)
        (by rw [hm _ h24.symm]; exact hne _ h14 h12) (by rw [hm _ h24.symm]; exact hp1 h24.symm)
        (by norm_num)
      have h' : z = z⁻¹ := by
        calc z = f i₄ i₂ * z * (f i₄ i₂)⁻¹ := (hzc _ h24.symm).symm
          _ = f i₄ i₁ * f i₄ i₁ := by rw [hz, ← conj_mul, this]
          _ = z⁻¹ := by rw [show f i₄ i₁ = (f i₁ i₄)⁻¹ from hinv _ _ _, hz, mul_inv_rev]
      exact mul_eq_one_iff_eq_inv.2 h'
    have h23z : f i₂ i₃ * f i₂ i₃ = z := by
      have h1 := hc (g := F i₁ i₂ (Real.pi / 2)) Real.pi (i := i₁) (j := i₄) (a := 1) (b := 1)
        (by rw [hm _ h12]; exact hq1 h12) (by rw [hm _ h12]; exact hne _ h14.symm h24.symm)
        (one_mul 1)
      have h2 := hc (g := F i₄ i₃ (Real.pi / 2)) Real.pi (i := i₂) (j := i₄) (a := 1) (b := 1)
        (by rw [hm _ h34.symm]; exact hne _ h24 h23)
        (by rw [hm _ h34.symm]; exact hq1 h34.symm) (one_mul 1)
      show F i₂ i₃ Real.pi * F i₂ i₃ Real.pi = z
      rw [← h2, conj_mul, ← h1, conj_mul, show F i₁ i₄ Real.pi * F i₁ i₄ Real.pi = z from rfl,
        hzc _ h12, hzc _ h34.symm]
    rw [hcomm.symm.mul_mul_mul_comm, h23z, ← hz, hsq]
  · rw [P.matrix_mul, hm _ h23, hm _ h14, doubleFlip_eq h23, doubleFlip_eq h14]

/-- Every stable symmetry type has the canonical splitting at every hyperplane reflection, which
is an involution and commutes with the subgroup fixing that coordinate. -/
theorem exists_splitting (s a : ℕ) (hs : Disjoint {s} (auxiliary a)) :
    ∃ σ : P.Splitting s a hs, σ.element * σ.element = 1 ∧
      ∀ (T : Finset ℕ) (hT : Disjoint T (auxiliary a)) (hsT : {s} ⊆ T)
        (g : P.pullback (T.erase s)),
        Commute (P.extendedMap a hsT σ.element)
          (P.toExtended T a hT (P.pullbackMap (T.erase_subset s) g)) := by
  have hsa : s ≠ a ∧ s ≠ a + 1 ∧ s ≠ a + 2 := by
    simpa [auxiliary, Finset.disjoint_singleton_left] using hs
  have hb : ∀ {i : ℕ}, i = s ∨ i = a ∨ i = a + 1 ∨ i = a + 2 →
      i < bound ({s} ∪ auxiliary a) := fun h => lt_bound (by
        rcases h with rfl | rfl | rfl | rfl <;> simp [auxiliary])
  set i₁ : Fin (bound ({s} ∪ auxiliary a)) := ⟨s, hb (by simp)⟩
  set i₂ : Fin (bound ({s} ∪ auxiliary a)) := ⟨a, hb (by simp)⟩
  set i₃ : Fin (bound ({s} ∪ auxiliary a)) := ⟨a + 1, hb (by simp)⟩
  set i₄ : Fin (bound ({s} ∪ auxiliary a)) := ⟨a + 2, hb (by simp)⟩
  obtain ⟨x, y, x', y', hx, hy, hx', hy', hsq, hmat, -⟩ :=
    P.exists_spinLift (i₁ := i₁) (i₂ := i₂) (i₃ := i₃) (i₄ := i₄)
      (Fin.ne_of_val_ne hsa.1) (Fin.ne_of_val_ne hsa.2.1) (Fin.ne_of_val_ne hsa.2.2)
      (Fin.ne_of_val_ne (by simp [i₂, i₃])) (Fin.ne_of_val_ne (by simp [i₂, i₄]))
      (Fin.ne_of_val_ne (by simp [i₃, i₄]))
  set e := x * y * x⁻¹ * y⁻¹ * (x' * y' * x'⁻¹ * y'⁻¹)
  have hd : ∀ r c : Fin (bound ({s} ∪ auxiliary a)), P.matrix _ e r c =
      if r = c then (if (r : ℕ) = s ∨ (r : ℕ) ∈ auxiliary a then -1 else 1) else 0 := fun r c => by
    rw [hmat, doubleFlip, doubleFlip, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [if_pos rfl, if_pos rfl]
      simp only [auxiliary, Finset.mem_insert, Finset.mem_singleton, i₁, i₂, i₃, i₄]
      split_ifs <;> first | omega | norm_num
    · rw [if_neg hrc, if_neg hrc]
  refine ⟨{
    element := ⟨(-1, e), fun r c hrc => ?_, fun k hk c => ?_⟩
    sign_element := rfl
    rho_element := ?_
    spinLift := ⟨x, y, x', y', hx, hy, hx', hy', rfl⟩ },
    Subtype.ext (Prod.ext (Int.units_mul_self _) hsq), fun T hT hsT g => ?_⟩
  · rw [hd]
    by_cases h : r = c
    · subst h
      simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union,
        Set.mem_singleton_iff, Finset.mem_coe, or_self] at hrc
      rw [if_pos rfl, if_pos rfl, if_neg hrc]
    · rw [if_neg h, if_neg h]
  · rw [hd, if_pos (Or.inr hk)]
    simp
  · ext r c
    show P.matrix _ e _ _ = _
    obtain rfl : r = c := Subtype.ext ((Finset.mem_singleton.1 r.2).trans
      (Finset.mem_singleton.1 c.2).symm)
    rw [hd, if_pos rfl, if_pos (Or.inl (Finset.mem_singleton.1 r.2))]
    simp
  · refine Subtype.ext (Prod.ext (Commute.all (-1 : ℤˣ) 1) ?_)
    have hl : bound ({s} ∪ auxiliary a) ≤ bound (T ∪ auxiliary a) :=
      bound_mono (Finset.union_subset_union_left hsT)
    set j₁ := Fin.castLE hl i₁
    set j₂ := Fin.castLE hl i₂
    set j₃ := Fin.castLE hl i₃
    set j₄ := Fin.castLE hl i₄
    obtain ⟨u, v, u', v', hu, hv, hu', hv', -, -, hfix⟩ :=
      P.exists_spinLift (i₁ := j₁) (i₂ := j₂) (i₃ := j₃) (i₄ := j₄)
        (Fin.ne_of_val_ne hsa.1) (Fin.ne_of_val_ne hsa.2.1) (Fin.ne_of_val_ne hsa.2.2)
        (Fin.ne_of_val_ne (by simp [j₂, j₃, i₂, i₃])) (Fin.ne_of_val_ne (by simp [j₂, j₄, i₂, i₄]))
        (Fin.ne_of_val_ne (by simp [j₃, j₄, i₃, i₄]))
    have hX := hx.incl P hl
    have hY := hy.incl P hl
    have hX' := hx'.incl P hl
    have hY' := hy'.incl P hl
    rw [extendMatrix_quarterTurn i₁.2 i₂.2] at hX
    rw [extendMatrix_doubleFlip i₂.2 i₃.2] at hY
    rw [extendMatrix_quarterTurn i₃.2 i₄.2] at hX'
    rw [extendMatrix_doubleFlip i₄.2 i₁.2] at hY'
    show P.incl hl e * _ = _ * P.incl hl e
    have hinc : P.incl hl e = u * v * u⁻¹ * v⁻¹ * (u' * v' * u'⁻¹ * v'⁻¹) := by
      simp only [e, map_mul, map_inv]
      rw [P.commutator_centralLift_eq hu hX hv hY, P.commutator_centralLift_eq hu' hX' hv' hY']
    rw [hinc]
    refine hfix _ fun k hk => ?_
    have hkT : (k : ℕ) ∉ (↑(T.erase s) : Set ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> intro h <;>
        rw [Finset.mem_coe, Finset.mem_erase] at h
      · exact h.1 rfl
      all_goals exact Finset.disjoint_left.1 hT h.2 (by simp [auxiliary, j₂, j₃, j₄, i₂, i₃, i₄])
    funext r
    rw [Matrix.mulVec_single_one]
    exact ((P.supportedOn_incl (Set.Subset.refl _) _ (P.supportedOn_incl (Set.Subset.refl _) _ g.2))
      r k (Or.inr hkT)).trans (by simp [Pi.single_apply])

/-- Every stable symmetry type has the canonical splitting at every hyperplane reflection. -/
theorem nonempty_splitting (s a : ℕ) (hs : Disjoint {s} (auxiliary a)) :
    Nonempty (P.Splitting s a hs) :=
  let ⟨σ, _⟩ := P.exists_splitting s a hs
  ⟨σ⟩

namespace Splitting

variable {P} {s a : ℕ} {hs : Disjoint {s} (auxiliary a)}

/-- There is one splitting: the spin lift fixes the element of the group over the orthogonal
group, and the sign the other component. -/
theorem element_eq (σ τ : P.Splitting s a hs) : σ.element = τ.element := by
  obtain ⟨x, y, u, v, hx, hy, hu, hv, e⟩ := σ.spinLift
  obtain ⟨x', y', u', v', hx', hy', hu', hv', e'⟩ := τ.spinLift
  refine Subtype.ext (Prod.ext (σ.sign_element.trans τ.sign_element.symm) ?_)
  rw [e, e', P.commutator_centralLift_eq hx hx' hy hy', P.commutator_centralLift_eq hu hu' hv hv']

/-- A splitting is not a choice: there is only one. -/
instance : Subsingleton (P.Splitting s a hs) :=
  ⟨fun σ τ => by
    have h := σ.element_eq τ
    cases σ
    cases τ
    cases h
    rfl⟩

/-- The splitting is an involution. -/
theorem mul_self (σ : P.Splitting s a hs) : σ.element * σ.element = 1 := by
  obtain ⟨τ, h, -⟩ := P.exists_splitting s a hs
  rw [σ.element_eq τ, h]

/-- The splitting commutes with the subgroup of the elements that fix its coordinate. -/
theorem commute (σ : P.Splitting s a hs) (T : Finset ℕ) (hT : Disjoint T (auxiliary a))
    (hsT : {s} ⊆ T) (g : P.pullback (T.erase s)) :
    Commute (P.extendedMap a hsT σ.element)
      (P.toExtended T a hT (P.pullbackMap (T.erase_subset s) g)) := by
  obtain ⟨τ, -, h⟩ := P.exists_splitting s a hs
  rw [σ.element_eq τ]
  exact h T hT hsT g

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
