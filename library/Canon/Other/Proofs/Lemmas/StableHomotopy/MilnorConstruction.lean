import Canon.Other.Proofs.StableHomotopy.MilnorConstruction
import Mathlib.Topology.Homotopy.Contractible

/-!
# Milnor's universal space is contractible and free

The contraction first moves every coordinate one step up, the higher ones first, and then slides
all the weight to the freed zeroth coordinate.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open Set

namespace UniversalSpace

variable {G : Type}

/-- The fraction of the coordinate `p` already moved up at the time `t`. -/
def moved (p : ℕ) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (((t : ℝ) - 1 / (p + 2)) / (1 / (p + 1) - 1 / (p + 2)))

/-- Points of the cone have a height at most one. -/
theorem coe_height_scale (s : I) (x : Cone G) :
    ((Cone.height (Cone.scale s x) : I) : ℝ) = (s : ℝ) * (Cone.height x : ℝ) := by simp

private theorem gap_pos (p : ℕ) : (0 : ℝ) < 1 / ((p : ℝ) + 1) - 1 / ((p : ℝ) + 2) :=
  sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) (by linarith))

/-- From the time `1 / (p + 1)` on, the coordinate `p` has moved. -/
theorem moved_eq_one {p : ℕ} {t : I} (h : 1 / ((p : ℝ) + 1) ≤ t) : moved p t = 1 := by
  refine Set.projIcc_of_right_le _ ((one_le_div (gap_pos p)).2 ?_)
  linarith

/-- Until the time `1 / (p + 2)`, the coordinate `p` stays. -/
theorem moved_eq_zero {p : ℕ} {t : I} (h : (t : ℝ) ≤ 1 / ((p : ℝ) + 2)) : moved p t = 0 :=
  Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (gap_pos p).le)

theorem continuous_moved (p : ℕ) : Continuous (moved p) := by
  unfold moved
  fun_prop

/-- The sequence at the time `t` of the homotopy from the identity to the shift. -/
def shiftAt [One G] (t : I) (x : ℕ → Cone G) : ℕ → Cone G
  | 0 => Cone.scale (σ (moved 0 t)) (x 0)
  | p + 1 =>
    if (t : ℝ) ≤ 1 / ((p : ℝ) + 2) then Cone.scale (σ (moved (p + 1) t)) (x (p + 1))
    else Cone.scale (moved p t) (x p)

variable [TopologicalSpace G] [CompactSpace G] [T2Space G] [One G]

omit [CompactSpace G] [T2Space G] in
theorem continuous_shiftAt (i : ℕ) :
    Continuous fun a : I × (ℕ → Cone G) => shiftAt a.1 a.2 i := by
  match i with
  | 0 =>
    exact Cone.continuous_scale.comp
      ((unitInterval.continuous_symm.comp ((continuous_moved 0).comp continuous_fst)).prodMk
        ((continuous_apply 0).comp continuous_snd))
  | p + 1 =>
    refine Continuous.if_le
      (Cone.continuous_scale.comp
        ((unitInterval.continuous_symm.comp ((continuous_moved _).comp continuous_fst)).prodMk
          ((continuous_apply _).comp continuous_snd)))
      (Cone.continuous_scale.comp
        (((continuous_moved _).comp continuous_fst).prodMk
          ((continuous_apply _).comp continuous_snd)))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun a ha => ?_
    have h1 : moved p a.1 = 0 := moved_eq_zero ha.le
    have h2 : moved (p + 1) a.1 = 1 := moved_eq_one (le_of_eq (by rw [ha]; push_cast; ring))
    simp only [h1, h2, unitInterval.symm_one]
    induction a.2 p using Quotient.inductionOn with
    | _ b => induction a.2 (p + 1) using Quotient.inductionOn with
      | _ c => exact Quotient.sound (Or.inr ⟨by simp, by simp⟩)

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
/-- The heights along the shift: what stays at `p` and what has arrived from `p - 1`. -/
theorem height_shiftAt (t : I) (x : ℕ → Cone G) (p : ℕ) :
    (Cone.height (shiftAt t x (p + 1)) : ℝ) =
      (1 - (moved (p + 1) t : ℝ)) * Cone.height (x (p + 1)) +
        moved p t * Cone.height (x p) := by
  simp only [shiftAt]
  split_ifs with h
  · simp [moved_eq_zero h, unitInterval.coe_symm_eq]
  · have : 1 / (((p + 1 : ℕ) : ℝ) + 1) ≤ (t : ℝ) := by
      push_cast; ring_nf at h ⊢; linarith
    simp [moved_eq_one this]

theorem shiftAt_mem (t : I) (x : UniversalSpace G) :
    (∃ N, ∀ i ≥ N, Cone.height (shiftAt t x.1 i) = 0) ∧
      ∑ᶠ i, (Cone.height (shiftAt t x.1 i) : ℝ) = 1 := by
  obtain ⟨N, hN⟩ := x.2.1
  have hx : ∀ i ≥ N, (Cone.height (x.1 i) : ℝ) = 0 := fun i hi => by simp [hN i hi]
  have hz : ∀ i ≥ N + 1, Cone.height (shiftAt t x.1 i) = 0 := by
    intro i hi
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    exact Subtype.ext <| by simp [height_shiftAt, hx p (by omega), hx (p + 1) (by omega)]
  refine ⟨⟨N + 1, hz⟩, ?_⟩
  have hsum : ∀ f : ℕ → ℝ, (∀ i ≥ N + 1, f i = 0) → ∑ᶠ i, f i = ∑ i ∈ Finset.range (N + 1), f i :=
    fun f hf => finsum_eq_sum_of_support_subset f fun i hi => by
      by_contra h
      exact hi (hf i (by simpa using h))
  rw [hsum _ fun i hi => by simp [hz i hi]]
  refine Eq.trans ?_ ((hsum _ fun i hi => hx i (by omega)).symm.trans x.2.2)
  have key : ∀ m, ∑ i ∈ Finset.range (m + 1), (Cone.height (shiftAt t x.1 i) : ℝ) =
      ∑ i ∈ Finset.range (m + 1), (Cone.height (x.1 i) : ℝ) -
        moved m t * Cone.height (x.1 m) := by
    intro m
    induction m with
    | zero => simp [shiftAt, unitInterval.coe_symm_eq, sub_mul]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, height_shiftAt, Finset.sum_range_succ _ (m + 1)]
      ring
  simp [key, hx N le_rfl]

/-- The homotopy from the identity to the shift by one coordinate. -/
def shiftHomotopy (a : I × UniversalSpace G) : UniversalSpace G :=
  ⟨shiftAt a.1 a.2.1, shiftAt_mem a.1 a.2⟩

/-- The last part of the contraction: from the shifted sequence to the base vertex. -/
def slide (t : I) (x : ℕ → Cone G) : ℕ → Cone G
  | 0 => Cone.mk t 1
  | p + 1 => Cone.scale (σ t) (x p)

theorem slide_mem (t : I) (x : UniversalSpace G) :
    (∃ N, ∀ i ≥ N, Cone.height (slide t x.1 i) = 0) ∧
      ∑ᶠ i, (Cone.height (slide t x.1 i) : ℝ) = 1 := by
  obtain ⟨N, hN⟩ := x.2.1
  have hz : ∀ i ≥ N + 1, Cone.height (slide t x.1 i) = 0 := by
    intro i hi
    obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
    simp [slide, hN p (by omega)]
  refine ⟨⟨N + 1, hz⟩, ?_⟩
  have h1 : ∀ i ∉ Finset.range N, (Cone.height (x.1 i) : ℝ) = 0 := fun i hi => by
    simp [hN i (by simpa using hi)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1))
    (fun i hi => by
      by_contra h
      exact hi (by simp [hz i (by simpa using h)])),
    Finset.sum_range_succ']
  simp only [slide, Cone.height_mk, coe_height_scale, ← Finset.mul_sum,
    ← finsum_eq_sum_of_support_subset (fun i => (Cone.height (x.1 i) : ℝ))
      (fun i hi => by by_contra h; exact hi (h1 i h)), x.2.2, unitInterval.coe_symm_eq]
  ring

omit [CompactSpace G] [T2Space G] in
theorem continuous_slide (i : ℕ) : Continuous fun a : I × (ℕ → Cone G) => slide a.1 a.2 i := by
  match i with
  | 0 => exact Cone.continuous_mk.comp (continuous_fst.prodMk continuous_const)
  | p + 1 =>
    exact Cone.continuous_scale.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((continuous_apply p).comp continuous_snd))

omit [TopologicalSpace G] [One G] in
theorem scale_one (x : Cone G) : Cone.scale 1 x = x := by
  induction x using Quotient.inductionOn with
  | _ a => exact congrArg (Quotient.mk _) (Prod.ext (one_mul a.1) rfl)

omit [TopologicalSpace G] [One G] in
theorem scale_zero (x : Cone G) (g : G) : Cone.scale 0 x = Cone.mk 0 g := by
  induction x using Quotient.inductionOn with
  | _ a => exact Quotient.sound (Or.inr ⟨by simp, by simp⟩)

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem shiftAt_zero (x : ℕ → Cone G) (i : ℕ) : shiftAt 0 x i = x i := by
  have hz : ∀ p : ℕ, moved p 0 = 0 := fun p => moved_eq_zero (by simp; positivity)
  match i with
  | 0 => simp only [shiftAt, hz, unitInterval.symm_zero, scale_one]
  | p + 1 =>
    simp only [shiftAt, hz, unitInterval.symm_zero, scale_one]
    rw [if_pos]
    simp only [Set.Icc.coe_zero]
    positivity

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem shiftAt_one (x : ℕ → Cone G) (i : ℕ) : shiftAt 1 x i = slide 0 x i := by
  match i with
  | 0 =>
    have h : moved 0 1 = 1 := moved_eq_one (by simp)
    simp only [shiftAt, slide, h, unitInterval.symm_one, scale_zero _ (1 : G)]
  | p + 1 =>
    have h : ¬((1 : I) : ℝ) ≤ 1 / ((p : ℝ) + 2) := by
      rw [Set.Icc.coe_one, le_div_iff₀ (by positivity)]
      linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have h' : moved p 1 = 1 := moved_eq_one (by
      rw [Set.Icc.coe_one, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])
    simp only [shiftAt, slide, if_neg h, h', unitInterval.symm_zero, scale_one]

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem slide_one (x : ℕ → Cone G) (i : ℕ) :
    slide 1 x i = Cone.mk (if i = 0 then 1 else 0) 1 := by
  match i with
  | 0 => rfl
  | p + 1 =>
    simp only [slide, unitInterval.symm_one, scale_zero _ (1 : G), Nat.succ_ne_zero, if_false]

/-- The shift by one coordinate, as a continuous self-map. -/
def shift : C(UniversalSpace G, UniversalSpace G) :=
  ⟨fun x => ⟨slide 0 x.1, slide_mem 0 x⟩, Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_slide i).comp (continuous_const.prodMk continuous_subtype_val)) _⟩

omit [One G] in
/-- A function of a time and a sequence is continuous on the join. -/
theorem continuous_comp_coe {φ : I × (ℕ → Cone G) → Cone G} (hφ : Continuous φ) :
    Continuous fun a : I × UniversalSpace G => φ (a.1, a.2.1) :=
  hφ.comp (Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd))

omit [One G] in
/-- A family of sequences continuous in each coordinate is a continuous map to the join. -/
theorem continuous_mk_of_apply {X : Type} [TopologicalSpace X] (F : X → UniversalSpace G)
    (h : ∀ i, Continuous fun a => (F a).1 i) : Continuous F :=
  continuous_induced_rng.2 (continuous_pi h)

/-- The homotopy to the shift, as a continuous map. -/
def shiftMap : C(I × UniversalSpace G, UniversalSpace G) where
  toFun := shiftHomotopy
  continuous_toFun := continuous_mk_of_apply shiftHomotopy fun i => by
    unfold shiftHomotopy
    exact continuous_comp_coe (φ := fun a => shiftAt a.1 a.2 i) (continuous_shiftAt i)

/-- The slide to the base vertex, as a continuous map. -/
def slideMap : C(I × UniversalSpace G, UniversalSpace G) where
  toFun a := ⟨slide a.1 a.2.1, slide_mem a.1 a.2⟩
  continuous_toFun := continuous_mk_of_apply _ fun i =>
    continuous_comp_coe (φ := fun a => slide a.1 a.2 i) (continuous_slide i)

theorem homotopic_id_shift : (ContinuousMap.id (UniversalSpace G)).Homotopic shift := by
  refine ⟨⟨shiftMap, fun x => ?_, fun x => ?_⟩⟩
  · exact Subtype.ext (funext (shiftAt_zero x.1))
  · exact Subtype.ext (funext (shiftAt_one x.1))

theorem homotopic_shift_const :
    (shift : C(UniversalSpace G, UniversalSpace G)).Homotopic (ContinuousMap.const _ point) := by
  refine ⟨⟨slideMap, fun x => ?_, fun x => ?_⟩⟩
  · exact Subtype.ext rfl
  · exact Subtype.ext (funext (slide_one x.1))

/-- Milnor's space is contractible. -/
theorem contractibleSpace : ContractibleSpace (UniversalSpace G) :=
  (contractible_iff_id_nullhomotopic _).2
    ⟨point, homotopic_id_shift.trans homotopic_shift_const⟩

end UniversalSpace

end StableHomotopy

end Canon

end
