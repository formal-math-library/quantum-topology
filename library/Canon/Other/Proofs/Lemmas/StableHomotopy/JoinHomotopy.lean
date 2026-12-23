import Canon.Other.Proofs.Lemmas.StableHomotopy.MilnorConstruction

/-!
# Maps into Milnor's space commuting with translations are homotopic

Moving the coordinates of a point to the odd ones, and those of a second point to the even ones,
leaves disjoint supports, between which the join interpolates linearly. Everything commutes with
translations.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval
open Set

namespace UniversalSpace

variable {G : Type}

/-- The sequence at the time `t` while the coordinate `p` moves to the coordinate `e p`, for
the higher `p` first. -/
def moveAt (e : ℕ → ℕ) (t : I) (x : ℕ → Cone G) : ℕ → Cone G :=
  Function.extend e
    (fun p => if (t : ℝ) ≤ 1 / ((e p : ℝ) + 1) then Cone.scale (σ (moved (e p) t)) (x (e p))
      else Cone.scale (moved p t) (x p))
    fun i => Cone.scale (σ (moved i t)) (x i)

variable {e : ℕ → ℕ}

private theorem one_div_le_of_lt {p i : ℕ} (h : p < i) :
    (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 / ((p : ℝ) + 2) := by
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : ((p + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

theorem continuous_moveAt [TopologicalSpace G] (he : Function.Injective e) (hlt : ∀ p, p < e p)
    (i : ℕ) : Continuous fun a : I × (ℕ → Cone G) => moveAt e a.1 a.2 i := by
  by_cases h : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := h
    simp only [moveAt, he.extend_apply]
    refine Continuous.if_le
      (Cone.continuous_scale.comp
        ((unitInterval.continuous_symm.comp ((continuous_moved _).comp continuous_fst)).prodMk
          ((continuous_apply _).comp continuous_snd)))
      (Cone.continuous_scale.comp
        (((continuous_moved _).comp continuous_fst).prodMk
          ((continuous_apply _).comp continuous_snd)))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun a ha => ?_
    have h1 : moved p a.1 = 0 := moved_eq_zero (ha.le.trans (one_div_le_of_lt (hlt p)))
    have h2 : moved (e p) a.1 = 1 := moved_eq_one ha.ge
    simp only [h1, h2, unitInterval.symm_one]
    induction a.2 p using Quotient.inductionOn with
    | _ b => induction a.2 (e p) using Quotient.inductionOn with
      | _ c => exact Quotient.sound (Or.inr ⟨by simp, by simp⟩)
  · simp only [moveAt, Function.extend_apply' _ _ _ h]
    exact Cone.continuous_scale.comp
      ((unitInterval.continuous_symm.comp ((continuous_moved _).comp continuous_fst)).prodMk
        ((continuous_apply _).comp continuous_snd))

theorem height_moveAt (he : Function.Injective e) (hlt : ∀ p, p < e p) (t : I) (x : ℕ → Cone G)
    (i : ℕ) :
    (Cone.height (moveAt e t x i) : ℝ) = (1 - (moved i t : ℝ)) * Cone.height (x i) +
      Function.extend e (fun p => (moved p t : ℝ) * Cone.height (x p)) 0 i := by
  by_cases h : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := h
    simp only [moveAt, he.extend_apply]
    split_ifs with ht
    · simp [moved_eq_zero (ht.trans (one_div_le_of_lt (hlt p))), unitInterval.coe_symm_eq]
    · simp [moved_eq_one (not_le.1 ht).le]
  · simp [moveAt, Function.extend_apply' _ _ _ h, unitInterval.coe_symm_eq]

variable [TopologicalSpace G] [CompactSpace G] [T2Space G]

theorem moveAt_mem (he : Function.Injective e) (hlt : ∀ p, p < e p) (t : I)
    (x : UniversalSpace G) :
    (∃ N, ∀ i ≥ N, Cone.height (moveAt e t x.1 i) = 0) ∧
      ∑ᶠ i, (Cone.height (moveAt e t x.1 i) : ℝ) = 1 := by
  obtain ⟨N, hN⟩ := x.2.1
  have hx : ∀ i ≥ N, (Cone.height (x.1 i) : ℝ) = 0 := fun i hi => by simp [hN i hi]
  set g : ℕ → ℝ := fun p => (moved p t : ℝ) * Cone.height (x.1 p) with hg
  have hg0 : ∀ p ≥ N, g p = 0 := fun p hp => by simp [hg, hx p hp]
  set S := Finset.range N ∪ (Finset.range N).image e with hS
  have hext : ∀ i ∉ (Finset.range N).image e, Function.extend e g 0 i = 0 := by
    intro i hi
    by_cases h : ∃ p, e p = i
    · obtain ⟨p, rfl⟩ := h
      rw [he.extend_apply]
      exact hg0 p (not_lt.1 fun hp => hi (Finset.mem_image_of_mem e (Finset.mem_range.2 hp)))
    · simp [Function.extend_apply' _ _ _ h]
  have h0 : ∀ i ∉ S, (Cone.height (moveAt e t x.1 i) : ℝ) = 0 := by
    intro i hi
    simp only [hS, Finset.mem_union, not_or] at hi
    rw [height_moveAt he hlt, hext i hi.2, hx i (by simpa using hi.1)]
    simp
  refine ⟨⟨S.sup id + 1, fun i hi => Subtype.ext (h0 i fun hiS => ?_)⟩, ?_⟩
  · have := Finset.le_sup (f := id) hiS
    simp only [id] at this
    omega
  · rw [finsum_eq_sum_of_support_subset _ (s := S) fun i hi => by_contra fun h => hi (h0 i h),
      Finset.sum_congr rfl fun i _ => height_moveAt he hlt t x.1 i, Finset.sum_add_distrib,
      ← Finset.sum_subset (s₁ := Finset.range N) Finset.subset_union_left
        (fun i _ hi => by simp [hx i (by simpa using hi)]),
      ← Finset.sum_subset (s₁ := (Finset.range N).image e) Finset.subset_union_right
        (fun i _ hi => hext i hi),
      Finset.sum_image he.injOn, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) ((finsum_eq_sum_of_support_subset _
      fun i hi => by_contra fun h => hi (hx i (by simpa using h))).symm.trans x.2.2)
    simp only [he.extend_apply, hg]
    ring

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem moveAt_zero (he : Function.Injective e) (x : ℕ → Cone G) : moveAt e 0 x = x := by
  have hz : ∀ p : ℕ, moved p 0 = 0 := fun p => moved_eq_zero (by simp; positivity)
  funext i
  by_cases h : ∃ p, e p = i
  · obtain ⟨p, rfl⟩ := h
    have : ((0 : I) : ℝ) ≤ 1 / ((e p : ℝ) + 1) := by simp; positivity
    simp only [moveAt, he.extend_apply, if_pos this, hz, unitInterval.symm_zero, scale_one]
  · simp [moveAt, Function.extend_apply' _ _ _ h, hz, scale_one]

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
/-- The positions after the move: the coordinate `p` sits at `e p` and the others are empty. -/
theorem height_moveAt_one (he : Function.Injective e) (hlt : ∀ p, p < e p) (x : ℕ → Cone G)
    {i : ℕ} (h : ¬∃ p, e p = i) : (Cone.height (moveAt e 1 x i) : ℝ) = 0 := by
  have h1 : moved i 1 = 1 := moved_eq_one (by simp; exact inv_le_one_of_one_le₀ (by simp))
  rw [height_moveAt he hlt, Function.extend_apply' _ _ _ h, h1]
  simp

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
theorem cone_map_moveAt (f : G → G) (e : ℕ → ℕ) (t : I) (x : ℕ → Cone G) (i : ℕ) :
    Cone.map f (moveAt e t x i) = moveAt e t (fun k => Cone.map f (x k)) i := by
  have hs : ∀ (s : I) (z : Cone G), Cone.map f (Cone.scale s z) = Cone.scale s (Cone.map f z) :=
    fun s z => by induction z using Quotient.inductionOn with | _ a => rfl
  simp only [moveAt]
  classical
  by_cases h : ∃ p, e p = i
  · rw [Function.extend_def, Function.extend_def, dif_pos h, dif_pos h]
    split_ifs <;> exact hs _ _
  · rw [Function.extend_def, Function.extend_def, dif_neg h, dif_neg h]
    exact hs _ _

/-- Linear interpolation between two sequences with heights at even and at odd coordinates. -/
def interleave (t : I) (x y : ℕ → Cone G) (i : ℕ) : Cone G :=
  if Odd i then Cone.scale (σ t) (x i) else Cone.scale t (y i)

private theorem succ_two_mul_injective (c : ℕ) : Function.Injective fun p => 2 * p + c :=
  fun a b h => by simpa using h

private theorem lt_two_mul_succ {c : ℕ} (hc : 0 < c) (p : ℕ) : p < 2 * p + c := by omega

/-- A point moved to the odd coordinates. -/
def toOdd (t : I) (x : UniversalSpace G) : UniversalSpace G :=
  ⟨moveAt (fun p => 2 * p + 1) t x.1,
    moveAt_mem (succ_two_mul_injective 1) (lt_two_mul_succ one_pos) t x⟩

/-- A point moved to the even positive coordinates. -/
def toEven (t : I) (x : UniversalSpace G) : UniversalSpace G :=
  ⟨moveAt (fun p => 2 * p + 2) t x.1,
    moveAt_mem (succ_two_mul_injective 2) (lt_two_mul_succ two_pos) t x⟩

theorem height_toOdd_one (x : UniversalSpace G) {i : ℕ} (h : ¬Odd i) :
    (Cone.height ((toOdd 1 x).1 i) : ℝ) = 0 :=
  height_moveAt_one (succ_two_mul_injective 1) (lt_two_mul_succ one_pos) x.1
    fun ⟨p, hp⟩ => h ⟨p, hp.symm⟩

theorem height_toEven_one (x : UniversalSpace G) {i : ℕ} (h : Odd i) :
    (Cone.height ((toEven 1 x).1 i) : ℝ) = 0 :=
  height_moveAt_one (succ_two_mul_injective 2) (lt_two_mul_succ two_pos) x.1 fun ⟨p, hp⟩ => by
    obtain ⟨q, hq⟩ := h; omega

/-- Linear interpolation from the odd copy of one point to the even copy of another. -/
def joinAt (t : I) (x y : UniversalSpace G) : UniversalSpace G :=
  ⟨interleave t (toOdd 1 x).1 (toEven 1 y).1, by
    obtain ⟨M, hM⟩ := (toOdd 1 x).2.1
    obtain ⟨M', hM'⟩ := (toEven 1 y).2.1
    have hh : ∀ i, (Cone.height (interleave t (toOdd 1 x).1 (toEven 1 y).1 i) : ℝ) =
        (σ t : ℝ) * Cone.height ((toOdd 1 x).1 i) + t * Cone.height ((toEven 1 y).1 i) := by
      intro i
      simp only [interleave]
      split_ifs with h
      · simp [height_toEven_one y h]
      · simp [height_toOdd_one x h]
    refine ⟨⟨max M M', fun i hi => Subtype.ext ?_⟩, ?_⟩
    · simp [hh, hM i ((le_max_left _ _).trans hi), hM' i ((le_max_right _ _).trans hi)]
    · have hf : ∀ z : UniversalSpace G,
          (Function.support fun i => (Cone.height (z.1 i) : ℝ)).Finite := fun z => by
        obtain ⟨K, hK⟩ := z.2.1
        exact (Set.finite_Iio K).subset fun i hi =>
          Set.mem_Iio.2 (not_le.1 fun h => hi (by simp [hK i h]))
      simp only [hh]
      rw [finsum_add_distrib ((hf _).subset (Function.support_mul_subset_right _ _))
          ((hf _).subset (Function.support_mul_subset_right _ _)),
        ← mul_finsum, ← mul_finsum, (toOdd 1 x).2.2, (toEven 1 y).2.2,
        unitInterval.coe_symm_eq]
      ring⟩

theorem continuous_toOdd : Continuous fun a : I × UniversalSpace G => toOdd a.1 a.2 :=
  continuous_mk_of_apply _ fun i => continuous_comp_coe
    (φ := fun a => moveAt (fun p => 2 * p + 1) a.1 a.2 i)
    (continuous_moveAt (succ_two_mul_injective 1) (lt_two_mul_succ one_pos) i)

theorem continuous_toEven : Continuous fun a : I × UniversalSpace G => toEven a.1 a.2 :=
  continuous_mk_of_apply _ fun i => continuous_comp_coe
    (φ := fun a => moveAt (fun p => 2 * p + 2) a.1 a.2 i)
    (continuous_moveAt (succ_two_mul_injective 2) (lt_two_mul_succ two_pos) i)

theorem continuous_joinAt :
    Continuous fun a : I × UniversalSpace G × UniversalSpace G => joinAt a.1 a.2.1 a.2.2 := by
  refine continuous_mk_of_apply _ fun i => ?_
  have hpt : Continuous fun z : UniversalSpace G => z.1 i :=
    (continuous_apply (A := fun _ : ℕ => Cone G) i).comp continuous_subtype_val
  have ho' : Continuous fun z : UniversalSpace G => toOdd 1 z :=
    continuous_toOdd.comp (f := fun z : UniversalSpace G => ((1 : I), z))
      (continuous_const.prodMk continuous_id)
  have he' : Continuous fun z : UniversalSpace G => toEven 1 z :=
    continuous_toEven.comp (f := fun z : UniversalSpace G => ((1 : I), z))
      (continuous_const.prodMk continuous_id)
  have ho : Continuous fun a : I × UniversalSpace G × UniversalSpace G => (toOdd 1 a.2.1).1 i :=
    (hpt.comp ho').comp (f := fun a : I × UniversalSpace G × UniversalSpace G => a.2.1)
      (continuous_fst.comp continuous_snd)
  have he : Continuous fun a : I × UniversalSpace G × UniversalSpace G => (toEven 1 a.2.2).1 i :=
    (hpt.comp he').comp (f := fun a : I × UniversalSpace G × UniversalSpace G => a.2.2)
      (continuous_snd.comp continuous_snd)
  simp only [joinAt, interleave]
  split_ifs
  · exact Cone.continuous_scale.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk ho)
  · exact Cone.continuous_scale.comp (continuous_fst.prodMk he)

variable [Group G]

theorem smul_toOdd (g : G) (t : I) (x : UniversalSpace G) :
    toOdd t (g • x) = g • toOdd t x :=
  Subtype.ext (funext fun i => (cone_map_moveAt _ _ t x.1 i).symm)

theorem smul_toEven (g : G) (t : I) (x : UniversalSpace G) :
    toEven t (g • x) = g • toEven t x :=
  Subtype.ext (funext fun i => (cone_map_moveAt _ _ t x.1 i).symm)

theorem smul_joinAt (g : G) (t : I) (x y : UniversalSpace G) :
    joinAt t (g • x) (g • y) = g • joinAt t x y := by
  refine Subtype.ext (funext fun i => ?_)
  show interleave t (toOdd 1 (g • x)).1 (toEven 1 (g • y)).1 i =
    Cone.map (g * ·) (interleave t (toOdd 1 x).1 (toEven 1 y).1 i)
  rw [smul_toOdd, smul_toEven]
  have hs : ∀ (s : I) (z : Cone G),
      Cone.map (g * ·) (Cone.scale s z) = Cone.scale s (Cone.map (g * ·) z) :=
    fun s z => by induction z using Quotient.inductionOn with | _ a => rfl
  simp only [interleave]
  split_ifs <;> exact (hs _ _).symm

omit [Group G] in
theorem joinAt_zero (x y : UniversalSpace G) : joinAt 0 x y = toOdd 1 x := by
  refine Subtype.ext (funext fun i => ?_)
  show interleave 0 _ _ i = _
  unfold interleave
  split_ifs with h
  · rw [unitInterval.symm_zero, scale_one]
  · have h0 : Cone.height ((toOdd 1 x).1 i) = 0 := Subtype.ext (height_toOdd_one x h)
    induction hz : (toOdd 1 x).1 i using Quotient.inductionOn with
    | _ b =>
      rw [hz] at h0
      rw [scale_zero _ b.2]
      exact Quotient.sound (Or.inr ⟨rfl, h0⟩)

omit [Group G] in
theorem joinAt_one (x y : UniversalSpace G) : joinAt 1 x y = toEven 1 y := by
  refine Subtype.ext (funext fun i => ?_)
  show interleave 1 _ _ i = _
  unfold interleave
  split_ifs with h
  · have h0 : Cone.height ((toEven 1 y).1 i) = 0 := Subtype.ext (height_toEven_one y h)
    induction hz : (toEven 1 y).1 i using Quotient.inductionOn with
    | _ b =>
      rw [hz] at h0
      rw [unitInterval.symm_one, scale_zero _ b.2]
      exact Quotient.sound (Or.inr ⟨rfl, h0⟩)
  · rw [scale_one]

omit [Group G] in
/-- The move to the odd coordinates, as a homotopy. -/
private theorem exists_oddHomotopy : ∃ (o : C(UniversalSpace G, UniversalSpace G))
    (F : (ContinuousMap.id (UniversalSpace G)).Homotopy o),
    (∀ x, o x = toOdd 1 x) ∧ ∀ t x, F (t, x) = toOdd t x :=
  ⟨⟨toOdd 1, continuous_toOdd.comp (f := fun z : UniversalSpace G => ((1 : I), z))
      (continuous_const.prodMk continuous_id)⟩,
    { toFun := fun a => toOdd a.1 a.2
      continuous_toFun := continuous_toOdd
      map_zero_left := fun x => Subtype.ext (moveAt_zero (succ_two_mul_injective 1) x.1)
      map_one_left := fun _ => rfl },
    fun _ => rfl, fun _ _ => rfl⟩

omit [Group G] in
/-- The move of the values of a map to the even coordinates, as a homotopy. -/
private theorem exists_evenHomotopy (T : C(UniversalSpace G, UniversalSpace G)) :
    ∃ (e : C(UniversalSpace G, UniversalSpace G)) (F : T.Homotopy e),
    (∀ x, e x = toEven 1 (T x)) ∧ ∀ t x, F (t, x) = toEven t (T x) :=
  ⟨⟨fun x => toEven 1 (T x), continuous_toEven.comp (f := fun z => ((1 : I), T z))
      (continuous_const.prodMk T.continuous)⟩,
    { toFun := fun a => toEven a.1 (T a.2)
      continuous_toFun := continuous_toEven.comp
        (f := fun a : I × UniversalSpace G => (a.1, T a.2))
        (continuous_fst.prodMk (T.continuous.comp continuous_snd))
      map_zero_left := fun x => Subtype.ext (moveAt_zero (succ_two_mul_injective 2) (T x).1)
      map_one_left := fun _ => rfl },
    fun _ => rfl, fun _ _ => rfl⟩

/-- A self-map that commutes with some translations is homotopic to the identity through
maps that commute with them. -/
theorem exists_equivariant_homotopy (T : C(UniversalSpace G, UniversalSpace G)) (S : Set G)
    (hT : ∀ g ∈ S, ∀ x, T (g • x) = g • T x) :
    ∃ h : C(I × UniversalSpace G, UniversalSpace G),
      (∀ x, h (0, x) = x) ∧ (∀ x, h (1, x) = T x) ∧
        ∀ g ∈ S, ∀ r x, h (r, g • x) = g • h (r, x) := by
  obtain ⟨o, F₁, ho, hF₁⟩ := exists_oddHomotopy (G := G)
  obtain ⟨e, F₃, he, hF₃⟩ := exists_evenHomotopy T
  have hc : Continuous fun a : I × UniversalSpace G => joinAt a.1 a.2 (T a.2) :=
    continuous_joinAt.comp (f := fun a : I × UniversalSpace G => (a.1, a.2, T a.2))
      (continuous_fst.prodMk (continuous_snd.prodMk (T.continuous.comp continuous_snd)))
  let F₂ : o.Homotopy e :=
    { toFun := fun a => joinAt a.1 a.2 (T a.2)
      continuous_toFun := hc
      map_zero_left := fun x => (joinAt_zero x (T x)).trans (ho x).symm
      map_one_left := fun x => (joinAt_one x (T x)).trans (he x).symm }
  refine ⟨((F₁.trans F₂).trans F₃.symm).toContinuousMap, fun x => ?_, fun x => ?_,
    fun g hg r x => ?_⟩
  · exact ((F₁.trans F₂).trans F₃.symm).apply_zero x
  · exact ((F₁.trans F₂).trans F₃.symm).apply_one x
  · show ((F₁.trans F₂).trans F₃.symm) (r, g • x) = g • ((F₁.trans F₂).trans F₃.symm) (r, x)
    have h₂ : ∀ t z, F₂ (t, z) = joinAt t z (T z) := fun _ _ => rfl
    simp only [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.symm_apply]
    split_ifs
    · rw [hF₁, hF₁, smul_toOdd]
    · rw [h₂, h₂, hT g hg, smul_joinAt]
    · rw [hF₃, hF₃, hT g hg, smul_toEven]

end UniversalSpace

end StableHomotopy

end Canon

end
