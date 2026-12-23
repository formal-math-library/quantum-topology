/-
Tests for the lifted triangulation of a covering.
-/
import Canon.Published2.Covering.LiftedComplex
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Tests for the lifted triangulation

A simplex of the base has exactly one lift through each point above one of its vertices, and the
projection carries the lifts injectively onto simplices.  The example is the covering of the
boundary of a triangle by the line: the simplices of the lifted triangulation of the line are the
integers and the pairs of successive integers, so `{0, 1}` is one and `{0, 4}`, which lies over the
same edge, is none.
-/

namespace Published2.Covering.LiftedComplexSanity

open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  {E : Type*} [TopologicalSpace E] {K : Geometry.SimplicialComplex ℝ V} {p : E → K.space}
  {t : Finset {e : E // (p e : V) ∈ K.vertices}}

theorem image_eq [DecidableEq V] {s : Finset V} (hs : s ∈ K.faces)
    {σ : C(convexHull ℝ (s : Set V), E)} (hσ : ∀ x, (p (σ x) : V) = x)
    (h : ∀ e, e ∈ t ↔ ∃ x : convexHull ℝ (s : Set V), (x : V) ∈ s ∧ σ x = e) :
    t.image (fun e => (p e.1 : V)) = s := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨x, hx, hxe⟩ := (h e).1 he
    rwa [← hxe, hσ]
  · intro hv
    have hx := hσ ⟨v, subset_convexHull ℝ _ hv⟩
    refine ⟨⟨_, mem_of_eq_of_mem hx ?_⟩, (h _).2 ⟨_, hv, rfl⟩, hx⟩
    exact K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- The projection carries a simplex of the lifted triangulation onto a simplex of the base. -/
theorem image_mem [DecidableEq V] (ht : t ∈ liftedComplex K p) :
    t.image (fun e => (p e.1 : V)) ∈ K.faces := by
  obtain ⟨s, hs, σ, hσ, h⟩ := ht
  rwa [image_eq hs hσ h]

/-- The projection is injective on the vertices of a simplex. -/
theorem injOn (ht : t ∈ liftedComplex K p) :
    InjOn (fun e : {e : E // (p e : V) ∈ K.vertices} => (p e.1 : V)) t := by
  obtain ⟨s, hs, σ, hσ, h⟩ := ht
  intro e he e' he' hee
  obtain ⟨x, -, hx⟩ := (h e).1 he
  obtain ⟨y, -, hy⟩ := (h e').1 he'
  have hxy : x = y := by
    refine Subtype.ext ((hσ x).symm.trans (Eq.trans ?_ (hσ y)))
    rw [hx, hy]
    exact hee
  exact Subtype.ext (hx.symm.trans ((congrArg σ hxy).trans hy))

/-- The complex itself is the lifted triangulation for the covering with one sheet. -/
theorem mem_id [DecidableEq V] {t : Finset {e : K.space // (e : V) ∈ K.vertices}} :
    t ∈ liftedComplex K id ↔ t.image (fun e => (e.1 : V)) ∈ K.faces := by
  refine ⟨image_mem, fun ht => ⟨_, ht,
    ⟨inclusion (K.convexHull_subset_space ht), continuous_inclusion _⟩, fun x => rfl, fun e => ?_⟩⟩
  constructor
  · intro he
    have h := Finset.mem_image_of_mem (fun e : {e : K.space // (e : V) ∈ K.vertices} => (e.1 : V)) he
    exact ⟨⟨_, subset_convexHull ℝ _ h⟩, h, rfl⟩
  · rintro ⟨x, hx, hxe⟩
    obtain ⟨e', he', hex⟩ := Finset.mem_image.1 hx
    rwa [← Subtype.ext (Subtype.ext (hex.trans (congrArg Subtype.val hxe)) : e'.1 = e.1)]

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- In a covering that is a product with a discrete space `F`, every simplex lies in one sheet. -/
theorem snd_eq {F : Type*} [TopologicalSpace F] [DiscreteTopology F]
    {t : Finset {e : K.space × F // (e.1 : V) ∈ K.vertices}} (ht : t ∈ liftedComplex K Prod.fst)
    {e e' : {e : K.space × F // (e.1 : V) ∈ K.vertices}} (he : e ∈ t) (he' : e' ∈ t) :
    e.1.2 = e'.1.2 := by
  obtain ⟨s, -, σ, -, h⟩ := ht
  have : PreconnectedSpace (convexHull ℝ (s : Set V)) :=
    Subtype.preconnectedSpace (convex_convexHull ℝ _).isPreconnected
  obtain ⟨x, -, hx⟩ := (h e).1 he
  obtain ⟨y, -, hy⟩ := (h e').1 he'
  rw [← hx, ← hy]
  exact PreconnectedSpace.constant inferInstance (continuous_snd.comp σ.continuous)

/-- A closed simplex of the base lifts through every point above one of its vertices. -/
theorem exists_lift (hp : IsCoveringMap p) {s : Finset V} (hs : s ∈ K.faces) {e : E}
    (he : (p e : V) ∈ s) : ∃ σ : C(convexHull ℝ (s : Set V), E), (∀ x, (p (σ x) : V) = x) ∧
      σ ⟨p e, subset_convexHull ℝ _ he⟩ = e := by
  have hc := convex_convexHull ℝ (s : Set V)
  have hv := subset_convexHull ℝ (s : Set V) he
  let H : C(unitInterval × convexHull ℝ (s : Set V), K.space) :=
    ⟨fun q => ⟨(1 - (q.1 : ℝ)) • (p e : V) + (q.1 : ℝ) • (q.2 : V),
      K.convexHull_subset_space hs (hc hv q.2.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring))⟩,
      by fun_prop⟩
  have H0 (x) : H (0, x) = p e := Subtype.ext (by simp [H])
  have hH := hp.liftHomotopy_lifts H (.const _ e) H0
  refine ⟨⟨fun x => hp.liftHomotopy H (.const _ e) H0 (1, x), by fun_prop⟩, fun x => ?_, ?_⟩
  · exact (congrArg Subtype.val (congrFun hH (1, x))).trans (by simp [H])
  · refine (hp.const_of_comp (g := fun r => hp.liftHomotopy H (.const _ e) H0 (r, ⟨p e, hv⟩))
      (by fun_prop) (fun r r' => ?_) 1 0).trans (hp.liftHomotopy_zero H _ H0 _)
    refine (congrFun hH (r, _)).trans (Eq.trans ?_ (congrFun hH (r', _)).symm)
    exact Subtype.ext (by simp [H, ← add_smul])

/-- There is exactly one simplex above a given simplex of the base through a given point above one
of its vertices. -/
theorem existsUnique_simplex [DecidableEq V] (hp : IsCoveringMap p) {s : Finset V}
    (hs : s ∈ K.faces) (e : {e : E // (p e : V) ∈ K.vertices}) (he : (p e.1 : V) ∈ s) :
    ∃! t : Finset {e : E // (p e : V) ∈ K.vertices},
      t ∈ liftedComplex K p ∧ e ∈ t ∧ t.image (fun e => (p e.1 : V)) = s := by
  classical
  obtain ⟨σ, hσ, hσe⟩ := exists_lift hp hs he
  have hv (v : s) : (p (σ ⟨v, subset_convexHull ℝ _ v.2⟩) : V) ∈ K.vertices :=
    mem_of_eq_of_mem (hσ _) (K.down_closed hs (Finset.singleton_subset_iff.2 v.2)
      (Finset.singleton_nonempty _))
  let t : Finset {e : E // (p e : V) ∈ K.vertices} := Finset.univ.image fun v : s => ⟨_, hv v⟩
  have ht (e) : e ∈ t ↔ ∃ x : convexHull ℝ (s : Set V), (x : V) ∈ s ∧ σ x = e := by
    simp only [t, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨_, v.2, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxe⟩
  refine ⟨t, ⟨⟨s, hs, σ, hσ, ht⟩, (ht e).2 ⟨_, he, hσe⟩, image_eq hs hσ ht⟩, ?_⟩
  rintro t' ⟨⟨s', hs', σ', hσ', ht'⟩, het', himg⟩
  obtain rfl := (image_eq hs' hσ' ht').symm.trans himg
  have : PreconnectedSpace (convexHull ℝ (s' : Set V)) :=
    Subtype.preconnectedSpace (convex_convexHull ℝ _).isPreconnected
  obtain ⟨x, hx, hxe⟩ := (ht' e).1 het'
  have hσσ : (σ' : _ → E) = σ := by
    refine hp.eq_of_comp_eq σ'.continuous σ.continuous (funext fun y => Subtype.ext ?_) x ?_
    · exact (hσ' y).trans (hσ y).symm
    · rw [hxe, ← hσe]
      exact congrArg σ (Subtype.ext ((hxe ▸ hσ' x : (p e.1 : V) = x)))
  ext e'
  rw [ht, ht', hσσ]

/-- The vertices of the standard triangle. -/
def corner (i : ZMod 3) : ZMod 3 → ℝ := Pi.single i 1

theorem corner_injective : Function.Injective corner := fun i j h => by
  by_contra hij
  have := congrFun h i
  simp [corner, hij] at this

/-- The boundary of the standard triangle. -/
noncomputable def triangle : Geometry.SimplicialComplex ℝ (ZMod 3 → ℝ) :=
  .ofAffineIndependent
    { faces := {s | s.Nonempty ∧ s ⊂ Finset.univ.image corner}
      isRelLowerSet_faces := fun _ hs =>
        ⟨hs.1, fun _ hts ht => ⟨ht, hts.trans_ssubset hs.2⟩⟩ } <| by
    have h := (Pi.basisFun ℝ (ZMod 3)).linearIndependent.affineIndependent.range
    refine h.mono (iUnion₂_subset fun s hs v hv => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hs.2.subset hv)
    exact ⟨i, Pi.basisFun_apply ..⟩

theorem mem_triangle {s : Finset (ZMod 3 → ℝ)} :
    s ∈ triangle.faces ↔ s.Nonempty ∧ s ⊂ Finset.univ.image corner := Iff.rfl

theorem pair_mem (i j : ZMod 3) : {corner i, corner j} ∈ triangle.faces := by
  refine ⟨Finset.insert_nonempty _ _, ?_, fun h => ?_⟩
  · simp [Finset.insert_subset_iff]
  · have := (Finset.card_le_card h).trans Finset.card_le_two
    rw [Finset.card_image_of_injective _ corner_injective] at this
    exact absurd this (by decide)

theorem mem_vertices {v : ZMod 3 → ℝ} : v ∈ triangle.vertices ↔ ∃ i, v = corner i := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (h.2.subset (Finset.mem_singleton_self v))
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    rw [Geometry.SimplicialComplex.mem_vertices]
    simpa using pair_mem i i

/-- The map that winds the line around the triangle and carries each integer to a vertex. -/
noncomputable def wind (t : ℝ) : triangle.space :=
  ⟨(1 - Int.fract t) • corner ⌊t⌋ + Int.fract t • corner (⌊t⌋ + 1 : ℤ),
    triangle.convexHull_subset_space (pair_mem ⌊t⌋ (⌊t⌋ + 1 : ℤ)) (convex_convexHull ℝ _
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (sub_nonneg.2 (Int.fract_lt_one t).le) (Int.fract_nonneg t) (by ring))⟩

theorem wind_add (n : ℤ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (wind (n + r) : ZMod 3 → ℝ) = (1 - r) • corner n + r • corner (n + 1 : ℤ) := by
  rcases h1.eq_or_lt with rfl | h1
  · have : (n : ℝ) + 1 = (n + 1 : ℤ) := by push_cast; rfl
    rw [this, wind]
    simp
  · have hf : ⌊(n : ℝ) + r⌋ = n := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨h0, h1⟩, add_zero]
    rw [wind]
    simp only [hf, Int.fract_intCast_add, Int.fract_eq_self.2 ⟨h0, h1⟩]

theorem wind_intCast (n : ℤ) : (wind n : ZMod 3 → ℝ) = corner n := by
  simpa using wind_add n le_rfl zero_le_one

theorem exists_eq_add (t : ℝ) : ∃ (n : ℤ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧ t = n + r :=
  ⟨⌊t⌋, Int.fract t, Int.fract_nonneg t, Int.fract_lt_one t, (Int.floor_add_fract t).symm⟩

theorem continuous_wind : Continuous wind := by
  refine continuous_induced_rng.2 ?_
  have hl : LocallyFinite fun n : ℤ => Icc (n : ℝ) (n + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (Filter.tendsto_atBot_add_const_right _ _ (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))
  refine hl.continuous (eq_univ_of_forall fun t => mem_iUnion.2 ⟨⌊t⌋, Int.floor_le t,
    (Int.lt_floor_add_one t).le⟩) (fun n => isClosed_Icc) fun n => ?_
  refine ContinuousOn.congr (f := fun t : ℝ => (1 - (t - n)) • corner n +
    (t - n) • corner (n + 1 : ℤ)) (by fun_prop) fun t ht => ?_
  simpa using wind_add n (sub_nonneg.2 ht.1) (sub_le_iff_le_add'.2 ht.2)

theorem wind_add_three_mul (t : ℝ) (k : ℤ) : wind (t + 3 * k) = wind t := by
  obtain ⟨n, r, hr0, hr1, rfl⟩ := exists_eq_add t
  have h3 : (3 : ZMod 3) = 0 := rfl
  have h : (n : ℝ) + r + 3 * k = (n + 3 * k : ℤ) + r := by push_cast; ring
  rw [Subtype.ext_iff, h, wind_add _ hr0 hr1.le, wind_add n hr0 hr1.le]
  simp [h3]

theorem exists_of_wind_eq {t t' : ℝ} (h : wind t = wind t') : ∃ k : ℤ, t' = t + 3 * k := by
  obtain ⟨n, r, hr0, hr1, rfl⟩ := exists_eq_add t
  obtain ⟨m, q, hq0, hq1, rfl⟩ := exists_eq_add t'
  rw [Subtype.ext_iff, wind_add n hr0 hr1.le, wind_add m hq0 hq1.le] at h
  have hc (i : ZMod 3) := congrFun h i
  simp only [corner, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Int.cast_add,
    Int.cast_one] at hc
  have h3 : ∀ a b : ZMod 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  have ha1 : ∀ a : ZMod 3, a ≠ a + 1 := by decide
  have ha2 : ∀ a : ZMod 3, a ≠ a + 1 + 1 ∧ a ≠ a + 2 ∧ a = a + 2 + 1 ∧ a + 1 ≠ a + 2 := by decide
  have hn := hc n
  have hn1 := hc (n + 1)
  rcases h3 n m with h | h | h
  · obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n m 3).1 h.symm
    refine ⟨k, ?_⟩
    rw [h] at hn
    have hrq : r = q := by simpa [ha1] using hn
    have : (m : ℝ) = n + 3 * k := by exact_mod_cast eq_add_of_sub_eq' hk
    rw [this, hrq]
    ring
  · rw [h] at hn
    simp [ha1, (ha2 _).1] at hn
    linarith
  · rw [h] at hn hn1
    simp [ha1, (ha2 _).2.1, (ha2 _).2.2.2, ← (ha2 _).2.2.1] at hn hn1
    linarith

theorem wind_surjective : Function.Surjective wind := by
  rintro ⟨x, hx⟩
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨v, hv, hvs⟩ := Finset.exists_of_ssubset (mem_triangle.1 hs).2
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (k + 1)
  have hsub : (s : Set (ZMod 3 → ℝ)) ⊆ {corner n, corner (n + 1 : ℤ)} := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ((mem_triangle.1 hs).2.subset hw)
    have hik : i ≠ k := fun h => hvs (h ▸ hw)
    have h3 : ∀ i k : ZMod 3, i ≠ k → i = k + 1 ∨ i = k + 1 + 1 := by decide
    rw [Int.cast_add, hn, Int.cast_one]
    exact (h3 i k hik).imp (congrArg corner) (congrArg corner)
  have hx' := convexHull_mono hsub hxs
  rw [convexHull_pair, segment_eq_image] at hx'
  obtain ⟨r, hr, rfl⟩ := hx'
  exact ⟨n + r, Subtype.ext (wind_add n hr.1 hr.2)⟩

/-- The winding map is a covering. -/
theorem isCoveringMap_wind : IsCoveringMap wind := by
  have : Fact ((0 : ℝ) < 3) := ⟨three_pos⟩
  have hper : Function.Periodic wind 3 := fun t => by simpa using wind_add_three_mul t 1
  let f : AddCircle (3 : ℝ) → triangle.space := hper.lift
  have hf (t : ℝ) : f t = wind t := hper.lift_coe t
  have hfb : Function.Bijective f := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective y
      intro h
      obtain ⟨k, rfl⟩ := exists_of_wind_eq h
      refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩))
      simp [mul_comm]
    · obtain ⟨t, rfl⟩ := wind_surjective x
      exact ⟨t, hf t⟩
  have hfc : Continuous f := continuous_wind.quotient_lift _
  let h : AddCircle (3 : ℝ) ≃ₜ triangle.space :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc
  exact (AddCircle.isCoveringMap_coe (3 : ℝ)).homeomorph_comp h

/-- The integer `n` as a vertex of the lifted triangulation of the line. -/
noncomputable def point (n : ℤ) : {e : ℝ // (wind e : ZMod 3 → ℝ) ∈ triangle.vertices} :=
  ⟨n, mem_vertices.2 ⟨n, wind_intCast n⟩⟩

theorem exists_eq_point (e : {e : ℝ // (wind e : ZMod 3 → ℝ) ∈ triangle.vertices}) :
    ∃ n, e = point n := by
  obtain ⟨i, hi⟩ := mem_vertices.1 e.2
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨k, hk⟩ := exists_of_wind_eq (Subtype.ext ((wind_intCast n).trans hi.symm))
  exact ⟨n + 3 * k, Subtype.ext (hk.trans (by simp [point]))⟩

open Classical in
theorem pair_mem_lifted (n : ℤ) : {point n, point (n + 1)} ∈ liftedComplex triangle wind := by
  have hn : corner n (n + 1) = 0 := by simp [corner]
  have hn1 : corner (n + 1 : ZMod 3) (n + 1) = 1 := by simp [corner]
  refine ⟨_, pair_mem n (n + 1 : ℤ), ⟨fun x => n + (x : ZMod 3 → ℝ) (n + 1 : ℤ),
    continuous_const.add ((continuous_apply _).comp continuous_subtype_val)⟩,
    fun ⟨x, hx⟩ => ?_, fun e => ?_⟩
  · rw [Finset.coe_pair, convexHull_pair, segment_eq_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    simpa [hn, hn1] using wind_add n hr.1 hr.2
  · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.exists, ContinuousMap.coe_mk]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨_, subset_convexHull ℝ _ (by simp), Or.inl rfl, by simp [hn, point]⟩
      · exact ⟨_, subset_convexHull ℝ _ (by simp), Or.inr rfl, by simp [hn1, point]⟩
    · rintro ⟨x, -, rfl | rfl, hx⟩
      · exact Or.inl (Subtype.ext (hx.symm.trans (by simp [hn, point])))
      · exact Or.inr (Subtype.ext (hx.symm.trans (by simp [hn1, point])))

/-- The lifted triangulation of the line over the boundary of a triangle: the simplices are the
integers and the pairs of successive integers. -/
theorem mem_lifted_wind [DecidableEq {e : ℝ // (wind e : ZMod 3 → ℝ) ∈ triangle.vertices}]
    {t : Finset {e : ℝ // (wind e : ZMod 3 → ℝ) ∈ triangle.vertices}} :
    t ∈ liftedComplex triangle wind ↔ ∃ n, t = {point n} ∨ t = {point n, point (n + 1)} := by
  classical
  constructor
  · intro ht
    obtain ⟨e, he⟩ := ((liftedComplex triangle wind).isRelLowerSet_faces ht).1
    obtain ⟨n, rfl⟩ := exists_eq_point e
    have hs := image_mem ht
    have hns : (wind (point n).1 : ZMod 3 → ℝ) ∈ t.image (fun e => (wind e.1 : ZMod 3 → ℝ)) :=
      Finset.mem_image_of_mem _ he
    have key (u) (hu : u ∈ liftedComplex triangle wind) (hnu : point n ∈ u)
        (h : t.image (fun e => (wind e.1 : ZMod 3 → ℝ)) =
          u.image fun e => (wind e.1 : ZMod 3 → ℝ)) : t = u :=
      (existsUnique_simplex isCoveringMap_wind hs _ hns).unique ⟨ht, he, rfl⟩ ⟨hu, hnu, h.symm⟩
    obtain ⟨s, -, hst⟩ := Finset.subset_image_iff.1 (mem_triangle.1 hs).2.subset
    have hfin : ∀ (a : ZMod 3) (s : Finset (ZMod 3)), a ∈ s → s ≠ Finset.univ →
      s = {a} ∨ s = {a, a + 1} ∨ s = {a - 1, a} := by decide
    have hw (n : ℤ) : (wind (point n).1 : ZMod 3 → ℝ) = corner n := wind_intCast n
    have hs1 : (n : ZMod 3) ∈ s := by
      rw [← hst, hw] at hns
      exact (Function.Injective.mem_finset_image corner_injective).1 hns
    have hs2 : s ≠ Finset.univ := by
      rintro rfl
      exact (mem_triangle.1 hs).2.ne hst.symm
    rcases hfin n s hs1 hs2 with rfl | rfl | rfl
    · refine ⟨n, Or.inl (key _ ((liftedComplex triangle wind).singleton_mem _) (by simp) ?_)⟩
      simp [← hst, hw]
    · refine ⟨n, Or.inr (key _ (by convert pair_mem_lifted n) (by simp) ?_)⟩
      simp [← hst, hw, Finset.image_insert]
    · refine ⟨n - 1, Or.inr (key _ (by convert pair_mem_lifted (n - 1)) (by simp) ?_)⟩
      simp [← hst, hw, Finset.image_insert]
  · rintro ⟨n, rfl | rfl⟩
    · exact (liftedComplex triangle wind).singleton_mem _
    · convert pair_mem_lifted n

open Classical in
/-- The integers `0` and `4` lie above the ends of an edge and span no simplex. -/
theorem not_mem_lifted_wind : {point 0, point 4} ∉ liftedComplex triangle wind := by
  intro h
  have hp : Function.Injective point := fun n m h => by
    simpa [point] using h
  obtain ⟨n, h | h⟩ := mem_lifted_wind.1 h
  · have h0 := h ▸ Finset.mem_insert_self (point 0) _
    have h4 := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (point 4))
    rw [Finset.mem_singleton, hp.eq_iff] at h0 h4
    omega
  · have h0 := h ▸ Finset.mem_insert_self (point 0) _
    have h4 := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self (point 4))
    rw [Finset.mem_insert, Finset.mem_singleton, hp.eq_iff, hp.eq_iff] at h0 h4
    omega

end Published2.Covering.LiftedComplexSanity
