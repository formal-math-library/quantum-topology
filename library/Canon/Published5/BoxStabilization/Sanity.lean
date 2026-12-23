import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.Lemmas.BoxMap.Comp
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Published5.BoxStabilization

/-!
# Tests for the stabilization of little boxes

The stabilized boxes as sets and their collections, the stabilization of the little cubes operad
as a special case, units and composites, and the disjoint box map of a stabilized collection, which
is a suspension.
-/

namespace Published5

namespace BoxStabilizationSanity

open BoxMap unitInterval

universe u v

variable {k : ℕ} {A B : Type*} {X : Type u} {Y : Type v} {s : A → X}

/-- Property. The stabilized box of a label is the product of its box with the unit interval, as a
set of points of the space of one more dimension. -/
theorem mem_box_iff (e : Config k s) (a : A) (p : Fin k → ℝ) (t : ℝ) :
    (Fin.snoc p t : Fin (k + 1) → ℝ) ∈
        Set.Icc ((boxStabilization k s e).lower a) ((boxStabilization k s e).upper a) ↔
      p ∈ Set.Icc (e.lower a) (e.upper a) ∧ t ∈ Set.Icc (0 : ℝ) 1 := by
  refine mem_Icc_snoc_iff.trans ?_
  rw [Fin.init_snoc, Fin.snoc_last]

/-- The corners of a stabilized box, in the last coordinate and in the others. -/
theorem corners (e : Config k s) (a : A) :
    ((boxStabilization k s e).lower a (Fin.last k) = 0 ∧
        (boxStabilization k s e).upper a (Fin.last k) = 1) ∧
      ∀ j : Fin k, (boxStabilization k s e).lower a j.castSucc = e.lower a j ∧
        (boxStabilization k s e).upper a j.castSucc = e.upper a j := by
  refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩⟩ <;> simp [boxStabilization]

/-- Property. The collections of boxes that are stabilized are those all of whose boxes have the
full unit interval as their last side. -/
theorem mem_range_iff (e : Config (k + 1) s) :
    e ∈ Set.range (boxStabilization k s) ↔
      ∀ a, e.lower a (Fin.last k) = 0 ∧ e.upper a (Fin.last k) = 1 := by
  constructor
  · rintro ⟨e, rfl⟩ a
    exact (corners e a).1
  · intro h
    have hd (a b : A) (hab : a ≠ b) (hs : s a = s b) :
        ∃ j : Fin k, e.upper a j.castSucc < e.lower b j.castSucc ∨
          e.upper b j.castSucc < e.lower a j.castSucc := by
      obtain ⟨j, hj⟩ := e.exists_lt_of_ne hab hs
      induction j using Fin.lastCases with
      | last =>
        rw [(h a).1, (h a).2, (h b).1, (h b).2] at hj
        exact absurd hj (by norm_num)
      | cast j => exact ⟨j, hj⟩
    refine ⟨Config.ofCoord s (fun a j => e.lower a j.castSucc) (fun a j => e.upper a j.castSucc)
      (fun a j => e.lower_nonneg a _) (fun a j => e.lower_lt_upper a _)
      (fun a j => e.upper_le_one a _) hd, Config.ext' ?_ ?_⟩
    · funext a j
      induction j using Fin.lastCases with
      | last => exact (corners _ a).1.1.trans (h a).1.symm
      | cast j => exact ((corners _ a).2 j).1
    · funext a j
      induction j using Fin.lastCases with
      | last => exact (corners _ a).1.2.trans (h a).2.symm
      | cast j => exact ((corners _ a).2 j).2

/-- Property. The stabilization map is an embedding of spaces. -/
theorem isEmbedding : Topology.IsEmbedding (boxStabilization k s) := by
  have hr : Continuous fun e : Config (k + 1) s =>
      (fun a (j : Fin k) => e.lower a j.castSucc, fun a (j : Fin k) => e.upper a j.castSucc) := by
    refine Continuous.prodMk (continuous_pi fun a => continuous_pi fun j => ?_)
      (continuous_pi fun a => continuous_pi fun j => ?_)
    · exact (continuous_apply _).comp ((continuous_apply a).comp Config.continuous_lower)
    · exact (continuous_apply _).comp ((continuous_apply a).comp Config.continuous_upper)
  refine .of_comp (boxStabilization k s).continuous hr ?_
  have h : Topology.IsEmbedding fun e : Config k s => (e.lower, e.upper) :=
    ⟨.induced _, fun e e' h => Config.ext' (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  convert h using 1
  funext e
  exact Prod.ext (funext fun a => funext fun j => ((corners e a).2 j).1)
    (funext fun a => funext fun j => ((corners e a).2 j).2)

/-! ### The little cubes operad -/

/-- A collection of little boxes with the labels `0, …, n - 1` in one unit box, as an operation of
the little cubes operad: the cubes are the interiors of the boxes. -/
def toLittleCubes {n : ℕ} (e : Config k fun _ : Fin n => PUnit.unit.{1}) :
    (Operad.littleCubes k).ops n :=
  Subtype.mk (p := fun c : Fin n → Operad.LittleCube k =>
      Pairwise fun r s => Disjoint (c r).openBox (c s).openBox)
    (fun a => ⟨e.lower a, e.upper a, e.lower_nonneg a, e.lower_lt_upper a, e.upper_le_one a⟩)
    fun a b hab => (e.disjoint a b hab rfl).mono
      (fun _ hp => Set.mem_Icc.2 ⟨fun j => (hp j trivial).1.le, fun j => (hp j trivial).2.le⟩)
      fun _ hp => Set.mem_Icc.2 ⟨fun j => (hp j trivial).1.le, fun j => (hp j trivial).2.le⟩

/-- Property. For labels `0, …, n - 1` and one unit box the stabilization map is the restriction of
the map `⟨c₁, …, cₙ⟩ ↦ ⟨c₁ × 1, …, cₙ × 1⟩` of the little cubes operads. -/
theorem toLittleCubes_boxStabilization {n : ℕ} (e : Config k fun _ : Fin n => PUnit.unit.{1}) :
    toLittleCubes (boxStabilization k _ e) =
      (Operad.littleCubesStabilize k).app n (toLittleCubes e) :=
  rfl

/-! ### Composites -/

/-- Property. The collection of full unit boxes is stabilized to the collection of full unit
boxes. -/
theorem boxStabilization_unit (hs : Function.Injective s) :
    boxStabilization k s (Config.unit k s hs) = Config.unit (k + 1) s hs := by
  refine Config.ext' (funext fun a => funext fun j => ?_) (funext fun a => funext fun j => ?_)
  · induction j using Fin.lastCases with
    | last => exact (corners _ a).1.1
    | cast j => exact ((corners _ a).2 j).1
  · induction j using Fin.lastCases with
    | last => exact (corners _ a).1.2
    | cast j => exact ((corners _ a).2 j).2

/-- Property. Stabilization commutes with the composition of collections of boxes. -/
theorem boxStabilization_comp (t : A → Y) {s' : B → Y} (e' : Config k s') (e : Config k s) :
    boxStabilization k _ (Config.comp t e' e) =
      Config.comp t (boxStabilization k s' e') (boxStabilization k s e) := by
  refine Config.ext' (funext fun q => funext fun j => ?_) (funext fun q => funext fun j => ?_)
  · induction j using Fin.lastCases with
    | last =>
      refine (corners _ q).1.1.trans ?_
      simp [Config.comp, Config.ofCoord, corners]
    | cast j =>
      refine ((corners _ q).2 j).1.trans ?_
      simp [Config.comp, Config.ofCoord, corners]
  · induction j using Fin.lastCases with
    | last =>
      refine (corners _ q).1.2.trans ?_
      simp [Config.comp, Config.ofCoord, corners]
    | cast j =>
      refine ((corners _ q).2 j).2.trans ?_
      simp [Config.comp, Config.ofCoord, corners]

/-! ### The maps of wedges of spheres -/

/-- Property. The disjoint box map of a stabilized collection is the reduced suspension of the
disjoint box map of the collection, the last coordinate of a box being the coordinate of the
suspension. -/
theorem induced_boxStabilization [Finite A] (t : A → Y) (e : Config k s) (z : Wedge X k) (τ : I) :
    induced s t (boxStabilization k s e) (Wedge.suspensionHomeomorph X k (Quot.mk _ (z, τ))) =
      Wedge.suspensionHomeomorph Y k (Quot.mk _ (induced s t e z, τ)) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    refine (congrArg _ (Wedge.suspensionHomeomorph_mk x p τ)).trans ?_
    by_cases h : ∃ a, s a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hp⟩ := h
      rw [induced_mk_of_mem s t e a p hp, Wedge.suspensionHomeomorph_mk]
      have hq : ∀ j, (boxStabilization k s e).lower a j ≤ (Fin.snoc p τ : Fin (k + 1) → I) j ∧
          ((Fin.snoc p τ : Fin (k + 1) → I) j : ℝ) ≤ (boxStabilization k s e).upper a j := by
        intro j
        induction j using Fin.lastCases with
        | last => simp [corners, τ.2.1, τ.2.2]
        | cast j => simp [corners, (hp j).1.le, (hp j).2.le]
      rw [induced_mk_of_mem_Icc s t _ a _ hq]
      refine congrArg (Wedge.mk (t a)) (funext fun j => Subtype.ext ?_)
      rw [coe_rescale_of_mem _ _ j ((boxStabilization k s e).lower_lt_upper a j) (hq j).1 (hq j).2]
      induction j using Fin.lastCases with
      | last => simp [corners]
      | cast j =>
        simp only [corners, Fin.snoc_castSucc]
        exact (coe_rescale_of_mem (e.lower a, e.upper a) p j (e.lower_lt_upper a j) (hp j).1.le
          (hp j).2.le).symm
    · have hn : induced s t e (Wedge.mk x p) = Wedge.base :=
        induced_mk_of_forall_not s t e x p fun a ha hp => h ⟨a, ha, hp⟩
      rw [hn]
      refine induced_mk_of_forall_not s t _ x _ fun a ha hp => h ⟨a, ha, fun j => ?_⟩
      simpa [corners] using hp j.castSucc

/-! ### Values -/

/-- The interval `[1/4, 3/4]`, as a collection of one little box of dimension one. -/
noncomputable def middle : Config 1 (id : PUnit.{1} → PUnit.{1}) :=
  Config.ofCoord _ (fun _ _ => 1 / 4) (fun _ _ => 3 / 4) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    fun a b hab _ => absurd (Subsingleton.elim a b) hab

/-- Value. The stabilization of the interval `[1/4, 3/4]` is the upright rectangle
`[1/4, 3/4] × [0, 1]`. -/
theorem mem_middle_iff (x y : ℝ) :
    ![x, y] ∈ Set.Icc ((boxStabilization 1 id middle).lower PUnit.unit)
        ((boxStabilization 1 id middle).upper PUnit.unit) ↔
      (1 / 4 ≤ x ∧ x ≤ 3 / 4) ∧ 0 ≤ y ∧ y ≤ 1 := by
  have h : ![x, y] = (Fin.snoc ![x] y : Fin 2 → ℝ) := by
    funext j
    fin_cases j <;> rfl
  rw [h, mem_box_iff]
  simp [middle, Config.ofCoord, Pi.le_def]

/-- Non-example. The lower half of the unit square is not a stabilized box. -/
theorem lower_half_notMem_range (e : Config 2 (id : PUnit.{1} → PUnit.{1}))
    (he : e.upper PUnit.unit = ![1, 1 / 2]) : e ∉ Set.range (boxStabilization 1 id) := by
  intro h
  have h1 := ((mem_range_iff e).1 h PUnit.unit).2
  rw [he] at h1
  norm_num [Fin.last] at h1

end BoxStabilizationSanity

end Published5
