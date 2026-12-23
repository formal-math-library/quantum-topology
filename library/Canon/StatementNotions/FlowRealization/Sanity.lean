/-
Tests for the space of a framed flow category.
-/
import Canon.Lemmas.Khovanov.CubeRelabel
import Canon.Lemmas.StatementNotions.KhovanovFlow.Cochains
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CWComplex
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Realization
import Canon.Lemmas.StatementNotions.KhovanovFlow.Graph.Realization
import Canon.StatementNotions.FlowRealization
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval

/-!
# Tests for the space of a framed flow category

The space of a framed flow category is a CW complex relative to the base point, with one cell for
every object.  For the flow categories of diagrams on the cube, its reduced cohomology is that of
the cochains of the diagram.
-/

namespace StatementNotions.FlowRealizationSanity

open CategoryTheory Limits Topology

/-- The cell of an object of level `m` is a cube of dimension `m + d₀ + ⋯ + d_{N-1}`. -/
theorem exists_homeomorph_cell {N : ℕ} (d : Fin N → ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) {m : ℕ}
    (hm : m ≤ N) : ∃ e : (Fin (m + ∑ i, d i) → unitInterval) ≃ₜ FlowSpace.cell d ε R m,
      ∀ s, (e s).1 ∈ FlowSpace.interior d ε R m ↔ ∀ i, s i ≠ 0 ∧ s i ≠ 1 := by
  have hcard : Fintype.card (KhovanovFlow.BoxCoordinate d m) = m + ∑ i, d i := by
    simp [Fintype.card_subtype, Fin.card_filter_val_lt, hm]
  let i := Fintype.equivFinOfCardEq hcard
  let f : (Fin (m + ∑ i, d i) → unitInterval) → FlowSpace.cell d ε R m := fun s =>
    ⟨_, KhovanovFlow.boxPoint_mem_cell hR hε m (s ∘ i)⟩
  have hf : Continuous f := ((KhovanovFlow.continuous_boxPoint m).comp
    (continuous_const.prodMk (by fun_prop) : Continuous fun s => ((R, ε), s ∘ i))).subtype_mk _
  have hb : Function.Bijective f := by
    refine ⟨fun s s' h => i.surjective.injective_comp_right
      (KhovanovFlow.boxPoint_injective hR hε m (congrArg Subtype.val h)), fun b => ?_⟩
    obtain ⟨s, hs⟩ := KhovanovFlow.exists_boxPoint_eq hR hε b.2
    exact ⟨s ∘ i.symm, Subtype.ext (by simpa [f, Function.comp_assoc] using hs)⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), fun s =>
    (KhovanovFlow.boxPoint_mem_interior_iff hR hε m _).trans
      (i.forall_congr_right (q := fun j => s j ≠ 0 ∧ s j ≠ 1))⟩

/-- The space of a flow category with a framing, a small number `ε` and a large number `R`. -/
abbrev Space {C : Type*} [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
    {d : Fin N → ℕ} {I : FlowFraming C g d} (T : I.Thickening) : PointedTopCat :=
  flowRealization g I.immersion I.frame T.radius T.bound

/-- The space is a CW complex relative to the base point.  It has one cell for every object, and the
dimension of the cell of an object of level `m` is `m + d₀ + ⋯ + d_{N-1}`. -/
theorem exists_relCWComplex {C : Type*} [Category C] [∀ x y : C, TopologicalSpace (x ⟶ y)]
    {g : C → ℕ} {N : ℕ} {d : Fin N → ℕ} {I : FlowFraming C g d} (T : I.Thickening) :
    T2Space (Space T).right ∧
      ∃ W : RelCWComplex (Set.univ : Set (Space T).right) {(Space T).pt},
        ∀ n, ∃ e : W.cell n ≃ {x : C // g x + ∑ i, d i = n}, ∀ c, W.closedCell n c =
          Set.range (flowPoint g I.immersion I.frame T.radius T.bound (e c)) := by
  have := I.finite
  have h0 : T2Space T.realization.right := KhovanovFlow.t2Space_realization T
  choose e he using fun x : C => exists_homeomorph_cell d T.radius_pos T.bound_pos (I.level_le x)
  refine ⟨h0, (KhovanovFlow.isCellular_realization T).relCWComplex e fun x s => ?_, fun n =>
    ⟨Equiv.refl _, fun x => KhovanovFlow.IsCellular.cubeMap_image (q := T.point) (e := e) x⟩⟩
  exact not_not.trans (he x s)

/-- The cohomology in degree `m` of the cochains of a diagram on the cube: the cochains of degree
`m` are the functions on its sets at the vertices with `m` ones, and the differential is the sum of
the pull-backs along the edges, with the usual signs. -/
abbrev DiagramCohomology {n : ℕ} (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n))
    Burnside.FiniteSet.{0}) (m : ℕ) : Type :=
  let D := Burnside.CubeCochain.differential F ℤ ℤ KhovanovB.CubeCommutes.edgeSign
  LinearMap.ker (D m) ⧸ (FilteredCohomology.coboundaries D m).comap (LinearMap.ker (D m)).subtype

/-- **The cells form the cochain complex of the flow category**, for those of diagrams on the cube,
whose spaces of morphisms are disjoint unions of permutohedra: such a flow category has a framing
for which the reduced cohomology of the space is that of the cochains of the diagram. -/
theorem exists_relativeCohomology_linearEquiv {n : ℕ}
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{0}) :
    ∃ (N b : ℕ) (d : Fin N → ℕ) (I : FlowFraming (FlowCategory F) (FlowCategory.level b) d)
      (T : I.Thickening), ∀ m : ℕ, Nonempty (AlgebraicTopology.relativeCohomology ℤ (Space T).right
        ℤ {(Space T).pt} (m + (b + ∑ i, d i)) ≃ₗ[ℤ] DiagramCohomology F m) := by
  obtain ⟨X, h⟩ := KhovanovFlow.exists_isFlowRealization F
  have hX := (h.nonempty_linearEquiv_cochain ℤ _ KhovanovB.CubeRelabel.edgeSign_mul_self
    fun s c c' => KhovanovB.CubeCommutes.edgeSign_antisymm s).2
  obtain ⟨N, b, d, ι₀, φ₀, δ, r₀, ι, φ, s, r, hN, -, -, h, -, hT, rfl⟩ := h
  obtain ⟨T, rfl, rfl⟩ := (h.isThickening_iff hN 1).1 hT
  refine ⟨N, b, d, h.framing hN 1, T, fun m => ?_⟩
  obtain ⟨e⟩ := hX m
  exact ⟨(Topology.FormalSuspension.reducedCohomologyEquiv ℤ ℤ ⟨Space T, _⟩
    (by push_cast; ring)).symm.trans e⟩

/-- The space of the flow category with objects of the levels `1` and `0`, one morphism between
them, no coordinates but `r₀`, and `R = 1`. -/
abbrev Interval : PointedTopCat.{0} :=
  flowRealization (C := Fin 2) (d := fun _ : Fin 1 => 0) (fun x => 1 - x) (fun _ _ _ => 0)
    (fun _ _ _ _ => 0) 1 1

/-- The coordinate `r₀` of the points of the cells, and `1` for the added point. -/
def height : FlowCells (C := Fin 2) (fun x => 1 - x) 1 1 (fun _ : Fin 1 => 0) → unitInterval
  | .inl _ => 1
  | .inr ⟨x, a⟩ => ⟨a.1 (.inl 0), by
    have h := (a.2 0).1
    split_ifs at h
    · exact h
    · rw [h]
      exact unitInterval.zero_mem⟩

theorem continuous_height : Continuous height := by
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun x => ?_⟩
  exact Continuous.subtype_mk (by fun_prop) _

/-- The point of the cell of the upper object with the coordinate `t`. -/
noncomputable def lift (t : unitInterval) :
    FlowSpace.cell (fun _ : Fin 1 => 0) 1 1 (1 - ((0 : Fin 2) : ℕ)) :=
  ⟨(t : ℝ) • EuclideanSpace.single (.inl 0) 1, fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨?_, fun k => k.elim0⟩
    have h := t.2
    simp only [Set.mem_Icc] at h
    simpa using h⟩

theorem height_eq_of_rel (c c' : FlowCells (C := Fin 2) (fun x => 1 - x) 1 1 (fun _ : Fin 1 => 0))
    (h : FlowRel _ (flowTube (fun _ _ _ => 0) fun _ _ _ _ => 0) 1 1 c c') :
    height c = height c' := by
  rcases h with ⟨x, y, a, b, ⟨hxy, f, hf⟩, rfl, rfl⟩ | ⟨x, a, ha, h, rfl, rfl⟩
  · refine Subtype.ext ?_
    change a.1 (.inl 0) = b.1 (.inl 0)
    change 1 - (y : ℕ) < 1 - (x : ℕ) at hxy
    have hb := (b.2 0).1
    rw [if_neg (by change ¬ 0 < 1 - (y : ℕ); omega)] at hb
    rw [hb, hf, if_pos ⟨by change 1 - (y : ℕ) ≤ 0; omega, by change 0 < 1 - (x : ℕ); omega⟩]
    simp [flowTube]
  · refine Subtype.ext ?_
    change a.1 (.inl 0) = 1
    have h1 := (a.2 0).1
    fin_cases x
    · change 0 ≤ a.1 (.inl 0) ∧ a.1 (.inl 0) ≤ 1 at h1
      by_contra hne
      have h0 : a.1 (.inl 0) = 0 := by
        by_contra h0
        refine ha fun i => ⟨?_, fun k => k.elim0⟩
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact ⟨lt_of_le_of_ne h1.1 (Ne.symm h0), lt_of_le_of_ne h1.2 hne⟩
      refine h 1 ⟨0, fun i => ⟨rfl, fun k => k.elim0⟩⟩ ⟨Nat.zero_lt_one, homOfLE (by decide), ?_⟩
      rintro (i | k)
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        simp [h0, flowTube]
      · exact k.2.elim0
    · exact absurd (fun i => ⟨(a.2 i).1, fun k => k.elim0⟩) ha

theorem height_lift (t : unitInterval) : height (.inr ⟨0, lift t⟩) = t :=
  Subtype.ext (by simp [height, lift])

theorem lift_height (a : FlowSpace.cell (fun _ : Fin 1 => 0) 1 1 (1 - ((0 : Fin 2) : ℕ))) :
    lift (height (.inr ⟨0, a⟩)) = a := by
  refine Subtype.ext ?_
  ext κ
  rcases κ with i | k
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    simp [height, lift]
  · exact k.2.elim0

/-- This space is an interval: the base point is one of its endpoints, and the point of the cell of
the lower object is the other one. -/
theorem interval : ∃ e : Interval.right ≃ₜ unitInterval, e Interval.pt = 1 ∧
    ∀ a, e (flowPoint _ _ _ _ _ 1 a) = 0 := by
  refine ⟨⟨⟨Quot.lift height height_eq_of_rel, fun t => Quot.mk _ (.inr ⟨0, lift t⟩), ?_,
    height_lift⟩, continuous_quot_lift _ continuous_height, ?_⟩, rfl,
    fun a => Subtype.ext (a.2 0).1⟩
  · rintro ⟨_ | ⟨x, a⟩⟩
    · refine Quot.sound (.inr ⟨0, lift 1, fun h => ?_, ?_, rfl, rfl⟩)
      · have h1 := (h 0).1.2
        simp [lift] at h1
      · rintro y b ⟨hy, f, hf⟩
        change 1 - (y : ℕ) < 1 at hy
        have h1 := hf (.inl 0)
        rw [if_pos ⟨by change 1 - (y : ℕ) ≤ 0; omega, Nat.zero_lt_one⟩] at h1
        simp [lift, flowTube] at h1
    · fin_cases x
      · exact congrArg (fun b => (Quot.mk _ (Sum.inr ⟨0, b⟩) : Interval.right)) (lift_height a)
      · have h0 : height (.inr ⟨1, a⟩) = 0 := Subtype.ext (a.2 0).1
        change (Quot.mk _ (Sum.inr ⟨0, lift (height (.inr ⟨1, a⟩))⟩) : Interval.right) = _
        refine Quot.sound (.inl ⟨0, 1, _, a, ⟨Nat.zero_lt_one, homOfLE (by decide), ?_⟩, rfl, rfl⟩)
        rintro (i | k)
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          simp [h0, lift, flowTube]
        · exact k.2.elim0
  · exact continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk.comp
      (Continuous.subtype_mk (by fun_prop) _)))

/-- The point of the plane with the coordinates `r` and `y`. -/
noncomputable def plane (r y : ℝ) : FlowSpace fun _ : Fin 1 => 1 :=
  WithLp.toLp 2 (Sum.elim (fun _ => r) fun _ => y)

theorem plane_add (r y r' y' : ℝ) : plane r y + plane r' y' = plane (r + r') (y + y') := by
  ext κ
  rcases κ with _ | _ <;> rfl

theorem plane_inj {r y r' y' : ℝ} : plane r y = plane r' y' ↔ r = r' ∧ y = y' := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · exact congrArg (fun v : FlowSpace fun _ : Fin 1 => 1 => v (.inl 0)) h
  · exact congrArg (fun v : FlowSpace fun _ : Fin 1 => 1 => v (.inr ⟨0, 0⟩)) h

theorem eq_plane (v : FlowSpace fun _ : Fin 1 => 1) : v = plane (v (.inl 0)) (v (.inr ⟨0, 0⟩)) := by
  ext κ
  rcases κ with i | ⟨i, j⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- The space of a flow category with one morphism from the level `1` to the level `0`, sent to the
point `1/2` of a line with the frame `1`, for `ε = 1` and `R = 2`. -/
noncomputable abbrev Square : PointedTopCat.{0} :=
  flowRealization (C := Fin 2) (d := fun _ : Fin 1 => 1) (fun x => 1 - x)
    (fun x y _ => plane 0 ((y - x : ℕ) / 2)) (fun x y _ _ => plane 0 (y - x : ℕ)) 1 2

/-- The point `(0, y)` of the cell of an object. -/
noncomputable def side (x : Fin 2) {y : ℝ}
    (h : plane 0 y ∈ FlowSpace.cell (fun _ : Fin 1 => 1) 1 2 (1 - x)) : Square.right :=
  flowPoint _ _ _ _ _ x ⟨_, h⟩

/-- The cell of the lower object is a part of one side of the cell of the upper object.  The ends of
this part and the rest of the side are the base point. -/
theorem square {b : ℝ} (h : plane 0 (1 / 2 + b) ∈ FlowSpace.cell (fun _ : Fin 1 => 1) 1 2 1) :
    (∀ h' : plane 0 b ∈ FlowSpace.cell (fun _ : Fin 1 => 1) 1 2 0, side 0 h = side 1 h') ∧
      (1 ≤ |b| → side 0 h = Square.pt) := by
  have key : ∀ (f : (0 : Fin 2) ⟶ 1) (c : (Σ _ : Fin 1, Fin 1) → ℝ),
      flowTube (C := Fin 2) (fun x y _ => plane 0 ((y - x : ℕ) / 2))
        (fun x y _ _ => plane 0 (y - x : ℕ)) f c = plane 0 (1 / 2 + c ⟨0, 0⟩) := by
    intro f c
    rw [flowTube, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one, eq_plane (_ + _)]
    simp [plane]
  have h1 : ∀ h' : plane 0 b ∈ FlowSpace.cell (fun _ : Fin 1 => 1) 1 2 0,
      side 0 h = side 1 h' := by
    refine fun h' => Quot.sound (.inl ⟨0, 1, _, _, ⟨Nat.zero_lt_one, homOfLE (by decide),
      fun κ => ?_⟩, rfl, rfl⟩)
    rw [if_pos ⟨Nat.zero_le _, κ.level.2⟩, key]
    rfl
  refine ⟨h1, fun hb => ?_⟩
  rcases hb.eq_or_lt with hb | hb
  · refine (h1 fun i => ⟨rfl, fun k => hb.ge⟩).trans (Quot.sound (.inr ⟨1, _, fun hint => ?_,
      fun y c hc => absurd hc.1 (Nat.not_lt_zero _), rfl, rfl⟩))
    exact absurd hb ((hint 0).2 0).ne'
  · refine Quot.sound (.inr ⟨0, _, fun hint => lt_irrefl _ (hint 0).1.1, ?_, rfl, rfl⟩)
    rintro y c ⟨hy, f, hf⟩
    obtain rfl : y = 1 := by
      change 1 - (y : ℕ) < 1 at hy
      omega
    have h2 := (hf (.inr ⟨0, 0⟩)).trans (if_pos ⟨Nat.zero_le _, Nat.zero_lt_one⟩)
    rw [key] at h2
    have h3 : b = c.1 (.inr ⟨0, 0⟩) := add_left_cancel h2
    have h4 : |c.1 (.inr ⟨0, 0⟩)| ≤ 1 := (c.2 0).2 0
    exact absurd h4 (h3 ▸ hb.not_ge)

/-- The space of the flow category with objects of the levels `2` and `1`, one morphism between them
and no coordinates but `r₀` and `r₁`, for `R = 1`. -/
abbrev Disc : PointedTopCat.{0} :=
  flowRealization (C := Fin 2) (d := fun _ : Fin 2 => 0) (fun x => 2 - x) (fun _ _ _ => 0)
    (fun _ _ _ _ => 0) 1 1

theorem single_mem_cell (x : Fin 2) (t : unitInterval) :
    EuclideanSpace.single (.inl 0) (t : ℝ) ∈ FlowSpace.cell (fun _ : Fin 2 => 0) 1 1 (2 - x) := by
  intro i
  refine ⟨?_, fun k => k.elim0⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rw [if_pos (by change 0 < 2 - (x : ℕ); omega)]
    simp only [PiLp.single_apply, if_pos]
    exact t.2
  · simp [hi]

/-- The point of the cell of an object with `r₀ = t` and `r₁ = 0`. -/
noncomputable def edge (x : Fin 2) (t : unitInterval) : Disc.right :=
  flowPoint _ _ _ _ _ x ⟨_, single_mem_cell x t⟩

/-- The coordinate `r₀` of the points with `r₁ = 0` and `r₀ < 1`, and `0` for the other points. -/
noncomputable def abscissa : FlowCells (C := Fin 2) (fun x => 2 - x) 1 1 (fun _ : Fin 2 => 0) → ℝ
  | .inl _ => 0
  | .inr ⟨_, a⟩ => if a.1 (.inl 1) = 0 ∧ a.1 (.inl 0) < 1 then a.1 (.inl 0) else 0

theorem abscissa_eq_of_rel (c c' : FlowCells (C := Fin 2) (fun x => 2 - x) 1 1 fun _ : Fin 2 => 0)
    (h : FlowRel _ (flowTube (fun _ _ _ => 0) fun _ _ _ _ => 0) 1 1 c c') :
    abscissa c = abscissa c' := by
  rcases h with ⟨x, y, a, b, ⟨hxy, f, hf⟩, rfl, rfl⟩ | ⟨x, a, ha, h, rfl, rfl⟩
  · change 2 - (y : ℕ) < 2 - (x : ℕ) at hxy
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 1 := by omega
    have h0 : a.1 (.inl 0) = b.1 (.inl 0) := (hf _).trans (if_neg fun h => absurd h.1 (by decide))
    have h1 : a.1 (.inl 1) = b.1 (.inl 1) := by
      rw [hf, if_pos ⟨le_rfl, Nat.one_lt_two⟩, (b.2 1).1]
      simp [flowTube]
    simp only [abscissa, h0, h1]
  · change (if _ then _ else _) = (0 : ℝ)
    split_ifs with h1
    · have ha0 := (a.2 0).1
      rw [if_pos (by change 0 < 2 - (x : ℕ); omega)] at ha0
      by_contra h0
      obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
      · refine h 1 ⟨_, single_mem_cell 1 ⟨_, ha0⟩⟩ ⟨Nat.one_lt_two, homOfLE (by decide), ?_⟩
        rintro (i | k)
        · fin_cases i
          · rw [if_neg fun h => absurd h.1 (by decide)]
            simp
          · simp [h1.1, flowTube]
        · exact k.2.elim0
      · refine ha fun i => ⟨?_, fun k => k.elim0⟩
        fin_cases i
        · exact ⟨lt_of_le_of_ne ha0.1 (Ne.symm h0), h1.2⟩
        · exact h1.1
    · rfl

/-- The cell of the lower object is the side `r₁ = 0` of the cell of the upper object, and its ends
are the same point. -/
theorem edge_eq_edge {x y : Fin 2} {t u : unitInterval} :
    edge x t = edge y u ↔ t = u ∨ (t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1) := by
  have h0 : ∀ (x : Fin 2) (t : unitInterval), edge x t = edge 1 t := by
    intro x t
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · refine Quot.sound (.inl ⟨0, 1, _, _, ⟨Nat.one_lt_two, homOfLE (by decide), ?_⟩, rfl, rfl⟩)
      rintro (i | k)
      · fin_cases i
        · exact (if_neg fun h => absurd h.1 (by decide)).symm
        · simp [flowTube]
      · exact k.2.elim0
    · rfl
  have h1 : ∀ t : unitInterval, t = 0 ∨ t = 1 → edge 1 t = Disc.pt := by
    intro t ht
    refine Quot.sound (.inr ⟨1, _, fun hint => ?_, ?_, rfl, rfl⟩)
    · have h2 := (hint 0).1
      rcases ht with rfl | rfl <;> simp at h2
    · rintro y b ⟨hy, f, -⟩
      change 2 - (y : ℕ) < 1 at hy
      omega
  rw [h0 x, h0 y]
  refine ⟨fun h => ?_, ?_⟩
  · have h2 : ∀ t : unitInterval, Quot.lift abscissa abscissa_eq_of_rel (edge 1 t) =
        if (t : ℝ) < 1 then (t : ℝ) else 0 := by
      intro t
      change (if _ then _ else _) = _
      simp
    have h3 := congrArg (Quot.lift abscissa abscissa_eq_of_rel) h
    rw [h2, h2] at h3
    have h4 : ∀ t : unitInterval, ¬ (t : ℝ) < 1 → t = 1 := fun t ht =>
      Subtype.ext (le_antisymm t.2.2 (not_lt.1 ht))
    split_ifs at h3 with ht hu hu
    · exact .inl (Subtype.ext h3)
    · exact .inr ⟨.inl (Subtype.ext h3), .inr (h4 u hu)⟩
    · exact .inr ⟨.inr (h4 t ht), .inl (Subtype.ext h3.symm)⟩
    · exact .inl ((h4 t ht).trans (h4 u hu).symm)
  · rintro (rfl | ⟨ht, hu⟩)
    · rfl
    · rw [h1 t ht, h1 u hu]

section Pair

/-- The levels of the two objects of the flow category with two morphisms between them. -/
def level : WalkingParallelPair → ℕ
  | .zero => 1
  | .one => 0

local instance (x y : WalkingParallelPair) : TopologicalSpace (x ⟶ y) := ⊥

local instance (x y : WalkingParallelPair) : DiscreteTopology (x ⟶ y) := ⟨rfl⟩

/-- The number `a` for the first morphism and `b` for the second one. -/
def value (a b : ℝ) : ∀ {x y : WalkingParallelPair}, (x ⟶ y) → ℝ
  | _, _, .left => a
  | _, _, .right => b
  | _, _, .id _ => 0

theorem value_comp (a b : ℝ) : ∀ {x y z : WalkingParallelPair} (f : x ⟶ y) (h : y ⟶ z),
    value a b (f ≫ h) = value a b f + value a b h
  | _, _, _, .left, .id _ => (add_zero a).symm
  | _, _, _, .right, .id _ => (add_zero b).symm
  | _, _, _, .id _, .left => (zero_add a).symm
  | _, _, _, .id _, .right => (zero_add b).symm
  | .zero, _, _, .id _, .id _ => (add_zero 0).symm
  | .one, _, _, .id _, .id _ => (add_zero 0).symm

/-- The two morphisms are sent to the points `-1` and `1` of a line, with the frames `1` and `s`. -/
noncomputable def pair (s : ℝ) : FlowFraming WalkingParallelPair level fun _ : Fin 1 => 1 where
  immersion _ _ f := plane 0 (value (-1) 1 f)
  frame _ _ f _ := plane 0 (value 1 s f)
  finite := inferInstance
  compactSpace x y := inferInstance
  eq_id_or_lt := by
    rintro _ _ (_ | _ | _)
    · exact .inr Nat.zero_lt_one
    · exact .inr Nat.zero_lt_one
    · exact .inl rfl
  level_le := by rintro (_ | _) <;> simp [level]
  continuous_immersion _ _ := continuous_of_discreteTopology
  continuous_frame _ _ _ := continuous_of_discreteTopology
  isBetween_immersion := by
    rintro _ _ (_ | _ | _) <;> constructor <;> simp [level, value, plane]
  isBetween_frame := by
    rintro _ _ (_ | _ | _) k <;> constructor <;> simp [level, value, plane]
  frame_eq_zero := by
    rintro _ _ (_ | _ | _) k hk
    · exact absurd ⟨Nat.zero_le _, k.1.2⟩ hk
    · exact absurd ⟨Nat.zero_le _, k.1.2⟩ hk
    · rw [eq_plane 0]
      rfl
  immersion_comp _ _ _ f h := by rw [value_comp, plane_add, add_zero]
  frame_comp _ _ _ f h _ := by rw [value_comp, plane_add, add_zero]
  immersion_nonneg _ _ _ _ := le_rfl
  immersion_eq_zero_iff := by
    rintro _ _ (_ | _ | _) i h h' <;> simp [level] at h h'

theorem tube_pair (s : ℝ) {x y : WalkingParallelPair} (f : x ⟶ y) (b : (Σ _ : Fin 1, Fin 1) → ℝ) :
    (pair s).tube f b = plane 0 (value (-1) 1 f + b ⟨0, 0⟩ * value 1 s f) := by
  rw [FlowFraming.tube, Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_one,
    eq_plane (_ + _)]
  simp [pair, plane]

/-- The numbers `ε = 1/2` and `R = 2` for the flow category with two morphisms. -/
noncomputable def thickening {s : ℝ} (hs : s * s = 1) : (pair s).Thickening where
  radius := 1 / 2
  bound := 2
  radius_pos := by norm_num
  bound_pos := by norm_num
  tube_lt := by
    intro x y f b h hb κ
    have h0 := abs_le.1 (hb ⟨0, 0⟩)
    have h1 : |value (-1) 1 f + b ⟨0, 0⟩ * value 1 s f| < 2 := by
      rcases f with _ | _ | _
      · simp only [value]
        rw [abs_lt]
        constructor <;> linarith
      · simp only [value]
        rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
      · exact absurd h (lt_irrefl _)
    rw [tube_pair]
    rcases κ with i | k
    · simp [plane]
    · exact h1
  tube_nonneg := by
    intro _ _ f b h hb i
    rw [tube_pair]
    exact ⟨le_rfl, fun _ => rfl⟩
  tube_injective := by
    intro x y x' y' f f' b b' hx hy hxy hb hb' h
    rw [tube_pair, tube_pair] at h
    have h1 := (plane_inj.1 h).2
    have h2 := abs_le.1 (hb ⟨0, 0⟩)
    have h3 := abs_le.1 (hb' ⟨0, 0⟩)
    have key : ∀ k, b k = b' k ↔ b ⟨0, 0⟩ = b' ⟨0, 0⟩ := by
      rintro ⟨i, j⟩
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    simp only [key]
    rcases f with _ | _ | _ <;> rcases f' with _ | _ | _ <;> simp only [value] at h1
    · exact ⟨rfl, fun _ _ _ => by linarith⟩
    · rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> linarith
    · exact absurd (hx.trans hy.symm) Nat.one_ne_zero
    · rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> linarith
    · refine ⟨rfl, fun _ _ _ => ?_⟩
      rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> linarith
    · exact absurd (hx.trans hy.symm) Nat.one_ne_zero
    all_goals exact absurd hxy (lt_irrefl _)
  tube_surjective := by
    intro x y f b hxy hb
    have hm : value 1 s f * value 1 s f = 1 := by
      rcases f with _ | _ | _
      · exact one_mul 1
      · exact hs
      · exact absurd hxy (lt_irrefl _)
    have hlev : level x = 1 ∧ level y = 0 := by
      rcases f with _ | _ | _
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hxy (lt_irrefl _)
    have hc : Continuous fun v : FlowSpace fun _ : Fin 1 => 1 =>
        |v (.inr ⟨0, 0⟩) - value (-1) 1 f| := by fun_prop
    have habs : |value 1 s f| = 1 := by
      rcases mul_self_eq_one_iff.1 hm with h | h <;> simp [h]
    have h1 : |((pair s).tube f b) (.inr ⟨0, 0⟩) - value (-1) 1 f| < 1 / 2 := by
      rw [tube_pair]
      simpa [plane, abs_mul, habs] using hb ⟨0, 0⟩
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h1)] with v hv hv' _
    refine ⟨f, fun _ => (v (.inr ⟨0, 0⟩) - value (-1) 1 f) * value 1 s f, fun _ => ?_, ?_⟩
    · rw [abs_mul, habs, mul_one]
      exact hv.le
    · rw [tube_pair, mul_assoc, hm, mul_one, add_sub_cancel]
      rw [hlev.1, hlev.2] at hv'
      rw [eq_plane v, hv'.1 0 fun h => lt_irrefl _ h.1]
      rfl

/-- The space of the flow category with two morphisms, whose frames are `1` and `s`. -/
noncomputable abbrev Pair (s : ℝ) : PointedTopCat.{0} :=
  flowRealization level (fun _ _ f => plane 0 (value (-1) 1 f))
    (fun _ _ f _ => plane 0 (value 1 s f)) (1 / 2) 2

theorem plane_mem_upper {r y : ℝ} (hr : 0 ≤ r ∧ r ≤ 2) (hy : |y| ≤ 2) :
    plane r y ∈ FlowSpace.cell (fun _ : Fin 1 => 1) (1 / 2) 2 (level .zero) := by
  intro i
  have hi : (i : ℕ) < level .zero := i.2
  rw [if_pos hi, if_pos hi]
  exact ⟨hr, fun _ => hy⟩

theorem plane_mem_lower {y : ℝ} (hy : |y| ≤ 1 / 2) :
    plane 0 y ∈ FlowSpace.cell (fun _ : Fin 1 => 1) (1 / 2) 2 (level .one) := by
  intro i
  have hi : ¬ (i : ℕ) < level .one := Nat.not_lt_zero _
  rw [if_neg hi, if_neg hi]
  exact ⟨rfl, fun _ => hy⟩

/-- The point of the upper cell with the coordinates `r` and `y`. -/
noncomputable def upper (s : ℝ) {r y : ℝ} (hr : 0 ≤ r ∧ r ≤ 2) (hy : |y| ≤ 2) : (Pair s).right :=
  flowPoint level _ _ _ _ .zero ⟨plane r y, plane_mem_upper hr hy⟩

/-- The point of the lower cell with the coordinate `y`. -/
noncomputable def lower (s : ℝ) {y : ℝ} (hy : |y| ≤ 1 / 2) : (Pair s).right :=
  flowPoint level _ _ _ _ .one ⟨plane 0 y, plane_mem_lower hy⟩

/-- The lower cell is glued to two arcs of the boundary of the upper cell: to the one around `-1` by
the identity, and to the one around `1` by the multiplication with `s`. -/
theorem upper_eq_lower (s : ℝ) {b : ℝ} (hb : |b| ≤ 1 / 2) :
    (∀ h : |-1 + b| ≤ 2, upper s ⟨le_rfl, zero_le_two⟩ h = lower s hb) ∧
      ∀ h : |1 + b * s| ≤ 2, upper s ⟨le_rfl, zero_le_two⟩ h = lower s hb := by
  have key : ∀ (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) {y : ℝ} (hy : |y| ≤ 2),
      value (-1) 1 f + b * value 1 s f = y →
        upper s ⟨le_rfl, zero_le_two⟩ hy = lower s hb := by
    rintro f y hy rfl
    refine Quot.sound (.inl ⟨.zero, .one, _, _, ⟨Nat.zero_lt_one, f, fun κ => ?_⟩, rfl, rfl⟩)
    rw [if_pos ⟨Nat.zero_le _, κ.level.2⟩]
    exact congrArg (fun v : FlowSpace fun _ : Fin 1 => 1 => v κ)
      (tube_pair s f fun k => plane 0 b (.inr k)).symm
  exact ⟨fun h => key .left h (by simp [value]), fun h => key .right h rfl⟩

/-- The endpoints of the lower cell are the base point. -/
theorem lower_eq_pt (s : ℝ) {b : ℝ} (hb : |b| = 1 / 2) : lower s hb.le = (Pair s).pt := by
  refine Quot.sound (.inr ⟨.one, _, fun h => ?_, fun y c h => absurd h.1 (Nat.not_lt_zero _), rfl,
    rfl⟩)
  have h1 := (h 0).2 0
  have hi : ¬ ((0 : Fin 1) : ℕ) < level .one := Nat.not_lt_zero _
  rw [if_neg hi] at h1
  exact absurd hb h1.ne

/-- The other points of the boundary of the upper cell are the base point. -/
theorem upper_eq_pt (s : ℝ) {r y : ℝ} (hr : 0 ≤ r ∧ r ≤ 2) (hy : |y| ≤ 2)
    (h : r = 0 ∨ r = 2 ∨ |y| = 2)
    (h' : r ≠ 0 ∨ ∀ b, |b| ≤ 1 / 2 → y ≠ -1 + b ∧ y ≠ 1 + b * s) :
    upper s hr hy = (Pair s).pt := by
  have hi : ((0 : Fin 1) : ℕ) < level .zero := Nat.zero_lt_one
  refine Quot.sound (.inr ⟨.zero, _, fun hint => ?_, ?_, rfl, rfl⟩)
  · have h1 := hint 0
    rw [if_pos hi, if_pos hi] at h1
    rcases h with h | h | h
    · exact absurd h h1.1.1.ne'
    · exact absurd h h1.1.2.ne
    · exact absurd h (h1.2 0).ne
  · rintro z c ⟨hlt, f, hf⟩
    cases z with
    | zero => exact absurd hlt (lt_irrefl _)
    | one =>
      have hf' : plane r y = (pair s).tube f fun k => c.1 (.inr k) := by
        ext κ
        exact (hf κ).trans (if_pos ⟨Nat.zero_le _, κ.level.2⟩)
      rw [tube_pair, plane_inj] at hf'
      have hc : |c.1 (.inr ⟨0, 0⟩)| ≤ 1 / 2 := by
        have h1 := (c.2 0).2 0
        have hi : ¬ ((0 : Fin 1) : ℕ) < level .one := Nat.not_lt_zero _
        rwa [if_neg hi] at h1
      rcases h' with h' | h'
      · exact h' hf'.1
      · rcases f with _ | _
        · exact (h' _ hc).1 (by rw [hf'.2]; simp [value])
        · exact (h' _ hc).2 hf'.2

/-- The interior points of the lower cell are different from each other and from the base point. -/
theorem lower_ne {s : ℝ} (hs : s * s = 1) {b : ℝ} (hb : |b| < 1 / 2) :
    lower s hb.le ≠ (Pair s).pt ∧
      ∀ {b' : ℝ} (hb' : |b'| < 1 / 2), lower s hb.le = lower s hb'.le → b = b' := by
  have key : ∀ {y : ℝ} (hy : |y| < 1 / 2), plane 0 y ∈ (thickening hs).interior (level .one) := by
    intro y hy i
    have hi : ¬ (i : ℕ) < level .one := Nat.not_lt_zero _
    rw [if_neg hi, if_neg hi]
    exact ⟨rfl, fun _ => hy⟩
  refine ⟨FlowFraming.Thickening.point_ne_pt (T := thickening hs) (x := .one)
    (a := ⟨_, plane_mem_lower hb.le⟩) (key hb), fun {b'} hb' h => ?_⟩
  have h1 := FlowFraming.Thickening.eq_of_point_eq_point (T := thickening hs) (x := .one)
    (y := .one) (a := ⟨_, plane_mem_lower hb.le⟩) (b := ⟨_, plane_mem_lower hb'.le⟩) (key hb)
    (key hb') h
  have h2 := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h1).2)
  exact (plane_inj.1 h2).2

/-- Two continuous functions on the line that agree modulo `1` have the same differences. -/
theorem sub_eq_sub {h c : ℝ → ℝ} (hh : Continuous h) (hc : Continuous c)
    (e : ∀ y, (h y : AddCircle (1 : ℝ)) = c y) (a b : ℝ) : h b - h a = c b - c a := by
  have h1 := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq hh
    (hc.add_const (h a - c a)) (funext fun y => ?_) a (by ring)
  · rw [h1]
    ring
  · change (h y : AddCircle (1 : ℝ)) = ((c y + (h a - c a) : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, AddCircle.coe_sub, e a, sub_self, add_zero, e y]

/-- The number in the interval `[-1/2, 1/2]` next to `t`. -/
noncomputable def clamp (t : ℝ) : ℝ :=
  max (-(1 / 2)) (min (1 / 2) t)

theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

theorem clamp_eq_self {t : ℝ} (h : |t| ≤ 1 / 2) : clamp t = t := by
  rw [clamp, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem clamp_eq_neg_half {t : ℝ} (h : t ≤ -(1 / 2)) : clamp t = -(1 / 2) := by
  rw [clamp, min_eq_right (by linarith), max_eq_left h]

theorem clamp_eq_half {t : ℝ} (h : 1 / 2 ≤ t) : clamp t = 1 / 2 := by
  rw [clamp, min_eq_left h, max_eq_right (by norm_num)]

theorem coe_neg_half : ((-(1 / 2) : ℝ) : AddCircle (1 : ℝ)) = (1 / 2 : ℝ) := by
  have h := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2))
  rw [← h]
  norm_num

/-- The point of the upper cell next to the point with the coordinates `r` and `y`. -/
noncomputable def near (s : ℝ) (v : ℝ × ℝ) : (Pair s).right :=
  upper s (r := max 0 (min 2 v.1)) (y := max (-2) (min 2 v.2))
    ⟨le_max_left _ _, max_le zero_le_two (min_le_left _ _)⟩
    (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)

theorem continuous_near (s : ℝ) : Continuous (near s) := by
  refine continuous_quot_mk.comp (continuous_inr.comp (continuous_sigmaMk.comp
    (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)) _)))
  rintro (_ | _)
  · change Continuous fun v : ℝ × ℝ => max 0 (min 2 v.1)
    fun_prop
  · change Continuous fun v : ℝ × ℝ => max (-2) (min 2 v.2)
    fun_prop

theorem near_eq (s : ℝ) {r y : ℝ} (hr : 0 ≤ r ∧ r ≤ 2) (hy : |y| ≤ 2) :
    near s (r, y) = upper s hr hy := by
  have h1 : max 0 (min 2 r) = r := by rw [min_eq_right hr.2, max_eq_right hr.1]
  have h2 : max (-2) (min 2 y) = y := by
    rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
  simp only [near, h1, h2]

/-- A map of the cells to the circle that is the identity on the lower cell. -/
noncomputable def toCircle : FlowCells level (1 / 2) 2 (fun _ : Fin 1 => 1) → AddCircle (1 : ℝ)
  | .inl _ => (1 / 2 : ℝ)
  | .inr ⟨.zero, a⟩ => (clamp (1 - max |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))) : ℝ)
  | .inr ⟨.one, a⟩ => (a.1 (.inr ⟨0, 0⟩) : ℝ)

theorem continuous_toCircle : Continuous toCircle := by
  have hc : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) := continuous_quot_mk
  refine continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun x => ?_⟩
  cases x with
  | zero => exact hc.comp (continuous_clamp.comp (by fun_prop))
  | one => exact hc.comp (by fun_prop)

theorem toCircle_eq_of_rel (c c' : FlowCells level (1 / 2) 2 fun _ : Fin 1 => 1)
    (h : FlowRel level (flowTube (fun _ _ f => plane 0 (value (-1) 1 f))
      fun _ _ f _ => plane 0 (value 1 (-1) f)) (1 / 2) 2 c c') : toCircle c = toCircle c' := by
  have hone : ∀ a : FlowSpace.cell (fun _ : Fin 1 => 1) (1 / 2) 2 (level .one),
      |a.1 (.inr ⟨0, 0⟩)| ≤ 1 / 2 := fun a => (a.2 0).2 0
  rcases h with ⟨x, y, a, b, ⟨hlt, f, hf⟩, rfl, rfl⟩ | ⟨x, a, ha, h, rfl, rfl⟩
  · have key : ∀ (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one)
        (a : FlowSpace.cell (fun _ : Fin 1 => 1) (1 / 2) 2 (level .zero))
        (b : FlowSpace.cell (fun _ : Fin 1 => 1) (1 / 2) 2 (level .one)),
        a.1 = plane 0 (value (-1) 1 f + b.1 (.inr ⟨0, 0⟩) * value 1 (-1) f) →
          toCircle (.inr ⟨.zero, a⟩) = toCircle (.inr ⟨.one, b⟩) := by
      intro f a b hab
      have h1 := abs_le.1 (hone b)
      have h2 : |a.1 (.inr ⟨0, 0⟩)| = 1 - b.1 (.inr ⟨0, 0⟩) := by
        rw [hab]
        rcases f with _ | _
        · change |-1 + b.1 (.inr ⟨0, 0⟩) * 1| = _
          rw [mul_one, abs_of_nonpos (by linarith)]
          ring
        · change |1 + b.1 (.inr ⟨0, 0⟩) * -1| = _
          rw [mul_neg_one, abs_of_nonneg (by linarith)]
          ring
      have h3 : a.1 (.inl 0) = 0 := by rw [hab]; rfl
      change ((clamp (1 - max |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))) : ℝ) : AddCircle (1 : ℝ)) = _
      rw [h2, h3, max_eq_left (by linarith), sub_sub_cancel, clamp_eq_self (hone b)]
      rfl
    have key' : ∀ (f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one) (κ),
        (if level .one ≤ FlowCoordinate.level κ ∧ FlowCoordinate.level κ < level .zero then
          (pair (-1)).tube f (fun k => b.1 (.inr k)) κ else b.1 κ) =
          plane 0 (value (-1) 1 f + b.1 (.inr ⟨0, 0⟩) * value 1 (-1) f) κ := fun f κ => by
      rw [if_pos ⟨Nat.zero_le _, κ.level.2⟩, tube_pair]
    rcases f with _ | _ | _
    · exact key .left a b (by ext κ; exact (hf κ).trans (key' .left κ))
    · exact key .right a b (by ext κ; exact (hf κ).trans (key' .right κ))
    · exact absurd hlt (lt_irrefl _)
  · cases x with
    | zero =>
      have hi : ((0 : Fin 1) : ℕ) < level .zero := Nat.zero_lt_one
      change ((clamp (1 - max |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))) : ℝ) : AddCircle (1 : ℝ)) =
        (1 / 2 : ℝ)
      rcases le_or_gt (1 - max |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))) (-(1 / 2)) with h1 | h1
      · rw [clamp_eq_neg_half h1, coe_neg_half]
      rcases le_or_gt (1 / 2) (1 - max |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))) with h2 | h2
      · rw [clamp_eq_half h2]
      have h3 := le_max_left |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))
      have h4 := le_max_right |a.1 (.inr ⟨0, 0⟩)| (a.1 (.inl 0))
      have h5 := (a.2 0).1
      rw [if_pos hi] at h5
      have h6 : a.1 (.inl 0) = 0 := by
        refine le_antisymm (not_lt.1 fun h6 => ha fun i => ?_) h5.1
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [if_pos hi, if_pos hi]
        refine ⟨⟨h6, by linarith⟩, fun k => ?_⟩
        obtain rfl : k = 0 := Subsingleton.elim _ _
        linarith
      rw [h6, max_eq_left (abs_nonneg _)] at h1 h2
      have h7 : ∀ f : WalkingParallelPair.zero ⟶ WalkingParallelPair.one, a.1 (.inr ⟨0, 0⟩) ≠
          value (-1) 1 f + (1 - |a.1 (.inr ⟨0, 0⟩)|) * value 1 (-1) f := fun f h7 =>
        h .one ⟨_, plane_mem_lower (abs_le.2 ⟨h1.le, h2.le⟩)⟩ ⟨Nat.zero_lt_one, f, fun κ => by
          rw [if_pos ⟨Nat.zero_le _, κ.level.2⟩]
          exact congrArg (fun v : FlowSpace fun _ : Fin 1 => 1 => v κ) (((eq_plane a.1).trans
            (plane_inj.2 ⟨h6, h7⟩)).trans (tube_pair (-1) f fun k =>
              plane 0 (1 - |a.1 (.inr ⟨0, 0⟩)|) (.inr k)).symm)⟩
      rcases le_total (a.1 (.inr ⟨0, 0⟩)) 0 with h8 | h8
      · exact absurd (by rw [abs_of_nonpos h8]; simp [value]) (h7 .left)
      · exact absurd (by rw [abs_of_nonneg h8]; simp [value]) (h7 .right)
    | one =>
      change ((a.1 (.inr ⟨0, 0⟩) : ℝ) : AddCircle (1 : ℝ)) = (1 / 2 : ℝ)
      have h1 : |a.1 (.inr ⟨0, 0⟩)| = 1 / 2 := by
        refine le_antisymm (hone a) (not_lt.1 fun h1 => ha fun i => ⟨(a.2 i).1, fun k => ?_⟩)
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain rfl : k = 0 := Subsingleton.elim _ _
        exact h1
      rcases (abs_eq one_half_pos.le).1 h1 with h2 | h2
      · rw [h2]
      · rw [h2, coe_neg_half]

/-- The circle that the lower cell forms is a retract of the space if and only if the two points
have opposite signs: the upper cell is attached by a map of degree `1 + s`. -/
theorem exists_retraction_iff {s : ℝ} (hs : s * s = 1) :
    (∃ f : C((Pair s).right, AddCircle (1 : ℝ)), ∀ (b : ℝ) (hb : |b| ≤ 1 / 2),
      f (lower s hb) = b) ↔ s = -1 := by
  constructor
  · rintro ⟨f, hf⟩
    have hpt : f (Pair s).pt = (1 / 2 : ℝ) := by
      have h1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num [abs_of_pos]
      rw [← lower_eq_pt s h1, hf]
    obtain ⟨e, he⟩ : ∃ e : ℝ, (e : AddCircle (1 : ℝ)) = f (near s (0, 0)) :=
      QuotientAddGroup.mk_surjective _
    obtain ⟨ℓ, -, hℓ⟩ := ((AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
      (f.comp ⟨near s, continuous_near s⟩) (0, 0) e he).exists
    have hℓ' : ∀ v, (ℓ v : AddCircle (1 : ℝ)) = f (near s v) := congrFun hℓ
    -- the other three sides of the upper cell are the base point
    have habs : ∀ b : ℝ, |b| ≤ 1 / 2 → |b * s| ≤ 1 / 2 := by
      intro b hb
      rcases mul_self_eq_one_iff.1 hs with rfl | rfl <;> simpa using hb
    have h1 : ∀ r y : ℝ, |y| = 2 → near s (r, y) = (Pair s).pt := by
      intro r y hy
      have hy' : |max (-2) (min 2 y)| = 2 := by
        rcases (abs_eq zero_le_two).1 hy with rfl | rfl <;> norm_num
      refine upper_eq_pt s _ _ (.inr (.inr hy')) (.inr fun b hb => ?_)
      have h1 := abs_le.1 hb
      have h2 := abs_le.1 (habs b hb)
      constructor <;> rintro h <;> rw [h] at hy' <;>
        rcases (abs_eq zero_le_two).1 hy' with h3 | h3 <;> linarith
    have h2 : ∀ y : ℝ, near s (2, y) = (Pair s).pt := fun y =>
      upper_eq_pt s _ _ (.inr (.inl (by simp))) (.inl (by simp))
    have h3 : ∀ y : ℝ, |y| ≤ 2 → f (near s (0, y)) =
        ((clamp (y + 1) + s * (clamp (y - 1) + 1 / 2) : ℝ) : AddCircle (1 : ℝ)) := by
      intro y hy
      rw [near_eq s ⟨le_rfl, zero_le_two⟩ hy]
      have h0 : ((1 : ℝ) : AddCircle (1 : ℝ)) = 0 := AddCircle.coe_period 1
      by_cases hA : |y + 1| ≤ 1 / 2
      · have h := (upper_eq_lower s hA).1
        simp only [neg_add_cancel_comm_assoc] at h
        rw [h hy, hf, clamp_eq_self hA, clamp_eq_neg_half (by linarith [(abs_le.1 hA).2])]
        simp
      by_cases hB : |y - 1| ≤ 1 / 2
      · have h := (upper_eq_lower s (habs _ hB)).2
        have h4 : 1 + (y - 1) * s * s = y := by rw [mul_assoc, hs]; ring
        simp only [h4] at h
        rw [h hy, hf, clamp_eq_self hB, clamp_eq_half (by linarith [(abs_le.1 hB).1])]
        rcases mul_self_eq_one_iff.1 hs with rfl | rfl
        · rw [show 1 / 2 + 1 * (y - 1 + 1 / 2) = (y - 1) * 1 + 1 by ring, AddCircle.coe_add, h0,
            add_zero]
        · congr 1
          ring
      rw [upper_eq_pt s _ hy (.inl rfl) (.inr fun b hb => ⟨fun h => hA ?_, fun h => hB ?_⟩), hpt]
      · rcases le_or_gt (y + 1) (-(1 / 2)) with h5 | h5
        · rw [clamp_eq_neg_half h5, clamp_eq_neg_half (by linarith), neg_add_cancel, mul_zero,
            add_zero, coe_neg_half]
        · have h6 : 1 / 2 ≤ y + 1 := by
            by_contra h6
            exact hA (abs_le.2 ⟨h5.le, (not_le.1 h6).le⟩)
          rw [clamp_eq_half h6]
          rcases le_or_gt (y - 1) (-(1 / 2)) with h7 | h7
          · rw [clamp_eq_neg_half h7, neg_add_cancel, mul_zero, add_zero]
          · have h8 : 1 / 2 ≤ y - 1 := by
              by_contra h8
              exact hB (abs_le.2 ⟨h7.le, (not_le.1 h8).le⟩)
            rw [clamp_eq_half h8, add_halves, mul_one, AddCircle.coe_add]
            rcases mul_self_eq_one_iff.1 hs with rfl | rfl
            · rw [h0, add_zero]
            · rw [AddCircle.coe_neg, h0, neg_zero, add_zero]
      · rwa [h, neg_add_cancel_comm]
      · rw [h, add_sub_cancel_left]
        exact habs b hb
    have h4 := sub_eq_sub (h := fun r => ℓ (r, -2)) (c := fun _ => 1 / 2) (by fun_prop)
      (by fun_prop) (fun r => by rw [hℓ', h1 r _ (by norm_num), hpt]) 0 2
    have h5 := sub_eq_sub (h := fun y => ℓ (2, y)) (c := fun _ => 1 / 2) (by fun_prop) (by fun_prop)
      (fun y => by rw [hℓ', h2, hpt]) (-2) 2
    have h6 := sub_eq_sub (h := fun r => ℓ (r, 2)) (c := fun _ => 1 / 2) (by fun_prop) (by fun_prop)
      (fun r => by rw [hℓ', h1 r _ (by norm_num), hpt]) 0 2
    have h7 := sub_eq_sub (h := fun y => ℓ (0, max (-2) (min 2 y)))
      (c := fun y => clamp (max (-2) (min 2 y) + 1) + s * (clamp (max (-2) (min 2 y) - 1) + 1 / 2))
      (by fun_prop) (((continuous_clamp.comp (by fun_prop)).add (continuous_const.mul
        ((continuous_clamp.comp (by fun_prop)).add continuous_const))))
      (fun y => by rw [hℓ', h3 _ (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num)
        (min_le_left _ _)⟩)]) (-2) 2
    norm_num [clamp] at h4 h5 h6 h7
    linarith
  · rintro rfl
    exact ⟨⟨Quot.lift toCircle toCircle_eq_of_rel, continuous_quot_lift _ continuous_toCircle⟩,
      fun b hb => rfl⟩

end Pair

end StatementNotions.FlowRealizationSanity
