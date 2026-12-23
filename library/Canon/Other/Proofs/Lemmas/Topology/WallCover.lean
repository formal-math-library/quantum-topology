import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Group

/-!
# Potentials for walls with labels

A space has finitely many disjoint closed walls, each with a chosen side, and each wall has a
label in a group. A potential along a map is a function to the group which is constant off the
walls and changes by the label across a wall. Potentials are the lifts to a covering of the
space, so maps of simply connected spaces have them and homotopies carry them along.

## Main definitions

* `Canon.WallSystem`: walls with chosen sides;
* `Canon.WallSystem.IsPotential`, `Canon.WallSystem.HasPotential`: potentials along a map.

## Main results

* `Canon.WallSystem.hasPotential_of_simplyConnected`, `Canon.WallSystem.HasPotential.of_homotopy`;
* `Canon.WallSystem.IsPotential.transfer`: passing to other sides and labels of the same walls.
-/

noncomputable section

open Set Filter Topology Bundle
open scoped unitInterval

namespace Canon

/-- Disjoint closed walls in a space, each with a chosen open side: near the wall its other side
is open as well. -/
structure WallSystem (ι X : Type*) [TopologicalSpace X] where
  /-- The walls. -/
  wall : ι → Set X
  /-- The chosen sides. -/
  pos : ι → Set X
  /-- The domains in which the walls have two sides. -/
  nbhd : ι → Set X
  isClosed_wall : ∀ i, IsClosed (wall i)
  disjoint_wall : Pairwise fun i j => Disjoint (wall i) (wall j)
  isOpen_pos : ∀ i, IsOpen (pos i)
  disjoint_pos : ∀ i, Disjoint (wall i) (pos i)
  isOpen_nbhd : ∀ i, IsOpen (nbhd i)
  wall_subset : ∀ i, wall i ⊆ nbhd i
  isOpen_neg : ∀ i, IsOpen (nbhd i \ (wall i ∪ pos i))

namespace WallSystem

variable {ι κ X Y Z W G H : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W] [Group G] [Group H] (w : WallSystem ι X) (a : ι → G)

open scoped Classical in
/-- The label on the chosen side of a wall and one elsewhere. -/
def jump (i : ι) (x : X) : G := if x ∈ w.pos i then a i else 1

theorem jump_of_mem {i : ι} {x : X} (hx : x ∈ w.pos i) : w.jump a i x = a i := if_pos hx

theorem jump_of_notMem {i : ι} {x : X} (hx : x ∉ w.pos i) : w.jump a i x = 1 := if_neg hx

theorem jump_of_mem_wall {i : ι} {x : X} (hx : x ∈ w.wall i) : w.jump a i x = 1 :=
  w.jump_of_notMem a (disjoint_left.1 (w.disjoint_pos i) hx)

theorem jump_map (φ : G →* H) (i : ι) (x : X) : w.jump (φ ∘ a) i x = φ (w.jump a i x) := by
  unfold jump
  split_ifs <;> simp

theorem jump_congr {w' : WallSystem κ Y} {b : κ → G} {i : ι} {k : κ} {x : X} {y : Y}
    (h : x ∈ w.pos i ↔ y ∈ w'.pos k) (hab : a i = b k) : w.jump a i x = w'.jump b k y := by
  classical
  exact if_congr h hab rfl

/-- A function which is locally constant off the walls and which at a wall changes, towards the
chosen side, by the inverse of the label. -/
def IsPotential (f : Z → X) (s : Z → G) : Prop :=
  (∀ z, (∀ i, f z ∉ w.wall i) → ∀ᶠ z' in 𝓝 z, s z' = s z) ∧
    ∀ i z, f z ∈ w.wall i → ∀ᶠ z' in 𝓝 z, s z' * w.jump a i (f z') = s z

/-- There is a potential along the map. -/
def HasPotential (f : Z → X) : Prop := ∃ s, w.IsPotential a f s

variable {w a} {f : Z → X} {s : Z → G}

/-- Potentials are carried back by continuous maps. -/
theorem IsPotential.comp (h : w.IsPotential a f s) {g : W → Z} (hg : Continuous g) :
    w.IsPotential a (f ∘ g) (s ∘ g) :=
  ⟨fun v hv => hg.continuousAt.eventually (h.1 (g v) hv),
    fun i v hv => hg.continuousAt.eventually (h.2 i (g v) hv)⟩

/-- Having a potential is carried back by continuous maps. -/
theorem HasPotential.comp (h : w.HasPotential a f) {g : W → Z} (hg : Continuous g) :
    w.HasPotential a (f ∘ g) :=
  h.elim fun _ hs => ⟨_, hs.comp hg⟩

/-- A homomorphism carries potentials to potentials. -/
theorem IsPotential.map (h : w.IsPotential a f s) (φ : G →* H) :
    w.IsPotential (φ ∘ a) f (φ ∘ s) := by
  refine ⟨fun z hz => (h.1 z hz).mono fun z' e => congrArg φ e,
    fun i z hz => (h.2 i z hz).mono fun z' e => ?_⟩
  rw [jump_map, Function.comp_apply, ← map_mul, e]
  rfl

/-- Walls carried back by a map, with sides which agree near the walls. -/
theorem IsPotential.of_comp {w' : WallSystem ι Y} {j : Y → X}
    (hwall : ∀ i y, y ∈ w'.wall i ↔ j y ∈ w.wall i)
    (hpos : ∀ i, ∀ y ∈ w'.wall i, ∀ᶠ y' in 𝓝 y, (y' ∈ w'.pos i ↔ j y' ∈ w.pos i)) {g : Z → Y}
    (hg : Continuous g) (h : w.IsPotential a (j ∘ g) s) : w'.IsPotential a g s := by
  refine ⟨fun z hz => h.1 z fun i hi => hz i ((hwall i _).2 hi), fun i z hz => ?_⟩
  filter_upwards [h.2 i z ((hwall i _).1 hz), hg.continuousAt.eventually (hpos i _ hz)] with z' e hp
  rwa [show w'.jump a i (g z') = w.jump a i (j (g z')) from w'.jump_congr a hp rfl]

/-- Walls carried back by a map, with sides which agree near the walls: the converse. -/
theorem IsPotential.to_comp {w' : WallSystem ι Y} {j : Y → X}
    (hwall : ∀ i y, y ∈ w'.wall i ↔ j y ∈ w.wall i)
    (hpos : ∀ i, ∀ y ∈ w'.wall i, ∀ᶠ y' in 𝓝 y, (y' ∈ w'.pos i ↔ j y' ∈ w.pos i)) {g : Z → Y}
    (hg : Continuous g) (h : w'.IsPotential a g s) : w.IsPotential a (j ∘ g) s := by
  refine ⟨fun z hz => h.1 z fun i hi => hz i ((hwall i _).1 hi), fun i z hz => ?_⟩
  filter_upwards [h.2 i z ((hwall i _).2 hz),
    hg.continuousAt.eventually (hpos i _ ((hwall i _).2 hz))] with z' e hp
  rwa [Function.comp_apply, show w.jump a i (j (g z')) = w'.jump a i (g z') from
    w.jump_congr a hp.symm rfl]

/-- Walls with the label one may be added or left out. -/
theorem isPotential_reindex_iff {w' : WallSystem κ X} {b : κ → G} {r : ι → κ}
    (hwall : ∀ i, w'.wall (r i) = w.wall i) (hpos : ∀ i, w'.pos (r i) = w.pos i)
    (hb : ∀ i, b (r i) = a i) (hb' : ∀ k, (∀ i, r i ≠ k) → b k = 1) :
    w'.IsPotential b f s ↔ w.IsPotential a f s := by
  have hj : ∀ i x, w'.jump b (r i) x = w.jump a i x := fun i x =>
    w'.jump_congr b (by rw [hpos]) (hb i)
  have hone : ∀ k, (∀ i, r i ≠ k) → ∀ x, w'.jump b k x = 1 := fun k hk x => by
    unfold jump
    simp only [hb' k hk, ite_self]
  constructor
  · refine fun h => ⟨fun z hz => ?_, fun i z hz => ?_⟩
    · by_cases hk : ∃ k, f z ∈ w'.wall k
      · obtain ⟨k, hk⟩ := hk
        have hr : ∀ i, r i ≠ k := fun i e => hz i (hwall i ▸ e ▸ hk)
        simpa only [hone k hr, mul_one] using h.2 k z hk
      · exact h.1 z fun k hk' => hk ⟨k, hk'⟩
    · simpa only [hj] using h.2 (r i) z (by rwa [hwall])
  · refine fun h => ⟨fun z hz => h.1 z fun i hi => hz (r i) (by rwa [hwall]), fun k z hz => ?_⟩
    by_cases hk : ∃ i, r i = k
    · obtain ⟨i, rfl⟩ := hk
      simpa only [hj] using h.2 i z (hwall i ▸ hz)
    · push Not at hk
      refine (h.1 z fun i hi => ?_).mono fun z' e => by rw [hone k hk, mul_one, e]
      exact disjoint_left.1 (w'.disjoint_wall (hk i)) (hwall i ▸ hi) hz

/-- Other sides and labels of the same walls: a factor which off the walls is locally constant
and at a wall makes up for the change of labels carries potentials over. -/
theorem IsPotential.transfer (h : w.IsPotential a f s) {w' : WallSystem ι X} {b : ι → G}
    (hwall : ∀ i, w'.wall i = w.wall i) {u : X → G}
    (hu : ∀ x, (∀ i, x ∉ w.wall i) → ∀ᶠ x' in 𝓝 x, u x' = u x)
    (hjump : ∀ i, ∀ x ∈ w.wall i,
      ∀ᶠ x' in 𝓝 x, (w.jump a i x')⁻¹ * u x' * w'.jump b i x' = u x)
    (hf : Continuous f) : w'.IsPotential b f fun z => s z * u (f z) := by
  refine ⟨fun z hz => ?_, fun i z hz => ?_⟩
  · have hz' : ∀ i, f z ∉ w.wall i := fun i => hwall i ▸ hz i
    filter_upwards [h.1 z hz', hf.continuousAt.eventually (hu _ hz')] with z' e e'
    rw [e, e']
  · rw [hwall] at hz
    filter_upwards [h.2 i z hz, hf.continuousAt.eventually (hjump i _ hz)] with z' e e'
    rw [← e', ← e]
    group

variable [TopologicalSpace G] [DiscreteTopology G]

section Cover

variable (w) (a)

/-- The charts of the covering: off all walls, and about each wall off the others. -/
def chartSet : Option ι → Set X
  | none => (⋃ i, w.wall i)ᶜ
  | some i => w.nbhd i ∩ ⋂ j ∈ ({i}ᶜ : Set ι), (w.wall j)ᶜ

open scoped Classical in
/-- The chart taken at a point. -/
def chartAt (x : X) : Option ι := if h : ∃ i, x ∈ w.wall i then some h.choose else none

/-- The change from the coordinate off the walls to a chart. -/
def chartJump : Option ι → X → G
  | none, _ => 1
  | some i, x => w.jump a i x

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem chartAt_of_mem {i : ι} {x : X} (hx : x ∈ w.wall i) : w.chartAt x = some i := by
  have h : ∃ j, x ∈ w.wall j := ⟨i, hx⟩
  rw [chartAt, dif_pos h, Option.some_inj]
  by_contra hne
  exact disjoint_left.1 (w.disjoint_wall hne) h.choose_spec hx

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem chartAt_of_notMem {x : X} (hx : ∀ i, x ∉ w.wall i) : w.chartAt x = none :=
  dif_neg fun ⟨i, hi⟩ => hx i hi

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem chartJump_chartAt (x : X) : w.chartJump a (w.chartAt x) x = 1 := by
  by_cases h : ∃ i, x ∈ w.wall i
  · obtain ⟨i, hi⟩ := h
    rw [w.chartAt_of_mem hi]
    exact w.jump_of_mem_wall a hi
  · push Not at h
    rw [w.chartAt_of_notMem h]
    rfl

variable [Finite ι]

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem isOpen_chartSet : ∀ c, IsOpen (w.chartSet c)
  | none => (isClosed_iUnion_of_finite w.isClosed_wall).isOpen_compl
  | some i => (w.isOpen_nbhd i).inter
      ((toFinite _).isOpen_biInter fun j _ => (w.isClosed_wall j).isOpen_compl)

omit [TopologicalSpace G] [DiscreteTopology G] [Finite ι] in
/-- Off its wall the jump is locally constant. -/
theorem eventually_jump_eq {i : ι} {x : X} (hx : x ∈ w.nbhd i) (hw : x ∉ w.wall i) :
    ∀ᶠ x' in 𝓝 x, w.jump a i x' = w.jump a i x := by
  by_cases hp : x ∈ w.pos i
  · filter_upwards [(w.isOpen_pos i).mem_nhds hp] with x' hx'
    rw [w.jump_of_mem a hx', w.jump_of_mem a hp]
  · filter_upwards [(w.isOpen_neg i).mem_nhds ⟨hx, by simp [hw, hp]⟩] with x' hx'
    rw [w.jump_of_notMem a (fun h => hx'.2 (.inr h)), w.jump_of_notMem a hp]

omit [TopologicalSpace G] [DiscreteTopology G] [Finite ι] in
theorem eventually_chartJump_eq {c d : Option ι} (hcd : c ≠ d) {x : X}
    (hx : x ∈ w.chartSet c ∩ w.chartSet d) :
    ∀ᶠ x' in 𝓝 x, w.chartJump a c x' = w.chartJump a c x := by
  rcases c with _ | i
  · exact Eventually.of_forall fun _ => rfl
  refine w.eventually_jump_eq a hx.1.1 fun hi => ?_
  rcases d with _ | j
  · exact hx.2 (mem_iUnion.2 ⟨i, hi⟩)
  · exact (mem_iInter₂.1 hx.2.2) i (fun h : i = j => hcd (congrArg some h)) hi

/-- The covering of the walls and labels. -/
def bundleCore : FiberBundleCore (Option ι) X G where
  baseSet := w.chartSet
  isOpen_baseSet := w.isOpen_chartSet
  indexAt := w.chartAt
  mem_baseSet_at x := by
    by_cases h : ∃ i, x ∈ w.wall i
    · obtain ⟨i, hi⟩ := h
      rw [w.chartAt_of_mem hi]
      exact ⟨w.wall_subset i hi, mem_iInter₂.2 fun j hj =>
        disjoint_right.1 (w.disjoint_wall hj) hi⟩
    · push Not at h
      rw [w.chartAt_of_notMem h]
      simpa [chartSet] using h
  coordChange c d x v := v * (w.chartJump a c x)⁻¹ * w.chartJump a d x
  coordChange_self c x _ v := by rw [mul_assoc, inv_mul_cancel, mul_one]
  continuousOn_coordChange c d := by
    rintro ⟨x, v⟩ ⟨hx, -⟩
    refine (continuousAt_const (y := v * (w.chartJump a c x)⁻¹ * w.chartJump a d x)).congr ?_
      |>.continuousWithinAt
    have hv : ∀ᶠ p : X × G in 𝓝 (x, v), p.2 = v :=
      (continuous_snd (X := X) (Y := G)).continuousAt.eventually
        (show ∀ᶠ v' in 𝓝 ((x, v) : X × G).2, v' = v by simp [nhds_discrete])
    by_cases hcd : c = d
    · subst hcd
      filter_upwards [hv] with p hp
      rw [mul_assoc, inv_mul_cancel, mul_assoc, inv_mul_cancel, hp]
    · filter_upwards [hv, continuous_fst.continuousAt.eventually
        (w.eventually_chartJump_eq a hcd hx), continuous_fst.continuousAt.eventually
          (w.eventually_chartJump_eq a (Ne.symm hcd) hx.symm)] with p hp h₁ h₂
      rw [hp, h₁, h₂]
  coordChange_comp c d e x _ v := by group

/-- The point of the covering over a point with a given value. -/
def coverPoint (x : X) (g : G) : (w.bundleCore a).TotalSpace := ⟨x, g⟩

omit [DiscreteTopology G] in
theorem localTrivAt_coverPoint (x₀ x : X) (g : G) [DiscreteTopology G] :
    ((w.bundleCore a).localTrivAt x₀ (w.coverPoint a x g)).2 =
      g * w.chartJump a (w.chartAt x₀) x := by
  rw [FiberBundleCore.localTrivAt_snd]
  show g * (w.chartJump a (w.chartAt x) x)⁻¹ * _ = _
  rw [w.chartJump_chartAt, inv_one, mul_one]
  rfl

/-- Potentials are the lifts to the covering. -/
theorem isPotential_iff_continuous (hf : Continuous f) :
    w.IsPotential a f s ↔ Continuous fun z => w.coverPoint a (f z) (s z) := by
  have key : ∀ z, ContinuousAt (fun z => w.coverPoint a (f z) (s z)) z ↔
      ∀ᶠ z' in 𝓝 z, s z' * w.chartJump a (w.chartAt (f z)) (f z') = s z := fun z => by
    rw [FiberBundle.continuousAt_totalSpace]
    refine Iff.trans (and_iff_right hf.continuousAt) ?_
    show ContinuousAt (fun z' =>
      ((w.bundleCore a).localTrivAt (f z) (w.coverPoint a (f z') (s z'))).2) z ↔ _
    simp only [localTrivAt_coverPoint]
    rw [ContinuousAt, nhds_discrete G, tendsto_pure, w.chartJump_chartAt, mul_one]
  rw [continuous_iff_continuousAt, forall_congr' key]
  constructor
  · refine fun h z => ?_
    by_cases hz : ∃ i, f z ∈ w.wall i
    · obtain ⟨i, hi⟩ := hz
      rw [w.chartAt_of_mem hi]
      exact h.2 i z hi
    · push Not at hz
      rw [w.chartAt_of_notMem hz]
      exact (h.1 z hz).mono fun z' e => (mul_one _).trans e
  · refine fun h => ⟨fun z hz => ?_, fun i z hi => ?_⟩
    · have := h z
      rw [w.chartAt_of_notMem hz] at this
      exact this.mono fun z' e => (mul_one _).symm.trans e
    · have := h z
      rwa [w.chartAt_of_mem hi] at this

theorem isCoveringMap_bundleCore :
    IsCoveringMap (TotalSpace.proj : (w.bundleCore a).TotalSpace → X) :=
  FiberBundle.isCoveringMap

/-- A continuous lift is a potential. -/
theorem isPotential_of_lift (F : C(Z, (w.bundleCore a).TotalSpace))
    (hF : TotalSpace.proj ∘ F = f) : w.IsPotential a f fun z => (F z).2 := by
  subst hF
  exact (w.isPotential_iff_continuous a (FiberBundle.continuous_proj G _ |>.comp F.continuous)).2
    F.continuous

end Cover

omit [TopologicalSpace G] [DiscreteTopology G] in
variable (w a) in
/-- A map of a simply connected space has a potential. -/
theorem hasPotential_of_simplyConnected [Finite ι] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (hf : Continuous f) : w.HasPotential a f := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨z₀⟩ : Nonempty Z := inferInstance
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (w.isCoveringMap_bundleCore a).existsUnique_continuousMap_lifts
    ⟨f, hf⟩ z₀ (w.coverPoint a (f z₀) 1) rfl
  exact ⟨_, w.isPotential_of_lift a F hF⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- A homotopy carries potentials along. -/
theorem HasPotential.of_homotopy [Finite ι] {K : I × Z → X} (hK : Continuous K)
    (h : w.HasPotential a fun z => K (0, z)) : w.HasPotential a fun z => K (1, z) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨s, hs⟩ := h
  have hK₀ : Continuous fun z => K (0, z) := hK.comp (Continuous.prodMk_right 0)
  let f₀ : C(Z, (w.bundleCore a).TotalSpace) :=
    ⟨_, (w.isPotential_iff_continuous a hK₀).1 hs⟩
  have h0 : ∀ z, (⟨K, hK⟩ : C(I × Z, X)) (0, z) = TotalSpace.proj (f₀ z) := fun _ => rfl
  let L := (w.isCoveringMap_bundleCore a).liftHomotopy ⟨K, hK⟩ f₀ h0
  refine ⟨_, w.isPotential_of_lift a (L.comp ⟨fun z => (1, z), Continuous.prodMk_right 1⟩) ?_⟩
  funext z
  exact congr_fun ((w.isCoveringMap_bundleCore a).liftHomotopy_lifts ⟨K, hK⟩ f₀ h0) (1, z)

end WallSystem

end Canon
