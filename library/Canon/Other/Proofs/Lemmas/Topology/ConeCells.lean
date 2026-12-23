import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SphereWedgeTopology
import Canon.Other.Proofs.Lemmas.Topology.CellCollapse
import Canon.Other.Proofs.Lemmas.Topology.SphereLoopClasses

/-!
# The cells of the cone of a wedge of spheres

The mapping cone of a based map of a wedge of `p`-spheres is the target with one cell of
dimension `p + 1` for each sphere, the time of the cone being the first coordinate of the cell.
Maps out of the cone are maps of the cells agreeing with the target on the boundaries.

## Main definitions

* `Canon.MappingCone.cell`: the characteristic map of a cell.
* `Canon.MappingCone.descCells`: maps out of the cone from maps of the cells.
* `Canon.MappingCone.cellFold`: all cells read in one collapsed cube.
* `Canon.MappingCone.cellFamily`: the maps moving each cell over itself, fixing the target.
* `Canon.MappingCone.cellCentres`: the centres of the cells.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

namespace MappingCone

open LinkHomology CubeLoop

variable {p : ℕ} {R X : Type} [TopologicalSpace X] {g : C(SphereWedge p R, X)} {x₀ : X}

/-- The cell of a sphere of the wedge: time is the first coordinate. -/
def cell (g : C(SphereWedge p R, X)) (x₀ : X) (r : R) :
    C(Fin (p + 1) → I, MappingCone g SphereWedge.base x₀) :=
  ⟨fun y => ofLine g _ x₀ (SphereWedge.mk r (Fin.tail y), y 0),
    (map_continuous _).comp (((SphereWedge.continuous_mk r).comp
      (continuous_pi fun i => continuous_apply i.succ)).prodMk (continuous_apply 0))⟩

theorem cell_cons (r : R) (τ : I) (w : Fin p → I) :
    cell g x₀ r (Fin.cons τ w) = ofLine g _ x₀ (SphereWedge.mk r w, τ) := by
  simp [cell]

theorem cell_cons_zero (r : R) (w : Fin p → I) :
    cell g x₀ r (Fin.cons 0 w) = ofTarget g _ x₀ (g (SphereWedge.mk r w)) := by
  rw [cell_cons, ofLine_zero]

theorem cell_eq_base (r : R) {y : Fin (p + 1) → I}
    (hy : y 0 = 1 ∨ ∃ i : Fin p, y i.succ = 0 ∨ y i.succ = 1) :
    cell g x₀ r y = ofTarget g _ x₀ x₀ := by
  show ofLine g _ x₀ (SphereWedge.mk r (Fin.tail y), y 0) = _
  rcases hy with h | h
  · rw [h, ofLine_one]
  · rw [SphereWedge.mk_eq_base (p := Fin.tail y) h, ofLine_base]

/-- The boundary of a cell lies in the target. -/
theorem cell_mem_range (r : R) {y : Fin (p + 1) → I} (hy : y ∈ Cube.boundary (Fin (p + 1))) :
    cell g x₀ r y ∈ range (ofTarget g _ x₀) := by
  obtain ⟨i, hi⟩ := hy
  cases i using Fin.cases with
  | zero =>
    rcases hi with h | h
    · exact ⟨_, (cell_cons_zero r (Fin.tail y)).symm.trans
        (congrArg _ (h ▸ Fin.cons_self_tail y))⟩
    · exact ⟨_, (cell_eq_base r (.inl h)).symm⟩
  | succ i => exact ⟨_, (cell_eq_base r (.inr ⟨i, hi⟩)).symm⟩

/-- Every point of the cone lies in a cell or in the target. -/
theorem exists_cell_or_target (z : MappingCone g SphereWedge.base x₀) :
    (∃ r y, z = cell g x₀ r y) ∨ ∃ x, z = ofTarget g _ x₀ x := by
  induction z using MappingCone.induction with
  | line a τ =>
    rcases SphereWedge.exists_mk_or_eq_base a with rfl | ⟨r, w, rfl⟩
    · exact .inr ⟨x₀, ofLine_base τ⟩
    · exact .inl ⟨r, Fin.cons τ w, (cell_cons r τ w).symm⟩
  | target x => exact .inr ⟨x, rfl⟩

section Desc

variable {Z : Type} [TopologicalSpace Z] (hg : g SphereWedge.base = x₀) (f : C(X, Z))
  (h : R → C(Fin (p + 1) → I, Z))
  (h0 : ∀ r w, h r (Fin.cons 0 w) = f (g (SphereWedge.mk r w)))
  (h1 : ∀ r y, (y 0 = 1 ∨ ∃ i : Fin p, y i.succ = 0 ∨ y i.succ = 1) → h r y = f x₀)

/-- The map of the lines of the cone given by maps of the cells. -/
def cellLines : C(SphereWedge p R × I, Z) :=
  ⟨fun q => Quot.lift (Sum.elim (fun z : Σ _ : R, Fin p → I => h z.1 (Fin.cons q.2 z.2))
      fun _ => f x₀) (by
        rintro _ _ ⟨z, rfl, rfl, i, hi⟩
        exact h1 z.1 _ (.inr ⟨i, by simpa using hi⟩)) q.1,
    by
      refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
      refine (Continuous.comp (g := Sum.elim
        (fun q : (Σ _ : R, Fin p → I) × I => h q.1.1 (Fin.cons q.2 q.1.2))
        fun _ : PUnit.{1} × I => f x₀) (f := Homeomorph.sumProdDistrib)
        (continuous_sumElim.2 ⟨?_, continuous_const⟩)
        Homeomorph.sumProdDistrib.continuous).congr fun q => ?_
      · exact (Continuous.comp (g := fun q : Σ _ : R, (Fin p → I) × I =>
            h q.1 (Fin.cons q.2.2 q.2.1)) (f := Homeomorph.sigmaProdDistrib)
          (continuous_sigma fun r => (h r).continuous.comp
            (Continuous.finCons (A := fun _ : Fin (p + 1) => I) continuous_snd continuous_fst))
          Homeomorph.sigmaProdDistrib.continuous)
      · rcases q with ⟨z | z, τ⟩ <;> rfl⟩

/-- A map out of the cone given by maps of the cells agreeing with a map of the target. -/
def descCells : C(MappingCone g SphereWedge.base x₀, Z) :=
  MappingCone.desc f (cellLines f h h1)
    (fun a => by
      rcases SphereWedge.exists_mk_or_eq_base a with rfl | ⟨r, w, rfl⟩
      · exact (congrArg f hg).symm
      · exact h0 r w)
    (fun a => by
      rcases SphereWedge.exists_mk_or_eq_base a with rfl | ⟨r, w, rfl⟩
      · rfl
      · exact h1 r _ (.inl rfl))
    fun _ => rfl

theorem descCells_target (x : X) : descCells hg f h h0 h1 (ofTarget g _ x₀ x) = f x := rfl

theorem descCells_cell (r : R) (y : Fin (p + 1) → I) :
    descCells hg f h h0 h1 (cell g x₀ r y) = h r y := by
  show h r (Fin.cons (y 0) (Fin.tail y)) = h r y
  rw [Fin.cons_self_tail]

end Desc

variable (hg : g SphereWedge.base = x₀)

/-- All cells read in one collapsed cube, the target going to the base point. -/
def cellFold : C(MappingCone g SphereWedge.base x₀, SphereWedge (p + 1) Unit) :=
  descCells hg (ContinuousMap.const _ SphereWedge.base)
    (fun _ => ⟨SphereWedge.mk (), SphereWedge.continuous_mk ()⟩)
    (fun _ _ => SphereWedge.mk_eq_base ⟨0, .inl rfl⟩)
    fun _ _ hy => SphereWedge.mk_eq_base
      (hy.elim (fun h => ⟨0, .inr h⟩) fun ⟨i, hi⟩ => ⟨i.succ, hi⟩)

theorem cellFold_cell (r : R) (y : Fin (p + 1) → I) :
    cellFold hg (cell g x₀ r y) = SphereWedge.mk () y :=
  descCells_cell ..

theorem cellCollapse_cell_self (r : R) (y : Fin (p + 1) → I) :
    cellCollapse g x₀ r (cell g x₀ r y) = SphereWedge.mk () y :=
  (cellCollapse_ofLine_self g x₀ r _ _).trans
    (congrArg (SphereWedge.mk ()) (Fin.cons_self_tail y))

theorem cellCollapse_cell_of_ne {r s : R} (hs : s ≠ r) (y : Fin (p + 1) → I) :
    cellCollapse g x₀ r (cell g x₀ s y) = SphereWedge.base :=
  cellCollapse_ofLine_of_ne g x₀ hs _ _

/-- The centres of the cells. -/
def cellCentres : Set (MappingCone g SphereWedge.base x₀) :=
  {z | centreDistance (p + 1) (cellFold hg z) = 0}

theorem target_notMem_cellCentres (x : X) : ofTarget g _ x₀ x ∉ cellCentres hg := fun h => by
  have h' : (1 / 2 : ℝ) = 0 := h
  norm_num at h'

theorem cell_mem_cellCentres_iff (r : R) (y : Fin (p + 1) → I) :
    cell g x₀ r y ∈ cellCentres hg ↔ ∀ i, (y i : ℝ) = 1 / 2 := by
  show centreDistance (p + 1) (cellFold hg _) = 0 ↔ _
  rw [cellFold_cell, centreDistance_mk, norm_eq_zero, funext_iff]
  simp [sub_eq_zero]

/-- The coordinates of a point of the cube about the centre. -/
def cubeOffset (n : ℕ) : C(Fin n → I, Fin n → ℝ) :=
  ⟨fun y i => (y i : ℝ) - 1 / 2, by fun_prop⟩

theorem norm_cubeOffset_le {n : ℕ} (y : Fin n → I) : ‖cubeOffset n y‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => abs_cube_sub_le (y i)

theorem norm_cubeOffset_boundary {n : ℕ} {y : Fin n → I} (hy : y ∈ Cube.boundary (Fin n)) :
    ‖cubeOffset n y‖ = 1 / 2 := by
  refine (norm_cubeOffset_le y).antisymm ?_
  obtain ⟨i, hi⟩ := hy
  refine le_trans ?_ (norm_le_pi_norm (cubeOffset n y) i)
  rcases hi with h | h <;> norm_num [cubeOffset, h]

theorem toUnitCube_cubeOffset {n : ℕ} (y : Fin n → I) :
    toUnitCube n (fun i => cubeOffset n y i + 1 / 2) = y :=
  funext fun i => by
    show projIcc (0 : ℝ) 1 zero_le_one ((y i : ℝ) - 1 / 2 + 1 / 2) = y i
    rw [sub_add_cancel, projIcc_val]

theorem mem_boundary_of_zero {n : ℕ} (w : Fin n → I) :
    (Fin.cons 0 w : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) :=
  ⟨0, .inl rfl⟩

theorem mem_boundary_of_side {n : ℕ} {y : Fin (n + 1) → I}
    (hy : y 0 = 1 ∨ ∃ i : Fin n, y i.succ = 0 ∨ y i.succ = 1) : y ∈ Cube.boundary (Fin (n + 1)) :=
  hy.elim (fun h => ⟨0, .inr h⟩) fun ⟨i, hi⟩ => ⟨i.succ, hi⟩

variable {P : Type} [TopologicalSpace P] [LocallyCompactSpace P]

/-- The point of a cell with given coordinates about the centre, moved by a family. -/
def movedCell (φ : C(P × (Fin (p + 1) → ℝ), Fin (p + 1) → ℝ)) (r : R) :
    C((Fin (p + 1) → I) × P, MappingCone g SphereWedge.base x₀) :=
  (cell g x₀ r).comp ((toUnitCube (p + 1)).comp
    ⟨fun a i => φ (a.2, cubeOffset (p + 1) a.1) i + 1 / 2, continuous_pi fun i =>
      ((continuous_apply i).comp ((map_continuous φ).comp (continuous_snd.prodMk
        ((map_continuous (cubeOffset (p + 1))).comp continuous_fst)))).add continuous_const⟩)

omit [LocallyCompactSpace P] in
theorem movedCell_of_fixed (φ : C(P × (Fin (p + 1) → ℝ), Fin (p + 1) → ℝ)) (r : R) (s : P)
    {y : Fin (p + 1) → I} (h : φ (s, cubeOffset (p + 1) y) = cubeOffset (p + 1) y) :
    movedCell (g := g) (x₀ := x₀) φ r (y, s) = cell g x₀ r y := by
  show cell g x₀ r (toUnitCube (p + 1) fun i => φ (s, cubeOffset (p + 1) y) i + 1 / 2) = _
  rw [h, toUnitCube_cubeOffset]

variable (φ : C(P × (Fin (p + 1) → ℝ), Fin (p + 1) → ℝ))
  (hφ : ∀ s v, ‖v‖ = 1 / 2 → φ (s, v) = v)

/-- The family of maps of the cone moving each cell over itself by one family fixing the
boundary, and fixing the target. -/
def cellFamily : C(MappingCone g SphereWedge.base x₀ × P, MappingCone g SphereWedge.base x₀) :=
  (descCells hg (Z := C(P, MappingCone g SphereWedge.base x₀))
    (ContinuousMap.curry ((ofTarget g _ x₀).comp ⟨Prod.fst, continuous_fst⟩))
    (fun r => (movedCell φ r).curry)
    (fun r w => ContinuousMap.ext fun s =>
      (movedCell_of_fixed φ r s (hφ s _ (norm_cubeOffset_boundary (mem_boundary_of_zero w)))).trans
        (cell_cons_zero r w))
    fun r _ hy => ContinuousMap.ext fun s =>
      (movedCell_of_fixed φ r s (hφ s _ (norm_cubeOffset_boundary (mem_boundary_of_side hy)))).trans
        (cell_eq_base r hy)).uncurry

theorem cellFamily_target (x : X) (s : P) :
    cellFamily hg φ hφ (ofTarget g _ x₀ x, s) = ofTarget g _ x₀ x := rfl

theorem cellFamily_cell (r : R) (y : Fin (p + 1) → I) (s : P) :
    cellFamily hg φ hφ (cell g x₀ r y, s) = movedCell φ r (y, s) := by
  rw [cellFamily, ContinuousMap.uncurry_apply, Function.uncurry_apply_pair, descCells_cell]
  rfl

/-- A family that is the identity at a parameter gives the identity there. -/
theorem cellFamily_eq_self {s : P} (hs : ∀ v, ‖v‖ ≤ 1 / 2 → φ (s, v) = v)
    (z : MappingCone g SphereWedge.base x₀) : cellFamily hg φ hφ (z, s) = z := by
  rcases exists_cell_or_target z with ⟨r, y, rfl⟩ | ⟨x, rfl⟩
  · rw [cellFamily_cell, movedCell_of_fixed φ r s (hs _ (norm_cubeOffset_le y))]
  · rfl

include hg in
/-- The part of the target under the inclusion, read back. -/
theorem injective_ofTarget : Function.Injective (ofTarget g SphereWedge.base x₀) := by
  classical
  let back : MappingCone g SphereWedge.base x₀ → Option X :=
    Quot.lift (Sum.elim
      (fun a => if a.2 = 0 then some (g a.1)
        else if a.2 = 1 ∨ a.1 = SphereWedge.base then some x₀ else none) some) (by
      rintro _ _ ⟨a, τ, rfl, ⟨rfl, rfl⟩ | ⟨h, rfl⟩⟩
      · exact if_pos rfl
      · show (if τ = 0 then some (g a) else _) = some x₀
        by_cases hτ : τ = 0
        · subst hτ
          rcases h with h | rfl
          · exact absurd (congrArg Subtype.val h) (by norm_num)
          · rw [if_pos rfl, hg]
        · rw [if_neg hτ, if_pos h])
  exact fun x y e => Option.some_injective X (congrArg back e)

include hg in
/-- The target is a closed subspace of the cone. -/
theorem isClosedEmbedding_ofTarget :
    Topology.IsClosedEmbedding (ofTarget g SphereWedge.base x₀) := by
  refine .of_continuous_injective_isClosedMap (map_continuous _) (injective_ofTarget hg)
    fun C hC => ?_
  have := SphereWedge.t2Space (k := p) (X := R)
  refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
  have hinj := injective_ofTarget hg
  rw [isClosed_sum_iff]
  refine ⟨?_, ?_⟩
  · have key : Sum.inl ⁻¹' (Quot.mk (coneRel g SphereWedge.base x₀) ⁻¹'
        (ofTarget g SphereWedge.base x₀ '' C)) =
        {a : SphereWedge p R × I | a.2 = 0} ∩ (g ∘ Prod.fst) ⁻¹' C ∪
          ({a : SphereWedge p R × I | a.2 = 1} ∪ Prod.fst ⁻¹' {SphereWedge.base}) ∩
            {_a | x₀ ∈ C} := by
      ext ⟨a, τ⟩
      constructor
      · rintro ⟨x, hx, e⟩
        change ofTarget g _ x₀ x = ofLine g _ x₀ (a, τ) at e
        by_cases hτ : τ = 0
        · subst hτ
          rw [ofLine_zero] at e
          exact .inl ⟨rfl, show g a ∈ C from hinj e ▸ hx⟩
        by_cases h : τ = 1 ∨ a = SphereWedge.base
        · have e' : ofLine g _ x₀ (a, τ) = ofTarget g SphereWedge.base x₀ x₀ := by
            rcases h with rfl | rfl
            exacts [ofLine_one a, ofLine_base τ]
          exact .inr ⟨h, show x₀ ∈ C from hinj (e.trans e') ▸ hx⟩
        · rcases SphereWedge.exists_mk_or_eq_base a with rfl | ⟨r, w, rfl⟩
          · exact absurd (.inr rfl) h
          · have hw : ∀ i, (Fin.cons τ w : Fin (p + 1) → I) i ≠ 0 ∧
                (Fin.cons τ w : Fin (p + 1) → I) i ≠ 1 := fun i => by
              cases i using Fin.cases with
              | zero => exact ⟨by simpa using hτ, fun e' => h (.inl (by simpa using e'))⟩
              | succ i =>
                simp only [Fin.cons_succ]
                exact ⟨fun e' => h (.inr (SphereWedge.mk_eq_base ⟨i, .inl e'⟩)),
                  fun e' => h (.inr (SphereWedge.mk_eq_base ⟨i, .inr e'⟩))⟩
            refine absurd ((congrArg (cellFold hg) e).trans
              (congrArg (cellFold hg) (cell_cons r τ w).symm)) ?_
            rw [cellFold_cell]
            intro e'
            obtain ⟨i, hi⟩ := SphereWedge.mk_eq_base_iff.1
              (e'.symm.trans (descCells_target ..))
            exact hi.elim (hw i).1 (hw i).2
      · rintro (⟨rfl, h⟩ | ⟨h, hx⟩)
        · exact ⟨g a, h, (ofLine_zero a).symm⟩
        · rcases h with rfl | rfl
          exacts [⟨x₀, hx, (ofLine_one a).symm⟩, ⟨x₀, hx, (ofLine_base τ).symm⟩]
    rw [key]
    exact ((isClosed_eq continuous_snd continuous_const).inter
      (hC.preimage ((map_continuous g).comp continuous_fst))).union
        (((isClosed_eq continuous_snd continuous_const).union
          (isClosed_singleton.preimage continuous_fst)).inter isClosed_const)
  · convert hC using 1
    exact preimage_image_eq C hinj

include hg in
/-- A map into the cone with values in the target lifts to the target. -/
theorem exists_lift_target {Y : Type} [TopologicalSpace Y]
    (f : C(Y, MappingCone g SphereWedge.base x₀))
    (hf : ∀ y, f y ∈ range (ofTarget g SphereWedge.base x₀)) :
    ∃ f₀ : C(Y, X), (ofTarget g _ x₀).comp f₀ = f := by
  let e := (isClosedEmbedding_ofTarget hg).isEmbedding.toHomeomorph
  refine ⟨⟨fun y => e.symm ⟨f y, hf y⟩, e.symm.continuous.comp ((map_continuous f).subtype_mk hf)⟩,
    ContinuousMap.ext fun y => congrArg Subtype.val (e.apply_symm_apply ⟨f y, hf y⟩)⟩

end MappingCone

end Canon

end
