import Canon.TangleGeneral.Free.Proofs.Adjoints.PlanarStepPath

/-!
# The map of planar grids given by a normal member

A normal member at level `j + 1` gives a map from planar grids, with their directions read as
those of tangles, to labelled tangles: a grid goes to the member turned by the turn of the grid.
The map is natural because the turn of a grid that misses a band in a lower direction does not
differ from that of a grid meeting both bands, as far as a normal member can see.

## Main definitions

* `TangleGeneral.Free.planarTangles`: the map of multi-simplicial spaces.

## Main results

* `TangleGeneral.Free.π₀_mk_planarTangles_bandStep`: the step falling in the sense of the
  orientation goes to the member, up to a path.
-/

open CategoryTheory Opposite Set Simplicial Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Labels (labelModel)
open scoped unitInterval
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {j r : ℕ} {ε : ℝ}

/-- The turns of a restricted planar grid and of the grid restricted have the same times as far as
a normal member sees. -/
theorem normalRel_timeMap_turn_reindex {a b : SimplexCategory} {K K' : Fin (r + 2 + j) → ℕ}
    (P : PlanarGrid j r K b.len) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (u : a ⟶ b)
    {x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex a.len}
    (hx : x ∈ (P.reindex g u).grid.box) :
    NormalRel (j + 1) (((P.reindex g u).turn ε).timeMap x)
      (((P.turn ε).comap u).timeMap x) := by
  refine ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, PlanarTurn.timeMap_mem_Ioo i⟩, fun i hi ↦ ?_⟩
  rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
  · left
    rw [PlanarTurn.timeMap_of_lt hlt, PlanarTurn.timeMap_of_lt hlt]
  by_cases h : MeetsBothBands (P.reindex g u).grid
  · left
    obtain rfl : i = planarFst j r := Fin.ext heq
    rw [PlanarTurn.timeMap_planarFst, PlanarTurn.timeMap_planarFst]
    simp only [PlanarTurn.comap, PlanarGrid.turn, dif_pos h,
      dif_pos (MeetsBands.of_reindex P.banded le_rfl h)]
    rfl
  · obtain ⟨m, hm, hm'⟩ :=
      PlanarGrid.exists_le_quarter_of_not_meetsBands (P.reindex g u).banded le_rfl h x hx
    refine Or.inr ⟨m, Fin.le_def.2 (by omega), ?_⟩
    rw [PlanarTurn.timeMap_of_lt hm, PlanarTurn.timeMap_of_lt hm]
    rcases hm' with h' | h'
    · exact Or.inl ⟨bandClamp_le (by linarith), bandClamp_le (by linarith)⟩
    · exact Or.inr ⟨le_bandClamp (by linarith), le_bandClamp (by linarith)⟩

/-- The faded turns of a restricted planar grid and of the grid restricted turn vectors alike. -/
theorem unturn_fadeTurn_reindex {a b : SimplexCategory} {K K' : Fin (r + 2 + j) → ℕ}
    (P : PlanarGrid j r K b.len) (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) (u : a ⟶ b)
    {x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex a.len}
    (hx : x ∈ (P.reindex g u).grid.box) (τ : I) (v : Ambient (r + 2 + j)) :
    (fadeTurn ((P.reindex g u).turn ε) τ).unturn x v =
      (fadeTurn ((P.turn ε).comap u) τ).unturn x v := by
  by_cases h : MeetsBothBands (P.reindex g u).grid
  · simp only [PlanarGrid.turn, dif_pos h, dif_pos (MeetsBands.of_reindex P.banded le_rfl h),
      PlanarTurn.comap]
    rfl
  · obtain ⟨m, hm, hm'⟩ :=
      PlanarGrid.exists_le_quarter_of_not_meetsBands (P.reindex g u).banded le_rfl h x hx
    have h0 := lowerWeight_eq_zero (x := (x.1, Canon.TopologicalSimplex.map u x.2)) hm hm'
    rw [unturn_fadeTurn_of_zero (by simp [PlanarGrid.turn, dif_neg h, PlanarTurn.product])
      (by simp [PlanarGrid.turn, dif_neg h, PlanarTurn.product]), unturn_fadeTurn_of_zero]
    all_goals
      by_cases h' : MeetsBothBands P.grid
      · simp [PlanarTurn.comap, PlanarGrid.turn, dif_pos h', PlanarProfile.turn, h0]
      · simp [PlanarTurn.comap, PlanarGrid.turn, dif_neg h', PlanarTurn.product]

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' K'' : Fin (k + n) → ℕ} {μ : TangMember π K} (h : r + 2 + j = k + n)

/-- A normal member turned by the turn of a planar grid is a family. -/
theorem isTangFamily_turnedMember_turn (hε : ε * ε = 1) (hμ : IsNormalMember (j + 1) μ) {l : ℕ}
    (P : PlanarGrid j r (fun i ↦ K' (Fin.cast h i)) l) :
    IsTangFamily (turnedMember h (P.turn ε) P.grid μ) :=
  isTangFamily_changeMember
    (hμ.isMember.comp (ContinuousMap.const _ (default : Canon.TopologicalSimplex 0)))
    (isMemberChange_turn h hμ (P.isTurnOn_turn hε))

/-- A member turned by the turn of a restricted grid is the member turned by that of the grid,
restricted. -/
theorem turnedMember_reindex (hμ : IsNormalMember (j + 1) μ) {a b : SimplexCategory}
    (P : PlanarGrid j r (fun i ↦ K' (Fin.cast h i)) b.len)
    (g : ∀ i, Fin (K'' i + 1) →o Fin (K' i + 1)) (u : a ⟶ b)
    (s : Canon.TopologicalSimplex a.len) :
    turnedMember h ((P.reindex (fun i ↦ g (Fin.cast h i)) u).turn ε)
        (P.reindex (fun i ↦ g (Fin.cast h i)) u).grid μ s =
      (labelModel π).select g
        (turnedMember h (P.turn ε) P.grid μ (Canon.TopologicalSimplex.map u s)) :=
  (congrFun (turnedMember_congr h hμ
      (fun _ hx ↦ normalRel_timeMap_turn_reindex P (fun i ↦ g (Fin.cast h i)) u hx)
      fun _ hx τ v ↦ unturn_fadeTurn_reindex P (fun i ↦ g (Fin.cast h i)) u hx τ v) s).trans
    (turnedMember_comap h (P.turn ε) P.grid g u μ s)

/-- **The map from planar grids to labelled tangles given by a normal member and an
orientation.** -/
def planarTangles (ε : ℝ) (hε : ε * ε = 1) (hμ : IsNormalMember (j + 1) μ) :
    (planarIndex h).op ⋙ planarGrids j r ⟶ (labelModel π).diagram where
  app d :=
    { app := fun _ ↦ ↾fun P ↦
        ⟨turnedMember h (PlanarGrid.turn ε P) (PlanarGrid.grid P) μ,
          isTangFamily_turnedMember_turn h hε hμ (K' := fun i ↦ (d.unop i).len) P⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun P ↦ Subtype.ext <|
        funext fun s ↦ (turnedMember_reindex h hμ (K' := fun i ↦ (d.unop i).len) P
          (fun _ ↦ OrderHom.id) f.unop s).trans
            ((labelModel π).regrid_self
              (isTangFamily_turnedMember_turn h hε hμ (K' := fun i ↦ (d.unop i).len) P)
              (Canon.TopologicalSimplex.map f.unop s)) }
  naturality d _ u := NatTrans.ext <| funext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦
    Subtype.ext <| funext fun s ↦
      (turnedMember_reindex h hμ (K' := fun i ↦ (d.unop i).len) P
        (fun i ↦ (u.unop i).toOrderHom) (𝟙 L.unop) s).trans
        (congrArg (fun t ↦ (labelModel π).select (fun i ↦ (u.unop i).toOrderHom)
            (turnedMember h (PlanarGrid.turn ε P) (PlanarGrid.grid P) μ t))
          (congrFun (congrArg DFunLike.coe (Canon.TopologicalSimplex.map_id L.unop)) s))

/-- The map of a normal member sends the step falling in the sense of its orientation to the
member, up to a path. -/
theorem π₀_mk_planarTangles_bandStep {v : Fin (k + n) → SimplexCategory}
    {μ : TangMember π fun i ↦ (v i).len} (hμ : IsNormalMember (j + 1) μ)
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → ((planarIndex h).obj v i).len ≠ 0)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hε : -e * -e = 1) :
    SSet.π₀.mk (X := (labelModel π).diagram.obj (op v))
        (((planarTangles h (-e) hε hμ).app (op v)).app (op ⦋0⦌) (bandStep j r hk e he)) =
      SSet.π₀.mk (X := (labelModel π).diagram.obj (op v)) (vertex μ hμ.isMember) := by
  let q := (bandStep j r hk e he).profile
    (meetsBothBands_bandGrid (fun i hi ↦ hk i hi.le) 0)
  refine Eq.trans ?_ (π₀_mk_turnedMember_of_isCrossing h hμ hε hk q
    ⟨fun s t _ ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
    (isTangFamily_turnedMember_turn h hε hμ (K' := fun i ↦ (v i).len)
      (PlanarGrid.ofBandProfile (k := fun i ↦ (v (Fin.cast h i)).len) (fun i hi ↦ hk i hi.le) q)))
  · refine congrArg (fun P ↦ SSet.π₀.mk (X := (labelModel π).diagram.obj (op v))
      (((planarTangles h (-e) hε hμ).app (op v)).app (op ⦋0⦌) P)) ?_
    exact PlanarGrid.ext rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  · show -e * deriv (steepLine e) t ≤ 0
    rw [deriv_steepLine]
    nlinarith [mul_self_nonneg e]
  · show 0 < -e * (steepLine e 0 - 1 / 2)
    rcases he with rfl | rfl <;> norm_num [steepLine]
  · show -e * (steepLine e 1 - 1 / 2) < 0
    rcases he with rfl | rfl <;> norm_num [steepLine]

end TangleGeneral.Free
