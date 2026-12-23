import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarCellPath
import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeSet
import Canon.TangleGeneral.Free.Proofs.Adjoints.TurnedMember

/-!
# A normal member turned along a steep step

When the graph of a profile on the grid of bands crosses the window in the sense of the
orientation, the normal member turned by its turn is in the component of the member: the turn is
taken back to one that the member does not see.

## Main results

* `TangleGeneral.Free.π₀_mk_turnedMember_of_isCrossing`: the statement.
-/

open CategoryTheory Opposite Set Simplicial Canon.Bordism
open TangleGeneral.Continuous
open TangleGeneral.Labels (labelModel)
open scoped unitInterval
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {j r l : ℕ} {ε : ℝ}

/-- At the end of the deformation of a profile the new times are unseen by a normal member. -/
theorem normalRel_timeMap_blend {a b : ℕ} {A : IntervalFamily a l} {B : IntervalFamily b l}
    (q : PlanarProfile A B) (φ : C(Canon.TopologicalSimplex l, unitInterval))
    {x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l}
    (hx : ∀ i, x.1 i ∈ Ioo (0 : ℝ) 1) (hφ : (φ x.2 : ℝ) = 1) :
    NormalRel (j + 1) ((q.blend ε φ j r).timeMap x) x.1 := by
  refine ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, hx i⟩, fun i hi ↦ ?_⟩
  have e : (q.blend ε φ j r).timeMap x i = bandClamp (x.1 i) := by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
    · exact PlanarTurn.timeMap_of_lt hlt
    · obtain rfl : i = planarFst j r := Fin.ext heq
      rw [PlanarTurn.timeMap_planarFst]
      simp [PlanarProfile.blend, PlanarProfile.blendTime, hφ, planarPair]
  by_cases hm : x.1 i ∈ Ioo (1 / 3 : ℝ) (2 / 3)
  · exact Or.inl (e.trans (bandClamp_of_mem (by linarith [hm.1]) (by linarith [hm.2])))
  · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm
    refine Or.inr ⟨i, le_rfl, ?_⟩
    rw [e]
    exact hm.imp (fun h ↦ ⟨bandClamp_le h, h⟩) fun h ↦ ⟨le_bandClamp h, h⟩

/-- At the end of the deformation the faded turns turn no vector. -/
theorem unturn_fadeTurn_blend {a b : ℕ} {A : IntervalFamily a l} {B : IntervalFamily b l}
    (q : PlanarProfile A B) (φ : C(Canon.TopologicalSimplex l, unitInterval))
    {x : (Fin (r + 2 + j) → ℝ) × Canon.TopologicalSimplex l} (hφ : (φ x.2 : ℝ) = 1) (τ : I)
    (v : Ambient (r + 2 + j)) : (fadeTurn (q.blend ε φ j r) τ).unturn x v = v := by
  set T := fadeTurn (q.blend ε φ j r) τ
  have hang : T.angle x = 0 := by
    show (1 - (φ x.2 : ℝ)) * _ * _ = 0
    simp [hφ]
  have hs : T.slopeFst x = deriv bandClamp (x.1 (planarFst j r)) ∧ T.slopeSnd x = 0 := by
    obtain ⟨h₁, h₂⟩ := q.slopes_blend ε φ (j := j) (r := r) x
    exact ⟨(show T.slopeFst x = (q.blend ε φ j r).slopeFst x from rfl).trans
        (h₁.trans (by simp [hφ])),
      (show T.slopeSnd x = (q.blend ε φ j r).slopeSnd x from rfl).trans (h₂.trans (by simp [hφ]))⟩
  have hw : T.weight x * deriv bandClamp (x.1 (planarFst j r)) = T.weight x := by
    rcases eq_or_ne (T.weight x) 0 with h0 | h0
    · simp [h0]
    · have h1 : middleWeight (q.blendTime ε φ (planarPair x)) ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul h0)
      have h2 := mem_Ioo_of_middleWeight_ne_zero h1
      rw [PlanarProfile.blendTime] at h2
      simp only [planarPair, hφ, sub_self, zero_mul, one_mul, zero_add] at h2
      obtain ⟨h₃, h₄⟩ := mem_middle_of_bandClamp_mem h2
      rw [deriv_bandClamp_of_mem h₃ h₄, mul_one]
  refine Prod.ext rfl (funext fun i ↦ ?_)
  simp [PlanarTurn.unturn, PlanarTurn.det, PlanarTurn.entryFst, PlanarTurn.entrySnd, hang, hs.1,
    hs.2, hw]
  split_ifs with h₁ h₂ <;> simp_all

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {μ : TangMember π K} (h : r + 2 + j = k + n)

/-- **A normal member turned along a crossing profile** on the grid of bands is in the component
of the member. -/
theorem π₀_mk_turnedMember_of_isCrossing (hμ : IsNormalMember (j + 1) μ) (hε : ε * ε = 1)
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → K (Fin.cast h i) ≠ 0)
    (q : PlanarProfile (bandIntervals (K (Fin.cast h (planarFst j r))) 0)
      (bandIntervals (K (Fin.cast h (planarSnd j r))) 0))
    (hq : q.IsCrossing ε)
    (hv : IsTangFamily (turnedMember h
      ((PlanarGrid.ofBandProfile (k := fun i ↦ K (Fin.cast h i)) (fun i hi ↦ hk i hi.le) q).turn ε)
      (PlanarGrid.ofBandProfile (k := fun i ↦ K (Fin.cast h i)) (fun i hi ↦ hk i hi.le) q).grid
      μ)) :
    SSet.π₀.mk (X := (labelModel π).level K) ⟨_, hv⟩ = SSet.π₀.mk (vertex μ hμ.isMember) := by
  let Q := PlanarGrid.ofBandProfile (k := fun i ↦ K (Fin.cast h i)) (fun i hi ↦ hk i hi.le) q
  let c : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.const _ ⦋0⦌ 0
  let φ : C(Canon.TopologicalSimplex (⦋1⦌ : SimplexCategory).len, unitInterval) :=
    ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩
  let q₁ : PlanarProfile (bandIntervals (K (Fin.cast h (planarFst j r))) 1)
      (bandIntervals (K (Fin.cast h (planarSnd j r))) 1) := q.reindex OrderHom.id OrderHom.id c
  have hT := q₁.isTurnOn_blend (j := j) (r := r) (k := fun i ↦ K (Fin.cast h i)) hε
    (hq.reindex _ _ c) φ hk
  let τ := turnedMember h (q₁.blend ε φ j r) (bandGrid (fun i ↦ K (Fin.cast h i)) 1) μ
  have hτ : IsTangFamily τ := isTangFamily_changeMember
    (hμ.isMember.comp (ContinuousMap.const _ (default : Canon.TopologicalSimplex 0)))
    (isMemberChange_turn h hμ hT)
  have hface : ∀ (i : Fin 2) (s : Canon.TopologicalSimplex 0),
      τ (Canon.TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) =
        turnedMember h ((q₁.blend ε φ j r).comap (SimplexCategory.δ i))
          (bandGrid (fun i ↦ K (Fin.cast h i)) 0) μ s := fun i s ↦
    ((labelModel π).regrid_self hτ _).symm.trans
      (turnedMember_comap h (q₁.blend ε φ j r) (bandGrid (fun i ↦ K (Fin.cast h i)) 1)
        (fun _ ↦ OrderHom.id) (SimplexCategory.δ i) μ s).symm
  have hend : ∀ (i : Fin 2) (s : Canon.TopologicalSimplex 0),
      (φ (Canon.TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) : ℝ) =
        if i = 0 then 1 else 0 := map_δ_apply_one
  refine SSet.π₀.sound (X := (labelModel π).level K) (SSet.Edge.mk ⟨τ, hτ⟩ ?_ ?_)
  · refine Subtype.ext (funext fun s ↦ (hface 1 s).trans ?_)
    have hpt : ∀ t : Canon.TopologicalSimplex 0,
        Canon.TopologicalSimplex.map c
          (Canon.TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) t) = t :=
      fun t ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
    have hturn : (q₁.blend ε φ j r).comap (SimplexCategory.δ (1 : Fin 2)) = Q.turn ε := by
      rw [PlanarGrid.turn, dif_pos (show MeetsBothBands Q.grid from
        meetsBothBands_bandGrid (fun i hi ↦ hk i hi.le) 0)]
      ext y <;>
        simp [PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime, PlanarProfile.turn,
          PlanarProfile.time, PlanarProfile.across, q₁, PlanarProfile.reindex, lowerWeight, hend,
          hpt, Q, PlanarGrid.ofBandProfile, planarPair]
    rw [hturn]
    rfl
  · refine Subtype.ext (funext fun s ↦ (hface 0 s).trans ?_)
    exact turnedMember_eq_self h (T := (q₁.blend ε φ j r).comap (SimplexCategory.δ (0 : Fin 2)))
      hμ (fun x hx ↦ normalRel_timeMap_blend q₁ φ
        (x := (x.1, Canon.TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) x.2))
        (mem_box_bandGrid_iff.1 hx) ((hend 0 x.2).trans (if_pos rfl)))
      (fun x hx t v ↦ unturn_fadeTurn_blend q₁ φ
        (x := (x.1, Canon.TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) x.2))
        ((hend 0 x.2).trans (if_pos rfl)) t v) s

end TangleGeneral.Free
