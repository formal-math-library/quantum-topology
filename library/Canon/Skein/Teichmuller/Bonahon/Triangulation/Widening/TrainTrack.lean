import Canon.Skein.Teichmuller.Bonahon.Triangulation

noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace TriangulationWideningTrainTrack

variable {X : Type*} [TopologicalSpace X]

/-- One triangle with sides `0, 1, 2`: each of its three edges is carried by one side only. -/
abbrev oneTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- The gluing relation of the ideal faces of `Δ`. -/
def idealRel (Δ : CombinatorialTriangulation)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
    y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

/-- The ideal faces of `Δ` glued: an ideal realization of every `Δ`. -/
def idealRealization (Δ : CombinatorialTriangulation) :
    Δ.IdealRealization (Quot (idealRel Δ)) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The one ideal triangle: the ideal realization of `oneTriangle` (nothing is glued). -/
def oneIdeal : oneTriangle.IdealRealization (Quot (idealRel oneTriangle)) :=
  idealRealization oneTriangle

/-- `½ ∈ I`. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point `e_{i+1}(t)` of `Δ²` in coordinates. -/
theorem triangleEdge_apply (i : Fin 3) (t : I) : ((triangleEdge i t).1 : Fin 3 → ℝ) =
    (1 - (t : ℝ)) • (Pi.single i 1 : Fin 3 → ℝ) + (t : ℝ) • (Pi.single (i + 1) 1 : Fin 3 → ℝ) :=
  rfl

/-- The switch on `e` is the image of the midpoint of a side `(f, i)` carrying `e`. -/
theorem trainTrackSwitch_spec {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    (e : Δ.Edge) : ∃ f i, Δ.side f i = e ∧
      ∃ h, R.trainTrackSwitch e = R.toFun ⟨f, ⟨triangleEdge i half, h⟩⟩ := by
  refine ⟨_, _, ?_, _, rfl⟩
  exact Subtype.property (p := fun q : Δ.Face × Fin 3 => Δ.side q.1 q.2 = e) _

/-- The switch on the edge `e` lies on `τ_λ` (on the branch of the corner `{i, i+1}` of a side
`(f, i)` carrying `e`) and on the edge `e`, for every ideal realization of every `Δ`. -/
theorem trainTrackSwitch_mem {Δ : CombinatorialTriangulation} (R : Δ.IdealRealization X)
    (e : Δ.Edge) : R.trainTrackSwitch e ∈ R.trainTrack ∩ R.edge e := by
  obtain ⟨f, i, hfi, h, he⟩ := trainTrackSwitch_spec R e
  rw [he]
  refine ⟨mem_iUnion.2 ⟨Δ.sideCorner f i false, _, ⟨rfl, ?_⟩, rfl⟩, _, rfl, i, half, hfi, rfl⟩
  have hc : ∀ i : Fin 3, cornerVertex s(i, i + 1) + 1 + 2 = i + 1 := by decide
  change (triangleEdge i half).1 (cornerVertex s(i, i + 1) + 1 + 2) = 1 / 2
  rw [hc, triangleEdge_apply]
  fin_cases i <;> norm_num [half, Pi.single_apply]

/-- At the one ideal triangle the switch on the (boundary) edge `0` lies on `τ_λ` and on the edge
`0`; it is the image of the midpoint of side `0`, on the branch of the corner `{0, 1}`, whose vertex
is `cornerVertex s(0, 1) = 1`.
Catalogue: qt-con-train-track-dual-to-an-ideal-triangulation. -/
theorem oneIdeal_switch :
    oneIdeal.trainTrackSwitch 0 ∈ oneIdeal.trainTrack ∩ oneIdeal.edge 0 ∧
      cornerVertex s(0, 1) = 1 ∧
      oneIdeal.trainTrackSwitch 0 ∈ oneIdeal.trainTrackBranch ((), ⟨s(0, 1), by decide⟩) := by
  refine ⟨trainTrackSwitch_mem oneIdeal 0, by decide, ?_⟩
  obtain ⟨f, i, hfi, h, he⟩ := trainTrackSwitch_spec oneIdeal 0
  obtain rfl : i = 0 := hfi
  rw [he]
  refine ⟨_, ⟨rfl, ?_⟩, rfl⟩
  change (triangleEdge 0 half).1 (cornerVertex s(0, 1) + 1 + 2) = 1 / 2
  rw [show cornerVertex s(0, 1) + 1 + 2 = 1 by decide, triangleEdge_apply]
  norm_num [half, Pi.single_apply]

/-- The dropped assumption fails at the same instance: the edge `0` of the one triangle, whose
switch is exhibited above, is carried by one side only, so it is not interior.
Catalogue: qt-con-train-track-dual-to-an-ideal-triangulation. -/
theorem not_isInteriorEdge_oneTriangle : ¬oneTriangle.IsInteriorEdge 0 := by
  unfold IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  decide

end TriangulationWideningTrainTrack
