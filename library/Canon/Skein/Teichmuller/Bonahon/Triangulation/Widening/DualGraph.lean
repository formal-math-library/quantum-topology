import Canon.Skein.Teichmuller.Bonahon.Triangulation


noncomputable section

open Set unitInterval CombinatorialTriangulation

namespace TriangulationWideningDualGraph

abbrev oneTriangle : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

def idealRel (Δ : CombinatorialTriangulation)
    (x y : Σ _ : Δ.Face, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) : Prop :=
  ∃ f g i j t, (f, i) ≠ (g, j) ∧ Δ.side f i = Δ.side g j ∧ x.1 = f ∧ x.2.1 = triangleEdge i t ∧
    y.1 = g ∧ y.2.1 = triangleEdge j (σ t)

def idealRealization (Δ : CombinatorialTriangulation) :
    Δ.IdealRealization (Quot (idealRel Δ)) where
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

def oneIdeal : oneTriangle.IdealRealization (Quot (idealRel oneTriangle)) :=
  idealRealization oneTriangle

def sideMid : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![1 / 2, 1 / 2, 0], fun i => by fin_cases i <;> norm_num, by
    simp [Fin.sum_univ_three]; norm_num⟩, fun j => by fin_cases j <;> norm_num⟩

def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

theorem sideMid_mem_dualGraph :
    oneIdeal.toFun ⟨(), sideMid⟩ ∈ oneIdeal.dualGraph ∩ oneIdeal.edge 0 := by
  refine ⟨⟨_, ⟨0, ?_⟩, rfl⟩, ⟨_, rfl, 0, half, rfl, ?_⟩⟩
  · convert right_mem_segment ℝ _ _ using 1
    funext k
    fin_cases k <;> simp [sideMid]
  · apply Subtype.ext
    funext k
    fin_cases k <;> norm_num [sideMid, half, triangleEdge, Pi.single_apply]

theorem not_isInteriorEdge_oneTriangle : ¬oneTriangle.IsInteriorEdge 0 := by
  unfold IsInteriorEdge
  rw [Nat.card_eq_fintype_card]
  decide

end TriangulationWideningDualGraph
