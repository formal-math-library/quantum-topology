import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStackGraph
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.EmbeddedSquare
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.GraphMove

/-!
# Stacking respects the local relations

An isotopy or a null combination of either of two stacked annulus graphs is one of their stack, so
stacking is a bilinear map of string-net spaces.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {V W X : BoundaryValue Circle C}

omit [PivotalCategory C] in
/-- A radial map carries a disc of the annulus to a disc of the stack's annulus. -/
theorem IsEmbeddedSquare.radial {f : ℝ → ℝ} (hf : IsRadiusChange f) (h1 : 1 ≤ f 1) (h2 : f 2 ≤ 2)
    {B : BoundaryValue ℂ C} {h : ℂ → ℂ}
    (hh : IsEmbeddedSquare SurfaceOrientation.plane (annulus \ range B.point) h) :
    IsEmbeddedSquare SurfaceOrientation.plane (annulus \ range (annulusValue V X).point)
      (radialMap f ∘ h) := by
  refine ⟨isEmbedding_domRestrict ((continuous_radialMap hf).comp_continuousOn hh.continuousOn)
    fun a ha b hb e => hh.injOn ha hb (radialMap_injective hf e), fun z hz => ?_, fun z hz =>
      isPositiveAt_radialMap_comp hf (hh.positive z hz)
        ((hh.continuousOn.mono openUnitSquare_subset_unitSquare).continuousAt
          (isOpen_openUnitSquare.mem_nhds hz))⟩
  obtain ⟨⟨hl, hr⟩, -⟩ := hh.mapsTo hz
  have hl' := h1.trans_lt (hf.strictMono hl)
  have hr' := (hf.strictMono hr).trans_le h2
  rw [← norm_radialMap hf] at hl' hr'
  refine ⟨⟨hl', hr'⟩, fun ⟨b, hb⟩ => ?_⟩
  rw [Function.comp_apply] at hb
  rcases norm_annulusValue_point (V := V) (W := X) b with ⟨hn, -⟩ | ⟨hn, -⟩ <;>
    rw [hb] at hn <;> linarith

namespace Stack

variable {G G₁ G₂ : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)}
  {F F₁ F₂ : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)}

/-- Agreement of inner graphs is agreement of the stacks. -/
theorem occursOutside_inner (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X))
    {K : Set ℂ} (hK : G₁.OccursOutside G₂.toGraphData K) :
    (stackData G₁ F).OccursOutside (stackData G₂ F) (radialMap innerRadius '' K) := by
  refine (innerPart G₁ F).occursOutside (innerPart G₂ F) hK (fun e b hb e₂ he₂ => ?_)
    (fun e' he' => ?_) fun v hv => ?_
  · obtain rfl : e = G₁.leg b := (G₁.existsUnique_leg b).unique hb (G₁.target_leg b)
    obtain rfl : e₂ = G₂.leg b := (G₂.existsUnique_leg b).unique he₂ (G₂.target_leg b)
    obtain ⟨x | x, rfl⟩ := (annulusEnd V W).symm.surjective b
    · have h₁ : ∀ y, G₁.leg ((annulusEnd V W).symm (.inl x)) ≠ innerLeg G₁ y := fun y h => by
        simpa using (annulusEnd V W).symm.injective (Sum.inr_injective
          ((G₁.target_leg _).symm.trans ((congrArg G₁.target h).trans (G₁.target_leg _))))
      have h₂ : ∀ y, G₂.leg ((annulusEnd V W).symm (.inl x)) ≠ innerLeg G₂ y := fun y h => by
        simpa using (annulusEnd V W).symm.injective (Sum.inr_injective
          ((G₂.target_leg _).symm.trans ((congrArg G₂.target h).trans (G₂.target_leg _))))
      simp only [innerPart, innerScale, not_exists.2 h₁, not_exists.2 h₂, if_false]
      refine ⟨trivial, fun t ht => ?_⟩
      obtain rfl : t = 1 := le_antisymm ht.2 ht.1
      rw [edge_inner_of_ne _ _ h₁ (by simp), edge_inner_of_ne _ _ h₂ (by simp), G₁.edge_one,
        G₂.edge_one, G₁.target_leg, G₂.target_leg]
      rfl
    · have h₁ : ∃ y, G₁.leg ((annulusEnd V W).symm (.inr x)) = innerLeg G₁ y := ⟨x, rfl⟩
      have h₂ : ∃ y, G₂.leg ((annulusEnd V W).symm (.inr x)) = innerLeg G₂ y := ⟨x, rfl⟩
      simp only [innerPart, innerScale, h₁, h₂, if_true]
      refine ⟨trivial, fun t ht => ?_⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      show (stackData G₂ F).edge (innerEdge G₂ F (innerLeg G₂ x)) t =
        (stackData G₁ F).edge (innerEdge G₁ F (innerLeg G₁ x)) t
      rw [edge_innerLeg _ _ _ ht', edge_innerLeg _ _ _ ht']
      split_ifs with h
      · rw [show 2 * t = 1 by linarith [ht.1], G₁.edge_one, G₂.edge_one, innerLeg, innerLeg,
          G₁.target_leg, G₂.target_leg]
        rfl
      · rfl
  · rcases exists_arc G₁ F e' with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · exact absurd ⟨f, rfl⟩ he'
    refine ⟨outerEdge G₂ F f, by rw [colour_outer, colour_outer], fun t ht => ?_⟩
    by_cases hf : ∃ x, f = outerLeg F x
    · obtain ⟨x, rfl⟩ := hf
      rw [edge_outerLeg _ _ _ ht, edge_outerLeg _ _ _ ht]
    · rw [edge_outer_of_ne _ _ (not_exists.1 hf) ht, edge_outer_of_ne _ _ (not_exists.1 hf) ht]
  · rcases exists_place G₁ F v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · exact absurd ⟨p, rfl⟩ hv
    · obtain ⟨he₁, hc₁⟩ := vertexColour_outer G₁ F p
      obtain ⟨he₂, hc₂⟩ := vertexColour_outer G₂ F p
      refine ⟨outerVertex G₂ F p, by rw [vertex_outer, vertex_outer], he₁.symm.trans he₂,
        by rw [← hc₁, ← hc₂]; simp, fun i a ha => ?_⟩
      rw [halfEdges_outer, List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨⟨f, d⟩, hfd, rfl⟩ := ha
      refine ⟨(outerEdge G₂ F f, d), by simp [halfEdges_outer, hfd], 1, by simp, fun t ht => ?_⟩
      simp only [GraphData.germ]
      have ht' : cond d t (1 - t) ∈ Icc (0 : ℝ) 1 := by
        cases d <;> simp [ht.1, ht.2]
      by_cases hf : ∃ x, f = outerLeg F x
      · obtain ⟨x, rfl⟩ := hf
        rw [edge_outerLeg _ _ _ ht', edge_outerLeg _ _ _ ht']
      · rw [edge_outer_of_ne _ _ (not_exists.1 hf) ht', edge_outer_of_ne _ _ (not_exists.1 hf) ht']
    · obtain ⟨he₁, hc₁⟩ := vertexColour_junction G₁ F x
      obtain ⟨he₂, hc₂⟩ := vertexColour_junction G₂ F x
      refine ⟨junction G₂ F x, by rw [vertex_junction, vertex_junction], he₁.symm.trans he₂,
        by rw [← hc₁, ← hc₂, Category.assoc, eqToHom_trans], fun i a ha => ?_⟩
      rw [halfEdges_junction] at ha
      rcases i with _ | _ | i
      · obtain rfl : (innerEdge G₁ F (innerLeg G₁ x), false) = a := by simpa using ha
        refine ⟨(innerEdge G₂ F (innerLeg G₂ x), false), by simp [halfEdges_junction],
          1 / 4, by norm_num, fun t ht => ?_⟩
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp only [GraphData.germ, cond_false]
        rw [edge_innerLeg _ _ _ ht', edge_innerLeg _ _ _ ht', if_neg (by linarith [ht.2]),
          if_neg (by linarith [ht.2])]
      · obtain rfl : (outerEdge G₁ F (outerLeg F x), false) = a := by simpa using ha
        refine ⟨(outerEdge G₂ F (outerLeg F x), false), by simp [halfEdges_junction],
          1 / 4, by norm_num, fun t ht => ?_⟩
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp only [GraphData.germ, cond_false]
        rw [edge_outerLeg _ _ _ ht', edge_outerLeg _ _ _ ht']
      · simp at ha

/-- Agreement of outer graphs is agreement of the stacks. -/
theorem occursOutside_outer (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))
    {K : Set ℂ} (hK : F₁.OccursOutside F₂.toGraphData K) :
    (stackData G F₁).OccursOutside (stackData G F₂) (radialMap outerRadius '' K) := by
  refine (outerPart G F₁).occursOutside (outerPart G F₂) hK (fun e b hb e₂ he₂ => ?_)
    (fun e' he' => ?_) fun v hv => ?_
  · obtain rfl : e = F₁.leg b := (F₁.existsUnique_leg b).unique hb (F₁.target_leg b)
    obtain rfl : e₂ = F₂.leg b := (F₂.existsUnique_leg b).unique he₂ (F₂.target_leg b)
    obtain ⟨x | x, rfl⟩ := (annulusEnd W X).symm.surjective b
    · have h₁ : ∃ y, F₁.leg ((annulusEnd W X).symm (.inl x)) = outerLeg F₁ y := ⟨x, rfl⟩
      have h₂ : ∃ y, F₂.leg ((annulusEnd W X).symm (.inl x)) = outerLeg F₂ y := ⟨x, rfl⟩
      simp only [outerPart, outerScale, h₁, h₂, if_true]
      refine ⟨trivial, fun t ht => ?_⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      show (stackData G F₂).edge (outerEdge G F₂ (outerLeg F₂ x)) t =
        (stackData G F₁).edge (outerEdge G F₁ (outerLeg F₁ x)) t
      rw [edge_outerLeg _ _ _ ht', edge_outerLeg _ _ _ ht']
      split_ifs with h
      · rw [show 2 * t = 1 by linarith [ht.1], F₁.edge_one, F₂.edge_one, outerLeg, outerLeg,
          F₁.target_leg, F₂.target_leg]
        rfl
      · rfl
    · have h₁ : ∀ y, F₁.leg ((annulusEnd W X).symm (.inr x)) ≠ outerLeg F₁ y := fun y h => by
        simpa using (annulusEnd W X).symm.injective (Sum.inr_injective
          ((F₁.target_leg _).symm.trans ((congrArg F₁.target h).trans (F₁.target_leg _))))
      have h₂ : ∀ y, F₂.leg ((annulusEnd W X).symm (.inr x)) ≠ outerLeg F₂ y := fun y h => by
        simpa using (annulusEnd W X).symm.injective (Sum.inr_injective
          ((F₂.target_leg _).symm.trans ((congrArg F₂.target h).trans (F₂.target_leg _))))
      simp only [outerPart, outerScale, not_exists.2 h₁, not_exists.2 h₂, if_false]
      refine ⟨trivial, fun t ht => ?_⟩
      obtain rfl : t = 1 := le_antisymm ht.2 ht.1
      rw [edge_outer_of_ne _ _ h₁ (by simp), edge_outer_of_ne _ _ h₂ (by simp), F₁.edge_one,
        F₂.edge_one, F₁.target_leg, F₂.target_leg]
      rfl
  · rcases exists_arc G F₁ e' with ⟨f, rfl⟩ | ⟨f, rfl⟩
    swap
    · exact absurd ⟨f, rfl⟩ he'
    refine ⟨innerEdge G F₂ f, by rw [colour_inner, colour_inner], fun t ht => ?_⟩
    by_cases hf : ∃ x, f = innerLeg G x
    · obtain ⟨x, rfl⟩ := hf
      rw [edge_innerLeg _ _ _ ht, edge_innerLeg _ _ _ ht]
    · rw [edge_inner_of_ne _ _ (not_exists.1 hf) ht, edge_inner_of_ne _ _ (not_exists.1 hf) ht]
  · rcases exists_place G F₁ v with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨he₁, hc₁⟩ := vertexColour_inner G F₁ p
      obtain ⟨he₂, hc₂⟩ := vertexColour_inner G F₂ p
      refine ⟨innerVertex G F₂ p, by rw [vertex_inner, vertex_inner], he₁.symm.trans he₂,
        by rw [← hc₁, ← hc₂]; simp, fun i a ha => ?_⟩
      rw [halfEdges_inner, List.getElem?_map, Option.map_eq_some_iff] at ha
      obtain ⟨⟨f, d⟩, hfd, rfl⟩ := ha
      refine ⟨(innerEdge G F₂ f, d), by simp [halfEdges_inner, hfd], 1, by simp, fun t ht => ?_⟩
      simp only [GraphData.germ]
      have ht' : cond d t (1 - t) ∈ Icc (0 : ℝ) 1 := by
        cases d <;> simp [ht.1, ht.2]
      by_cases hf : ∃ x, f = innerLeg G x
      · obtain ⟨x, rfl⟩ := hf
        rw [edge_innerLeg _ _ _ ht', edge_innerLeg _ _ _ ht']
      · rw [edge_inner_of_ne _ _ (not_exists.1 hf) ht', edge_inner_of_ne _ _ (not_exists.1 hf) ht']
    · exact absurd ⟨p, rfl⟩ hv
    · obtain ⟨he₁, hc₁⟩ := vertexColour_junction G F₁ x
      obtain ⟨he₂, hc₂⟩ := vertexColour_junction G F₂ x
      refine ⟨junction G F₂ x, by rw [vertex_junction, vertex_junction], he₁.symm.trans he₂,
        by rw [← hc₁, ← hc₂, Category.assoc, eqToHom_trans], fun i a ha => ?_⟩
      rw [halfEdges_junction] at ha
      rcases i with _ | _ | i
      · obtain rfl : (innerEdge G F₁ (innerLeg G x), false) = a := by simpa using ha
        refine ⟨(innerEdge G F₂ (innerLeg G x), false), by simp [halfEdges_junction],
          1 / 4, by norm_num, fun t ht => ?_⟩
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp only [GraphData.germ, cond_false]
        rw [edge_innerLeg _ _ _ ht', edge_innerLeg _ _ _ ht']
      · obtain rfl : (outerEdge G F₁ (outerLeg F₁ x), false) = a := by simpa using ha
        refine ⟨(outerEdge G F₂ (outerLeg F₂ x), false), by simp [halfEdges_junction],
          1 / 4, by norm_num, fun t ht => ?_⟩
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp only [GraphData.germ, cond_false]
        rw [edge_outerLeg _ _ _ ht', edge_outerLeg _ _ _ ht', if_neg (by linarith [ht.2]),
          if_neg (by linarith [ht.2])]
      · simp at ha

end Stack

/-- Moving the vertices and edges of the inner graph moves only those of the stack. -/
theorem stackData_inner_congr
    {G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)}
    (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X))
    {p : Fin G.numVertices → ℂ} {γ : Fin G.numEdges → ℝ → ℂ}
    (h : ∃ H : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W),
      H.toGraphData = { G.toGraphData with vertex := p, edge := γ }) :
    stackData (.ofExists _ h) F = { stackData G F with
      vertex := (stackData (.ofExists _ h) F).vertex
      edge := (stackData (.ofExists _ h) F).edge } := by
  let H : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) := .ofExists _ h
  have hvc : (stackData H F).vertexColour = (stackData G F).vertexColour := by
    funext v
    rcases Stack.exists_place G F v with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨_, h₁⟩ := Stack.vertexColour_inner H F q
      obtain ⟨_, h₂⟩ := Stack.vertexColour_inner G F q
      exact h₁.symm.trans h₂
    · obtain ⟨_, h₁⟩ := Stack.vertexColour_outer H F q
      obtain ⟨_, h₂⟩ := Stack.vertexColour_outer G F q
      exact h₁.symm.trans h₂
    · obtain ⟨_, h₁⟩ := Stack.vertexColour_junction H F x
      obtain ⟨_, h₂⟩ := Stack.vertexColour_junction G F x
      exact h₁.symm.trans h₂
  exact congrArg (fun c => ({ stackData H F with vertexColour := c } : GraphData _)) hvc

/-- Moving the vertices and edges of the outer graph moves only those of the stack. -/
theorem stackData_outer_congr
    (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))
    {F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)}
    {p : Fin F.numVertices → ℂ} {γ : Fin F.numEdges → ℝ → ℂ}
    (h : ∃ H : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X),
      H.toGraphData = { F.toGraphData with vertex := p, edge := γ }) :
    stackData G (.ofExists _ h) = { stackData G F with
      vertex := (stackData G (.ofExists _ h)).vertex
      edge := (stackData G (.ofExists _ h)).edge } := by
  let H : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X) := .ofExists _ h
  have hvc : (stackData G H).vertexColour = (stackData G F).vertexColour := by
    funext v
    rcases Stack.exists_place G F v with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨_, h₁⟩ := Stack.vertexColour_inner G H q
      obtain ⟨_, h₂⟩ := Stack.vertexColour_inner G F q
      exact h₁.symm.trans h₂
    · obtain ⟨_, h₁⟩ := Stack.vertexColour_outer G H q
      obtain ⟨_, h₂⟩ := Stack.vertexColour_outer G F q
      exact h₁.symm.trans h₂
    · obtain ⟨_, h₁⟩ := Stack.vertexColour_junction G H x
      obtain ⟨_, h₂⟩ := Stack.vertexColour_junction G F x
      exact h₁.symm.trans h₂
  exact congrArg (fun c => ({ stackData G H with vertexColour := c } : GraphData _)) hvc

/-- Stacks of isotopic inner graphs are isotopic. -/
theorem ColouredGraph.IsIsotopic.stack_inner
    {G G' : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)}
    (h : G.IsIsotopic G')
    (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)) :
    (stackGraph G F).IsIsotopic (stackGraph G' F) := by
  obtain ⟨p, γ, hp, hγ, ⟨hp0, hγ0⟩, ht, h1⟩ := h
  let τ : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτe : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht => by
    simp [τ, min_eq_right ht.2, max_eq_right ht.1]
  let H : ℝ → ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) := fun t =>
    .ofExists { G.toGraphData with vertex := p (τ t), edge := γ (τ t) } (ht _ (hτ t))
  have hH0 : H 0 = G := ColouredGraph.toGraphData_injective <| by
    show ({ G.toGraphData with vertex := p (τ 0), edge := γ (τ 0) } : GraphData _) = G.toGraphData
    rw [hτe 0 (by simp), hp0, hγ0]
  have hH1 : H 1 = G' := ColouredGraph.toGraphData_injective <| by
    show ({ G.toGraphData with vertex := p (τ 1), edge := γ (τ 1) } : GraphData _) = G'.toGraphData
    rw [hτe 1 (by simp), h1]
  refine ⟨fun t => (stackData (H t) F).vertex, fun t => (stackData (H t) F).edge,
    fun v => ?_, fun e => ?_, ⟨?_, ?_⟩, fun t _ => ⟨stackGraph (H t) F, ?_⟩, ?_⟩
  · rcases Stack.exists_place G F v with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
    · exact (((continuous_radialMap isRadiusChange_innerRadius).comp_continuousOn (hp q)).congr
        fun t ht' => by
          refine (Stack.vertex_inner (H t) F q).trans ?_
          show radialMap innerRadius (p (τ t) q) = _
          rw [hτe t ht']
          rfl)
    · exact continuousOn_const.congr fun t _ => Stack.vertex_outer (H t) F q
    · exact continuousOn_const.congr fun t _ => Stack.vertex_junction (H t) F x
  · rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · have hf : ContinuousOn (fun y : ℝ × ℝ => radialMap innerRadius (γ y.1 f y.2))
          (Icc 0 1 ×ˢ Icc 0 1) :=
        (continuous_radialMap isRadiusChange_innerRadius).comp_continuousOn (hγ f)
      by_cases hx : ∃ x, f = Stack.innerLeg G x
      · obtain ⟨x, rfl⟩ := hx
        refine (ContinuousOn.if (p := fun y : ℝ × ℝ => y.2 ≤ 1 / 2)
          (f := fun y => radialMap innerRadius (γ y.1 (Stack.innerLeg G x) (2 * y.2)))
          (g := fun y => annulusPoint (W.point x) (5 / 8 - y.2 / 4)) ?_ ?_ ?_).congr fun y hy => ?_
        · intro y hy
          have h2 : y.2 = 1 / 2 := frontier_le_subset_eq continuous_snd continuous_const hy.2
          have he : γ (τ y.1) (Stack.innerLeg G x) 1 = annulusPoint (W.point x) 0 := by
            have := (H y.1).edge_one (Stack.innerLeg G x)
            rw [show (H y.1).target (Stack.innerLeg G x) = _ from G.target_leg _] at this
            exact this.trans (annulusValue_point V W (.inr x))
          rw [h2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ← hτe y.1 hy.1.1, he,
            radialMap_annulusPoint _ _ (by norm_num), sub_zero,
            (innerRadius_mem (r := 2)).2.2.2]
          norm_num
        · refine (continuous_radialMap isRadiusChange_innerRadius).comp_continuousOn
            ((hγ (Stack.innerLeg G x)).comp (f := fun y : ℝ × ℝ => (y.1, 2 * y.2)) (by fun_prop) ?_)
          rintro y ⟨⟨h1, h2⟩, h3⟩
          have h4 : y.2 ≤ 1 / 2 := closure_minimal (fun _ h => h)
            (isClosed_le continuous_snd continuous_const) h3
          exact ⟨h1, by linarith [h2.1], by linarith⟩
        · exact (by unfold annulusPoint; fun_prop : Continuous fun y : ℝ × ℝ =>
            annulusPoint (W.point x) (5 / 8 - y.2 / 4)).continuousOn
        · show (stackData (H y.1) F).edge (Stack.innerEdge (H y.1) F (Stack.innerLeg (H y.1) x)) y.2
            = _
          rw [Stack.edge_innerLeg _ _ _ hy.2]
          show ite _ (radialMap innerRadius (γ (τ y.1) _ _)) _ = _
          rw [hτe y.1 hy.1]
          rfl
      · refine hf.congr fun y hy => ?_
        refine (Stack.edge_inner_of_ne (H y.1) F (e := f) (fun x hx' => hx ⟨x, hx'⟩) hy.2).trans ?_
        show radialMap innerRadius (γ (τ y.1) f y.2) = _
        rw [hτe y.1 hy.1]
    · refine (((stackGraph G F).continuousOn_edge (Stack.outerEdge G F f)).comp
        (f := fun y : ℝ × ℝ => y.2) continuous_snd.continuousOn fun y hy => hy.2).congr
          fun y hy => ?_
      show (stackData (H y.1) F).edge (Stack.outerEdge (H y.1) F f) y.2 =
        (stackData G F).edge (Stack.outerEdge G F f) y.2
      by_cases hx : ∃ x, f = Stack.outerLeg F x
      · obtain ⟨x, rfl⟩ := hx
        rw [Stack.edge_outerLeg _ _ _ hy.2, Stack.edge_outerLeg _ _ _ hy.2]
      · rw [Stack.edge_outer_of_ne _ _ (not_exists.1 hx) hy.2,
          Stack.edge_outer_of_ne _ _ (not_exists.1 hx) hy.2]
  · show (stackData (H 0) F).vertex = _
    exact eq_of_heq (congr_arg_heq (fun K => (stackData K F).vertex) hH0)
  · exact eq_of_heq (congr_arg_heq (fun K => (stackData K F).edge) hH0)
  · show stackData (H t) F = _
    exact stackData_inner_congr F (ht _ (hτ t))
  · show stackData G' F = _
    rw [← hH1]
    exact stackData_inner_congr F (ht _ (hτ 1))

/-- Stacks of isotopic outer graphs are isotopic. -/
theorem ColouredGraph.IsIsotopic.stack_outer
    {F F' : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)}
    (h : F.IsIsotopic F')
    (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)) :
    (stackGraph G F).IsIsotopic (stackGraph G F') := by
  obtain ⟨p, γ, hp, hγ, ⟨hp0, hγ0⟩, ht, h1⟩ := h
  let τ : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hτe : ∀ t ∈ Icc (0 : ℝ) 1, τ t = t := fun t ht => by
    simp [τ, min_eq_right ht.2, max_eq_right ht.1]
  let H : ℝ → ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X) := fun t =>
    .ofExists { F.toGraphData with vertex := p (τ t), edge := γ (τ t) } (ht _ (hτ t))
  have hH0 : H 0 = F := ColouredGraph.toGraphData_injective <| by
    show ({ F.toGraphData with vertex := p (τ 0), edge := γ (τ 0) } : GraphData _) = F.toGraphData
    rw [hτe 0 (by simp), hp0, hγ0]
  have hH1 : H 1 = F' := ColouredGraph.toGraphData_injective <| by
    show ({ F.toGraphData with vertex := p (τ 1), edge := γ (τ 1) } : GraphData _) = F'.toGraphData
    rw [hτe 1 (by simp), h1]
  refine ⟨fun t => (stackData G (H t)).vertex, fun t => (stackData G (H t)).edge,
    fun v => ?_, fun e => ?_, ⟨?_, ?_⟩,
    fun t _ => ⟨stackGraph G (H t), stackData_outer_congr G (ht _ (hτ t))⟩, ?_⟩
  · rcases Stack.exists_place G F v with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨x, rfl⟩
    · exact continuousOn_const.congr fun t _ => Stack.vertex_inner G (H t) q
    · exact (((continuous_radialMap isRadiusChange_outerRadius).comp_continuousOn (hp q)).congr
        fun t ht' => by
          refine (Stack.vertex_outer G (H t) q).trans ?_
          show radialMap outerRadius (p (τ t) q) = _
          rw [hτe t ht']
          rfl)
    · exact continuousOn_const.congr fun t _ => Stack.vertex_junction G (H t) x
  · rcases Stack.exists_arc G F e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · refine (((stackGraph G F).continuousOn_edge (Stack.innerEdge G F f)).comp
        (f := fun y : ℝ × ℝ => y.2) continuous_snd.continuousOn fun y hy => hy.2).congr
          fun y hy => ?_
      show (stackData G (H y.1)).edge (Stack.innerEdge G (H y.1) f) y.2 =
        (stackData G F).edge (Stack.innerEdge G F f) y.2
      by_cases hx : ∃ x, f = Stack.innerLeg G x
      · obtain ⟨x, rfl⟩ := hx
        rw [Stack.edge_innerLeg _ _ _ hy.2, Stack.edge_innerLeg _ _ _ hy.2]
      · rw [Stack.edge_inner_of_ne _ _ (not_exists.1 hx) hy.2,
          Stack.edge_inner_of_ne _ _ (not_exists.1 hx) hy.2]
    · have hf : ContinuousOn (fun y : ℝ × ℝ => radialMap outerRadius (γ y.1 f y.2))
          (Icc 0 1 ×ˢ Icc 0 1) :=
        (continuous_radialMap isRadiusChange_outerRadius).comp_continuousOn (hγ f)
      by_cases hx : ∃ x, f = Stack.outerLeg F x
      · obtain ⟨x, rfl⟩ := hx
        refine (ContinuousOn.if (p := fun y : ℝ × ℝ => y.2 ≤ 1 / 2)
          (f := fun y => radialMap outerRadius (γ y.1 (Stack.outerLeg F x) (2 * y.2)))
          (g := fun y => annulusPoint (W.point x) (1 / 8 + y.2 / 4)) ?_ ?_ ?_).congr fun y hy => ?_
        · intro y hy
          have h2 : y.2 = 1 / 2 := frontier_le_subset_eq continuous_snd continuous_const hy.2
          have he : γ (τ y.1) (Stack.outerLeg F x) 1 = annulusPoint (W.point x) 1 := by
            have := (H y.1).edge_one (Stack.outerLeg F x)
            rw [show (H y.1).target (Stack.outerLeg F x) = _ from F.target_leg _] at this
            exact this.trans (annulusValue_point W X (.inl x))
          rw [h2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ← hτe y.1 hy.1.1, he,
            radialMap_annulusPoint _ _ (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num,
            (outerRadius_mem (r := 1)).2.2.1]
          norm_num
        · refine (continuous_radialMap isRadiusChange_outerRadius).comp_continuousOn
            ((hγ (Stack.outerLeg F x)).comp (f := fun y : ℝ × ℝ => (y.1, 2 * y.2)) (by fun_prop) ?_)
          rintro y ⟨⟨h1, h2⟩, h3⟩
          have h4 : y.2 ≤ 1 / 2 := closure_minimal (fun _ h => h)
            (isClosed_le continuous_snd continuous_const) h3
          exact ⟨h1, by linarith [h2.1], by linarith⟩
        · exact (by unfold annulusPoint; fun_prop : Continuous fun y : ℝ × ℝ =>
            annulusPoint (W.point x) (1 / 8 + y.2 / 4)).continuousOn
        · show (stackData G (H y.1)).edge (Stack.outerEdge G (H y.1) (Stack.outerLeg (H y.1) x)) y.2
            = _
          rw [Stack.edge_outerLeg _ _ _ hy.2]
          show ite _ (radialMap outerRadius (γ (τ y.1) _ _)) _ = _
          rw [hτe y.1 hy.1]
          rfl
      · refine hf.congr fun y hy => ?_
        refine (Stack.edge_outer_of_ne G (H y.1) (e := f) (fun x hx' => hx ⟨x, hx'⟩) hy.2).trans ?_
        show radialMap outerRadius (γ (τ y.1) f y.2) = _
        rw [hτe y.1 hy.1]
  · exact eq_of_heq (congr_arg_heq (fun K => (stackData G K).vertex) hH0)
  · exact eq_of_heq (congr_arg_heq (fun K => (stackData G K).edge) hH0)
  · show stackData G F' = _
    rw [← hH1]
    exact stackData_outer_congr G (ht _ (hτ 1))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- A null combination of inner graphs gives one of the stacks. -/
theorem IsNullCombination.stack_inner
    {c : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) →₀ k}
    (hc : IsNullCombination k SurfaceOrientation.plane annulus (annulusValue V W) c)
    (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)) :
    IsNullCombination k SurfaceOrientation.plane annulus (annulusValue V X)
      (Finsupp.mapDomain (fun G => stackGraph G F) c) := by
  obtain ⟨n, x, G, L, h, N, hd, ha, hv, rfl⟩ := hc
  refine ⟨n, x, fun i => stackGraph (G i) F, L, fun i => radialMap innerRadius ∘ h i, N,
    fun i => ⟨(hd i).1.radial isRadiusChange_innerRadius (by norm_num [innerRadius])
      (by norm_num [innerRadius]), (Stack.innerPart (G i) F).presents
        (radialMap_injective isRadiusChange_innerRadius)
        (fun v a ha' hd' => by have := ((G i).mem_halfEdges v a).1 ha'; rwa [hd'] at this)
        (fun z hz => ((hd i).1.mapsTo hz).1) (hd i).2⟩, fun i j => ?_, hv, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ha i j
    refine ⟨fun z hz => congrArg (radialMap innerRadius) (h1 hz), ?_, ?_⟩
    · rw [image_comp, image_comp, h2]
    · rw [image_comp]
      exact ⟨Stack.occursOutside_inner F h3, Stack.occursOutside_inner F h4⟩
  · simp [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

/-- A null combination of outer graphs gives one of the stacks. -/
theorem IsNullCombination.stack_outer
    {c : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X) →₀ k}
    (hc : IsNullCombination k SurfaceOrientation.plane annulus (annulusValue W X) c)
    (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W)) :
    IsNullCombination k SurfaceOrientation.plane annulus (annulusValue V X)
      (Finsupp.mapDomain (fun F => stackGraph G F) c) := by
  obtain ⟨n, x, F, L, h, N, hd, ha, hv, rfl⟩ := hc
  refine ⟨n, x, fun i => stackGraph G (F i), L, fun i => radialMap outerRadius ∘ h i, N,
    fun i => ⟨(hd i).1.radial isRadiusChange_outerRadius (by norm_num [outerRadius])
      (by norm_num [outerRadius]), (Stack.outerPart G (F i)).presents
        (radialMap_injective isRadiusChange_outerRadius)
        (fun v a ha' hd' => by have := ((F i).mem_halfEdges v a).1 ha'; rwa [hd'] at this)
        (fun z hz => ((hd i).1.mapsTo hz).1) (hd i).2⟩, fun i j => ?_, hv, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ha i j
    refine ⟨fun z hz => congrArg (radialMap outerRadius) (h1 hz), ?_, ?_⟩
    · rw [image_comp, image_comp, h2]
    · rw [image_comp]
      exact ⟨Stack.occursOutside_outer G h3, Stack.occursOutside_outer G h4⟩
  · simp [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]

/-- Stacking a fixed outer graph, on string-net spaces. -/
def stackInner (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)) :
    AnnulusSpace k V W →ₗ[k] AnnulusSpace k V X :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k fun G => stackGraph G F) <|
    Submodule.span_le.2 fun c hc => by
      rcases hc with hc | ⟨G, G', h, rfl⟩
      · exact Submodule.subset_span (Or.inl (hc.stack_inner k F))
      · exact Submodule.subset_span (Or.inr ⟨_, _, h.stack_inner F,
          by simp [map_sub, Finsupp.lmapDomain_apply]⟩)

/-- Stacking a fixed outer graph, on formal combinations. -/
@[simp]
theorem stackInner_mk (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X))
    (c : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W) →₀ k) :
    stackInner k F (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (Finsupp.mapDomain (fun G => stackGraph G F) c) :=
  rfl

/-- Stacking on string-net spaces of the annulus, bilinear in the two graphs. -/
def stackSpace : AnnulusSpace k V W →ₗ[k] AnnulusSpace k W X →ₗ[k] AnnulusSpace k V X :=
  LinearMap.flip <| Submodule.liftQ _ (Finsupp.linearCombination k (stackInner k (V := V))) <|
    Submodule.span_le.2 fun c hc => by
      refine LinearMap.mem_ker.2 (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_))
      have key : ∀ c : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X) →₀ k,
          Finsupp.linearCombination k (stackInner k (V := V)) c
              (Submodule.Quotient.mk (Finsupp.single G a)) =
            a • Submodule.Quotient.mk (Finsupp.mapDomain (fun F => stackGraph G F) c) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add f g hf hg => simp [map_add, Finsupp.mapDomain_add, hf, hg]
        | single F b =>
          simp [Finsupp.mapDomain_single, ← Submodule.Quotient.mk_smul, mul_comm b a]
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.zero_comp,
        LinearMap.zero_apply, key]
      rw [(Submodule.Quotient.mk_eq_zero _).2, smul_zero]
      rcases hc with hc | ⟨F, F', h, rfl⟩
      · exact Submodule.subset_span (Or.inl (hc.stack_outer k G))
      · exact Submodule.subset_span (Or.inr ⟨_, _, h.stack_outer G, by
          simp [sub_eq_add_neg, Finsupp.mapDomain_add, ← Finsupp.single_neg]⟩)

/-- The stack of two classes is the class of the stack. -/
@[simp]
theorem stackSpace_toSpace (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))
    (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)) :
    stackSpace k (toSpace k _ _ _ G) (toSpace k _ _ _ F) =
      toSpace k _ _ _ (stackGraph G F) := by
  show Finsupp.linearCombination k (stackInner k) (Finsupp.single F 1)
      (Submodule.Quotient.mk (Finsupp.single G 1)) = _
  simp [toSpace, Finsupp.mapDomain_single]

end Canon.StringNet
