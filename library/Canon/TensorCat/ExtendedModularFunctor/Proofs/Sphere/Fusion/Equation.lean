/-
The fusion of two balls.
-/
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Figure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Matching
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.Pair

/-!
# The fusion of two balls

Two balls with drawings, the second with one cup, followed by the gluing of the last hole of the
first and the first hole of the second are the ball of the fused drawing, placed at the fused row.

## Main results

* `BordismPresentation.ModularFunctor.homMk_fusion`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold BordismB BordismB.ParametrizedSurface
open CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An inner point of a graph without points coming in is a point of its figure. -/
theorem mem_figure_of_isInteriorPoint {T : DecoratedSurface C}
    (Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) T)
    {x : Z.toBordismB.carrier} (hx : x ∈ Z.graph.support)
    (hi : (𝓡∂ (2 + 1)).IsInteriorPoint x) :
    x ∈ Sigma.fst '' Z.graph.figure.1 ∪ ⋃ w ∈ Z.graph.figure.2, range w.1 := by
  rw [← Z.graph.iUnion_chart_image_support_eq]
  rcases hx with (hx | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩
  · exact hx
  · exact ((inferInstance : IsEmpty (ClosedOrientedManifold.empty 2).carrier).false y).elim
  · exact absurd ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
      (DecoratedCobordism.notMem_end_of_isInteriorPoint Z hi).2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The further places of the right row lie in the core of the fusion shape. -/
theorem abs_wordPos_lt_core {m : ℕ} {S' : ParametrizedSurface} {P' : StandardSphere S' (m + 1)}
    {lS' : S'.index → C} {p : C} {B : List C}
    (h₂ : (RibbonDiagramB.boundary (wordRow (p :: B))).pts = range fun k : Fin (m + 1) =>
      ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    {j : ℕ} (hj : j < B.length) :
    |wordPos (j + 1) - 1 / 4| < (fusionShape m).core * (fusionShape m).wE := by
  have hmem : ((((1 / 2 : ℝ), wordPos (j + 1) + 1 / 2), ((1 : ℝ), (0 : ℝ)), B.get ⟨j, hj⟩, true) :
      (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) ∈ (RibbonDiagramB.boundary (wordRow (p :: B))).pts := by
    rw [boundary_wordRow_pts]
    exact ⟨⟨j + 1, Nat.succ_lt_succ hj⟩, rfl⟩
  rw [h₂] at hmem
  obtain ⟨k, hk⟩ := hmem
  have hk' : wordPos (k : ℕ) = wordPos (j + 1) := by
    have := (Prod.ext_iff.1 (Prod.ext_iff.1 hk).1).2
    exact add_right_cancel this
  rw [← hk']
  rcases k with ⟨_ | i, hi⟩
  · have := wordPos_succ_pos j
    rw [← hk'] at this
    norm_num [wordPos] at this
  · have h := abs_div_wE_lt_core (m := m) (y := wordPos (i + 1) - 1 / 4)
      (Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, le_of_eq (by rw [wordPos_succ]; congr 1; ring)⟩)
    rwa [abs_div, abs_of_pos (fusionShape m).wE_pos, div_lt_iff₀ (fusionShape m).wE_pos] at h

/-- **The fusion of two balls.** -/
theorem homMk_fusion (M : CGP.UnitBall.Model) {S S' X T : ParametrizedSurface} {n m : ℕ}
    (P : StandardSphere S (n + 1)) (P' : StandardSphere S' (m + 1)) (U : Union S S' X)
    (G : Gluing X (U.indexEquiv.symm (.inr (P'.order 0)))
      (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) T)
    (Q : StandardSphere T (n + m))
    (hlow : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.lower ∪ Sum.inr '' P'.lower) ∩ X.body) ⊆ Q.lower)
    (hupp : G.toFun '' (U.homeo ⁻¹' (Sum.inl '' P.upper ∪ Sum.inr '' P'.upper) ∩ X.body) ⊆ Q.upper)
    (hleft : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.castAdd m k))) = .inl (P.order k.castSucc))
    (hright : ∀ k, U.indexEquiv (G.keep (Q.order (Fin.natAdd n k))) = .inr (P'.order k.succ))
    {lS : S.index → C} {lS' : S'.index → C} {l : T.index → C} {lX : X.index → C} {p q : C}
    (hn : lX = unionLab U lS lS') (ha : lX (U.indexEquiv.symm (.inr (P'.order 0))) = p)
    (hb : lX (U.indexEquiv.symm (.inl (P.order (Fin.last n)))) = q)
    (hl : ∀ j, lX (G.keep j) = l j) (c : q ⊗ p ⟶ 𝟙_ C) {A B : List C}
    (hB₁ : (RibbonDiagramB.boundary (leftRow A q)).pts = range fun k : Fin (n + 1) =>
      ((((1 / 2 : ℝ), (leftPlacement n).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)), lS (P.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB₂ : (RibbonDiagramB.boundary (wordRow (p :: B))).pts = range fun k : Fin (m + 1) =>
      ((((1 / 2 : ℝ), (wordPlacement (m + 1)).pos k + 1 / 2), ((1 : ℝ), (0 : ℝ)),
        lS' (P'.order k), true) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (hB : (RibbonDiagramB.boundary (fusedRow A B)).pts = range fun k : Fin (n + m) =>
      ((((1 / 2 : ℝ), (fusedPlacement n m).pos k + 1 / 2),
        ((1 : ℝ), (0 : ℝ)), l (Q.order k), true) :
        (ℝ × ℝ) × (ℝ × ℝ) × C × Bool))
    (u : 𝟙_ C ⟶ RibbonDiagramB.obj (leftRow A q)) (g : pᘁ ⟶ RibbonDiagramB.obj (wordRow B))
    (D₁ : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary (leftRow A q)))
    (hD₁ : D₁.figure = (ballExpr (leftExpr u) (RibbonDiagramB.id _)).figure)
    (D₂ : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary (wordRow (p :: B))))
    (hD₂ : D₂.figure = (ballExpr (rightExpr g) (RibbonDiagramB.id _)).figure)
    (D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary (fusedRow A B)))
    (hD : D.figure = (ballExpr (fusedExpr u (mate c) g) (RibbonDiagramB.id _)).figure)
    (hA₁ : (drawnBall M D₁).IsAdmissible) (hA₂ : (drawnBall M D₂).IsAdmissible)
    (hA : (drawnBall M D).IsAdmissible) :
    (λ_ (𝟙_ (Cob (cobordismLaws C)))).inv ≫
        ((Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D₁) hA₁ ≫
            Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary (leftRow A q))⟩)
              (T := ⟨((leftPlacement n).model P).decorate lS⟩)
              ((leftPlacement n).placeIso P _ lS hB₁)) ⊗ₘ
          (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D₂) hA₂ ≫
            Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary (wordRow (p :: B)))⟩)
              (T := ⟨(wordModel P').decorate lS'⟩)
              ((wordPlacement (m + 1)).placeIso P' _ lS' hB₂))) ≫
        (unionCob U ((leftPlacement n).model P) (wordModel P') (model X) hn).inv ≫
          glueMor G ha hb hl c =
      (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M D) hA ≫
          Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary (fusedRow A B))⟩)
            (T := ⟨((fusedPlacement n m).model Q).decorate l⟩)
            ((fusedPlacement n m).placeIso Q _ l hB)) ≫
        cylinderMor ((fusedPlacement n m).model Q) (model T) (Morphism.id T) l := by
  obtain ⟨Y, W, hW⟩ := exists_handle (swapGluing G) (fusionModel P P' U) (lS := lX)
    (l := l) hb ha hl (mate c)
  obtain ⟨-, -, -, -, q', hq, hfigW⟩ := id hW
  obtain ⟨Z, hgl⟩ := DecoratedCobordism.exists_isGluing
    (twoBalls M D₁ D₂ (fusionIso P P' U hn hB₁ hB₂)) W
  obtain ⟨j₁, j₂, hg, hsupp, hfst, hsnd, -⟩ := id hgl
  obtain ⟨L⟩ : Nonempty (fusionShape m).Lens := (fusionShape m).nonempty_lens
  have hδ : (0 : ℝ) < 1 / 64 := by norm_num
  obtain ⟨F, hF⟩ := exists_pairHomeo M (ballPair n L hδ (by norm_num : (1 / 64 : ℝ) ≤ 1 / 4))
    hg hq hδ
  obtain ⟨hfig₁, hfig₂⟩ := figure_extended hg hq hfigW hsupp hfst hsnd hb ha
  have hcore : 1 / 8 < (fusionShape m).core * (fusionShape m).wE := by
    have h := abs_div_wE_lt_core (m := m) (y := 1 / 8) (Or.inl (by norm_num))
    rw [abs_of_pos (div_pos (by norm_num) (fusionShape m).wE_pos),
      div_lt_iff₀ (fusionShape m).wE_pos] at h
    exact h
  obtain ⟨hreg, hfig⟩ := figureMap_fusion (M := M) (σ := fusionShape m) (L := L) (δ := 1 / 64)
    (χL := leftExt M j₁ j₂ q') (χR := rightExt M j₁ j₂ q')
    (χc := j₂ ∘ arcChart (fusionModel P P' U) (leftFoot P U) (rightFoot P' U) q' (1 / 4))
    (F := F) (D := D) hδ (by norm_num) rfl rfl hcore (fun j hj => abs_wordPos_lt_core hB₂ hj)
    (fun x y t ht => (apply_leftExt hg hq hδ le_rfl F hF x y ht).trans
      (congrArg M.σ (coneMap_cubeSpace (p := (x, y, t)) ht.1)))
    (fun x y t ht => apply_rightExt hg hq hδ le_rfl F hF x y ht)
    (fun z hw hu => arcExt_eq z hw hu)
    (fun z hz => regular_leftExt hg hz) (fun z hz => regular_rightExt hg hz)
    (fun z hz => regular_arcExt hg hq hz)
    (fun a ha H hH => by
      rw [hB₁] at ha
      obtain ⟨k, rfl⟩ := ha
      exact regular_leftExt_line hg hq k hH)
    (fun a ha H hH => by
      rw [hB₂] at ha
      obtain ⟨k, rfl⟩ := ha
      exact regular_rightExt_line hg hq k hH)
    hB₁ hB₂ u (mate c) g hD₁ hD₂ hD Z.graph.figure hfig₁ hfig₂
  exact homMk_fusion_of_figure ha hb hl c hA₁ hA₂ hA hB hW hq hgl hg hδ hF hlow hupp hleft hright
    (fun x hx hi => hreg x (mem_figure_of_isInteriorPoint Z hx hi))
    (hfig.trans (figure_drawnGraph M D).symm)

end BordismPresentation.ModularFunctor

end
