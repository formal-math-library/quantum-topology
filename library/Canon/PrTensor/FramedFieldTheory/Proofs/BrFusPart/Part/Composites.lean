/-
Composites of valid 1-cells and good 2-cells of a pointed presented space over `BrFus`.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Pointed.Laws
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedNaturality
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.CompositePointings

/-!
# Composites over `BrFus`

A triangle of the homotopy bicategory makes its long side the composite of the short ones, and a
cell between two triangles carries on the long sides the horizontal composite of its values on
the short ones. So composites of valid 1-cells are valid and composites of good 2-cells are good,
as pointings compose and good 2-morphisms are closed under whiskering and composition.

* `BraidedDualizability.Reading.exists_iso_of_triangle`, `exists_iso_of_triangles`.
* `BraidedDualizability.RigidField.isValidCell_comp`, `isGoodCell_comp_zero`,
  `isGoodCell_comp_one`: the composites.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Theorem 5.21.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.Reading

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}

/-- **The long side of a triangle over two 1-morphisms is their composite.** -/
theorem exists_iso_of_triangle {ω : levelPoint W 2} {f : a ⟶ b} {g : b ⟶ c}
    (hf : f.edge = levelMap (SimplexCategory.δ (2 : Fin 3)) ω)
    (hg : g.edge = levelMap (SimplexCategory.δ (0 : Fin 3)) ω) :
    ∃ f₁ : a ⟶ c, f₁.edge = levelMap (SimplexCategory.δ (1 : Fin 3)) ω ∧
      Nonempty (f₁ ≅ f ≫ g) := by
  let α : h.isPinned.Cell (edgeOf W ω 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk ((levelMap_δ_two_self ω).symm.trans hf.symm))
  let β : h.isPinned.Cell (edgeOf W ω 1 2) g.edge :=
    eqToHom (congrArg HoPoint.mk ((levelMap_δ_zero_self ω).symm.trans hg.symm))
  refine ⟨{ edge := edgeOf W ω 0 2
            start_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).1).trans
              (markAt_eq_of_cell (by decide) α).1
            end_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).2).trans
              (markAt_eq_of_cell (by decide) β).2 }, (levelMap_δ_one_self ω).symm, ⟨?_⟩⟩
  exact isoOfCell (@asIso _ _ _ _
    (bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α β) (isIso_bracket _ _))

/-- A cell with a named arrow is that cell, up to the names of its ends. -/
theorem comp_eqToHom_of_arrow {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (ep : p = p') (eq : q = q') (s : p ⟶ q) (t : p' ⟶ q')
    (e : HoPoint.arrow s = HoPoint.arrow t) : s ≫ eqToHom eq = eqToHom ep ≫ t := by
  subst ep eq
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, HoPoint.arrow_injective e]

/-- **A cell between two triangles carries on their long sides the horizontal composite of its
values on the short sides.** -/
theorem exists_iso_of_triangles {G : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌} {f f' : a ⟶ b} {g g' : b ⟶ c}
    {φ : f ⟶ f'} {ψ : g ⟶ g'}
    (hφ : HoPoint.arrow φ = HoArrow.ofEdge
      (((W.map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) G))
    (hψ : HoPoint.arrow ψ = HoArrow.ofEdge
      (((W.map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) G)) :
    ∃ (f₁ f₂ : a ⟶ c) (ν : f₁ ⟶ f₂) (i : f₁ ≅ f ≫ g) (i' : f₂ ≅ f' ≫ g'),
      HoPoint.arrow ν = HoArrow.ofEdge
          (((W.map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋1⦌)).app (op ⦋0⦌) G) ∧
        i.hom ≫ (φ ▷ g ≫ f' ◁ ψ) = ν ≫ i'.hom := by
  obtain ⟨Θ, hΘ⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2) (HoArrow.ofEdge G)
    (p := ⟨edgeSource (W _⦋2⦌) G⟩) (q := ⟨edgeTarget (W _⦋2⦌) G⟩) rfl rfl
  let ω := edgeSource (W _⦋2⦌) G
  let ω' := edgeTarget (W _⦋2⦌) G
  have hface : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {x y : levelPoint W 1} (hx : levelMap θ ω = x)
      (hy : levelMap θ ω' = y), HoPoint.arrow (h.isPinned.face θ hx hy Θ) =
        HoArrow.ofEdge (((W.map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌) G) := fun θ x y hx hy => by
    rw [IsPinned.arrow_face, hΘ, HoArrow.map_ofEdge]
  have ef := hφ.trans (hface _ (levelMap_δ_two_self ω) (levelMap_δ_two_self ω')).symm
  have eg := hψ.trans (hface _ (levelMap_δ_zero_self ω) (levelMap_δ_zero_self ω')).symm
  have e₁ : (⟨edgeOf W ω 0 1⟩ : HoPoint (h.isPinned.segal 1)) = ⟨f.edge⟩ :=
    congrArg HoPoint.mk (congrArg HoArrow.src ef).symm
  have e₁' : (⟨edgeOf W ω' 0 1⟩ : HoPoint (h.isPinned.segal 1)) = ⟨f'.edge⟩ :=
    congrArg HoPoint.mk (congrArg HoArrow.tgt ef).symm
  have e₂ : (⟨edgeOf W ω 1 2⟩ : HoPoint (h.isPinned.segal 1)) = ⟨g.edge⟩ :=
    congrArg HoPoint.mk (congrArg HoArrow.src eg).symm
  have e₂' : (⟨edgeOf W ω' 1 2⟩ : HoPoint (h.isPinned.segal 1)) = ⟨g'.edge⟩ :=
    congrArg HoPoint.mk (congrArg HoArrow.tgt eg).symm
  let α : h.isPinned.Cell (edgeOf W ω 0 1) f.edge := eqToHom e₁
  let α' : h.isPinned.Cell (edgeOf W ω' 0 1) f'.edge := eqToHom e₁'
  let β : h.isPinned.Cell (edgeOf W ω 1 2) g.edge := eqToHom e₂
  let β' : h.isPinned.Cell (edgeOf W ω' 1 2) g'.edge := eqToHom e₂'
  let ν := h.isPinned.face _ (levelMap_δ_one_self ω) (levelMap_δ_one_self ω') Θ
  refine ⟨{ edge := edgeOf W ω 0 2
            start_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).1).trans
              (markAt_eq_of_cell (by decide) α).1
            end_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).2).trans
              (markAt_eq_of_cell (by decide) β).2 },
    { edge := edgeOf W ω' 0 2
      start_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).1).trans
        (markAt_eq_of_cell (by decide) α').1
      end_eq := (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ (by decide)).2).trans
        (markAt_eq_of_cell (by decide) β').2 }, ν,
    isoOfCell (@asIso _ _ _ _
      (bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α β) (isIso_bracket _ _)),
    isoOfCell (@asIso _ _ _ _
      (bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) α' β')
      (isIso_bracket _ _)), hface _ _ _, ?_⟩
  exact bracket_whisker_eq_face_two (h := h) Θ
    (comp_eqToHom_of_arrow e₁ e₁' _ φ ef.symm) (comp_eqToHom_of_arrow e₂ e₂' _ ψ eg.symm)

/-- **The long side of a triangle of cells between two edges is the composite of its short
sides.** -/
theorem exists_comp_of_triangle {t : ((W _⦋1⦌) _⦋2⦌) _⦋0⦌} {f f' g g' : a ⟶ b} {φ : f ⟶ f'}
    {ψ : g ⟶ g'}
    (hφ : HoPoint.arrow φ = HoArrow.ofEdge
      (((W _⦋1⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app (op ⦋0⦌) t))
    (hψ : HoPoint.arrow ψ = HoArrow.ofEdge
      (((W _⦋1⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app (op ⦋0⦌) t)) :
    ∃ (χ : f ⟶ g') (e : f' = g), χ = φ ≫ eqToHom e ≫ ψ ∧ HoPoint.arrow χ = HoArrow.ofEdge
      (((W _⦋1⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) t) := by
  have ht := HoArrow.isComposite_of_triangle (X := W _⦋1⦌) t
  obtain rfl : f' = g := FFT.markedArr_ext
    ((congrArg HoArrow.tgt hφ).trans (ht.endpoints.1.trans (congrArg HoArrow.src hψ).symm))
  refine ⟨φ ≫ ψ, rfl, by rw [eqToHom_refl, Category.id_comp],
    HoArrow.IsComposite.unique (h.isPinned.segal 1) ?_ ht⟩
  have hc := HoPoint.isComposite_arrow (hZ := h.isPinned.segal 1) φ ψ
  exact (congrArg₂ (fun s t => HoArrow.IsComposite s t _) hφ hψ).mp hc

end BraidedDualizability.Reading

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  (P : BrTensPresentation (⊤ : SubBrTens k) A) {e : (A.obj (0 : ℕ)).Obj}
  (hP : BrTensPresentation.IsStrictAtUnitTwo P e) (R : SubBrTens k)

/-- An edge with a valid pointing between two points. -/
def IsValidEdge (p q : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌)
    (x : levelPoint (pinned ((A.obj (1 : ℕ)).cells 1)) 1) : Prop :=
  ∃ f : (⟨pointEnd p⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd q⟩, f.edge = x ∧
    ∃ π : unitArr P hP q ⟶ unitArr P hP p ≫ f, IsValid P (markedComparison P.complete) R π

/-- A cell between edges, good for some pointings of its sides between two points. -/
def IsGoodEdge (p q : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌)
    (x : (((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ (f f' : (⟨pointEnd p⟩ : levelHomotopyBicat P.complete.1.1) ⟶ ⟨pointEnd q⟩) (μ : f ⟶ f')
    (π : unitArr P hP q ⟶ unitArr P hP p ≫ f) (σ : unitArr P hP q ⟶ unitArr P hP p ≫ f'),
      HoPoint.arrow μ = HoArrow.ofEdge x ∧
        IsGood P (markedComparison P.complete) R π σ (unitArr P hP p ◁ μ)

variable {P hP R}

/-- A 1-cell cut out of a larger cell is valid when its edge is. -/
theorem isValidCell_restrictPoint {a b : ℕ}
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌)
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋0⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    IsValidCell P hP R (restrictPoint θ χ z) ↔
      IsValidEdge P hP R (vertexPointAt P hP R z (θ.toOrderHom 0))
        (vertexPointAt P hP R z (θ.toOrderHom 1))
        ((((pinned ((A.obj (1 : ℕ)).cells 1)).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌)
          ((((pinned ((A.obj (1 : ℕ)).cells 1)).obj (op ⦋a⦌)).map χ.op).app (op ⦋0⦌)
            (repointedPin z))) := by
  change IsValidEdge P hP R (vertexPointAt P hP R (restrictPoint θ χ z) 0)
    (vertexPointAt P hP R (restrictPoint θ χ z) 1) (repointedPin (restrictPoint θ χ z)) ↔ _
  rw [vertexPointAt, vertexPointAt, repointedObject_restrictPoint, repointedObject_restrictPoint,
    repointedPin_restrictPoint]

/-- A 2-cell cut out of a larger cell is good when its cell of edges is. -/
theorem isGoodCell_restrictPoint {a b : ℕ}
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋a⦌ ⦋b⦌))) _⦋0⦌)
    (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋a⦌) (χ : (⦋1⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    IsGoodCell P hP R (restrictPoint θ χ z) ↔
      IsGoodEdge P hP R (vertexPointAt P hP R z (θ.toOrderHom 0))
        (vertexPointAt P hP R z (θ.toOrderHom 1))
        ((((pinned ((A.obj (1 : ℕ)).cells 1)).map θ.op).app (op ⦋1⦌)).app (op ⦋0⦌)
          ((((pinned ((A.obj (1 : ℕ)).cells 1)).obj (op ⦋a⦌)).map χ.op).app (op ⦋0⦌)
            (repointedPin z))) := by
  change IsGoodEdge P hP R (vertexPointAt P hP R (restrictPoint θ χ z) 0)
    (vertexPointAt P hP R (restrictPoint θ χ z) 1) (repointedPin (restrictPoint θ χ z)) ↔ _
  rw [vertexPointAt, vertexPointAt, repointedObject_restrictPoint, repointedObject_restrictPoint,
    repointedPin_restrictPoint]

variable (hR : R.IsBrFus)
include hR

/-- Every 1-morphism is reached by the comparison, so the closure laws hold. -/
theorem closed_markedComparison : Closed P (markedComparison P.complete) R :=
  FFT.closed_of_isBrFus hR fun x y => essSurj_markedHom P.complete x y

/-- An invertible 2-morphism between validly pointed 1-morphisms is good. -/
theorem isGood_markedComparison_of_isIso {x : levelHomotopyBicat P.complete.1.1}
    {q t t' : labelObj P (markedComparison P.complete)
      (vectObj P (markedComparison P.complete)) ⟶ x} {π : q ⟶ t} {σ : q ⟶ t'}
    (hπ : IsValid P (markedComparison P.complete) R π)
    (hσ : IsValid P (markedComparison P.complete) R σ) (μ : t ⟶ t') [IsIso μ] :
    IsGood P (markedComparison P.complete) R π σ μ :=
  FFT.isGood_of_isIso hR (fun x y => essSurj_markedHom P.complete x y) hπ hσ μ

/-- Composites of valid edges are valid. -/
theorem IsValidEdge.comp {ω : levelPoint (pinned ((A.obj (1 : ℕ)).cells 1)) 2}
    {p q r : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (h₂ : IsValidEdge P hP R p q (levelMap (SimplexCategory.δ (2 : Fin 3)) ω))
    (h₀ : IsValidEdge P hP R q r (levelMap (SimplexCategory.δ (0 : Fin 3)) ω)) :
    IsValidEdge P hP R p r (levelMap (SimplexCategory.δ (1 : Fin 3)) ω) := by
  obtain ⟨f, hf, π, hπ⟩ := h₂
  obtain ⟨g, hg, σ, hσ⟩ := h₀
  obtain ⟨f₁, hf₁, ⟨i⟩⟩ := exists_iso_of_triangle hf hg
  exact ⟨f₁, hf₁, _, (closed_markedComparison hR).isValid_composite hπ hσ i.symm⟩

/-- Horizontal composites of good cells between edges are good. -/
theorem IsGoodEdge.comp_zero {G : (((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {p q r : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (h₂ : IsGoodEdge P hP R p q
      ((((pinned ((A.obj (1 : ℕ)).cells 1)).map (SimplexCategory.δ (2 : Fin 3)).op).app
        (op ⦋1⦌)).app (op ⦋0⦌) G))
    (h₀ : IsGoodEdge P hP R q r
      ((((pinned ((A.obj (1 : ℕ)).cells 1)).map (SimplexCategory.δ (0 : Fin 3)).op).app
        (op ⦋1⦌)).app (op ⦋0⦌) G)) :
    IsGoodEdge P hP R p r
      ((((pinned ((A.obj (1 : ℕ)).cells 1)).map (SimplexCategory.δ (1 : Fin 3)).op).app
        (op ⦋1⦌)).app (op ⦋0⦌) G) := by
  obtain ⟨f, f', φ, π, π', hφ, hG₂⟩ := h₂
  obtain ⟨g, g', ψ, σ, σ', hψ, hG₀⟩ := h₀
  obtain ⟨f₁, f₂, ν, i, i', hν, hi⟩ := exists_iso_of_triangles hφ hψ
  exact ⟨f₁, f₂, ν, _, _, hν,
    (closed_markedComparison hR).isGood_composite hG₂ hG₀ i.symm i'.symm
      (by rw [(Iso.eq_inv_comp i).2 hi, Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc,
        Iso.hom_inv_id, Category.comp_id])⟩

/-- Vertical composites of good cells between edges are good. -/
theorem IsGoodEdge.comp_one {t : (((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋2⦌) _⦋0⦌}
    {p q : ((pointFibre A e).obj (1 : ℕ)) _⦋0⦌}
    (h₂ : IsGoodEdge P hP R p q
      ((((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌).map (SimplexCategory.δ (2 : Fin 3)).op).app
        (op ⦋0⦌) t))
    (h₀ : IsGoodEdge P hP R p q
      ((((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌).map (SimplexCategory.δ (0 : Fin 3)).op).app
        (op ⦋0⦌) t)) :
    IsGoodEdge P hP R p q
      ((((pinned ((A.obj (1 : ℕ)).cells 1)) _⦋1⦌).map (SimplexCategory.δ (1 : Fin 3)).op).app
        (op ⦋0⦌) t) := by
  obtain ⟨f, f', φ, π, π', hφ, hG₂⟩ := h₂
  obtain ⟨g, g', ψ, σ, σ', hψ, hG₀⟩ := h₀
  obtain ⟨χ, rfl, hχ, hν⟩ := exists_comp_of_triangle hφ hψ
  rw [eqToHom_refl, Category.id_comp] at hχ
  subst hχ
  have hC := closed_markedComparison (P := P) hR
  have hall := hC.isGood_comp (hC.isGood_comp hG₂
    (isGood_markedComparison_of_isIso hR hG₂.target hG₀.source (𝟙 _))) hG₀
  rw [Category.comp_id, ← whiskerLeft_comp] at hall
  exact ⟨f, g', φ ≫ ψ, π, σ', hν, hall⟩

/-- **Valid 1-cells compose.** -/
theorem isValidCell_comp
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋0⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌ := fun j =>
      (((pointed P hP R).obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋0⦌))).op).app (op ⦋0⦌) z
    IsValidCell P hP R (face 2) → IsValidCell P hP R (face 0) → IsValidCell P hP R (face 1) := by
  intro face h₂ h₀
  have h₂' := (isValidCell_restrictPoint z (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋0⦌)).1 h₂
  have h₀' := (isValidCell_restrictPoint z (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋0⦌)).1 h₀
  refine (isValidCell_restrictPoint z (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌)).2 ?_
  simp only [op_id, CategoryTheory.Functor.map_id] at h₂' h₀' ⊢
  exact IsValidEdge.comp hR h₂' h₀'

/-- **Good 2-cells compose horizontally.** -/
theorem isGoodCell_comp_zero
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋2⦌ ⦋1⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      (((pointed P hP R).obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (SimplexCategory.δ j) (𝟙 ⦋1⦌))).op).app (op ⦋0⦌) z
    IsGoodCell P hP R (face 2) → IsGoodCell P hP R (face 0) → IsGoodCell P hP R (face 1) := by
  intro face h₂ h₀
  have h₂' := (isGoodCell_restrictPoint z (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).1 h₂
  have h₀' := (isGoodCell_restrictPoint z (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).1 h₀
  refine (isGoodCell_restrictPoint z (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).2 ?_
  simp only [op_id, CategoryTheory.Functor.map_id] at h₂' h₀' ⊢
  exact IsGoodEdge.comp_zero hR h₂' h₀'

/-- **Good 2-cells compose vertically.** -/
theorem isGoodCell_comp_one
    (z : (((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋2⦌))) _⦋0⦌) :
    let face : Fin 3 → (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌ := fun j =>
      (((pointed P hP R).obj (1 : ℕ)).map ((cellIndexFunctor 1 4).map
        (Prod.mkHom (𝟙 ⦋1⦌) (SimplexCategory.δ j))).op).app (op ⦋0⦌) z
    IsGoodCell P hP R (face 2) → IsGoodCell P hP R (face 0) → IsGoodCell P hP R (face 1) := by
  intro face h₂ h₀
  have h₂' := (isGoodCell_restrictPoint z (𝟙 ⦋1⦌) (SimplexCategory.δ (2 : Fin 3))).1 h₂
  have h₀' := (isGoodCell_restrictPoint z (𝟙 ⦋1⦌) (SimplexCategory.δ (0 : Fin 3))).1 h₀
  refine (isGoodCell_restrictPoint z (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 3))).2 ?_
  simp only [op_id, CategoryTheory.Functor.map_id] at h₂' h₀' ⊢
  exact IsGoodEdge.comp_one hR h₂' h₀'

end BraidedDualizability.RigidField

end
