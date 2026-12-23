/-
Markings at the points of a homotopy fibre product over a marked part.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkedFibre
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkLifts

/-!
# Markings at the points of a homotopy fibre product

A point of the homotopy fibre product of a map `θ` into the 1- and 2-cells and of the projection
of a marked part is a point of each with a path between their images. Moving the markings of the
second point along the path marks the faces of the image of the first, naturally in the point,
and there is a marked point lying exactly over that image with these markings.

## Main definitions and results

* `BraidedDualizability.FramedPart.pathEdge`: the edge of a point of a homotopy fibre product.
* `BraidedDualizability.FramedPart.fibreVertexMark`, `app_fibreVertexMark`
* `BraidedDualizability.FramedPart.fibreVertexMark_map_first`, `fibreVertexMark_map_second`:
  naturality.
* `BraidedDualizability.FramedPart.exists_edge_fibreVertexMark`: along edges of points.
* `BraidedDualizability.FramedPart.exists_cellMark_fibreVertexMark`: the marked point.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace BraidedDualizability.FramedPart

section Edge

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The edge between the images of the two components of a point of a homotopy fibre product. -/
def pathEdge (w : (hoPullback f g) _⦋0⦌) : Z _⦋1⦌ :=
  prismSimplex (hoPullback.path f g) (𝟙 ⦋1⦌) ((hoPullback f g).σ 0 w)

/-- The edge starts at the image of the first component. -/
theorem δ_one_pathEdge (w : (hoPullback f g) _⦋0⦌) :
    Z.δ 1 (pathEdge w) = f.app (op ⦋0⦌) ((hoPullback.fst f g).app (op ⦋0⦌) w) := by
  rw [pathEdge, δ_prismSimplex, Category.comp_id,
    show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide,
    prismSimplex_const, ← hoPullback.condition₀]
  exact congrArg ((hoPullback.fst f g ≫ f).app (op ⦋0⦌)) (SSet.δ_comp_σ_succ_apply 0 w)

/-- The edge ends at the image of the second component. -/
theorem δ_zero_pathEdge (w : (hoPullback f g) _⦋0⦌) :
    Z.δ 0 (pathEdge w) = g.app (op ⦋0⦌) ((hoPullback.snd f g).app (op ⦋0⦌) w) := by
  rw [pathEdge, δ_prismSimplex, Category.comp_id,
    show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide,
    prismSimplex_const, ← hoPullback.condition₁]
  exact congrArg ((hoPullback.snd f g ≫ g).app (op ⦋0⦌)) (SSet.δ_comp_σ_self_apply 0 w)

/-- The edge is natural. -/
theorem pathEdge_map {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z')
    (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') (w : (hoPullback f g) _⦋0⦌) :
    pathEdge ((hoPullback.map α β γ h₁ h₂).app (op ⦋0⦌) w) =
      γ.app (op ⦋1⦌) (pathEdge w) := by
  rw [pathEdge, pathEdge, map_prismSimplex, ← SSet.σ_naturality_apply, prismSimplex_map,
    hoPullback.map_path]

end Edge

variable {n : ℕ} {J : Type w} [Category.{v} J] {B : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {M : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}} {p : M ⟶ rowObjects B}
  (hp : ∀ x, IsCovering (p.app x)) {j : J}
  {E : SimplicialObject (SimplicialObject SSet.{u})} {θ : E ⟶ (B.obj j).cells 1} {a b a' b' : ℕ}

/-- The points over which the markings are moved. -/
abbrev markedFibre (θ : E ⟶ (B.obj j).cells 1) (p : M ⟶ rowObjects B) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  hoPullbackRows θ (Bridge.cellsMap 1 ((markedPartι B p).app j))

/-- The marked point of a point of the fibre product. -/
abbrev fibrePart (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) :
    (((markedPart B p).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌ :=
  (((hoPullbackRows.snd θ (Bridge.cellsMap 1 ((markedPartι B p).app j))).app (op ⦋a⦌)).app
    (op ⦋b⦌)).app (op ⦋0⦌) w

/-- The edge of cells of a point of the fibre product. -/
abbrev fibreEdge (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) :
    ((B.obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋1⦌ :=
  pathEdge (f := (θ.app (op ⦋a⦌)).app (op ⦋b⦌))
    (g := ((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋a⦌)).app (op ⦋b⦌)) w

/-- The edge of cells ends at the image of the marked point. -/
theorem δ_zero_fibreEdge (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) :
    ((B.obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))).δ 0 (fibreEdge w) =
      (((markedPartι B p).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) (fibrePart w) :=
  δ_zero_pathEdge (f := (θ.app (op ⦋a⦌)).app (op ⦋b⦌))
    (g := ((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋a⦌)).app (op ⦋b⦌)) w

/-- The marking at a vertex of a point of the fibre product: that of its marked point, moved to
the image of the first point along the path. -/
def fibreVertexMark (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) (v : Fin (b + 1)) :
    (M.obj (j, op ⦋a⦌)) _⦋0⦌ :=
  pathStart (hp (j, op ⦋a⦌))
    (((B.obj j).map (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v).op).app (op ⦋1⦌) (fibreEdge w))
    (cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp (fibrePart w) v)
    (app_cellMark_eq_δ (K := cellIndex n ⦋a⦌ ⦋b⦌) hp (δ_zero_fibreEdge w) v)

/-- The marking lies over the face of the image of the first point. -/
theorem app_fibreVertexMark (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌)
    (v : Fin (b + 1)) :
    (p.app (j, op ⦋a⦌)).app (op ⦋0⦌) (fibreVertexMark hp w v) =
      ((B.obj j).map (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v).op).app (op ⦋0⦌)
        (((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌)
          ((((hoPullbackRows.fst θ (Bridge.cellsMap 1 ((markedPartι B p).app j))).app
            (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) w)) :=
  (app_pathStart _ _).trans ((SSet.δ_naturality_apply _ 1 _).symm.trans
    (congrArg (((B.obj j).map (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v).op).app (op ⦋0⦌))
      (δ_one_pathEdge (f := (θ.app (op ⦋a⦌)).app (op ⦋b⦌))
        (g := ((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋a⦌)).app (op ⦋b⦌)) w)))

/-- The markings along an operator of the first direction. -/
theorem fibreVertexMark_map_first (φ : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) (v : Fin (b + 1)) :
    fibreVertexMark hp ((((markedFibre θ p).map φ.op).app (op ⦋b⦌)).app (op ⦋0⦌) w) v =
      (M.map (Prod.mkHom (𝟙 j) φ.op)).app (op ⦋0⦌) (fibreVertexMark hp w v) :=
  let ψ := Bridge.cellsMap 1 ((markedPartι B p).app j)
  have h₁ := congrArg (fun t => t.app (op ⦋b⦌)) (θ.naturality φ.op).symm
  have h₂ := congrArg (fun t => t.app (op ⦋b⦌)) (ψ.naturality φ.op).symm
  pathStart_cellMark_map (K := cellIndex n ⦋a⦌ ⦋b⦌) (K' := cellIndex n ⦋a'⦌ ⦋b⦌) hp
    (cellIndexMap n φ (𝟙 ⦋b⦌)) v
    (fun _ => SimplexCategory.isTerminalZero.hom_ext _ _) (δ_zero_fibreEdge w)
    (congrArg (fun t => t.app (op ⦋0⦌) w) (hoPullback.map_snd _ _ _ h₁ h₂))
    (pathEdge_map _ _ _ h₁ h₂ w) _

/-- The markings along an operator of the second direction. -/
theorem fibreVertexMark_map_second (χ : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) (v : Fin (b' + 1)) :
    fibreVertexMark hp ((((markedFibre θ p).obj (op ⦋a⦌)).map χ.op).app (op ⦋0⦌) w) v =
      fibreVertexMark hp w (χ.toOrderHom v) :=
  let ψ := Bridge.cellsMap 1 ((markedPartι B p).app j)
  have h₁ := ((θ.app (op ⦋a⦌)).naturality χ.op).symm
  have h₂ := ((ψ.app (op ⦋a⦌)).naturality χ.op).symm
  (pathStart_cellMark_map (K := cellIndex n ⦋a⦌ ⦋b⦌) (K' := cellIndex n ⦋a⦌ ⦋b'⦌) hp
    (cellIndexMap n (𝟙 ⦋a⦌) χ) v
    (fun _ => SimplexCategory.isTerminalZero.hom_ext _ _) (δ_zero_fibreEdge w)
    (congrArg (fun t => t.app (op ⦋0⦌) w) (hoPullback.map_snd _ _ _ h₁ h₂))
    (pathEdge_map _ _ _ h₁ h₂ w) _).trans
    (congrArg (fun t => t.app (op ⦋0⦌) (fibreVertexMark hp w (χ.toOrderHom v)))
      (M.map_id (j, op ⦋a⦌)))

/-- **The markings along an edge of points.** Along an edge of points of one level the markings
are the ends of a marked edge over the face of the image of the first edge. -/
theorem exists_edge_fibreVertexMark (g : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋1⦌)
    (v : Fin (b + 1)) :
    ∃ r : (M.obj (j, op ⦋a⦌)) _⦋1⦌,
      (p.app (j, op ⦋a⦌)).app (op ⦋1⦌) r =
        ((B.obj j).map (markFace (cellIndex n ⦋a⦌ ⦋b⦌) v).op).app (op ⦋1⦌)
          (((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋1⦌)
            ((((hoPullbackRows.fst θ (Bridge.cellsMap 1 ((markedPartι B p).app j))).app
              (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋1⦌) g)) ∧
      ∀ i : Fin 2, (M.obj (j, op ⦋a⦌)).δ i r =
        fibreVertexMark hp ((((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)).δ i g) v := by
  let K := cellIndex n ⦋a⦌ ⦋b⦌
  let f := (θ.app (op ⦋a⦌)).app (op ⦋b⦌)
  let k := ((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋a⦌)).app (op ⦋b⦌)
  let F := (B.obj j).map (markFace K v).op
  obtain ⟨s, hs, hs₁, hs₀⟩ := exists_cellMark_edge (K := K) hp ((hoPullback.snd f k).app _ g) v
  have h₁ : ((hoPullback.path f k ≫ (ihom Δ[1]).map F) ≫ pathSpace.ev _ 1).app (op ⦋1⦌) g =
      F.app (op ⦋1⦌) (k.app (op ⦋1⦌) ((hoPullback.snd f k).app (op ⦋1⦌) g)) := by
    exact congrArg (fun t => t.app (op ⦋1⦌) g) ((Category.assoc _ _ _).trans
      ((congrArg (hoPullback.path f k ≫ ·) (pathSpace.map_ev _ _)).trans
        (hoPullback.condition₁_assoc f k F).symm))
  have h₀ : ((hoPullback.path f k ≫ (ihom Δ[1]).map F) ≫ pathSpace.ev _ 0).app (op ⦋1⦌) g =
      F.app (op ⦋1⦌) (f.app (op ⦋1⦌) ((hoPullback.fst f k).app (op ⦋1⦌) g)) := by
    exact congrArg (fun t => t.app (op ⦋1⦌) g) ((Category.assoc _ _ _).trans
      ((congrArg (hoPullback.path f k ≫ ·) (pathSpace.map_ev _ _)).trans
        (hoPullback.condition₀_assoc f k F).symm))
  obtain ⟨r, hr, hri⟩ := exists_edge_pathStart (hp (j, op ⦋a⦌))
    (hoPullback.path f k ≫ (ihom Δ[1]).map F) g (s := s) (hs.trans h₁.symm)
  refine ⟨r, hr.trans h₀, fun i => ?_⟩
  have e : (M.obj (j, op ⦋a⦌)).δ i s = cellMark (K := K) hp
      (fibrePart ((((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)).δ i g)) v := by
    refine Eq.trans ?_ (congrArg (fun t => cellMark (K := K) hp t v)
      (SSet.δ_naturality_apply (hoPullback.snd f k) i g).symm)
    fin_cases i
    · exact hs₀
    · exact hs₁
  refine (hri i _ ?_ (map_prismSimplex _ F _ _)).trans (pathStart_congr _ _ rfl e _)
  exact (congrArg _ e).trans (app_cellMark_eq_δ (K := K) hp (δ_zero_fibreEdge _) v)

/-- **The moved marked point.** A marked point lies exactly over the image of the first point, in
the component of the second one, with the moved markings. -/
theorem exists_cellMark_fibreVertexMark (hB : ∀ L, SSet.KanComplex ((B.obj j).obj L))
    (w : (((markedFibre θ p).obj (op ⦋a⦌)).obj (op ⦋b⦌)) _⦋0⦌) :
    ∃ c, (((markedPartι B p).app j).app (op (cellIndex n ⦋a⦌ ⦋b⦌))).app (op ⦋0⦌) c =
        ((θ.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌)
          ((((hoPullbackRows.fst θ (Bridge.cellsMap 1 ((markedPartι B p).app j))).app
            (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) w) ∧
      SSet.π₀.mk c = SSet.π₀.mk (fibrePart w) ∧
      ∀ v, cellMark (K := cellIndex n ⦋a⦌ ⦋b⦌) hp c v = fibreVertexMark hp w v := by
  obtain ⟨c, h, h₀, h'⟩ := exists_cellMark_of_edge (K := cellIndex n ⦋a⦌ ⦋b⦌) hp hB
    (fibrePart w) (fibreEdge w) (δ_zero_fibreEdge w)
  exact ⟨c, h.trans (δ_one_pathEdge (f := (θ.app (op ⦋a⦌)).app (op ⦋b⦌))
    (g := ((Bridge.cellsMap 1 ((markedPartι B p).app j)).app (op ⦋a⦌)).app (op ⦋b⦌)) w), h₀, h'⟩

end BraidedDualizability.FramedPart

end
