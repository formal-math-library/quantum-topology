/-
Chains of pointed objects from simplices with points at their vertices.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Chain

/-!
# Chains from simplices with points

A simplex of a marked space with an edge from one mark to each of its vertices gives a chain of
pointed objects: its edges, with the brackets of its triangles and the cells from its degenerate
edges to identities. The chain of the image of a simplex is the image of the chain, as data.

## Main definitions and results

* `BraidedDualizability.FFT.PointedSimplex`, `PointedSimplex.chain`
* `BraidedDualizability.FFT.PointedSimplex.chain_image`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

section Congr

/-- An arrow after an equality of points has the arrow it has without. -/
theorem arrow_eqToHom_comp {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {x y z : HoPoint hZ} (e : x = y) (α : y ⟶ z) :
    HoPoint.arrow (eqToHom e ≫ α) = HoPoint.arrow α := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- Arrows between equal points are inverse to equal arrows. -/
theorem arrow_inv_congr {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {x y x' y' : HoPoint hZ} (ex : x = x') (ey : y = y') {u : x ≅ y} {v : x' ≅ y'}
    (e : HoPoint.arrow u.hom = HoPoint.arrow v.hom) :
    HoPoint.arrow u.inv = HoPoint.arrow v.inv := by
  subst ex ey
  obtain rfl : u = v := Iso.ext (HoPoint.arrow_injective e)
  rfl

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

/-- The image of an identity is an equality. -/
theorem mapCell_one {W' : SimplicialObject (SimplicialObject SSet.{u})} (hW : IsPinned W)
    (hW' : IsPinned W') (φ : W ⟶ W') {n : ℕ} {x : levelPoint W n} {x' y' : levelPoint W' n}
    (hx : mapPoint φ x = x') (hy : mapPoint φ x = y') :
    hW.mapCell hW' φ hx hy (𝟙 (⟨x⟩ : HoPoint (hW.segal n))) =
      eqToHom (congrArg HoPoint.mk (hx.symm.trans hy)) := by
  subst hx hy
  exact hW.mapCell_id hW' φ

/-- A face of an equality is an equality. -/
theorem face_eqToHom (hW : IsPinned W) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) {x y : levelPoint W n}
    {x' y' : levelPoint W m} (hx : levelMap θ x = x') (hy : levelMap θ y = y') (e : x = y) :
    hW.face θ hx hy (eqToHom (congrArg HoPoint.mk e)) =
      eqToHom (congrArg HoPoint.mk (hx.symm.trans ((congrArg (levelMap θ) e).trans hy))) := by
  subst e hx hy
  exact hW.face_id θ rfl

variable {S : Type u} {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}
  {a b c a' b' c' : MarkedBicat h}
  {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
  {i' j' k' : Fin (M + 1)}

/-- Unit cells at equal vertices are equal. -/
theorem arrow_unitCell_congr (ea : a = a')
    (ev : levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋M⦌ i') ω')
    (hi : markAt σ ω i = a.mark) (hi' : markAt σ ω' i' = a'.mark) :
    HoPoint.arrow (unitCell ω i hi) = HoPoint.arrow (unitCell ω' i' hi') := by
  subst ea
  have ee : edgeOf W ω i i = edgeOf W ω' i' i' :=
    (levelMap_σ_vertex ω i).symm.trans ((congrArg _ ev).trans (levelMap_σ_vertex ω' i'))
  refine Eq.trans (congrArg HoPoint.arrow ?_)
    (arrow_eqToHom_comp (congrArg HoPoint.mk ee) _)
  rw [unitCell, unitCell, vertexCell, vertexCell, ← face_eqToHom h.isPinned _
    (levelMap_σ_vertex ω i) (levelMap_σ_vertex ω' i') ev]
  refine Eq.trans (congrArg (h.isPinned.face _ _ _) ?_) (h.isPinned.face_comp _ _ _ _ _ _)
  exact h.isPinned.cell_zero_eq _ _

/-- Brackets in equal triangles of equal arrows are equal. -/
theorem arrow_bracket_congr (ea : a = a') (eb : b = b') (ec : c = c') {f : MarkedArr h a b}
    {g : MarkedArr h b c} {f' : MarkedArr h a' b'} {g' : MarkedArr h b' c'}
    (ef : f.edge = f'.edge) (eg : g.edge = g'.edge)
    {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (et : triangleOf W ω i j k = triangleOf W ω' i' j' k')
    {α : h.isPinned.Cell (edgeOf W ω i j) f.edge} {β : h.isPinned.Cell (edgeOf W ω j k) g.edge}
    {α' : h.isPinned.Cell (edgeOf W ω' i' j') f'.edge}
    {β' : h.isPinned.Cell (edgeOf W ω' j' k') g'.edge}
    (hα : HoPoint.arrow α = HoPoint.arrow α') (hβ : HoPoint.arrow β = HoPoint.arrow β') :
    HoPoint.arrow (bracket hij hjk α β) = HoPoint.arrow (bracket hij' hjk' α' β') := by
  subst ea eb ec
  obtain rfl := markedArr_ext ef
  obtain rfl := markedArr_ext eg
  have e₂ : edgeOf W ω i j = edgeOf W ω' i' j' :=
    (IsPinned.levelMap_δ_two ω i j k).symm.trans
      ((congrArg _ et).trans (IsPinned.levelMap_δ_two ω' i' j' k'))
  have e₀ : edgeOf W ω j k = edgeOf W ω' j' k' :=
    (IsPinned.levelMap_δ_zero ω hij hjk).symm.trans
      ((congrArg _ et).trans (IsPinned.levelMap_δ_zero ω' hij' hjk'))
  obtain rfl : α = eqToHom (congrArg HoPoint.mk e₂) ≫ α' :=
    HoPoint.arrow_injective (hα.trans (arrow_eqToHom_comp _ _).symm)
  obtain rfl : β = eqToHom (congrArg HoPoint.mk e₀) ≫ β' :=
    HoPoint.arrow_injective (hβ.trans (arrow_eqToHom_comp _ _).symm)
  rw [← paste_bracket (hij' := hij') (hjk' := hjk'),
    paste_eq_face h.isPinned (eqToHom (congrArg HoPoint.mk et)) (face_eqToHom h.isPinned _ _ _ et)
      (face_eqToHom h.isPinned _ _ _ et), face_eqToHom h.isPinned _ _ _ et, arrow_eqToHom_comp]

end Congr

/-- A simplex of a marked space with an edge from one mark to each of its vertices. -/
structure PointedSimplex {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} (h : IsMarked σ) (n : ℕ) where
  /-- The simplex. -/
  simplex : levelPoint W n
  /-- The mark the points start at. -/
  base : S
  /-- The points. -/
  point : Fin (n + 1) → levelPoint W 1
  point_start : ∀ i, markOf σ (startOf (point i)) = base
  point_end : ∀ i, markOf σ (endOf (point i)) = markAt σ simplex i

namespace PointedSimplex

variable {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'}
  {h' : IsMarked σ'} {n m : ℕ}

/-- An edge of the simplex as an edge between marks. -/
abbrev arr (P : PointedSimplex h n) (i j : Fin (n + 1)) (hij : i ≤ j) :
    MarkedArr h ⟨markAt σ P.simplex i⟩ ⟨markAt σ P.simplex j⟩ where
  edge := edgeOf W P.simplex i j
  start_eq := congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ hij).1
  end_eq := congrArg (markOf σ) (IsPinned.levelMap_edge_vertex _ hij).2

/-- The chain of a pointed simplex. -/
noncomputable def chain (P : PointedSimplex h n) : ChainData h n where
  base := ⟨P.base⟩
  obj i := ⟨markAt σ P.simplex i⟩
  point i := ⟨P.point i, P.point_start i, P.point_end i⟩
  arr := P.arr
  unit i := (asIso (unitCell (a := ⟨markAt σ P.simplex i⟩) P.simplex i rfl)).symm
  comp i j l hij hjl :=
    (@asIso _ _ _ _ (bracket (f := P.arr i j hij) (g := P.arr j l hjl) hij hjl (𝟙 _) (𝟙 _))
      (isIso_bracket _ _)).symm

/-- The image of a pointed simplex under a map of marked spaces, restricted along a monotone
map. -/
noncomputable def image (P : PointedSimplex h n) (F : MarkMap h h')
    (θ : Fin (m + 1) →o Fin (n + 1)) : PointedSimplex h' m where
  simplex := levelMap (SimplexCategory.mkHom θ) (mapPoint F.space P.simplex)
  base := F.marks P.base
  point i := mapPoint F.space (P.point (θ i))
  point_start _ := (congrArg (markOf σ') (levelMap_mapPoint F.space _ _)).trans
    ((F.markOf_mapPoint _).trans (congrArg F.marks (P.point_start _)))
  point_end i := (congrArg (markOf σ') (levelMap_mapPoint F.space _ _)).trans
    ((F.markOf_mapPoint _).trans ((congrArg F.marks (P.point_end _)).trans
      ((congrArg (markOf σ') ((IsPinned.levelMap_levelMap (θ := SimplexCategory.mkHom θ)
        (SimplexCategory.const_comp _ (SimplexCategory.mkHom θ) i) _).trans
        (levelMap_mapPoint F.space _ _))).trans (F.markOf_mapPoint _)).symm))

/-- The vertices of a restricted simplex. -/
theorem image_vertex (P : PointedSimplex h n) (F : MarkMap h h')
    (θ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    levelMap (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ i)) (mapPoint F.space P.simplex) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋m⦌ i) (P.image F θ).simplex :=
  (IsPinned.levelMap_levelMap (θ := SimplexCategory.mkHom θ)
    (SimplexCategory.const_comp _ (SimplexCategory.mkHom θ) i) _).symm

/-- The objects of the chain of an image. -/
theorem image_obj (P : PointedSimplex h n) (F : MarkMap h h')
    (θ : Fin (m + 1) →o Fin (n + 1)) (i : Fin (m + 1)) :
    F.obj (P.chain.obj (θ i)) = (P.image F θ).chain.obj i :=
  congrArg MarkedBicat.mk ((F.markAt_mapPoint (a := P.chain.obj (θ i)) rfl).symm.trans
    (congrArg (markOf σ') (P.image_vertex F θ i)))

/-- The edges of an image. -/
theorem image_edge (P : PointedSimplex h n) (F : MarkMap h h')
    (θ : Fin (m + 1) →o Fin (n + 1)) {i j : Fin (m + 1)} (hij : i ≤ j) :
    edgeOf W' (mapPoint F.space P.simplex) (θ i) (θ j) =
      edgeOf W' (P.image F θ).simplex i j :=
  (IsPinned.levelMap_levelMap (θ := SimplexCategory.mkHom θ)
    (φ := SimplexCategory.mkOfLe i (max i j) (le_max_left _ _))
    (ψ := SimplexCategory.mkOfLe (θ i) (max (θ i) (θ j)) (le_max_left _ _))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by
      fin_cases q <;> simp [SimplexCategory.mkOfLe, SimplexCategory.mkHom, max_eq_right hij,
        max_eq_right (θ.monotone hij)]))) _).symm

/-- The triangles of an image. -/
theorem image_triangle (P : PointedSimplex h n) (F : MarkMap h h')
    (θ : Fin (m + 1) →o Fin (n + 1)) {i j l : Fin (m + 1)} (hij : i ≤ j) (hjl : j ≤ l) :
    triangleOf W' (mapPoint F.space P.simplex) (θ i) (θ j) (θ l) =
      triangleOf W' (P.image F θ).simplex i j l :=
  (IsPinned.levelMap_levelMap (θ := SimplexCategory.mkHom θ)
    (φ := SimplexCategory.mkOfLeComp i (max i j) (max (max i j) l) (le_max_left _ _)
      (le_max_left _ _))
    (ψ := SimplexCategory.mkOfLeComp (θ i) (max (θ i) (θ j)) (max (max (θ i) (θ j)) (θ l))
      (le_max_left _ _) (le_max_left _ _))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun q ↦ by
      fin_cases q <;> simp [SimplexCategory.mkOfLeComp, SimplexCategory.mkHom, max_eq_right hij,
        max_eq_right hjl, max_eq_right (θ.monotone hij), max_eq_right (θ.monotone hjl)]))) _).symm

/-- The chain of an image is the image of the chain. -/
theorem chain_image (P : PointedSimplex h n) (F : MarkMap h h')
    (θ : Fin (m + 1) →o Fin (n + 1)) : P.chain.image F θ = (P.image F θ).chain := by
  refine ChainData.ext' rfl (funext (P.image_obj F θ)) (fun _ ↦ rfl)
    (fun i j hij ↦ (IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ hij))
    (fun i ↦ ?_) (fun i j l hij hjl ↦ ?_)
  · refine arrow_inv_congr (u := ((P.chain.image F θ).unit i).symm)
      (v := ((P.image F θ).chain.unit i).symm) (congrArg HoPoint.mk
        ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ le_rfl)))
      (congrArg (fun x ↦ (idArr x).point) (P.image_obj F θ i)) ?_
    refine Eq.trans (congrArg HoPoint.arrow ?_) ((arrow_eqToHom_comp (congrArg HoPoint.mk
      (IsPinned.mapPoint_edgeOf F.space P.simplex (θ i) (θ i))) _).trans
        (arrow_unitCell_congr (P.image_obj F θ i) (P.image_vertex F θ i)
          (F.markAt_mapPoint (a := P.chain.obj (θ i)) rfl) rfl))
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (F.toArr_unitCell (a := P.chain.obj (θ i)) rfl))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) ?_
    refine ((congrArg _ (Category.id_comp (obj := HoPoint (h.isPinned.segal 1)) _).symm).trans
      (h.isPinned.mapCell_comp h'.isPinned F.space _ _)).trans (congrArg (· ≫ _) ?_)
    exact mapCell_one _ _ _ _ _
  · refine arrow_inv_congr (u := ((P.chain.image F θ).comp i j l hij hjl).symm)
      (v := ((P.image F θ).chain.comp i j l hij hjl).symm) (congrArg HoPoint.mk
        ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ (hij.trans hjl))))
      ?_ ?_
    · have key : ∀ {a a' b b' c c' : MarkedBicat h'} (_ : a = a') (_ : b = b') (_ : c = c')
          (f : MarkedArr h' a b) (g : MarkedArr h' b c) (f' : MarkedArr h' a' b')
          (g' : MarkedArr h' b' c'), f.edge = f'.edge → g.edge = g'.edge →
          (compArr f g).point = (compArr f' g').point := by
        rintro a _ b _ c _ rfl rfl rfl f g f' g' ef eg
        rw [markedArr_ext ef, markedArr_ext eg]
      exact key (P.image_obj F θ i) (P.image_obj F θ j) (P.image_obj F θ l) _ _ _ _
        ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ hij))
        ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ hjl))
    refine Eq.trans (congrArg HoPoint.arrow ?_) ((arrow_eqToHom_comp (congrArg HoPoint.mk
      (IsPinned.mapPoint_edgeOf F.space P.simplex (θ i) (θ l))) _).trans
        (arrow_bracket_congr (hij := θ.monotone hij) (hjk := θ.monotone hjl) (hij' := hij)
          (hjk' := hjl)
          (α := F.toArr (f := P.arr _ _ (θ.monotone hij)) (𝟙 _))
          (β := F.toArr (f := P.arr _ _ (θ.monotone hjl)) (𝟙 _))
          (P.image_obj F θ i) (P.image_obj F θ j) (P.image_obj F θ l)
          ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ hij))
          ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ hjl))
          (P.image_triangle F θ hij hjl) ?_ ?_))
    · refine Eq.trans ?_
        (congrArg (_ ≫ ·) (F.toArr_bracket (θ.monotone hij) (θ.monotone hjl) _ _))
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ _) ?_
      refine ((congrArg _ (Category.id_comp (obj := HoPoint (h.isPinned.segal 1)) _).symm).trans
        (h.isPinned.mapCell_comp h'.isPinned F.space _ _)).trans (congrArg (· ≫ _) ?_)
      exact mapCell_one _ _ _ _ _
    · refine (congrArg HoPoint.arrow ((mapCell_one _ _ _ _ _).trans
        (Category.comp_id _).symm)).trans ((arrow_eqToHom_comp _ _).trans ?_)
      exact congrArg (fun x ↦ HoPoint.arrow (𝟙 (⟨x⟩ : HoPoint (h'.isPinned.segal 1))))
        ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ hij))
    · refine (congrArg HoPoint.arrow ((mapCell_one _ _ _ _ _).trans
        (Category.comp_id _).symm)).trans ((arrow_eqToHom_comp _ _).trans ?_)
      exact congrArg (fun x ↦ HoPoint.arrow (𝟙 (⟨x⟩ : HoPoint (h'.isPinned.segal 1))))
        ((IsPinned.mapPoint_edgeOf F.space _ _ _).trans (P.image_edge F θ hjl))

end PointedSimplex

end BraidedDualizability.FFT
