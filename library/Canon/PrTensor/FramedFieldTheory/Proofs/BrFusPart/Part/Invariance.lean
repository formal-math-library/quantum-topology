/-
Valid 1-cells and good 2-cells form components.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.PrTensor.FramedFieldTheory.Proofs.BrFusPart.Part.Predicates
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PathReading
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Part.PathInvariance

/-!
# Valid 1-cells and good 2-cells form components

An edge of the pointed space at `⟨1⟩` is a cell of the paths between the paths of the points of
its vertices, and its ends are the cells at its ends. Pointings of paths are valid and good at
both ends alike, so valid 1-cells and good 2-cells depend on the component only.

* `BraidedDualizability.RigidField.IsValidCell.congr`, `IsGoodCell.congr`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

noncomputable section

universe u

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace PrTensor
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.RigidField

open Reading LevelOne FramedPart

variable {k : Type u} [Field k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4}
  {P : BrTensPresentation (⊤ : SubBrTens k) A} {e : (A.obj (0 : ℕ)).Obj}
  {hP : BrTensPresentation.IsStrictAtUnitTwo P e} {R : SubBrTens k}

/-- The levels of the pointed space at `⟨1⟩` are Kan complexes. -/
theorem kanComplex_pointed (K : (Fin 4 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((pointed P hP R).obj (1 : ℕ)).obj K) :=
  have := kanComplex_pointFibre (e := e) P.complete.1.1
  have : SSet.KanComplex ((pointSpace P hP R).obj (1 : ℕ)) :=
    kanComplex_componentsFunctor (map_mem_pointSet P hP R) (mem_pointSet_of_π₀_eq P hP R) _
  kanComplex_repointed (fun K => P.complete.1.1.kanComplex_obj (0 : Fin 4) K.unop) K

/-- The mark of a point of the space of points is its end. -/
theorem objectMarkMap_pointSpaceTarget :
    objectMarkMap (pointSpaceTarget P hP R) (1 : ℕ) =
      (pointSpaceι P hP R).app (1 : ℕ) ≫ (pointTarget A e).app (1 : ℕ) := by
  refine (Category.assoc _ _ _).trans (congrArg ((pointSpaceι P hP R).app (1 : ℕ) ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.comp_id _))
  refine congrArg ((pointTarget A e).app (1 : ℕ) ≫ ·) ?_
  refine ((A.obj (1 : ℕ)).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj (1 : ℕ)).map_id _))
  exact congrArg (A.obj (1 : ℕ)).map (by rw [← op_comp, Iso.hom_inv_id, op_id])

/-- The marks of a path of pinned cells of the first direction. -/
theorem marksOf_pathPin {Y : SimplicialObject (SimplicialObject SSet.{u})} {a : ℕ}
    (c : Δ[1] ⟶ (Y _⦋a⦌) _⦋0⦌) (q : Fin (a + 1) → (Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌))
    (γ : Fin (a + 1) → (Δ[1] ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)))
    (h₀ : ∀ v, c ≫ vertexApp Y (op ⦋a⦌) (op ⦋0⦌) v = γ v ≫ pathSpace.ev _ 0)
    (h₁ : ∀ v, q v ≫ markDegeneracy Y 0 = γ v ≫ pathSpace.ev _ 1) (v : Fin (a + 1)) :
    marksOf (pathPin c q γ h₀ h₁) v = FFT.familyPoint (q v) := by
  have h := marksOf_rowAt_pathPin c q γ h₀ h₁ (𝟙 _) v
  rwa [rowAt, op_id, CategoryTheory.Functor.map_id] at h

section Points

variable (P e) in
/-- The unit, as a constant path. -/
abbrev pathBase : MarkedBicat (pathsMarked (levelRows P) (levelColumns P)) :=
  constObj P ⟨baseVertex A e (1 : ℕ)⟩

variable (σ : Δ[1] ⟶ (pointFibre A e).obj (1 : ℕ))

variable (P) in
/-- The targets along a path of points. -/
abbrev pathTarget : MarkedBicat (pathsMarked (levelRows P) (levelColumns P)) :=
  ⟨FFT.familyPoint (σ ≫ (pointTarget A e).app (1 : ℕ))⟩

variable (P) in
/-- A path of points, as a 1-morphism of paths out of the unit. -/
def pathPoint : pathBase P e ⟶ pathTarget P σ where
  edge := pointPathPin σ
  start_eq := (marksOf_levelMap _ _ 0).trans
    ((marksOf_pathPin _ _ _ _ _ _).trans (mapPoint_powerConst _).symm)
  end_eq := (marksOf_levelMap _ _ 0).trans (marksOf_pathPin _ _ _ _ _ _)

variable (P) in
/-- An end of the targets along a path of points. -/
theorem endFunctor_obj_pathTarget (i : Fin 2) :
    (endFunctor P i).obj (pathTarget P σ) =
      ⟨pointEnd (SSet.yonedaEquiv (intervalVertex i ≫ σ))⟩ :=
  congrArg MarkedBicat.mk ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    ((pathSpace.ofHom_ev _ i).trans (Category.assoc _ _ _).symm)).trans
      (SSet.yonedaEquiv_comp _ _)))

end Points

section Cells

variable {b : ℕ} (s : Δ[1] ⟶ ((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌)))

/-- The path of points at a vertex of an edge. -/
abbrev vertexFamily (v : Fin 2) : Δ[1] ⟶ (pointFibre A e).obj (1 : ℕ) :=
  s ≫ repointedObjectMap v ≫ (pointSpaceι P hP R).app (1 : ℕ)

/-- The points of an end of an edge are the ends of the paths of points. -/
theorem vertexPointAt_end (i : Fin 2) (v : Fin 2) :
    vertexPointAt P hP R (SSet.yonedaEquiv (intervalVertex i ≫ s)) v =
      SSet.yonedaEquiv (intervalVertex i ≫ vertexFamily s v) := by
  refine (congrArg (((pointSpaceι P hP R).app (1 : ℕ)).app (op ⦋0⦌))
    (SSet.yonedaEquiv_comp (intervalVertex i ≫ s) (repointedObjectMap v)).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

/-- The marks along an edge are the targets of the paths of points. -/
theorem familyPoint_objectMarkMap (v : Fin 2) :
    FFT.familyPoint (s ≫ repointedObjectMap v ≫ objectMarkMap (pointSpaceTarget P hP R) (1 : ℕ)) =
      FFT.familyPoint (vertexFamily s v ≫ (pointTarget A e).app (1 : ℕ)) :=
  congrArg FFT.familyPoint
    ((congrArg (fun t => s ≫ repointedObjectMap v ≫ t) objectMarkMap_pointSpaceTarget).trans
      ((congrArg (s ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))

/-- An end of the targets is the end of the point of that end. -/
theorem endFunctor_obj_vertexTarget (i : Fin 2) (v : Fin 2) :
    (endFunctor P i).obj (pathTarget P (vertexFamily s v)) =
      vertexEnd P hP R (SSet.yonedaEquiv (intervalVertex i ≫ s)) v :=
  (endFunctor_obj_pathTarget P _ i).trans
    (congrArg (fun t => MarkedBicat.mk (pointEnd t)) (vertexPointAt_end s i v).symm)

/-- An end of a path of points is the 1-morphism of the point of that end. -/
theorem edge_map_pathPoint (i : Fin 2) (v : Fin 2) :
    ((endFunctor P i).map (pathPoint P (vertexFamily s v))).edge =
      pointEdge (vertexPointAt P hP R (SSet.yonedaEquiv (intervalVertex i ≫ s)) v) :=
  (imageAt_pointPathPin _ i).trans (congrArg pointEdge (vertexPointAt_end s i v).symm)

end Cells

/-- A row of an edge, as a 1-morphism of paths. -/
def pathArr {b : ℕ}
    (s : Δ[1] ⟶ ((pointed P hP R).obj (1 : ℕ)).obj (op (cellIndex 2 ⦋1⦌ ⦋b⦌)))
    (θ : ⦋0⦌ ⟶ ⦋b⦌) : pathTarget P (vertexFamily s 0) ⟶ pathTarget P (vertexFamily s 1) where
  edge := rowAt θ (repointedPathPin s)
  start_eq := (marksOf_levelMap _ _ 0).trans
    ((marksOf_rowAt_pathPin _ _ _ _ _ θ _).trans (familyPoint_objectMarkMap s 0))
  end_eq := (marksOf_levelMap _ _ 0).trans
    ((marksOf_rowAt_pathPin _ _ _ _ _ θ _).trans (familyPoint_objectMarkMap s 1))

/-- Pointings between given 1-morphisms, read from an object equal to the label. -/
theorem exists_isValid_iff {b x y x' y' : levelHomotopyBicat P.complete.1.1}
    (hb : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b)
    (hx : x = x') (hy : y = y') {p : b ⟶ x} {q : b ⟶ y} {f : x ⟶ y}
    {p' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ x'}
    {q' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ y'}
    (hp : p.edge = p'.edge) (hq : q.edge = q'.edge) :
    (∃ f' : x' ⟶ y', f'.edge = f.edge ∧
        ∃ π : q' ⟶ p' ≫ f', IsValid P (markedComparison P.complete) R π) ↔
      ∃ π : q ⟶ p ≫ f, IsValidFrom P (markedComparison P.complete) R hb π := by
  subst hb hx hy
  obtain rfl := FFT.markedArr_ext hp
  obtain rfl := FFT.markedArr_ext hq
  constructor
  · rintro ⟨f', hf, π, h⟩
    obtain rfl := FFT.markedArr_ext hf
    exact ⟨π, h⟩
  · rintro ⟨π, h⟩
    exact ⟨f, rfl, π, h⟩

/-- Good pointings of given sides, read from an object equal to the label. -/
theorem exists_isGood_iff {b x y x' y' : levelHomotopyBicat P.complete.1.1}
    (hb : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) = b)
    (hx : x = x') (hy : y = y') {p : b ⟶ x} {q : b ⟶ y} {f g : x ⟶ y} (μ : f ⟶ g)
    {p' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ x'}
    {q' : labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) ⟶ y'}
    (hp : p.edge = p'.edge) (hq : q.edge = q'.edge) :
    (∃ (f' g' : x' ⟶ y') (μ' : f' ⟶ g') (π : q' ⟶ p' ≫ f') (σ : q' ⟶ p' ≫ g'),
        HoPoint.arrow μ' = HoPoint.arrow μ ∧
          IsGood P (markedComparison P.complete) R π σ (p' ◁ μ')) ↔
      ∃ (π : q ⟶ p ≫ f) (σ : q ⟶ p ≫ g),
        IsGoodFrom P (markedComparison P.complete) R hb π σ (p ◁ μ) := by
  subst hb hx hy
  obtain rfl := FFT.markedArr_ext hp
  obtain rfl := FFT.markedArr_ext hq
  constructor
  · rintro ⟨f', g', μ', π, σ, hμ, h⟩
    obtain rfl : f' = f := FFT.markedArr_ext (congrArg HoArrow.src hμ)
    obtain rfl : g' = g := FFT.markedArr_ext (congrArg HoArrow.tgt hμ)
    obtain rfl : μ' = μ := HoPoint.arrow_injective hμ
    exact ⟨π, σ, h⟩
  · rintro ⟨π, σ, h⟩
    exact ⟨f, g, μ, π, σ, rfl, h⟩

/-- The label of the vector spaces is the unit. -/
theorem labelObj_eq_baseVertex (P : BrTensPresentation (⊤ : SubBrTens k) A)
    (hP : BrTensPresentation.IsStrictAtUnitTwo P e) :
    labelObj P (markedComparison P.complete) (vectObj P (markedComparison P.complete)) =
      ⟨baseVertex A e (1 : ℕ)⟩ :=
  congrArg MarkedBicat.mk (baseVertex_one P hP).symm

section Arr

variable (s : Δ[1] ⟶ ((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) (i : Fin 2)

/-- **An end of an edge is valid exactly when an end of a pointing along it is.** -/
theorem isValidCell_end_iff :
    IsValidCell P hP R (SSet.yonedaEquiv (intervalVertex i ≫ s)) ↔
      ∃ π : pathPoint P (vertexFamily s 1) ⟶ pathPoint P (vertexFamily s 0) ≫ pathArr s (𝟙 _),
        IsValidFrom P (markedComparison P.complete) R
          ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
          (imagePointing (endFunctor P i) π) := by
  let z := SSet.yonedaEquiv (intervalVertex i ≫ s)
  let E := endFunctor P i
  have hf : (E.map (pathArr s (𝟙 _))).edge = repointedPin z := by
    refine (congrArg (mapPoint _) ?_).trans (imageAt_repointedPathPin s i)
    show rowAt (𝟙 _) (repointedPathPin s) = _
    rw [rowAt, op_id, CategoryTheory.Functor.map_id]
    rfl
  have := full_endMarkMap (levelRows P) (levelColumns P) i
  refine Iff.trans ?_ ((exists_isValid_iff (R := R)
    ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
    (endFunctor_obj_vertexTarget s i 0) (endFunctor_obj_vertexTarget s i 1)
    (p' := unitArr P hP (vertexPointAt P hP R z 0)) (q' := unitArr P hP (vertexPointAt P hP R z 1))
    (edge_map_pathPoint s i 0) (edge_map_pathPoint s i 1)
    (f := E.map (pathArr s (𝟙 _)))).trans ⟨?_, ?_⟩)
  · simp only [IsValidCell, hf]
    rfl
  · rintro ⟨π, h⟩
    obtain ⟨π', rfl⟩ := exists_imagePointing_eq E π
    exact ⟨π', h⟩
  · rintro ⟨π, h⟩
    exact ⟨_, h⟩

end Arr

section Square

variable (s : Δ[1] ⟶ ((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) (i : Fin 2)

/-- An edge of 2-cells as a 2-morphism of paths. -/
def pathCell : pathArr s (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ⟶
    pathArr s (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) :=
  HoPoint.edgeHom (repointedPathPin s) rfl rfl

/-- An end of an edge of 2-cells is the cell at that end. -/
theorem arrow_map₂_pathCell :
    HoPoint.arrow ((endFunctor P i).map₂ (pathCell s)) =
      HoArrow.ofEdge (repointedPin (SSet.yonedaEquiv (intervalVertex i ≫ s))) := by
  change HoPoint.arrow ((endMarkMap (levelRows P) (levelColumns P) i).cell (pathCell s)) = _
  refine (IsPinned.arrow_mapCell _ _ _ (pathCell s)).trans ?_
  refine (congrArg (fun t => HoArrow.map _ t) (HoPoint.arrow_edgeHom _ _ _)).trans ?_
  exact (HoArrow.map_ofEdge _ _).trans (congrArg HoArrow.ofEdge (imageAt_repointedPathPin s i))

/-- **An end of an edge is good exactly when an end of pointings along it is.** -/
theorem isGoodCell_end_iff :
    IsGoodCell P hP R (SSet.yonedaEquiv (intervalVertex i ≫ s)) ↔
      ∃ (π : pathPoint P (vertexFamily s 1) ⟶
          pathPoint P (vertexFamily s 0) ≫ pathArr s (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
        (σ : pathPoint P (vertexFamily s 1) ⟶
          pathPoint P (vertexFamily s 0) ≫ pathArr s (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)),
        IsGoodFrom P (markedComparison P.complete) R
          ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
          (imagePointing (endFunctor P i) π) (imagePointing (endFunctor P i) σ)
          ((endFunctor P i).map (pathPoint P (vertexFamily s 0)) ◁
            (endFunctor P i).map₂ (pathCell s)) := by
  let z := SSet.yonedaEquiv (intervalVertex i ≫ s)
  let E := endFunctor P i
  have := full_endMarkMap (levelRows P) (levelColumns P) i
  refine Iff.trans ?_ ((exists_isGood_iff (R := R)
    ((labelObj_eq_baseVertex P hP).trans (endFunctor_obj_constObj i _).symm)
    (endFunctor_obj_vertexTarget s i 0) (endFunctor_obj_vertexTarget s i 1)
    (E.map₂ (pathCell s))
    (p' := unitArr P hP (vertexPointAt P hP R z 0)) (q' := unitArr P hP (vertexPointAt P hP R z 1))
    (edge_map_pathPoint s i 0) (edge_map_pathPoint s i 1)).trans ⟨?_, ?_⟩)
  · rw [show HoPoint.arrow (E.map₂ (pathCell s)) = HoArrow.ofEdge (repointedPin z) from
      arrow_map₂_pathCell s i]
    rfl
  · rintro ⟨π, σ, h⟩
    obtain ⟨π', rfl⟩ := exists_imagePointing_eq E π
    obtain ⟨σ', rfl⟩ := exists_imagePointing_eq E σ
    exact ⟨π', σ', h⟩
  · rintro ⟨π, σ, h⟩
    exact ⟨_, _, h⟩

end Square

/-- **Valid 1-cells form components.** -/
theorem IsValidCell.congr {z z' : (((pointed P hP R).obj (1 : ℕ)).obj (op arrShape)) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') (h : IsValidCell P hP R z) : IsValidCell P hP R z' := by
  have := kanComplex_pointed (P := P) (hP := hP) (R := R) (op arrShape)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hz
  have h₀ := congrArg SSet.yonedaEquiv (intervalVertex_zero_comp_edge γ)
  have h₁ := congrArg SSet.yonedaEquiv (intervalVertex_one_comp_edge γ)
  rw [SSet.yonedaEquiv_const] at h₀ h₁
  rw [← h₀, isValidCell_end_iff] at h
  rw [← h₁, isValidCell_end_iff]
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, (isValidFrom_endMarkMap_iff 0 1 (labelObj_eq_baseVertex P hP) π).1 hπ⟩

/-- **Good 2-cells form components.** -/
theorem IsGoodCell.congr {z z' : (((pointed P hP R).obj (1 : ℕ)).obj (op squareShape)) _⦋0⦌}
    (hz : SSet.π₀.mk z = SSet.π₀.mk z') (h : IsGoodCell P hP R z) : IsGoodCell P hP R z' := by
  have := kanComplex_pointed (P := P) (hP := hP) (R := R) (op squareShape)
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hz
  have h₀ := congrArg SSet.yonedaEquiv (intervalVertex_zero_comp_edge γ)
  have h₁ := congrArg SSet.yonedaEquiv (intervalVertex_one_comp_edge γ)
  rw [SSet.yonedaEquiv_const] at h₀ h₁
  rw [← h₀, isGoodCell_end_iff] at h
  rw [← h₁, isGoodCell_end_iff]
  obtain ⟨π, σ, hπ⟩ := h
  exact ⟨π, σ, (isGoodFrom_endMarkMap_iff 0 1 (labelObj_eq_baseVertex P hP) π σ _).1 hπ⟩

end BraidedDualizability.RigidField

end
