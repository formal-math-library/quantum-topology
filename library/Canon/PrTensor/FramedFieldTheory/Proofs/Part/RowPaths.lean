/-
Marked paths in the rows of a change of objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.ReadingRows
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedEdges

/-!
# Families and the simplices of a change of objects

A family of pointed simplices whose edges and starts are pulled back from those of a simplex of
the change of objects is the family of a simplex with the pulled back new objects, and a simplex
is determined by its cell, its new objects and its paths. With a marking such a family is a
simplex of the row of markings.

## Main results

* `BraidedDualizability.FramedPart.exists_readFamily_eq`, `pointedRow_ext`
* `BraidedDualizability.FFT.MarkedFamilies.marking_face`
* `BraidedDualizability.FramedPart.exists_readingRow_of_family`, `readingRow_face_eq`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open BraidedDualizability.FFT (vertexMap)

noncomputable section

namespace BraidedDualizability.FramedPart

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} {K K' : SSet.{u}} {m : SegalGamma}
  {a : SimplexCategoryᵒᵖ}

/-- The index of a level `(a, 0, …, 0)`, as a map. -/
abbrev rowRelabel (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)) (m : SegalGamma)
    (a : SimplexCategory) :=
  (A.obj m).map (simplexIndexIso n a).hom.op

/-- The vertices of the levels `(a, 0, …, 0)`, relabelled. -/
theorem vertexLegAt_π_rowRelabel (v : Fin (a.unop.len + 1)) :
    vertexLegAt A m a (op (zeroIndex (n + 1))) ≫
        vertexPower.π a _ v ≫ rowRelabel A m ⦋0⦌ =
      rowRelabel A m a.unop ≫ vertexMap ((A.obj m).cells 1) v := by
  refine Eq.trans (Category.assoc (vertexLegAt A m a (op (zeroIndex (n + 1))))
    (vertexPower.π a _ v) ((A.obj m).map (simplexIndexIso n ⦋0⦌).hom.op)).symm ?_
  refine ((A.obj m).map_comp _ _).symm.trans (Eq.trans ?_ ((A.obj m).map_comp _ _))
  exact congrArg (fun t => (A.obj m).map t.op)
    (simplexIndexIso_naturality n (SimplexCategory.const ⦋0⦌ a.unop v)).symm

/-- Paths in a power are determined by their images at the vertices along a monomorphism. -/
theorem pathSpace_power_ext_of_mono {X Z Z' : SSet.{u}} {a : SimplexCategoryᵒᵖ} (r : Z ⟶ Z')
    [Mono r] {f g : X ⟶ pathSpace ((vertexPower.obj a).obj Z)}
    (h : ∀ v, f ≫ (ihom Δ[1]).map (vertexPower.π a Z v ≫ r) =
      g ≫ (ihom Δ[1]).map (vertexPower.π a Z v ≫ r)) : f = g :=
  MonoidalClosed.uncurry_injective (vertexPower.hom_ext fun v => (cancel_mono r).1 (by
    rw [Category.assoc, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      ← MonoidalClosed.uncurry_natural_right, h v]))

/-- **Simplices are determined by their cells, new objects and paths.** -/
theorem pointedRow_ext {b b' : K ⟶ (pointedRow τ).obj (m, a)} (hc : readCell b = readCell b')
    (hp : ∀ v, readPoint b v = readPoint b' v) (hγ : ∀ v, readPath b v = readPath b' v) :
    b = b' := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · exact (cancel_mono (rowRelabel A m a.unop)).1
      ((Category.assoc _ _ _).trans (hc.trans (Category.assoc _ _ _).symm))
  · refine vertexPower.hom_ext fun v => ?_
    exact (Category.assoc _ _ _).trans ((hp v).trans (Category.assoc _ _ _).symm)
  · exact pathSpace_power_ext_of_mono (rowRelabel A m ⦋0⦌) fun v =>
      (Category.assoc _ _ _).trans ((hγ v).trans (Category.assoc _ _ _).symm)

/-- A projection followed by a map of values, along the path between its two sides, in the form
used for new simplices. -/
theorem comp_path_ev_assoc {L K P X Z Z' : SSet.{u}} (u : L ⟶ K) (b : K ⟶ P) {f : P ⟶ X}
    {g : X ⟶ Z} {p : P ⟶ pathSpace Z} {k : Z ⟶ Z'} {i : Fin 2}
    (c : f ≫ g = p ≫ pathSpace.ev Z i) :
    ((u ≫ b ≫ f) ≫ g) ≫ k = u ≫ (b ≫ p ≫ (ihom Δ[1]).map k) ≫ pathSpace.ev Z' i := by
  simp only [Category.assoc, pathSpace.map_ev]
  rw [reassoc_of% c]

/-- Paths at the vertices along an isomorphism are the paths of a point of a power. -/
theorem exists_powerPath_of_iso {X Z Z' : SSet.{u}} {a : SimplexCategoryᵒᵖ} (r : Z ⟶ Z')
    [IsIso r] (γ : Fin (a.unop.len + 1) → (X ⟶ pathSpace Z')) :
    ∃ p : X ⟶ pathSpace ((vertexPower.obj a).obj Z),
      (∀ v, p ≫ (ihom Δ[1]).map (vertexPower.π a Z v ≫ r) = γ v) ∧
        ∀ t v, p ≫ pathSpace.ev _ t ≫ vertexPower.π a Z v ≫ r = γ v ≫ pathSpace.ev Z' t := by
  let p : X ⟶ pathSpace ((vertexPower.obj a).obj Z) := MonoidalClosed.curry (vertexPower.lift a
    fun v => MonoidalClosed.uncurry (γ v ≫ (ihom Δ[1]).map (inv r)))
  have hp : ∀ v, p ≫ (ihom Δ[1]).map (vertexPower.π a Z v ≫ r) = γ v := fun v => by
    rw [Functor.map_comp, ← Category.assoc, ← MonoidalClosed.curry_natural_right,
      vertexPower.lift_π, MonoidalClosed.curry_uncurry, Category.assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  refine ⟨p, hp, fun t v => ?_⟩
  rw [← pathSpace.map_ev, ← Category.assoc, hp]

/-- **A family with edges and starts pulled back from a simplex is the family of a simplex.** -/
theorem exists_readFamily_eq (u : K ⟶ K') (b₀ : K' ⟶ (pointedRow τ).obj (m, a))
    (B : FFT.SimplexFamily ((A.obj m).cells 1) (baseVertex A e m) K a.unop.len)
    (hB : ∀ v, B.edge v = u ≫ (readFamily b₀).edge v ∧ B.start v = u ≫ (readFamily b₀).start v) :
    ∃ b : K ⟶ (pointedRow τ).obj (m, a),
      readFamily b = B ∧ ∀ v, readPoint b v = u ≫ readPoint b₀ v := by
  let s : K ⟶ (vertexPower.obj a).obj (Q.obj m) := u ≫ b₀ ≫ hoPullback.snd
    (vertexLegAt A m a (op (zeroIndex (n + 1))))
    ((vertexPower.obj a).map (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1)))))
  obtain ⟨p, hp₀, hev⟩ := exists_powerPath_of_iso (a := a) (rowRelabel A m ⦋0⦌) B.path
  have mono : ∀ {φ ψ : K ⟶ (vertexPower.obj a).obj
      ((((splitFirst (n + 1)).obj (A.obj m)).obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1))))},
      (∀ v, φ ≫ vertexPower.π a _ v ≫ rowRelabel A m ⦋0⦌ =
        ψ ≫ vertexPower.π a _ v ≫ rowRelabel A m ⦋0⦌) → φ = ψ := fun h =>
    vertexPower.hom_ext fun v => (cancel_mono (rowRelabel A m ⦋0⦌)).1
      ((Category.assoc _ _ _).trans ((h v).trans (Category.assoc _ _ _).symm))
  let I := (A.obj m).mapIso (simplexIndexIso n a.unop).op
  let j := I.inv
  let c : K ⟶ _ := B.simplex ≫ j
  have hc : c ≫ rowRelabel A m a.unop = B.simplex :=
    (Category.assoc _ _ _).trans ((congrArg (B.simplex ≫ ·) I.inv_hom_id).trans
      (Category.comp_id _))
  have h₀ : c ≫ vertexLegAt A m a (op (zeroIndex (n + 1))) = p ≫ pathSpace.ev _ 0 :=
    mono fun v => by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (hev 0 v)).symm
      refine (Category.assoc _ _ _).trans
        ((congrArg (c ≫ ·) (vertexLegAt_π_rowRelabel v)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans (B.path_zero v))
  have h₁ : s ≫ (vertexPower.obj a).map
      (markAt A (pointingTarget τ) m (op (zeroIndex (n + 1)))) = p ≫ pathSpace.ev _ 1 :=
    mono fun v => by
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (hev 1 v)).symm
      refine Eq.trans ?_ (B.path_one v)
      refine Eq.trans ?_ (congrArg (· ≫ vertexMap ((A.obj m).cells 1) (1 : Fin 2)) (hB v).1).symm
      refine Eq.trans ?_ ((Category.assoc u _ _).trans
        (congrArg (u ≫ ·) (pointEdgeMap_readPoint b₀ v))).symm
      exact comp_path_ev_assoc u b₀ (hoPullback.condition₁ _ _)
  let b : K ⟶ (pointedRow τ).obj (m, a) := hoPullback.mk c s p h₀ h₁
  have hp : ∀ v, readPoint b v = u ≫ readPoint b₀ v := fun v => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ vertexPower.π a (Q.obj m) v)
      (hoPullback.mk_snd c s p h₀ h₁)).trans ?_)
    simp only [s, readPoint, Category.assoc]
    rfl
  refine ⟨b, FFT.SimplexFamily.ext ?_ (funext fun v => ?_) (funext fun v => ?_)
    (funext fun v => ?_), hp⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.mk_fst c s p h₀ h₁)).trans hc)
  · exact ((congrArg (pointEdgeMap (τ := τ)) (hp v)).trans
      (Category.assoc _ _ _)).trans (hB v).1.symm
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.mk_path c s p h₀ h₁)).trans (hp₀ v))
  · exact ((congrArg (pointStartMap (τ := τ)) (hp v)).trans
      (Category.assoc _ _ _)).trans (hB v).2.symm

end BraidedDualizability.FramedPart

namespace BraidedDualizability.FFT.MarkedFamilies

/-- The markings of the faces of a simplex are the moved markings. -/
theorem marking_face {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {hY : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {e : levelPoint Y 0} {Z : SimplicialObject SSet.{u}} (M : MarkedFamilies hY hc e Z) {a d d' : ℕ}
    (κ : ⦋d'⦌ ⟶ ⦋d⦌) (z : (Z _⦋a⦌) _⦋d⦌) {z' : (Z _⦋a⦌) _⦋d'⦌}
    (hz : (Z _⦋a⦌).map κ.op z = z')
    (h : (M.family z).IsImage (M.family z') (𝟙 Y) (SSet.stdSimplex.map κ) (𝟙 _)) :
    PointedChain.Hom.mapMarking (FamilyObj.toChain.map (X := familyObj hY hc (M.family z))
      (Y := familyObj hY hc (M.family z')) ⟨𝟙 Y, SSet.stdSimplex.map κ, 𝟙 _, h⟩) (M.marking z) =
      M.marking z' := by
  have key : ∀ y, y = (Z.map (𝟙 ⦋a⦌ : ⦋a⦌ ⟶ ⦋a⦌).op).app _ ((Z _⦋a⦌).map κ.op z) →
      ∀ h : (M.family z).IsImage (M.family y) (𝟙 Y) (SSet.stdSimplex.map κ) (𝟙 _),
      PointedChain.Hom.mapMarking (FamilyObj.toChain.map (X := familyObj hY hc (M.family z))
        (Y := familyObj hY hc (M.family y)) ⟨𝟙 Y, SSet.stdSimplex.map κ, 𝟙 _, h⟩) (M.marking z) =
        M.marking y := by
    rintro _ rfl h
    exact M.marking_map (𝟙 _) κ z
  refine key z' ?_ h
  rw [hz]
  simp

end BraidedDualizability.FFT.MarkedFamilies

namespace BraidedDualizability.FramedPart

section MarkRow

universe w v

variable {J : Type w} [Category.{v} J] {L P : J × SimplexCategoryᵒᵖ ⥤ SSet.{u}}
  (F : (simplices L).Elements ⥤ Type u) {i : J} {a d d' : ℕ}

/-- The map of a moved marked simplex is the restriction of the map. -/
theorem markRow_map_symm_comp (c : L ⟶ P) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((markRow (markings F) i) _⦋a⦌) _⦋d⦌) :
    SSet.yonedaEquiv.symm (((markRow (markings F) i) _⦋a⦌).map κ.op z).1 ≫ c.app (i, op ⦋a⦌) =
      SSet.stdSimplex.map κ ≫ SSet.yonedaEquiv.symm z.1 ≫ c.app (i, op ⦋a⦌) := by
  refine Eq.trans (congrArg (· ≫ c.app (i, op ⦋a⦌)) ?_) (Category.assoc _ _ _)
  exact (congrArg SSet.yonedaEquiv.symm
    (NatTrans.naturality_apply ((markingsProj F).app (i, op ⦋a⦌)) κ.op z)).trans
      (SSet.yonedaEquiv_symm_naturality_left κ z.1).symm

/-- The simplex of a moved marked simplex is found after an isomorphism. -/
theorem markRow_map_fst_eq (c : L ⟶ P) (hc : IsIso (c.app (i, op ⦋a⦌))) (κ : ⦋d'⦌ ⟶ ⦋d⦌)
    (z : ((markRow (markings F) i) _⦋a⦌) _⦋d⦌) (z₁ : ((markRow (markings F) i) _⦋a⦌) _⦋d'⦌)
    (h : SSet.stdSimplex.map κ ≫ SSet.yonedaEquiv.symm z.1 ≫ c.app (i, op ⦋a⦌) =
      SSet.yonedaEquiv.symm z₁.1 ≫ c.app (i, op ⦋a⦌)) :
    (((markRow (markings F) i) _⦋a⦌).map κ.op z).1 = z₁.1 :=
  SSet.yonedaEquiv.symm.injective ((cancel_mono (c.app (i, op ⦋a⦌))).1
    ((markRow_map_symm_comp F c κ z).trans h))

/-- A marked simplex with the simplex and the moved marking of another is its face, for marked
families whose families only see the simplices. -/
theorem markRow_face_eq {Y : SimplicialObject (SimplicialObject SSet.{u})}
    {hY : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {e : levelPoint Y 0} (M : FFT.MarkedFamilies hY hc e (markRow (markings F) i))
    (hfam : ∀ (x : (simplices L).obj ((i, op ⦋a⦌), op ⦋d'⦌))
      (y y' : F.obj ⟨((i, op ⦋a⦌), op ⦋d'⦌), x⟩),
      M.family (a := a) (d := d') ⟨x, y⟩ = M.family (a := a) (d := d') ⟨x, y'⟩)
    (hmark : ∀ (x : (simplices L).obj ((i, op ⦋a⦌), op ⦋d'⦌))
      (y y' : F.obj ⟨((i, op ⦋a⦌), op ⦋d'⦌), x⟩),
      HEq (M.marking (a := a) (d := d') ⟨x, y⟩) (M.marking (a := a) (d := d') ⟨x, y'⟩) → y = y')
    (κ : ⦋d'⦌ ⟶ ⦋d⦌) (z : ((markRow (markings F) i) _⦋a⦌) _⦋d⦌)
    (z₁ : ((markRow (markings F) i) _⦋a⦌) _⦋d'⦌)
    (h₁ : (((markRow (markings F) i) _⦋a⦌).map κ.op z).1 = z₁.1)
    (h : (M.family z).IsImage (M.family z₁) (𝟙 Y) (SSet.stdSimplex.map κ) (𝟙 _))
    (hy : FFT.PointedChain.Hom.mapMarking (FFT.FamilyObj.toChain.map
      (X := FFT.familyObj hY hc (M.family z)) (Y := FFT.familyObj hY hc (M.family z₁))
      ⟨𝟙 Y, SSet.stdSimplex.map κ, 𝟙 _, h⟩) (M.marking z) = M.marking z₁) :
    ((markRow (markings F) i) _⦋a⦌).map κ.op z = z₁ := by
  obtain ⟨x₁, y₁⟩ := z₁
  have key : ∀ v : ((markRow (markings F) i) _⦋a⦌) _⦋d'⦌,
      ((markRow (markings F) i) _⦋a⦌).map κ.op z = v → v.1 = x₁ → v = ⟨x₁, y₁⟩ := by
    rintro ⟨x, y⟩ hv rfl
    have hB : ∀ (B : FFT.SimplexFamily Y e (Δ[d'] : SSet.{u}) a),
        B = M.family (a := a) (d := d') ⟨x, y₁⟩ →
        ∀ h' : (M.family z).IsImage B (𝟙 Y) (SSet.stdSimplex.map κ) (𝟙 _),
          HEq (FFT.PointedChain.Hom.mapMarking (FFT.FamilyObj.toChain.map
            (X := FFT.familyObj hY hc (M.family z)) (Y := FFT.familyObj hY hc B)
            ⟨𝟙 Y, SSet.stdSimplex.map κ, 𝟙 _, h'⟩) (M.marking z))
          (M.marking (a := a) (d := d') ⟨x, y₁⟩) := by
      rintro _ rfl h'
      exact heq_of_eq hy
    have h' : (M.family z).IsImage (M.family (a := a) (d := d') ⟨x, y⟩) (𝟙 Y)
        (SSet.stdSimplex.map κ) (𝟙 _) := by
      rw [hfam x y y₁]
      exact h
    exact congrArg (Sigma.mk x) (hmark x y y₁
      ((heq_of_eq (M.marking_face κ z hv h').symm).trans (hB _ (hfam x y y₁) h')))
  exact key _ rfl h₁

end MarkRow

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {e : (A.obj (0 : ℕ)).Obj}
  {Q : SegalGamma ⥤ SSet.{u}} {τ : Q ⟶ pointFibre A e} (hA : ∀ m, IsNUpleSegal (A.obj m))
  (m : SegalGamma) {a d : ℕ}

/-- **Markings of simplices of the change of objects give simplices of the row of markings.** -/
theorem exists_readingRow_of_family
    (b : (Δ[d] : SSet.{u}) ⟶ (pointedRow τ).obj (m, op ⦋a⦌))
    (y : (FFT.FamilyObj.toChainObj
      (FFT.familyObj (cellsRow hA m) (cellsColumn hA m) (readFamily b))).data.Marking) :
    ∃ z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌,
      elementMap (rowElement hA m z) = b ∧ HEq ((readingFamiliesRow hA m).marking z) y := by
  have := isIso_rowComparison (τ := τ) m (op ⦋a⦌)
  let x : (simplices (rowObjects (repointed A (pointingTarget τ)))).obj
      ((m, op ⦋a⦌), op ⦋d⦌) :=
    SSet.yonedaEquiv (b ≫ inv ((rowComparison τ).app (m, op ⦋a⦌)))
  have hx : elementMap (⟨((m, op ⦋a⦌), op ⦋d⦌), x⟩ :
      (simplices (rowObjects (repointed A (pointingTarget τ)))).Elements) = b :=
    (congrArg (· ≫ (rowComparison τ).app (m, op ⦋a⦌)) (Equiv.symm_apply_apply _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (IsIso.inv_hom_id _)).trans
        (Category.comp_id _)))
  have key : ∀ b', b' = b → ∃ y' : (FFT.FamilyObj.toChainObj
      (FFT.familyObj (cellsRow hA m) (cellsColumn hA m) (readFamily b'))).data.Marking,
      HEq y' y := by
    rintro _ rfl
    exact ⟨y, HEq.rfl⟩
  obtain ⟨y', hy'⟩ := key _ hx
  exact ⟨Sigma.mk x y', hx, hy'⟩

/-- **A vertex of a row is the face with its map and its marking.** -/
theorem readingRow_face_eq (κ : ⦋0⦌ ⟶ ⦋d⦌) (z : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋d⦌)
    (z₁ : ((readingRow (τ := τ) hA m) _⦋a⦌) _⦋0⦌)
    (hx : SSet.stdSimplex.map κ ≫ elementMap (rowElement hA m z) = elementMap (rowElement hA m z₁))
    (h : ((readingFamiliesRow hA m).family z).IsImage ((readingFamiliesRow hA m).family z₁) (𝟙 _)
      (SSet.stdSimplex.map κ) (𝟙 _))
    (hy : FFT.PointedChain.Hom.mapMarking (FFT.FamilyObj.toChain.map
      (X := FFT.familyObj (cellsRow hA m) (cellsColumn hA m) ((readingFamiliesRow hA m).family z))
      (Y := FFT.familyObj (cellsRow hA m) (cellsColumn hA m) ((readingFamiliesRow hA m).family z₁))
      ⟨𝟙 _, SSet.stdSimplex.map κ, 𝟙 _, h⟩) ((readingFamiliesRow hA m).marking z) =
        (readingFamiliesRow hA m).marking z₁) :
    ((readingRow hA m) _⦋a⦌).map κ.op z = z₁ := by
  exact markRow_face_eq (readingMarks hA) (readingFamiliesRow hA m) (fun _ _ _ => rfl)
    (fun _ _ _ h' => eq_of_heq h') κ z z₁
    (markRow_map_fst_eq (readingMarks hA) (rowComparison τ)
      (isIso_rowComparison m (op ⦋a⦌)) κ z z₁ hx) h hy

end BraidedDualizability.FramedPart

end
