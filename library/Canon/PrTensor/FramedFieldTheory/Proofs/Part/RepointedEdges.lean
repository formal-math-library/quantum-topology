/-
Pinned cells of a change of objects.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedHoms
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedReading

/-!
# Pinned cells of a change of objects

A vertex of a change of objects at a cell index `(a, b)` is pinned in the new space: its paths
contract onto the vertices of the new objects. The image of this pinned cell is the reading of the
vertex as a pinned cell of the diagram. Conversely, a pinned cell of the diagram whose marks are
the images of new objects is the reading of a vertex.

## Main definitions and results

* `BraidedDualizability.FramedPart.objectVertex`: the vertex of a new object.
* `BraidedDualizability.FramedPart.exists_repointedEdge`: the pinned cell over a vertex.
* `BraidedDualizability.FramedPart.exists_repointed_of_pin`: vertices with a given reading.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace BraidedDualizability.FramedPart

/-- The contraction of paths onto their ends starts at the points of the paths. -/
theorem braiding_contractionEnd_ev_zero (Z : SSet.{u}) :
    (β_ Δ[1] (pathSpace Z)).hom ≫ pathSpace.contractionEnd Z ≫ pathSpace.ev Z 0 =
      (ihom.ev Δ[1]).app Z := by
  rw [pathSpace.comp_ev, pathSpace.contractionEnd, MonoidalClosed.uncurry_curry, ← Category.assoc,
    ← Category.assoc]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  ext : 1
  · simp only [pathSpace.incl, Category.assoc, lift_fst, Category.id_comp]
    have h : (β_ Δ[1] (pathSpace Z)).hom ≫
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (pathSpace Z ⊗ Δ[1])) ≫
          lift (fst _ _) (snd _ _ ≫ snd _ _) =
        fst _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[1]) := by
      ext : 1 <;> simp [SSet.comp_const]
    rw [reassoc_of% h, lift_const_zero_id_intervalMax, Category.comp_id]
  · simp [pathSpace.incl]

variable {X Y Z : SSet.{u}}

/-- Over an isomorphism, the points of a homotopy fibre product are joined to their second
components along their paths. -/
theorem exists_paths_to_mark (f : X ⟶ Z) (g : Y ⟶ Z) (r : Z ⟶ X) (h : f ≫ r = 𝟙 X)
    (h' : r ≫ f = 𝟙 Z) :
    ∃ Γ : hoPullback f g ⟶ pathSpace (hoPullback f g), Γ ≫ pathSpace.ev _ 0 = 𝟙 _ ∧
      Γ ≫ pathSpace.ev _ 1 = hoPullback.snd f g ≫ hoPullback.lift (a := g ≫ r) (b := 𝟙 Y)
        (f := f) (g := g) (by rw [Category.assoc, h', Category.comp_id, Category.id_comp]) ∧
      Γ ≫ (ihom Δ[1]).map (hoPullback.fst f g) =
        hoPullback.path f g ≫ (ihom Δ[1]).map r := by
  let c := (hoPullback.path f g ▷ Δ[1]) ≫ pathSpace.contractionEnd Z
  let H : hoPullback f g ⊗ Δ[1] ⟶ hoPullback f g :=
    hoPullback.mk (c ≫ pathSpace.ev Z 0 ≫ r) (fst _ _ ≫ hoPullback.snd f g) c
      ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h').trans (Category.comp_id _))))))
      (by
        simp only [c, Category.assoc]
        rw [pathSpace.contractionEnd_ev_one, whiskerRight_fst_assoc, hoPullback.condition₁])
  refine ⟨MonoidalClosed.curry ((β_ Δ[1] _).hom ≫ H), ?_, ?_, ?_⟩
  · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    have e : pathSpace.incl (hoPullback f g) 0 ≫ (β_ Δ[1] _).hom = SSet.ι₀ := by
      ext : 1 <;> simp [pathSpace.incl, SSet.ι₀_snd]
    have e' : SSet.ι₀ ≫ c = hoPullback.path f g := by
      have k : (SSet.ι₀ : hoPullback f g ⟶ _) ≫ (hoPullback.path f g ▷ Δ[1]) =
          hoPullback.path f g ≫ SSet.ι₀ := by
        ext : 1 <;> simp
      simp only [c]
      rw [reassoc_of% k, pathSpace.ι₀_contractionEnd, Category.comp_id]
    rw [reassoc_of% e]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [H, Category.assoc, hoPullback.mk_fst, Category.id_comp]
      rw [reassoc_of% e', ← hoPullback.condition₀_assoc, h, Category.comp_id]
    · simp [H]
    · simp only [H, Category.assoc, hoPullback.mk_path, Category.id_comp]
      exact e'
  · rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry]
    have e : pathSpace.incl (hoPullback f g) 1 ≫ (β_ Δ[1] _).hom = SSet.ι₁ := by
      ext : 1 <;> simp [pathSpace.incl, SSet.ι₁_snd]
    have e' : SSet.ι₁ ≫ c = hoPullback.snd f g ≫ g ≫ pathSpace.const Z := by
      have k : (SSet.ι₁ : hoPullback f g ⟶ _) ≫ (hoPullback.path f g ▷ Δ[1]) =
          hoPullback.path f g ≫ SSet.ι₁ := by
        ext : 1 <;> simp
      simp only [c]
      rw [reassoc_of% k, pathSpace.ι₁_contractionEnd, ← hoPullback.condition₁_assoc]
    rw [reassoc_of% e]
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp only [H, Category.assoc, hoPullback.mk_fst, hoPullback.lift_fst]
      rw [reassoc_of% e', reassoc_of% (pathSpace.const_ev Z 0)]
    · simp [H]
    · simp only [H, Category.assoc, hoPullback.mk_path, hoPullback.lift_path]
      rw [e']
      simp [reassoc_of% h']
  · rw [← MonoidalClosed.curry_natural_right]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_eq]
    simp only [H, c, Category.assoc, hoPullback.mk_fst]
    rw [← BraidedCategory.braiding_naturality_right_assoc,
      reassoc_of% (braiding_contractionEnd_ev_zero Z)]

section Generic

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})} {a b : SimplexCategoryᵒᵖ}

/-- A cell with paths from its vertices to marks is pinned. -/
theorem exists_pinned_of_paths (c : ((Y.obj a).obj b) _⦋0⦌)
    (m : Fin (a.unop.len + 1) → levelPoint Y 0)
    (γ : Fin (a.unop.len + 1) → (Δ[0] ⟶ pathSpace ((Y _⦋0⦌).obj b)))
    (h₀ : ∀ v, γ v ≫ pathSpace.ev _ 0 = SSet.const
      (((Y.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app b).app (op ⦋0⦌) c))
    (h₁ : ∀ v, γ v ≫ pathSpace.ev _ 1 =
        (SSet.const (m v) : Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj b) ≫
      (pointsMap (Y _⦋0⦌)).app b) :
    ∃ K : (((pinned Y).obj a).obj b) _⦋0⦌,
      (((pinnedι Y).app a).app b).app (op ⦋0⦌) K = c ∧
      (SSet.const K : Δ[0] ⟶ _) ≫ marksApp a b = vertexPower.lift a (fun v =>
        (SSet.const (m v) : Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj b)) ∧
      ∀ v, (SSet.const K : Δ[0] ⟶ _) ≫ pinsApp a b ≫ (ihom Δ[1]).map (vertexPower.π a _ v) =
        γ v := by
  let P : Δ[0] ⟶ pathSpace ((vertexPower.obj a).obj ((Y _⦋0⦌).obj b)) :=
    vertexPower.lift a γ ≫ vertexPower.toPathSpace a _
  have hP : ∀ v, P ≫ (ihom Δ[1]).map (vertexPower.π a _ v) = γ v := fun v =>
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (vertexPower.toPathSpace_map_π _ v)).trans (vertexPower.lift_π _ v))
  have hev : ∀ v i, P ≫ pathSpace.ev _ i ≫ vertexPower.π a _ v = γ v ≫ pathSpace.ev _ i :=
    fun v i => by rw [← pathSpace.map_ev, ← Category.assoc, hP v]
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ : ∃ φ : Δ[0] ⟶ ((pinned Y).obj a).obj b,
      φ ≫ ((pinnedι Y).app a).app b = SSet.const c ∧
      φ ≫ marksApp a b = vertexPower.lift a (fun v =>
        (SSet.const (m v) : Δ[0] ⟶ (discreteSpace (levelPoint Y 0)).obj b)) ∧
      φ ≫ pinsApp a b = P := by
    refine ⟨hoPullback.mk (SSet.const c) _ P ?_ ?_, hoPullback.mk_fst _ _ _ _ _,
      hoPullback.mk_snd _ _ _ _ _, hoPullback.mk_path _ _ _ _ _⟩
    · refine vertexPower.hom_ext fun v => ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_
        ((Category.assoc _ _ _).trans (hev v 0)).symm)
      rw [h₀ v]
      exact SSet.const_comp _ _
    · refine vertexPower.hom_ext fun v => ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (hev v 1)).symm
      rw [h₁ v]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (vertexPower.map_π _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (vertexPower.lift_π _ v))))
  refine ⟨SSet.yonedaEquiv φ, ?_, ?_, fun v => ?_⟩
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hφ₁).trans (SSet.yonedaEquiv_const _))
  · rw [← eq_const_yonedaEquiv]
    exact hφ₂
  · rw [← eq_const_yonedaEquiv, ← Category.assoc, hφ₃, hP]

/-- The paths of the image of a pinned cell. -/
theorem pinnedMap_pins (φ : Y ⟶ Y') (K : (((pinned Y).obj a).obj b) _⦋0⦌)
    (v : Fin (a.unop.len + 1)) :
    (SSet.const ((((pinnedMap φ).app a).app b).app (op ⦋0⦌) K) : Δ[0] ⟶ _) ≫ pinsApp a b ≫
        (ihom Δ[1]).map (vertexPower.π a _ v) =
      (SSet.const K ≫ pinsApp a b ≫ (ihom Δ[1]).map (vertexPower.π a _ v)) ≫
        (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app b) := by
  rw [← SSet.const_comp, Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp]
  refine congrArg (SSet.const K ≫ ·) ?_
  refine (hoPullback.map_path_assoc _ _ _
    (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality φ)) _).trans ?_
  refine congrArg (pinsApp a b ≫ ·) ?_
  rw [← Functor.map_comp]
  exact congrArg (ihom Δ[1]).map (vertexPower.map_π _ _)

end Generic

section Vertices

variable {n : ℕ}

/-- The structure maps of a joined space at indices in split form. -/
theorem joinFirst_map_cons (L : SimplicialObject (NUpleSimplicialSpace.{u} n))
    {a a' : SimplexCategory} (α : a ⟶ a') {k k' : Fin n → SimplexCategory} (β : k ⟶ k') :
    ((joinFirst n).obj L).map ((consFunctor n).map (Prod.mkHom α β)).op =
      (L.map α.op).app (op k') ≫ (L.obj (op a)).map β.op :=
  rfl

/-- The map from a level in split form along a map of indices. -/
def joinRow (L : SimplicialObject (NUpleSimplicialSpace.{u} n)) {a : SimplexCategory}
    {K : Fin (n + 1) → SimplexCategory} {k : Fin n → SimplexCategory}
    (θ : K ⟶ (consFunctor n).obj (a, k)) :
    (L.obj (op a)).obj (op k) ⟶ ((joinFirst n).obj L).obj (op K) :=
  ((joinFirst n).obj L).map θ.op

/-- Relabelling acts as the identity on a joined space. -/
theorem joinFirst_map_relabelFirst (L : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (K : Fin (n + 1) → SimplexCategory) :
    ((joinFirst n).obj L).map (relabelFirst n K).op = 𝟙 _ := by
  show (L.map (𝟙 (op (K 0)))).app (op fun i : Fin n => K i.succ) ≫
    (L.obj (op (K 0))).map (𝟙 (op fun i : Fin n => K i.succ)) = _
  simp
  rfl

/-- Maps from levels in split form followed by structure maps. -/
theorem joinRow_map (L : SimplicialObject (NUpleSimplicialSpace.{u} n)) {a : SimplexCategory}
    {K K' : Fin (n + 1) → SimplexCategory} {k : Fin n → SimplexCategory}
    (θ : K ⟶ (consFunctor n).obj (a, k)) (γ : K' ⟶ K) :
    joinRow L θ ≫ ((joinFirst n).obj L).map γ.op = joinRow L (γ ≫ θ) :=
  (((joinFirst n).obj L).map_comp θ.op γ.op).symm

/-- A map out of a joined space after a map from a level in split form is that map followed by
the structure map. -/
theorem joinRow_comp_app (L : SimplicialObject (NUpleSimplicialSpace.{u} n))
    {G : NUpleSimplicialSpace.{u} (n + 1)} (η : (joinFirst n).obj L ⟶ G) {a : SimplexCategory}
    {K : Fin (n + 1) → SimplexCategory} {k : Fin n → SimplexCategory}
    (θ : K ⟶ (consFunctor n).obj (a, k)) :
    joinRow L θ ≫ η.app (op K) = η.app (op ((consFunctor n).obj (a, k))) ≫ G.map θ.op :=
  η.naturality θ.op

/-- The image of a vertex among the cells under a map of spaces is read at its level. -/
theorem mapPoint_cellsMap_app {X : SSet.{u}} {F G : NUpleSimplicialSpace.{u} (n + 2)} (η : F ⟶ G)
    (ρ : X ⟶ F.obj (op ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)))) (x : X _⦋0⦌) :
    mapPoint (Bridge.cellsMap 1 η) (ρ.app (op ⦋0⦌) x) = (ρ ≫ η.app _).app (op ⦋0⦌) x :=
  rfl

/-- Structure maps in the later directions followed by maps from levels in split form. -/
theorem map_comp_joinRow (L : SimplicialObject (NUpleSimplicialSpace.{u} n)) {a : SimplexCategory}
    {K : Fin (n + 1) → SimplexCategory} {k k' : Fin n → SimplexCategory}
    (f : k ⟶ k') (θ : K ⟶ (consFunctor n).obj (a, k)) :
    (L.obj (op a)).map f.op ≫ joinRow L θ =
      joinRow L (θ ≫ (consFunctor n).map (Prod.mkHom (𝟙 a) f)) := by
  have e : (L.obj (op a)).map f.op =
      ((joinFirst n).obj L).map ((consFunctor n).map (Prod.mkHom (𝟙 a) f)).op := by
    refine Eq.trans ?_ (joinFirst_map_cons L (𝟙 a) f).symm
    simp
  refine (congrArg (· ≫ joinRow L θ) e).trans ?_
  exact (((joinFirst n).obj L).map_comp _ θ.op).symm

/-- Structure maps in the first direction followed by maps from levels in split form. -/
theorem first_comp_joinRow (L : SimplicialObject (NUpleSimplicialSpace.{u} n)) {a : SimplexCategory}
    {K K' : Fin (n + 1) → SimplexCategory} (α : a ⟶ K' 0)
    (θ : K ⟶ (consFunctor n).obj (a, fun i => K' i.succ)) (γ : K ⟶ K')
    (h : θ ≫ (consFunctor n).map (Prod.mkHom α (𝟙 _)) = γ ≫ relabelFirst n K') :
    (L.map α.op).app (op fun i => K' i.succ) ≫ joinRow L θ = ((joinFirst n).obj L).map γ.op := by
  have e : (L.map α.op).app (op fun i => K' i.succ) = ((joinFirst n).obj L).map
      ((consFunctor n).map
        (Prod.mkHom α (𝟙 (fun i => K' i.succ : Fin n → SimplexCategory)))).op := by
    refine Eq.trans ?_ (joinFirst_map_cons L α (𝟙 _)).symm
    simp
  have e₁ : ((joinFirst n).obj L).map
      (γ ≫ relabelFirst n K').op = ((joinFirst n).obj L).map γ.op := by
    rw [op_comp, Functor.map_comp, joinFirst_map_relabelFirst L K']
    exact Category.id_comp _
  refine (congrArg (· ≫ joinRow L θ) e).trans
    ((((joinFirst n).obj L).map_comp _ θ.op).symm.trans ?_)
  rw [← op_comp, h]
  exact e₁

variable {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  {Q : J ⥤ SSet.{u}} (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J)

/-- The image of an object is its own vertex. -/
theorem markAt_comp_vertexLegAt (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    markAt A g j k ≫ vertexLegAt A j (op ⦋0⦌) k =
      vertexPower.lift (op ⦋0⦌) (fun _ => 𝟙 (Q.obj j)) ≫
        (vertexPower.obj (op ⦋0⦌)).map (markAt A g j k) := by
  refine vertexPower.hom_ext fun v => ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
    ((congrArg (vertexPower.lift _ _ ≫ ·) (vertexPower.map_π _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ markAt A g j k)
        (vertexPower.lift_π _ _)).trans (Category.id_comp _))))).symm)
  show markAt A g j k ≫ (((splitFirst (n + 1)).obj (A.obj j)).map
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ v).op).app k = markAt A g j k
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ v = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- A new object as a point of a level `(⦋0⦌, k)`. -/
def objectAt (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Q.obj j ⟶ (((repointedLevels A g).obj j).obj (op ⦋0⦌)).obj k :=
  hoPullback.lift (markAt_comp_vertexLegAt g j k)

/-- The map from a level `(⦋0⦌, k)` of the new space along a map of indices. -/
def levelRow {K : Fin (n + 2) → SimplexCategory} {k : Fin (n + 1) → SimplexCategory}
    (θ : K ⟶ (consFunctor (n + 1)).obj (⦋0⦌, k)) :
    (((repointedLevels A g).obj j).obj (op ⦋0⦌)).obj (op k) ⟶
      ((repointed A g).obj j).obj (op K) :=
  joinRow ((repointedLevels A g).obj j) θ

/-- The projection of the maps from levels `(⦋0⦌, k)`. -/
theorem levelRow_fst {K : Fin (n + 2) → SimplexCategory} {k : Fin (n + 1) → SimplexCategory}
    (θ : K ⟶ (consFunctor (n + 1)).obj (⦋0⦌, k)) :
    levelRow g j θ ≫ ((repointedι A g).app j).app (op K) =
      hoPullback.fst (vertexLegAt A j (op ⦋0⦌) (op k))
        ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j (op k))) ≫ (A.obj j).map θ.op :=
  (joinRow_comp_app ((repointedLevels A g).obj j) ((repointedι A g).app j) θ).trans
    (congrArg (fun t => t ≫ (A.obj j).map θ.op) (repointedι_app_cons j ⦋0⦌ k))

/-- The projection of a new object is its image. -/
theorem objectAt_fst (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    objectAt g j k ≫ hoPullback.fst _ _ = markAt A g j k :=
  hoPullback.lift_fst _

/-- The image of an object at the zero index. -/
theorem markAt_zero : markAt A g j (op (zeroIndex (n + 1))) = g.app j := by
  refine (congrArg (g.app j ≫ ·) ?_).trans (Category.comp_id _)
  exact (congrArg (fun t => ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌))).map
    (Quiver.Hom.op t)) (hom_zeroIndex_ext (toZero (zeroIndex (n + 1))) (𝟙 _))).trans
      (CategoryTheory.Functor.map_id _ _)

/-- The vertex of a new object among the cells of the new space. -/
def objectVertex (q : (Q.obj j) _⦋0⦌) : levelPoint (((repointed A g).obj j).cells 1) 0 :=
  (levelRow g j (simplexIndexIso n ⦋0⦌).hom).app (op ⦋0⦌)
    ((objectAt g j (op (zeroIndex (n + 1)))).app (op ⦋0⦌) q)

/-- The projection of the vertex of a new object is its mark. -/
theorem mapPoint_objectVertex (q : (Q.obj j) _⦋0⦌) :
    mapPoint (Bridge.cellsMap 1 ((repointedι A g).app j)) (objectVertex g j q) =
      objectMark g j q := by
  refine (mapPoint_cellsMap_app ((repointedι A g).app j) (levelRow g j (simplexIndexIso n ⦋0⦌).hom)
    _).trans ((congrArg (fun t => t.app (op ⦋0⦌) ((objectAt g j (op (zeroIndex (n + 1)))).app
      (op ⦋0⦌) q)) (levelRow_fst g j (simplexIndexIso n ⦋0⦌).hom)).trans ?_)
  refine congrArg (((A.obj j).map (simplexIndexIso n ⦋0⦌).hom.op).app (op ⦋0⦌)) ?_
  exact congrArg (fun t => t.app (op ⦋0⦌) q)
    ((objectAt_fst g j _).trans (markAt_zero g j))

/-- The structure maps of the levels in the later directions, on the three components. -/
theorem repointedLevels_map_later {a : SimplexCategoryᵒᵖ}
    {k k' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (f : k ⟶ k') :
    (((repointedLevels A g).obj j).obj a).map f ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ (((splitFirst (n + 1)).obj (A.obj j)).obj a).map f ∧
      (((repointedLevels A g).obj j).obj a).map f ≫ hoPullback.snd (vertexLegAt A j a k')
          ((vertexPower.obj a).map (markAt A g j k')) =
        hoPullback.snd _ _ ∧
      (((repointedLevels A g).obj j).obj a).map f ≫ hoPullback.path _ _ =
        hoPullback.path _ _ ≫ (ihom Δ[1]).map ((vertexPower.obj a).map
          ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).map f)) := by
  have e₁ := uncurry_map_later (A ⋙ splitFirst (n + 1)) j a f
  have e₂ := uncurry_map_later ((Q ⋙ Functor.const _) ⋙ vertexPowers (n + 1)) j a f
  have e₃ := uncurry_map_later (zeroRow A ⋙ vertexPowers (n + 1)) j a f
  refine ⟨(hoPullback.map_fst _ _ _ ((vertexLegs A).naturality _).symm
    ((markLegs A g).naturality _).symm).trans (congrArg (hoPullback.fst _ _ ≫ ·) e₁),
    ((hoPullback.map_snd _ _ _ ((vertexLegs A).naturality _).symm
      ((markLegs A g).naturality _).symm).trans (congrArg (hoPullback.snd _ _ ≫ ·)
        (e₂.trans ((vertexPower.obj a).map_id _)))).trans (Category.comp_id _),
    (hoPullback.map_path _ _ _ ((vertexLegs A).naturality _).symm
      ((markLegs A g).naturality _).symm).trans
        (congrArg (fun t => hoPullback.path _ _ ≫ (ihom Δ[1]).map t) e₃)⟩

/-- The structure maps of the levels in the first direction, on the three components. -/
theorem repointedLevels_map_first {a a' : SimplexCategoryᵒᵖ} (α : a ⟶ a')
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (v : Fin (a'.unop.len + 1)) :
    (((repointedLevels A g).obj j).map α).app k ≫ hoPullback.fst _ _ =
        hoPullback.fst _ _ ≫ (((splitFirst (n + 1)).obj (A.obj j)).map α).app k ∧
      (((repointedLevels A g).obj j).map α).app k ≫ hoPullback.snd _ _ ≫
          vertexPower.π a' (Q.obj j) v =
        hoPullback.snd _ _ ≫ vertexPower.π a (Q.obj j) (α.unop.toOrderHom v) ∧
      (((repointedLevels A g).obj j).map α).app k ≫ hoPullback.path _ _ ≫
          (ihom Δ[1]).map (vertexPower.π a' _ v) =
        hoPullback.path _ _ ≫ (ihom Δ[1]).map (vertexPower.π a _ (α.unop.toOrderHom v)) := by
  refine ⟨(hoPullback.map_fst _ _ _ ((vertexLegs A).naturality _).symm
    ((markLegs A g).naturality _).symm).trans (congrArg (hoPullback.fst _ _ ≫ ·)
      (uncurry_map_id_first (A ⋙ splitFirst (n + 1)) j α k)), ?_, ?_⟩
  · refine (hoPullback.map_snd_assoc _ _ _ ((vertexLegs A).naturality _).symm
      ((markLegs A g).naturality _).symm _).trans ?_
    refine congrArg (hoPullback.snd _ _ ≫ ·) ?_
    refine (congrArg (· ≫ vertexPower.π a' (Q.obj j) v)
      (uncurry_map_id_first ((Q ⋙ Functor.const _) ⋙ vertexPowers (n + 1)) j α k)).trans ?_
    rfl
  · refine (hoPullback.map_path_assoc _ _ _ ((vertexLegs A).naturality _).symm
      ((markLegs A g).naturality _).symm _).trans ?_
    refine congrArg (hoPullback.path _ _ ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans
      (congrArg (ihom Δ[1]).map ?_))
    refine (congrArg (· ≫ vertexPower.π a' _ v)
      (uncurry_map_id_first (zeroRow A ⋙ vertexPowers (n + 1)) j α k)).trans ?_
    rfl

/-- The points of a new object correspond along the later directions. -/
theorem objectAt_map (k : Fin (n + 1) → SimplexCategory) :
    objectAt g j (op (zeroIndex (n + 1))) ≫
        (((repointedLevels A g).obj j).obj (op ⦋0⦌)).map (toZero k).op =
      objectAt g j (op k) := by
  obtain ⟨h₁, h₂, h₃⟩ := repointedLevels_map_later g j (a := op ⦋0⦌)
    (k := op (zeroIndex (n + 1))) (k' := op k) (toZero k).op
  have hm : markAt A g j (op (zeroIndex (n + 1))) ≫
      (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).map (toZero k).op =
        markAt A g j (op k) := congrArg (· ≫ _) (markAt_zero g j)
  refine hoPullback.hom_ext ?_ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (objectAt_fst g j _)).trans
        (hm.trans (objectAt_fst g j _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
      ((hoPullback.lift_snd _).trans (hoPullback.lift_snd _).symm))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hoPullback.lift_path _)).trans
        (Eq.trans ?_ (hoPullback.lift_path _).symm))))
    let G := (vertexPower.obj (op ⦋0⦌)).map
      ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).map (toZero k).op)
    refine (Category.assoc _ _ _).trans
        ((congrArg (markAt A g j _ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (vertexLegAt A j _ _ ≫ ·) (pathSpace.const_map G)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G ≫ pathSpace.const _)
      (markAt_comp_vertexLegAt g j _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ pathSpace.const _)
      (markAt_comp_vertexLegAt g j _)).symm.trans (Category.assoc _ _ _))
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (vertexPower.lift _ _ ≫ ·) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pathSpace.const _)
      (((vertexPower.obj (op ⦋0⦌)).map_comp _ _).symm.trans
        (congrArg (vertexPower.obj (op ⦋0⦌)).map hm)))

variable {g j} {a b : ℕ}
  (z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌) (v : Fin (a + 1))

/-- The later directions of an index of cells. -/
abbrev cellTail (n : ℕ) (a b : SimplexCategory) : (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  op fun i => cellIndex n a b i.succ

/-- A vertex of a vertex of a change of objects, in the level `(⦋0⦌, k)`. -/
abbrev repointedVertex : Δ[0] ⟶ (((repointedLevels A g).obj j).obj (op ⦋0⦌)).obj
    (cellTail n ⦋a⦌ ⦋b⦌) :=
  SSet.const (repointedPoint z) ≫ (((repointedLevels A g).obj j).map
    (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (cellTail n ⦋a⦌ ⦋b⦌)

/-- The levels `(⦋0⦌, k)` of the new space read among its cells. -/
abbrev repointedZeroRow (g : Q ⟶ A ⋙ objectSpace (n + 1)) (j : J) (a b : SimplexCategory) :
    (((repointedLevels A g).obj j).obj (op ⦋0⦌)).obj (cellTail n a b) ⟶
      ((((repointed A g).obj j).cells 1) _⦋0⦌).obj (op b) :=
  levelRow g j (zeroRowHom n a b)

/-- The component of a vertex in the new objects. -/
theorem repointedVertex_snd : repointedVertex z v ≫ hoPullback.snd _ _ ≫
    vertexPower.π (op ⦋0⦌) (Q.obj j) (0 : Fin 1) = SSet.const (repointedObject z v) := by
  have e : (((repointedLevels A g).obj j).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app
      (cellTail n ⦋a⦌ ⦋b⦌) ≫ hoPullback.snd _ _ ≫ vertexPower.π (op ⦋0⦌) (Q.obj j) (0 : Fin 1) =
      hoPullback.snd _ _ ≫ vertexPower.π (op ⦋a⦌) (Q.obj j) v := by
    exact (repointedLevels_map_first g j (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op
      (cellTail n ⦋a⦌ ⦋b⦌) (0 : Fin 1)).2.1
  exact (Category.assoc _ _ _).trans ((congrArg (SSet.const (repointedPoint z) ≫ ·) e).trans
    (SSet.const_comp _ _))

/-- The path of a vertex. -/
theorem repointedVertex_path : repointedVertex z v ≫ hoPullback.path _ _ ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)) =
    SSet.const (repointedPoint z) ≫ hoPullback.path _ _ ≫
      (ihom Δ[1]).map (vertexPower.π (op ⦋a⦌) _ v) :=
  (Category.assoc _ _ _).trans (congrArg (SSet.const (repointedPoint z) ≫ ·)
    (repointedLevels_map_first g j (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op
      (cellTail n ⦋a⦌ ⦋b⦌) (0 : Fin 1)).2.2)

/-- The vertices of a cell read among the cells. -/
theorem repointedVertex_zeroRow : repointedVertex z v ≫ repointedZeroRow g j ⦋a⦌ ⦋b⦌ =
    SSet.const (((((repointed A g).obj j).cells 1).map
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app (op ⦋b⦌) |>.app (op ⦋0⦌) z) := by
  refine (Category.assoc _ _ _).trans ((congrArg (SSet.const (repointedPoint z) ≫ ·)
    (first_comp_joinRow ((repointedLevels A g).obj j) (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)
      (K' := cellIndex n ⦋a⦌ ⦋b⦌) (zeroRowHom n ⦋a⦌ ⦋b⦌)
      ((cellIndexFunctor 1 (n + 2)).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌)))
      (zeroRowHom_comp_vertex ⦋a⦌ ⦋b⦌ v))).trans ?_)
  exact SSet.const_comp _ _

/-- The projection of the levels `(⦋0⦌, k)` read among the cells. -/
theorem repointedZeroRow_fst : repointedZeroRow g j ⦋a⦌ ⦋b⦌ ≫
    ((Bridge.cellsMap 1 ((repointedι A g).app j)).app (op ⦋0⦌)).app (op ⦋b⦌) =
      hoPullback.fst _ _ ≫ zeroRowMap j ⦋a⦌ ⦋b⦌ :=
  levelRow_fst g j (zeroRowHom n ⦋a⦌ ⦋b⦌)

/-- A new object read among the cells is its vertex. -/
theorem objectAt_zeroRow (q : (Q.obj j) _⦋0⦌) :
    (SSet.const q ≫ objectAt g j (cellTail n ⦋a⦌ ⦋b⦌) ≫ repointedZeroRow g j ⦋a⦌ ⦋b⦌ :
      Δ[0] ⟶ _) =
      (SSet.const (objectVertex g j q) : Δ[0] ⟶ (discreteSpace
          (levelPoint (((repointed A g).obj j).cells 1) 0)).obj (op ⦋b⦌)) ≫
        (pointsMap ((((repointed A g).obj j).cells 1) _⦋0⦌)).app (op ⦋b⦌) := by
  let L := (repointedLevels A g).obj j
  have h : zeroRowHom n ⦋a⦌ ⦋b⦌ ≫ (consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋0⦌)
      (toZero fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) =
      (cellIndexFunctor 1 (n + 2)).map
          (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)) ≫
        (simplexIndexIso n ⦋0⦌).hom := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
  have e : objectAt g j (cellTail n ⦋a⦌ ⦋b⦌) ≫ repointedZeroRow g j ⦋a⦌ ⦋b⦌ =
      objectAt g j (op (zeroIndex (n + 1))) ≫ (levelRow g j (simplexIndexIso n ⦋0⦌).hom ≫
        ((repointed A g).obj j).map ((cellIndexFunctor 1 (n + 2)).map
          (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))).op) := by
    refine (congrArg (· ≫ repointedZeroRow g j ⦋a⦌ ⦋b⦌) (objectAt_map g j _).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (objectAt g j _ ≫ ·) ?_))
    exact (map_comp_joinRow L _ _).trans ((congrArg (joinRow L) h).trans (joinRow_map L _ _).symm)
  refine (congrArg (SSet.const q ≫ ·) e).trans ?_
  refine (SSet.const_comp _ _).trans
    ((congrArg SSet.const ?_).trans (SSet.const_comp _ _).symm)
  exact (congrArg ((((repointed A g).obj j).cells 1 _⦋0⦌).map
    (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op |>.app (op ⦋0⦌)) (discreteVertexMap_app_zero id _)).symm

/-- A vertex of a change of objects is a pinned cell of the new space at the vertices of its new
objects, whose image is its reading. -/
theorem exists_repointedEdge :
    ∃ K : (((pinned (((repointed A g).obj j).cells 1)) _⦋a⦌) _⦋b⦌) _⦋0⦌,
      (((pinnedι (((repointed A g).obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)).app
          (op ⦋0⦌) K = z ∧
        (SSet.const K : Δ[0] ⟶ _) ≫ marksApp (op ⦋a⦌) (op ⦋b⦌) =
          vertexPower.lift _ (fun v => (SSet.const (objectVertex g j (repointedObject z v)) :
            Δ[0] ⟶ (discreteSpace (levelPoint (((repointed A g).obj j).cells 1) 0)).obj
              (op ⦋b⦌))) ∧
        (((pinnedMap (Bridge.cellsMap 1 ((repointedι A g).app j))).app (op ⦋a⦌)).app
            (op ⦋b⦌)).app (op ⦋0⦌) K = repointedPin z := by
  let kb := cellTail n ⦋a⦌ ⦋b⦌
  have hr : vertexLegAt A j (op ⦋0⦌) kb ≫ vertexPower.π (op ⦋0⦌) _ (0 : Fin 1) = 𝟙 _ := by
    show (((splitFirst (n + 1)).obj (A.obj j)).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app kb = 𝟙 _
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hr' : vertexPower.π (op ⦋0⦌) _ (0 : Fin 1) ≫ vertexLegAt A j (op ⦋0⦌) kb = 𝟙 _ :=
    vertexPower.hom_ext fun v => by
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
  obtain ⟨Γ, h₀, h₁, h₂⟩ := exists_paths_to_mark (vertexLegAt A j (op ⦋0⦌) kb)
    ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j kb)) _ hr hr'
  let γ := fun v : Fin (a + 1) =>
    repointedVertex z v ≫ Γ ≫ (ihom Δ[1]).map (repointedZeroRow g j ⦋a⦌ ⦋b⦌)
  have hγ₀ : ∀ v, γ v ≫ pathSpace.ev _ 0 = SSet.const
      (((((repointed A g).obj j).cells 1).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app
        (op ⦋b⦌) |>.app (op ⦋0⦌) z) := fun v => by
    refine Eq.trans ?_ (repointedVertex_zeroRow z v)
    refine (Category.assoc _ _ _).trans (congrArg (repointedVertex z v ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (Γ ≫ ·) (pathSpace.map_ev _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans (Category.id_comp _))))
  have hsec : hoPullback.lift (a := (vertexPower.obj (op ⦋0⦌)).map (markAt A g j kb) ≫
        vertexPower.π (op ⦋0⦌) _ (0 : Fin 1)) (b := 𝟙 _) (f := vertexLegAt A j (op ⦋0⦌) kb)
      (g := (vertexPower.obj (op ⦋0⦌)).map (markAt A g j kb))
      (by rw [Category.assoc, hr', Category.comp_id, Category.id_comp]) =
      vertexPower.π (op ⦋0⦌) (Q.obj j) (0 : Fin 1) ≫ objectAt g j kb := by
    have hπ : vertexPower.π (op ⦋0⦌) (Q.obj j) (0 : Fin 1) ≫
        vertexPower.lift (op ⦋0⦌) (fun _ => 𝟙 (Q.obj j)) = 𝟙 _ := vertexPower.hom_ext fun v => by
      obtain rfl : v = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [Category.assoc, vertexPower.lift_π, Category.comp_id, Category.id_comp]
    refine Eq.trans ?_ (hoPullback.comp_lift (markAt_comp_vertexLegAt g j kb) _).symm
    refine hoPullback.lift_congr _ ?_ hπ.symm
    exact vertexPower.map_π _ _
  have hγ₁ : ∀ v, γ v ≫ pathSpace.ev _ 1 =
      (SSet.const (objectVertex g j (repointedObject z v)) : Δ[0] ⟶ (discreteSpace
        (levelPoint (((repointed A g).obj j).cells 1) 0)).obj (op ⦋b⦌)) ≫
          (pointsMap ((((repointed A g).obj j).cells 1) _⦋0⦌)).app (op ⦋b⦌) := fun v => by
    refine Eq.trans ?_ (objectAt_zeroRow (a := a) (b := b) (repointedObject z v))
    refine (Category.assoc _ _ _).trans ((congrArg (repointedVertex z v ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (Γ ≫ ·) (pathSpace.map_ev _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ repointedZeroRow g j ⦋a⦌ ⦋b⦌)
          (h₁.trans (congrArg (hoPullback.snd _ _ ≫ ·) hsec))))))).trans ?_)
    refine Eq.trans ?_ (congrArg (· ≫ objectAt g j kb ≫ repointedZeroRow g j ⦋a⦌ ⦋b⦌)
      (repointedVertex_snd z v))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (repointedVertex z v ≫ ·)
      ((congrArg (· ≫ repointedZeroRow g j ⦋a⦌ ⦋b⦌) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _))
  obtain ⟨K, hK₁, hK₂, hK₃⟩ := exists_pinned_of_paths (Y := ((repointed A g).obj j).cells 1)
    (a := op ⦋a⦌) (b := op ⦋b⦌) z (fun v => objectVertex g j (repointedObject z v)) γ hγ₀ hγ₁
  refine ⟨K, hK₁, hK₂, eq_of_const_eq (pinned_hom_ext_components ?_ ?_ ?_)⟩
  · refine (SSet.const_comp _ _).trans (Eq.trans ?_ (hoPullback.mk_fst _ _ _ _ _).symm |>.trans
      (congrArg (fun t => t ≫ _) (eq_const_yonedaEquiv _)))
    refine congrArg SSet.const ?_
    refine (congrArg (fun t => ((t.app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) K)
      (pinnedMap_comp_pinnedι (Bridge.cellsMap 1 ((repointedι A g).app j)))).trans ?_
    exact congrArg ((((Bridge.cellsMap 1 ((repointedι A g).app j)).app (op ⦋a⦌)).app
      (op ⦋b⦌)).app (op ⦋0⦌)) hK₁
  · refine Eq.trans ?_ ((hoPullback.mk_snd _ _ _ _ _).symm.trans
      (congrArg (fun t => t ≫ _) (eq_const_yonedaEquiv _)))
    refine (congrArg (· ≫ marksApp (op ⦋a⦌) (op ⦋b⦌)) (SSet.const_comp K
      (((pinnedMap (Bridge.cellsMap 1 ((repointedι A g).app j))).app (op ⦋a⦌)).app
        (op ⦋b⦌))).symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.const K ≫ ·)
      (hoPullback.map_snd _ _ _ (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋b⦌))
        (vertexLeg_naturality (Bridge.cellsMap 1 ((repointedι A g).app j))))
        (congrArg (fun t => (t.app (op ⦋a⦌)).app (op ⦋b⦌))
          (markLeg_naturality (Bridge.cellsMap 1 ((repointedι A g).app j)))))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hK₂).trans
      (vertexPower.hom_ext fun v => ?_))
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (vertexPower.map_π _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (vertexPower.lift_π _ v)).trans ?_)
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (vertexPower.lift_π _ v).symm)
    exact congrArg SSet.const (mapPoint_objectVertex g j _)
  · refine pathSpace_power_hom_ext fun v => ?_
    refine (Category.assoc _ _ _).trans ((pinnedMap_pins _ K v).trans
      ((congrArg (· ≫ _) (hK₃ v)).trans ?_))
    have hp : (SSet.const (repointedPin z) : Δ[0] ⟶ _) ≫ pinsApp (op ⦋a⦌) (op ⦋b⦌) =
        repointedPathMap z :=
      (congrArg (· ≫ pinsApp (op ⦋a⦌) (op ⦋b⦌)) (eq_const_yonedaEquiv _)).symm.trans
        (hoPullback.mk_path _ _ _ (repointedCell_comp_vertexLeg z)
          (repointedMarks_comp_markLeg z))
    refine Eq.trans ?_ (congrArg (· ≫ _) hp).symm
    refine (Category.assoc _ _ _).trans ((congrArg (repointedVertex z v ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (Γ ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans
        ((congrArg (ihom Δ[1]).map repointedZeroRow_fst).trans ((ihom Δ[1]).map_comp _ _)))).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
            (Category.assoc _ _ _)))))).trans ?_)
    refine ((congrArg (repointedVertex z v ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (repointedVertex_path z v)).trans ?_)))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (SSet.const (repointedPoint z) ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (hoPullback.path _ _ ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans
      ((congrArg (ihom Δ[1]).map (vertexPower.map_π _ _).symm).trans ((ihom Δ[1]).map_comp _ _)))

omit z v in
/-- A pinned cell whose marks are the images of new objects is the reading of a vertex with these
objects. -/
theorem exists_repointed_of_pin (e : (((pinned ((A.obj j).cells 1)) _⦋a⦌) _⦋b⦌) _⦋0⦌)
    (q : Fin (a + 1) → (Q.obj j) _⦋0⦌)
    (h : (SSet.const e : Δ[0] ⟶ _) ≫ marksApp (op ⦋a⦌) (op ⦋b⦌) =
      vertexPower.lift _ (fun v => (SSet.const (objectMark g j (q v)) :
        Δ[0] ⟶ (discreteSpace (levelPoint ((A.obj j).cells 1) 0)).obj (op ⦋b⦌)))) :
    ∃ z : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌,
      repointedPin z = e ∧ ∀ v, repointedObject z v = q v := by
  let kb := cellTail n ⦋a⦌ ⦋b⦌
  let K := cellIndex n ⦋a⦌ ⦋b⦌
  let back : (consFunctor (n + 1)).obj (K 0, fun i => K i.succ) ⟶ K :=
    fun i => Fin.cases (𝟙 _) (fun _ => 𝟙 _) i
  let zback : (consFunctor (n + 1)).obj (⦋0⦌, fun i => K i.succ) ⟶ cellIndex n ⦋0⦌ ⦋b⦌ :=
    fun i => Fin.cases (𝟙 _) (fun i => eqToHom (cellIndex_tail ⦋a⦌ ⦋b⦌ i)) i
  have hback : relabelFirst (n + 1) K ≫ back = 𝟙 _ := funext fun i =>
    Fin.cases (show 𝟙 (K 0) ≫ 𝟙 (K 0) = 𝟙 (K 0) from Category.comp_id _)
      (fun i => show 𝟙 (K i.succ) ≫ 𝟙 (K i.succ) = 𝟙 (K i.succ) from Category.comp_id _) i
  have hz₁ : zback ≫ zeroRowHom n ⦋a⦌ ⦋b⦌ = 𝟙 _ := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Category.comp_id (𝟙 ⦋0⦌)
    · show eqToHom (cellIndex_tail ⦋a⦌ ⦋b⦌ i) ≫ eqToHom (cellIndex_tail ⦋a⦌ ⦋b⦌ i).symm = 𝟙 _
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  have hz₂ : zeroRowHom n ⦋a⦌ ⦋b⦌ ≫ zback = 𝟙 _ := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Category.comp_id (𝟙 ⦋0⦌)
    · show eqToHom (cellIndex_tail ⦋a⦌ ⦋b⦌ i).symm ≫ eqToHom (cellIndex_tail ⦋a⦌ ⦋b⦌ i) = 𝟙 _
      exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  let zr : (((A.obj j).cells 1) _⦋0⦌).obj (op ⦋b⦌) ⟶
      (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj kb := (A.obj j).map zback.op
  have hzr : zeroRowMap j ⦋a⦌ ⦋b⦌ ≫ zr = 𝟙 _ :=
    ((A.obj j).map_comp _ _).symm.trans ((congrArg (fun t => (A.obj j).map (Quiver.Hom.op t))
      hz₁).trans ((A.obj j).map_id _))
  have hzr' : zr ≫ zeroRowMap j ⦋a⦌ ⦋b⦌ = 𝟙 _ :=
    ((A.obj j).map_comp _ _).symm.trans ((congrArg (fun t => (A.obj j).map (Quiver.Hom.op t))
      hz₂).trans ((A.obj j).map_id _))
  let c : (((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋a⦌)).obj kb _⦋0⦌ :=
    ((A.obj j).map back.op).app (op ⦋0⦌)
      ((((pinnedι ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) e)
  let p : Δ[0] ⟶ pathSpace ((vertexPower.obj (op ⦋a⦌)).obj
      ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj kb)) :=
    (SSet.const e ≫ pinsApp (op ⦋a⦌) (op ⦋b⦌)) ≫
      (ihom Δ[1]).map ((vertexPower.obj (op ⦋a⦌)).map zr)
  have hc : ((A.obj j).map (relabelFirst (n + 1) K).op).app (op ⦋0⦌) c =
      (((pinnedι ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) e := by
    refine (map_app_map_app (A.obj j) _ _ _).trans ?_
    rw [hback, op_id, CategoryTheory.Functor.map_id]
    rfl
  let W := (vertexPower.obj (op ⦋a⦌)).map (zeroRowMap (A := A) j ⦋a⦌ ⦋b⦌)
  have hW : W ≫ (vertexPower.obj (op ⦋a⦌)).map zr = 𝟙 _ :=
    ((vertexPower.obj (op ⦋a⦌)).map_comp _ _).symm.trans
      ((congrArg (vertexPower.obj (op ⦋a⦌)).map hzr).trans ((vertexPower.obj _).map_id _))
  have hW' : (vertexPower.obj (op ⦋a⦌)).map zr ≫ W = 𝟙 _ :=
    ((vertexPower.obj (op ⦋a⦌)).map_comp _ _).symm.trans
      ((congrArg (vertexPower.obj (op ⦋a⦌)).map hzr').trans ((vertexPower.obj _).map_id _))
  have mono : ∀ {φ ψ : Δ[0] ⟶ (vertexPower.obj (op ⦋a⦌)).obj
      ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj kb)}, φ ≫ W = ψ ≫ W → φ = ψ :=
    fun {φ ψ} e => by
      have h' := congrArg (· ≫ (vertexPower.obj (op ⦋a⦌)).map zr) e
      have k : ∀ χ : Δ[0] ⟶ (vertexPower.obj (op ⦋a⦌)).obj
          ((((splitFirst (n + 1)).obj (A.obj j)).obj (op ⦋0⦌)).obj kb),
          (χ ≫ W) ≫ (vertexPower.obj (op ⦋a⦌)).map zr = χ := fun χ =>
        (Category.assoc χ _ _).trans ((congrArg (χ ≫ ·) hW).trans (Category.comp_id χ))
      exact (k φ).symm.trans (h'.trans (k ψ))
  have hp : p ≫ (ihom Δ[1]).map W = SSet.const e ≫ pinsApp (op ⦋a⦌) (op ⦋b⦌) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (((ihom Δ[1]).map_comp _ _).symm.trans
      ((congrArg (ihom Δ[1]).map hW').trans ((ihom Δ[1]).map_id _)))).trans (Category.comp_id _))
  have hev : ∀ i, (p ≫ pathSpace.ev _ i) ≫ W =
      (SSet.const e ≫ pinsApp (op ⦋a⦌) (op ⦋b⦌)) ≫ pathSpace.ev _ i := fun i => by
    rw [Category.assoc p, ← pathSpace.map_ev, ← Category.assoc, hp]
  have h₀ : SSet.const c ≫ vertexLegAt A j (op ⦋a⦌) kb = p ≫ pathSpace.ev _ 0 := by
    refine mono (Eq.trans ?_ ((hev 0).trans ((Category.assoc _ _ _).trans
      ((congrArg (SSet.const e ≫ ·) pinsApp_ev_zero).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _)))))).symm)
    refine vertexPower.hom_ext fun v => ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (vertexPower.map_π _ _)).trans ?_)
    have e₁ : ((vertexLeg ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌) ≫
        vertexPower.π (op ⦋a⦌) _ v =
          (A.obj j).map ((cellIndexFunctor 1 (n + 2)).map
            (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌))).op :=
      vertexPower.lift_π _ _
    have e₂ : vertexLegAt A j (op ⦋a⦌) kb ≫ vertexPower.π (op ⦋a⦌) _ v =
        (A.obj j).map ((consFunctor (n + 1)).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)
          (𝟙 (fun i => K i.succ : Fin (n + 1) → SimplexCategory)))).op := rfl
    refine (Category.assoc _ _ _).trans ((congrArg (SSet.const c ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₂))).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁)).symm
    refine (congrArg (SSet.const c ≫ ·) ((A.obj j).map_comp _ _).symm).trans ?_
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const (Eq.trans ?_ (congrArg _ hc))
    refine Eq.trans ?_ (map_app_map_app (A.obj j) _ _ _).symm
    exact congrArg (fun t => ((A.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌) c)
      (zeroRowHom_comp_vertex ⦋a⦌ ⦋b⦌ v)
  have h₁ : (vertexPower.lift (op ⦋a⦌) fun v => (SSet.const (q v) : Δ[0] ⟶ Q.obj j)) ≫
      (vertexPower.obj (op ⦋a⦌)).map (markAt A g j kb) = p ≫ pathSpace.ev _ 1 := by
    refine mono (Eq.trans ?_ ((hev 1).trans ((Category.assoc _ _ _).trans
      ((congrArg (SSet.const e ≫ ·) pinsApp_ev_one).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))))).symm)
    refine vertexPower.hom_ext fun v => ?_
    have e₀ : zeroRowHom n ⦋a⦌ ⦋b⦌ ≫ (consFunctor (n + 1)).map (Prod.mkHom (𝟙 ⦋0⦌)
        (toZero fun i : Fin (n + 1) => cellIndex n ⦋a⦌ ⦋b⦌ i.succ)) =
        (cellIndexFunctor 1 (n + 2)).map
            (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)) ≫
          (simplexIndexIso n ⦋0⦌).hom := funext fun i => by
      refine Fin.cases ?_ (fun i => ?_) i <;> exact Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
    have l : ∀ {X Y : SSet.{u}} (φ : Fin (a + 1) → (Δ[0] ⟶ X)) (f : X ⟶ Y),
        (vertexPower.lift (op ⦋a⦌) φ ≫ (vertexPower.obj (op ⦋a⦌)).map f) ≫
          vertexPower.π (op ⦋a⦌) Y v = φ v ≫ f := fun φ f => by
      rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.lift_π]
    refine (congrArg (· ≫ vertexPower.π (op ⦋a⦌) _ v) ((Category.assoc _ _ _).trans (congrArg
      (_ ≫ ·) ((vertexPower.obj (op ⦋a⦌)).map_comp _ _).symm))).trans ((l _ _).trans
        (Eq.trans ?_ (l _ _).symm))
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const ?_
    have c₁ : ((pointsMap (((A.obj j).cells 1) _⦋0⦌)).app (op ⦋b⦌)).app (op ⦋0⦌)
        (objectMark g j (q v)) = ((A.obj j).map ((cellIndexFunctor 1 (n + 2)).map
          (Prod.mkHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))).op).app (op ⦋0⦌)
            (objectMark g j (q v)) :=
      congrArg ((((A.obj j).cells 1) _⦋0⦌).map (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0).op |>.app
        (op ⦋0⦌)) (discreteVertexMap_app_zero id _)
    refine Eq.trans ?_ c₁.symm
    refine (map_app_map_app (A.obj j) _ _ _).trans
      (Eq.trans ?_ (map_app_map_app (A.obj j) _ _ _).symm)
    exact congrArg (fun t => ((A.obj j).map (Quiver.Hom.op t)).app (op ⦋0⦌) _) e₀
  let Z := hoPullback.mk (f := vertexLegAt A j (op ⦋a⦌) kb)
    (g := (vertexPower.obj (op ⦋a⦌)).map (markAt A g j kb)) (SSet.const c)
    (vertexPower.lift (op ⦋a⦌) fun v => SSet.const (q v)) p h₀ h₁
  let w : (((repointed A g).obj j).obj (op (cellIndex n ⦋a⦌ ⦋b⦌))) _⦋0⦌ := SSet.yonedaEquiv Z
  have hw : SSet.const (repointedPoint w) = Z := (eq_const_yonedaEquiv Z).symm
  have ho : ∀ v, repointedObject w v = q v := fun v => by
    refine eq_of_const_eq ((SSet.const_comp (repointedPoint w)
      (hoPullback.snd _ _ ≫ vertexPower.π (op ⦋a⦌) (Q.obj j) v)).symm.trans ?_)
    refine (congrArg (· ≫ _) hw).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ vertexPower.π (op ⦋a⦌) (Q.obj j) v)
      (hoPullback.mk_snd _ _ _ h₀ h₁)).trans
        (vertexPower.lift_π (a := op ⦋a⦌)
          (fun v : Fin (a + 1) => (SSet.const (q v) : Δ[0] ⟶ Q.obj j)) v)
  have hcell : repointedCell w =
      (((pinnedι ((A.obj j).cells 1)).app (op ⦋a⦌)).app (op ⦋b⦌)).app (op ⦋0⦌) e := by
    refine (repointedCell_eq w).trans (Eq.trans (congrArg _ ?_) hc)
    exact eq_of_const_eq ((SSet.const_comp (repointedPoint w) _).symm.trans
      ((congrArg (· ≫ _) hw).trans (hoPullback.mk_fst _ _ _ h₀ h₁)))
  refine ⟨w, eq_of_const_eq (pinned_hom_ext_components ?_ ?_ ?_), ho⟩
  · refine (congrArg (· ≫ _) (eq_const_yonedaEquiv _)).symm.trans
      ((hoPullback.mk_fst _ _ _ (repointedCell_comp_vertexLeg w)
        (repointedMarks_comp_markLeg w)).trans ?_)
    exact (congrArg SSet.const hcell).trans (SSet.const_comp _ _).symm
  · refine (congrArg (· ≫ _) (eq_const_yonedaEquiv _)).symm.trans
      ((hoPullback.mk_snd _ _ _ (repointedCell_comp_vertexLeg w)
        (repointedMarks_comp_markLeg w)).trans ?_)
    refine Eq.trans ?_ h.symm
    exact congrArg (vertexPower.lift (op ⦋a⦌)) (funext fun v => congrArg
      (fun t => (SSet.const (objectMark g j t) : Δ[0] ⟶
        (discreteSpace (levelPoint ((A.obj j).cells 1) 0)).obj (op ⦋b⦌))) (ho v))
  · refine (congrArg (· ≫ _) (eq_const_yonedaEquiv _)).symm.trans
      ((hoPullback.mk_path _ _ _ (repointedCell_comp_vertexLeg w)
        (repointedMarks_comp_markLeg w)).trans ?_)
    refine Eq.trans ?_ hp
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ihom Δ[1]).map W) ?_)
    exact (congrArg (· ≫ _) hw).trans (hoPullback.mk_path _ _ _ h₀ h₁)

end Vertices

end BraidedDualizability.FramedPart
end
