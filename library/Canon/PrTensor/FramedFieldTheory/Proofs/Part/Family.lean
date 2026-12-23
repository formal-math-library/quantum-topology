/-
Families of pointed simplices and their chains.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Product
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.MarkingLift
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PowerPoints

/-!
# Families of pointed simplices

A family of pointed simplices over a simplicial set `K` in a bisimplicial space with a base
object consists of a family of simplices, for each vertex a family of edges out of the base
object, and paths joining the vertices and the ends. It gives a pointed simplex of the pinned
power, hence a chain, functorially in the space, in `K` and in the simplex.

## Main definitions and results

* `BraidedDualizability.FFT.SimplexFamily`, `SimplexFamily.pointed`
* `BraidedDualizability.FFT.SimplexFamily.pointed_image`
* `BraidedDualizability.FFT.FamilyObj`, `FamilyObj.toChain`: the functor to chains.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FFT

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- Pointed simplices with equal components are equal. -/
theorem pointedSimplex_ext {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {n : ℕ} {P Q : PointedSimplex h n}
    (hs : P.simplex = Q.simplex) (hb : P.base = Q.base) (hp : ∀ i, P.point i = Q.point i) :
    P = Q := by
  cases P
  cases Q
  cases hs
  cases hb
  cases funext hp
  rfl

/-- Families with equal components give equal points. -/
theorem pinnedPowerPoint_congr {K : SSet.{u}} {a : ℕ} {z z' : K ⟶ (Y _⦋a⦌) _⦋0⦌}
    {q q' : Fin (a + 1) → (K ⟶ (Y _⦋0⦌) _⦋0⦌)}
    {γ γ' : Fin (a + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))} {h₀ h₁ h₀' h₁'}
    (ez : z = z') (eq : q = q') (eγ : γ = γ') :
    pinnedPowerPoint z q γ h₀ h₁ = pinnedPowerPoint z' q' γ' h₀' h₁' := by
  subst ez eq eγ
  rfl

/-- Pointed simplices parametrised by a simplicial set. -/
@[ext]
structure SimplexFamily (Y : SimplicialObject (SimplicialObject SSet.{u})) (e : levelPoint Y 0)
    (K : SSet.{u}) (n : ℕ) where
  /-- The simplices. -/
  simplex : K ⟶ (Y _⦋n⦌) _⦋0⦌
  /-- The edges to the vertices. -/
  edge : Fin (n + 1) → (K ⟶ (Y _⦋1⦌) _⦋0⦌)
  /-- The paths from the vertices to the ends of the edges. -/
  path : Fin (n + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))
  /-- The paths from the starts of the edges to the base object. -/
  start : Fin (n + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))
  path_zero : ∀ v, simplex ≫ vertexMap Y v = path v ≫ pathSpace.ev _ 0
  path_one : ∀ v, edge v ≫ vertexMap Y (1 : Fin 2) = path v ≫ pathSpace.ev _ 1
  start_zero : ∀ v, edge v ≫ vertexMap Y (0 : Fin 2) = start v ≫ pathSpace.ev _ 0
  start_one : ∀ v, SSet.const e = start v ≫ pathSpace.ev _ 1

namespace SimplexFamily

variable {e : levelPoint Y 0} {e' : levelPoint Y' 0} {K K' : SSet.{u}} {n m : ℕ}
  (A : SimplexFamily Y e K n)

/-- The objects of the vertices. -/
abbrev target (v : Fin (n + 1)) : K ⟶ (Y _⦋0⦌) _⦋0⦌ :=
  A.edge v ≫ vertexMap Y (1 : Fin 2)

/-- The ends of the edge of a vertex. -/
noncomputable abbrev pointMarks (v : Fin (n + 1)) : Fin 2 → (K ⟶ (Y _⦋0⦌) _⦋0⦌) :=
  ![SSet.const e, A.target v]

/-- The paths from the ends of the edge of a vertex. -/
noncomputable abbrev pointPaths (v : Fin (n + 1)) : Fin 2 → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌)) :=
  ![A.start v, A.target v ≫ pathSpace.const _]

theorem pointPaths_zero (v : Fin (n + 1)) : ∀ w : Fin 2,
    A.edge v ≫ vertexMap Y w = A.pointPaths v w ≫ pathSpace.ev _ 0 :=
  Fin.forall_fin_two.2 ⟨A.start_zero v,
    (Category.comp_id _).symm.trans ((congrArg (A.target v ≫ ·) (pathSpace.const_ev _ 0).symm).trans
      (Category.assoc _ _ _).symm)⟩

theorem pointPaths_one (v : Fin (n + 1)) : ∀ w : Fin 2,
    A.pointMarks v w = A.pointPaths v w ≫ pathSpace.ev _ 1 :=
  Fin.forall_fin_two.2 ⟨A.start_one v,
    (Category.comp_id _).symm.trans ((congrArg (A.target v ≫ ·) (pathSpace.const_ev _ 1).symm).trans
      (Category.assoc _ _ _).symm)⟩

variable (h : IsMarked (pinnedMark (powerSpace K Y)))

/-- The pointed simplex of a family in the pinned power. -/
noncomputable def pointed : PointedSimplex h n where
  simplex := pinnedPowerPoint A.simplex A.target A.path A.path_zero A.path_one
  base := familyPoint (SSet.const e : K ⟶ _)
  point v := pinnedPowerPoint (A.edge v) (A.pointMarks v) (A.pointPaths v) (A.pointPaths_zero v)
    (A.pointPaths_one v)
  point_start v := by
    refine Eq.trans (congrArg (fun t => markOf _ (levelMap t _))
      (show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)) ?_
    exact markOf_levelMap_pinnedPowerPoint _ _ _ _ _ _
  point_end v := by
    refine Eq.trans (congrArg (fun t => markOf _ (levelMap t _))
      (show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)) ?_
    exact (markOf_levelMap_pinnedPowerPoint (A.edge v) (A.pointMarks v) (A.pointPaths v) _ _
      (1 : Fin 2)).trans
      (markOf_levelMap_pinnedPowerPoint A.simplex A.target A.path A.path_zero A.path_one v).symm

/-- The map of powers along a map of spaces and a map of parameters. -/
abbrev spaceMap (φ : Y ⟶ Y') (κ : K' ⟶ K) : powerSpace K Y ⟶ powerSpace K' Y' :=
  powerRestrict κ Y ≫ powerMap K' φ

/-- Families correspond along a map of spaces, a map of parameters and a map of simplices. -/
structure IsImage (A' : SimplexFamily Y' e' K' m) (φ : Y ⟶ Y') (κ : K' ⟶ K)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) : Prop where
  base : mapPoint φ e = e'
  simplex : κ ≫ A.simplex ≫ (φ.app (op ⦋n⦌)).app (op ⦋0⦌) ≫ (Y'.map θ.op).app (op ⦋0⦌) =
    A'.simplex
  edge : ∀ v, κ ≫ A.edge (θ.toOrderHom v) ≫ (φ.app (op ⦋1⦌)).app (op ⦋0⦌) = A'.edge v
  path : ∀ v, κ ≫ A.path (θ.toOrderHom v) ≫
    (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) = A'.path v
  start : ∀ v, κ ≫ A.start (θ.toOrderHom v) ≫
    (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) = A'.start v

/-- The vertices of a level are natural. -/
theorem vertexMap_naturality (φ : Y ⟶ Y') {k : ℕ} (v : Fin (k + 1)) :
    (φ.app (op ⦋k⦌)).app (op ⦋0⦌) ≫ vertexMap Y' v =
      vertexMap Y v ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) :=
  (congrArg (fun t => NatTrans.app t (op ⦋0⦌))
    (φ.naturality (SimplexCategory.const ⦋0⦌ ⦋k⦌ v).op)).symm

variable {A} {A' : SimplexFamily Y' e' K' m} {φ : Y ⟶ Y'} {κ : K' ⟶ K} {θ : ⦋m⦌ ⟶ ⦋n⦌}

/-- The objects of the vertices correspond. -/
theorem IsImage.target_eq (H : IsImage A A' φ κ θ) (v : Fin (m + 1)) :
    (κ ≫ A.target (θ.toOrderHom v)) ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) = A'.target v := by
  rw [target, target, ← H.edge v, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    vertexMap_naturality]

/-- The point of a family along a map of spaces and a map of parameters. -/
theorem mapPoint_spaceMap_pinnedPowerPoint (φ : Y ⟶ Y') (κ : K' ⟶ K) {k : ℕ}
    {z : K ⟶ (Y _⦋k⦌) _⦋0⦌} {q : Fin (k + 1) → (K ⟶ (Y _⦋0⦌) _⦋0⦌)}
    {γ : Fin (k + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))}
    {h₀ : ∀ v, z ≫ vertexMap Y v = γ v ≫ pathSpace.ev _ 0}
    {h₁ : ∀ v, q v = γ v ≫ pathSpace.ev _ 1}
    (h₀' : ∀ v, ((κ ≫ z) ≫ (φ.app (op ⦋k⦌)).app (op ⦋0⦌)) ≫ vertexMap Y' v =
      ((κ ≫ γ v) ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) ≫ pathSpace.ev _ 0)
    (h₁' : ∀ v, (κ ≫ q v) ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) =
      ((κ ≫ γ v) ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) ≫ pathSpace.ev _ 1) :
    mapPoint (pinnedMap (spaceMap φ κ)) (pinnedPowerPoint z q γ h₀ h₁) =
      pinnedPowerPoint ((κ ≫ z) ≫ (φ.app (op ⦋k⦌)).app (op ⦋0⦌))
        (fun v ↦ (κ ≫ q v) ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌))
        (fun v ↦ (κ ≫ γ v) ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) h₀' h₁' := by
  have e : mapPoint (pinnedMap (spaceMap φ κ)) (pinnedPowerPoint z q γ h₀ h₁) =
      mapPoint (pinnedMap (powerMap K' φ))
        (mapPoint (pinnedMap (powerRestrict κ Y)) (pinnedPowerPoint z q γ h₀ h₁)) :=
    congrArg (fun t => mapPoint t (pinnedPowerPoint z q γ h₀ h₁))
      (Bridge.pinnedMap_comp (powerRestrict κ Y) (powerMap K' φ)).symm
  rw [e, mapPoint_powerRestrict_pinnedPowerPoint z q γ h₀ h₁ κ rfl (fun _ => rfl) (fun _ => rfl)
    (fun v => by rw [Category.assoc, h₀, Category.assoc])
    (fun v => by rw [h₁, Category.assoc])]
  exact mapPoint_powerMap_pinnedPowerPoint _ _ _ _ _ φ rfl (fun _ => rfl) (fun _ => rfl) _ _

variable {h} {hr : ∀ a, IsSegalSpace ((powerSpace K Y).obj a)}
  {hc : ∀ b, IsSegalSpace (powerSpace K Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace ((powerSpace K' Y').obj a)}
  {hc' : ∀ b, IsSegalSpace (powerSpace K' Y' ⋙ (evaluation _ _).obj b)}

/-- The pointed simplex of the image of a family is the image of its pointed simplex. -/
theorem pointed_image (H : IsImage A A' φ κ θ) :
    (A.pointed (isMarked_pinned hr hc)).image (pinnedMarkMap (spaceMap φ κ) hr hc hr' hc')
        θ.toOrderHom = A'.pointed (isMarked_pinned hr' hc') := by
  have hbase : mapPoint (spaceMap φ κ) (familyPoint (SSet.const e : K ⟶ _)) =
      familyPoint (SSet.const e' : K' ⟶ _) := by
    refine Eq.trans (congrArg (((ihom K').map _).app (op ⦋0⦌)) (familyPoint_pre κ _)) ?_
    refine (familyPoint_comp _ _).trans (congrArg familyPoint ?_)
    rw [SSet.comp_const, SSet.const_comp, ← H.base]
  have e₀ : ∀ {k : ℕ} (z : K ⟶ (Y _⦋k⦌) _⦋0⦌) (γ : Fin (k + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))),
      (∀ v, z ≫ vertexMap Y v = γ v ≫ pathSpace.ev _ 0) → ∀ v,
      ((κ ≫ z) ≫ (φ.app (op ⦋k⦌)).app (op ⦋0⦌)) ≫ vertexMap Y' v =
        ((κ ≫ γ v) ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) ≫
          pathSpace.ev _ 0 := fun z γ hh v => by
    simp only [Category.assoc, vertexMap_naturality, pathSpace.map_ev]
    rw [reassoc_of% hh v]
  have e₁ : ∀ {k : ℕ} (q : Fin (k + 1) → (K ⟶ (Y _⦋0⦌) _⦋0⦌))
      (γ : Fin (k + 1) → (K ⟶ pathSpace ((Y _⦋0⦌) _⦋0⦌))),
      (∀ v, q v = γ v ≫ pathSpace.ev _ 1) → ∀ v,
      (κ ≫ q v) ≫ (φ.app (op ⦋0⦌)).app (op ⦋0⦌) =
        ((κ ≫ γ v) ≫ (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌))) ≫
          pathSpace.ev _ 1 := fun q γ hh v => by
    simp only [Category.assoc, pathSpace.map_ev]
    rw [hh v, Category.assoc]
  refine pointedSimplex_ext ?_ hbase fun v => ?_
  · refine (congrArg (levelMap (SimplexCategory.mkHom θ.toOrderHom))
      (mapPoint_spaceMap_pinnedPowerPoint φ κ (h₀ := A.path_zero) (h₁ := A.path_one)
        (e₀ A.simplex A.path A.path_zero)
        (e₁ A.target A.path A.path_one))).trans ?_
    exact levelMap_pinnedPowerPoint _ _ _ _ _ θ
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans H.simplex))
      H.target_eq (fun v => (Category.assoc _ _ _).trans (H.path v)) A'.path_zero A'.path_one
  · refine (mapPoint_spaceMap_pinnedPowerPoint φ κ
      (h₀ := A.pointPaths_zero (θ.toOrderHom v)) (h₁ := A.pointPaths_one (θ.toOrderHom v))
      (e₀ (A.edge (θ.toOrderHom v)) _ (A.pointPaths_zero (θ.toOrderHom v)))
      (e₁ _ _ (A.pointPaths_one (θ.toOrderHom v)))).trans ?_
    have hm : ∀ w : Fin 2, (κ ≫ A.pointMarks (θ.toOrderHom v) w) ≫
        (φ.app (op ⦋0⦌)).app (op ⦋0⦌) = A'.pointMarks v w :=
      Fin.forall_fin_two.2 ⟨by
        show (κ ≫ SSet.const e) ≫ _ = SSet.const e'
        rw [SSet.comp_const, SSet.const_comp, ← H.base], H.target_eq v⟩
    have hp : ∀ w : Fin 2, (κ ≫ A.pointPaths (θ.toOrderHom v) w) ≫
        (ihom Δ[1]).map ((φ.app (op ⦋0⦌)).app (op ⦋0⦌)) = A'.pointPaths v w :=
      Fin.forall_fin_two.2 ⟨(Category.assoc _ _ _).trans (H.start v), by
        show (κ ≫ A.target (θ.toOrderHom v) ≫ pathSpace.const _) ≫ _ =
          A'.target v ≫ pathSpace.const _
        rw [← H.target_eq v]
        simp only [Category.assoc, pathSpace.const_map]⟩
    exact pinnedPowerPoint_congr (h₀' := A'.pointPaths_zero v) (h₁' := A'.pointPaths_one v)
       ((Category.assoc _ _ _).trans (H.edge v)) (funext hm) (funext hp)

end SimplexFamily

/-- A family of pointed simplices in some space, over some parameter. -/
structure FamilyObj where
  /-- The space. -/
  space : SimplicialObject (SimplicialObject SSet.{u})
  /-- The base object. -/
  base : levelPoint space 0
  /-- The parameter. -/
  param : SSet.{u}
  row : ∀ a, IsSegalSpace ((powerSpace param space).obj a)
  column : ∀ b, IsSegalSpace (powerSpace param space ⋙ (evaluation _ _).obj b)
  /-- The length of the simplices. -/
  length : ℕ
  /-- The family. -/
  family : SimplexFamily space base param length

namespace FamilyObj

/-- A map of families: a map of spaces, of parameters and of simplices under which they
correspond. -/
@[ext]
structure Hom (P Q : FamilyObj.{u}) where
  /-- The map of spaces. -/
  space : P.space ⟶ Q.space
  /-- The map of parameters. -/
  param : Q.param ⟶ P.param
  /-- The map of simplices. -/
  index : ⦋Q.length⦌ ⟶ ⦋P.length⦌
  isImage : P.family.IsImage Q.family space param index

/-- Correspondences compose. -/
theorem isImage_comp {P Q R : FamilyObj.{u}} (f : P.Hom Q) (g : Q.Hom R) :
    P.family.IsImage R.family (f.space ≫ g.space) (g.param ≫ f.param) (g.index ≫ f.index) where
  base := (congrArg (mapPoint g.space) f.isImage.base).trans g.isImage.base
  simplex := by
    rw [← g.isImage.simplex, ← f.isImage.simplex]
    simp only [Category.assoc, NatTrans.comp_app, op_comp, Functor.map_comp]
    refine congrArg (fun t => g.param ≫ f.param ≫ P.family.simplex ≫
      (f.space.app (op ⦋P.length⦌)).app (op ⦋0⦌) ≫ t) ?_
    exact (congrArg (fun t => NatTrans.app t (op ⦋0⦌) ≫ (R.space.map g.index.op).app (op ⦋0⦌))
      (g.space.naturality f.index.op)).symm
  edge v := by
    rw [← g.isImage.edge, ← f.isImage.edge]
    simp only [Category.assoc, NatTrans.comp_app]
    rfl
  path v := by
    rw [← g.isImage.path, ← f.isImage.path]
    simp only [Category.assoc, NatTrans.comp_app, Functor.map_comp]
    rfl
  start v := by
    rw [← g.isImage.start, ← f.isImage.start]
    simp only [Category.assoc, NatTrans.comp_app, Functor.map_comp]
    rfl

/-- A family corresponds to itself. -/
theorem isImage_id (P : FamilyObj.{u}) : P.family.IsImage P.family (𝟙 _) (𝟙 _) (𝟙 _) where
  base := rfl
  simplex := by simp
  edge v := by
    simp only [NatTrans.id_app, Category.id_comp, Category.comp_id]
    rfl
  path v := by
    simp only [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl
  start v := by
    simp only [NatTrans.id_app, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    rfl

instance : Category.{u} FamilyObj.{u} where
  Hom := Hom
  id P := ⟨𝟙 _, 𝟙 _, 𝟙 _, isImage_id P⟩
  comp f g := ⟨f.space ≫ g.space, g.param ≫ f.param, g.index ≫ f.index, isImage_comp f g⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm

/-- The chain of a family. -/
noncomputable def toChainObj (P : FamilyObj.{u}) : PointedChain.{u} where
  space := _
  Mark := _
  mark := _
  isMarked := isMarked_pinned P.row P.column
  length := P.length
  data := (P.family.pointed (isMarked_pinned P.row P.column)).chain

/-- Maps of marked spaces with equal components are equal. -/
theorem markMap_ext {W W' : SimplicialObject (SimplicialObject SSet.{u})} {S S' : Type u}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {σ' : W' _⦋0⦌ ⟶ discreteSpace S'} {h : IsMarked σ}
    {h' : IsMarked σ'} {F G : MarkMap h h'} (e : F.space = G.space) (e' : F.marks = G.marks) :
    F = G := by
  cases F
  cases G
  cases e
  cases e'
  rfl

/-- The map of powers of an identity. -/
theorem spaceMap_id (Y : SimplicialObject (SimplicialObject SSet.{u})) (K : SSet.{u}) :
    SimplexFamily.spaceMap (𝟙 Y) (𝟙 K) = 𝟙 (powerSpace K Y) := by
  simp [SimplexFamily.spaceMap, powerRestrict, powerMap, MonoidalClosed.pre_id]

/-- Maps of powers compose. -/
theorem spaceMap_comp {Y Y' Y'' : SimplicialObject (SimplicialObject SSet.{u})}
    {K K' K'' : SSet.{u}} (φ : Y ⟶ Y') (φ' : Y' ⟶ Y'') (κ : K' ⟶ K) (κ' : K'' ⟶ K') :
    SimplexFamily.spaceMap (φ ≫ φ') (κ' ≫ κ) =
      SimplexFamily.spaceMap φ κ ≫ SimplexFamily.spaceMap φ' κ' := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  simp only [SimplexFamily.spaceMap, powerRestrict, powerMap, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, MonoidalClosed.pre_map]
  change ((MonoidalClosed.pre κ).app _ ≫ (MonoidalClosed.pre κ').app _) ≫
      (ihom K'').map ((φ.app a).app b ≫ (φ'.app a).app b) =
    ((MonoidalClosed.pre κ).app _ ≫ (ihom K').map ((φ.app a).app b)) ≫
      (MonoidalClosed.pre κ').app _ ≫ (ihom K'').map ((φ'.app a).app b)
  rw [Functor.map_comp]
  simp only [Category.assoc]
  exact congrArg ((MonoidalClosed.pre κ).app _ ≫ ·)
    ((MonoidalClosed.pre κ').naturality_assoc ((φ.app a).app b) _).symm

/-- The chains of families, as a functor. -/
noncomputable def toChain : FamilyObj.{u} ⥤ PointedChain.{u} where
  obj := toChainObj
  map {P Q} f :=
    { map := pinnedMarkMap (SimplexFamily.spaceMap f.space f.param) P.row P.column Q.row Q.column
      index := f.index.toOrderHom
      image_eq := (PointedSimplex.chain_image _ _ _).trans
        (congrArg PointedSimplex.chain (SimplexFamily.pointed_image f.isImage)) }
  map_id P := by
    refine PointedChain.Hom.ext (markMap_ext ?_ ?_) rfl
    · exact (congrArg pinnedMap (spaceMap_id _ _)).trans (Bridge.pinnedMap_id _)
    · funext x
      change mapPoint (SimplexFamily.spaceMap (𝟙 P.space) (𝟙 P.param)) x = x
      rw [spaceMap_id]
      rfl
  map_comp {P Q R} f g := by
    refine PointedChain.Hom.ext (markMap_ext ?_ ?_) rfl
    · exact (congrArg pinnedMap (spaceMap_comp _ _ _ _)).trans (Bridge.pinnedMap_comp _ _).symm
    · funext x
      change mapPoint (SimplexFamily.spaceMap (f.space ≫ g.space) (g.param ≫ f.param)) x =
        mapPoint (SimplexFamily.spaceMap g.space g.param)
          (mapPoint (SimplexFamily.spaceMap f.space f.param) x)
      rw [spaceMap_comp]
      rfl

end FamilyObj

end BraidedDualizability.FFT
