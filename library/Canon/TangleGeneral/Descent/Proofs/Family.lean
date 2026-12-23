import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Labels.Proofs.Invariance
import Canon.TangleGeneral.Local.Proofs.Basic
import Canon.TangleGeneral.Local.Proofs.PointedTensor
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Theories over the simplices of planes

Let `Z` be a diagram with a map `c` out of the empty tangles.  Over a singular simplex of planes
`s`, a theory is a family, parametrised by the simplex, of maps from the tangles labelled by the
paths of planes that end on `s` to `Z` which restrict to `c` on the empty tangles.  These theories
form a simplicial set over the singular simplices of planes: the values of theories with labels in
a space over the planes are sections of its pullback.

## Main definitions

* `TangleGeneral.Descent.simplexLabels s`: tangles labelled over a simplex, times the simplex.
* `TangleGeneral.Descent.act`: the map of a simplicial operator.
* `TangleGeneral.Descent.space c`, `proj c`: the theories over the simplices and their projection.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherTangle TangleGeneral.Labels TangleGeneral.Local

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Descent

variable (r e n : ℕ)

/-- The space of normal planes. -/
abbrev Planes : Type :=
  RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))

/-- The singular simplices of planes. -/
abbrev planeSimplices : SSet.{0} :=
  TopCat.toSSet.obj (TopCat.of (Planes r e n))

variable {r e n}

/-- The planes along a simplex. -/
abbrev planesAlong {L : SimplexCategoryᵒᵖ} (s : (planeSimplices r e n).obj L) :
    C(stdSimplex ℝ (Fin (L.unop.len + 1)), Planes r e n) :=
  (TopCat.of (Planes r e n)).toSSetObjEquiv L s

/-- The affine map of a simplicial operator. -/
abbrev affineMap {m m' : SimplexCategory} (φ : m' ⟶ m) :
    C(stdSimplex ℝ (Fin (m'.len + 1)), stdSimplex ℝ (Fin (m.len + 1))) :=
  ⟨stdSimplex.map φ.toOrderHom, stdSimplex.continuous_map _⟩

/-- The planes along the image of a simplex are those along its affine map. -/
theorem planesAlong_of_map {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    {s : (planeSimplices r e n).obj L} {s' : (planeSimplices r e n).obj L'}
    (h : (planeSimplices r e n).map θ s = s') (x : stdSimplex ℝ (Fin (L'.unop.len + 1))) :
    planesAlong s (affineMap θ.unop x) = planesAlong s' x := by
  subst h
  rfl

/-- The tangles labelled by paths ending on a simplex of planes, times that simplex. -/
abbrev simplexLabels {L : SimplexCategoryᵒᵖ} (s : (planeSimplices r e n).obj L) :
    Diagram (e + n) :=
  Labelled (pathStart (planesAlong s)) ⋙ tensorRight (SSet.stdSimplex.obj L.unop)

/-- The map of a simplicial operator: labels move by the affine map. -/
def act {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') {s : (planeSimplices r e n).obj L}
    {s' : (planeSimplices r e n).obj L'} (h : (planeSimplices r e n).map θ s = s') :
    simplexLabels s' ⟶ simplexLabels s :=
  Functor.whiskerRight (Labelled.map
      (pathMap (affineMap θ.unop) (planesAlong_of_map θ h)) fun _ ↦ rfl) _ ≫
    Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map θ.unop))

/-- The identity operator acts as the identity. -/
theorem act_id {L : SimplexCategoryᵒᵖ} (s : (planeSimplices r e n).obj L)
    (h : (planeSimplices r e n).map (𝟙 L) s = s) : act (𝟙 L) h = 𝟙 (simplexLabels s) := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ ?_)
  refine Prod.ext ?_ ?_
  · exact LabelledSimplex.ext_label (σ := (((act (𝟙 L) h).app K).app l p).1) (τ := p.1) rfl
      fun q _ _ ↦ Subtype.ext (Prod.ext (stdSimplex.map_id_apply _) rfl)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id L.unop) l) p.2

/-- Composite operators act by composites. -/
@[reassoc]
theorem act_comp {L L' L'' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (η : L' ⟶ L'')
    {s : (planeSimplices r e n).obj L} {s' : (planeSimplices r e n).obj L'}
    {s'' : (planeSimplices r e n).obj L''} (h : (planeSimplices r e n).map θ s = s')
    (h' : (planeSimplices r e n).map η s' = s'')
    (h'' : (planeSimplices r e n).map (θ ≫ η) s = s'') :
    act η h' ≫ act θ h = act (θ ≫ η) h'' := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ ?_)
  refine Prod.ext ?_ ?_
  · exact LabelledSimplex.ext_label (σ := (((act η h' ≫ act θ h).app K).app l p).1)
      (τ := (((act (θ ≫ η) h'').app K).app l p).1) rfl
      fun q _ _ ↦ Subtype.ext (Prod.ext (stdSimplex.map_comp_apply _ _ _) rfl)
  · exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.stdSimplex.map_comp η.unop θ.unop) l) p.2).symm

variable (r e n) in
/-- The empty tangles times a simplex, in the tangles labelled over a simplex of planes. -/
abbrev emptyAlong {L : SimplexCategoryᵒᵖ} (s : (planeSimplices r e n).obj L) :
    HigherBord.IntN (e + n) ⋙ tensorRight (SSet.stdSimplex.obj L.unop) ⟶ simplexLabels s :=
  Functor.whiskerRight (emptyLabelled (pathStart (planesAlong s))) _

/-- Operators keep empty tangles. -/
theorem emptyAlong_act {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L')
    {s : (planeSimplices r e n).obj L} {s' : (planeSimplices r e n).obj L'}
    (h : (planeSimplices r e n).map θ s = s') :
    emptyAlong r e n s' ≫ act θ h =
      Functor.whiskerLeft _ ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map θ.unop)) ≫
        emptyAlong r e n s := by
  refine NatTrans.ext (funext fun K ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ ?_)
  refine Prod.ext ?_ rfl
  exact LabelledSimplex.ext_label (σ := (((emptyAlong r e n s' ≫ act θ h).app K).app l p).1)
    (τ := (((Functor.whiskerLeft (HigherBord.IntN (e + n))
      ((tensoringRight SSet.{0}).map (SSet.stdSimplex.map θ.unop)) ≫
        emptyAlong r e n s).app K).app l p).1) rfl fun _ hq _ ↦ hq.elim

variable {Z : Diagram (e + n)} (c : HigherBord.IntN (e + n) ⟶ Z)

/-- A theory over a simplex of planes: the simplex and a family of maps out of the tangles
labelled over it which restrict to `c` on the empty tangles. -/
structure Simplex (L : SimplexCategoryᵒᵖ) where
  /-- The simplex of planes. -/
  base : (planeSimplices r e n).obj L
  /-- The family of maps. -/
  map : simplexLabels base ⟶ Z
  map_base : emptyAlong r e n base ≫ map = tensorFst _ _ ≫ c

variable {c}

/-- Theories over the same simplex with the same map are equal. -/
theorem Simplex.ext' {L : SimplexCategoryᵒᵖ} {x y : Simplex (r := r) c L} (h : x.base = y.base)
    (hmap : ∀ e' : (planeSimplices r e n).map (𝟙 L) y.base = x.base, act (𝟙 L) e' ≫ y.map = x.map) :
    x = y := by
  obtain ⟨s, f, hf⟩ := x
  obtain ⟨s', g, hg⟩ := y
  obtain rfl : s = s' := h
  obtain rfl : g = f := by
    have := hmap (show (planeSimplices r e n).map (𝟙 L) s = s by simp)
    rwa [act_id, Category.id_comp] at this
  rfl

/-- The image of a theory under a simplicial operator. -/
def Simplex.pull {L L' : SimplexCategoryᵒᵖ} (θ : L ⟶ L') (x : Simplex (r := r) c L) :
    Simplex (r := r) c L' where
  base := (planeSimplices r e n).map θ x.base
  map := act θ rfl ≫ x.map
  map_base := by
    rw [← Category.assoc, emptyAlong_act, Category.assoc, x.map_base, ← Category.assoc]
    rfl

variable (r c)

/-- **The theories over the simplices of planes.** -/
def space : SSet.{0} where
  obj L := Simplex (r := r) c L
  map θ := ↾Simplex.pull θ
  map_id L := by
    ext x
    exact Simplex.ext' (show (planeSimplices r e n).map (𝟙 L) x.base = x.base by simp) fun _ ↦ rfl
  map_comp θ η := by
    ext x
    refine Simplex.ext' (show (planeSimplices r e n).map (θ ≫ η) x.base =
      (planeSimplices r e n).map η ((planeSimplices r e n).map θ x.base) by simp) fun e' ↦ ?_
    exact (congrArg (act (𝟙 _) e' ≫ ·) (act_comp_assoc θ η rfl rfl
      (by simp) x.map)).trans
        ((act_comp_assoc (θ ≫ η) (𝟙 _) (s := x.base)
          (s' := (planeSimplices r e n).map η ((planeSimplices r e n).map θ x.base))
          (s'' := (planeSimplices r e n).map (θ ≫ η) x.base) (by simp) e' (by simp) x.map).trans
          (by simp only [Category.comp_id]; rfl))

/-- The simplex of planes of a theory. -/
def proj : space r c ⟶ planeSimplices r e n where
  app _ := ↾fun x ↦ x.base
  naturality _ _ _ := rfl

end TangleGeneral.Descent
