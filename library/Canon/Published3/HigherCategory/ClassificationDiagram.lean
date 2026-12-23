import Canon.AlgebraicTopology.Quasicategory.Colimit
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Classification diagrams

The classification diagram is a simplicial space made from a category, or a simplicial set, in which
some of the arrows count as weak equivalences. For a quasicategory with its equivalences it is the
complete Segal space that presents the same infinity-category.

## Main definitions

* `Published3.classificationDiagram W`: the classification diagram of a simplicial set whose weak
  equivalences are the edges of the simplicial subset `W`.
* `Published3.classificationDiagramMap φ h`: the map of classification diagrams given by a map of
  simplicial sets that preserves the weak equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace Published3

variable {S S' S'' : SSet.{u}}

/-- In the simplicial set of maps from `A` to `S`, the simplices whose value at each vertex of `A`
lies in the simplicial subset `W` of `S`. -/
def mapsWithVerticesIn (A : SSet.{u}) (W : S.Subcomplex) : ((ihom A).obj S).Subcomplex :=
  ⨅ a : A _⦋0⦌, W.preimage (evalAt S a)

private theorem pre_map_evalAt {A B : SSet.{u}} (f : B ⟶ A) (φ : S ⟶ S') (b : B _⦋0⦌) :
    ((MonoidalClosed.pre f).app S ≫ (ihom B).map φ) ≫ evalAt S' b =
      evalAt S (f.app _ b) ≫ φ := by
  have h : (ihom B).map φ ≫ evalAt S' b = evalAt S b ≫ φ := by
    rw [evalAt, evalAt, Category.assoc, ← ihom.ev_naturality, ← Category.assoc, ← Category.assoc]
    congr 1
  have h' : (MonoidalClosed.pre f).app S ≫ evalAt S b = evalAt S (f.app _ b) := by
    rw [evalAt, evalAt, ← const_comp, ← lift_whiskerRight_assoc,
      ← MonoidalClosed.id_tensor_pre_app_comp_ev, ← Category.assoc, ← Category.assoc]
    congr 1
  rw [Category.assoc, h, ← Category.assoc, h']

private theorem range_comp_le {A B : SSet.{u}} (f : B ⟶ A) {W : S.Subcomplex} {W' : S'.Subcomplex}
    (φ : S ⟶ S') (h : W ≤ W'.preimage φ) :
    Subcomplex.range ((mapsWithVerticesIn A W).ι ≫ (MonoidalClosed.pre f).app S ≫ (ihom B).map φ) ≤
      mapsWithVerticesIn B W' := by
  refine le_iInf fun b => ?_
  rintro m _ ⟨s, rfl⟩
  have e := congrArg (fun g : (ihom A).obj S ⟶ S' => g.app m s.1) (pre_map_evalAt f φ b)
  exact (congrArg (· ∈ W'.obj m) e).mpr (h m (iInf_le (fun a => W.preimage (evalAt S a)) _ m s.2))

/-- Composition of maps from `A` to `S` with a map `f` from `B` to `A` and with a map `φ` from `S`
to `S'` that takes `W` into `W'`. -/
def mapsWithVerticesIn.comp {A B : SSet.{u}} (f : B ⟶ A) {W : S.Subcomplex} {W' : S'.Subcomplex}
    (φ : S ⟶ S') (h : W ≤ W'.preimage φ) :
    (mapsWithVerticesIn A W : SSet.{u}) ⟶ (mapsWithVerticesIn B W' : SSet.{u}) :=
  Subcomplex.lift ((mapsWithVerticesIn A W).ι ≫ (MonoidalClosed.pre f).app S ≫ (ihom B).map φ)
    (range_comp_le f φ h)

theorem mapsWithVerticesIn.comp_id {A : SSet.{u}} {k : A ⟶ A} (hk : k = 𝟙 A) (W : S.Subcomplex) :
    comp k (𝟙 S) (le_refl W) = 𝟙 _ := by
  subst hk
  rw [← cancel_mono (Subcomplex.ι _)]
  change (mapsWithVerticesIn A W).ι ≫ (MonoidalClosed.pre (𝟙 A)).app S ≫ (ihom A).map (𝟙 S) = _
  simp

theorem mapsWithVerticesIn.comp_comp {A B C : SSet.{u}} {f : B ⟶ A} {g : C ⟶ B} {k : C ⟶ A}
    (hk : k = g ≫ f) {W : S.Subcomplex} {W' : S'.Subcomplex} {W'' : S''.Subcomplex} {φ : S ⟶ S'}
    (h : W ≤ W'.preimage φ) {ψ : S' ⟶ S''} (h' : W' ≤ W''.preimage ψ) {χ : S ⟶ S''}
    (hχ : φ ≫ ψ = χ) (h'' : W ≤ W''.preimage χ) :
    comp f φ h ≫ comp g ψ h' = comp k χ h'' := by
  subst hk hχ
  rw [← cancel_mono (Subcomplex.ι _), Category.assoc]
  change ((mapsWithVerticesIn A W).ι ≫ (MonoidalClosed.pre f).app S ≫ (ihom B).map φ) ≫
    (MonoidalClosed.pre g).app S' ≫ (ihom C).map ψ = (mapsWithVerticesIn A W).ι ≫
      (MonoidalClosed.pre (g ≫ f)).app S ≫ (ihom C).map (φ ≫ ψ)
  simp

/-- The **classification diagram** of a simplicial set `S` with a simplicial subset `W`, whose edges
are the weak equivalences of `S`. It is the simplicial space whose space in degree `m` consists of
the simplices of the simplicial set of maps from the `m`-simplex to `S` whose value at each vertex
of the `m`-simplex lies in `W`. Its structure maps are given by composition with the maps between
simplices.

For the nerves of a category `C` and of a subcategory with the same objects this is Rezk's
diagram: its vertices in degree `m` are the functors from `[m]` to `C`, and its edges are the
natural transformations all of whose components are weak equivalences.

See more: rezk-model-homotopy-theory p.8
Convention: stated for simplicial sets, where the source takes nerves; `W` need not contain all vertices of `S`, and then only the simplices with vertices in `W` occur. -/
def classificationDiagram (W : S.Subcomplex) : SimplicialObject SSet.{u} where
  obj m := mapsWithVerticesIn (stdSimplex.obj m.unop) W
  map θ := mapsWithVerticesIn.comp (stdSimplex.map θ.unop) (𝟙 S) le_rfl
  map_id _ := mapsWithVerticesIn.comp_id (CategoryTheory.Functor.map_id _ _) W
  map_comp _ _ := (mapsWithVerticesIn.comp_comp (CategoryTheory.Functor.map_comp _ _ _) le_rfl
    le_rfl (Category.comp_id _) le_rfl).symm

/-- The map of classification diagrams given by a map `φ` of simplicial sets that takes the weak
equivalences `W` of its source to weak equivalences `W'` of its target: composition with `φ`.

See more: rezk-model-homotopy-theory p.8
Convention: stated for simplicial sets, where the source takes nerves. -/
def classificationDiagramMap {W : S.Subcomplex} {W' : S'.Subcomplex} (φ : S ⟶ S')
    (h : W ≤ W'.preimage φ) : classificationDiagram W ⟶ classificationDiagram W' where
  app m := mapsWithVerticesIn.comp (𝟙 (stdSimplex.obj m.unop)) φ h
  naturality _ _ _ :=
    (mapsWithVerticesIn.comp_comp (Category.id_comp _).symm le_rfl h (Category.id_comp _) h).trans
      (mapsWithVerticesIn.comp_comp (Category.comp_id _).symm h le_rfl (Category.comp_id _) h).symm

end Published3

end
