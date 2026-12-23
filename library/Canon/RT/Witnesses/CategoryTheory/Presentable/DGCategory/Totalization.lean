import Canon.CategoryTheory.Presentable.DGCategory.Totalization
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Types.Basic

universe w v u

open CategoryTheory
open scoped CategoryTheory.Bicategory

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.Totalization

/-- The constant diagram of categories at `Type` over the semi-simplex category. -/
abbrev constType : LocallyDiscrete SemiSimplexCategory ⥤ᵖ Cat.{0, 1} :=
  ((Functor.const SemiSimplexCategory).obj (Cat.of Type)).toPseudofunctor'

/-- The semi-cosimplicial set of vertices `[n] ↦ Fin (n + 1)`, `φ(a) = a` on vertices, as a lax
section of the constant diagram at `Type` (a strict simplicial system over a point, BBD §3.2.5). -/
def vertexSection : Pseudofunctor.LaxSection constType where
  obj n := Fin (n.len + 1)
  map {n m} f := TypeCat.ofHom fun i : Fin (n.len + 1) =>
    (SemiSimplexCategory.homEquiv f i : Fin (m.len + 1))
  map_id _ := rfl
  map_comp _ _ := by
    simp only [SemiSimplexCategory.homEquiv_comp]
    rfl

/-- The semi-cosimplicial set of ordered pairs of vertices `[n] ↦ Fin (n + 1)²`. -/
def pairSection : Pseudofunctor.LaxSection constType where
  obj n := Fin (n.len + 1) × Fin (n.len + 1)
  map {n m} f := TypeCat.ofHom fun p : Fin (n.len + 1) × Fin (n.len + 1) =>
    ((SemiSimplexCategory.homEquiv f p.1, SemiSimplexCategory.homEquiv f p.2) :
      Fin (m.len + 1) × Fin (m.len + 1))
  map_id _ := rfl
  map_comp _ _ := by
    simp only [SemiSimplexCategory.homEquiv_comp]
    rfl

/-- The diagonal `i ↦ (i, i)` from vertices to pairs of vertices: a morphism of lax sections. -/
def diagonalHom : Pseudofunctor.LaxSection.Hom vertexSection pairSection where
  app _ := TypeCat.ofHom fun i => (i, i)
  naturality _ := rfl

/-- The comparison system of a family of categories identified with one category `C`. -/
def ofEquivalences {ι : Type w} (D : ι → Type u) [∀ U, Category.{v} (D U)] (C : Type u)
    [Category.{v} C] (e : ∀ U, D U ≌ C) : ComparisonSystem D where
  functor U U' := (e U).functor ⋙ (e U').inverse
  idIso U := (e U).unitIso.symm
  compIso U U' U'' :=
    Functor.isoWhiskerLeft (e U).functor
      (Functor.isoWhiskerRight (e U').counitIso.symm (e U'').inverse)
  id_comp U U' x := by
    simp only [Functor.comp_obj, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.comp_map, ← Functor.map_comp]
    simp
  comp_id U U' x := by simp
  assoc U U' U'' U''' x := by
    simp only [Functor.comp_obj, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
      Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Iso.symm_hom, Functor.comp_map,
      ← Functor.map_comp]
    congr 1
    exact (e U'').counitInv.naturality ((e U').counitInv.app ((e U).functor.obj x))

/-- Descent data for the trivial cover by the copies `A` of a point is a single set. -/
def codiscreteEquiv (A : Type) (a₀ : A) : (Codiscrete A ⥤ Type) ≌ Type :=
  _root_.CategoryTheory.Equivalence.mk ((evaluation _ _).obj ⟨a₀⟩) (Functor.const _)
    (NatIso.ofComponents
      (fun F => NatIso.ofComponents (fun i => F.mapIso (Codiscrete.iso i ⟨a₀⟩))
        (fun {i j} f => by
          change F.map f ≫ F.map _ = F.map _ ≫ 𝟙 _
          rw [Category.comp_id, ← F.map_comp]
          rfl))
      (fun {F G} α => NatTrans.ext (funext fun i => (α.naturality _).symm)))
    (NatIso.ofComponents (fun _ => Iso.refl _))

/-- BBD 7.5.5 over a point: the categories of descent data `Codiscrete (Fin (n + 1)) ⥤ Type` of
the trivial covers of a point by `n + 1` copies, identified with each other by
`Φ_{nm} = const ∘ ev_0`. -/
def descentComparison : ComparisonSystem (fun n : ℕ => Codiscrete (Fin (n + 1)) ⥤ Type) :=
  ofEquivalences _ Type fun n => codiscreteEquiv (Fin (n + 1)) 0

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.Totalization
