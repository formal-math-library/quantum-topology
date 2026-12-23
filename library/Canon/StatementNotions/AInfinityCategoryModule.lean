/-
Right and left modules over disk-like A∞ categories of dimension one.
-/
import Canon.StatementNotions.AInfinityCategory

/-!
# Modules over disk-like A∞ `1`-categories

A marked interval is an oriented interval with one marked end.  A right module over a disk-like A∞
`1`-category has complexes for the intervals with a marked first end and a labelled second end, a
left module for those with a labelled first end and a marked second end.  The category acts by
gluing plain intervals at the labelled end, and chains on the families of embeddings of the unit
interval that fix the marked end act as for the category.

## Main definitions

* `PLBlob.AInfinityCategory.RightModule A M`: the right module structures on the complexes `M x J`.
* `PLBlob.AInfinityCategory.LeftModule A N`: the left module structures on the complexes `N x J`.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.AInfinityCategory

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- A **right module** over a disk-like A∞ `1`-category, with the complexes `M x J` for the
intervals `J` with marked first end and second end `x`.  The category acts by gluing on intervals
at the second end; chains on the families of embeddings of the unit interval that fix `0` act
associatively up to coherent homotopy, a single embedding with image `[0, b]` by moving to `[0, b]`
and gluing on the product morphism on `[b, 1]`, and compatibly with gluing up to homotopy.

See more: morrison-walker-blob-complex p.77 ; morrison-walker-blob-complex p.79 ; morrison-walker-blob-complex p.80
Convention: oriented balls; a collar of a marked interval lies at its unmarked end; families act on the unit interval and thus, through homeomorphisms, on every interval. -/
structure RightModule (A : AInfinityCategory hom)
    (M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ) where
  /-- The action of the category. -/
  act (x y : Obj) : GluingMap (M x) (hom x y) (M y)
  act_natural (x y : Obj) : GluingMap.IsNatural (act x y)
  act_assoc (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    act x y hab hbc ▷ _ ≫ act y z (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ A.comp x y z hbc hcd ≫ act x z hab (hbc.trans hcd)
  /-- The action of the families of embeddings. -/
  families (x : Obj) : (embeddingChains K {0}).X ⊗ (M x).obj .unit ⟶ (M x).obj .unit
  families_coherent (x : Obj) : IsCoherentAction (families x)
  families_vertex (x : Obj) (φ : (embeddings {0}) _⦋0⦌) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
    (f : OneBall.unit ⟶ .mk hb)
    (hf : ∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) :
    vertexChain K φ ▷ _ ≫ families x =
      (λ_ _).hom ≫ (M x).map f ≫ GluingMap.padAbove (act x x) (A.product x) hb hb'
  families_below (x y : Obj) {t : ℝ} (h : 0 < t) (h' : t < 1) (f : OneBall.unit ⟶ .mk h) :
    ActsOnPart f (families x) (families y) ((M x).map f ▷ _ ≫ act x y h h')
  families_above (x y : Obj) {t : ℝ} (h : 0 < t) (h' : t < 1) (f : OneBall.unit ⟶ .mk h') :
    ActsOnPart f (A.families x y) (families y)
      ((hom x y).map f ▷ _ ≫ swap _ _ ≫ act x y h h')

/-- A **left module** over a disk-like A∞ `1`-category, with the complexes `N x J` for the
intervals `J` with first end `x` and marked second end.  The category acts by gluing on intervals
at the first end; chains on the families of embeddings of the unit interval that fix `1` act
associatively up to coherent homotopy, a single embedding with image `[a, 1]` by moving to `[a, 1]`
and gluing on the product morphism on `[0, a]`, and compatibly with gluing up to homotopy.

See more: morrison-walker-blob-complex p.77 ; morrison-walker-blob-complex p.79 ; morrison-walker-blob-complex p.80
Convention: oriented balls; a collar of a marked interval lies at its unmarked end; families act on the unit interval and thus, through homeomorphisms, on every interval. -/
structure LeftModule (A : AInfinityCategory hom)
    (N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ) where
  /-- The action of the category. -/
  act (x y : Obj) : GluingMap (hom x y) (N y) (N x)
  act_natural (x y : Obj) : GluingMap.IsNatural (act x y)
  act_assoc (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    A.comp x y z hab hbc ▷ _ ≫ act x z (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ act y z hbc hcd ≫ act x y hab (hbc.trans hcd)
  /-- The action of the families of embeddings. -/
  families (x : Obj) : (embeddingChains K {1}).X ⊗ (N x).obj .unit ⟶ (N x).obj .unit
  families_coherent (x : Obj) : IsCoherentAction (families x)
  families_vertex (x : Obj) (φ : (embeddings {1}) _⦋0⦌) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (f : OneBall.unit ⟶ .mk ha')
    (hf : ∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) :
    vertexChain K φ ▷ _ ≫ families x =
      (λ_ _).hom ≫ (N x).map f ≫ GluingMap.padBelow (act x x) (A.product x) ha ha'
  families_below (x y : Obj) {t : ℝ} (h : 0 < t) (h' : t < 1) (f : OneBall.unit ⟶ .mk h) :
    ActsOnPart f (A.families x y) (families x) ((hom x y).map f ▷ _ ≫ act x y h h')
  families_above (x y : Obj) {t : ℝ} (h : 0 < t) (h' : t < 1) (f : OneBall.unit ⟶ .mk h') :
    ActsOnPart f (families y) (families x)
      ((N y).map f ▷ _ ≫ swap _ _ ≫ act x y h h')

end PLBlob.AInfinityCategory

end
