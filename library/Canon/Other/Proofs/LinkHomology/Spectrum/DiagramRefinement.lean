import Canon.Other.Proofs.LinkHomology.Spectrum.Box
import Canon.Other.Proofs.LinkHomology.Spectrum.BurnsideDiagram
import Mathlib.Data.Fin.SuccPred
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Spatial refinements of diagrams in the Burnside category

A spatial refinement of a diagram on a small category replaces each span by little boxes and
each chain of non-identity morphisms by a coherent family of such boxes.
-/

universe v u

namespace Canon

namespace LinkHomology

open CategoryTheory
open scoped unitInterval

variable {C : Type u} [Category.{v} C]

/-- A chain `u → x₁ → ⋯ → x_m → w` of non-identity morphisms with composite `f`, recorded by
the composites between any two of its objects, none of which is an identity.



-/
structure MorphismChain {u w : C} (f : u ⟶ w) (m : ℕ) where
  /-- The intermediate objects. -/
  obj : Fin m → C
  /-- The composite from the first object. -/
  above : ∀ i, u ⟶ obj i
  /-- The composite to the last object. -/
  below : ∀ i, obj i ⟶ w
  /-- The composite between two intermediate objects. -/
  between : ∀ {i j : Fin m}, i < j → (obj i ⟶ obj j)
  above_below : ∀ i, above i ≫ below i = f
  above_between : ∀ {i j : Fin m} (h : i < j), above i ≫ between h = above j
  between_below : ∀ {i j : Fin m} (h : i < j), between h ≫ below j = below i
  between_between : ∀ {i j l : Fin m} (h : i < j) (h' : j < l),
    between h ≫ between h' = between (h.trans h')
  not_isIdentity : ¬ IsIdentityMorphism f
  not_isIdentity_above : ∀ i, ¬ IsIdentityMorphism (above i)
  not_isIdentity_below : ∀ i, ¬ IsIdentityMorphism (below i)
  not_isIdentity_between : ∀ {i j : Fin m} (h : i < j), ¬ IsIdentityMorphism (between h)

namespace MorphismChain

variable {u w : C} {f : u ⟶ w} {m m' : ℕ} (c : MorphismChain f m)

/-- The chain through the intermediate objects selected by `φ`. -/
def restrict (φ : Fin m' → Fin m) (hφ : StrictMono φ) : MorphismChain f m' where
  obj := c.obj ∘ φ
  above q := c.above (φ q)
  below q := c.below (φ q)
  between h := c.between (hφ h)
  above_below _ := c.above_below _
  above_between _ := c.above_between _
  between_below _ := c.between_below _
  between_between _ _ := c.between_between _ _
  not_isIdentity := c.not_isIdentity
  not_isIdentity_above _ := c.not_isIdentity_above _
  not_isIdentity_below _ := c.not_isIdentity_below _
  not_isIdentity_between _ := c.not_isIdentity_between _

/-- Omitting an intermediate object, the two morphisms there being composed. -/
def removeNth (c : MorphismChain f (m + 1)) (i : Fin (m + 1)) : MorphismChain f m :=
  c.restrict i.succAbove (Fin.strictMono_succAbove i)

/-- The chain from the first object to the intermediate object number `i`, through the objects
selected by `φ`, all of which come before it. -/
def restrictBefore (i : Fin m) (φ : Fin m' → Fin m) (hφ : StrictMono φ) (hi : ∀ q, φ q < i) :
    MorphismChain (c.above i) m' where
  obj := c.obj ∘ φ
  above q := c.above (φ q)
  below q := c.between (hi q)
  between h := c.between (hφ h)
  above_below _ := c.above_between _
  above_between _ := c.above_between _
  between_below _ := c.between_between _ _
  between_between _ _ := c.between_between _ _
  not_isIdentity := c.not_isIdentity_above i
  not_isIdentity_above _ := c.not_isIdentity_above _
  not_isIdentity_below _ := c.not_isIdentity_between _
  not_isIdentity_between _ := c.not_isIdentity_between _

/-- The chain from the intermediate object number `i` to the last object, through the objects
selected by `φ`, all of which come after it. -/
def restrictAfter (i : Fin m) (φ : Fin m' → Fin m) (hφ : StrictMono φ) (hi : ∀ q, i < φ q) :
    MorphismChain (c.below i) m' where
  obj := c.obj ∘ φ
  above q := c.between (hi q)
  below q := c.below (φ q)
  between h := c.between (hφ h)
  above_below _ := c.between_below _
  above_between _ := c.between_between _ _
  between_below _ := c.between_below _
  between_between _ _ := c.between_between _ _
  not_isIdentity := c.not_isIdentity_below i
  not_isIdentity_above _ := c.not_isIdentity_between _
  not_isIdentity_below _ := c.not_isIdentity_below _
  not_isIdentity_between _ := c.not_isIdentity_between _

/-- The part of a chain before its intermediate object number `i`. -/
def before (i : Fin m) : MorphismChain (c.above i) i :=
  c.restrictBefore i (Fin.castLE i.isLt.le) (fun _ _ h => h) fun q => q.isLt

/-- The part of a chain after its intermediate object number `i`. -/
def after (i : Fin m) : MorphismChain (c.below i) (m - (i + 1)) :=
  c.restrictAfter i (fun q => ⟨i + 1 + q, by omega⟩)
    (fun _ _ h => by simp only [Fin.lt_def] at h ⊢; omega)
    fun _ => by simp only [Fin.lt_def]; omega

end MorphismChain

/-- A `k`-dimensional spatial refinement of a diagram `F` in the Burnside category on `C`. To
each chain of `m + 1` non-identity morphisms with composite `f` it assigns a continuous family,
over `t ∈ [0, 1]^m`, of disjoint sub-boxes of one unit box for each element at the first object,
labelled by the span of `f`. Where `tᵢ = 1` the family is that of the chain with two morphisms
composed at the intermediate object `i`, and where `tᵢ = 0` it is the composite of the families
of the two halves of the chain there, with labels transported by `F.comp`.



-/
structure BurnsideFunctor.SpatialRefinement (F : BurnsideFunctor C)
    (hC : HasNoIdentityComposites C) (k : ℕ) where
  /-- The family of boxes of a chain. -/
  boxes : ∀ {u w : C} {f : u ⟶ w} {m : ℕ}, MorphismChain f m →
    C(Fin m → I, BoxSpace k (F.src : F.hom f → F.obj u))
  boxes_one : ∀ {u w : C} {f : u ⟶ w} {m : ℕ} (c : MorphismChain f (m + 1)) (i : Fin (m + 1))
    (t : Fin (m + 1) → I) (_ : t i = 1) (a : F.hom f),
    (boxes c t).box a = (boxes (c.removeNth i) (t ∘ i.succAbove)).box a
  boxes_zero : ∀ {u w : C} {f : u ⟶ w} {m : ℕ} (c : MorphismChain f m) (i : Fin m)
    (t : Fin m → I) (_ : t i = 0) (a : F.hom (c.above i)) (b : F.hom (c.below i))
    (hab : F.src b = F.tgt a),
    (boxes c t).box (F.comp (c.above_below i) ⟨(b, a), hab⟩) =
      ((boxes (c.before i) (t ∘ Fin.castLE i.isLt.le)).box a).comp
        ((boxes (c.after i) fun j => t ⟨i + 1 + j, by omega⟩).box b)

end LinkHomology

end Canon
