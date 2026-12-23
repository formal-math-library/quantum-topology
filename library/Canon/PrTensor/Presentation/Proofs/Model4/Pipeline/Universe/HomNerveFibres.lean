import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidFibres
import Mathlib.CategoryTheory.Category.Cat

/-!
# Spaces of morphisms inside nerves

A chart of a multi-simplicial space puts each level inside the nerve of a groupoid, compatibly
with functors, and says which arrows are its edges. Spaces of morphisms inherit charts: their edges
are those with one vertex in them whose two ends are identities up to equalities. Source and target
are Kan fibrations where the arrows of such edges lift.

See more: Rezk, *A model for the homotopy theory of homotopy theory*, Section 5.
-/

universe w

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Universe

open Canon Canon.MultiSimplicialSpace

open GroupoidNerve

variable {n : ℕ} {X : MultiSimplicialSpace.{w} (n + 1)} {x y : X.Object} {k : MultiSimplex n}

/-- A simplex is a morphism from `x` to `y` when its ends are degenerate at them. -/
theorem mem_homSubcomplex_iff_ends {l : SimplexCategoryᵒᵖ}
    (σ : ((X.slice.obj (op ⦋1⦌)).obj (op k)).obj l) :
    σ ∈ (homSubcomplex x y k).obj l ↔
      ∀ i : Fin 2, ((X.slice.map (SimplexCategory.δ i).op).app (op k)).app l σ =
        ((X.slice.obj (op ⦋0⦌)).obj (op k)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (objectSimplex (![y, x] i) k) := by
  have key : ∀ (z : X.Object) (τ : ((X.slice.obj (op ⦋0⦌)).obj (op k)).obj l),
      τ ∈ (SSet.Subcomplex.ofSimplex (objectSimplex z k)).obj l ↔
        τ = ((X.slice.obj (op ⦋0⦌)).obj (op k)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
          (objectSimplex z k) := by
    intro z τ
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    constructor
    · rintro ⟨f, rfl⟩
      exact congrArg (fun g : l.unop ⟶ ⦋0⦌ ↦ ((X.slice.obj (op ⦋0⦌)).obj (op k)).map g.op _)
        (Subsingleton.elim _ _)
    · exact fun h ↦ ⟨SimplexCategory.const _ _ 0, h.symm⟩
  rw [Fin.forall_fin_two]
  exact ⟨fun h ↦ ⟨(key y _).1 h.2, (key x _).1 h.1⟩, fun h ↦ ⟨(key x _).2 h.2, (key y _).2 h.1⟩⟩

variable {A B : Type w} [Category.{w} A] [Category.{w} B]
  (ι₁ : (X.slice.obj (op ⦋1⦌)).obj (op k) ⟶ nerve A)
  (ι₀ : (X.slice.obj (op ⦋0⦌)).obj (op k) ⟶ nerve B) (E : Fin 2 → A ⥤ B)
  (hE : ∀ i : Fin 2, (X.slice.map (SimplexCategory.δ i).op).app (op k) ≫ ι₀ = ι₁ ≫ nerveMap (E i))

include hE

/-- The image of a simplex of a space of morphisms under an end is constant. -/
theorem image_end_hom {l : SimplexCategoryᵒᵖ} (σ : ((Hom x y).obj (op k)).obj l) (i : Fin 2) :
    (nerveMap (E i)).app l (ι₁.app l σ.1) =
      (nerve B).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (ι₀.app _ (objectSimplex (![y, x] i) k)) := by
  rw [← NatTrans.naturality_apply, ← (mem_homSubcomplex_iff_ends σ.1).1 σ.2 i]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hE i) l) σ.1).symm

/-- An edge between morphisms is sent by both ends to an identity up to equality. -/
theorem isEqToHom_end_edge (β : ((Hom x y).obj (op k)) _⦋1⦌) (i : Fin 2) :
    IsEqToHom ((E i).map (edgeHom (ι₁.app _ β.1))) :=
  let c : ComposableArrows B 0 := ι₀.app _ (objectSimplex (![y, x] i) k)
  ((eq_const_iff (A := B) ((nerveMap (E i)).app _ (ι₁.app _ β.1))).1
    ((congrArg ((nerve B).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
      (ComposableArrows.ext₀ rfl : ComposableArrows.mk₀ (c.obj 0) = c)).trans
        (image_end_hom ι₁ ι₀ E hE β i).symm)).2

/-- An edge with one vertex a morphism which both ends send to identities up to equalities is an
edge between morphisms. -/
theorem exists_hom_edge (hι : ∀ l, Function.Injective (ι₀.app l))
    (s : ((Hom x y).obj (op k)) _⦋0⦌) (τ : ((X.slice.obj (op ⦋1⦌)).obj (op k)) _⦋1⦌)
    (hs : (ι₁.app _ τ : ComposableArrows A 1).obj 0 = (ι₁.app _ s.1 : ComposableArrows A 0).obj 0 ∨
      (ι₁.app _ τ : ComposableArrows A 1).obj 1 = (ι₁.app _ s.1 : ComposableArrows A 0).obj 0)
    (h : ∀ i, IsEqToHom ((E i).map (edgeHom (ι₁.app _ τ)))) :
    τ ∈ (homSubcomplex x y k).obj (op ⦋1⦌) := by
  rw [mem_homSubcomplex_iff_ends]
  intro i
  refine hι _ ?_
  rw [NatTrans.naturality_apply,
    show ι₀.app _ (((X.slice.map (SimplexCategory.δ i).op).app (op k)).app _ τ) =
      (nerveMap (E i)).app _ (ι₁.app _ τ) from
      ConcreteCategory.congr_hom (NatTrans.congr_app (hE i) _) τ]
  let c : ComposableArrows B 0 := ι₀.app _ (objectSimplex (![y, x] i) k)
  have hc : (E i).obj ((ι₁.app _ s.1 : ComposableArrows A 0).obj 0) = c.obj 0 :=
    congrArg (fun t : ComposableArrows B 0 ↦ t.obj 0) (image_end_hom ι₁ ι₀ E hE s i)
  refine ((congrArg ((nerve B).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op)
    (ComposableArrows.ext₀ rfl : c = ComposableArrows.mk₀ (c.obj 0))).trans
      ((eq_const_iff (A := B) _).2 ⟨?_, h i⟩)).symm
  rcases hs with hs | hs
  · exact (congrArg (E i).obj hs).trans hc
  · exact (h i).choose.trans ((congrArg (E i).obj hs).trans hc)

omit hE

/-- A chart of a multi-simplicial space in nerves of groupoids. -/
structure NerveChart (X : MultiSimplicialSpace.{w} n) where
  /-- The category of chains at a multi-index. -/
  chains : MultiSimplex n → Cat.{w, w}
  isGroupoid : ∀ j, IsGroupoid (chains j)
  /-- The inclusion of a level. -/
  incl : ∀ j, X.obj (op j) ⟶ nerve (chains j)
  injective : ∀ j l, Function.Injective ((incl j).app l)
  /-- Restriction of chains. -/
  restrict : ∀ {j j' : MultiSimplex n}, (j' ⟶ j) → (chains j ⥤ chains j')
  natural : ∀ {j j' : MultiSimplex n} (f : j' ⟶ j),
    X.map f.op ≫ incl j' = incl j ≫ nerveMap (restrict f)
  /-- The arrows which are edges. -/
  Fixed : ∀ j {a b : chains j}, (a ⟶ b) → Prop
  fixed_edge : ∀ j (β : (X.obj (op j)) _⦋1⦌), Fixed j (imageEdge (incl j) β)
  fixed_comp : ∀ {j} {a b c : chains j} (h : a = b) (u : b ⟶ c),
    Fixed j u → Fixed j (eqToHom h ≫ u)
  fixed_inv : ∀ {j} {a b : chains j} (e : a ≅ b), Fixed j e.hom → Fixed j e.inv
  exists_edge : ∀ j (s : (X.obj (op j)) _⦋0⦌) (σ : ComposableArrows (chains j) 1),
    (σ.obj 0 = ((incl j).app _ s : ComposableArrows (chains j) 0).obj 0 ∨
      σ.obj 1 = ((incl j).app _ s : ComposableArrows (chains j) 0).obj 0) →
    Fixed j (edgeHom σ) → ∃ α : (X.obj (op j)) _⦋1⦌, (incl j).app (op ⦋1⦌) α = σ

namespace NerveChart

variable (c : NerveChart X)

/-- The functor of an end in the first direction. -/
abbrev ends (k : MultiSimplex n) (i : Fin 2) :
    c.chains ((MultiSimplex.cons n).obj (⦋1⦌, k)) ⥤ c.chains ((MultiSimplex.cons n).obj (⦋0⦌, k)) :=
  c.restrict ((MultiSimplex.cons n).map (X := (⦋0⦌, k)) (Y := (⦋1⦌, k))
    (Prod.mkHom (SimplexCategory.δ i) (𝟙 k)))

theorem natural_ends (k : MultiSimplex n) (i : Fin 2) :
    (X.slice.map (SimplexCategory.δ i).op).app (op k) ≫
        c.incl ((MultiSimplex.cons n).obj (⦋0⦌, k)) =
      c.incl ((MultiSimplex.cons n).obj (⦋1⦌, k)) ≫ nerveMap (c.ends k i) :=
  c.natural _

/-- The chart of a space of morphisms. -/
def hom (x y : X.Object) : NerveChart (Hom x y) where
  chains k := c.chains ((MultiSimplex.cons n).obj (⦋1⦌, k))
  isGroupoid k := c.isGroupoid _
  incl k := (homι x y).app (op k) ≫ c.incl ((MultiSimplex.cons n).obj (⦋1⦌, k))
  injective k l _ _ h := Subtype.ext (c.injective _ l h)
  restrict {k k'} g := c.restrict ((MultiSimplex.cons n).map (X := (⦋1⦌, k')) (Y := (⦋1⦌, k))
    (Prod.mkHom (𝟙 ⦋1⦌) g))
  natural {k k'} g := by
    refine SSet.hom_ext fun l ↦ ?_
    ext σ
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.natural ((MultiSimplex.cons n).map
      (X := (⦋1⦌, k')) (Y := (⦋1⦌, k)) (Prod.mkHom (𝟙 ⦋1⦌) g))) l) σ.1
  Fixed k a b u := c.Fixed _ u ∧ ∀ i, IsEqToHom ((c.ends k i).map u)
  fixed_edge k β := ⟨c.fixed_edge _ β.1, fun i ↦
    isEqToHom_end_edge (c.incl _) (c.incl _) (c.ends k) (c.natural_ends k) β i⟩
  fixed_comp {k a b d} h u hu := ⟨c.fixed_comp h u hu.1, fun i ↦
    (congrArg IsEqToHom ((c.ends k i).map_comp _ _)).mpr
      (((isEqToHom_eqToHom h).map _).comp (hu.2 i))⟩
  fixed_inv {k a b} e he := ⟨c.fixed_inv e he.1, fun i ↦
    IsEqToHom.inv (e := (c.ends k i).mapIso e) (he.2 i)⟩
  exists_edge k s σ hs hσ := by
    obtain ⟨τ, hτ⟩ := c.exists_edge _ s.1 σ hs hσ.1
    refine ⟨⟨τ, exists_hom_edge (c.incl _) (c.incl _) (c.ends k) (c.natural_ends k)
      (c.injective _) s τ ?_ ?_⟩, hτ⟩
    · exact hs.imp (congrArg (fun t : ComposableArrows _ 1 ↦ t.obj 0) hτ).trans
        (congrArg (fun t : ComposableArrows _ 1 ↦ t.obj 1) hτ).trans
    · have key : ∀ t, t = σ → ∀ i, IsEqToHom ((c.ends k i).map (edgeHom t)) := by
        rintro t rfl i
        exact hσ.2 i
      exact key _ hτ

/-- Source and target are a Kan fibration where isomorphisms of the ends of an edge lift. -/
theorem fibration_ends (k : MultiSimplex n)
    [hS : SSet.KanComplex (X.obj (op ((MultiSimplex.cons n).obj (⦋1⦌, k))))]
    (H : ∀ (x₀ : c.chains ((MultiSimplex.cons n).obj (⦋1⦌, k)))
      (y : Fin 2 → c.chains ((MultiSimplex.cons n).obj (⦋0⦌, k)))
      (e : ∀ j : Fin 2, (c.ends k j.rev).obj x₀ ≅ y j),
      (∀ j, c.Fixed _ (e j).hom) →
        ∃ (x' : c.chains ((MultiSimplex.cons n).obj (⦋1⦌, k))) (u : x₀ ≅ x'),
          c.Fixed _ u.hom ∧ ∀ j : Fin 2, ∃ h : (c.ends k j.rev).obj x' = y j,
            (c.ends k j.rev).map u.hom ≫ eqToHom h = (e j).hom) :
    Fibration (CartesianMonoidalCategory.lift (X.sourceMap.app (op k))
      (X.targetMap.app (op k))) := by
  have := c.isGroupoid ((MultiSimplex.cons n).obj (⦋0⦌, k))
  exact @fibration_lift_of_isos _ _ (c.chains ((MultiSimplex.cons n).obj (⦋0⦌, k))) _ _ (c.incl _)
    _ _ (c.incl _) hS (c.injective _) (c.injective _)
    (fun j : Fin 2 ↦ (X.slice.map (SimplexCategory.δ j.rev).op).app (op k))
    (fun j ↦ c.ends k j.rev) (fun j ↦ c.natural_ends k j.rev) (c.Fixed _) (c.Fixed _)
    (c.fixed_edge _) c.fixed_comp c.fixed_inv c.fixed_inv (c.exists_edge _) fun _ ↦ H _

end NerveChart

end BraidedDualizability.BrTensModel.Universe
