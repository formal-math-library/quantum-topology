/-
Homotopy coherent diagrams and maps to the homotopy coherent nerve.
-/
import Canon.Published3.HomotopyCoherent.CoherentFunctor

/-!
# Homotopy coherent diagrams as maps to the homotopy coherent nerve

A homotopy coherent diagram of shape `P` in a simplicial category `C` is the same as a map of
simplicial sets from the nerve of `P` to the homotopy coherent nerve of `C`.

## Main definitions

* `Published3.CoherentFunctor.onChain F σ`: the simplicial functor of a chain of arrows `σ`.
* `Published3.CoherentFunctor.ofNerve f`: the diagram that a map of nerves gives.
-/

universe v u v' u'

namespace Published3

open CategoryTheory SimplicialCategory Simplicial

/-- The maps from the nerve of `P` to the homotopy coherent nerve of `C`, where both nerves are
lifted to a common universe. -/
abbrev NerveMap (P : Type u') [Category.{v'} P] (C : Type u) [Category.{v} C]
    [SimplicialCategory C] :=
  SSet.uliftFunctor.{max u v}.obj (nerve P) ⟶ SSet.uliftFunctor.{max u' v'}.obj (SimplicialNerve C)

namespace CoherentFunctor

variable {P : Type u'} [Category.{v'} P] {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The simplicial functor on the thickening of `{0, …, n}` that a homotopy coherent diagram gives
for a chain of arrows. -/
def onChain (F : CoherentFunctor P C) {n : ℕ} (σ : ComposableArrows P n) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C where
  obj a := F.obj (σ.obj a.as.down)
  map a b := F.map σ a.as b.as
  map_id a := F.map_id σ a.as
  map_comp a b c := F.map_comp σ a.as b.as c.as

theorem onChain_reindex (F : CoherentFunctor P C) {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (σ : ComposableArrows P n) : F.onChain (θ.monotone.functor ⋙ σ) =
      (SimplicialThickening.functor θ.uliftMap).comp SSet (F.onChain σ) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun a b =>
    (Category.comp_id _).trans (F.map_reindex θ σ a.as b.as)

theorem ext_onChain {F G : CoherentFunctor P C}
    (h : ∀ {n : ℕ} (σ : ComposableArrows P n), F.onChain σ = G.onChain σ) : F = G := by
  obtain ⟨obj, map, _, _, _⟩ := F
  obtain ⟨obj', map', _, _, _⟩ := G
  obtain rfl : obj = obj' := funext fun p =>
    congrArg (fun E => E.obj (.mk ⟨0⟩)) (h (ComposableArrows.mk₀ p))
  congr
  funext n σ i j
  exact eq_of_heq (congr_arg_heq (fun E => E.map (.mk i) (.mk j)) (h σ))

/-- A simplicial functor with its values on objects replaced by equal ones. -/
def copyObj {A : Type*} [EnrichedCategory SSet.{v} A] (F : EnrichedFunctor SSet A C) (o : A → C)
    (h : ∀ a, F.obj a = o a) : EnrichedFunctor SSet A C where
  obj := o
  map a b := F.map a b ≫ eqToHom (by rw [h, h])
  map_id a := by
    obtain rfl : F.obj = o := funext h
    simp
  map_comp a b c := by
    obtain rfl : F.obj = o := funext h
    simp

theorem copyObj_eq {A : Type*} [EnrichedCategory SSet.{v} A] (F : EnrichedFunctor SSet A C)
    (o : A → C) (h : ∀ a, F.obj a = o a) : copyObj F o h = F := by
  obtain rfl : F.obj = o := funext h
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun a b =>
    (Category.comp_id _).trans (Category.comp_id _)

variable (f : NerveMap P C)

/-- The simplicial functor on the thickening of `{0, …, n}` that a map of nerves gives for a chain
of arrows. -/
def simplexFunctor {n : ℕ} (σ : ComposableArrows P n) :
    EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C :=
  (f.app (.op ⦋n⦌) ⟨σ⟩).down

theorem simplexFunctor_reindex {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (σ : ComposableArrows P n) : simplexFunctor f (θ.monotone.functor ⋙ σ) =
      (SimplicialThickening.functor θ.uliftMap).comp SSet (simplexFunctor f σ) :=
  congrArg ULift.down (NatTrans.naturality_apply f (SimplexCategory.mkHom θ).op ⟨σ⟩)

theorem simplexFunctor_obj {n : ℕ} (σ : ComposableArrows P n)
    (a : SimplicialThickening (ULift.{v} (Fin (n + 1)))) : (simplexFunctor f σ).obj a =
      (simplexFunctor f (ComposableArrows.mk₀ (σ.obj a.as.down))).obj (.mk ⟨0⟩) := by
  have h := simplexFunctor_reindex f (OrderHom.const (Fin 1) a.as.down) σ
  have h1 : (OrderHom.const (Fin 1) a.as.down).monotone.functor ⋙ σ =
      ComposableArrows.mk₀ (σ.obj a.as.down) := ComposableArrows.ext₀ rfl
  rw [h1] at h
  rw [h]
  rfl

/-- The **homotopy coherent diagram of a map** `f` from the nerve of `P` to the homotopy coherent
nerve of `C`: its objects are the values of `f` at the vertices, and the maps and homotopies of a
chain of arrows are those of the simplicial functor that `f` assigns to the chain.

See more: groth-short-course p.25
Original citation: Riehl (2014), Categorical homotopy theory, p.247.
See more: Riehl, Homotopy coherent structures, arXiv:1801.07404, Corollary II.2.6(i); Riehl, Homotopical
categories, arXiv:1904.00886, Definition 7.2.1; Riehl, Verity, The comprehension construction,
arXiv:1706.10023, Definition 4.3.2 -/
def ofNerve : CoherentFunctor P C where
  obj p := (simplexFunctor f (ComposableArrows.mk₀ p)).obj (.mk ⟨0⟩)
  map σ i j := (copyObj (simplexFunctor f σ) _ (simplexFunctor_obj f σ)).map (.mk i) (.mk j)
  map_id σ i := (copyObj (simplexFunctor f σ) _ (simplexFunctor_obj f σ)).map_id (.mk i)
  map_comp σ i j k :=
    (copyObj (simplexFunctor f σ) _ (simplexFunctor_obj f σ)).map_comp (.mk i) (.mk j) (.mk k)
  map_reindex θ σ i j := by
    have h : copyObj (simplexFunctor f (θ.monotone.functor ⋙ σ)) _ (simplexFunctor_obj f _) =
        (SimplicialThickening.functor θ.uliftMap).comp SSet
          (copyObj (simplexFunctor f σ) _ (simplexFunctor_obj f σ)) := by
      rw [copyObj_eq, copyObj_eq, simplexFunctor_reindex]
    exact eq_of_heq (congr_arg_heq (fun E => E.map (.mk i) (.mk j)) h)

theorem onChain_ofNerve {n : ℕ} (σ : ComposableArrows P n) :
    (ofNerve f).onChain σ = simplexFunctor f σ :=
  copyObj_eq (simplexFunctor f σ) _ (simplexFunctor_obj f σ)

end CoherentFunctor

end Published3
