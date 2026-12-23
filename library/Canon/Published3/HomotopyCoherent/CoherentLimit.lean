/-
Limits of homotopy coherent diagrams of simplicial sets.
-/
import Canon.Published3.HomotopyCoherent.CoherentFunctor
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.Order.Hom.WithTopBot

/-!
# Homotopy coherent limits

Let `F` be a homotopy coherent diagram of shape `P` whose values are diagrams of simplicial sets on
a category `I`.  Its homotopy coherent limit is a diagram of simplicial sets on `I` again.  Its
simplices at an object `d` are the homotopy coherent cones over the simplicial sets `F p d` whose
vertex is a standard simplex.

## Main definitions

* `Published3.CoherentFunctor.limObj F d`: the homotopy coherent limit at the object `d`.
* `Published3.CoherentFunctor.lim F`: the homotopy coherent limit as a diagram on `I`.
* `Published3.CoherentFunctor.limRestrict F G`: the map from the homotopy coherent limit of `F` to
  that of its restriction along a functor `G`.
-/

universe u v w v' u'

namespace Published3

open CategoryTheory SimplicialCategory MonoidalCategory

/-- The simplicial set of the paths in a linear order `J` that lead to `i` from a least element
added to `J`. -/
abbrev conePaths {J : Type u} [LinearOrder J] (i : J) : SSet.{u} :=
  thickeningPaths (⊥ : WithBot J) (i : WithBot J)

/-- The image of the paths to `i` from the added element under a monotone map. -/
abbrev conePaths.map {J K : Type u} [LinearOrder J] [LinearOrder K] (θ : J →o K) (i : J) :
    conePaths i ⟶ conePaths (θ i) :=
  thickeningPaths.map θ.withBotMap ⊥ i

/-- The composition of a path from the added element to `i` with a path from `i` to `j`. -/
abbrev conePaths.comp {J : Type u} [LinearOrder J] (i j : J) :
    conePaths i ⊗ thickeningPaths i j ⟶ conePaths j :=
  conePaths i ◁ thickeningPaths.map WithBot.coeOrderHom.toOrderHom i j ≫ sHomComp _ _ _

namespace CoherentFunctor

variable {P : Type u'} [Category.{v'} P] {I : Type u} [Category.{v} I]
  (F : CoherentFunctor P (SimplicialObject (I ⥤ Type (max u w))))

/-- The value of `F` at an object of `P` as a diagram of simplicial sets on `I`. -/
abbrev diagram (p : P) : I ⥤ SSet.{max u w} :=
  Functor.flip (F.obj p)

/-- The map between the sets of `k`-simplices of two values of `F` that a `k`-simplex of paths
gives. -/
def act {n : ℕ} (σ : ComposableArrows P n) {i j : ULift.{max u w} (Fin (n + 1))}
    {k : SimplexCategoryᵒᵖ} (e : (thickeningPaths i j).obj k) :
    (F.obj (σ.obj i.down)).obj k ⟶ (F.obj (σ.obj j.down)).obj k :=
  Functor.HomObj.app ((F.map σ i j).app k e) k (𝟙 k)

/-- The families of maps `ℭ(⊥, i) × K ⟶ F pᵢ d` for the chains `p₀ ⟶ ⋯ ⟶ pₙ` of arrows of `P` and
their vertices, where `ℭ(⊥, i)` consists of the paths to `i` from an element below the chain. -/
abbrev ConeFamily (d : I) (K : SSet.{max u w}) : Type (max u' v' u w) :=
  ∀ ⦃n : ℕ⦄ (σ : ComposableArrows P n) (i : ULift.{max u w} (Fin (n + 1))),
    conePaths i ⊗ K ⟶ (F.diagram (σ.obj i.down)).obj d

variable {F}

/-- A family is a **homotopy coherent cone** with vertex `K` if it is compatible with the monotone
maps between chains and with the maps and homotopies of `F`: a path to `i` followed by a path from
`i` to `j` has the value of the first path, moved along the second one. -/
def ConeFamily.IsCoherent {d : I} {K : SSet.{max u w}} (x : ConeFamily F d K) : Prop :=
  (∀ ⦃m n : ℕ⦄ (θ : Fin (m + 1) →o Fin (n + 1)) (σ : ComposableArrows P n)
    (i : ULift.{max u w} (Fin (m + 1))),
    x (θ.monotone.functor ⋙ σ) i = conePaths.map θ.uliftMap i ▷ K ≫ x σ (θ.uliftMap i)) ∧
  ∀ ⦃n : ℕ⦄ (σ : ComposableArrows P n) (i j : ULift.{max u w} (Fin (n + 1)))
    ⦃k : SimplexCategoryᵒᵖ⦄ (c : (conePaths i).obj k) (e : (thickeningPaths i j).obj k)
    (s : K.obj k),
    (x σ j).app k ((conePaths.comp i j).app k (c, e), s) = (F.act σ e).app d ((x σ i).app k (c, s))

/-- The family with the vertex `K` that a map `K ⟶ L` gives from a family with the vertex `L`. -/
def ConeFamily.comap {d : I} {K L : SSet.{max u w}} (f : K ⟶ L) (x : ConeFamily F d L) :
    ConeFamily F d K :=
  fun _ σ i => conePaths i ◁ f ≫ x σ i

/-- The image of a family under a morphism of `I`. -/
def ConeFamily.push {d d' : I} (f : d ⟶ d') {K : SSet.{max u w}} (x : ConeFamily F d K) :
    ConeFamily F d' K :=
  fun _ σ i => x σ i ≫ (F.diagram (σ.obj i.down)).map f

/-- The values of a family on the images of the chains under a functor `G`. -/
def ConeFamily.restrict {d : I} {K : SSet.{max u w}} (x : ConeFamily F d K) {Q : Type u'}
    [Category.{v'} Q] (G : Q ⥤ P) : ConeFamily (F.restrict G) d K :=
  fun _ σ => x (σ ⋙ G)

theorem ConeFamily.IsCoherent.comap {d : I} {K L : SSet.{max u w}} {x : ConeFamily F d L}
    (hx : x.IsCoherent) (f : K ⟶ L) : (x.comap f).IsCoherent :=
  ⟨fun _ _ θ σ i => (congrArg (conePaths i ◁ f ≫ ·) (hx.1 θ σ i)).trans
    (whisker_exchange_assoc _ _ _), fun _ σ i j k c e s => hx.2 σ i j c e (f.app k s)⟩

theorem ConeFamily.IsCoherent.push {d d' : I} {K : SSet.{max u w}} {x : ConeFamily F d K}
    (hx : x.IsCoherent) (f : d ⟶ d') : (x.push f).IsCoherent :=
  ⟨fun _ _ θ σ i => (congrArg (· ≫ (F.diagram (σ.obj (θ i.down))).map f) (hx.1 θ σ i)).trans
    (Category.assoc _ _ _), fun _ σ i j k c e s =>
      (congrArg (((F.diagram (σ.obj j.down)).map f).app k) (hx.2 σ i j c e s)).trans
        (NatTrans.naturality_apply (F.act σ e) f _).symm⟩

theorem ConeFamily.IsCoherent.restrict {d : I} {K : SSet.{max u w}} {x : ConeFamily F d K}
    (hx : x.IsCoherent) {Q : Type u'} [Category.{v'} Q] (G : Q ⥤ P) : (x.restrict G).IsCoherent :=
  ⟨fun _ _ θ σ => hx.1 θ (σ ⋙ G), fun _ σ => hx.2 (σ ⋙ G)⟩

theorem ConeFamily.comap_id {d : I} {K : SSet.{max u w}} (x : ConeFamily F d K) :
    x.comap (𝟙 K) = x := by
  funext n σ i
  simp [ConeFamily.comap]

theorem ConeFamily.comap_comp {d : I} {K L M : SSet.{max u w}} (f : K ⟶ L) (g : L ⟶ M)
    (x : ConeFamily F d M) : x.comap (f ≫ g) = (x.comap g).comap f := by
  funext n σ i
  simp [ConeFamily.comap]

theorem ConeFamily.push_id {d : I} {K : SSet.{max u w}} (x : ConeFamily F d K) :
    x.push (𝟙 d) = x :=
  funext₃ fun _ σ i => (congrArg (x σ i ≫ ·) ((F.diagram (σ.obj i.down)).map_id d)).trans
    (Category.comp_id _)

theorem ConeFamily.push_comp {d d' d'' : I} (f : d ⟶ d') (g : d' ⟶ d'') {K : SSet.{max u w}}
    (x : ConeFamily F d K) : x.push (f ≫ g) = (x.push f).push g :=
  funext₃ fun _ σ i => (congrArg (x σ i ≫ ·) ((F.diagram (σ.obj i.down)).map_comp f g)).trans
    (Category.assoc _ _ _).symm

variable (F)

/-- The **homotopy coherent limit** of the homotopy coherent diagram `F` at an object `d` of `I`:
the simplicial set whose `m`-simplices are the homotopy coherent cones over the simplicial sets
`F p d` with the vertex `Δ[m]`.  A simplicial operator acts through its map of standard simplices.

See more: standard notion (homotopy limits of homotopy coherent diagrams, as in Cordier and Porter, Homotopy coherent category theory)
Convention: the simplicial sets `F p d` need not be Kan complexes; if they are, this is the homotopy limit. -/
def limObj (d : I) : SSet.{max u' v' u w} where
  obj m := {x : ConeFamily F d (SSet.stdSimplex.obj m.unop) // x.IsCoherent}
  map f := ↾fun x => ⟨x.1.comap (SSet.stdSimplex.map f.unop), x.2.comap _⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    (congrArg x.1.comap (SSet.stdSimplex.map_id _)).trans x.1.comap_id
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    (congrArg x.1.comap (SSet.stdSimplex.map_comp _ _)).trans (x.1.comap_comp _ _)

/-- The **homotopy coherent limit** of the homotopy coherent diagram `F` of diagrams on `I`, as a
diagram of simplicial sets on `I`.  A morphism `d ⟶ d'` takes a cone over the simplicial sets
`F p d` to its composite with the maps `F p d ⟶ F p d'`.

See more: standard notion (homotopy limits of homotopy coherent diagrams, as in Cordier and Porter, Homotopy coherent category theory)
Convention: the simplicial sets `F p d` need not be Kan complexes; if they are, this is the homotopy limit. -/
def lim : I ⥤ SSet.{max u' v' u w} where
  obj d := F.limObj d
  map f := { app m := ↾fun x => ⟨x.1.push f, x.2.push f⟩ }
  map_id d := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext x.1.push_id
  map_comp f g := SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (x.1.push_comp f g)

/-- The **comparison map** from the homotopy coherent limit of `F` to that of its restriction along
a functor `G : Q ⥤ P`: the value of the restricted cone on a chain of arrows of `Q` is the value of
the given cone on the image of the chain.

See more: standard notion (homotopy limits of homotopy coherent diagrams, as in Cordier and Porter, Homotopy coherent category theory) -/
def limRestrict {Q : Type u'} [Category.{v'} Q] (G : Q ⥤ P) : F.lim ⟶ (F.restrict G).lim where
  app d := { app m := ↾fun x => ⟨x.1.restrict G, x.2.restrict G⟩ }

end CoherentFunctor

end Published3
