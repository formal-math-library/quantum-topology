import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.ClassicalLanglands.LoopQuotient
import Canon.RepresentationTheory.GeometricLanglands.LoopGroup.Action

noncomputable section

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory AlgebraicGeometry Limits

attribute [local instance] endofunctorMonoidalCategory

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}}

variable (F) in
/-- The base change `X ↦ X|_R` along `k → R`, from `C = F(k)` to `F(R)`.
See more: glc-ii-kac-moody-fle, §0.2.2, unnumbered.
Catalogue: rt-def-spherical-category. -/
abbrev baseChangeTo (R : CommAlgCat.{u} k) : F.obj (.of k k) ⥤ F.obj R :=
  (F.map (CommAlgCat.ofHom (Algebra.ofId k R))).toFunctor

variable (F) in
/-- `(X|_R)|_{R'} = X|_{R'}` for a map `R → R'` of `k`-algebras. -/
theorem baseChangeTo_obj {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (X : F.obj (.of k k)) :
    (F.map f).toFunctor.obj ((baseChangeTo F R).obj X) = (baseChangeTo F R').obj X := by
  have h : CommAlgCat.ofHom (Algebra.ofId k R) ≫ f = CommAlgCat.ofHom (Algebra.ofId k R') := by
    ext
  rw [baseChangeTo, baseChangeTo, ← h, Functor.map_comp]
  rfl

/-- An invariant object of a category `C = F(k)` with an action of a group prestack `G`: an object
`X` with isomorphisms `X|_R · g ≅ X|_R` for every `k`-algebra `R` and every point `g ∈ G(R)`. They
are compatible with the unit, with products `gh` and with base change along every `R → R'`, so the
group acts as a group prestack and not only through the abstract group `G(k)`.
See more: glc-ii-kac-moody-fle, §0.2.2, unnumbered.
Catalogue: rt-def-spherical-category. -/
structure InvariantObject (a : GroupPrestack.CategoryAction G F) where
  /-- The object `X` of `C`. -/
  obj : F.obj (.of k k)
  /-- `X|_R · g ≅ X|_R`. -/
  iso (R : CommAlgCat.{u} k) (g : G.obj R) :
    ((a.act R).obj ⟨g⟩).obj ((baseChangeTo F R).obj obj) ≅ (baseChangeTo F R).obj obj
  /-- For `g = 1` it is the unit isomorphism of the action. -/
  iso_one (R : CommAlgCat.{u} k) :
    (Functor.LaxMonoidal.ε (a.act R)).app ((baseChangeTo F R).obj obj) ≫ (iso R 1).hom = 𝟙 _
  /-- The isomorphism of `gh` is composed of those of `g` and `h`. -/
  iso_mul (R : CommAlgCat.{u} k) (g h : G.obj R) :
    (Functor.LaxMonoidal.μ (a.act R) ⟨g⟩ ⟨h⟩).app ((baseChangeTo F R).obj obj) ≫
        (iso R (g * h)).hom =
      ((a.act R).obj ⟨h⟩).map (iso R g).hom ≫ (iso R h).hom
  /-- The isomorphism of `g ∈ G(R)` goes under `R → R'` to that of its image in `G(R')`. -/
  iso_baseChange {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (g : G.obj R) :
    (F.map f).toFunctor.map (iso R g).hom ≫ eqToHom (baseChangeTo_obj F f obj) =
      (a.baseChange f g).hom.app ((baseChangeTo F R).obj obj) ≫
        ((a.act R').obj ⟨(G.map f).hom g⟩).map (eqToHom (baseChangeTo_obj F f obj)) ≫
          (iso R' ((G.map f).hom g)).hom

namespace InvariantObject

variable {a : GroupPrestack.CategoryAction G F}

/-- A morphism of invariant objects: a morphism `X ⟶ Y` of `C` whose base change to every `R`
commutes with the isomorphisms `X|_R · g ≅ X|_R` and `Y|_R · g ≅ Y|_R`.
See more: glc-ii-kac-moody-fle, §0.2.2, unnumbered.
Catalogue: rt-def-spherical-category. -/
@[ext]
structure Hom (X Y : InvariantObject a) where
  /-- The morphism of `C`. -/
  hom : X.obj ⟶ Y.obj
  /-- It commutes with the isomorphisms of every `g ∈ G(R)`. -/
  comm (R : CommAlgCat.{u} k) (g : G.obj R) :
    ((a.act R).obj ⟨g⟩).map ((baseChangeTo F R).map hom) ≫ (Y.iso R g).hom =
      (X.iso R g).hom ≫ (baseChangeTo F R).map hom

/-- The category `C^G` of invariant objects. -/
instance : Category (InvariantObject a) where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun R g => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun R h => by
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.comm, reassoc_of% (f.comm R h)]⟩

end InvariantObject

end ComplementaryLemmas

namespace CategoryTheory

namespace CategoryAction

variable {k H : Type u} [CommRing k] [CommRing H] [HopfAlgebra k H]
  {F : CommAlgCat.{u} k ⥤ Cat.{v, w}}

/-- The spherical category `Sph(C) = C^{L⁺G}` of a category `C = F(k)` with a strong action of the
loop group `LG`, for `G = Spec H`: the invariant objects of the action restricted to the arc group
`L⁺G`. The action being strong, `L⁺G` is taken as the prestack `R ↦ G(R_red[[t]])`. In the source
`C` is a DG category; here it is an ordinary category, and no higher coherences are recorded.
Raskin's `Whit_{≤0}(C) = C^{G(O)}` is the same category.
See more: glc-ii-kac-moody-fle, §0.2.2, unnumbered.
See more: raskin-w-algebras-whittaker, Remark 2.4.3.
Catalogue: rt-def-spherical-category. -/
abbrev SphericalCategory (s : GroupPrestack.StrongAction (loopGroupPresheaf k H) F) : Type _ :=
  ComplementaryLemmas.InvariantObject (GroupPrestack.CategoryAction.restrict
    (Functor.whiskerLeft (CommAlgCat.nilradicalReduction k) (arcGroupToLoopGroup k H)) s)

end CategoryAction

section EllipticHall

variable {S : Type u₁} [Category.{v₁} S] [HasTerminal S] {D : S → Type u₂}
  [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)]
  [∀ X, HasShift (D X) ℤ] [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive]
  [∀ X, Pretriangulated (D X)]

/-- The elliptic Hall category: the localizing subcategory of `D(Bun_G)` generated by the parabolic
inductions `p_! q^* L` of the trivial local systems `L` on `Bun_M`, for the Levi subgroups `M` and
the diagrams `q : Bun_M ← Bun_P → Bun_G : p`. It is closed under shifts, cones and sums. The trivial
local system is the inverse image of the coefficients `e`, an object on the point. The elliptic
curve and the group `G` enter through the spaces `Bun` and the maps `p` and `q`, which are given.
The source works with sheaves of nilpotent singular support; this condition is not imposed.
See more: ben-zvi-nadler-betti, §4.8, unnumbered.
Catalogue: rt-def-elliptic-hall-category. -/
def ellipticHall (F : Triangulated.FourFunctorFormalism S D) (e : D (⊤_ S)) {BunG : S}
    {Levi : Type w} {BunP BunM : Levi → S} (p : ∀ M, BunP M ⟶ BunG) (q : ∀ M, BunP M ⟶ BunM M) :
    ObjectProperty (D BunG) :=
  ObjectProperty.localizingClosure.{v₂} fun K => ∃ M, K = (F.pushforwardProper (p M)).obj
    ((F.pullback (q M)).obj ((F.pullback (terminal.from (BunM M))).obj e))

/-- The elliptic Hall category of Schiffmann–Vasserot, as the full subcategory `ellipticHall`.
See more: ben-zvi-nadler-betti, §4.8, unnumbered.
Catalogue: rt-def-elliptic-hall-category. -/
abbrev EllipticHallCategory (F : Triangulated.FourFunctorFormalism S D) (e : D (⊤_ S)) {BunG : S}
    {Levi : Type w} {BunP BunM : Levi → S} (p : ∀ M, BunP M ⟶ BunG) (q : ∀ M, BunP M ⟶ BunM M) :
    Type u₂ :=
  (ellipticHall F e p q).FullSubcategory

end EllipticHall

end CategoryTheory
