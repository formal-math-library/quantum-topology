import Canon.Bridge.Proofs.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.PathSpace
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Maps of simplicial sets of different universes

A simplicial set of a universe `a` and one of a universe `b` are compared by a natural family of
functions on simplices. Such a family carries maps out of a simplex, or out of a product of
simplices, to maps of the same kind, hence acts on path spaces and on homotopy fibre products.
When it is bijective it has an inverse, and everything induced by it is bijective.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.UHom`
* `BraidedDualizability.BrTensModel.Small.UHom.conj`: the action on maps.
* `BraidedDualizability.BrTensModel.Small.UHom.paths`,
  `BraidedDualizability.BrTensModel.Small.UHom.fibreProduct`: the induced families on path spaces
  and on homotopy fibre products.
-/

universe a b

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat

namespace BraidedDualizability.BrTensModel.Small

/-- A natural family of functions from the simplices of a simplicial set to those of a simplicial
set of possibly another universe. -/
@[ext]
structure UHom (X : SSet.{a}) (Y : SSet.{b}) where
  /-- The function on simplices of one dimension. -/
  app (m : SimplexCategoryᵒᵖ) : X.obj m → Y.obj m
  /-- The functions commute with the simplicial maps. -/
  naturality {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : X.obj m) :
    app m' (X.map g x) = Y.map g (app m x)

namespace UHom

variable {A B X X' Z : SSet.{a}} {A' B' Y Y' W : SSet.{b}}

/-- A square formed by two families and a map on either side commutes. -/
def Commutes (S : UHom X Y) (T : UHom X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  ∀ m x, T.app m (f.app m x) = g.app m (S.app m x)

/-- Commuting squares compose. -/
theorem Commutes.comp {S : UHom X Y} {T : UHom X' Y'} {U : UHom Z W} {f : X ⟶ X'} {g : Y ⟶ Y'}
    {f' : X' ⟶ Z} {g' : Y' ⟶ W} (h : S.Commutes T f g) (h' : T.Commutes U f' g') :
    S.Commutes U (f ≫ f') (g ≫ g') :=
  fun m x => (h' m (f.app m x)).trans (congrArg (g'.app m) (h m x))

/-- The square of two identities commutes. -/
theorem Commutes.id (S : UHom X Y) : S.Commutes S (𝟙 X) (𝟙 Y) :=
  fun _ _ => rfl

/-- The standard simplices of two universes. -/
def simplex (n : SimplexCategory) :
    UHom (SSet.stdSimplex.{a}.obj n) (SSet.stdSimplex.{b}.obj n) where
  app _ x := SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x)
  naturality _ _ := rfl

/-- The family on a product. -/
def tensor (S : UHom X Y) (T : UHom X' Y') : UHom (X ⊗ X') (Y ⊗ Y') where
  app m p := (S.app m p.1, T.app m p.2)
  naturality g p := Prod.ext (S.naturality g p.1) (T.naturality g p.2)

/-- The family between two constant simplicial sets of a map of their sets. -/
def ofMap {S : Type a} {S' : Type b} (φ : S → S') :
    UHom ((SimplicialObject.const (Type a)).obj S : SSet.{a})
      ((SimplicialObject.const (Type b)).obj S' : SSet.{b}) where
  app _ := φ
  naturality _ _ := rfl

/-- The inverse of a bijective family. -/
noncomputable def inv (S : UHom X Y) (h : ∀ m, Function.Bijective (S.app m)) : UHom Y X where
  app m := (Equiv.ofBijective _ (h m)).symm
  naturality {m m'} g y := (h m').1 ((Equiv.ofBijective_apply_symm_apply _ (h m') _).trans
    ((congrArg (Y.map g) (Equiv.ofBijective_apply_symm_apply _ (h m) y)).symm.trans
      (S.naturality g _).symm))

/-- A bijective family is a left inverse of its inverse. -/
theorem app_inv (S : UHom X Y) (h : ∀ m, Function.Bijective (S.app m)) (m : SimplexCategoryᵒᵖ)
    (y : Y.obj m) : S.app m ((S.inv h).app m y) = y :=
  Equiv.ofBijective_apply_symm_apply _ (h m) y

/-- The inverses of bijective families commute with the maps that the families commute with. -/
theorem Commutes.inv {S : UHom X Y} {T : UHom X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Commutes T f g) (hS : ∀ m, Function.Bijective (S.app m))
    (hT : ∀ m, Function.Bijective (T.app m)) : (S.inv hS).Commutes (T.inv hT) g f :=
  fun m y => (hT m).1 (by rw [app_inv, h, app_inv])

/-- The comparison of standard simplices is bijective. -/
theorem bijective_simplex (n : SimplexCategory) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((simplex.{a, b} n).app m) :=
  (SSet.stdSimplex.objEquiv.trans SSet.stdSimplex.objEquiv.symm).bijective

/-- A product of bijective families is bijective. -/
theorem bijective_tensor (S : UHom X Y) (T : UHom X' Y')
    (hS : ∀ m, Function.Bijective (S.app m)) (hT : ∀ m, Function.Bijective (T.app m))
    (m : SimplexCategoryᵒᵖ) : Function.Bijective ((S.tensor T).app m) :=
  (hS m).prodMap (hT m)

/-- The map between the sources and targets of two families that a map between their other ends
gives, the first family running backwards. -/
def conj (E : UHom A' A) (S : UHom X Y) (φ : A ⟶ X) : A' ⟶ Y where
  app m := ↾fun x => S.app m (φ.app m (E.app m x))
  naturality m m' g := by
    ext x
    change S.app m' (φ.app m' (E.app m' (A'.map g x))) = Y.map g (S.app m (φ.app m (E.app m x)))
    rw [E.naturality, NatTrans.naturality_apply φ g, S.naturality]

/-- Transport is natural in the source. -/
theorem comp_conj {E : UHom A' A} {F : UHom B' B} {k : B' ⟶ A'} {l : B ⟶ A}
    (h : F.Commutes E k l) (S : UHom X Y) (φ : A ⟶ X) :
    k ≫ E.conj S φ = F.conj S (l ≫ φ) := by
  ext m x
  exact congrArg (fun y => S.app m (φ.app m y)) (h m x)

/-- Transport is natural in the target. -/
theorem conj_comp (E : UHom A' A) {S : UHom X Y} {T : UHom X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Commutes T f g) (φ : A ⟶ X) : E.conj S φ ≫ g = E.conj T (φ ≫ f) := by
  ext m x
  exact (h m _).symm

/-- Transport along bijective families is bijective. -/
theorem bijective_conj (E : UHom A' A) (S : UHom X Y) (hE : ∀ m, Function.Bijective (E.app m))
    (hS : ∀ m, Function.Bijective (S.app m)) : Function.Bijective (E.conj (A := A) S) := by
  refine ⟨fun φ φ' h => ?_, fun ψ => ⟨(E.inv hE).conj (S.inv hS) ψ, ?_⟩⟩
  · ext m x
    obtain ⟨y, rfl⟩ := (hE m).2 x
    exact (hS m).1 (ConcreteCategory.congr_hom (congr_app h m) y)
  · ext m x
    change S.app m ((S.inv hS).app m (ψ.app m ((E.inv hE).app m (E.app m x)))) = ψ.app m x
    rw [app_inv]
    exact congrArg (ψ.app m) ((hE m).1 (E.app_inv hE m _))

/-- On maps out of a simplex transport is the family itself. -/
theorem yonedaEquiv_conj (S : UHom X Y) (n : SimplexCategory)
    (φ : SSet.stdSimplex.obj n ⟶ X) :
    SSet.yonedaEquiv ((simplex n).conj S φ) = S.app (op n) (SSet.yonedaEquiv φ) :=
  rfl

/-- A square from a simplex sends the simplex of one map to the simplex of the other. -/
theorem app_yonedaEquiv {S : UHom X Y} {n : SimplexCategory} {φ : SSet.stdSimplex.obj n ⟶ X}
    {ψ : SSet.stdSimplex.obj n ⟶ Y} (h : (simplex n).Commutes S φ ψ) :
    S.app (op n) (SSet.yonedaEquiv φ) = SSet.yonedaEquiv ψ :=
  h _ _

/-- The comparisons of simplices commute with the maps of simplices. -/
theorem commutes_simplex {n n' : SimplexCategory} (g : n ⟶ n') :
    (simplex.{a, b} n).Commutes (simplex n') (SSet.stdSimplex.map g) (SSet.stdSimplex.map g) :=
  fun _ _ => rfl

/-- The family on path spaces. -/
noncomputable def paths (S : UHom X Y) : UHom (pathSpace X) (pathSpace Y) where
  app m x := SSet.yonedaEquiv (curry (((simplex ⦋1⦌).tensor (simplex m.unop)).conj S
    (uncurry (SSet.yonedaEquiv.symm x))))
  naturality {m m'} g x := by
    obtain ⟨m⟩ := m
    obtain ⟨m'⟩ := m'
    obtain ⟨g, rfl⟩ : ∃ g' : m' ⟶ m, g'.op = g := ⟨g.unop, rfl⟩
    rw [← SSet.yonedaEquiv_symm_naturality_left, uncurry_natural_left,
      SSet.yonedaEquiv_naturality, ← curry_natural_left]
    refine congrArg (fun φ => SSet.yonedaEquiv (curry φ)) ?_
    exact (comp_conj (fun _ _ => rfl) _ _).symm

/-- On families of paths over a simplex the induced family is transport. -/
theorem paths_app_yonedaEquiv (S : UHom X Y) (n : SimplexCategory)
    (R : SSet.stdSimplex.obj n ⟶ pathSpace X) :
    S.paths.app (op n) (SSet.yonedaEquiv R) =
      SSet.yonedaEquiv (curry (((simplex ⦋1⦌).tensor (simplex n)).conj S (uncurry R))) := by
  change SSet.yonedaEquiv (curry (((simplex ⦋1⦌).tensor (simplex n)).conj S
    (uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv R))))) = _
  rw [Equiv.symm_apply_apply]

/-- The families on path spaces commute with the evaluations. -/
theorem commutes_ev (S : UHom X Y) (i : Fin 2) :
    S.paths.Commutes S (pathSpace.ev X i) (pathSpace.ev Y i) := by
  intro m x
  obtain ⟨m⟩ := m
  obtain ⟨R, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [paths_app_yonedaEquiv, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, pathSpace.comp_ev,
    pathSpace.comp_ev, uncurry_curry,
    comp_conj (F := simplex m) (l := pathSpace.incl _ i) (fun _ _ => rfl), yonedaEquiv_conj]

/-- Commuting squares induce commuting squares of path spaces. -/
theorem Commutes.paths {S : UHom X Y} {T : UHom X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : S.Commutes T f g) :
    S.paths.Commutes T.paths ((ihom Δ[1]).map f) ((ihom Δ[1]).map g) := by
  intro m x
  obtain ⟨m⟩ := m
  obtain ⟨R, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [paths_app_yonedaEquiv, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
    paths_app_yonedaEquiv, uncurry_natural_right, ← curry_natural_right, conj_comp _ h]

/-- The families on path spaces commute with the constant paths. -/
theorem commutes_const (S : UHom X Y) :
    S.Commutes S.paths (pathSpace.const X) (pathSpace.const Y) := by
  intro m x
  obtain ⟨m⟩ := m
  obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective x
  rw [← SSet.yonedaEquiv_comp, paths_app_yonedaEquiv, ← yonedaEquiv_conj,
    ← SSet.yonedaEquiv_comp]
  congr 1
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, pathSpace.const,
    pathSpace.const, uncurry_curry, uncurry_curry, whiskerLeft_snd, whiskerLeft_snd]
  exact (comp_conj (fun _ _ => rfl) _ _).symm

/-- The family on path spaces of a bijective family is bijective. -/
theorem bijective_paths (S : UHom X Y) (hS : ∀ m, Function.Bijective (S.app m))
    (m : SimplexCategoryᵒᵖ) : Function.Bijective (S.paths.app m) := by
  obtain ⟨m⟩ := m
  refine SSet.yonedaEquiv.bijective.comp (Function.Bijective.comp ?_
    (Function.Bijective.comp (bijective_conj _ S (bijective_tensor _ _ (bijective_simplex _)
      (bijective_simplex _)) hS) (Function.Bijective.comp ?_ SSet.yonedaEquiv.symm.bijective)))
  · exact ⟨curry_injective, fun ψ => ⟨uncurry ψ, curry_uncurry ψ⟩⟩
  · exact ⟨uncurry_injective, fun ψ => ⟨curry ψ, uncurry_curry ψ⟩⟩

/-- A family carries vertices of one path component to vertices of one path component. -/
theorem π₀_mk_eq (S : UHom X Y) {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌} (hx : S.app _ x = y)
    (hx' : S.app _ x' = y') (h : SSet.π₀.mk x = SSet.π₀.mk x') :
    SSet.π₀.mk y = SSet.π₀.mk y' := by
  subst hx hx'
  have key := congrArg (SSet.π₀.lift (fun z => SSet.π₀.mk (S.app _ z)) fun z z' e =>
    SSet.π₀.sound (SSet.Edge.mk (S.app _ e.edge)
      ((S.naturality _ _).symm.trans (congrArg _ e.src_eq))
      ((S.naturality _ _).symm.trans (congrArg _ e.tgt_eq)))) h
  rw [SSet.π₀.lift_mk, SSet.π₀.lift_mk] at key
  exact key

section FibreProduct

variable {X₀ Y₀ Z₀ X₁ Y₁ Z₁ : SSet.{a}} {X₀' Y₀' Z₀' X₁' Y₁' Z₁' : SSet.{b}}
  {f : X₀ ⟶ Z₀} {g : Y₀ ⟶ Z₀} {f' : X₀' ⟶ Z₀'} {g' : Y₀' ⟶ Z₀'}

/-- The simplex of the homotopy fibre product with three given components. -/
noncomputable def fibrePoint (f : X₀ ⟶ Z₀) (g : Y₀ ⟶ Z₀) {m : SimplexCategoryᵒᵖ}
    (x : X₀.obj m) (y : Y₀.obj m) (p : (pathSpace Z₀).obj m)
    (h₀ : f.app m x = (pathSpace.ev Z₀ 0).app m p)
    (h₁ : g.app m y = (pathSpace.ev Z₀ 1).app m p) : (hoPullback f g).obj m :=
  SSet.yonedaEquiv (hoPullback.mk (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm y)
    (SSet.yonedaEquiv.symm p)
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₀])
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁]))

/-- The first component of the simplex with given components. -/
theorem fst_fibrePoint {m : SimplexCategoryᵒᵖ} (x : X₀.obj m) (y : Y₀.obj m)
    (p : (pathSpace Z₀).obj m) (h₀ : f.app m x = (pathSpace.ev Z₀ 0).app m p)
    (h₁ : g.app m y = (pathSpace.ev Z₀ 1).app m p) :
    (hoPullback.fst f g).app m (fibrePoint f g x y p h₀ h₁) = x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg _ (hoPullback.mk_fst _ _ _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- The second component of the simplex with given components. -/
theorem snd_fibrePoint {m : SimplexCategoryᵒᵖ} (x : X₀.obj m) (y : Y₀.obj m)
    (p : (pathSpace Z₀).obj m) (h₀ : f.app m x = (pathSpace.ev Z₀ 0).app m p)
    (h₁ : g.app m y = (pathSpace.ev Z₀ 1).app m p) :
    (hoPullback.snd f g).app m (fibrePoint f g x y p h₀ h₁) = y :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg _ (hoPullback.mk_snd _ _ _ _ _)).trans (Equiv.apply_symm_apply _ _))

/-- The path component of the simplex with given components. -/
theorem path_fibrePoint {m : SimplexCategoryᵒᵖ} (x : X₀.obj m) (y : Y₀.obj m)
    (p : (pathSpace Z₀).obj m) (h₀ : f.app m x = (pathSpace.ev Z₀ 0).app m p)
    (h₁ : g.app m y = (pathSpace.ev Z₀ 1).app m p) :
    (hoPullback.path f g).app m (fibrePoint f g x y p h₀ h₁) = p :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg _ (hoPullback.mk_path _ _ _ _ _)).trans (Equiv.apply_symm_apply _ _))

variable {Sx : UHom X₀ X₀'} {Sy : UHom Y₀ Y₀'} {Sz : UHom Z₀ Z₀'}

/-- The family on homotopy fibre products. -/
noncomputable def fibreProduct (hf : Sx.Commutes Sz f f') (hg : Sy.Commutes Sz g g') :
    UHom (hoPullback f g) (hoPullback f' g') where
  app m s := fibrePoint f' g' (Sx.app m ((hoPullback.fst f g).app m s))
    (Sy.app m ((hoPullback.snd f g).app m s))
    (Sz.paths.app m ((hoPullback.path f g).app m s))
    (by
      rw [← hf, ← Sz.commutes_ev 0]
      exact congrArg (Sz.app m)
        (ConcreteCategory.congr_hom (congr_app (hoPullback.condition₀ f g) m) s))
    (by
      rw [← hg, ← Sz.commutes_ev 1]
      exact congrArg (Sz.app m)
        (ConcreteCategory.congr_hom (congr_app (hoPullback.condition₁ f g) m) s))
  naturality e s := by
    refine HigherCat.Bridge.hoPullback_simplex_ext f' g' ?_ ?_ ?_
    · rw [fst_fibrePoint, NatTrans.naturality_apply, Sx.naturality,
        NatTrans.naturality_apply, fst_fibrePoint]
    · rw [snd_fibrePoint, NatTrans.naturality_apply, Sy.naturality,
        NatTrans.naturality_apply, snd_fibrePoint]
    · rw [path_fibrePoint, NatTrans.naturality_apply, Sz.paths.naturality,
        NatTrans.naturality_apply, path_fibrePoint]

/-- The family on homotopy fibre products commutes with the first projections. -/
theorem commutes_fst (hf : Sx.Commutes Sz f f') (hg : Sy.Commutes Sz g g') :
    (fibreProduct hf hg).Commutes Sx (hoPullback.fst f g) (hoPullback.fst f' g') :=
  fun m s => by
    dsimp only [fibreProduct]
    rw [fst_fibrePoint]

/-- The family on homotopy fibre products commutes with the second projections. -/
theorem commutes_snd (hf : Sx.Commutes Sz f f') (hg : Sy.Commutes Sz g g') :
    (fibreProduct hf hg).Commutes Sy (hoPullback.snd f g) (hoPullback.snd f' g') :=
  fun m s => by
    dsimp only [fibreProduct]
    rw [snd_fibrePoint]

/-- The family on homotopy fibre products commutes with the path projections. -/
theorem commutes_path (hf : Sx.Commutes Sz f f') (hg : Sy.Commutes Sz g g') :
    (fibreProduct hf hg).Commutes Sz.paths (hoPullback.path f g) (hoPullback.path f' g') :=
  fun m s => by
    dsimp only [fibreProduct]
    rw [path_fibrePoint]

/-- A square of maps to two homotopy fibre products commutes as soon as it does after the three
projections. -/
theorem commutes_fibreProduct {P : SSet.{a}} {Q : SSet.{b}} {R : UHom P Q}
    {u : P ⟶ hoPullback f g} {v : Q ⟶ hoPullback f' g'} (hf : Sx.Commutes Sz f f')
    (hg : Sy.Commutes Sz g g')
    (h₁ : R.Commutes Sx (u ≫ hoPullback.fst f g) (v ≫ hoPullback.fst f' g'))
    (h₂ : R.Commutes Sy (u ≫ hoPullback.snd f g) (v ≫ hoPullback.snd f' g'))
    (h₃ : R.Commutes Sz.paths (u ≫ hoPullback.path f g) (v ≫ hoPullback.path f' g')) :
    R.Commutes (fibreProduct hf hg) u v := fun m x =>
  HigherCat.Bridge.hoPullback_simplex_ext f' g'
    (((commutes_fst hf hg m _).symm).trans (h₁ m x))
    (((commutes_snd hf hg m _).symm).trans (h₂ m x))
    (((commutes_path hf hg m _).symm).trans (h₃ m x))

/-- The families on homotopy fibre products commute with the comparison maps of squares. -/
theorem commutes_lift {P : SSet.{a}} {Q : SSet.{b}} {R : UHom P Q} {u : P ⟶ X₀} {v : P ⟶ Y₀}
    {u' : Q ⟶ X₀'} {v' : Q ⟶ Y₀'} (w : u ≫ f = v ≫ g) (w' : u' ≫ f' = v' ≫ g')
    (hf : Sx.Commutes Sz f f') (hg : Sy.Commutes Sz g g') (hu : R.Commutes Sx u u')
    (hv : R.Commutes Sy v v') :
    R.Commutes (fibreProduct hf hg) (hoPullback.lift w) (hoPullback.lift w') := by
  refine commutes_fibreProduct hf hg ?_ ?_ ?_
  · rw [hoPullback.lift_fst, hoPullback.lift_fst]
    exact hu
  · rw [hoPullback.lift_snd, hoPullback.lift_snd]
    exact hv
  · rw [hoPullback.lift_path, hoPullback.lift_path]
    exact hu.comp (hf.comp (commutes_const Sz))

/-- The families on homotopy fibre products commute with the maps induced by maps of cospans. -/
theorem commutes_map {Tx : UHom X₁ X₁'} {Ty : UHom Y₁ Y₁'} {Tz : UHom Z₁ Z₁'}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₁' : X₁' ⟶ Z₁'} {g₁' : Y₁' ⟶ Z₁'}
    {α : X₀ ⟶ X₁} {β : Y₀ ⟶ Y₁} {γ : Z₀ ⟶ Z₁} {α' : X₀' ⟶ X₁'} {β' : Y₀' ⟶ Y₁'}
    {γ' : Z₀' ⟶ Z₁'} (e : f ≫ γ = α ≫ f₁) (d : g ≫ γ = β ≫ g₁)
    (e' : f' ≫ γ' = α' ≫ f₁') (d' : g' ≫ γ' = β' ≫ g₁')
    (hf : Sx.Commutes Sz f f') (hg : Sy.Commutes Sz g g') (hf₁ : Tx.Commutes Tz f₁ f₁')
    (hg₁ : Ty.Commutes Tz g₁ g₁') (hα : Sx.Commutes Tx α α') (hβ : Sy.Commutes Ty β β')
    (hγ : Sz.Commutes Tz γ γ') :
    (fibreProduct hf hg).Commutes (fibreProduct hf₁ hg₁) (hoPullback.map α β γ e d)
      (hoPullback.map α' β' γ' e' d') := by
  refine commutes_fibreProduct hf₁ hg₁ ?_ ?_ ?_
  · rw [hoPullback.map_fst, hoPullback.map_fst]
    exact (commutes_fst hf hg).comp hα
  · rw [hoPullback.map_snd, hoPullback.map_snd]
    exact (commutes_snd hf hg).comp hβ
  · rw [hoPullback.map_path, hoPullback.map_path]
    exact (commutes_path hf hg).comp hγ.paths

/-- The family on homotopy fibre products of bijective families is bijective. -/
theorem bijective_fibreProduct (hf : Sx.Commutes Sz f f') (hg : Sy.Commutes Sz g g')
    (hx : ∀ m, Function.Bijective (Sx.app m)) (hy : ∀ m, Function.Bijective (Sy.app m))
    (hz : ∀ m, Function.Bijective (Sz.app m)) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fibreProduct hf hg).app m) := by
  refine ⟨fun s t h => HigherCat.Bridge.hoPullback_simplex_ext f g ?_ ?_ ?_, fun s => ?_⟩
  · exact (hx m).1 ((commutes_fst hf hg m s).trans
      ((congrArg _ h).trans (commutes_fst hf hg m t).symm))
  · exact (hy m).1 ((commutes_snd hf hg m s).trans
      ((congrArg _ h).trans (commutes_snd hf hg m t).symm))
  · exact (bijective_paths Sz hz m).1 ((commutes_path hf hg m s).trans
      ((congrArg _ h).trans (commutes_path hf hg m t).symm))
  · obtain ⟨x, hx'⟩ := (hx m).2 ((hoPullback.fst f' g').app m s)
    obtain ⟨y, hy'⟩ := (hy m).2 ((hoPullback.snd f' g').app m s)
    obtain ⟨p, hp⟩ := (bijective_paths Sz hz m).2 ((hoPullback.path f' g').app m s)
    have h₀ : f.app m x = (pathSpace.ev Z₀ 0).app m p := (hz m).1 (by
      rw [hf, Sz.commutes_ev 0, hx', hp]
      exact ConcreteCategory.congr_hom (congr_app (hoPullback.condition₀ f' g') m) s)
    have h₁ : g.app m y = (pathSpace.ev Z₀ 1).app m p := (hz m).1 (by
      rw [hg, Sz.commutes_ev 1, hy', hp]
      exact ConcreteCategory.congr_hom (congr_app (hoPullback.condition₁ f' g') m) s)
    refine ⟨fibrePoint f g x y p h₀ h₁, HigherCat.Bridge.hoPullback_simplex_ext f' g' ?_ ?_ ?_⟩
    · rw [← commutes_fst hf hg, fst_fibrePoint, hx']
    · rw [← commutes_snd hf hg, snd_fibrePoint, hy']
    · rw [← commutes_path hf hg, path_fibrePoint, hp]

end FibreProduct

end UHom

end BraidedDualizability.BrTensModel.Small
