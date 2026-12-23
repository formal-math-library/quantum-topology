import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Sheaves.SheafOfFunctions
import Mathlib.Topology.Sheaves.Skyscraper

universe u v

open CategoryTheory Limits TopologicalSpace Opposite

namespace TopCat

variable (X : TopCat.{u})

/-- The constant sheaf on `X` defined by an abelian group `Γ`: the sheaf of abelian groups
`U ↦ C(U, Γ)` of continuous maps into `Γ` with the discrete topology (equivalently, locally
constant maps), with restriction of functions. When `π₀(U)` is discrete its sections are
`Γ^{π₀(U)}`; its sections over `∅` are `0`.
Original citation: Milne, Lectures on Étale Cohomology, p. 9-10.
See more: Stacks Project, Tag 006W; Ducros, Étale cohomology of schemes and analytic spaces,
arXiv:1101.0683
Catalogue: nt-con-constant-sheaf. -/
noncomputable def constantSheafOfDiscrete (Γ : Type u) [AddCommGroup Γ] :
    X.Sheaf AddCommGrpCat.{u} :=
  letI : TopologicalSpace Γ := ⊥
  haveI : DiscreteTopology Γ := ⟨rfl⟩
  let P : X.Presheaf AddCommGrpCat.{u} :=
    { obj := fun U => AddCommGrpCat.of C(U.unop, Γ)
      map := fun i => AddCommGrpCat.ofHom
        (ContinuousMap.compAddMonoidHom' ((Opens.toTopCat X).map i.unop).hom) }
  ⟨P, (Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) P).mpr <|
    Presheaf.isSheaf_of_iso
      (NatIso.ofComponents (fun U => Equiv.toIso
        { toFun := fun (f : (Opens.toTopCat X).obj U.unop ⟶ TopCat.of Γ) => (f.hom : C(U.unop, Γ))
          invFun := fun g => TopCat.ofHom g
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }) (fun _ => rfl))
      (sheafToTop (X := X) (TopCat.of Γ)).property⟩

namespace Presheaf

variable {X}

/-- The sheaf `P♭` built from the stalks of a presheaf `P` of abelian groups: its sections over
`U` are the families `(s_x)_{x ∈ U}` with `s_x ∈ P_x` and no compatibility condition, restriction
forgetting the points outside the smaller open. It is the product `∏_x (P_x)_x` of the skyscraper
sheaves at the points of `X` with values the stalks; `s ↦ (s_x)_x` is the natural map `P → P♭`.
Original citation: Milne, Lectures on Étale Cohomology, p. 55.
See more: Stacks Project, Tag 006X and Sheaves on Spaces, §6.17.
Catalogue: nt-con-the-sheaf-p-built-from-the-stalks-of-a-presheaf. -/
noncomputable def stalkProductSheaf (P : X.Presheaf AddCommGrpCat.{u}) :
    X.Sheaf AddCommGrpCat.{u} :=
  let Q : X.Presheaf AddCommGrpCat.{u} :=
    { obj := fun U => AddCommGrpCat.of ((x : U.unop) → P.stalk x)
      map := fun i => AddCommGrpCat.ofHom
        { toFun := fun s y => s ⟨y.1, i.unop.le y.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl } }
  ⟨Q, (isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) Q).mpr <|
    isSheaf_of_iso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
      (toTypes_isSheaf X fun x => P.stalk x)⟩

/-- The natural map `P → P♭` from a presheaf `P` of abelian groups to the sheaf built from its
stalks: over `U` it sends a section `s ∈ P(U)` to the family of its germs `(s_x)_{x ∈ U}`. It
satisfies condition (a) of Milne's Lemma 7.12, and the sheafification of `P` is its image.
Original citation: Milne, Lectures on Étale Cohomology, p. 55.
See more: Stacks Project, Tag 006X; Nicolaescu, Lectures on the Geometry of Manifolds.
Catalogue: nt-con-the-sheaf-p-built-from-the-stalks-of-a-presheaf. -/
noncomputable def toStalkProductSheaf (P : X.Presheaf AddCommGrpCat.{u}) :
    P ⟶ (stalkProductSheaf P).presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s x => P.germ U.unop x.1 x.2 s
      map_zero' := funext fun x => map_zero (P.germ U.unop x.1 x.2).hom
      map_add' := fun s t => funext fun x => map_add (P.germ U.unop x.1 x.2).hom s t }
  naturality U V i := by
    ext s
    funext y
    exact P.germ_res_apply i.unop y.1 y.2 s

variable {C : Type v} [Category.{u} C] [HasColimits C]

/-- The support of a presheaf `F` on `X`: the set of points `x` whose stalk `F_x` is not zero.
A sheaf `F` has support in a subset `Y ⊆ X` when `F_x = 0` for every `x ∉ Y`, that is
`F.stalkSupport ⊆ Y`. The support need not be closed.
Original citation: Milne, Lectures on Étale Cohomology, p. 63.
See more: Stacks Project, Tag 01AT.
Catalogue: nt-def-support-of-a-sheaf. -/
def stalkSupport (F : X.Presheaf C) : Set X :=
  {x | ¬IsZero (F.stalk x)}

end Presheaf

namespace Sheaf

variable {X} {C : Type v} [Category.{u} C] [HasColimits C]

/-- A sheaf `F` on `X` is a skyscraper sheaf if its stalk `F_x` is zero except at finitely many
points `x`, i.e. its support is finite. The zero sheaf is a skyscraper sheaf.
Original citation: Milne, Lectures on Étale Cohomology, §6.
See more: Stacks Project, Tag 009A.
Catalogue: nt-def-skyscraper-sheaf. -/
def IsSkyscraper (F : X.Sheaf C) : Prop :=
  F.presheaf.stalkSupport.Finite

/-- The closed support of a sheaf `F` on `X` (Miličić's `supp(F)`): the complement of the largest
open set `U` with `F|U = 0`, i.e. of the union of the opens on which every stalk of `F` is zero.
It is closed, and it is the closure of `F.presheaf.stalkSupport`.
See more: Miličić, Lectures on algebraic theory of D-modules, §1, unnumbered, p. 78.
Catalogue: nt-def-support-of-a-sheaf. -/
def closedSupport (F : X.Sheaf C) : Set X :=
  (⋃ (U : Opens X) (_ : ∀ x ∈ U, IsZero (F.presheaf.stalk x)), (U : Set X))ᶜ

end Sheaf

end TopCat
