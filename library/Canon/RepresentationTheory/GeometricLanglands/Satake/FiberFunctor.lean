import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

universe w v u

open CategoryTheory Limits Opposite

namespace SheafOfModules

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {T : C} (hT : IsTerminal T)

/-- Multiplication by a global section `s ∈ Γ(X, D)` on a sheaf of `D`-modules `V`, as an
endomorphism of the underlying abelian sheaf (`m ↦ s|_U · m` on `U`); a ring map
`Γ(X, D) → End(V)`.
See more: milicic-localization-book, §1, unnumbered (p. 21, prose).
Catalogue: rt-con-cohomology-functors-h-i-m-m. -/
noncomputable def sectionSMul (M : SheafOfModules.{v} R) :
    R.obj.obj (op T) →+* End ((toSheaf R).obj M) where
  toFun s := ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom
        (DistribSMul.toAddMonoidHom (M.val.obj U) (R.obj.map (hT.from U.unop).op s))
      naturality U V f := AddCommGrpCat.ext fun (m : M.val.obj U) => by
        change (R.obj.map (hT.from V.unop).op s) • M.val.map f m =
          M.val.map f ((R.obj.map (hT.from U.unop).op s) • m)
        rw [PresheafOfModules.map_smul, ← RingCat.comp_apply, ← R.obj.map_comp]
        exact congrArg (fun g => (R.obj.map g).hom s • M.val.map f m)
          (Quiver.Hom.unop_inj (hT.hom_ext _ _)) }
  map_one' := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    AddCommGrpCat.ext fun (m : M.val.obj U) => by
      change (R.obj.map (hT.from U.unop).op).hom 1 • m = m
      rw [map_one, one_smul]))
  map_mul' s t := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    AddCommGrpCat.ext fun (m : M.val.obj U) => by
      change (R.obj.map (hT.from U.unop).op).hom (s * t) • m =
        (R.obj.map (hT.from U.unop).op).hom s • (R.obj.map (hT.from U.unop).op).hom t • m
      rw [map_mul, mul_smul]))
  map_zero' := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    AddCommGrpCat.ext fun (m : M.val.obj U) => by
      change (R.obj.map (hT.from U.unop).op).hom 0 • m = 0
      rw [map_zero, zero_smul]))
  map_add' s t := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    AddCommGrpCat.ext fun (m : M.val.obj U) => by
      change (R.obj.map (hT.from U.unop).op).hom (s + t) • m =
        (R.obj.map (hT.from U.unop).op).hom s • m + (R.obj.map (hT.from U.unop).op).hom t • m
      rw [map_add, add_smul]))

variable [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- The `Γ(X, D)`-module `H^i(X, V)`: `s` acts by `H^i` of multiplication by `s`.
See more: milicic-localization-book, §1, unnumbered (p. 21, prose).
Catalogue: rt-con-cohomology-functors-h-i-m-m. -/
@[instance_reducible]
noncomputable def cohomologyModule (M : SheafOfModules.{v} R) (i : ℕ) :
    Module (R.obj.obj (op T)) (Sheaf.H ((toSheaf R).obj M) i) :=
  letI : SMul (R.obj.obj (op T)) (Sheaf.H ((toSheaf R).obj M) i) :=
    ⟨fun s x => Sheaf.H.map (sectionSMul hT M s) i x⟩
  Module.ofMinimalAxioms (fun s => map_add (Sheaf.H.map (sectionSMul hT M s) i))
    (fun s t x => by
      change Sheaf.H.map (sectionSMul hT M (s + t)) i x =
        Sheaf.H.map (sectionSMul hT M s) i x + Sheaf.H.map (sectionSMul hT M t) i x
      rw [map_add, Sheaf.H.map_add_apply])
    (fun s t x => by
      change Sheaf.H.map (sectionSMul hT M (s * t)) i x =
        Sheaf.H.map (sectionSMul hT M s) i (Sheaf.H.map (sectionSMul hT M t) i x)
      rw [map_mul, End.mul_def, Sheaf.H.map_comp_apply])
    (fun x => by
      change Sheaf.H.map (sectionSMul hT M 1) i x = x
      rw [map_one]; exact Sheaf.H.map_id_apply x)

variable {A : Type*} [Ring A]

/-- The cohomology functors `H^i(X, -) : M(D) → M(A)`: `V ↦ H^i(X, V)`, an `A`-module through
`φ : A → Γ(X, D)` (Miličić: `D = D_λ`, `A = U_θ`, `θ = W·λ`).
See more: milicic-localization-book, §1, unnumbered (p. 21, prose).
Catalogue: rt-con-cohomology-functors-h-i-m-m. -/
noncomputable def cohomology (φ : A →+* R.obj.obj (op T)) (i : ℕ) :
    SheafOfModules.{v} R ⥤ ModuleCat.{w} A where
  obj M := letI := cohomologyModule hT M i
    letI := Module.compHom (Sheaf.H ((toSheaf R).obj M) i) φ
    ModuleCat.of A (Sheaf.H ((toSheaf R).obj M) i)
  map {M N} f :=
    letI := cohomologyModule hT M i
    letI := cohomologyModule hT N i
    letI := Module.compHom (Sheaf.H ((toSheaf R).obj M) i) φ
    letI := Module.compHom (Sheaf.H ((toSheaf R).obj N) i) φ
    ModuleCat.ofHom
      { toFun := Sheaf.H.map ((toSheaf R).map f) i
        map_add' := map_add _
        map_smul' a x := by
          change Sheaf.H.map ((toSheaf R).map f) i (Sheaf.H.map (sectionSMul hT M (φ a)) i x) =
            Sheaf.H.map (sectionSMul hT N (φ a)) i (Sheaf.H.map ((toSheaf R).map f) i x)
          rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply]
          refine congrArg (fun g => Sheaf.H.map g i x) (ObjectProperty.hom_ext _
            (NatTrans.ext (funext fun U => AddCommGrpCat.ext fun (m : M.val.obj U) => ?_)))
          change (f.val.app U).hom ((R.obj.map (hT.from U.unop).op).hom (φ a) • m) =
            (R.obj.map (hT.from U.unop).op).hom (φ a) • (f.val.app U).hom m
          exact (f.val.app U).hom.map_smul _ m }
  map_id M := by
    let _ := cohomologyModule hT M i
    let _ := Module.compHom (Sheaf.H ((toSheaf R).obj M) i) φ
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (congrArg (fun g => Sheaf.H.map g i x) ((toSheaf R).map_id M)).trans
        (Sheaf.H.map_id_apply x))
  map_comp {M N L} f g := by
    let _ := cohomologyModule hT M i
    let _ := cohomologyModule hT L i
    let _ := Module.compHom (Sheaf.H ((toSheaf R).obj M) i) φ
    let _ := Module.compHom (Sheaf.H ((toSheaf R).obj L) i) φ
    exact ModuleCat.hom_ext (LinearMap.ext fun x =>
      (congrArg (fun e => Sheaf.H.map e i x) ((toSheaf R).map_comp f g)).trans
        (Sheaf.H.map_comp_apply _ _ x))

end SheafOfModules
