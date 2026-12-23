import Canon.AlgebraicGeometry.Stack.BunG
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Yoneda

universe v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace AlgebraicGeometry

attribute [local instance] Over.grpObjMkPullbackSnd

variable {X S U G : Scheme.{u}} (p : X ⟶ S) (j : U ⟶ X) (pU : U ⟶ S)
  (f : G ⟶ S) [GrpObj (Over.mk f)]

/-- The restriction `Bun_G(X) → Bun_G(U)` along an open immersion `j : U ⟶ X` over `S`
(`j ≫ p = pU`): a functor sending `(T, P)` to `(T', P')`, lying over `Sch/S` by a natural
isomorphism `e : T' ≅ T`, under which the torsor `P'` over `U ×_S T'` is the pullback of `P` along
`j ×_S e : U ×_S T' → X ×_S T` by a `G`-equivariant map `ι : P' → P` over `j` (a cartesian square
of total spaces over these bases; `ι` intertwines the actions of `G ×_S U` and `G ×_S X`). The
maps `ι` are part of the data and natural in `(T, P)`, so that `functor` is the restriction on
morphisms as well as on objects.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
structure BunGRestriction [IsOpenImmersion j] (hj : j ≫ p = pU) where
  /-- `(T, P) ↦ (T', P|_{U ×_S T'})`. -/
  functor : BunG p f ⥤ BunG pU f
  /-- The restriction lies over `Sch/S`: `e : T' ≅ T`, naturally in `(T, P)`. -/
  overBase : functor ⋙ Bun.toBase ≅ Bun.toBase
  /-- The comparison map `ι : P' → P` of total spaces. -/
  ι (a : BunG p f) : (functor.obj a).torsor.tot.left ⟶ a.torsor.tot.left
  /-- `ι` lies over `j : U ⟶ X`. -/
  ι_w (a : BunG p f) : (functor.obj a).torsor.tot.hom ≫ j = ι a ≫ a.torsor.tot.hom
  /-- The restricted torsor is the pullback of `P` along `j ×_S e : U ×_S T' → X ×_S T` by `ι`. -/
  isPullback (a : BunG p f) :
    IsPullback (ι a) (functor.obj a).torsor.proj.left a.torsor.proj.left
      (pullback.map (functor.obj a).base.hom pU a.base.hom p (overBase.hom.app a).left j (𝟙 S)
        (by rw [Category.comp_id]; exact (Over.w (overBase.hom.app a)).symm)
        (by rw [Category.comp_id, hj]))
  /-- `ι` is equivariant along `G ×_S U → G ×_S X`. -/
  smul_ι (a : BunG p f) :
    (ModObj.smul (M := Over.mk (pullback.snd f pU)) (X := (functor.obj a).torsor.tot)).left ≫
        ι a =
      pullback.map _ _ _ _
        (pullback.map f pU f p (𝟙 G) j (𝟙 S) ((Category.comp_id f).trans (Category.id_comp f).symm)
          ((Category.comp_id pU).trans hj.symm)) (ι a) j
        (pullback.lift_snd _ _ _).symm (ι_w a) ≫
        (ModObj.smul (M := Over.mk (pullback.snd f p)) (X := a.torsor.tot)).left
  /-- `ι` is natural: the functor acts on morphisms by restriction. -/
  ι_naturality {a b : BunG p f} (g : a ⟶ b) :
    (functor.map g).tot.left ≫ ι b = ι a ≫ g.tot.left

/-- `LocSys_G(X; U) := LocSys_G(U) ×_{Bun_G(U)} Bun_G(X)`, local systems on `X` defined only over
the open `U`: the 2-fibre product of the forgetful functor `LocSys_G(U) → Bun_G(U)` and the
restriction `Bun_G(X) → Bun_G(U)`. An object is a local system `σ` on `U`, a `G`-bundle `P` on
`X`, and an isomorphism of the underlying bundle of `σ` with `P|_U`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §10.5.1 (p. 97).
Catalogue: rt-def-locsys-g-local-systems-x-defined-only-open-u. -/
abbrev LocSysOverOpen [IsOpenImmersion j] {hj : j ≫ p = pU} {L : Type*} [Category L]
    (forget : L ⥤ BunG pU f) (res : BunGRestriction p j pU f hj) : Type _ :=
  CategoricalPullback forget res.functor

end AlgebraicGeometry

namespace CategoryTheory

/-- Restriction of quasi-coherent sheaves to an open substack `ȷ : Y° ↪ Y` (for us the irreducible
locus `LS^irred_Ǧ ↪ LS_Ǧ`): a monoidal pullback `ȷ^* : QCoh(Y) ⥤ QCoh(Y°)` preserving
monomorphisms (`ȷ` flat) with a fully faithful right adjoint `ȷ_*`, so that `ȷ^* ȷ_* ≅ 𝟭`. This
excludes closed immersions but does not characterise open ones (a flat epimorphism such as
`Spec ℚ → Spec ℤ` satisfies it): that `ȷ` is open is the caller's obligation.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
See more: glc-i-construction-functor, §6.3.3, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus.
Catalogue: rt-con-restriction-e-xi-irreducible-locus. -/
structure OpenRestriction (QC QC' : Type*) [Category QC] [Category QC'] [MonoidalCategory QC]
    [MonoidalCategory QC'] where
  /-- The restriction `ȷ^*`. -/
  pull : QC ⥤ QC'
  /-- `ȷ^*` is monoidal: `ȷ^*(M ⊗ N) ≅ ȷ^*M ⊗ ȷ^*N`, `ȷ^*𝒪 ≅ 𝒪`. -/
  [monoidal : pull.Monoidal]
  /-- `ȷ^*` preserves monomorphisms (`ȷ` is flat); a closed immersion fails this. -/
  [preservesMono : pull.PreservesMonomorphisms]
  /-- The direct image `ȷ_*`. -/
  push : QC' ⥤ QC
  /-- `ȷ^* ⊣ ȷ_*`. -/
  adj : pull ⊣ push
  /-- `ȷ_*` is full. -/
  [full : push.Full]
  /-- `ȷ_*` is faithful. -/
  [faithful : push.Faithful]

attribute [instance] OpenRestriction.monoidal OpenRestriction.preservesMono OpenRestriction.full
  OpenRestriction.faithful

namespace OpenRestriction

variable {QC QC' : Type*} [Category QC] [Category QC'] [MonoidalCategory QC]
  [MonoidalCategory QC'] (ρ : OpenRestriction QC QC')

/-- `E^irred_ξ := ȷ^*(E_ξ)`, the restriction of a quasi-coherent sheaf `E_ξ` on `LS^Betti_Ǧ` to the
open substack `LS^{Betti,irred}_Ǧ` of irreducible local systems.
See more: glc-i-construction-functor, §6.3.3, unnumbered.
Catalogue: rt-con-restriction-e-xi-irreducible-locus. -/
def restrict (E : QC) : QC' := ρ.pull.obj E

/-- `A_{G,irred} := ȷ^*(A_G)`, the restriction of the algebra object `A_G` of `QCoh(LS_Ǧ)` to the
irreducible locus, an algebra object of `QCoh(LS^irred_Ǧ)` since `ȷ^*` is monoidal.
See more: glc-v-multiplicity-one, §1.3.4, unnumbered.
Catalogue: rt-def-g-irred-restriction-g-irreducible-locus. -/
def restrictMon (A : Mon QC) : Mon QC' := ρ.pull.mapMon.obj A

end OpenRestriction

namespace MonoidalCategory

open MonoidalLeftAction

variable (QC : Type*) {A : Type*} [Category.{v} QC] [Category.{v} A] [MonoidalCategory QC]
  [MonoidalLeftAction QC A]

/-- The functor `Q ↦ Hom(Q ⋆ F, G)` on `QC(Loc_Ǧ)ᵒᵖ`, for automorphic sheaves `F`, `G` and the
spectral action `⋆` of `QC(Loc_Ǧ)` on `Aut(Bun_G)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.8, p. 277, unnumbered.
Catalogue: rt-con-quasi-coherent-enrichment-hom-via-spectral-action. -/
def actionHomFunctor (F G : A) : QCᵒᵖ ⥤ Type v :=
  (actionRight QC F).op ⋙ yoneda.obj G

/-- The quasi-coherent enrichment `Hom(F, G) ∈ QC(Loc_Ǧ)` of the Hom-space of automorphic sheaves
`F`, `G`: the inner Hom for the spectral action, characterised by
`Hom(Q, Hom(F, G)) = Hom(Q ⋆ F, G)` naturally in `Q` (it exists when `F`, `G` are spectrally
decomposable).
See more: ben-zvi-sakellaridis-venkatesh-relative, §12.8, p. 277, unnumbered.
Catalogue: rt-con-quasi-coherent-enrichment-hom-via-spectral-action. -/
def actionInternalHom (F G : A) [(actionHomFunctor QC F G).IsRepresentable] : QC :=
  (actionHomFunctor QC F G).reprX

end MonoidalCategory

end CategoryTheory
