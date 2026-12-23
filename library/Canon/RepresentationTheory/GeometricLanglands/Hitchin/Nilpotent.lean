import Canon.AlgebraicGeometry.Stack.BunG.Higgs
import Canon.AlgebraicGeometry.Stack.BunG.Higgs.Cameral
import Canon.AlgebraicGeometry.Stack.BunG.Parabolic
import Canon.AlgebraicGeometry.Stack.BunG.Stability
import Canon.RepresentationTheory.GeometricLanglands.Global
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTowerLocal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The adjoint representation `𝔤` of `𝒢` over `X` (an `X`-scheme with the action `Ad`), the
nilpotent cone `𝒩 ↪ 𝔤`, and `0 ∈ 𝒩` fixed by `Ad`. That `𝔤 = Lie 𝒢` and that `𝒩` is the
zero scheme of the invariant polynomials are not checked.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
structure Bun.NilpotentConeDatum (𝒢 : Over X) [GrpObj 𝒢] where
  /-- The adjoint representation `𝔤`. -/ lie : Over X
  /-- The adjoint action `Ad` of `𝒢` on `𝔤`. -/
  [modObj : ModObj 𝒢 lie]
  /-- The nilpotent cone `𝒩`. -/ cone : Over X
  /-- `𝒩 ↪ 𝔤`. -/ incl : cone ⟶ lie
  mono_incl : Mono incl
  /-- The point `0 ∈ 𝒩`. -/ zero : 𝟙_ (Over X) ⟶ cone
  smul_zero : lift (𝟙 𝒢) (toUnit 𝒢 ≫ zero ≫ incl) ≫ ModObj.smul (M := 𝒢) (X := lie) =
    toUnit 𝒢 ≫ zero ≫ incl

attribute [instance] Bun.NilpotentConeDatum.modObj

variable {S : Scheme.{u}} (p : X ⟶ S) {𝒢 : Over X} [GrpObj 𝒢] (N : Bun.NilpotentConeDatum 𝒢)

/-- Nilpotence of a Higgs field: a point `(F, η)` of the stack of pairs with values in `𝔤`
(`η ∈ H^0(X_T, 𝔤_F)` a `𝒢`-equivariant map `F → 𝔤`) whose `η` factors through `𝒩 ↪ 𝔤`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
def Bun.IsNilpotentHiggs : ObjectProperty (Bun.WithEquivariantSection p 𝒢 N.lie) := fun a ↦
  ∃ ν : a.toBun.torsor.tot ⟶ N.cone, ν ≫ N.incl = a.sec

/-- `Nilp(G)` (genus one): a point over `T` is a `𝒢`-bundle `F` on `X ×_S T` with a nilpotent
Higgs field `η ∈ H^0(X_T, 𝔤_F)`, a `𝒢`-equivariant map `F → 𝔤` factoring through `𝒩`; the
full subcategory of the stack of pairs `Bun.WithEquivariantSection p 𝒢 𝔤` (maps of `Bun_𝒢`
carrying one Higgs field to the other) cut out by `Bun.IsNilpotentHiggs`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
abbrev Bun.NilpotentHiggs := (Bun.IsNilpotentHiggs p N).FullSubcategory

/-- The projection `Nilp(G) → Bun_G`, `(F, η) ↦ F`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
abbrev Bun.NilpotentHiggs.forget : Bun.NilpotentHiggs p N ⥤ Bun p 𝒢 :=
  (Bun.IsNilpotentHiggs p N).ι ⋙ Bun.WithEquivariantSection.forget

variable {p N}

attribute [local instance] Over.grpObjMkPullbackSnd

variable {R : CommRingCat.{u}} {q : X ⟶ Spec R} {P L : Over X} [GrpObj P] [GrpObj L]

variable (N) in
/-- `Nilp^ss(G) = Nilp ×_{Bun_G} Bun_G^ss`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
abbrev Bun.NilpSemistable (D : Bun.StabilityDatum q 𝒢) :=
  CategoricalPullback (Bun.NilpotentHiggs.forget q N) (ObjectProperty.ι D.IsSemistable)

variable (N) in
/-- `Nilp^{ss,d}(G) = Nilp ×_{Bun_G} Bun_G^{ss,d}`, where `Bun_G^{ss,d}` (semistable, with
`deg χ_*F = d(χ)` for every character `χ`) is the Shatz stratum of `G` itself.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
abbrev Bun.NilpSemistableDeg (D : Bun.StabilityDatum q 𝒢)
    (d : {χ : 𝒢 ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ) :=
  CategoricalPullback (Bun.NilpotentHiggs.forget q N)
    (ObjectProperty.ι (Bun.shatzStratum D (𝟙 𝒢) D (𝟙 𝒢) d))

variable (N) in
/-- `Nilp^d_P(G) = Nilp ×_{Bun_G} Shatz^d_P`, for `P ↪ G` with Levi quotient `π : P ↠ L`: a
`P`-bundle `F_P` in `Shatz^d_P` (`DG` and `D` are stability data of `G` and `L`), its induced
`G`-bundle `F_G`, and a nilpotent Higgs field on `F_G`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
abbrev Bun.NilpShatz (DG : Bun.StabilityDatum q 𝒢) (iP : P ⟶ 𝒢) [IsMonHom iP]
    (D : Bun.StabilityDatum q L) (π : P ⟶ L) [IsMonHom π]
    (d : {χ : P ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ) :=
  CategoricalPullback (Bun.NilpotentHiggs.forget q N)
    (ObjectProperty.ι (fun r : Bun.Induction q iP ↦
      Bun.shatzStratum DG iP D π d ((Bun.Induction.toSource q).obj r)) ⋙
      Bun.Induction.toTarget q)

/-- `𝔭 = Lie P` for `iP : P ↪ G` with Levi quotient `π : P ↠ L`: a `P`-module `𝔭` (`Ad`)
with `𝔭 ↪ 𝔤` (`d iP`), `P`-equivariant along `iP`, and `𝔭 → 𝔩` (`dπ`), `P`-equivariant along
`π`, both sending `0` to `0`, with `dπ` split by `𝔩 → 𝔭` (`ofL`, the derivative of a Levi
section `L ↪ P`; `P = L ⋉ U_P`). That `𝔭 = Lie P`, `toG = Lie iP` and `toL = Lie π` is not
checked (Mathlib has no Lie functor on group schemes): `toL` is split by the supplied `ofL`
and otherwise unchecked.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
structure Bun.ParabolicLieDatum (NG : Bun.NilpotentConeDatum 𝒢) (NL : Bun.NilpotentConeDatum L)
    (iP : P ⟶ 𝒢) (π : P ⟶ L) where
  /-- The Lie algebra `𝔭`. -/ lie : Over X
  /-- The adjoint action `Ad` of `P` on `𝔭`. -/
  [modObj : ModObj P lie]
  /-- `𝔭 ↪ 𝔤`. -/ toG : lie ⟶ NG.lie
  mono_toG : Mono toG
  smul_toG : ModObj.smul (M := P) (X := lie) ≫ toG =
    (iP ⊗ₘ toG) ≫ ModObj.smul (M := 𝒢) (X := NG.lie)
  /-- `dπ : 𝔭 → 𝔩`. -/ toL : lie ⟶ NL.lie
  smul_toL : ModObj.smul (M := P) (X := lie) ≫ toL =
    (π ⊗ₘ toL) ≫ ModObj.smul (M := L) (X := NL.lie)
  /-- `0 ∈ 𝔭`. -/ zero : 𝟙_ (Over X) ⟶ lie
  zero_toG : zero ≫ toG = NG.zero ≫ NG.incl
  zero_toL : zero ≫ toL = NL.zero ≫ NL.incl
  /-- `𝔩 → 𝔭`, the derivative of a Levi section `L ↪ P`. -/ ofL : NL.lie ⟶ lie
  /-- `dπ` is split by `ofL`: `𝔩 → 𝔭 → 𝔩` is the identity. -/
  ofL_toL : ofL ≫ toL = 𝟙 NL.lie

attribute [instance] Bun.ParabolicLieDatum.modObj

/-- The graph of `π : Nilp^d_P(G) → Nilp^{ss,d}(L)`, `(F, η) ↦ (F_L, η̄)`: `y ≅ π(x)`. That
is, `y`'s `L`-bundle is `F_P ×^P L` (a change of group `r` along `π`), and `η` restricted to
`F_P` takes values in `𝔭` (`ξ`) with image `η̄` in `𝔩`. `Λ` is the Lie datum of the same
`(iP, π)`; `d` is read on `L` through `π`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-d-p-nilp-ss-nilp-ss-d-projection. -/
def Bun.NilpShatzProjects {NG : Bun.NilpotentConeDatum 𝒢} {NL : Bun.NilpotentConeDatum L}
    {iP : P ⟶ 𝒢} [IsMonHom iP] {π : P ⟶ L} [IsMonHom π] (Λ : Bun.ParabolicLieDatum NG NL iP π)
    {DG : Bun.StabilityDatum q 𝒢} {D : Bun.StabilityDatum q L}
    {d : {χ : P ⟶ Over.mk (pullback.snd (torusScheme R ℤ ↘ Spec R) q) // IsMonHom χ} → ℤ}
    (x : Bun.NilpShatz NG DG iP D π d)
    (y : Bun.NilpSemistableDeg NL D fun χ ↦ letI := χ.2; d ⟨π ≫ χ.1, inferInstance⟩) : Prop :=
  ∃ (r : Bun.Induction q π)
    (e₁ : (⟨r.base, r.torsor⟩ : Bun q P) ≅ ⟨x.snd.obj.base, x.snd.obj.torsor⟩)
    (e₂ : (⟨r.base, r.induced⟩ : Bun q L) ≅ y.fst.obj.toBun) (ξ : r.torsor.tot ⟶ Λ.lie),
    ξ ≫ Λ.toG = Bun.Hom.tot e₁.hom ≫ x.snd.obj.map ≫ Bun.Hom.tot x.iso.inv ≫ x.fst.obj.sec ∧
    ξ ≫ Λ.toL = r.map ≫ Bun.Hom.tot e₂.hom ≫ y.fst.obj.sec

/-- A nilpotent conjugacy class `C ⊂ 𝒩` with a point `A ∈ C`: `C ↪ 𝒩` with the orbit map
`g ↦ Ad_g A` onto `C`. Reducedness and local closedness of `C` are not checked.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
structure Bun.NilpotentOrbit (N : Bun.NilpotentConeDatum 𝒢) where
  /-- The orbit `C`. -/ orbit : Over X
  /-- `C ↪ 𝒩`. -/ incl : orbit ⟶ N.cone
  mono_incl : Mono incl
  /-- The point `A ∈ C`. -/ rep : 𝟙_ (Over X) ⟶ orbit
  /-- The orbit map `g ↦ Ad_g A`. -/ orbitMap : 𝒢 ⟶ orbit
  orbitMap_incl : orbitMap ≫ incl ≫ N.incl =
    lift (𝟙 𝒢) (toUnit 𝒢 ≫ rep ≫ incl ≫ N.incl) ≫ ModObj.smul (M := 𝒢) (X := N.lie)
  surjective_orbitMap : Surjective orbitMap.left

/-- The centralizer `Z(A) ⊂ L` of `A ∈ C`: a subgroup scheme whose `W`-points are exactly the
`W`-points `g` of `L` with `Ad_g A = A`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
structure Bun.NilpotentOrbit.Centralizer (C : Bun.NilpotentOrbit N) where
  /-- The group scheme `Z(A)`. -/ grp : Over X
  /-- The group structure of `Z(A)`. -/
  [grpObj : GrpObj grp]
  /-- `Z(A) ↪ L`. -/ incl : grp ⟶ 𝒢
  [isMonHom : IsMonHom incl]
  mono_incl : Mono incl
  mem_iff : ∀ {W : Over X} (g : W ⟶ 𝒢), (∃ h : W ⟶ grp, h ≫ incl = g) ↔
    lift g (toUnit W ≫ C.rep ≫ C.incl ≫ N.incl) ≫ ModObj.smul (M := 𝒢) (X := N.lie) =
      toUnit W ≫ C.rep ≫ C.incl ≫ N.incl

attribute [instance] Bun.NilpotentOrbit.Centralizer.grpObj
  Bun.NilpotentOrbit.Centralizer.isMonHom

/-- `Nilp^ss_C(L) ⊂ Nilp^ss(L)`: the pairs `(F, η)` with `η(x) ∈ C` for all `x`, i.e. `η`
factors through `C`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
def Bun.NilpotentOrbit.locus (C : Bun.NilpotentOrbit N) (D : Bun.StabilityDatum q 𝒢) :
    ObjectProperty (Bun.NilpSemistable N D) := fun x ↦
  ∃ ζ : x.fst.obj.toBun.torsor.tot ⟶ C.orbit, ζ ≫ C.incl ≫ N.incl = x.fst.obj.sec

/-- The graph of `Nilp^ss_C(L) ↪ Bun_{Z(A)}`, `(F, η) ↦ F_Z = η⁻¹(A)`: `z` is a
`Z(A)`-reduction of `F` (a change of group along `Z(A) ↪ L`) on which `η` is constantly `A`.
See more: beilinson-drinfeld-hitchin, p. 54, prose.
Catalogue: rt-def-nilp-ss-c-embedding-bun-z. -/
def Bun.NilpotentOrbit.Centralizer.Reduces {C : Bun.NilpotentOrbit N} {D : Bun.StabilityDatum q 𝒢}
    (Z : C.Centralizer) (x : (C.locus D).FullSubcategory) (z : Bun q Z.grp) : Prop :=
  ∃ (r : Bun.Induction q Z.incl) (_ : (⟨r.base, r.torsor⟩ : Bun q Z.grp) ≅ z)
    (e : (⟨r.base, r.induced⟩ : Bun q 𝒢) ≅ x.obj.fst.obj.toBun),
    r.map ≫ Bun.Hom.tot e.hom ≫ x.obj.fst.obj.sec = toUnit _ ≫ C.rep ≫ C.incl ≫ N.incl

end AlgebraicGeometry
