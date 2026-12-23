import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.GradedObject

universe w v₁ u₁ u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

variable {F} {K L Y X Z : C} [GrpObj K] [RightActObj K L] [ModObj K Y]
  {d : ComplementaryLemmas.BalancedQuotient K L Y X Z} {perv : ObjectProperty (F.D Y)} in
/-- The action of the algebraic representations of the Langlands dual group `^LG`, `Hd` its ring of
regular functions, on the D-modules on `Bun_G × X`: `(M, V) ↦ M ∗ V = m_!(M ⊠~ S(V))`. Here
`M ⊠~ S(V)` is the twisted product on the Hecke stack `Z = M∧ ×^K Gr`, for the `K`-torsor
`M∧ ⟶ Bun_G × X = X`, `m : Z ⟶ X` is the modification map, and `V ↦ S(V)` is geometric Satake.
See more: beilinson-drinfeld-hitchin, §5.4.1, unnumbered (p. 217).
Catalogue: rt-con-hecke-action-d-modules-bun-g. -/
def globalHeckeAction [ComplementaryLemmas.ShriekSheafFormalism.IsCoherent F] {k Hd : Type*} [Field k]
    [CommRing Hd] [HopfAlgebra k Hd] (T : F.TwistedProduct d perv) {m : Z ⟶ X}
    (hm : F.compactifiable m) (S : FDComod k Hd ⥤ F.CategoricalHecke K perv) :
    F.D X × FDComod k Hd ⥤ F.D X :=
  heckeAction T hm S

/-- The commuting action `⊗` of `Vect∇(X)` on `D(Bun_G × X)`, `(M, E) ↦ M ⊗ p^*E`, for the
projection `p : Bun_G × X ⟶ X` to the curve. It is defined for every `E ∈ D(X)`.
See more: beilinson-drinfeld-hitchin, §5.4.1, unnumbered (p. 217).
Catalogue: rt-con-hecke-action-d-modules-bun-g. -/
def curveTensorAction {X Xc : C} (p : X ⟶ Xc) : F.D X × F.D Xc ⥤ F.D X :=
  (𝟭 _).prod (F.pull p) ⋙ tensor (F.D X)

/-- `δ_{1,QLisse} = ι_A^R(δ_1) ∈ QLisse(A)`, where `δ_1 = 0_!(𝟙)` is the delta sheaf at the unit
of `A` and `ι_A^R` is the right adjoint of the inclusion `ι_A : QLisse(A) ⥤ Shv(A)`.
See more: agkrrv-restricted-variation, §23.3.6 (p. 247).
Catalogue: rt-con-object-1-qlisse-convolution-formula-r. -/
def deltaOneQLisse (F : ShriekSheafFormalism.{w} C) (A : C) [AddMonObj A]
    (lisse : ObjectProperty (F.D A)) [lisse.ι.IsLeftAdjoint] : lisse.FullSubcategory :=
  lisse.ι.rightAdjoint.obj ((F.pushShriek (AddMonObj.zero : 𝟙_ C ⟶ A)).obj (𝟙_ (F.D (𝟙_ C))))

variable {B : C}

/-- The parity-`ε` part `j_{ε!}j_ε^*M` of `M ∈ D(B)`: the restriction of `M` to the union
`j_ε : B^ε ⟶ B` of the components of parity `ε`, extended by zero.
See more: beilinson-drinfeld-hitchin, §5.4.6, Remark (i) (p. 219).
Catalogue: rt-con-superization-m-d-module-bun-g. -/
def parityPart (Bε : ZMod 2 → C) (j : ∀ ε, Bε ε ⟶ B) (ε : ZMod 2) : F.D B ⥤ F.D B :=
  F.pull (j ε) ⋙ F.pushShriek (j ε)

/-- The superization `M ↦ M^♮` of D-modules on `B = Bun_G`, with parity components
`j_ε : B^ε ⟶ B`: `M` regarded as a super object of `M(B)^ε = M(B) ⊗ Vect^ε` whose degree-`ε` part
is its part on the components of parity `ε`.
See more: beilinson-drinfeld-hitchin, §5.4.6, Remark (i) (p. 219).
Catalogue: rt-con-superization-m-d-module-bun-g. -/
def superization (Bε : ZMod 2 → C) (j : ∀ ε, Bε ε ⟶ B) : F.D B ⥤ GradedObject (ZMod 2) (F.D B) :=
  Functor.pi' fun ε => F.parityPart Bε j ε

/-- `M(B)^♮ ⊆ M(B)^ε`: the super objects `N` whose degree-`ε` part is supported on the components
`j_ε : B^ε ⟶ B` of parity `ε`, `j_{ε!}j_ε^* N_ε ≅ N_ε`.
See more: beilinson-drinfeld-hitchin, §5.4.6, Remark (i) (p. 219).
Catalogue: rt-con-superization-m-d-module-bun-g. -/
def IsParitySupported (Bε : ZMod 2 → C) (j : ∀ ε, Bε ε ⟶ B) :
    ObjectProperty (GradedObject (ZMod 2) (F.D B)) :=
  fun N => ∀ ε, Nonempty ((F.parityPart Bε j ε).obj (N ε) ≅ N ε)

section OfParity

variable (F : ShriekSheafFormalism.{w} (Type u)) {B : Type u}

/-- `parityPart` on a set of points `B` with a parity `par : B → ZMod 2`, for the components
`B^ε = {b | par b = ε}` and their inclusions.
See more: beilinson-drinfeld-hitchin, §5.4.6, Remark (i) (p. 219).
Catalogue: rt-con-superization-m-d-module-bun-g. -/
abbrev parityPartOfParity (par : B → ZMod 2) (ε : ZMod 2) : F.D B ⥤ F.D B :=
  F.parityPart (fun ε => {b // par b = ε}) (fun _ => TypeCat.ofHom Subtype.val) ε

/-- `superization` on a set of points `B` with a parity `par : B → ZMod 2`, for the components
`B^ε = {b | par b = ε}` and their inclusions.
See more: beilinson-drinfeld-hitchin, §5.4.6, Remark (i) (p. 219).
Catalogue: rt-con-superization-m-d-module-bun-g. -/
abbrev superizationOfParity (par : B → ZMod 2) : F.D B ⥤ GradedObject (ZMod 2) (F.D B) :=
  F.superization (fun ε => {b // par b = ε}) (fun _ => TypeCat.ofHom Subtype.val)

/-- `IsParitySupported` on a set of points `B` with a parity `par : B → ZMod 2`, for the
components `B^ε = {b | par b = ε}` and their inclusions.
See more: beilinson-drinfeld-hitchin, §5.4.6, Remark (i) (p. 219).
Catalogue: rt-con-superization-m-d-module-bun-g. -/
abbrev IsParitySupportedOfParity (par : B → ZMod 2) :
    ObjectProperty (GradedObject (ZMod 2) (F.D B)) :=
  F.IsParitySupported (fun ε => {b // par b = ε}) (fun _ => TypeCat.ofHom Subtype.val)

end OfParity

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory.ActionCategory

variable {M : Type*} [Group M] {R : Type u} [MulAction M R]

/-- The embedding `pt/Stab_M(σ) ↪ Maps(Rep(M), H) = Maps(Rep(M), H)^rigid / M` on `e`-points. It
sends the one-object groupoid of the stabilizer `Stab_M(σ)` (`MulAction.stabilizer`) of a lift
`σ ∈ Maps^rigid` to the action groupoid, with `★ ↦ σ` and `g ↦ (g : σ ⟶ g • σ = σ)`.
See more: agkrrv-restricted-variation, §3.2.4, unnumbered (p. 44).
Catalogue: rt-con-stabilizer-irreducible-point-locally-closed-embedding. -/
def stabilizerInclusion (σ : R) : SingleObj (MulAction.stabilizer M σ) ⥤ ActionCategory M R where
  obj _ := (σ : ActionCategory M R)
  map g := ⟨g.1, g.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryTheory.ActionCategory
