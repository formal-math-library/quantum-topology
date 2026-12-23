import Canon.RepresentationTheory.GeometricLanglands.Averaging.Basic
import Canon.RepresentationTheory.GeometricLanglands.Satake.Action
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Opposite
import Mathlib.CategoryTheory.Products.Basic

universe w' w v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction

namespace ComplementaryLemmas.WeakInvariants

open MonoidalLeftAction

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] {𝒯 : Type u₂} [Category.{v₂} 𝒯]
  {C : Type u₃} [Category.{v₃} C] [MonoidalLeftAction 𝒜 𝒯] [MonoidalLeftAction 𝒜 C]
  [Preadditive C] [∀ a : 𝒜, ((curriedAction 𝒜 C).obj a).Additive]

/-- The morphisms `F ⟶ G` of weak invariants, as a subgroup of the natural transformations: those
that commute with the linear structures `μₗ`. -/
def homAddSubgroup (F G : WeakInvariants 𝒜 𝒯 C) : AddSubgroup (F.functor ⟶ G.functor) where
  carrier := {τ | ∀ (a : 𝒜) (t : 𝒯),
    a ⊴ₗ τ.app t ≫ μₗ G.functor a t = μₗ F.functor a t ≫ τ.app (a ⊙ₗ t)}
  add_mem' {τ σ} hτ hσ a t := by
    rw [NatTrans.app_add, NatTrans.app_add, Preadditive.comp_add, ← hτ, ← hσ,
      ← Preadditive.add_comp]
    exact congrArg (· ≫ _) ((curriedAction 𝒜 C).obj a).map_add
  zero_mem' a t := by
    rw [NatTrans.app_zero, NatTrans.app_zero, comp_zero]
    exact (congrArg (· ≫ _) (((curriedAction 𝒜 C).obj a).map_zero _ _)).trans zero_comp
  neg_mem' {τ} hτ a t := by
    rw [NatTrans.app_neg, NatTrans.app_neg, Preadditive.comp_neg, ← hτ, ← Preadditive.neg_comp]
    exact congrArg (· ≫ _) ((curriedAction 𝒜 C).obj a).map_neg

/-- A morphism of weak invariants is the same as an element of `homAddSubgroup`. -/
def homEquiv (F G : WeakInvariants 𝒜 𝒯 C) : (F ⟶ G) ≃ homAddSubgroup F G where
  toFun f := ⟨f.τ, f.comm⟩
  invFun τ := ⟨τ.1, τ.2⟩

/-- Morphisms of weak invariants are added as natural transformations, when the acting category
acts by additive functors. -/
instance : Preadditive (WeakInvariants 𝒜 𝒯 C) where
  homGroup F G := (homEquiv F G).addCommGroup
  add_comp _ _ _ _ _ _ := WeakInvariants.Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := WeakInvariants.Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

/-- Morphisms of weak invariants are multiplied by scalars as natural transformations, when the
acting category acts by linear functors. -/
instance (k : Type w') [Semiring k] [Linear k C] [∀ a : 𝒜, ((curriedAction 𝒜 C).obj a).Linear k] :
    Linear k (WeakInvariants 𝒜 𝒯 C) where
  homModule F G :=
    { smul r f := ⟨r • f.τ, fun a t => by
        rw [NatTrans.app_smul, NatTrans.app_smul, Linear.comp_smul, ← f.comm, ← Linear.smul_comp]
        exact congrArg (· ≫ _) (((curriedAction 𝒜 C).obj a).map_smul r _)⟩
      one_smul _ := WeakInvariants.Hom.ext (one_smul _ _)
      mul_smul _ _ _ := WeakInvariants.Hom.ext (mul_smul _ _ _)
      smul_zero _ := WeakInvariants.Hom.ext (smul_zero _)
      smul_add _ _ _ := WeakInvariants.Hom.ext (smul_add _ _ _)
      add_smul _ _ _ := WeakInvariants.Hom.ext (add_smul _ _ _)
      zero_smul _ := WeakInvariants.Hom.ext (zero_smul _ _) }
  smul_comp _ _ _ _ _ _ := WeakInvariants.Hom.ext (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := WeakInvariants.Hom.ext (Linear.comp_smul _ _ _ _ _ _)

end ComplementaryLemmas.WeakInvariants

namespace CategoryTheory.MonoidalCategory

variable (𝒬 : Type u₂) [Category.{v₂} 𝒬] [MonoidalCategory 𝒬] (𝒯 : Type u₃) [Category.{v₃} 𝒯]
  (𝒞 : Type u₄) [Category.{v₄} 𝒞] [MonoidalLeftAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒯]
  [MonoidalLeftAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒞]

/-- `IndCoh*(Hecke^{spec,loc}_H) = IndCoh*(L_∇(H))^{L⁺_∇(H) × L⁺_∇(H)}` (E.3): the bi-invariants of
`𝒞 = IndCoh*(L_∇(H))` for the two-sided action of `𝒬 = QCoh(L⁺_∇(H))`, taken as one action of
`𝒬 × 𝒬ᴹᵒᵖ`, `(q, q') ⊙ c = q ⊙ c ⊙ q'` (so the left and right actions commute), i.e. the functors
`F : 𝒯 ⥤ 𝒞` from the trivial bimodule `𝒯 = Vect` that are `(𝒬 × 𝒬ᴹᵒᵖ)`-linear: the weak
invariants `WeakInvariants (𝒬 × 𝒬ᴹᵒᵖ) 𝒯 𝒞`, with their category.
See more: glc-ii-kac-moody-fle, §E.2.5, formula (E.3).
Catalogue: rt-con-indcoh-local-spectral-hecke-stack-via-bi-invariants-loop-gro. -/
abbrev BiInvariants : Type _ := WeakInvariants (𝒬 × 𝒬ᴹᵒᵖ) 𝒯 𝒞

namespace BiInvariants

variable {𝒬 𝒯 𝒞}

/-- A morphism of bi-invariants: a natural transformation commuting with `μₗ`, i.e. a morphism
of weak invariants for `𝒬 × 𝒬ᴹᵒᵖ`.
See more: glc-ii-kac-moody-fle, §E.2.5, formula (E.3).
Catalogue: rt-con-indcoh-local-spectral-hecke-stack-via-bi-invariants-loop-gro. -/
abbrev Hom (M N : BiInvariants 𝒬 𝒯 𝒞) : Type _ := WeakInvariants.Hom M N

variable (𝒬 𝒯 𝒞) (k : Type w') [CommRing k] [Preadditive 𝒞] [Linear k 𝒞]
  [∀ q : 𝒬 × 𝒬ᴹᵒᵖ, ((MonoidalLeftAction.curriedAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒞).obj q).Additive]
  [∀ q : 𝒬 × 𝒬ᴹᵒᵖ, ((MonoidalLeftAction.curriedAction (𝒬 × 𝒬ᴹᵒᵖ) 𝒞).obj q).Linear k]
  (𝒱 : Type u₅) [Category.{v₅} 𝒱] [Preadditive 𝒱] [Linear k 𝒱]

/-- The continuous `k`-linear functors `Φ : IndCoh*(Hecke^{spec,loc}_H) ⥤ 𝒱`: those that are
additive and `k`-linear on morphisms and preserve small colimits. The category `𝒞` is `k`-linear and
every object of `𝒬 × 𝒬ᴹᵒᵖ` acts on it by a `k`-linear functor; the bi-invariants are `k`-linear with
the sums and multiples of natural transformations. -/
def _root_.ComplementaryLemmas.BiInvariants.functionals : ObjectProperty (BiInvariants 𝒬 𝒯 𝒞 ⥤ 𝒱) :=
  fun Φ => Φ.Additive ∧ Φ.Linear k ∧ PreservesColimits Φ

/-- `IndCoh^!(Hecke^{spec,loc}_H)`, the dual of `IndCoh*(Hecke^{spec,loc}_H)`: the category of the
continuous `k`-linear functors `IndCoh*(Hecke^{spec,loc}_H) ⥤ 𝒱`, `𝒱 = Vect`.
See more: glc-ii-kac-moody-fle, §E.4.4.
Catalogue: rt-con-indcoh-mutual-duality-indcoh. -/
abbrev Dual : Type _ :=
  (ComplementaryLemmas.BiInvariants.functionals 𝒬 𝒯 𝒞 k 𝒱).FullSubcategory

/-- The pairing of `IndCoh*(Hecke^{spec,loc}_H)` with its dual `IndCoh^!(Hecke^{spec,loc}_H)`,
`(M, Φ) ↦ Φ(M)` in `Vect`. That it is perfect, so that `IndCoh*(Hecke^{spec,loc}_H)` is in turn
the dual of `IndCoh^!(Hecke^{spec,loc}_H)`, is a theorem of the source and is not claimed here.
See more: glc-ii-kac-moody-fle, §E.4.4.
Catalogue: rt-con-indcoh-mutual-duality-indcoh. -/
def dualPairing : BiInvariants 𝒬 𝒯 𝒞 × Dual 𝒬 𝒯 𝒞 k 𝒱 ⥤ 𝒱 :=
  (𝟭 _).prod (ObjectProperty.ι _) ⋙ evaluationUncurried _ _

end BiInvariants

end CategoryTheory.MonoidalCategory

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]

/-- A spectral Hecke correspondence on `L` (`LS_Ǧ`, or `Op^{mon-free}_{Ǧ,x'}`):
`L ←h₁− Hecke^{glob} −h₂→ L` over `LS^reg_x ←s₁− Hecke^{spec,loc}_x −s₂→ LS^reg_x` through
`ev_x : L → LS^reg_x`, with both squares Cartesian.
`Hecke^{spec,loc}_x` is the fibre product of `LS^reg_x` with itself over `LS^mer_x`, and
`Hecke^{glob} = L ×_{LS^{mer,glob}_x} L` (GLC II §E.7.1) is the kernel pair of
`L → LS^{mer,glob}_x` through `h₁` and `h₂`. The two legs agree on the trivial-modification
locus: `δ : L → Hecke^{glob}` with `h₁ ∘ δ = h₂ ∘ δ = 𝟙` lies over the diagonal of
`Hecke^{spec,loc}_x`.
See more: glc-ii-kac-moody-fle, §17.5.1.
Catalogue: rt-con-spherical-action-spectral-hecke-category-indcoh. -/
structure HeckeCorrespondence (L : C) where
  /-- `LS^reg_x`. -/
  reg : C
  /-- `LS^mer_x`. -/
  mer : C
  /-- The restriction `LS^reg_x → LS^mer_x`. -/
  toMer : reg ⟶ mer
  /-- `Hecke^{spec,loc}_x`. -/
  hecke : C
  /-- The first leg `s₁ : Hecke^{spec,loc}_x → LS^reg_x`. -/
  s₁ : hecke ⟶ reg
  /-- The second leg `s₂ : Hecke^{spec,loc}_x → LS^reg_x`. -/
  s₂ : hecke ⟶ reg
  /-- `Hecke^{spec,loc}_x` is the fibre product of `LS^reg_x` with itself over `LS^mer_x`,
with projections `s₁` and `s₂`. -/
  isPullback_hecke : IsPullback s₁ s₂ toMer toMer
  /-- `ev_x : L → LS^reg_x`. -/
  ev : L ⟶ reg
  /-- `Hecke^{glob}`. -/
  glob : C
  /-- The map `Hecke^{glob} → Hecke^{spec,loc}_x`. -/
  toHecke : glob ⟶ hecke
  /-- The first leg `h₁ : Hecke^{glob} → L`, over `s₁`. -/
  h₁ : glob ⟶ L
  /-- The second leg `h₂ : Hecke^{glob} → L`, over `s₂`. -/
  h₂ : glob ⟶ L
  /-- The square of `h₁` over `s₁` is Cartesian:
  `Hecke^{glob} = Hecke^{spec,loc}_x ×_{s₁, ev} L`. -/
  isPullback₁ : IsPullback toHecke h₁ s₁ ev
  /-- The square of `h₂` over `s₂` is Cartesian:
  `Hecke^{glob} = Hecke^{spec,loc}_x ×_{s₂, ev} L`. -/
  isPullback₂ : IsPullback toHecke h₂ s₂ ev
  /-- The trivial modifications `δ : L → Hecke^{glob}`. -/
  δ : L ⟶ glob
  /-- `h₁ ∘ δ = 𝟙`. -/
  δ_comp_h₁ : δ ≫ h₁ = 𝟙 L
  /-- `h₂ ∘ δ = 𝟙`: the two legs agree on the trivial modifications. -/
  δ_comp_h₂ : δ ≫ h₂ = 𝟙 L
  /-- The trivial-modification locus, the preimage of the diagonal
  `Δ : LS^reg_x → Hecke^{spec,loc}_x` in `Hecke^{glob}`, is `L` through `δ`. -/
  isPullback_δ : IsPullback δ ev toHecke (isPullback_hecke.lift (𝟙 _) (𝟙 _) rfl)
  /-- `LS^{mer,glob}_x`. -/
  merGlob : C
  /-- The map `L → LS^{mer,glob}_x`. -/
  toMerGlob : L ⟶ merGlob
  /-- `Hecke^{glob} = L ×_{LS^{mer,glob}_x} L`, with projections `h₁` and `h₂`. -/
  isPullback_glob : IsPullback h₁ h₂ toMerGlob toMerGlob

/-- The correspondence of monodromy-free opers for `x ⊆ x'`, with `R = LS^reg_x`, `M = LS^mer_x`,
`S = Hecke^{spec,loc}_x` and `O = Op^mer_{x'} ×_{LS^mer_{x'}} LS^{mer reg}_{x⊆x'}` (not
`Op^mer_{x'}`; `LS^{mer reg}_{x⊆x'} = LS(D_{x'} - x)`, mapping to `LS^mer_x` by restriction).
Since `LS^reg_{x'} = LS^{mer reg}_{x⊆x'} ×_{LS^mer_x} LS^reg_x`, the source's space of
opers at `x'` is modelled by `O ×_M R` (`o`, `r`), and its global Hecke stack by `O ×_M S`
(`q`, `π`), with legs `(q, s_i ∘ π)`; both squares are Cartesian by pasting. The trivial
modifications are `δ = (o, Δ ∘ r) : Op → H`, Cartesian over the diagonal `Δ` by pasting with
`hOp`, and `LS^{mer,glob} = O` through `o`: `H = Op ×_O Op`, by pasting `hOp` and `hH`.
See more: glc-ii-kac-moody-fle, §17.5.3.
Catalogue: rt-con-spherical-action-spectral-hecke-category-indcoh-2. -/
def HeckeCorrespondence.monodromyFreeOper {R M S O Op H : C} {f : R ⟶ M} {s₁ s₂ : S ⟶ R}
    (hS : IsPullback s₁ s₂ f f) {p : O ⟶ M} {o : Op ⟶ O} {r : Op ⟶ R}
    (hOp : IsPullback o r p f) {q : H ⟶ O} {π : H ⟶ S} (hH : IsPullback q π p (s₁ ≫ f)) :
    HeckeCorrespondence Op where
  reg := R; mer := M; toMer := f; hecke := S; s₁ := s₁; s₂ := s₂; isPullback_hecke := hS
  ev := r; glob := H; toHecke := π
  h₁ := hOp.lift q (π ≫ s₁) (by rw [Category.assoc]; exact hH.w)
  h₂ := hOp.lift q (π ≫ s₂) (by rw [Category.assoc, ← hS.w]; exact hH.w)
  isPullback₁ := IsPullback.of_bot (by rw [hOp.lift_fst]; exact hH.flip)
    (hOp.lift_snd _ _ _).symm hOp.flip
  isPullback₂ := IsPullback.of_bot (by rw [hOp.lift_fst, ← hS.w]; exact hH.flip)
    (hOp.lift_snd _ _ _).symm hOp.flip
  δ := hH.lift o (r ≫ hS.lift (𝟙 R) (𝟙 R) rfl)
    (by simp only [hOp.w, Category.assoc, IsPullback.lift_fst_assoc, Category.id_comp])
  δ_comp_h₁ := hOp.hom_ext (by simp only [Category.assoc, IsPullback.lift_fst, Category.id_comp])
    (by
      simp only [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc,
        IsPullback.lift_fst, Category.comp_id, Category.id_comp])
  δ_comp_h₂ := hOp.hom_ext (by simp only [Category.assoc, IsPullback.lift_fst, Category.id_comp])
    (by
      simp only [Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc,
        Category.comp_id, Category.id_comp])
  isPullback_δ := IsPullback.of_right'
    (by simpa only [IsPullback.lift_fst_assoc, Category.id_comp] using hOp) hH
  merGlob := O; toMerGlob := o
  isPullback_glob := IsPullback.of_bot
    (by
      rw [hOp.lift_snd, hOp.w]
      exact (IsPullback.of_bot (by rw [hOp.lift_fst]; exact hH.flip)
        (hOp.lift_snd _ _ _).symm hOp.flip).flip.paste_vert hS)
    (by rw [hOp.lift_fst, hOp.lift_fst]) hOp

/-- The translation `transl_{P_Z} : Y → Y`, `y ↦ P_Z · y`, by a point `P_Z : pt → B` of a group
object `B` through its action `γ : B × Y → Y` (`B = pt/L⁺(Z_M)`, a group as `Z_M` is commutative,
`Y = Hecke^loc_M`).
See more: glc-iii-parabolic-induction, §1.7.3, equations (1.33)-(1.34).
Catalogue: rt-con-identification-monoidal-automorphism-sphm. -/
def CartesianMonoidalCategory.translateBy {B Y : C} [GrpObj B] [ModObj B Y] (p : 𝟙_ C ⟶ B) :
    Y ⟶ Y :=
  lift (toUnit Y ≫ p) (𝟙 Y) ≫ ModObj.smul (M := B) (X := Y)

namespace ShriekSheafFormalism

variable (F : ShriekSheafFormalism.{w} C) {L : C}

/-- The action of `Sph^spec_x = IndCoh(Hecke^{spec,loc}_x)` on `IndCoh(L)` by pull-push along a
Hecke correspondence: `A ⋆ F = (h₁)_*(π^!A ⊗ h₂^!F)`. For `L = LS_Ǧ` it is the spherical action
on `IndCoh(LS_Ǧ)`; for `HeckeCorrespondence.monodromyFreeOper` the one on
`IndCoh^*(Op^{mon-free}_{Ǧ,Ran_x})`.
See more: glc-ii-kac-moody-fle, §17.5.1.
See more: glc-ii-kac-moody-fle, §17.5.3.
Catalogue: rt-con-spherical-action-spectral-hecke-category-indcoh,
rt-con-spherical-action-spectral-hecke-category-indcoh-2. -/
def spectralHeckeAction (H : HeckeCorrespondence L) :
    F.SphericalSpec H.isPullback_hecke × F.D L ⥤ F.D L :=
  (F.pull H.toHecke).prod (F.pull H.h₂) ⋙ tensor (F.D H.glob) ⋙ F.pushShriek H.h₁

/-- The local action of `IndCoh*(Hecke^{spec,loc}_H)` on `IndCoh(LS_H)` with its Ran-unital
structure: for every finite set `S` of points the pull-push action of `IndCoh*(Hecke_S)` along
`D S`, and for `S ⊆ T` the insertion of the unit `ins : IndCoh*(Hecke_S) → IndCoh*(Hecke_T)` with
`ins(A) ⋆_T F ≅ A ⋆_S F`; the insertions are the identity for `S = T`, compose, and send the unit
`Δ_*ω` to the unit.
See more: glc-ii-kac-moody-fle, §E.7.4–E.7.6.
Catalogue: rt-con-local-factorization-action-indcoh-indcoh. -/
structure LocalHeckeAction {P : Type*} (D : Finset P → HeckeCorrespondence L) where
  /-- The insertion of the unit at the points of `T \ S`. -/
  ins {S T : Finset P} (h : S ⊆ T) : F.D (D S).hecke ⥤ F.D (D T).hecke
  /-- `ins_{S⊆S} ≅ 𝟭`. -/
  ins_refl (S : Finset P) : ins (subset_refl S) ≅ 𝟭 _
  /-- `ins_{T⊆U} ∘ ins_{S⊆T} ≅ ins_{S⊆U}`. -/
  ins_trans {S T U : Finset P} (h : S ⊆ T) (h' : T ⊆ U) : ins h ⋙ ins h' ≅ ins (h.trans h')
  /-- The insertion sends the unit `Δ_*ω` of `Sph^spec_S` to that of `Sph^spec_T`. -/
  ins_unit {S T : Finset P} (h : S ⊆ T) :
    (ins h).obj (F.sphericalSpecUnit (D S).isPullback_hecke) ≅
      F.sphericalSpecUnit (D T).isPullback_hecke
  /-- The Ran-unital structure `ins(A) ⋆_T F ≅ A ⋆_S F`. -/
  unital {S T : Finset P} (h : S ⊆ T) :
    (ins h).prod (𝟭 (F.D L)) ⋙ F.spectralHeckeAction (D T) ≅ F.spectralHeckeAction (D S)

open MonObj in
/-- `(transl_{P_Z})_* = α_{P_Z,cent} ∘ α_{P_Z,taut}`, the automorphism of `Sph_M = D(Hecke^loc_M)`
given by push-forward along the translation `transl_{P_Z}` of `Hecke^loc_M` by `P_Z`, for the
action of the group object `B = pt/L⁺(Z_M)` on `Y = Hecke^loc_M`. The translation is invertible,
with inverse the translation by `P_Z⁻¹`, so the push-forward along it is the pullback along the
translation by `P_Z⁻¹`, and it is written as such.
See more: glc-iii-parabolic-induction, §1.7.3, equations (1.33)-(1.34).
Catalogue: rt-con-identification-monoidal-automorphism-sphm. -/
def translationPullback {B Y : C} [GrpObj B] [ModObj B Y] (p : 𝟙_ C ⟶ B) : F.D Y ⥤ F.D Y :=
  F.pull (translateBy (Y := Y) (p ≫ ι[B]))

end ShriekSheafFormalism

end CategoryTheory
