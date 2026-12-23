import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.AffineFlagOper
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

universe u

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction AlgebraicGeometry

namespace AffineFlagOperSanity

/-- The zero `ℚ`-module. -/
abbrev zeroMod : ModuleCat.{0} ℚ := ModuleCat.of ℚ PUnit

/-- Every element of `0 ⊗ N` is zero. -/
theorem tensor_zeroMod_eq_zero (N : ModuleCat.{0} ℚ) (t : TensorProduct ℚ PUnit.{1} N) :
    t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- `0 ⊗ N` is the zero module. -/
instance subsingleton_tensor_zeroMod (N : ModuleCat.{0} ℚ) : Subsingleton ↑(zeroMod ⊗ N) :=
  ⟨fun x y => (tensor_zeroMod_eq_zero N x).trans (tensor_zeroMod_eq_zero N y).symm⟩

/-- The self-action of `Mod_R` is additive in the acting variable. -/
theorem selfAction_additive_left (R : Type) [CommRing R] (c : ModuleCat.{0} R) :
    ((curriedAction (ModuleCat.{0} R) (ModuleCat.{0} R)).obj c).Additive :=
  ⟨fun {_ _ f g} => MonoidalPreadditive.whiskerLeft_add (X := c) f g⟩

/-- The self-action of `Mod_R` is additive in the acted-on variable. -/
theorem selfAction_additive_right (R : Type) [CommRing R] (d : ModuleCat.{0} R) :
    ((curriedAction (ModuleCat.{0} R) (ModuleCat.{0} R)).flip.obj d).Additive :=
  ⟨fun {_ _ f g} => MonoidalPreadditive.add_whiskerRight (X := d) f g⟩

/-- Restricting the self-action of `Mod_ℚ` along `𝟭`, the zero module acts by zero: `0 ⊙ N = 0`. -/
theorem comap_zeroMod_actionObj (N : ModuleCat.{0} ℚ) :
    Subsingleton (MonoidalLeftActionStruct.actionObj (C := ModuleCat.{0} ℚ) (D := ModuleCat.{0} ℚ)
      (self := (comap (P := ModuleCat.{0} ℚ) (D := ModuleCat.{0} ℚ)
        (𝟭 (ModuleCat.{0} ℚ))).toMonoidalLeftActionStruct) zeroMod N) :=
  subsingleton_tensor_zeroMod N

/-- Agreement: the restricted action is `p ⊙ d = F(p) ⊙ d` on objects and `f ⊵ d = F(f) ⊵ d` on
morphisms, for any monoidal `F`. -/
theorem comap_actionObj_actionHomLeft {P H D : Type*} [Category P] [MonoidalCategory P]
    [Category H] [MonoidalCategory H] [Category D] [MonoidalLeftAction H D] (F : P ⥤ H)
    [F.Monoidal] {p p' : P} (f : p ⟶ p') (d : D) :
    MonoidalLeftActionStruct.actionObj (C := P) (D := D)
        (self := (comap (D := D) F).toMonoidalLeftActionStruct) p d = F.obj p ⊙ₗ d ∧
      HEq (MonoidalLeftActionStruct.actionHomLeft (C := P) (D := D)
        (self := (comap (D := D) F).toMonoidalLeftActionStruct) f d) (F.map f ⊵ₗ d) :=
  ⟨rfl, HEq.rfl⟩

/-- Characterisation: the unit constraint of the action restricted along a monoidal `F` is
induced by `ε_F`: `λ_{comap F} d = (ε_F⁻¹ ⊵ d) ≫ λ d`. -/
theorem comap_actionUnitIso_hom {P H D : Type*} [Category P] [MonoidalCategory P]
    [Category H] [MonoidalCategory H] [Category D] [MonoidalLeftAction H D] (F : P ⥤ H)
    [F.Monoidal] (d : D) :
    (letI := comap (D := D) F; (λₗ[P] d).hom) =
      inv (Functor.LaxMonoidal.ε F) ⊵ₗ d ≫ (λₗ d).hom := by
  simp; rfl

/-- Non-vacuity: `Mod_ℚ`, acting on itself, is a category over itself (`j = 𝟭`, `Q` acting by
`⊗`, the restriction isomorphism the left unitor). -/
theorem qCohUpgrade_nonempty :
    Nonempty (QCohUpgrade (𝟭 (ModuleCat.{0} ℚ)) (ModuleCat.{0} ℚ)) :=
  ⟨{ action := inferInstance
     additive_left := selfAction_additive_left ℚ
     additive_right := selfAction_additive_right ℚ
     restrictIso := Functor.leftUnitor _
     isMonoidal_restrictIso := inferInstance }⟩

/-- Degenerate case: in every category over a stack, over any `j`, a zero object of `QCoh(Y)`
acts by zero: `0 ⊙ d ≅ 0` for every `d`. -/
theorem qCohUpgrade_actionObj_isZero {P Q D : Type*} [Category P] [MonoidalCategory P]
    [Category Q] [MonoidalCategory Q] [Preadditive Q] [Category D] [Preadditive D]
    [MonoidalLeftAction P D] {j : P ⥤ Q} [j.Monoidal] (E : QCohUpgrade j D) {z : Q}
    (hz : IsZero z) (d : D) :
    IsZero (letI := E.action; z ⊙ₗ d) := by
  let := E.action
  have := E.additive_right d
  exact ((curriedAction Q D).flip.obj d).map_isZero hz

section AffineLine

attribute [local instance] endofunctorMonoidalCategory

/-- The coordinate ring `ℚ[X]` of the affine line `𝔸¹_ℚ`. -/
abbrev lineRing : Type := Polynomial ℚ

/-- The monoidal inclusion `j : Coh(𝔸¹_ℚ) ⥤ QCoh(𝔸¹_ℚ)` of finitely generated
`ℚ[X]`-modules (`ℚ[X]` is Noetherian) into all `ℚ[X]`-modules. -/
abbrev lineCohToQCoh : FGModuleCat.{0} lineRing ⥤ ModuleCat.{0} lineRing :=
  forget₂ (FGModuleCat.{0} lineRing) (ModuleCat.{0} lineRing)

/-- The action of `Coh(𝔸¹_ℚ)` on `Mod_{ℚ[X]}` by `M ⊙ N = M ⊗_{ℚ[X]} N`, restricted from
the self-action of `Mod_{ℚ[X]}` along `j`. -/
@[instance_reducible]
def lineCohAction : MonoidalLeftAction (FGModuleCat.{0} lineRing) (ModuleCat.{0} lineRing) :=
  comap lineCohToQCoh

attribute [local instance] lineCohAction

/-- `Mod_{ℚ[X]}` as a category over the affine line `𝔸¹_ℚ = Spec ℚ[X]`: the action of
`Coh(𝔸¹_ℚ) = FGModuleCat ℚ[X]` by `⊗_{ℚ[X]}` is upgraded to the additive action of
`QCoh(𝔸¹_ℚ) = Mod_{ℚ[X]}` by `⊗_{ℚ[X]}`, whose restriction along the inclusion `j` is the given
action (the comparison is the identity).
⸤Model: rt-con-monoidal-action-d-b-coh-d-b-mod-upgraded-category-stack#1⸥ -/
def lineCategoryOverStack : QCohUpgrade lineCohToQCoh (ModuleCat.{0} lineRing) where
  action := inferInstance
  additive_left := selfAction_additive_left lineRing
  additive_right := selfAction_additive_right lineRing
  restrictIso := Iso.refl _
  isMonoidal_restrictIso :=
    { unit := (Category.comp_id _).trans rfl
      tensor _ _ := (Category.comp_id _).trans <| (Category.id_comp _).symm.trans <|
        congrArg (· ≫ _) (id_tensorHom_id _ _).symm }

end AffineLine

/-- In every category over `Mod_ℚ` upgrading the self-action, the zero module still acts by
zero: the upgraded action restricts to the given one. -/
theorem qCohUpgrade_zeroMod_actionObj
    (E : QCohUpgrade (𝟭 (ModuleCat.{0} ℚ)) (ModuleCat.{0} ℚ)) (N : ModuleCat.{0} ℚ) :
    Subsingleton (MonoidalLeftActionStruct.actionObj (C := ModuleCat.{0} ℚ) (D := ModuleCat.{0} ℚ)
      (self := E.action.toMonoidalLeftActionStruct) zeroMod N) := by
  let i := ((unmopFunctor _).mapIso (E.restrictIso.app zeroMod)).app N
  exact ⟨fun x y => i.toLinearEquiv.injective
    ((tensor_zeroMod_eq_zero N _).trans (tensor_zeroMod_eq_zero N _).symm)⟩

attribute [local instance] HasDerivedCategory.standard

/-- Agreement: a quasi-coherent sheaf `M̃` on `Spec R`, placed in any degree `n`, is an object
of `D^b(QCoh(Spec R))`. -/
theorem single_tilde_mem (R : CommRingCat.{0}) (N : ModuleCat.{0} R) (n : ℤ) :
    (Spec R).boundedDerivedQCoh ((DerivedCategory.singleFunctor _ n).obj (tilde N)) := by
  refine ⟨⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩, fun i => ?_⟩
  have hz : IsZero (tilde (ModuleCat.of R PUnit.{1})) :=
    (tilde.functor R).map_isZero (ModuleCat.isZero_of_subsingleton _)
  have hq : SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf (tilde N) :=
    (inferInstance : (tilde N).IsQuasicoherent)
  have hq0 : SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
      (tilde (ModuleCat.of R PUnit.{1})) :=
    (inferInstance : (tilde (ModuleCat.of R PUnit.{1})).IsQuasicoherent)
  rcases lt_trichotomy i n with h | rfl | h
  · exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (hz.iso (((DerivedCategory.isGE_iff _ n).1 inferInstance) i h)) hq0
  · exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ i).app (tilde N)).symm hq
  · exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      (hz.iso (((DerivedCategory.isLE_iff _ n).1 inferInstance) i h)) hq0

/-- Characterisation: every cohomology sheaf of an object of `D^b(QCoh(X))` is quasi-coherent. -/
theorem boundedDerivedQCoh_homology (X : Scheme.{u}) {K : DerivedCategory X.Modules}
    (hK : X.boundedDerivedQCoh K) (n : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules n).obj K).IsQuasicoherent :=
  hK.2 n

/-- Characterisation: every object of `D^b(QCoh(X))` is bounded: `K ∈ D^{≥a} ∩ D^{≤b}`. -/
theorem boundedDerivedQCoh_bounded (X : Scheme.{u}) {K : DerivedCategory X.Modules}
    (hK : X.boundedDerivedQCoh K) : ∃ a b : ℤ, K.IsGE a ∧ K.IsLE b := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hK.1
  exact ⟨a, b, ha, hb⟩

/-- Characterisation: `D^b(QCoh(X))` is stable under shifts: `K ∈ D^b_qc(X) ⇒ K[a] ∈ D^b_qc(X)`,
since `H^n(K[a]) ≅ H^{a+n}(K)`. -/
theorem boundedDerivedQCoh_shift (X : Scheme.{u}) {K : DerivedCategory X.Modules}
    (hK : X.boundedDerivedQCoh K) (a : ℤ) : X.boundedDerivedQCoh (K⟦a⟧) := by
  obtain ⟨⟨⟨m, hm⟩, ⟨M, hM⟩⟩, hq⟩ := hK
  refine ⟨⟨⟨m - a, DerivedCategory.TStructure.t.isGE_shift K m a (m - a)⟩,
    ⟨M - a, DerivedCategory.TStructure.t.isLE_shift K M a (M - a)⟩⟩, fun n => ?_⟩
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso a n (a + n) rfl).app K).symm
    (hq (a + n))

/-- Degenerate case: every zero object of `D(O_X-mod)` lies in `D^b(QCoh(X))`. -/
theorem boundedDerivedQCoh_of_isZero (X : Scheme.{u}) {K : DerivedCategory X.Modules}
    (hK : IsZero K) : X.boundedDerivedQCoh K := by
  refine ⟨⟨⟨0, DerivedCategory.TStructure.t.isGE_of_isZero hK 0⟩,
    ⟨0, DerivedCategory.TStructure.t.isLE_of_isZero hK 0⟩⟩, fun n => ?_⟩
  have h0 : IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}) :=
    (IsInitial.ofUniqueHom (fun _ => Sigma.desc fun i => i.elim)
      (fun _ _ => Sigma.hom_ext _ _ fun i => i.elim)).isZero
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (h0.iso ((DerivedCategory.homologyFunctor X.Modules n).map_isZero hK))
    (inferInstanceAs (SheafOfModules.free (R := X.ringCatSheaf) PEmpty).IsQuasicoherent)

end AffineFlagOperSanity
