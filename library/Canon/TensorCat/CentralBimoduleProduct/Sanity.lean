import Canon.Lemmas.TensorCat.CentralBimoduleSubcategory
import Canon.Lemmas.TensorCat.IdentityBimoduleTensor
import Canon.Lemmas.TensorCat.IdentityBimoduleUniversal
import Canon.Lemmas.TensorCat.IdentityBimoduleVect
import Canon.Lemmas.TensorCat.IdentityClosed
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndRelativeProduct
import Canon.Lemmas.TensorCat.KongZheng.RelativeUnique.Equivalent
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.ZeroMonoidal
import Canon.TensorCat.CentralBimoduleIdentity
import Canon.TensorCat.CentralBimoduleProduct
import Canon.TensorCat.RelativeDeligne.Sanity

/-!
# Tests for the relative product of monoidal bimodules

The unit and the tensor product of a relative product are componentwise, its functor to the
centre is `(a, c) ↦ φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c)`, its carrier is unique up to equivalence, and
with a semisimple carrier it is unique as a monoidal bimodule up to equivalence. For a
linear braided category the tensor product, with its braiding, satisfies all the laws of a
relative product of the identity bimodule with itself; for an abelian category it is universal,
so that the identity bimodule is that product, as for the semion category; over vector spaces a
bimodule with zero carrier is not. Where both factors are trivial in the centres, so is the
product, half-braiding included, and the isomorphism with the componentwise product cannot be
rescaled. The tensor product made monoidal by the inverse braiding is
compatible with the balancing only for a symmetric category. The
endomorphism bimodules of bimodule categories multiply as these compose.
-/

noncomputable section

namespace TensorCat.CentralBimodule

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  leftAction rightAction

section Properties

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A] [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] {P : CentralBimodule.{w, v, u} k A B}
  {Q : CentralBimodule.{w, v, u} k B C} {R : CentralBimodule.{w, v, u} k A C}

/-- The unit of `P ⊠_B Q` is `𝟙 ⊠ 𝟙`. -/
theorem nonempty_unit_iso (h : RelativeProduct P Q R) :
    Nonempty (𝟙_ R.carrier ≅ (h.balanced.functor.obj (𝟙_ P.carrier)).obj (𝟙_ Q.carrier)) :=
  let := h.monoidal
  ⟨Functor.Monoidal.εIso (Functor.uncurry.obj h.balanced.functor)⟩

/-- The tensor product of `P ⊠_B Q` is componentwise. -/
theorem nonempty_tensor_iso (h : RelativeProduct P Q R) (x x' : P.carrier) (y y' : Q.carrier) :
    Nonempty ((h.balanced.functor.obj x).obj y ⊗ (h.balanced.functor.obj x').obj y' ≅
      (h.balanced.functor.obj (x ⊗ x')).obj (y ⊗ y')) :=
  let := h.monoidal
  ⟨Functor.Monoidal.μIso (Functor.uncurry.obj h.balanced.functor) (x, y) (x', y')⟩

/-- The functor of `P ⊠_B Q` sends `(a, c)` to `φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c)`. -/
theorem nonempty_central_iso (h : RelativeProduct P Q R) (a : A) (c : C) :
    Nonempty ((h.balanced.functor.obj
        ((DrinfeldCenter.forget P.carrier).obj (P.functor.obj (a, 𝟙_ B)))).obj
        ((DrinfeldCenter.forget Q.carrier).obj (Q.functor.obj (𝟙_ B, c))) ≅
      (DrinfeldCenter.forget R.carrier).obj (R.functor.obj (a, c))) :=
  ⟨h.centralIso.app (a, c)⟩

/-- Two relative products of the same bimodules have equivalent carriers. -/
theorem nonempty_equivalence {R' : CentralBimodule.{w, v, u} k A C} (h : RelativeProduct P Q R)
    (h' : RelativeProduct P Q R') : Nonempty (R.carrier.carrier ≌ R'.carrier.carrier) :=
  let ⟨e, _, _⟩ := h.isRelativeDeligneProduct.exists_equivalence h'.isRelativeDeligneProduct
  ⟨e⟩

/-- Two relative products of the same bimodules are equivalent as monoidal bimodules, when the
carrier of the second is locally finite and semisimple: the functor to the centre, with its
half-braidings and monoidal structure, is determined. -/
theorem isEquivalent_of_relativeProduct {R' : CentralBimodule.{w, v, u} k A C}
    [IsLocallyFinite k R'.carrier] [IsSemisimple R'.carrier] (h : RelativeProduct P Q R)
    (h' : RelativeProduct P Q R') : R.IsEquivalent R' :=
  h.isEquivalent h'

/-- A bimodule that is not equivalent to a semisimple relative product of two bimodules is no
relative product of them. -/
theorem isEmpty_relativeProduct_of_not_isEquivalent {R' : CentralBimodule.{w, v, u} k A C}
    [IsLocallyFinite k R'.carrier] [IsSemisimple R'.carrier] (h' : RelativeProduct P Q R')
    (hne : ¬ R.IsEquivalent R') : IsEmpty (RelativeProduct P Q R) :=
  ⟨fun h => hne (h.isEquivalent h')⟩

/-- Half-braidings are componentwise. If `φ_P (a, 𝟙)` and `φ_Q (𝟙, c)` are trivial in the two
centres, then so is `φ_R (a, c)`, half-braiding included, when the carrier is semisimple. -/
theorem nonempty_iso_tensorUnit [IsLocallyFinite k R.carrier] [IsSemisimple R.carrier]
    (h : RelativeProduct P Q R) {a : A} {c : C}
    (e₁ : P.left.obj a ≅ 𝟙_ (DrinfeldCenter P.carrier))
    (e₂ : Q.right.obj c ≅ 𝟙_ (DrinfeldCenter Q.carrier)) :
    Nonempty (R.functor.obj (a, c) ≅ 𝟙_ (DrinfeldCenter R.carrier)) := by
  let := h.monoidal
  let U := Functor.uncurry.obj h.balanced.functor
  let i₁ := (DrinfeldCenter.forget P.carrier).mapIso e₁
  let i₂ := (DrinfeldCenter.forget Q.carrier).mapIso e₂
  let i : (DrinfeldCenter.forget R.carrier).obj (R.functor.obj (a, c)) ≅ 𝟙_ R.carrier :=
    (h.centralIso.app (a, c)).symm ≪≫ U.mapIso (Iso.prod i₁ i₂) ≪≫
      (Functor.Monoidal.εIso U).symm
  have hR : ∀ (F : R.carrier ⥤ R.carrier) [F.Additive] [F.Linear k], IsRightExactLinear k F :=
    fun F _ _ =>
      have : (CategoryTheory.Equivalence.refl (C := R.carrier)).functor.Additive :=
        inferInstanceAs (𝟭 R.carrier).Additive
      isRightExactLinear_of_equivalence_isSemisimple CategoryTheory.Equivalence.refl
        h.isRelativeDeligneProduct.abelian F
  let α : tensorLeft ((DrinfeldCenter.forget R.carrier).obj (R.functor.obj (a, c))) ⟶
      tensorRight (𝟙_ R.carrier) :=
    { app := fun z => (DrinfeldCenter.halfBraiding (R.functor.obj (a, c)) z).hom ≫ z ◁ i.hom
      naturality := fun z z' g => by
        dsimp
        erw [reassoc_of% DrinfeldCenter.halfBraiding_naturality (R.functor.obj (a, c)) g]
        rw [Category.assoc, whisker_exchange] }
  let β : tensorLeft ((DrinfeldCenter.forget R.carrier).obj (R.functor.obj (a, c))) ⟶
      tensorRight (𝟙_ R.carrier) :=
    { app := fun z => i.hom ▷ z ≫ (λ_ z).hom ≫ (ρ_ z).inv
      naturality := fun z z' g => by
        dsimp
        rw [whisker_exchange_assoc, leftUnitor_naturality_assoc, Category.assoc, Category.assoc,
          rightUnitor_inv_naturality] }
  have hkey : α = β := h.isRelativeDeligneProduct.natTrans_ext h.isRelativeDeligneProduct.abelian
      (hR _) (hR _) fun x y => by
    let q : P.carrier × Q.carrier := ((DrinfeldCenter.forget P.carrier).obj (P.left.obj a),
      (DrinfeldCenter.forget Q.carrier).obj (Q.right.obj c))
    let σ : q ⊗ (x, y) ⟶ (x, y) ⊗ q :=
      Prod.mkHom (DrinfeldCenter.halfBraiding (P.left.obj a) x).hom
        (DrinfeldCenter.halfBraiding (Q.right.obj c) y).hom
    let e : q ⟶ 𝟙_ (P.carrier × Q.carrier) := Prod.mkHom i₁.hom i₂.hom
    have hσ : σ ≫ (x, y) ◁ e = e ▷ (x, y) ≫ (λ_ (x, y)).hom ≫ (ρ_ (x, y)).inv :=
      Prod.ext (DrinfeldCenter.halfBraiding_comm e₁.hom x).symm
        (DrinfeldCenter.halfBraiding_comm e₂.hom y).symm
    have hlaw : (h.centralIso.app (a, c)).hom ▷ U.obj (x, y) ≫
        (DrinfeldCenter.halfBraiding (R.functor.obj (a, c)) (U.obj (x, y))).hom =
      μ U q (x, y) ≫ U.map σ ≫ δ U (x, y) q ≫ U.obj (x, y) ◁ (h.centralIso.app (a, c)).hom :=
        h.centralIso_halfBraiding (a, c) x y
    change (DrinfeldCenter.halfBraiding (R.functor.obj (a, c)) (U.obj (x, y))).hom ≫
        U.obj (x, y) ◁ i.hom =
      i.hom ▷ U.obj (x, y) ≫ (λ_ (U.obj (x, y))).hom ≫ (ρ_ (U.obj (x, y))).inv
    rw [← cancel_epi ((h.centralIso.app (a, c)).hom ▷ U.obj (x, y)), reassoc_of% hlaw]
    have hi : (h.centralIso.app (a, c)).hom ≫ i.hom = U.map e ≫ η U :=
      (h.centralIso.app (a, c)).hom_inv_id_assoc _
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, hi,
      MonoidalCategory.whiskerLeft_comp, δ_natural_right_assoc, ← Functor.map_comp_assoc, hσ,
      Functor.map_comp_assoc, ← μ_natural_left_assoc, comp_whiskerRight_assoc,
      Functor.map_comp_assoc, Functor.Monoidal.map_leftUnitor,
      Functor.Monoidal.map_rightUnitor_inv]
    simp
  let f : R.functor.obj (a, c) ⟶ 𝟙_ (DrinfeldCenter R.carrier) :=
    DrinfeldCenter.homMk i.hom fun z => (congrArg (fun t => t.app z) hkey).symm
  have : IsIso ((DrinfeldCenter.forget R.carrier).map f) := inferInstanceAs (IsIso i.hom)
  have := isIso_of_reflects_iso f (DrinfeldCenter.forget R.carrier)
  exact ⟨asIso f⟩

/-- The isomorphism `φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c) ≅ φ_R (a, c)` respects the units. -/
theorem ε_comp_centralIso :
    ∀ {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
      [MonoidalCategory A] [BraidedCategory A] [Category.{v} B] [Preadditive B] [Linear k B]
      [MonoidalCategory B] [BraidedCategory B] [Category.{v} C] [Preadditive C] [Linear k C]
      [MonoidalCategory C] [BraidedCategory C] {P : CentralBimodule.{w, v, u} k A B}
      {Q : CentralBimodule.{w, v, u} k B C} {R : CentralBimodule.{w, v, u} k A C}
      (h : RelativeProduct P Q R),
      letI := h.monoidal
      ε ((P.left ⋙ DrinfeldCenter.forget P.carrier).prod
          (Q.right ⋙ DrinfeldCenter.forget Q.carrier) ⋙
            Functor.uncurry.obj h.balanced.functor) ≫ h.centralIso.hom.app (𝟙_ (A × C)) =
        ε (R.functor ⋙ DrinfeldCenter.forget R.carrier) :=
  fun h => @NatTrans.IsMonoidal.unit _ _ _ _ _ _ _ _ _ _ _ h.centralIso_isMonoidal

/-- The isomorphism `φ_P (a, 𝟙) ⊠ φ_Q (𝟙, c) ≅ φ_R (a, c)` has no scalar freedom: if two
presentations share the balanced functor and its monoidal structure and the isomorphism of the
second is `t` times that of the first, then `t = 1` as soon as the unit of `R` is nonzero. -/
theorem scalar_eq_one_of_centralIso (h h' : RelativeProduct P Q R)
    (hb : h'.balanced = h.balanced) (hm : HEq h'.monoidal h.monoidal) (t : k)
    (ht : ∀ p : A × C, HEq (h'.centralIso.hom.app p) (t • h.centralIso.hom.app p))
    (hne : 𝟙 (𝟙_ R.carrier) ≠ 0) : t = 1 := by
  have e := ε_comp_centralIso h
  have e' := ε_comp_centralIso h'
  obtain ⟨bal, hu, hl, hr, ci, hci, hhb⟩ := h
  obtain ⟨bal', hu', hl', hr', ci', hci', hhb'⟩ := h'
  subst hb
  cases hm
  have ht' := eq_of_heq (ht (𝟙_ (A × C)))
  dsimp only at e e' ht'
  rw [ht', Linear.comp_smul, e] at e'
  by_contra hne'
  have h0 : (t - 1) • ε (R.functor ⋙ DrinfeldCenter.forget R.carrier) = 0 := by
    rw [sub_smul, one_smul, e', sub_self]
  have hε := (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne')
  refine hne ?_
  rw [← Functor.Monoidal.ε_η (R.functor ⋙ DrinfeldCenter.forget R.carrier), hε, Limits.zero_comp]

end Properties

section Identity

variable {k : Type w} [Field k] (B : LinearMonoidalCat.{w, v, u} k) [BraidedCategory B]
  [∀ X : B, Limits.PreservesFiniteColimits (tensorLeft X)]

attribute [local instance] uncurryMonoidal

/-- The relative product of the identity bimodule with itself is the identity bimodule, once the
tensor product is known to be universal among balanced functors. -/
def identityProduct (h : IsRightExactBilinear k (curriedTensor B.carrier))
    (hu : IsRelativeDeligneProduct k (identityBalanced B h)) :
    RelativeProduct (identity B) (identity B) (identity B) where
  balanced := identityBalanced B h
  isRelativeDeligneProduct := hu
  monoidal := uncurryMonoidal B
  balancing_tensor_left := fun (x₁ x₂ : B.carrier) (b : B.carrier) (y₁ y₂ : B.carrier) => by
    change (balancingIso B x₁ b y₁).hom ▷ (x₂ ⊗ y₂) ≫
        μ (Functor.uncurry.obj (curriedTensor B.carrier)) (x₁, (b ⊗ 𝟙_ B.carrier) ⊗ y₁) (x₂, y₂) =
      μ (Functor.uncurry.obj (curriedTensor B.carrier)) (x₁ ⊗ (𝟙_ B.carrier ⊗ b), y₁) (x₂, y₂) ≫
        (((α_ x₁ (𝟙_ B.carrier ⊗ b) x₂).hom ≫
          x₁ ◁ (DrinfeldCenter.halfBraiding ((identity B).functor.obj (𝟙_ B.carrier, b)) x₂).hom ≫
            (α_ x₁ x₂ (𝟙_ B.carrier ⊗ b)).inv) ▷ (y₁ ⊗ y₂) ≫ _ ◁ 𝟙 (y₁ ⊗ y₂)) ≫
        (balancingIso B (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫
          (𝟙 (x₁ ⊗ x₂) ▷ _ ≫ (x₁ ⊗ x₂) ◁ (α_ (b ⊗ 𝟙_ B.carrier) y₁ y₂).inv)
    erw [μ_uncurry, μ_uncurry, DrinfeldCenter.halfBraiding_tensorObj]
    change _ = _ ≫ (((α_ x₁ (𝟙_ B.carrier ⊗ b) x₂).hom ≫
          x₁ ◁ ((α_ (𝟙_ B.carrier) b x₂).hom ≫ 𝟙_ B.carrier ◁ (β_ b x₂).hom ≫
            (α_ (𝟙_ B.carrier) x₂ b).inv ≫ (β_ x₂ (𝟙_ B.carrier)).inv ▷ b ≫
            (α_ x₂ (𝟙_ B.carrier) b).hom) ≫
            (α_ x₁ x₂ (𝟙_ B.carrier ⊗ b)).inv) ▷ (y₁ ⊗ y₂) ≫ _) ≫ _
    simp only [balancingIso, tensorμ, BraidedCategory.braiding_tensor_left_hom,
      braiding_tensorUnit_left, braiding_inv_tensorUnit_right, Iso.trans_hom,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    monoidal
  balancing_tensor_right := fun (x₁ x₂ : B.carrier) (b : B.carrier) (y₁ y₂ : B.carrier) => by
    change (x₁ ⊗ y₁) ◁ (balancingIso B x₂ b y₂).hom ≫
        μ (Functor.uncurry.obj (curriedTensor B.carrier)) (x₁, y₁) (x₂, (b ⊗ 𝟙_ B.carrier) ⊗ y₂) =
      μ (Functor.uncurry.obj (curriedTensor B.carrier)) (x₁, y₁) (x₂ ⊗ (𝟙_ B.carrier ⊗ b), y₂) ≫
        ((α_ x₁ x₂ (𝟙_ B.carrier ⊗ b)).inv ▷ (y₁ ⊗ y₂) ≫ _ ◁ 𝟙 (y₁ ⊗ y₂)) ≫
        (balancingIso B (x₁ ⊗ x₂) b (y₁ ⊗ y₂)).hom ≫
          (𝟙 (x₁ ⊗ x₂) ▷ _ ≫ (x₁ ⊗ x₂) ◁ ((α_ (b ⊗ 𝟙_ B.carrier) y₁ y₂).inv ≫
            (DrinfeldCenter.halfBraiding ((identity B).functor.obj (b, 𝟙_ B.carrier)) y₁).hom ▷ y₂ ≫
            (α_ y₁ (b ⊗ 𝟙_ B.carrier) y₂).hom))
    erw [μ_uncurry, μ_uncurry, DrinfeldCenter.halfBraiding_tensorObj]
    exact tensor_right_law B x₁ x₂ b y₁ y₂
  centralIso := NatIso.ofComponents
    (fun p => (show (p.1 ⊗ 𝟙_ B.carrier) ⊗ (𝟙_ B.carrier ⊗ p.2) ≅ p.1 ⊗ p.2 from
      tensorIso (ρ_ p.1) (λ_ p.2)))
    (fun {p q : B.carrier × B.carrier} f => by
      change ((f.1 ⊗ₘ 𝟙 (𝟙_ B.carrier)) ▷ (𝟙_ B.carrier ⊗ p.2) ≫
          (q.1 ⊗ 𝟙_ B.carrier) ◁ (𝟙 (𝟙_ B.carrier) ⊗ₘ f.2)) ≫ ((ρ_ q.1).hom ⊗ₘ (λ_ q.2).hom) =
        ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom) ≫ (f.1 ⊗ₘ f.2)
      simp only [MonoidalCategory.tensorHom_def]
      monoidal)
  centralIso_isMonoidal := by
    let : (Functor.uncurry.obj (identityBalanced B h).functor).Monoidal := uncurryMonoidal B
    refine @NatTrans.IsMonoidal.mk _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    · change (((λ_ (𝟙_ B.carrier)).inv ≫ 𝟙 (𝟙_ B.carrier ⊗ 𝟙_ B.carrier)) ≫
          ((show 𝟙_ B.carrier ⟶ 𝟙_ B.carrier ⊗ 𝟙_ B.carrier from
              ε ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier)) ▷ 𝟙_ B.carrier ≫
            (𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ◁
              (show 𝟙_ B.carrier ⟶ 𝟙_ B.carrier ⊗ 𝟙_ B.carrier from
                ε ((identity B).right ⋙ DrinfeldCenter.forget (identity B).carrier)))) ≫
          ((ρ_ (𝟙_ B.carrier)).hom ⊗ₘ (λ_ (𝟙_ B.carrier)).hom) =
        𝟙 (𝟙_ B.carrier) ≫ (show 𝟙_ B.carrier ⟶ 𝟙_ B.carrier ⊗ 𝟙_ B.carrier from
          (DrinfeldCenter.forget (identity B).carrier).map (ε (identity B).functor))
      erw [ε_left_identity, forget_map_ε_identity]
      monoidal
    · rintro ⟨a, c⟩ ⟨a', c'⟩
      change (μ (Functor.uncurry.obj (curriedTensor B.carrier))
          (a ⊗ 𝟙_ B.carrier, 𝟙_ B.carrier ⊗ c) (a' ⊗ 𝟙_ B.carrier, 𝟙_ B.carrier ⊗ c') ≫
          ((show (a ⊗ 𝟙_ B.carrier) ⊗ (a' ⊗ 𝟙_ B.carrier) ⟶ (a ⊗ a') ⊗ 𝟙_ B.carrier from
              μ ((identity B).left ⋙ DrinfeldCenter.forget (identity B).carrier) a a') ▷
            ((𝟙_ B.carrier ⊗ c) ⊗ (𝟙_ B.carrier ⊗ c')) ≫
            ((a ⊗ a') ⊗ 𝟙_ B.carrier) ◁
              (show (𝟙_ B.carrier ⊗ c) ⊗ (𝟙_ B.carrier ⊗ c') ⟶ 𝟙_ B.carrier ⊗ (c ⊗ c') from
                μ ((identity B).right ⋙ DrinfeldCenter.forget (identity B).carrier) c c'))) ≫
          ((ρ_ (a ⊗ a')).hom ⊗ₘ (λ_ (c ⊗ c')).hom) =
        (((ρ_ a).hom ⊗ₘ (λ_ c).hom) ⊗ₘ ((ρ_ a').hom ⊗ₘ (λ_ c').hom)) ≫
          (𝟙 _ ≫ (DrinfeldCenter.forget (identity B).carrier).map
            (μ (identity B).functor (a, c) (a', c')))
      erw [μ_uncurry, μ_left_identity, μ_right_identity, μ_functor_identity, Category.id_comp]
      simp only [tensorμ, MonoidalCategory.tensorHom_def, BraidedCategory.braiding_tensor_left_hom,
        BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_left,
        braiding_tensorUnit_right]
      monoidal
  centralIso_halfBraiding := fun (p : B.carrier × B.carrier) (x y : B.carrier) => by
    change ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom) ▷ (x ⊗ y) ≫
        (DrinfeldCenter.halfBraiding ((identity B).functor.obj p) (x ⊗ y)).hom =
      μ (Functor.uncurry.obj (curriedTensor B.carrier))
          (p.1 ⊗ 𝟙_ B.carrier, 𝟙_ B.carrier ⊗ p.2) (x, y) ≫
        ((DrinfeldCenter.halfBraiding ((identity B).functor.obj (p.1, 𝟙_ B.carrier)) x).hom ▷
            ((𝟙_ B.carrier ⊗ p.2) ⊗ y) ≫ (x ⊗ (p.1 ⊗ 𝟙_ B.carrier)) ◁
          (DrinfeldCenter.halfBraiding ((identity B).functor.obj (𝟙_ B.carrier, p.2)) y).hom) ≫
        δ (Functor.uncurry.obj (curriedTensor B.carrier)) (x, y)
          (p.1 ⊗ 𝟙_ B.carrier, 𝟙_ B.carrier ⊗ p.2) ≫
          (x ⊗ y) ◁ ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom)
    erw [μ_uncurry, δ_uncurry, DrinfeldCenter.halfBraiding_tensorObj,
      DrinfeldCenter.halfBraiding_tensorObj, DrinfeldCenter.halfBraiding_tensorObj]
    change ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom) ▷ (x ⊗ y) ≫
        ((α_ p.1 p.2 (x ⊗ y)).hom ≫ p.1 ◁ (β_ p.2 (x ⊗ y)).hom ≫ (α_ p.1 (x ⊗ y) p.2).inv ≫
          (β_ (x ⊗ y) p.1).inv ▷ p.2 ≫ (α_ (x ⊗ y) p.1 p.2).hom) =
      tensorμ (p.1 ⊗ 𝟙_ B.carrier) (𝟙_ B.carrier ⊗ p.2) x y ≫
        (((α_ p.1 (𝟙_ B.carrier) x).hom ≫ p.1 ◁ (β_ (𝟙_ B.carrier) x).hom ≫
          (α_ p.1 x (𝟙_ B.carrier)).inv ≫ (β_ x p.1).inv ▷ 𝟙_ B.carrier ≫
            (α_ x p.1 (𝟙_ B.carrier)).hom) ▷ ((𝟙_ B.carrier ⊗ p.2) ⊗ y) ≫
          (x ⊗ (p.1 ⊗ 𝟙_ B.carrier)) ◁ ((α_ (𝟙_ B.carrier) p.2 y).hom ≫
            𝟙_ B.carrier ◁ (β_ p.2 y).hom ≫ (α_ (𝟙_ B.carrier) y p.2).inv ≫
            (β_ y (𝟙_ B.carrier)).inv ▷ p.2 ≫ (α_ y (𝟙_ B.carrier) p.2).hom)) ≫
        tensorδ x y (p.1 ⊗ 𝟙_ B.carrier) (𝟙_ B.carrier ⊗ p.2) ≫
          (x ⊗ y) ◁ ((ρ_ p.1).hom ⊗ₘ (λ_ p.2).hom)
    rw [← whisker_exchange]
    simp only [tensorμ, tensorδ, MonoidalCategory.tensorHom_def,
      BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_inv,
      BraidedCategory.braiding_tensor_right_inv, braiding_tensorUnit_left,
      braiding_inv_tensorUnit_right]
    monoidal

/-- Convention. The monoidal structure of `(x, y) ↦ x ⊗ y` made with the inverse braiding is
compatible with the balancing only if every pair of objects centralizes: for a category that is
not symmetric it presents no relative product, also when the outer categories are restricted. -/
theorem centralize_of_reverseBraiding_monoidal (S : ObjectProperty B.carrier) [S.IsMonoidal]
    [PreservesFiniteColimits S.ι]
    {hh : IsRightExactBilinear k (curriedTensor B.carrier)}
    (h : RelativeProduct (restrictLeft B S) (restrictRight B S) (restrictBoth B S))
    (hb : h.balanced = identityBalanced B hh)
    (hm : HEq h.monoidal (@uncurryMonoidal k _ B (reverseBraiding B.carrier)))
    (X Y : B.carrier) : Centralize X Y := by
  obtain ⟨bal, hu, hl, hr, ci, hci, hhb⟩ := h
  subst hb
  cases hm
  have e := hl (𝟙_ B.carrier) X Y (𝟙_ B.carrier) (𝟙_ B.carrier)
  erw [@μ_uncurry k _ B (reverseBraiding B.carrier), @μ_uncurry k _ B (reverseBraiding B.carrier),
    DrinfeldCenter.halfBraiding_tensorObj] at e
  change (balancingIso B (𝟙_ B.carrier) Y (𝟙_ B.carrier)).hom ▷ (X ⊗ 𝟙_ B.carrier) ≫
      @tensorμ B.carrier _ _ (reverseBraiding B.carrier) (𝟙_ B.carrier)
        ((Y ⊗ 𝟙_ B.carrier) ⊗ 𝟙_ B.carrier) X (𝟙_ B.carrier) =
    @tensorμ B.carrier _ _ (reverseBraiding B.carrier) (𝟙_ B.carrier ⊗ (𝟙_ B.carrier ⊗ Y))
        (𝟙_ B.carrier) X (𝟙_ B.carrier) ≫
      (((α_ (𝟙_ B.carrier) (𝟙_ B.carrier ⊗ Y) X).hom ≫
        𝟙_ B.carrier ◁ ((α_ (𝟙_ B.carrier) Y X).hom ≫ 𝟙_ B.carrier ◁ (β_ Y X).hom ≫
          (α_ (𝟙_ B.carrier) X Y).inv ≫ (β_ X (𝟙_ B.carrier)).inv ▷ Y ≫
          (α_ X (𝟙_ B.carrier) Y).hom) ≫
          (α_ (𝟙_ B.carrier) X (𝟙_ B.carrier ⊗ Y)).inv) ▷ (𝟙_ B.carrier ⊗ 𝟙_ B.carrier) ≫
        ((𝟙_ B.carrier ⊗ X) ⊗ (𝟙_ B.carrier ⊗ Y)) ◁ 𝟙 (𝟙_ B.carrier ⊗ 𝟙_ B.carrier)) ≫
      (balancingIso B (𝟙_ B.carrier ⊗ X) Y (𝟙_ B.carrier ⊗ 𝟙_ B.carrier)).hom ≫
        (𝟙 (𝟙_ B.carrier ⊗ X) ▷ _ ≫ (𝟙_ B.carrier ⊗ X) ◁
          (α_ (Y ⊗ 𝟙_ B.carrier) (𝟙_ B.carrier) (𝟙_ B.carrier)).inv) at e
  have hrev : ∀ U V : B.carrier,
      (@BraidedCategory.braiding B.carrier _ _ (reverseBraiding B.carrier) U V).hom =
        (β_ V U).inv := fun _ _ => rfl
  simp only [tensorμ, hrev, balancingIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, BraidedCategory.braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at e
  have e' := congrArg (fun f => 𝟙 (Y ⊗ X) ⊗≫ f ⊗≫ 𝟙 (X ⊗ Y)) e
  have hsymm : (β_ Y X).hom = (β_ X Y).inv := by
    calc (β_ Y X).hom = _ := by monoidal
      _ = _ := e'.symm
      _ = (β_ X Y).inv := by monoidal
  change (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _
  rw [hsymm, Iso.hom_inv_id]

/-- Unit law. For an abelian linear braided category with right exact tensor product the identity
bimodule is the relative product of two copies of itself. -/
theorem nonempty_relativeProduct_identity (h : IsRightExactBilinear k (curriedTensor B.carrier))
    (hB : ∃ a : Abelian B.carrier, a.toPreadditive = B.preadditive) :
    Nonempty (RelativeProduct (identity B) (identity B) (identity B)) :=
  ⟨identityProduct B h (isRelativeDeligneProduct_identityBalanced B h hB)⟩

end Identity

section Semion

open VecG groupCohomology

/-- Example. The semion category, braided and not symmetric, is its own relative product over
itself. -/
theorem nonempty_relativeProduct_identity_semion :
    haveI := preservesFiniteColimits_tensorLeft_of_isFusion ℂ
      (C := VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
    Nonempty (RelativeProduct
      (identity ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) } :
        LinearMonoidalCat.{0} ℂ))
      (identity ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) } :
        LinearMonoidalCat.{0} ℂ))
      (identity ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) } :
        LinearMonoidalCat.{0} ℂ))) := by
  have hT : IsTensor ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) :=
    IsFusion.toIsTensor (k := ℂ)
  have hA := hT.toIsLocallyFinite.abelian
  let _ := IsLocallyFinite.toAbelian ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
  have := preservesFiniteColimits_tensorLeft_of_isFusion ℂ
    (C := VecG ℂ (mulAbelianCocycles₃.toCocycle semion))
  exact nonempty_relativeProduct_identity
    ({ carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle semion) } : LinearMonoidalCat.{0} ℂ)
    (isRightExactBilinear_curriedTensor_of_rigid ℂ _ hT.rigid) hA

end Semion

section Vect

variable (k : Type w) [Field k]

/-- The finite-dimensional vector spaces as a linear monoidal category. -/
def vect : LinearMonoidalCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k

instance : BraidedCategory (vect k) := inferInstanceAs (BraidedCategory (FGModuleCat.{w} k))

instance (X : vect k) : Limits.PreservesFiniteColimits (tensorLeft X) :=
  let ⟨h⟩ := fgModuleCat_nonempty_rigidCategory (k := k)
  let := h
  inferInstanceAs (Limits.PreservesFiniteColimits (tensorLeft (show FGModuleCat.{w} k from X)))

/-- The tensor product of vector spaces is right exact bilinear. -/
theorem isRightExactBilinear_vect : IsRightExactBilinear k (curriedTensor (vect k).carrier) :=
  isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
    fgModuleCat_nonempty_rigidCategory

/-- The tensor product of vector spaces is a Deligne tensor product. -/
theorem isDeligneTensorProduct_vect :
    IsDeligneTensorProduct k (curriedTensor (FGModuleCat.{w} k)) := by
  have h := isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
    fgModuleCat_nonempty_rigidCategory
  exact IsRelativeDeligneProduct.isDeligneTensorProduct_vect
    (M := FGModuleCat.{w} k) (N := FGModuleCat.{w} k) ⟨h.2, h.1⟩ h
    (T := BalancedFunctor.ofLeftAction k (FGModuleCat.{w} k) (FGModuleCat.{w} k) h)
    (isRelativeDeligneProduct_ofLeftAction _ ⟨inferInstance, rfl⟩)

/-- For vector spaces the balanced tensor product of the identity bimodules is universal. -/
theorem isRelativeDeligneProduct_identityBalanced_vect :
    IsRelativeDeligneProduct k (identityBalanced (vect k) (isRightExactBilinear_vect k)) := by
  have h := isRightExactBilinear_curriedTensor_of_rigid k (FGModuleCat.{w} k)
    fgModuleCat_nonempty_rigidCategory
  let : MonoidalRightAction (FGModuleCat.{w} k) (identity (vect k)).carrier :=
    rightAction (identity (vect k))
  let : MonoidalLeftAction (FGModuleCat.{w} k) (identity (vect k)).carrier :=
    leftAction (identity (vect k))
  refine IsDeligneTensorProduct.isRelativeDeligneProduct_vect (k := k) ?_
    (isDeligneTensorProduct_vect k)
  refine ⟨fun b => ?_, fun x => ?_⟩
  · exact IsRightExactLinear.of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => (Category.comp_id _).trans (Category.id_comp _).symm))
      (h.2 (𝟙_ (FGModuleCat.{w} k) ⊗ b))
  · exact IsRightExactLinear.of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun f => by
          change x ◁ (𝟙_ (FGModuleCat.{w} k) ◁ f) ≫ 𝟙 _ = 𝟙 _ ≫ x ◁ (𝟙 _ ⊗ₘ f)
          erw [MonoidalCategory.id_tensorHom, Category.comp_id]))
      ((h.1 (𝟙_ (FGModuleCat.{w} k))).comp (h.1 x))

/-- Vector spaces: the relative product of the identity bimodule with itself is the identity
bimodule. -/
theorem nonempty_relativeProduct_identity_vect :
    Nonempty (RelativeProduct (identity (vect k)) (identity (vect k)) (identity (vect k))) :=
  ⟨identityProduct (vect k) (isRightExactBilinear_vect k)
    (isRelativeDeligneProduct_identityBalanced_vect k)⟩

/-- The bimodule with zero carrier. -/
def zeroVect : CentralBimodule.{w, w, w + 1} k (vect k) (vect k) where
  carrier := ⟨ZeroCat.{w, w + 1}⟩
  functor := (Functor.const _).obj (𝟙_ (DrinfeldCenter ZeroCat.{w, w + 1}))
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (DrinfeldCenter ZeroCat.{w, w + 1}))
      μIso_hom_natural_left := fun _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)
      μIso_hom_natural_right := fun _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)
      associativity := fun _ _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)
      left_unitality := fun _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)
      right_unitality := fun _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _) }
  preservesFiniteColimits_left _ := ⟨fun _ _ _ => ⟨fun {_} => ⟨fun _ => ⟨
    { desc := fun _ => 0
      fac := fun _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)
      uniq := fun _ _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _) }⟩⟩⟩⟩
  preservesFiniteColimits_right _ := ⟨fun _ _ _ => ⟨fun {_} => ⟨fun _ => ⟨
    { desc := fun _ => 0
      fac := fun _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)
      uniq := fun _ _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _) }⟩⟩⟩⟩
  additive_left _ := ⟨DrinfeldCenter.hom_ext (Subsingleton.elim _ _)⟩
  linear_left _ := ⟨fun _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)⟩
  additive_right _ := ⟨DrinfeldCenter.hom_ext (Subsingleton.elim _ _)⟩
  linear_right _ := ⟨fun _ _ => DrinfeldCenter.hom_ext (Subsingleton.elim _ _)⟩
  isProdBraided _ _ _ _ := DrinfeldCenter.hom_ext (Subsingleton.elim _ _)

/-- Every relative product of the identity bimodules of vector spaces has a nonzero object, so
the zero bimodule is not one. -/
theorem not_forall_isZero_of_relativeProduct_vect {R : CentralBimodule.{w, w, w + 1} k (vect k)
    (vect k)} (h : RelativeProduct (identity (vect k)) (identity (vect k)) R) :
    ¬ ∀ z : R.carrier, IsZero z := by
  intro hz
  have hne : ¬ IsZero ((show FGModuleCat.{w} k from 𝟙_ _) ⊗ 𝟙_ (FGModuleCat.{w} k)) := fun hT => by
    have : Simple (FGModuleCat.of k k) := fgModuleCat_simple_field
    exact Simple.not_isZero (FGModuleCat.of k k)
      (hT.of_iso (λ_ (𝟙_ (FGModuleCat.{w} k))).symm)
  let : Abelian (identity (vect k)).carrier.carrier := inferInstanceAs (Abelian (FGModuleCat.{w} k))
  exact RelativeDeligneSanity.not_isZero_obj (m := 𝟙_ _) (n := 𝟙_ _) h.isRelativeDeligneProduct
    (L := (identity (vect k)).carrier.carrier)
    (identityBalanced (vect k) (isRightExactBilinear_vect k)) hne (hz _)

/-- The zero bimodule is no relative product of the identity bimodules of vector spaces. -/
theorem isEmpty_relativeProduct_zero_vect :
    IsEmpty (RelativeProduct (identity (vect k)) (identity (vect k)) (zeroVect k)) :=
  ⟨fun h => not_forall_isZero_of_relativeProduct_vect k h fun z => ZeroCat.isZero z⟩

/-- Over vector spaces a bimodule all of whose objects are zero is no relative product of the
identity bimodule with itself. -/
theorem isEmpty_relativeProduct_of_forall_isZero :
    ∀ (k : Type w) [Field k]
      (R : CentralBimodule.{w, w, w + 1} k (⟨FGModuleCat.{w} k⟩ : LinearMonoidalCat k).carrier
        (⟨FGModuleCat.{w} k⟩ : LinearMonoidalCat k).carrier),
      (∀ z : R.carrier, IsZero z) →
        IsEmpty (RelativeProduct (identity (⟨FGModuleCat.{w} k⟩ : LinearMonoidalCat k))
          (identity (⟨FGModuleCat.{w} k⟩ : LinearMonoidalCat k)) R) :=
  fun k _ _ hz => ⟨fun h => not_forall_isZero_of_relativeProduct_vect k h hz⟩

/-- There is a relative product of the identity bimodules of vector spaces. -/
theorem nonempty_relativeProduct_fgModuleCat :
    ∀ (k : Type w) [Field k],
      Nonempty (RelativeProduct (identity (⟨FGModuleCat.{w} k⟩ : LinearMonoidalCat k))
        (identity (⟨FGModuleCat.{w} k⟩ : LinearMonoidalCat k))
        (identity (⟨FGModuleCat.{w} k⟩ : LinearMonoidalCat k))) :=
  fun k _ => nonempty_relativeProduct_identity_vect k

end Vect

section Endomorphisms

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- For a composite `P` of nonzero semisimple bimodule categories `M` and `N` over indecomposable
multifusion categories, the endomorphism bimodule of `P` is a relative product of those of `M`
and `N`. -/
theorem nonempty_relativeProduct_endBimodule {A B C : FinTensorCat.{w, v, v} k}
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : FinBimodCat.Composite M N P) [IsMultifusion k A.carrier] [IsMultifusion k B.carrier]
    [IsMultifusion k C.carrier] [IsSemisimple M.carrier] [IsSemisimple N.carrier]
    [IsSemisimple P.carrier] (hA : MonoidalCategory.IsIndecomposable A.carrier)
    (hB : MonoidalCategory.IsIndecomposable B.carrier)
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hM : ∃ m : M.carrier, ¬ IsZero m) (hN : ∃ n : N.carrier, ¬ IsZero n)
    (hP : ∃ p : P.carrier, ¬ IsZero p) :
    Nonempty (RelativeProduct M.endBimodule N.endBimodule P.endBimodule) :=
  c.nonempty_relativeProduct_endBimodule hA hB hC hM hN hP

end Endomorphisms

end TensorCat.CentralBimodule

end
