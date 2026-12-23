/-
Tests for alpha-induction.
-/
import Canon.Lemmas.FurtherTheory.FluxSectors.Fusion
import Canon.Lemmas.FurtherTheory.FluxSectors.PointedRank
import Canon.Lemmas.FurtherTheory.FluxSectors.Realisation
import Canon.Lemmas.FurtherTheory.FluxSectors.Surjective
import Canon.Lemmas.FurtherTheory.FourthInvariant.AlphaInduction
import Canon.Lemmas.FurtherTheory.FourthInvariant.CyclicLines
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorNerve
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.InvertibleSubgroup
import Canon.Lemmas.FurtherNotions.FluxSectors.Balancing
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionLift
import Canon.Lemmas.TensorCat.Picard.LinesDoubleBraiding
import Canon.TensorCat.Picard.AlphaInduction

/-!
# Tests for `InducedAut`

* Both alpha-inductions send `b` to `b ⊙ -`. It passes the objects of `C` by the braiding
  in one and by its inverse in the other. The isomorphism of the two is the same as a family of
  isomorphisms `b ⊙ m ≅ F(b) ⊙ m`.
* `∂(C)` is the identity, by the double braidings.
* `∂(M) = F` says that the right action of `C` on the bimodule category of `M` is the left action
  after `F`: there are isomorphisms of module functors, monoidal in `b`.
* If `C` has a balancing, as modular categories have, `∂(M) = F` also means that there are monoidal
  isomorphisms of the left action by `b` with that by `F(b)`. The identity has such isomorphisms on
  `C` only if `C` has a balancing.
* `∂` is an isomorphism of `Pic(C)` with `Aut^br(C)`: each invertible module category has one
  braided autoequivalence up to isomorphism and the other way round, and products go to composites.
* The rank of an invertible module category `M` over a pointed category is the number of simple
  objects that `∂(M)` fixes: one for inversion on the lines of `ℤ/3`.
* The components of a braided `G`-crossed extension go to the autoequivalences of its symmetry. The
  module categories of a symmetry are the components of an extension exactly when its fourth
  obstruction vanishes; for a symmetry of the lines of `ℤ/3` they are not.
* Identities do not send `C` to the identity for the lines of `ℤ/3`, and over a degenerate category
  `∂` has no values.
-/

noncomputable section

namespace TensorCat.AlphaInductionSanity

open FurtherTheory CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w v u t t'

section Regular

variable (k : Type w) [Field k] (C : FinTensorCat.{w, v, u} k) [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- **Alpha-induction sends `C` to the identity**, by the double braidings. -/
def regular (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier) :
    InducedAut (SemisimpleModuleCat.self C) (𝟙_ (BraidedAutGroupoid k C.carrier)) where
  isNondegenerate := hC
  isInvertible := @SemisimpleModuleCat.isInvertible_self k _ C (reverseBraiding C.carrier) _
  iso := (SemisimpleModuleCat.ActIso.self C).1
  isMonoidal := (SemisimpleModuleCat.ActIso.self C).2

variable {k C}

/-- **No balancing is needed**: over every non-degenerate braided fusion category alpha-induction
sends `C` to the identity by the double braidings. -/
theorem exists_doubleBraiding (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier) :
    ∃ s : InducedAut (SemisimpleModuleCat.self C) (𝟙_ (BraidedAutGroupoid k C.carrier)),
      s.twist = fun (b : C.carrier) (m : C.carrier) => β_ b m ≪≫ β_ m b :=
  ⟨regular k C hC, rfl⟩

/-- If identities send `C` to the identity, then all double braidings are trivial. -/
theorem doubleBraiding_eq_id
    (s : InducedAut (SemisimpleModuleCat.self C) (𝟙_ (BraidedAutGroupoid k C.carrier)))
    (h : ∀ b m, (s.twist b m).hom = 𝟙 _) (b a : C.carrier) :
    (β_ b a).hom ≫ (β_ a b).hom = 𝟙 (b ⊗ a) := by
  have e := s.twist_action b a (𝟙_ C.carrier)
  rw [h, h] at e
  change 𝟙 (b ⊗ a ⊗ 𝟙_ C.carrier) = (α_ b a _).inv ≫ (β_ b a).hom ▷ _ ≫ (α_ a b _).hom ≫
    a ◁ 𝟙 (b ⊗ 𝟙_ C.carrier) ≫ (α_ a b _).inv ≫ (β_ a b).hom ▷ _ ≫ (α_ b a _).hom at e
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc] at e
  rw [← whiskerRight_iff, comp_whiskerRight, ← cancel_epi (α_ b a _).inv,
    ← cancel_mono (α_ b a _).hom]
  simpa using e.symm

/-- Outside the non-degenerate case alpha-induction has no values. -/
theorem isEmpty_of_degenerate (hC : ¬ HasTrivialMugerCenter C.carrier)
    (M : SemisimpleModuleCat k C) (F : BraidedAutGroupoid k C.carrier) :
    IsEmpty (InducedAut M F) :=
  ⟨fun s => hC s.isNondegenerate.2⟩

end Regular

section Functors

open Functor.OplaxLeftLinear

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  (M : SemisimpleModuleCat k C)

/-- Both functors of alpha-induction send `b` to the functor `b ⊙ -`. -/
theorem functors_obj (b : C.carrier) :
    (M.minusAct.obj b).unmop.toFunctor = MonoidalLeftAction.actionLeft M.carrier b ∧
      (M.plusAct.obj b).unmop.toFunctor = MonoidalLeftAction.actionLeft M.carrier b :=
  ⟨rfl, rfl⟩

/-- In the first it passes the objects of `C` by the braiding, in the second by its inverse. -/
theorem functors_lineator (b a : C.carrier) (m : M.carrier) :
    δₗ (M.minusAct.obj b).unmop.toFunctor a m =
        (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ∧
      δₗ (M.plusAct.obj b).unmop.toFunctor a m =
        (αₗ b a m).inv ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom :=
  ⟨rfl, rfl⟩

end Functors

section Bimodule

open BimoduleCategory

open scoped MonoidalRightAction

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier] {M : SemisimpleModuleCat k C} {F : BraidedAutGroupoid k C.carrier}

/-- The right action of `C` on the bimodule category of `M` is the left action after `F`: there are
isomorphisms `m · b ≅ F(b) · m` of left module functors, and they are monoidal in `b`. -/
def HasRightTwists (F : C.carrier ⥤ C.carrier) [F.LaxMonoidal] (M : SemisimpleModuleCat k C) :
    Prop :=
  ∃ t : ∀ (b : C.carrier) (m : M.revBimod.carrier), m ⊙ᵣ b ≅ F.obj b ⊙ₗ m,
    (∀ b b' m (f : b ⟶ b'), m ⊴ᵣ f ≫ (t b' m).hom = (t b m).hom ≫ F.map f ⊵ₗ m) ∧
    (∀ b m m' (g : m ⟶ m'), g ⊵ᵣ b ≫ (t b m').hom = (t b m).hom ≫ F.obj b ⊴ₗ g) ∧
    (∀ b a m, (t b (a ⊙ₗ m)).hom =
      (middleAssocIso a m b).hom ≫ a ⊴ₗ (t b m).hom ≫
        (αₗ a (F.obj b) m).inv ≫ (β_ a (F.obj b)).hom ⊵ₗ m ≫ (αₗ (F.obj b) a m).hom) ∧
    ∀ b b' m, (t (b ⊗ b') m).hom =
      (αᵣ m b b').hom ≫ (t b m).hom ⊵ᵣ b' ≫ (middleAssocIso (F.obj b) m b').hom ≫
        F.obj b ⊴ₗ (t b' m).hom ≫ (αₗ (F.obj b) (F.obj b') m).inv ≫ μ F b b' ⊵ₗ m

variable (s : InducedAut M F)

/-- The isomorphisms of alpha-induction, from the right action of `C` on the bimodule category of
`M` to the left action. -/
def rightTwist (b : C.carrier) (m : M.revBimod.carrier) :
    m ⊙ᵣ b ≅ F.of.obj.toFunctor.obj b ⊙ₗ m :=
  s.twist b m

/-- **They are monoidal**: acting on the right by `b ⊗ b'` is acting by `b` and then by `b'`. -/
theorem rightTwist_tensor (b b' : C.carrier) (m : M.revBimod.carrier) :
    (rightTwist s (b ⊗ b') m).hom =
      (αᵣ m b b').hom ≫ (rightTwist s b m).hom ⊵ᵣ b' ≫
        (middleAssocIso (F.of.obj.toFunctor.obj b) m b').hom ≫
          F.of.obj.toFunctor.obj b ⊴ₗ (rightTwist s b' m).hom ≫
            (αₗ (F.of.obj.toFunctor.obj b) (F.of.obj.toFunctor.obj b') m).inv ≫
              μ F.of.obj.toFunctor b b' ⊵ₗ m := by
  refine (s.twist_tensor b b' m).trans (Eq.symm ?_)
  refine (Category.assoc _ _ _).trans (congrArg _ (congrArg _ (congrArg _ ?_)))
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

/-- At the unit of `C` the isomorphism is the unit of `F`. -/
theorem twist_unit (m : M.carrier) :
    (s.twist (𝟙_ C.carrier) m).hom = ε F.of.obj.toFunctor ⊵ₗ m :=
  s.twist_unit m

/-- **Alpha-induction is the same as its isomorphisms** `b ⊙ m ≅ F(b) ⊙ m`: they determine it, and
each natural family that passes the objects of `C` and the tensor products so comes from one. -/
theorem existsUnique_twist (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier)
    (hM : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M)
    (t : ∀ (b : C.carrier) (m : M.carrier), b ⊙ₗ m ≅ F.of.obj.toFunctor.obj b ⊙ₗ m)
    (hn : ∀ {b b' : C.carrier} {m m' : M.carrier} (f : b ⟶ b') (f' : m ⟶ m'),
      (f ⊙ₗₘ f') ≫ (t b' m').hom = (t b m).hom ≫ (F.of.obj.toFunctor.map f ⊙ₗₘ f'))
    (ha : ∀ (b a : C.carrier) (m : M.carrier), (t b (a ⊙ₗ m)).hom =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (t b m).hom ≫
        (αₗ a (F.of.obj.toFunctor.obj b) m).inv ≫ (β_ a (F.of.obj.toFunctor.obj b)).hom ⊵ₗ m ≫
          (αₗ (F.of.obj.toFunctor.obj b) a m).hom)
    (ht : ∀ (b b' : C.carrier) (m : M.carrier), (t (b ⊗ b') m).hom =
      (β_ b' b).inv ⊵ₗ m ≫ (αₗ b' b m).hom ≫ b' ⊴ₗ (t b m).hom ≫
        (αₗ b' (F.of.obj.toFunctor.obj b) m).inv ≫ (β_ b' (F.of.obj.toFunctor.obj b)).hom ⊵ₗ m ≫
          (αₗ (F.of.obj.toFunctor.obj b) b' m).hom ≫ F.of.obj.toFunctor.obj b ⊴ₗ (t b' m).hom ≫
            (αₗ (F.of.obj.toFunctor.obj b) (F.of.obj.toFunctor.obj b') m).inv ≫
              μ F.of.obj.toFunctor b b' ⊵ₗ m) :
    ∃! s : InducedAut M F, s.twist = t :=
  ⟨.ofTwist hC hM t hn ha ht, rfl, fun _ h => InducedAut.ext_twist fun b m =>
    congrArg Iso.hom (congrFun (congrFun h b) m)⟩

/-- **Alpha-induction sends `M` to `F`** when the right action of `C` is the left one after `F`. -/
theorem nonempty_iff_hasRightTwists (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier)
    (hM : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M) :
    Nonempty (InducedAut M F) ↔ HasRightTwists F.of.obj.toFunctor M := by
  constructor
  · rintro ⟨s⟩
    refine ⟨rightTwist s, fun _ _ m f => s.twist_naturality_left f m,
      fun b _ _ g => s.twist_naturality_right b g, fun b a m => ?_, rightTwist_tensor s⟩
    refine (s.twist_action b a m).trans (Eq.symm ?_)
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
  · rintro ⟨t, hl, hr, hact, htensor⟩
    let t' (b : C.carrier) (m : M.carrier) : b ⊙ₗ m ≅ F.of.obj.toFunctor.obj b ⊙ₗ m := t b m
    refine ⟨.ofTwist hC hM t' (fun {b b' m m'} f g => ?_) (fun b a m => ?_) fun b b' m => ?_⟩
    · have h₁ : f ⊵ₗ m ≫ (t' b' m).hom = (t' b m).hom ≫ F.of.obj.toFunctor.map f ⊵ₗ m := hl b b' m f
      have h₂ : b' ⊴ₗ g ≫ (t' b' m').hom = (t' b' m).hom ≫ F.of.obj.toFunctor.obj b' ⊴ₗ g :=
        hr b' m m' g
      rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, Category.assoc, h₂,
        reassoc_of% h₁]
    · refine (hact b a m).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    · refine (htensor b b' m).trans ?_
      refine (Category.assoc _ _ _).trans (congrArg _ (congrArg _ (congrArg _ ?_)))
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

end Bimodule

section Balancing

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  [IsSemisimple C.carrier]

/-- The law for the left action: there are isomorphisms `b ⊙ m ≅ F(b) ⊙ m` of module functors that
are monoidal in `b`. Acting by `b ⊗ b'` is acting by `b'` and then by `b`. -/
def HasMonoidalTwists (F : C.carrier ⥤ C.carrier) [F.LaxMonoidal] (M : SemisimpleModuleCat k C) :
    Prop :=
  ∃ t : ∀ (b : C.carrier) (m : M.carrier), b ⊙ₗ m ≅ F.obj b ⊙ₗ m,
    (∀ (b b' : C.carrier) (m m' : M.carrier) (f : b ⟶ b') (f' : m ⟶ m'),
      (f ⊙ₗₘ f') ≫ (t b' m').hom = (t b m).hom ≫ (F.map f ⊙ₗₘ f')) ∧
    (∀ b a m, (t b (a ⊙ₗ m)).hom =
      (αₗ b a m).inv ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (t b m).hom ≫
        (αₗ a (F.obj b) m).inv ≫ (β_ a (F.obj b)).hom ⊵ₗ m ≫ (αₗ (F.obj b) a m).hom) ∧
    ∀ b b' m, (t (b ⊗ b') m).hom =
      (αₗ b b' m).hom ≫ (t b (b' ⊙ₗ m)).hom ≫ F.obj b ⊴ₗ (t b' m).hom ≫
        (αₗ (F.obj b) (F.obj b') m).inv ≫ μ F b b' ⊵ₗ m

/-- **Over a category with a balancing, such as a modular one, both laws say the same.** -/
theorem nonempty_iff_hasMonoidalTwists {θ : 𝟭 C.carrier ≅ 𝟭 C.carrier} (hθ : IsTwist θ)
    (hC : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier)
    {F : BraidedAutGroupoid k C.carrier} {M : SemisimpleModuleCat k C}
    (hM : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M) :
    Nonempty (InducedAut M F) ↔ HasMonoidalTwists F.of.obj.toFunctor M := by
  constructor
  · rintro ⟨s⟩
    obtain ⟨t, ht, htensor⟩ := (FurtherNotions.FluxSectors.exists_monoidal_iff hθ).2
      ⟨s.twist, ⟨s.twist_naturality, s.twist_action⟩, s.twist_tensor⟩
    exact ⟨t, fun _ _ _ _ => ht.naturality, ht.action, htensor⟩
  · rintro ⟨t, hnat, hact, htensor⟩
    obtain ⟨t, ht, htensor⟩ := (FurtherNotions.FluxSectors.exists_monoidal_iff hθ).1
      ⟨t, ⟨hnat _ _ _ _, hact⟩, htensor⟩
    exact ⟨.ofTwist hC hM t ht.naturality ht.action htensor⟩

/-- The law for the left action needs a balancing: without one, `C` has no such isomorphisms for the
identity. -/
theorem hasMonoidalTwists_self_iff :
    HasMonoidalTwists (𝟭 C.carrier) (SemisimpleModuleCat.self C) ↔
      ∃ θ : 𝟭 C.carrier ≅ 𝟭 C.carrier, IsTwist θ :=
  ⟨fun ⟨t, hnat, hact, htensor⟩ => FurtherNotions.FluxSectors.exists_monoidal_id_iff.1
      ⟨t, ⟨hnat _ _ _ _, hact⟩, htensor⟩,
    fun h => let ⟨t, ht, htensor⟩ := FurtherNotions.FluxSectors.exists_monoidal_id_iff.2 h
      ⟨t, fun _ _ _ _ => ht.naturality, ht.action, htensor⟩⟩

end Balancing

section NonDegenerate

open FourthInvariant

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsFusion k C.carrier] {M M' M'' : SemisimpleModuleCat k C}
  {F F' F'' : BraidedAutGroupoid k C.carrier}

variable [IsAlgClosed k] [CharZero k]

variable (F) in
/-- **Every braided autoequivalence has an invertible module category**, and it is the one on which
the right action is the left action after `F`. -/
theorem exists_module_and_iff (hC : HasTrivialMugerCenter C.carrier) :
    (∃ M : SemisimpleModuleCat k C, Nonempty (InducedAut M F)) ∧
      ∀ {M : SemisimpleModuleCat k C},
        @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M →
          (Nonempty (InducedAut M F) ↔ HasRightTwists F.of.obj.toFunctor M) :=
  let ⟨S⟩ := SectorFamily.nonempty (Discrete.functor fun _ : Unit => F) hC
  ⟨⟨S.module (), ⟨S.alpha ()⟩⟩, fun hM => nonempty_iff_hasRightTwists ⟨inferInstance, hC⟩ hM⟩

/-- **`∂` is defined** on every invertible module category. -/
theorem exists_aut (hC : HasTrivialMugerCenter C.carrier)
    (hM : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M) :
    ∃ F : BraidedAutGroupoid k C.carrier, Nonempty (InducedAut M F) := by
  obtain ⟨F, S, h⟩ := SectorFamily.exists_module_eq (ι := Unit) hC fun _ => hM
  obtain rfl : S.module () = M := congrFun h ()
  exact ⟨_, ⟨S.alpha ()⟩⟩

variable (s : InducedAut M F) (s' : InducedAut M' F') (s'' : InducedAut M'' F'')

include s s' in
/-- **`∂` is well defined and injective**: invertible module categories are equivalent exactly when
their autoequivalences are isomorphic. -/
theorem isEquivalent_iff :
    @SemisimpleModuleCat.IsEquivalent k _ C (reverseBraiding C.carrier) M M' ↔ Nonempty (F ≅ F') :=
  (sectors s.isNondegenerate.2).isEquivalent_module_iff (sectors s.isNondegenerate.2) ⟨F, M, s⟩
    ⟨F', M', s'⟩

include s s' s'' in
/-- **`∂` is multiplicative**: `M''` is the product of `M` and `M'` exactly when its autoequivalence
is isomorphic to the composite of theirs. -/
theorem nonempty_product_iff :
    Nonempty (@SemisimpleModuleCat.Product k _ C (reverseBraiding C.carrier) M M' M'') ↔
      Nonempty (F ⊗ F' ≅ F'') :=
  (sectors s.isNondegenerate.2).nonempty_product_iff ⟨F, M, s⟩ ⟨F', M', s'⟩ ⟨F'', M'', s''⟩

include s s' s'' in
/-- In terms of the braiding of `C` itself the factors change places. -/
theorem nonempty_product_swap_iff :
    Nonempty (SemisimpleModuleCat.Product M' M M'') ↔ Nonempty (F ⊗ F' ≅ F'') :=
  Iff.trans ⟨fun ⟨c⟩ => ⟨⟨SemisimpleModuleCat.swapComposite c.1,
      SemisimpleModuleCat.isModuleComposite_swapComposite c.2⟩⟩,
    fun ⟨c⟩ => ⟨⟨@SemisimpleModuleCat.swapComposite k _ C (reverseBraiding C.carrier) _ _ _ c.1,
      @SemisimpleModuleCat.isModuleComposite_swapComposite k _ C (reverseBraiding C.carrier) _ _ _
        c.1 c.2⟩⟩⟩ (nonempty_product_iff s s' s'')

/-- **`∂` is defined on `Pic(C)` alone**: the module categories that have an autoequivalence are the
invertible ones. -/
theorem isInvertible_iff_exists_aut (hC : HasTrivialMugerCenter C.carrier) :
    M.IsInvertible ↔ ∃ F : BraidedAutGroupoid k C.carrier, Nonempty (InducedAut M F) :=
  ⟨fun h => exists_aut hC (PicardClosure.isInvertible_reverse_iff_of_fusion.2 h),
    fun ⟨_, ⟨s⟩⟩ => PicardClosure.isInvertible_reverse_iff_of_fusion.1 s.isInvertible⟩

/-- The module category of `F` is unique up to equivalences that carry the isomorphisms
`b ⊙ m ≅ F(b) ⊙ m` to each other; so those of the identity are the double braidings. -/
theorem exists_equivalence (t : InducedAut M' F) :
    ∃ Φ : M.revBimod ⟶ M'.revBimod, Φ.toFunctor.IsEquivalence ∧
      @SemisimpleModuleCat.IsModuleFunctor k _ C (reverseBraiding C.carrier) _ _ Φ ∧
        ∀ (b : C.carrier) (m : M.revBimod.carrier),
          δₗ Φ.toFunctor b m ≫ (t.twist b (Φ.toFunctor.obj m)).hom =
            Φ.toFunctor.map (s.twist b m).hom ≫ δₗ Φ.toFunctor (F.of.obj.toFunctor.obj b) m :=
  SectorFamily.exists_equivalence (L := Discrete.functor fun _ : Unit => F)
    ⟨s.isNondegenerate, fun _ => M, fun _ => s⟩ ⟨s.isNondegenerate, fun _ => M', fun _ => t⟩ ()

include s in
/-- **The rank of `M`** over a pointed category is the number of simple objects that its
autoequivalence fixes. -/
theorem rank_eq {G : Type t} [Group G] {x : G → C.carrier} (hx : IsGroupOfSimples x) :
    rank M.carrier = Nat.card {g // Nonempty (F.of.obj.toFunctor.obj (x g) ≅ x g)} :=
  s.rank_eq hx

end NonDegenerate

section Symmetry

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]

/-- **The component of degree `g` of a braided `G`-crossed extension** goes to the autoequivalence
by which `g` acts. -/
abbrev component {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L)
    [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier) (g : G) :
    InducedAut (E.graded.componentModule g) (L.obj ⟨g⟩) :=
  (SectorFamily.ofRealisation (E.realisation ⟨inferInstance, hC⟩)).alpha g

/-- The isomorphisms are the double braidings of the objects of `C` with those of degree `g`. -/
theorem component_twist {G : Type t} [Group G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L)
    [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier) (g : G) (b : C.carrier)
    (m : (E.graded.componentModule g).carrier) :
    ((component E hC g).twist b m).hom.hom =
      (E.crossed.trivialBraiding (E.incl.obj b) (E.graded.incl_obj_mem b) m.obj).hom ≫
        (E.crossed.braiding g m.obj m.property (E.incl.obj b)).hom ≫
          ((E.liftIso g).hom.app b).hom ▷ m.obj :=
  Category.assoc _ _ _

/-- **The module categories of a categorical symmetry** are the components of a crossed extension
exactly when its fourth obstruction vanishes. -/
theorem exists_component_iff [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]
    (hC : HasTrivialMugerCenter C.carrier) {G : Type (max w t)} [Group G] [Finite G]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
    {M : G → SemisimpleModuleCat k C} (s : ∀ g, InducedAut (M g) (L.obj ⟨g⟩)) :
    (∃ E : LiftedExtension L, ∀ g, @SemisimpleModuleCat.IsEquivalent k _ C
        (reverseBraiding C.carrier) (E.graded.componentModule g) (M g)) ↔
      IsFourthObstruction.{w, w, w + 1, t} L 0 := by
  obtain ⟨x, hx, hx'⟩ := exists_fourthObstruction_liftedExtension_iff.{w, t} L hC
  rw [hx, eq_comm, ← hx']
  exact ⟨fun ⟨E, _⟩ => ⟨E⟩, fun ⟨E⟩ => ⟨E, fun g =>
    (isEquivalent_iff (component E hC g) (s g)).2 ⟨Iso.refl _⟩⟩⟩

end Symmetry

section Lines

open InversionExample groupCohomology FourthInvariant

attribute [local instance] linesBraided lines_isFusion lines_isSemisimple

/-- **A value**: the module category of inversion on the lines of `ℤ/3` has a single simple
object. -/
theorem rank_inversion {M : SemisimpleModuleCat ℂ lines} (s : InducedAut M inversionAut) :
    rank M.carrier = 1 := by
  let ω := mulAbelianCocycles₃.toCocycle cocycle
  have hx := VecG.isGroupOfSimples_single ℂ ω
  have e (g : Multiplicative (ZMod 3)) : Nonempty (inversionFunctor.obj (VecG.single ℂ ω g) ≅
      VecG.single ℂ ω g) ↔ g⁻¹ = g := hx.nonempty_iso_iff (g := g⁻¹)
  refine ((rank_eq s hx).trans (Nat.card_congr (Equiv.subtypeEquivRight e))).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide

/-- **Module categories in no crossed extension**: the group `(ℤ/3)²` acts on the lines of `ℤ/3` by
a symmetry without one. -/
theorem isEmpty_liftedExtension : IsEmpty (LiftedExtension CyclicLines.lineCocycle.lift) := by
  obtain ⟨z, hz⟩ := CyclicLines.exists_unitsOfCocycle₄_eq_phase
  obtain ⟨x, hx, hx'⟩ := exists_fourthObstruction_liftedExtension_iff.{0, 0}
    CyclicLines.lineCocycle.lift lines_hasTrivialMugerCenter
  refine ⟨fun E => ?_⟩
  have h := ((hx _).1 (CyclicLines.isFourthObstruction_lift hz)).trans (hx'.1 ⟨E⟩)
  exact CyclicLines.π_ne_neg hz (by rw [h, neg_zero])

/-- **A failed value**: identities in place of the double braidings do not send `C` to the identity
for the lines of `ℤ/3`. -/
theorem isEmpty_trivialTwists :
    IsEmpty { s : InducedAut (SemisimpleModuleCat.self lines)
        (𝟙_ (BraidedAutGroupoid ℂ lines.carrier)) // ∀ b m, (s.twist b m).hom = 𝟙 _ } :=
  ⟨fun ⟨s, h⟩ => doubleBraiding_single_ne_id (doubleBraiding_eq_id s h _ _)⟩

end Lines

end TensorCat.AlphaInductionSanity

end
