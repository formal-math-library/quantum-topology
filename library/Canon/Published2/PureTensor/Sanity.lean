/-
Tests for the pure tensors in relative tensor products.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.Products
import Canon.Lemmas.BraidedDualizability.FamilyDual.PullbackComposite
import Canon.Lemmas.BraidedDualizability.RelativeProductUnit
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.InheritedActionUnique
import Canon.Lemmas.PrTensor.InheritedActions
import Canon.Lemmas.PrTensor.UniversalTargetFinite
import Canon.Published2.PureTensor
import Canon.Published3.PrTensor.BalancedExtension
import Canon.Published3.TensorCat.BalancedRightModule

/-!
# Tests for pure tensors

* In the unit law `C ⊠_C N ≃ N` the canonical functor is the action `C × N → N`.
* The canonical functor to a relative Deligne–Kelly product detects natural transformations between
  cocontinuous linear functors, and every balanced functor factors through it.
* For families of vector spaces indexed by `I` and `J` the pure tensors are `(i, j) ↦ x i ⊗ y j`.
  Not every family indexed by `I × J` is of this form.
* The isomorphisms on pure tensors are natural, respect the balancing, the associators and the
  unitors, and determine the induced action among all actions. A left and a right action make a
  relative tensor product of locally presentable categories a bimodule category.
* In the unit law the induced right action is the given one, and `(c ⊠ n) ⊙ᵣ d ≅ c ⊠ (n ⊙ᵣ d)` is
  the middle associator. The multiplication of `C` induces the given left action. For vector spaces
  the dimensions are multiplied.
-/

namespace Published2.PureTensorSanity

open CategoryTheory Limits MonoidalCategory TensorCat PrTensor PrTensorLemmas PureTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe u

section UnitLaw

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [IsLocallyPresentable.{u} N]
  (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N))

/-- The action `C × N → N` exhibits `N` as the relative tensor product `C ⊠_C N`. -/
theorem isRelativeProduct_ofLeftAction :
    IsRelativeProduct (BalancedFunctor.ofLeftAction k C N h.isRightExactBilinear) :=
  .inr (isRelativeDeligneKellyProduct_ofLeftAction ‹_› h)

/-- In the unit law `C ⊠_C N ≃ N` the pure tensor `c ⊠ n` is `c ⊙ₗ n`. -/
theorem pureTensor_ofLeftAction (c : C) (n : N) :
    pureTensor (isRelativeProduct_ofLeftAction h) c n = c ⊙ₗ n :=
  rfl

/-- In the unit law `C ⊠_C N ≃ N` the canonical functor sends `(f, g)` to `f ⊙ₗₘ g`. -/
theorem canonicalFunctor_map_ofLeftAction {c c' : C} {n n' : N} (f : c ⟶ c') (g : n ⟶ n') :
    (canonicalFunctor (isRelativeProduct_ofLeftAction h)).map
      (Prod.mkHom f g : (c, n) ⟶ (c', n')) = f ⊙ₗₘ g :=
  (MonoidalLeftAction.actionHom_def f g).symm

end UnitLaw

section Universal

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
  {F : BalancedFunctor k C M N P} (hF : IsRelativeDeligneKellyProduct k F)

/-- Pure tensors detect natural transformations between cocontinuous linear functors on the relative
product. -/
theorem natTrans_ext_pureTensor {G G' : P ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (θ θ' : G ⟶ G')
    (h : ∀ (m : M) (n : N), θ.app (pureTensor (.inr hF) m n) = θ'.app (pureTensor (.inr hF) m n)) :
    θ = θ' :=
  hF.natTrans_ext hG hG' θ θ' h

/-- Every cocontinuous balanced functor on pairs factors through the canonical functor. -/
theorem exists_canonicalFunctor_comp_iso (G : BalancedFunctor k C M N L)
    (hG : IsCocontinuousBilinear k G.functor) :
    ∃ G' : P ⥤ L, IsCocontinuousLinear k G' ∧
      Nonempty (canonicalFunctor (.inr hF) ⋙ G' ≅ Functor.uncurry.obj G.functor) := by
  obtain ⟨G', hG', ⟨e⟩⟩ := hF.exists_factorization G hG
  let i : canonicalFunctor (.inr hF) ⋙ G' ≅
      Functor.uncurry.obj (F.postcomp G' hG'.isRightExactLinear).functor :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
      (Category.comp_id _).trans ((G'.map_comp _ _).trans (Category.id_comp _).symm)
  exact ⟨G', hG', ⟨i ≪≫ Functor.uncurry.mapIso (BalancedFunctor.functorIso e)⟩⟩

end Universal

section Families

open BraidedDualizability.FamilyDual

variable {k : Type u} [Field k] {I J : Type u}

attribute [local instance] famPreadditive famLinear

/-- The balanced functor of families `(x, y) ↦ ((i, j) ↦ x i ⊗ y j)`, where vector spaces act on
both sides. -/
noncomputable def families (k : Type u) [Field k] (I J : Type u) :
    letI := rightActionAlong (k := k) fun _ : I => PUnit.unit.{u + 1}
    letI := leftActionAlong (k := k) fun _ : J => PUnit.unit.{u + 1}
    BalancedFunctor k (Fam k PUnit.{u + 1}) (Fam k I) (Fam k J) (Fam k (I × J)) :=
  pointwiseBalanced (α := Prod.fst) (β := Prod.snd) fun _ => rfl

/-- The families indexed by the pairs are the relative tensor product over the vector spaces. -/
theorem isRelativeProduct_families (k : Type u) [Field k] (I J : Type u) :
    letI := rightActionAlong (k := k) fun _ : I => PUnit.unit.{u + 1}
    letI := leftActionAlong (k := k) fun _ : J => PUnit.unit.{u + 1}
    IsRelativeProduct (families k I J) := by
  let := rightActionAlong (k := k) fun _ : I => PUnit.unit.{u + 1}
  let := leftActionAlong (k := k) fun _ : J => PUnit.unit.{u + 1}
  refine .inr (BraidedDualizability.isRelativeDeligneKellyProduct_of_isDeligneKellyProduct _
    ((isDeligneKellyProduct_famTensor (k := k) (Equiv.refl (I × J))).of_iso ?_)
    (rightActionAlong_bilinear _).2 fun hG α β h => natTrans_ext_point hG fun s => ?_)
  · exact NatIso.ofComponents (fun x => NatIso.ofComponents (fun _ => Iso.refl _) fun {y y'} g =>
      funext fun r => by
        change (𝟙 (x r.1) ⊗ₘ g r.2) ≫ 𝟙 _ = 𝟙 _ ≫ x r.1 ◁ g r.2
        simp) fun {x x'} f => NatTrans.ext (funext fun y => funext fun r => by
        change (f r.1 ⊗ₘ 𝟙 (y r.2)) ≫ 𝟙 _ = 𝟙 _ ≫ f r.1 ▷ y r.2
        simp)
  · let e : point k s ≅ 𝟙_ (Fam k PUnit.{u + 1}) := isoMk fun _ => pointIso s
    rw [← cancel_mono (CategoryTheory.Functor.map _ e.hom), ← α.naturality, ← β.naturality, h]

/-- The members of a pure tensor of families. -/
theorem pureTensor_families (x : Fam k I) (y : Fam k J) (i : I) (j : J) :
    letI := rightActionAlong (k := k) fun _ : I => PUnit.unit.{u + 1}
    letI := leftActionAlong (k := k) fun _ : J => PUnit.unit.{u + 1}
    pureTensor (isRelativeProduct_families k I J) x y (i, j) = x i ⊗ y j :=
  rfl

/-- For an index type with two elements, the family that is the field on the diagonal and zero
elsewhere is not a pure tensor. -/
theorem not_essSurj_families {i j : I} (hij : i ≠ j) :
    letI := rightActionAlong (k := k) fun _ : I => PUnit.unit.{u + 1}
    letI := leftActionAlong (k := k) fun _ : I => PUnit.unit.{u + 1}
    ¬ (canonicalFunctor (isRelativeProduct_families k I I)).EssSurj := by
  classical
  intro h
  obtain ⟨⟨x, y⟩, ⟨e⟩⟩ := h.mem_essImage fun p : I × I =>
    if p.1 = p.2 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1}
  have r (p : I × I) :
      Module.rank k (x p.1) * Module.rank k (y p.2) = if p.1 = p.2 then 1 else 0 := by
    rw [← rank_tensorProduct']
    refine (((eval p).mapIso e).toLinearEquiv.rank_eq).trans ?_
    change Module.rank k ((if p.1 = p.2 then ModuleCat.of k k else ModuleCat.of k PUnit.{u + 1} :
      ModuleCat.{u} k) : Type u) = _
    by_cases hp : p.1 = p.2
    · rw [if_pos hp, if_pos hp]
      exact Module.rank_self k
    · rw [if_neg hp, if_neg hp]
      exact rank_subsingleton' k PUnit
  have h₁ := r (i, i)
  have h₂ := r (j, j)
  have h₃ := r (i, j)
  simp only [if_true, if_neg hij, mul_eq_zero] at h₁ h₂ h₃
  rcases h₃ with h₃ | h₃ <;> simp_all

end Families

section Induced

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] {F : BalancedFunctor k C M N P}

variable (hF : IsModuleProduct F)

section Right

variable {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [MonoidalRightAction D N]
  [BimoduleCategory C D N]
  (hN : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight N d))

/-- The isomorphisms `(m ⊠ n) ⊙ᵣ d ≅ m ⊠ (n ⊙ᵣ d)` are natural in the three variables. -/
theorem actRightIso_naturality {m m' : M} {n n' : N} {d d' : D} (f : m ⟶ m') (g : n ⟶ n')
    (x : d ⟶ d') :
    letI := hF.isUniversalFor.rightAction hN
    ((canonicalFunctor hF.isRelativeProduct).map (Prod.mkHom f g : (m, n) ⟶ (m', n')) ⊙ᵣₘ x) ≫
        (actRightIso hF hN m' n' d').hom =
      (actRightIso hF hN m n d).hom ≫
        (canonicalFunctor hF.isRelativeProduct).map
          (Prod.mkHom f (g ⊙ᵣₘ x) : (m, n ⊙ᵣ d) ⟶ (m', n' ⊙ᵣ d')) :=
  hF.isUniversalFor.rightIso_naturality hN f g x

/-- Moving `c` from `m` to `n` before or after `d` acts is the same, up to the middle associator of
`N`. -/
theorem actRightIso_balancing (m : M) (c : C) (n : N) (d : D) :
    letI := hF.isUniversalFor.rightAction hN
    (F.balancing m c n).hom ⊵ᵣ d ≫ (actRightIso hF hN m (c ⊙ₗ n) d).hom =
      (actRightIso hF hN (m ⊙ᵣ c) n d).hom ≫ (F.balancing m c (n ⊙ᵣ d)).hom ≫
        (F.functor.obj m).map (BimoduleCategory.middleAssocIso c n d).inv := by
  have hU := hF.isUniversalFor
  change ((hU.rightFunctor hN).obj d).map (F.balancing m c n).hom ≫
    (hU.rightIso hN d m (c ⊙ₗ n)).hom = (hU.rightIso hN d (m ⊙ᵣ c) n).hom ≫ _
  rw [hU.rightFunctor_map_balancing hN]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The action of a tensor product on a pure tensor comes from the associator of `N`. -/
theorem actRightIso_associator (m : M) (n : N) (d d' : D) :
    letI := hF.isUniversalFor.rightAction hN
    (αᵣ (pureTensor hF.isRelativeProduct m n) d d').hom ≫ (actRightIso hF hN m n d).hom ⊵ᵣ d' ≫
        (actRightIso hF hN m (n ⊙ᵣ d) d').hom =
      (actRightIso hF hN m n (d ⊗ d')).hom ≫ (F.functor.obj m).map (αᵣ n d d').hom := by
  have hU := hF.isUniversalFor
  refine (congrArg (· ≫ _) (hU.rightAssociator_hom_app hN d d' m n)).trans ?_
  change (_ ≫ _ ≫ _ ≫ ((hU.rightFunctor hN).obj d').map (hU.rightIso hN d m n).inv) ≫
    ((hU.rightFunctor hN).obj d').map (hU.rightIso hN d m n).hom ≫
      (hU.rightIso hN d' m (n ⊙ᵣ d)).hom = (hU.rightIso hN (d ⊗ d') m n).hom ≫ _
  simp

/-- The action of the unit on a pure tensor comes from the unitor of `N`. -/
theorem actRightIso_unitor (m : M) (n : N) :
    letI := hF.isUniversalFor.rightAction hN
    (ρᵣ (pureTensor hF.isRelativeProduct m n)).hom =
      (actRightIso hF hN m n (𝟙_ D)).hom ≫ (F.functor.obj m).map (ρᵣ n).hom :=
  hF.isUniversalFor.rightUnitor_hom_app hN m n

/-- A right action of `D` on the product for which `F` is a module functor is the induced one, by
exactly one isomorphism of module categories that respects the isomorphisms on pure tensors. -/
theorem existsUnique_rightLinear_rightAction [act : MonoidalRightAction D P]
    (hP : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight P d))
    (S : Published3.BalancedFunctor.RightModuleStructure F D) :
    letI := S.rightLinear
    ∃! T : @Functor.RightLinear P P _ _ (𝟭 P) D _ _ (hF.isUniversalFor.rightAction hN) act,
      ∀ (m : M) (n : N) (d : D), (actRightIso hF hN m n d).hom =
        @δᵣ P P _ _ (𝟭 P) D _ _ (hF.isUniversalFor.rightAction hN) act T.toOplaxRightLinear
            (pureTensor hF.isRelativeProduct m n) d ≫
          μᵣ (F.functor.obj m) n d := by
  let := S.rightLinear
  exact (existsUnique_congr fun _ => forall₃_congr fun m n d =>
      (Iso.comp_inv_eq (Functor.RightLinear.μᵣIso (F.functor.obj m) n d)).symm.trans eq_comm).2
    (hF.isUniversalFor.existsUnique_rightLinear hN hP S.naturality S.balancing)

end Right

section Left

variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [MonoidalLeftAction A M]
  [BimoduleCategory A C M]
  (hM : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft M a))

/-- The isomorphisms `a ⊙ₗ (m ⊠ n) ≅ (a ⊙ₗ m) ⊠ n` are natural in the three variables. -/
theorem actLeftIso_naturality {a a' : A} {m m' : M} {n n' : N} (x : a ⟶ a') (f : m ⟶ m')
    (g : n ⟶ n') :
    letI := hF.isUniversalFor.leftAction hM
    (x ⊙ₗₘ (canonicalFunctor hF.isRelativeProduct).map (Prod.mkHom f g : (m, n) ⟶ (m', n'))) ≫
        (actLeftIso hF hM a' m' n').hom =
      (actLeftIso hF hM a m n).hom ≫
        (canonicalFunctor hF.isRelativeProduct).map
          (Prod.mkHom (x ⊙ₗₘ f) g : (a ⊙ₗ m, n) ⟶ (a' ⊙ₗ m', n')) :=
  hF.isUniversalFor.leftIso_naturality hM x f g

/-- Moving `c` from `m` to `n` before or after `a` acts is the same, up to the middle associator of
`M`. -/
theorem actLeftIso_balancing (a : A) (m : M) (c : C) (n : N) :
    letI := hF.isUniversalFor.leftAction hM
    a ⊴ₗ (F.balancing m c n).hom ≫ (actLeftIso hF hM a m (c ⊙ₗ n)).hom =
      (actLeftIso hF hM a (m ⊙ᵣ c) n).hom ≫
        (F.functor.map (BimoduleCategory.middleAssocIso a m c).inv).app n ≫
          (F.balancing (a ⊙ₗ m) c n).hom := by
  have hU := hF.isUniversalFor
  change ((hU.leftFunctor hM).obj a).map (F.balancing m c n).hom ≫
    (hU.leftIso hM a m (c ⊙ₗ n)).hom = (hU.leftIso hM a (m ⊙ᵣ c) n).hom ≫ _
  rw [hU.leftFunctor_map_balancing hM]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The action of a tensor product on a pure tensor comes from the associator of `M`. -/
theorem actLeftIso_associator (a a' : A) (m : M) (n : N) :
    letI := hF.isUniversalFor.leftAction hM
    (αₗ a a' (pureTensor hF.isRelativeProduct m n)).hom ≫ a ⊴ₗ (actLeftIso hF hM a' m n).hom ≫
        (actLeftIso hF hM a (a' ⊙ₗ m) n).hom =
      (actLeftIso hF hM (a ⊗ a') m n).hom ≫ (F.functor.map (αₗ a a' m).hom).app n := by
  have hU := hF.isUniversalFor
  refine (congrArg (· ≫ _) (hU.leftAssociator_hom_app hM a a' m n)).trans ?_
  change (_ ≫ _ ≫ _ ≫ ((hU.leftFunctor hM).obj a).map (hU.leftIso hM a' m n).inv) ≫
    ((hU.leftFunctor hM).obj a).map (hU.leftIso hM a' m n).hom ≫
      (hU.leftIso hM a (a' ⊙ₗ m) n).hom = (hU.leftIso hM (a ⊗ a') m n).hom ≫ _
  simp

/-- The action of the unit on a pure tensor comes from the unitor of `M`. -/
theorem actLeftIso_unitor (m : M) (n : N) :
    letI := hF.isUniversalFor.leftAction hM
    (λₗ (pureTensor hF.isRelativeProduct m n)).hom =
      (actLeftIso hF hM (𝟙_ A) m n).hom ≫ (F.functor.map (λₗ m).hom).app n :=
  hF.isUniversalFor.leftUnitor_hom_app hM m n

/-- A left action of `A` on the product for which `F` is a module functor is the induced one, by
exactly one isomorphism of module categories that respects the isomorphisms on pure tensors. -/
theorem existsUnique_leftLinear_leftAction [act : MonoidalLeftAction A P]
    (hP : ∀ a : A, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft P a))
    [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) A]
    (hnat : ∀ (a : A) (m : M) {n n' : N} (g : n ⟶ n'),
      (F.functor.obj (a ⊙ₗ m)).map g ≫ δₗ (F.functor.flip.obj n') a m =
        δₗ (F.functor.flip.obj n) a m ≫ a ⊴ₗ (F.functor.obj m).map g)
    (hbal : ∀ (a : A) (m : M) (c : C) (n : N),
      (F.balancing (a ⊙ₗ m) c n).hom ≫ δₗ (F.functor.flip.obj (c ⊙ₗ n)) a m =
        (F.functor.map (BimoduleCategory.middleAssocIso a m c).hom).app n ≫
          δₗ (F.functor.flip.obj n) a (m ⊙ᵣ c) ≫ a ⊴ₗ (F.balancing m c n).hom) :
    ∃! T : @Functor.LeftLinear P P _ _ (𝟭 P) A _ _ (hF.isUniversalFor.leftAction hM) act,
      ∀ (a : A) (m : M) (n : N), (actLeftIso hF hM a m n).hom =
        @δₗ P P _ _ (𝟭 P) A _ _ (hF.isUniversalFor.leftAction hM) act T.toOplaxLeftLinear a
            (pureTensor hF.isRelativeProduct m n) ≫
          μₗ (F.functor.flip.obj n) a m :=
  (existsUnique_congr fun _ => forall₃_congr fun a m n =>
      (Iso.comp_inv_eq (Functor.LeftLinear.μₗIso (F.functor.flip.obj n) a m)).symm.trans
        eq_comm).2 (hF.isUniversalFor.existsUnique_leftLinear hM hP hnat hbal)

end Left

/-- Let `A` act on `M` and `D` on `N`. The two induced actions make the relative tensor product of
locally presentable categories a bimodule category, whose middle associators come from the
isomorphisms on pure tensors. -/
theorem exists_bimoduleCategory {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
    [Preadditive A] [Linear k A] [MonoidalLeftAction A M] [BimoduleCategory A C M]
    {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    [MonoidalRightAction D N] [BimoduleCategory C D N] (h : IsRelativeDeligneKellyProduct k F)
    (hM : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A M))
    (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction D N)) :
    have hF : IsModuleProduct F := .inr h
    letI := hF.isUniversalFor.leftAction hM.1
    letI := hF.isUniversalFor.rightAction hN.1
    ∃ _ : BimoduleCategory A D P, ∀ (a : A) (m : M) (n : N) (d : D),
      (actLeftIso hF hM.1 a m n).hom ⊵ᵣ d ≫ (actRightIso hF hN.1 (a ⊙ₗ m) n d).hom =
        (BimoduleCategory.middleAssocIso a (pureTensor hF.isRelativeProduct m n) d).hom ≫
          a ⊴ₗ (actRightIso hF hN.1 m n d).hom ≫
            (actLeftIso hF hM.1 a m (n ⊙ᵣ d)).hom := by
  have hF : IsModuleProduct F := .inr h
  have hU := hF.isUniversalFor
  let := hU.leftAction hM.1
  let := hU.rightAction hN.1
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := hU.leftAction_laws hM.1
  obtain ⟨s₁, s₂, s₃, s₄, s₅, s₆⟩ := hU.rightAction_laws hN.1
  obtain ⟨b, hb⟩ := exists_middleAssociator h (isCocontinuousBilinear_leftFunctor h hU hM)
    (isCocontinuousBilinear_rightFunctor h hU hN)
    (fun a m n => (actLeftIso hF hM.1 a m n).symm)
    (fun m n d => (actRightIso hF hN.1 m n d).symm)
    p₁ p₂ p₃ p₄ p₅ p₆ s₁ s₂ s₃ s₄ s₅ s₆
  refine ⟨b, fun a m n d => ?_⟩
  have e : ∀ {x y z v w : P} (α : x ≅ y) (β : y ≅ z) (γ : x ⟶ w) (δ : w ≅ v) (ε : v ≅ z),
      ε.inv ≫ δ.inv = β.inv ≫ α.inv ≫ γ → α.hom ≫ β.hom = γ ≫ δ.hom ≫ ε.hom :=
    fun α β γ δ ε h => by
      rw [Iso.eq_inv_comp, Iso.eq_inv_comp] at h
      simp [← h]
  exact e ((MonoidalRightAction.actionRight P d).mapIso (actLeftIso hF hM.1 a m n))
    (actRightIso hF hN.1 (a ⊙ₗ m) n d) _
    ((MonoidalLeftAction.actionLeft P a).mapIso (actRightIso hF hN.1 m n d))
    (actLeftIso hF hM.1 a m (n ⊙ᵣ d)) (hb a m n d)

section Extension

variable (Q : RelativeDeligneKellyProduct k C M N) {D : Type (u + 1)} [Category.{u} D]
  [MonoidalCategory D] [MonoidalRightAction D N] [BimoduleCategory C D N]
  (hN : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight N d))

/-- The universal functor of a relative Deligne–Kelly product induces actions. -/
theorem isModuleProduct_functor : IsModuleProduct Q.functor :=
  .inr Q.isUniversal

/-- On a relative tensor product of locally presentable categories, an object `d` acts by the
functor that the balanced functor `(m, n) ↦ m ⊠ (n ⊙ᵣ d)` induces in the sense of
`Published3.BalancedExtension`. -/
noncomputable def rightActionExtension (d : D) :
    Published3.BalancedExtension Q (rightShift Q.isUniversal.isCocontinuousBilinear hN d) :=
  have hQ := (isModuleProduct_functor Q).isUniversalFor
  { functor := @MonoidalRightAction.actionRight D Q.carrier _ _ _ (hQ.rightAction hN) d
    isCocontinuousLinear := hQ.isCocontinuousLinear_extend _
    iso := BalancedFunctor.isoMk (NatIso.ofComponents (fun m => NatIso.ofComponents
        (fun n => actRightIso (isModuleProduct_functor Q) hN m n d)
        (hQ.extendIso_naturality_right _ m))
      fun f => NatTrans.ext (funext (hQ.extendIso_naturality_left _ f)))
      (hQ.extendIso_balancing _) }

/-- The values of this extension at the pure tensors are given by the isomorphisms
`(m ⊠ n) ⊙ᵣ d ≅ m ⊠ (n ⊙ᵣ d)`. -/
theorem rightActionExtension_iso_app (m : M) (n : N) (d : D) :
    ((rightActionExtension Q hN d).iso.hom.natTrans.app m).app n =
      (actRightIso (isModuleProduct_functor Q) hN m n d).hom :=
  rfl

end Extension

end Induced

section UnitLawActions

variable {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [IsLocallyPresentable.{u} N]
  (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N))

/-- The action `C × N → N` is a relative tensor product of locally presentable categories. -/
theorem isModuleProduct_ofLeftAction :
    IsModuleProduct (BalancedFunctor.ofLeftAction k C N h.isRightExactBilinear) :=
  .inr (isRelativeDeligneKellyProduct_ofLeftAction ‹_› h)

variable {D : Type (u + 1)} [Category.{u} D] [MonoidalCategory D] [MonoidalRightAction D N]
  [BimoduleCategory C D N]
  (hN : ∀ d : D, IsCocontinuousLinear k (MonoidalRightAction.actionRight N d))

/-- In the unit law `C ⊠_C N ≃ N` the induced right action is the given one on `N`, and the
isomorphism on pure tensors is the middle associator `(c ⊙ₗ n) ⊙ᵣ d ≅ c ⊙ₗ (n ⊙ᵣ d)`. -/
theorem existsUnique_actRightIso_ofLeftAction :
    ∃! T : @Functor.RightLinear N N _ _ (𝟭 N) D _ _
        ((isModuleProduct_ofLeftAction h).isUniversalFor.rightAction hN) _,
      ∀ (c : C) (n : N) (d : D), (actRightIso (isModuleProduct_ofLeftAction h) hN c n d).hom =
        @δᵣ N N _ _ (𝟭 N) D _ _ ((isModuleProduct_ofLeftAction h).isUniversalFor.rightAction hN) _
            T.toOplaxRightLinear (c ⊙ₗ n) d ≫
          (BimoduleCategory.middleAssocIso c n d).hom := by
  have hb := BalancedFunctor.isBimoduleBalanced_ofLeftAction k C D N h.isRightExactBilinear
  exact (existsUnique_congr fun _ => forall₃_congr fun c n d =>
      (Iso.comp_inv_eq (BimoduleCategory.middleAssocIso c n d)).symm.trans eq_comm).2
    ((isModuleProduct_ofLeftAction h).isUniversalFor.existsUnique_rightLinear hN hN hb.2.1
      hb.2.2.2.2)

/-- In the unit law `C ⊠_C N ≃ N` the left action that is induced by the multiplication of `C` is
the given one on `N`, and the isomorphism on pure tensors is the associator
`c ⊙ₗ (c' ⊙ₗ n) ≅ (c ⊗ c') ⊙ₗ n`. -/
theorem existsUnique_actLeftIso_ofLeftAction
    (hC : ∀ c : C, IsCocontinuousLinear k (MonoidalLeftAction.actionLeft C c)) :
    ∃! T : @Functor.LeftLinear N N _ _ (𝟭 N) C _ _
        ((isModuleProduct_ofLeftAction h).isUniversalFor.leftAction hC) _,
      ∀ (c c' : C) (n : N), (actLeftIso (isModuleProduct_ofLeftAction h) hC c c' n).hom =
        @δₗ N N _ _ (𝟭 N) C _ _ ((isModuleProduct_ofLeftAction h).isUniversalFor.leftAction hC) _
            T.toOplaxLeftLinear c (c' ⊙ₗ n) ≫
          (αₗ c c' n).inv :=
  existsUnique_leftLinear_leftAction (isModuleProduct_ofLeftAction h) hC h.1
    (fun c c' _ _ g => by
      change (c ⊗ c') ⊴ₗ g ≫ (αₗ c c' _).hom = (αₗ c c' _).hom ≫ c ⊴ₗ c' ⊴ₗ g
      simp)
    fun c c₁ c₂ n => by
      change (αₗ (c ⊗ c₁) c₂ n).hom ≫ (αₗ c c₁ (c₂ ⊙ₗ n)).hom =
        (α_ c c₁ c₂).hom ⊵ₗ n ≫ (αₗ c (c₁ ⊗ c₂) n).hom ≫ c ⊴ₗ (αₗ c₁ c₂ n).hom
      rw [MonoidalLeftAction.associator_actionHom]

end UnitLawActions

section Vect

variable {k : Type u} [Field k]

/-- The tensor product of vector spaces is a relative tensor product of locally presentable
categories. -/
theorem isModuleProduct_vect :
    IsModuleProduct (BalancedFunctor.ofLeftAction k (ModuleCat.{u} k) (ModuleCat.{u} k)
      (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.isRightExactBilinear) :=
  have := (isPrTensor_moduleCat k).locallyPresentable
  isModuleProduct_ofLeftAction (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor

/-- Vector spaces act on a pure tensor of vector spaces by the tensor product: the dimensions are
multiplied. -/
theorem rank_rightAction (X Y Z : ModuleCat.{u} k) :
    Module.rank k ((isModuleProduct_vect.isUniversalFor.rightAction
        (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.2).actionObj (X ⊗ Y) Z) =
      Module.rank k X * Module.rank k Y * Module.rank k Z := by
  refine (actRightIso isModuleProduct_vect
    (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor.2 X Y
      Z).toLinearEquiv.rank_eq.trans ?_
  change Module.rank k (TensorProduct k X (TensorProduct k Y Z)) = _
  rw [rank_tensorProduct', rank_tensorProduct', mul_assoc]

end Vect

end Published2.PureTensorSanity
