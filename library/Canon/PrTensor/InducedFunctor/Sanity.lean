/-
Tests for the functors induced on composites of bimodule categories and of centered bimodule
categories.
-/
import Canon.PrTensor.InducedFunctor
import Canon.Lemmas.PrTensor.Bimodule
import Canon.Lemmas.PrTensor.BimodZero
import Canon.Lemmas.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.InducedFunctorCentered
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.InducedFunctorOneSided
import Canon.Lemmas.PrTensor.InducedFunctorUnique
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.RepVectCentral
import Canon.Lemmas.PrTensor.TwistedTensor
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorComp

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

namespace BimodCatB

variable {A B C : TensCat k} {M M' M'' : BimodCatB A B} {N N' N'' : BimodCatB B C}
  {Q Q' Q'' : BimodCatB A C}

/-- The relation is the relation `TensorCat.IsInducedFunctor` between bimodule functors, for
arbitrary balanced functors, taken for the universal balanced functors of the two
composites. -/
theorem isInducedFunctor_iff (c : Composite M N Q) (c' : Composite M' N' Q') (F : M ⟶ M')
    (G : N ⟶ N') (H : Q ⟶ Q') :
    IsInducedFunctor c c' F G H ↔
      TensorCat.IsInducedFunctor c.functor c'.functor F.toBimoduleFunctor G.toBimoduleFunctor
        H.toBimoduleFunctor :=
  Iff.rfl

/-- The identity functors induce the identity functor on a composite. -/
theorem isInducedFunctor_id (c : Composite M N Q) : IsInducedFunctor c c (𝟙 M) (𝟙 N) (𝟙 Q) :=
  TensorCat.isInducedFunctor_id c.functor

/-- Induced functors compose: if `H` is induced by `F` and `G` and `H'` is induced by `F'`
and `G'`, then `H ≫ H'` is induced by `F ≫ F'` and `G ≫ G'`. -/
theorem IsInducedFunctor.comp {c : Composite M N Q} {c' : Composite M' N' Q'}
    {c'' : Composite M'' N'' Q''} {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} {F' : M' ⟶ M''}
    {G' : N' ⟶ N''} {H' : Q' ⟶ Q''} (h : IsInducedFunctor c c' F G H)
    (h' : IsInducedFunctor c' c'' F' G' H') :
    IsInducedFunctor c c'' (F ≫ F') (G ≫ G') (H ≫ H') :=
  TensorCat.IsInducedFunctor.comp h h'

/-- The left unit law: on the composites `A ⊠ M ≃ M` and `A ⊠ M' ≃ M'` given by the left
actions, a bimodule functor `F : M ⟶ M'` is induced by the identity functor of `A` and `F`;
the comparison isomorphisms `F (a ⊙ₗ m) ≅ a ⊙ₗ F m` are the left lineator of `F`. -/
theorem isInducedFunctor_ofLeftAction {M M' : BimodCatB A B} (F : M ⟶ M') :
    IsInducedFunctor (Composite.ofLeftAction M) (Composite.ofLeftAction M') (𝟙 (regular A)) F
      F :=
  TensorCat.isInducedFunctor_ofLeftAction _ _ F.toBimoduleFunctor

/-- The right unit law: on the composites `M ⊠ B ≃ M` and `M' ⊠ B ≃ M'` given by the right
actions, a bimodule functor `F : M ⟶ M'` is induced by `F` and the identity functor of `B`;
the comparison isomorphisms `F (m ⊙ᵣ b) ≅ F m ⊙ᵣ b` are the right lineator of `F`. -/
theorem isInducedFunctor_ofRightAction {M M' : BimodCatB A B} (F : M ⟶ M') :
    IsInducedFunctor (Composite.ofRightAction M) (Composite.ofRightAction M') F
      (𝟙 (regular B)) F :=
  TensorCat.isInducedFunctor_ofRightAction _ _ F.toBimoduleFunctor

/-- A bimodule functor induced on composites takes `m ⊠ n` to `F m ⊠ G n`, up to
isomorphism. -/
theorem IsInducedFunctor.nonempty_obj_iso {c : Composite M N Q} {c' : Composite M' N' Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} (h : IsInducedFunctor c c' F G H) (m : M.carrier)
    (n : N.carrier) :
    Nonempty (H.toBimoduleFunctor.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toBimoduleFunctor.toFunctor.obj n)) :=
  h.elim fun e _ => ⟨e m n⟩

/-- The zero functor is not induced on composites by bimodule functors `F` and `G`, unless
all the objects `F m ⊠ G n` are zero. -/
theorem not_isInducedFunctor_zeroBimodHom (c : Composite M N Q) (c' : Composite M' N' Q')
    (F : M ⟶ M') (G : N ⟶ N') (m : M.carrier) (n : N.carrier)
    (h0 : ¬ Limits.IsZero
      ((c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toBimoduleFunctor.toFunctor.obj n))) :
    ¬ IsInducedFunctor c c' F G (PrTensorLemmas.zeroBimodHom Q Q') := fun h =>
  (h.nonempty_obj_iso m n).elim fun e =>
    h0 ((PrTensorLemmas.isZero_bimodZeroObject Q').of_iso e.symm)

/-- The zero functor is not induced by the identity functors on the composite of the
identity bimodule category of a tensor category with itself, if the unit object is not
zero: the induced functor takes `𝟙 ⊗ 𝟙` to `𝟙 ⊗ 𝟙`, up to isomorphism. -/
theorem not_isInducedFunctor_zero (A : TensCat k) (h0 : ¬ Limits.IsZero (𝟙_ A.carrier)) :
    ¬ IsInducedFunctor (Composite.ofLeftAction (regular A)) (Composite.ofLeftAction (regular A))
      (𝟙 (regular A)) (𝟙 (regular A)) (PrTensorLemmas.zeroBimodHom (regular A) (regular A)) :=
  not_isInducedFunctor_zeroBimodHom _ _ _ _ (𝟙_ A.carrier) (𝟙_ A.carrier) fun hz =>
    h0 (hz.of_iso (λ_ (𝟙_ A.carrier)).symm)

/-- For the vector spaces over `k`, the zero functor is not induced by the identity functors
on the composite `Vect ⊠ Vect ≃ Vect`. -/
theorem not_isInducedFunctor_zero_vect (k : Type u) [Field k] :
    ¬ IsInducedFunctor (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      (Composite.ofLeftAction (regular (BrTensCat.vect k).toTensCat))
      (𝟙 (regular (BrTensCat.vect k).toTensCat)) (𝟙 (regular (BrTensCat.vect k).toTensCat))
      (PrTensorLemmas.zeroBimodHom _ _) :=
  not_isInducedFunctor_zero _ (PrTensorLemmas.not_isZero_tensorUnit_moduleCat k)

/-- The functor induced on composites by two bimodule functors is unique up to isomorphism
of bimodule functors: two bimodule functors induced by the same pair are isomorphic
1-morphisms of the bicategory of bimodule categories, that is, there is an invertible
bimodule transformation between them. -/
theorem IsInducedFunctor.nonempty_iso {c : Composite M N Q} {c' : Composite M' N' Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H H' : Q ⟶ Q'} (h : IsInducedFunctor c c' F G H)
    (h' : IsInducedFunctor c c' F G H') : Nonempty (H ≅ H') := by
  have := Q'.isLocallyPresentable
  have hH : IsCocontinuousLinear k H.toBimoduleFunctor.toFunctor :=
    ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
      H.preservesColimits⟩
  have hH' : IsCocontinuousLinear k H'.toBimoduleFunctor.toFunctor :=
    ⟨H'.toBimoduleFunctor.isRightExactLinear.1, H'.toBimoduleFunctor.isRightExactLinear.2.1,
      H'.preservesColimits⟩
  obtain ⟨η⟩ := PrTensorLemmas.nonempty_bimoduleFunctor_iso_of_isInducedFunctor
    c.isRelativeDeligneKellyProduct hH hH' Q.leftAction_bilinear.1 Q.rightAction_bilinear.1
    Q'.leftAction_bilinear.1 Q'.rightAction_bilinear.1 h h'
  exact ⟨⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩⟩

/-- A bimodule functor isomorphic to a functor induced by `F` and `G` is induced by `F` and
`G`. -/
theorem IsInducedFunctor.of_iso {c : Composite M N Q} {c' : Composite M' N' Q'} {F : M ⟶ M'}
    {G : N ⟶ N'} {H H' : Q ⟶ Q'} (η : H ≅ H') (h : IsInducedFunctor c c' F G H) :
    IsInducedFunctor c c' F G H' :=
  TensorCat.IsInducedFunctor.of_iso ⟨η.hom, η.inv, η.hom_inv_id, η.inv_hom_id⟩ h

/-- The functors induced by `F` and `G` form one isomorphism class of bimodule functors: if
`H₀` is induced by `F` and `G`, then `H` is induced by `F` and `G` exactly when `H` is
isomorphic to `H₀`. -/
theorem IsInducedFunctor.iff_nonempty_iso {c : Composite M N Q} {c' : Composite M' N' Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H₀ : Q ⟶ Q'} (h₀ : IsInducedFunctor c c' F G H₀) (H : Q ⟶ Q') :
    IsInducedFunctor c c' F G H ↔ Nonempty (H ≅ H₀) :=
  ⟨fun h => h.nonempty_iso h₀, fun ⟨η⟩ => h₀.of_iso η.symm⟩

/-- The functors induced by the identity functors on a composite are the bimodule functors
isomorphic to the identity functor. -/
theorem isInducedFunctor_id_iff (c : Composite M N Q) (H : Q ⟶ Q) :
    IsInducedFunctor c c (𝟙 M) (𝟙 N) H ↔ Nonempty (H ≅ 𝟙 Q) :=
  (isInducedFunctor_id c).iff_nonempty_iso H

/-- The value of the composition with an identity: on the composites `A ⊠ M ≃ M` and
`A ⊠ M' ≃ M'` given by the left actions, the functors induced by the identity functor of `A`
and a bimodule functor `F : M ⟶ M'` are the bimodule functors isomorphic to `F`. -/
theorem isInducedFunctor_ofLeftAction_iff {M M' : BimodCatB A B} (F H : M ⟶ M') :
    IsInducedFunctor (Composite.ofLeftAction M) (Composite.ofLeftAction M') (𝟙 (regular A)) F
      H ↔ Nonempty (H ≅ F) :=
  (isInducedFunctor_ofLeftAction F).iff_nonempty_iso H

/-- The value of the composition with an identity on the other side: on the composites
`M ⊠ B ≃ M` and `M' ⊠ B ≃ M'` given by the right actions, the functors induced by a bimodule
functor `F : M ⟶ M'` and the identity functor of `B` are the bimodule functors isomorphic to
`F`. -/
theorem isInducedFunctor_ofRightAction_iff {M M' : BimodCatB A B} (F H : M ⟶ M') :
    IsInducedFunctor (Composite.ofRightAction M) (Composite.ofRightAction M') F
      (𝟙 (regular B)) H ↔ Nonempty (H ≅ F) :=
  (isInducedFunctor_ofRightAction F).iff_nonempty_iso H

/-- Existence: every pair of bimodule functors induces a bimodule functor on composites, the
factorization of `(m, n) ↦ F m ⊠ G n` through the universal balanced functor of the
composite. -/
theorem exists_isInducedFunctor (c : Composite M N Q) (c' : Composite M' N' Q') (F : M ⟶ M')
    (G : N ⟶ N') : ∃ H : Q ⟶ Q', IsInducedFunctor c c' F G H :=
  PrTensorLemmas.exists_bimodCatHom_isInducedFunctor c c' F G

/-- The functor induced by `F` and `G` exists and is unique up to isomorphism: there is a
bimodule functor `H` such that the bimodule functors induced by `F` and `G` are exactly
those isomorphic to `H`. The relation is the graph of an operation on isomorphism classes of
bimodule functors. -/
theorem exists_forall_isInducedFunctor_iff (c : Composite M N Q) (c' : Composite M' N' Q')
    (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : Q ⟶ Q', ∀ H' : Q ⟶ Q', IsInducedFunctor c c' F G H' ↔ Nonempty (H' ≅ H) :=
  (exists_isInducedFunctor c c' F G).elim fun H h => ⟨H, h.iff_nonempty_iso⟩

/-- The functors induced by the identity functors between two composites of the same
bimodule categories are inverse to each other up to isomorphism. -/
theorem IsInducedFunctor.nonempty_comp_iso_id {Q₂ : BimodCatB A C} {c : Composite M N Q}
    {c₂ : Composite M N Q₂} {H : Q ⟶ Q₂} {H' : Q₂ ⟶ Q}
    (h : IsInducedFunctor c c₂ (𝟙 M) (𝟙 N) H) (h' : IsInducedFunctor c₂ c (𝟙 M) (𝟙 N) H') :
    Nonempty (H ≫ H' ≅ 𝟙 Q) ∧ Nonempty (H' ≫ H ≅ 𝟙 Q₂) :=
  ⟨((h.comp h').nonempty_iso ((isInducedFunctor_id c).comp (isInducedFunctor_id c))).map
      (· ≪≫ Bicategory.leftUnitor (𝟙 Q)),
    ((h'.comp h).nonempty_iso ((isInducedFunctor_id c₂).comp (isInducedFunctor_id c₂))).map
      (· ≪≫ Bicategory.leftUnitor (𝟙 Q₂))⟩

/-- The composite of two bimodule categories is unique up to equivalence: if `c` and `c₂`
present `Q` and `Q₂` as composites of the same `M` and `N`, the identity functors induce
bimodule functors `Q ⟶ Q₂` and `Q₂ ⟶ Q` that are inverse to each other up to
isomorphism. -/
theorem exists_comp_iso_id_of_composite {Q₂ : BimodCatB A C} (c : Composite M N Q)
    (c₂ : Composite M N Q₂) :
    ∃ (H : Q ⟶ Q₂) (H' : Q₂ ⟶ Q), IsInducedFunctor c c₂ (𝟙 M) (𝟙 N) H ∧
      IsInducedFunctor c₂ c (𝟙 M) (𝟙 N) H' ∧ Nonempty (H ≫ H' ≅ 𝟙 Q) ∧
        Nonempty (H' ≫ H ≅ 𝟙 Q₂) := by
  obtain ⟨H, h⟩ := exists_isInducedFunctor c c₂ (𝟙 M) (𝟙 N)
  obtain ⟨H', h'⟩ := exists_isInducedFunctor c₂ c (𝟙 M) (𝟙 N)
  exact ⟨H, H', h, h', h.nonempty_comp_iso_id h'⟩

/-- The notion for a right and a left module category back: forgetting the outer actions,
the functor induced by `F` and `G` is the functor through which `(m, n) ↦ F m ⊠ G n` factors
by the universal property of the relative tensor product. Every cocontinuous linear functor
`H₀ : Q ⥤ Q'` with isomorphisms `H₀ (m ⊠ n) ≅ F m ⊠ G n` that are natural in `m` and in `n`
and compatible with the balancings is isomorphic to the underlying functor of every bimodule
functor induced by `F` and `G`. -/
theorem IsInducedFunctor.nonempty_iso_of_isBalancedComparison {c : Composite M N Q}
    {c' : Composite M' N' Q'} {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'}
    (h : IsInducedFunctor c c' F G H) {H₀ : Q.carrier ⥤ Q'.carrier}
    (hH₀ : IsCocontinuousLinear k H₀)
    {e : ∀ (m : M.carrier) (n : N.carrier), H₀.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toBimoduleFunctor.toFunctor.obj m)).obj
        (G.toBimoduleFunctor.toFunctor.obj n)}
    (he : PrTensorLemmas.IsBalancedComparison c.functor
      (PrTensorLemmas.restrictBalanced c'.functor F.toBimoduleFunctor G.toBimoduleFunctor)
      H₀ e) :
    Nonempty (H.toBimoduleFunctor.toFunctor ≅ H₀) := by
  obtain ⟨e', he'⟩ := h
  have := Q'.isLocallyPresentable
  have hH : IsCocontinuousLinear k H.toBimoduleFunctor.toFunctor :=
    ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
      H.preservesColimits⟩
  exact PrTensorLemmas.nonempty_iso_of_isBalancedComparison c.isRelativeDeligneKellyProduct hH
    hH₀ (PrTensorLemmas.isBalancedComparison_of_isInducedFunctorIso he') he

/-- The left lineator of an induced functor is determined by those of the functors inducing
it. For a central algebra `C` whose tensor product is braided, and a monoidal natural
automorphism `τ` of the identity functor of `C` that is the identity on the values of the
central functor, the identity functor of `C` with left lineator `τ_c ▷ m` is induced by the
identity functors, on the composite of the identity bimodule category of `C` with itself
that the tensor product presents, only if `τ` is the identity. -/
theorem IsInducedFunctor.app_eq_id_of_twistedIdHom {A B : BrTensCat k} (C : CentralAlg A B)
    [BraidedCategory C.carrier] (τ : 𝟭 C.carrier ≅ 𝟭 C.carrier) [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A.carrier × B.bop.carrier, τ.hom.app (C.functor.obj p).1 = 𝟙 _)
    (h : IsInducedFunctor (Composite.ofLeftAction (regular C.toTensCat))
      (Composite.ofLeftAction (regular C.toTensCat)) (𝟙 (regular C.toTensCat))
      (𝟙 (regular C.toTensCat)) (PrTensorLemmas.twistedIdHom C τ hτ).toHom) (x : C.carrier) :
    τ.hom.app x = 𝟙 _ := by
  obtain ⟨e, hnat, hbal, hl, hr⟩ := h
  let e' : ∀ m n : C.carrier, m ⊗ n ≅ m ⊗ n := fun m n => e m n
  refine @PrTensorLemmas.eq_id_of_comp_associator C.carrier _ _ _ e' (fun x => τ.hom.app x)
    (fun {m m' n n'} f g => hnat f g) (fun m d n => ?_) (fun x m n => ?_) (fun m n y => ?_) x
  · have h1 : (α_ m d n).hom ≫ (e' m (d ⊗ n)).hom ≫ (m ◁ 𝟙 (d ⊗ n)) =
        (e' (m ⊗ d) n).hom ≫ (𝟙 (m ⊗ d) ▷ n) ≫ (α_ m d n).hom := hbal m d n
    simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
      Category.id_comp] at h1
    exact h1
  · have h1 : (α_ x m n).hom ≫ (τ.hom.app x ▷ (m ⊗ n)) ≫ (x ◁ (e' m n).hom) =
        (e' (x ⊗ m) n).hom ≫ (𝟙 (x ⊗ m) ▷ n) ≫ (α_ x m n).hom := hl x m n
    simp only [id_whiskerRight, Category.id_comp] at h1
    exact h1
  · have h1 : (α_ m n y).inv ≫ 𝟙 _ ≫ ((e' m n).hom ▷ y) =
        (e' m (n ⊗ y)).hom ≫ (m ◁ 𝟙 (n ⊗ y)) ≫ (α_ m n y).inv := hr m n y
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1
    exact h1

/-- An induced functor has the induced left lineator. For a commutative group `G` and
`g ≠ 1`, the identity functor of the representations of `G`, with the left lineator twisted
by the action of `g`, is not induced by the identity functors on the composite of the
identity bimodule category of the representations of `G` with itself. -/
theorem not_isInducedFunctor_repVectTwistedIdHom {G : Type} [CommGroup G] {g : G}
    (hg : g ≠ 1) :
    ¬ IsInducedFunctor
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (PrTensorLemmas.repVectTwistedIdHom k g).toHom := by
  intro h
  have hb : BraidedCategory (PrTensorLemmas.repVectCentralAlg k G).carrier :=
    (inferInstance : BraidedCategory (Action (ModuleCat.{u} k) G))
  have hm : NatTrans.IsMonoidal (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g).hom :=
    PrTensorLemmas.isMonoidal_actionCentralAut g
  exact PrTensorLemmas.actionCentralAut_hom_app_functionRep_ne_id k G hg
    (@IsInducedFunctor.app_eq_id_of_twistedIdHom k _ _ _ (PrTensorLemmas.repVectCentralAlg k G)
      hb (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g) hm
      (PrTensorLemmas.actionCentralAut_hom_app_repVectCentralAlg k g) h
      (PrTensorLemmas.functionRep k G))

/-- The lineators are part of a bimodule functor: for a commutative group `G` and `g ≠ 1`,
the identity functor of the representations of `G` with the left lineator twisted by the
action of `g` is not isomorphic, as a bimodule functor, to the identity functor with its
identity lineators, although the two have the same underlying functor. -/
theorem isEmpty_iso_repVectTwistedIdHom {G : Type} [CommGroup G] {g : G} (hg : g ≠ 1) :
    IsEmpty ((PrTensorLemmas.repVectTwistedIdHom k g).toHom ≅
      𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat)) :=
  ⟨fun η => not_isInducedFunctor_repVectTwistedIdHom hg
    ((isInducedFunctor_id_iff (Composite.ofLeftAction _) _).2 ⟨η⟩)⟩

/-- A functor with a non-trivial lineator that is induced. For a commutative group `G` and
`g` in `G`, the identity functor of the representations of `G` with the left lineator
twisted by the action of `g` is induced, on the composite of the identity bimodule category
with itself, by the identity functor and the twisted identity functor itself: the left unit
law. By `not_isInducedFunctor_repVectTwistedIdHom` it is not induced by the two identity
functors when `g ≠ 1`. -/
theorem isInducedFunctor_repVectTwistedIdHom {G : Type} [CommGroup G] (g : G) :
    IsInducedFunctor
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (PrTensorLemmas.repVectTwistedIdHom k g).toHom
      (PrTensorLemmas.repVectTwistedIdHom k g).toHom :=
  isInducedFunctor_ofLeftAction _

/-- The right lineator of an induced functor is determined by those of the functors inducing
it. For a central algebra `C` whose tensor product is braided, and a monoidal natural
automorphism `τ` of the identity functor of `C` that is the identity on the values of the
central functor, the identity functor of `C` with right lineator `m ◁ τ_c` is induced by the
identity functors, on the composite of the identity bimodule category of `C` with itself
that the tensor product presents, only if `τ` is the identity. -/
theorem IsInducedFunctor.app_eq_id_of_twistedIdHomRight {A B : BrTensCat k}
    (C : CentralAlg A B) [BraidedCategory C.carrier] (τ : 𝟭 C.carrier ≅ 𝟭 C.carrier)
    [NatTrans.IsMonoidal τ.hom]
    (hτ : ∀ p : A.carrier × B.bop.carrier, τ.hom.app (C.functor.obj p).1 = 𝟙 _)
    (h : IsInducedFunctor (Composite.ofLeftAction (regular C.toTensCat))
      (Composite.ofLeftAction (regular C.toTensCat)) (𝟙 (regular C.toTensCat))
      (𝟙 (regular C.toTensCat)) (PrTensorLemmas.twistedIdHomRight C τ hτ).toHom)
    (y : C.carrier) : τ.hom.app y = 𝟙 _ := by
  obtain ⟨e, hnat, hbal, hl, hr⟩ := h
  let e' : ∀ m n : C.carrier, m ⊗ n ≅ m ⊗ n := fun m n => e m n
  refine @PrTensorLemmas.eq_id_of_comp_associator_right C.carrier _ _ _ e'
    (fun y => τ.hom.app y) (fun {m m' n n'} f g => hnat f g) (fun m d n => ?_)
    (fun x m n => ?_) (fun m n y => ?_) y
  · have h1 : (α_ m d n).hom ≫ (e' m (d ⊗ n)).hom ≫ (m ◁ 𝟙 (d ⊗ n)) =
        (e' (m ⊗ d) n).hom ≫ (𝟙 (m ⊗ d) ▷ n) ≫ (α_ m d n).hom := hbal m d n
    simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.comp_id,
      Category.id_comp] at h1
    exact h1
  · have h1 : (α_ x m n).hom ≫ 𝟙 _ ≫ (x ◁ (e' m n).hom) =
        (e' (x ⊗ m) n).hom ≫ (𝟙 (x ⊗ m) ▷ n) ≫ (α_ x m n).hom := hl x m n
    simp only [id_whiskerRight, Category.id_comp] at h1
    exact h1
  · have h1 : (α_ m n y).inv ≫ ((m ⊗ n) ◁ τ.hom.app y) ≫ ((e' m n).hom ▷ y) =
        (e' m (n ⊗ y)).hom ≫ (m ◁ 𝟙 (n ⊗ y)) ≫ (α_ m n y).inv := hr m n y
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h1
    exact h1

/-- An induced functor has the induced right lineator. For a commutative group `G` and
`g ≠ 1`, the identity functor of the representations of `G`, with the right lineator twisted
by the action of `g`, is not induced by the identity functors on the composite of the
identity bimodule category of the representations of `G` with itself. -/
theorem not_isInducedFunctor_repVectTwistedIdHomRight {G : Type} [CommGroup G] {g : G}
    (hg : g ≠ 1) :
    ¬ IsInducedFunctor
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (PrTensorLemmas.repVectTwistedIdHomRight k g).toHom := by
  intro h
  have hb : BraidedCategory (PrTensorLemmas.repVectCentralAlg k G).carrier :=
    (inferInstance : BraidedCategory (Action (ModuleCat.{u} k) G))
  have hm : NatTrans.IsMonoidal (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g).hom :=
    PrTensorLemmas.isMonoidal_actionCentralAut g
  exact PrTensorLemmas.actionCentralAut_hom_app_functionRep_ne_id k G hg
    (@IsInducedFunctor.app_eq_id_of_twistedIdHomRight k _ _ _
      (PrTensorLemmas.repVectCentralAlg k G) hb
      (PrTensorLemmas.actionCentralAut (ModuleCat.{u} k) g) hm
      (PrTensorLemmas.actionCentralAut_hom_app_repVectCentralAlg k g) h
      (PrTensorLemmas.functionRep k G))

/-- A functor with a non-trivial right lineator that is induced. For a commutative group `G`
and `g` in `G`, the identity functor of the representations of `G` with the right lineator
twisted by the action of `g` is induced, on the composite of the identity bimodule category
with itself, by the identity functor and the twisted identity functor itself: the left unit
law. By `not_isInducedFunctor_repVectTwistedIdHomRight` it is not induced by the two identity
functors when `g ≠ 1`. -/
theorem isInducedFunctor_repVectTwistedIdHomRight {G : Type} [CommGroup G] (g : G) :
    IsInducedFunctor
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (Composite.ofLeftAction (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (𝟙 (regular (PrTensorLemmas.repVectCentralAlg k G).toTensCat))
      (PrTensorLemmas.repVectTwistedIdHomRight k g).toHom
      (PrTensorLemmas.repVectTwistedIdHomRight k g).toHom :=
  isInducedFunctor_ofLeftAction _

end BimodCatB

namespace CenteredBimod

variable {A B : BrTensCat k} {C D E : CentralAlg A B} {M M' : CenteredBimod C D}
  {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- For centered bimodule categories the relation is `BimodCatB.IsInducedFunctor` between the
underlying bimodule functors, on the underlying composites of bimodule categories. -/
theorem isInducedFunctor_iff (c : Composite M N Q) (c' : Composite M' N' Q') (F : M ⟶ M')
    (G : N ⟶ N') (H : Q ⟶ Q') :
    IsInducedFunctor c c' F G H ↔
      BimodCatB.IsInducedFunctor c.toComposite c'.toComposite F.toHom G.toHom H.toHom :=
  Iff.rfl

/-- The functor induced on composites by two centered bimodule functors is unique up to
isomorphism of centered bimodule functors: two centered bimodule functors induced by the same
pair are isomorphic 1-morphisms of the bicategory of centered bimodule categories. -/
theorem IsInducedFunctor.nonempty_iso {c : Composite M N Q} {c' : Composite M' N' Q'}
    {F : M ⟶ M'} {G : N ⟶ N'} {H H' : Q ⟶ Q'} (h : IsInducedFunctor c c' F G H)
    (h' : IsInducedFunctor c c' F G H') : Nonempty (H ≅ H') :=
  PrTensorLemmas.nonempty_iso_of_isInducedFunctor c c' h h'

/-- The centered structures do not enter the relation: a bimodule functor `H₀` between the
underlying bimodule categories of two composites of centered bimodule categories that is
induced by the underlying functors of two centered bimodule functors `F` and `G` commutes
with the centered structures of the composites, so it is the underlying functor of a
centered bimodule functor induced by `F` and `G`. -/
theorem exists_toHom_eq_of_isInducedFunctor (c : Composite M N Q) (c' : Composite M' N' Q')
    (F : M ⟶ M') (G : N ⟶ N') (H₀ : Q.toBimodCatB ⟶ Q'.toBimodCatB)
    (h : BimodCatB.IsInducedFunctor c.toComposite c'.toComposite F.toHom G.toHom H₀) :
    ∃ H : Q ⟶ Q', H.toHom = H₀ ∧ IsInducedFunctor c c' F G H :=
  ⟨⟨H₀, PrTensorLemmas.centering_comm_of_isInducedFunctor c c' F G H₀ h⟩, rfl, h⟩

/-- Existence for centered bimodule categories: every pair of centered bimodule functors
induces a centered bimodule functor on composites. -/
theorem exists_isInducedFunctor (c : Composite M N Q) (c' : Composite M' N' Q') (F : M ⟶ M')
    (G : N ⟶ N') : ∃ H : Q ⟶ Q', IsInducedFunctor c c' F G H :=
  PrTensorLemmas.exists_isInducedFunctor c c' F G

/-- The left unit law for centered bimodule categories: on the composites `C ⊠ M ≃ M` and
`C ⊠ M' ≃ M'` given by the left actions, a centered bimodule functor `F : M ⟶ M'` is induced
by the identity functor of `C` and `F`. -/
theorem isInducedFunctor_ofLeftAction {M M' : CenteredBimod C D} (F : M ⟶ M') :
    IsInducedFunctor (Composite.ofLeftAction M) (Composite.ofLeftAction M') (𝟙 (regular C)) F
      F :=
  BimodCatB.isInducedFunctor_ofLeftAction F.toHom

end CenteredBimod

end PrTensor
