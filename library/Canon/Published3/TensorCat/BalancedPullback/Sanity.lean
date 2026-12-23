/-
Tests for the pullback of balanced functors.
-/
import Canon.Lemmas.Links3.TensorCat.PointedBalanced
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Published3.TensorCat.BalancedPullback

/-!
# Tests for the pullback of balanced functors

* The relative Deligne tensor product is functorial: module functors `M ⥤ M'` and `N ⥤ N'` induce a
  right exact functor of the products, unique up to isomorphism (`exists_inducedFunctor`).
* The pullback along identities is the functor itself (`exists_iso_id`), and the pullback along
  composites is the pullback of the pullback (`exists_iso_comp`).
* The isomorphisms by which the functors commute with the actions enter the balancing: on the
  pointed category of the group `{1, -1}` over `ℚ` the identity functor, with its structures given
  by the characters of the group, has different pullbacks (`injective_twistedId`). -/

namespace Published3.BalancedPullbackSanity

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxRightLinear

universe w v u

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M M' M'' : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction C M']
  [Category.{v} M''] [Preadditive M''] [Linear k M''] [MonoidalRightAction C M'']
  {N N' N'' : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction C N']
  [Category.{v} N''] [Preadditive N''] [Linear k N''] [MonoidalLeftAction C N'']

/-- Functoriality of the relative Deligne tensor product `P` of `M` and `N`: module functors
`F : M ⥤ M'` and `G : N ⥤ N'` and a balanced functor `B'` on `M' × N'` give a right exact linear
functor `H` with `H (m ⊠ n) ≅ B' (F m, G n)`, and `H` is unique up to isomorphism. -/
theorem exists_inducedFunctor {P P' : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    [Category.{v} P'] [Abelian P'] [Linear k P'] {B : BalancedFunctor k C M N P}
    (hB : IsRelativeDeligneProduct k B) (B' : BalancedFunctor k C M' N' P') (F : M ⥤ M')
    [F.RightLinear C] (hF : IsRightExactLinear k F) (G : N ⥤ N') [G.LeftLinear C]
    (hG : IsRightExactLinear k G) :
    ∃ H : (rightExactLinear k P P').FullSubcategory,
      Nonempty (B.postcomp H.obj H.property ≅ balancedPullback B' F hF G hG) ∧
        ∀ H' : (rightExactLinear k P P').FullSubcategory,
          Nonempty (B.postcomp H'.obj H'.property ≅ balancedPullback B' F hF G hG) →
            Nonempty (H' ≅ H) := by
  have := hB.isEquivalence P'
  obtain ⟨H, ⟨e⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := B.postcompFunctor P') (balancedPullback B' F hF G hG)
  exact ⟨H, ⟨e⟩, fun H' ⟨e'⟩ => ⟨(B.postcompFunctor P').preimageIso (e' ≪≫ e.symm)⟩⟩

variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The pullback along the identity functors is the balanced functor itself. -/
theorem exists_iso_id (B : BalancedFunctor k C M N L) :
    letI : (𝟭 M).RightLinear C := rightLinearId
    letI : (𝟭 N).LeftLinear C := leftLinearId
    ∃ e : balancedPullback B (𝟭 M) isRightExactLinear_id (𝟭 N) isRightExactLinear_id ≅ B,
      ∀ (m : M) (n : N), (e.hom.natTrans.app m).app n = 𝟙 ((B.functor.obj m).obj n) :=
  letI : (𝟭 M).RightLinear C := rightLinearId
  letI : (𝟭 N).LeftLinear C := leftLinearId
  ⟨BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
      change ((B.functor.map (𝟙 (m ⊙ᵣ c))).app n ≫ (B.balancing m c n).hom ≫
        (B.functor.obj m).map (𝟙 (c ⊙ₗ n))) ≫ 𝟙 _ = 𝟙 _ ≫ (B.balancing m c n).hom
      simp, fun _ _ => rfl⟩

/-- The pullback along composite functors is the pullback of the pullback. -/
theorem exists_iso_comp (B : BalancedFunctor k C M'' N'' L) (F : M ⥤ M') [F.RightLinear C]
    (hF : IsRightExactLinear k F) (F' : M' ⥤ M'') [F'.RightLinear C]
    (hF' : IsRightExactLinear k F') (G : N ⥤ N') [G.LeftLinear C] (hG : IsRightExactLinear k G)
    (G' : N' ⥤ N'') [G'.LeftLinear C] (hG' : IsRightExactLinear k G') :
    letI := rightLinearComp (C := C) F F'
    letI := leftLinearComp (C := C) G G'
    ∃ e : balancedPullback B (F ⋙ F') (hF.comp hF') (G ⋙ G') (hG.comp hG') ≅
        balancedPullback (balancedPullback B F' hF' G' hG') F hF G hG,
      ∀ (m : M) (n : N), (e.hom.natTrans.app m).app n =
        𝟙 ((B.functor.obj (F'.obj (F.obj m))).obj (G'.obj (G.obj n))) :=
  letI := rightLinearComp (C := C) F F'
  letI := leftLinearComp (C := C) G G'
  ⟨BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
      change ((B.functor.map (F'.map (δᵣ F m c) ≫ δᵣ F' (F.obj m) c)).app _ ≫
          (B.balancing (F'.obj (F.obj m)) c (G'.obj (G.obj n))).hom ≫
            (B.functor.obj _).map (μₗ G' c (G.obj n) ≫ G'.map (μₗ G c n))) ≫ 𝟙 _ =
        𝟙 _ ≫ (B.functor.map (F'.map (δᵣ F m c))).app _ ≫
          ((B.functor.map (δᵣ F' (F.obj m) c)).app _ ≫
            (B.balancing (F'.obj (F.obj m)) c (G'.obj (G.obj n))).hom ≫
              (B.functor.obj _).map (μₗ G' c (G.obj n))) ≫
            (B.functor.obj _).map (G'.map (μₗ G c n))
      simp, fun _ _ => rfl⟩

end

open PointedBalanced PointedSkel in
/-- On the pointed category of the group `{1, -1}` over `ℚ` the identity functor commutes with the
left action by the isomorphisms of scalar `χ c`, for every character `χ`.  The pullbacks of the
tensor product along these functors are different. -/
theorem injective_twistedId :
    Function.Injective fun χ : ℤˣ →* ℚˣ =>
      balancedPullback (tensor ℚ ℤˣ) (twistedId 1).toFunctor (twistedId 1).isRightExactLinear
        (twistedId χ).toFunctor (twistedId χ).isRightExactLinear := by
  intro χ χ' h
  ext g
  have h' := congrArg (fun B => (B.balancing ⟨1⟩ ⟨g⟩ ⟨1⟩).hom.1) h
  change 1 * (1 * (((χ g)⁻¹ : ℚˣ) : ℚ)) = 1 * (1 * (((χ' g)⁻¹ : ℚˣ) : ℚ)) at h'
  simpa using h'

end Published3.BalancedPullbackSanity
