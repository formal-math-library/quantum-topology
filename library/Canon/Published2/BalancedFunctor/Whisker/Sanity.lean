import Canon.Published2.BalancedFunctor.Whisker

/-!
# Tests for the composition of balanced functors with a functor on the target
-/

namespace Published2.BalancedFunctor.WhiskerTests

open CategoryTheory MonoidalCategory TensorCat MonoidalRightAction MonoidalLeftAction

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {L' : Type u} [Category.{v} L'] [Preadditive L'] [Linear k L']

/-- The value of `G ∘ B` at `(m, n)` is `G (B (m, n))`, and the balancing is the image of that of
`B`. -/
theorem balancing_whiskerRight (G : P ⥤ L) (hG : IsRightExactLinear k G)
    (B : BalancedFunctor k C M N P) (m : M) (c : C) (n : N) :
    (((whiskerRight G hG).obj B).balancing m c n).hom = G.map (B.balancing m c n).hom :=
  rfl

/-- The isomorphism `G ∘ B ≅ G ∘ B'` given by an isomorphism `e : B ≅ B'` has the components
`G (e (m, n))`. -/
theorem functorIso_mapIso (G : P ⥤ L) (hG : IsRightExactLinear k G)
    {B B' : BalancedFunctor k C M N P} (e : B ≅ B') (m : M) (n : N) :
    ((TensorCat.BalancedFunctor.functorIso ((whiskerRight G hG).mapIso e)).app m).app n =
      G.mapIso (((TensorCat.BalancedFunctor.functorIso e).app m).app n) :=
  rfl

/-- Whiskering with the identity functor changes nothing. -/
theorem nonempty_whiskerRight_id (h : IsRightExactLinear k (𝟭 P)) :
    Nonempty (whiskerRight (C := C) (M := M) (N := N) (𝟭 P) h ≅ 𝟭 _) :=
  ⟨NatIso.ofComponents
    (fun B => TensorCat.BalancedFunctor.isoMk (Iso.refl _)
      fun m c n => (Category.comp_id _).trans (Category.id_comp _).symm)
    fun η => by
      apply TensorCat.BalancedFunctor.Hom.ext
      ext m n
      exact (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Whiskering with `G` and then with `G'` is whiskering with their composite. -/
theorem nonempty_whiskerRight_comp (G : P ⥤ L) (hG : IsRightExactLinear k G) (G' : L ⥤ L')
    (hG' : IsRightExactLinear k G') (h : IsRightExactLinear k (G ⋙ G')) :
    Nonempty (whiskerRight (C := C) (M := M) (N := N) (G ⋙ G') h ≅
      whiskerRight G hG ⋙ whiskerRight G' hG') :=
  ⟨NatIso.ofComponents
    (fun B => TensorCat.BalancedFunctor.isoMk (Iso.refl _)
      fun m c n => (Category.comp_id _).trans (Category.id_comp _).symm)
    fun η => by
      apply TensorCat.BalancedFunctor.Hom.ext
      ext m n
      exact (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- Whiskering a balanced transformation `η : B ⟶ B'` commutes with whiskering a transformation
`θ : G ⟶ G'` of right exact linear functors, as given by
`TensorCat.BalancedFunctor.postcompFunctor`. -/
theorem whiskerRight_exchange {B B' : BalancedFunctor k C M N P} (η : B ⟶ B')
    {G G' : (rightExactLinear k P L).FullSubcategory} (θ : G ⟶ G') :
    (whiskerRight G.obj G.property).map η ≫ (B'.postcompFunctor L).map θ =
      (B.postcompFunctor L).map θ ≫ (whiskerRight G'.obj G'.property).map η := by
  apply TensorCat.BalancedFunctor.Hom.ext
  ext m n
  exact θ.hom.naturality _

end Published2.BalancedFunctor.WhiskerTests
