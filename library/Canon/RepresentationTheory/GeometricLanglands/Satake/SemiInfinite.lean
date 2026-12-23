import Canon.RepresentationTheory.GeometricLanglands.Satake.Spherical
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Localization.Predicate

universe w v₁ u₁ u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HopfAlgebra TensorProduct

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- A direct image `f_*` for `F`, with `𝟙_* ≅ 𝟭`, `(f ≫ g)_* ≅ g_* ∘ f_*` and the
forget-supports map `f_! ⟶ f_*`.
See more: glc-iii-parabolic-induction, §1.3.10, equation (1.10).
Catalogue: rt-con-functor-ind-sphm-∞-2. -/
structure StarPushforward where
  /-- `f_*`. -/ pushStar {X Y : C} (f : X ⟶ Y) : F.D X ⥤ F.D Y
  /-- `𝟙_* ≅ 𝟭`. -/ pushStarId (X : C) : pushStar (𝟙 X) ≅ 𝟭 (F.D X)
  /-- `(f ≫ g)_* ≅ g_* ∘ f_*`. -/
  pushStarComp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : pushStar (f ≫ g) ≅ pushStar f ⋙ pushStar g
  /-- The forget-supports map `f_! ⟶ f_*`. -/
  pushShriekToPushStar {X Y : C} (f : X ⟶ Y) : F.pushShriek f ⟶ pushStar f

/-- The morphisms of `B` that become invertible under every functor `L` on `B` with
`L ∘ G ≅ L ∘ H`.
See more: glc-iii-parabolic-induction, §1.5.4, equations (1.19)-(1.20).
Catalogue: rt-con-functor-indsphm-∞-2-co. -/
def coequalizerIsos {A : Type*} [Category A] {B : Type u₁} [Category.{v₁} B] (G H : A ⥤ B) :
    MorphismProperty B := fun _ _ f =>
  ∀ (Q : Type u₁) [Category.{max u₁ v₁} Q] (L : B ⥤ Q),
    Nonempty (G ⋙ L ≅ H ⋙ L) → IsIso (L.map f)

variable {F} in
/-- The morphisms of `D(X)` that become invertible in the coinvariants `D(X)_K` for
`act : K × X ⟶ X`: those inverted by every functor that identifies `act_*` with `pr₂_*`.
See more: glc-iii-parabolic-induction, §1.5.4, equations (1.19)-(1.20).
Catalogue: rt-con-functor-indsphm-∞-2-co. -/
def StarPushforward.coinvariantIsos (S : F.StarPushforward) {K X : C} (act : K ⊗ X ⟶ X) :
    MorphismProperty (F.D X) :=
  coequalizerIsos (S.pushStar act) (S.pushStar (snd K X))

variable {F} in
/-- The direct image along an equivariant map induces a functor on coinvariants. -/
theorem StarPushforward.isInvertedBy_pushStar_comp (S : F.StarPushforward) {K X Y : C}
    {actX : K ⊗ X ⟶ X} {actY : K ⊗ Y ⟶ Y} {p : X ⟶ Y} (h : actX ≫ p = K ◁ p ≫ actY)
    {Q : Type*} [Category Q] (L : F.D Y ⥤ Q) [L.IsLocalization (S.coinvariantIsos actY)] :
    (S.coinvariantIsos actX).IsInvertedBy (S.pushStar p ⋙ L) := by
  intro M M' f hf
  have e₁ : S.pushStar actX ⋙ S.pushStar p ≅ S.pushStar (K ◁ p) ⋙ S.pushStar actY :=
    (S.pushStarComp actX p).symm ≪≫ eqToIso (by rw [h]) ≪≫ S.pushStarComp (K ◁ p) actY
  have e₂ : S.pushStar (K ◁ p) ⋙ S.pushStar (snd K Y) ≅ S.pushStar (snd K X) ⋙ S.pushStar p :=
    (S.pushStarComp (K ◁ p) (snd K Y)).symm ≪≫ eqToIso (by rw [whiskerLeft_snd]) ≪≫
      S.pushStarComp (snd K X) p
  have hf' : S.coinvariantIsos actY ((S.pushStar p).map f) := by
    intro Q' _ G ⟨e⟩
    exact hf Q' (S.pushStar p ⋙ G) ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₁ G ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (S.pushStar (K ◁ p)) e ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₂ G ≪≫ Functor.associator _ _ _⟩
  exact Localization.inverts L (S.coinvariantIsos actY) ((S.pushStar p).map f) hf'

/-- The exceptional inverse image `f^!`, the right adjoint of the direct image with compact supports
`f_!`. The formalism itself has only the inverse image `f^*`.
See more: glc-iii-parabolic-induction, §1.3.10, equation (1.10).
Catalogue: rt-con-functor-ind-sphm-∞-2. -/
def _root_.RefinedNotions.pullShriek {X Y : C} (f : X ⟶ Y) [(F.pushShriek f).IsLeftAdjoint] :
    F.D Y ⥤ F.D X :=
  (F.pushShriek f).rightAdjoint

variable (F : ShriekSheafFormalism.{w} (Type u)) (S : F.StarPushforward) {N XM XP XG : Type u}
  (piece : ℤ → Set XM) (q : XP ⟶ XM) (p : XP ⟶ XG) [HasCoproductsOfShape ℤ (F.D XG)]

/-- `M ↦ (j_Z)_!(j_Z)^* M` for the inclusion `j_Z : Z ↪ X`. It is used for open pieces `Z`,
where `(j_Z)^* = (j_Z)^!`.
See more: glc-iii-parabolic-induction, §1.3.10, equation (1.10).
Catalogue: rt-con-functor-ind-sphm-∞-2. -/
def restrictExtend {X : Type u} (Z : Set X) : F.D X ⥤ F.D X :=
  F.pull (TypeCat.ofHom (Subtype.val : Z → X)) ⋙ F.pushShriek (TypeCat.ofHom Subtype.val)

/-- `ind^*`: `M ↦ ⨁ₙ p_* q^! ((j_n)_!(j_n)^* M)[-n]`, for `X_M ←q− X_P −p→ X_G` and the pieces
`X_M^n`, which are open in `X_M` (`[-shift]`, then `(q^-)^!`, then `(p^-)_*`). Here `q^!` is the
right adjoint of `q_!`; it differs from the inverse image `q^*` by a shift if `q` is smooth.
See more: glc-iii-parabolic-induction, §1.3.10, equation (1.10).
Catalogue: rt-con-functor-ind-sphm-∞-2. -/
def semiInfiniteIndStar [(F.pushShriek q).IsLeftAdjoint] : F.D XM ⥤ F.D XG :=
  Functor.pi' (fun n => F.restrictExtend (piece n) ⋙ shiftFunctor (F.D XM) (-n) ⋙
    RefinedNotions.pullShriek F q ⋙ S.pushStar p) ⋙ Sigma.functor ℤ

omit [HasCoproductsOfShape ℤ (F.D XG)] in
/-- `ind_co`: `M ↦ ⨁ₙ p_* (q_*)⁻¹((j_n)_!(j_n)^! M)[n]` (`[shift]`, then the inverse of `(q^-)_*`,
then `(p^-)_*`), with values in the coinvariants `D(X_G)_N`, to which `L` projects. The direct image
`q_*` induces an equivalence `D(X_P)_N ≃ D(X_M)`: that is, `q_*` itself projects to the coinvariants,
and `p_* (q_*)⁻¹` is the functor on coinvariants induced by `p_*`.
See more: glc-iii-parabolic-induction, §1.5.4, equations (1.19)-(1.20).
Catalogue: rt-con-functor-indsphm-∞-2-co. -/
def semiInfiniteIndCo {actP : N ⊗ XP ⟶ XP} {actG : N ⊗ XG ⟶ XG} (h : actP ≫ p = N ◁ p ≫ actG)
    {Q : Type*} [Category Q] [HasCoproductsOfShape ℤ Q] (L : F.D XG ⥤ Q)
    [L.IsLocalization (S.coinvariantIsos actG)]
    [(S.pushStar q).IsLocalization (S.coinvariantIsos actP)] : F.D XM ⥤ Q :=
  Functor.pi' (fun n => F.restrictExtend (piece n) ⋙ shiftFunctor (F.D XM) n ⋙
    Localization.lift (S.pushStar p ⋙ L) (S.isInvertedBy_pushStar_comp h L) (S.pushStar q)) ⋙
      Sigma.functor ℤ

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory

/-- A monadic adjunction with left adjoint `L` (`ind_{Sph_M→∞/2,co}`): a right adjoint `R`
(`oblv_{∞/2→Sph_M,co}`) with `L ⊣ R` whose comparison functor to `R L`-algebras is an equivalence;
Mathlib's `MonadicRightAdjoint R` with the left adjoint fixed.
See more: glc-iii-parabolic-induction, §1.5.6, equation (1.21).
Catalogue: rt-con-monadic-adjunction. -/
structure MonadicAdjunction {A : Type*} [Category A] {B : Type*} [Category B] (L : A ⥤ B) where
  /-- The right adjoint `R`. -/ right : B ⥤ A
  /-- `L ⊣ R`. -/ adj : L ⊣ right
  /-- `B ≃ (R L)-mod(A)`. -/ isEquivalence : (Monad.comparison adj).IsEquivalence

end CategoryTheory

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] {HG HP HM HN : Type u} [CommRing HG] [HopfAlgebra k HG]
  [CommRing HP] [HopfAlgebra k HP] [CommRing HM] [HopfAlgebra k HM] [CommRing HN]
  [HopfAlgebra k HN]

/-- `φ^! : Sph_{G₂} → Sph_{G₁}` for `φ : G₁ → G₂` (`H₂ = HG → H₁ = HM`): the exceptional inverse
image along `φ : Gr_{G₁} → Gr_{G₂}`, the right adjoint of `φ_!`. It takes `L^+(G₂)`-equivariant
objects to `L^+(G₁)`-equivariant ones. This is the hypothesis `hφ`, because it rests on a fact that
a sheaf formalism does not know: arc groups are smooth, so `φ^!` commutes with the inverse images
along their actions.
See more: glc-v-multiplicity-one, §2.2.8-2.2.9.
Catalogue: rt-con-functors-induced-affine-grassmannian-whittaker-spherical-cat. -/
def sphericalPull (F : ShriekSheafFormalism.{w} (Type u)) (φ : HG →ₐc[k] HM)
    [(F.pushShriek (TypeCat.ofHom (map k HM φ))).IsLeftAdjoint]
    (hφ : ∀ M, F.IsEquivariant (arcAction k HG) M →
      F.IsEquivariant (arcAction k HM)
        ((RefinedNotions.pullShriek F (TypeCat.ofHom (map k HM φ))).obj M)) :
    (F.IsEquivariant (arcAction k HG)).FullSubcategory ⥤
      (F.IsEquivariant (arcAction k HM)).FullSubcategory :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ RefinedNotions.pullShriek F (TypeCat.ofHom (map k HM φ)))
    fun M => hφ M.obj M.property

/-- The action of the loop group of `N` on the affine Grassmannian of `G`, for `φ : N → G`.
See more: glc-iii-parabolic-induction, §1.5.4, equations (1.19)-(1.20).
Catalogue: rt-con-functor-indsphm-∞-2-co. -/
def loopActionAlong (φ : HG →ₐc[k] HN) :
    LoopGroup k HN k ⊗ AffineGrassmannian k HG k ⟶ AffineGrassmannian k HG k :=
  TypeCat.ofHom fun x => Points.comap k φ (LaurentSeries k) x.1 • x.2

/-- The map of affine Grassmannians along `i : P → G` is equivariant for a group mapping to `P`. -/
theorem loopActionAlong_comp_map (i : HG →ₐc[k] HP) (φ : HP →ₐc[k] HN) :
    loopActionAlong k φ ≫ TypeCat.ofHom (map k HP i) =
      LoopGroup k HN k ◁ TypeCat.ofHom (map k HP i) ≫ loopActionAlong k (φ.comp i) := by
  ext ⟨g, x⟩
  induction x using QuotientGroup.induction_on with | H y => ?_
  exact congrArg QuotientGroup.mk (map_mul (Points.comap k i (LaurentSeries k)) _ y)

variable {ιG ιM Λ N : Type*} [Fintype ιG] [Fintype ιM] [AddCommGroup Λ] [AddCommGroup N]
  {PG : RootDatum ιG Λ N} {PM : RootDatum ιM Λ N} (bG : PG.Base) (bM : PM.Base)
  (cochar : N → HM →ₐc[k] LaurentPolynomial k) (F : ShriekSheafFormalism.{w} (Type u))
  (S : F.StarPushforward) (i : HG →ₐc[k] HP) (π : HM →ₐc[k] HP)
  [HasCoproductsOfShape ℤ (F.D (AffineGrassmannian k HG k))]

/-- `ind^*_{Sph_M→∞/2}` on `Gr_M ←q⁻− Gr_{P^-} −p⁻→ Gr_G` (`π : P^- → M`, `i : P^- → G`), with the
exceptional inverse image `(q^-)^!`, the right adjoint of `(q^-)_!`.
See more: glc-iii-parabolic-induction, §1.3.10, equation (1.10).
Catalogue: rt-con-functor-ind-sphm-∞-2. -/
def sphIndStar [(F.pushShriek (TypeCat.ofHom (map k HP π))).IsLeftAdjoint] :
    (F.IsEquivariant (arcAction k HM)).FullSubcategory ⥤ F.D (AffineGrassmannian k HG k) :=
  ObjectProperty.ι _ ⋙ F.semiInfiniteIndStar S (leviDegreePiece k HM bG bM cochar)
    (TypeCat.ofHom (map k HP π)) (TypeCat.ofHom (map k HP i))

omit [HasCoproductsOfShape ℤ (F.D (AffineGrassmannian k HG k))] in
/-- `ind_{Sph_M→∞/2,co}`, with values in the coinvariants of `D(Gr_G)` under `L(N_P^-)`, to which `L`
projects; `N_P^-` maps to `P^-` by `φ` and to `G` by its composite with `P^- → G`. The source has the
same functor with values in the objects of the coinvariants that are equivariant for `L^+(M)`; here
that equivariance of the values is not recorded.
See more: glc-iii-parabolic-induction, §1.5.4, equations (1.19)-(1.20).
Catalogue: rt-con-functor-indsphm-∞-2-co. -/
def sphIndCo (φ : HP →ₐc[k] HN) {Q : Type*} [Category Q] [HasCoproductsOfShape ℤ Q]
    (L : F.D (AffineGrassmannian k HG k) ⥤ Q)
    [L.IsLocalization (S.coinvariantIsos (loopActionAlong k (φ.comp i)))]
    [(S.pushStar (TypeCat.ofHom (map k HP π))).IsLocalization
      (S.coinvariantIsos (loopActionAlong k φ))] :
    (F.IsEquivariant (arcAction k HM)).FullSubcategory ⥤ Q :=
  ObjectProperty.ι _ ⋙ F.semiInfiniteIndCo S (leviDegreePiece k HM bG bM cochar)
    (TypeCat.ofHom (map k HP π)) (TypeCat.ofHom (map k HP i)) (loopActionAlong_comp_map k i φ) L

end AlgebraicGeometry.AffineGrassmannian
