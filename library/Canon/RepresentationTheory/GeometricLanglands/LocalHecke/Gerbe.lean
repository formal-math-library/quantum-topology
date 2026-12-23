import Canon.RepresentationTheory.GeometricLanglands.SpectralHecke.Action
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.RootsOfUnity.Basic

universe u v

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonObj
open scoped MonoidalLeftAction

namespace MonoidHom

variable {K G : Type*} [Group K] [Group G]

/-- `G` as the set acted on by `K × K` on both sides through `i : K →* G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
def TwoSided (_ : K →* G) : Type _ := G

/-- The two-sided action `(a, b) • g = i(a) g i(b)⁻¹`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
instance (i : K →* G) : MulAction (K × K) i.TwoSided where
  smul p g := i p.1 * (show G from g) * (i p.2)⁻¹
  one_smul (g : G) := show i 1 * g * (i 1)⁻¹ = g by
    rw [map_one, inv_one, _root_.one_mul, _root_.mul_one]
  mul_smul p q (g : G) := show i (p.1 * q.1) * g * (i (p.2 * q.2))⁻¹ =
    i p.1 * (i q.1 * g * (i q.2)⁻¹) * (i p.2)⁻¹ by
    simp only [map_mul, mul_inv_rev, _root_.mul_assoc]

/-- The Hecke groupoid `Hecke = BK ×_{BG} BK = K\G/K` of `i : K →* G` (`G_O → G_F` at a test
ring): objects `g ∈ G`, morphisms `(a, b) : g ⟶ i(a) g i(b)⁻¹`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
abbrev HeckeGroupoid (i : K →* G) : Type _ := ActionCategory (K × K) i.TwoSided

/-- The legs `Hecke → BK × BK`, `(a, b) ↦ (a, b)`: the groupoid `Hecke` over `BK`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
def HeckeGroupoid.legs (i : K →* G) : i.HeckeGroupoid ⥤ SingleObj K × SingleObj K :=
  ActionCategory.π (K × K) i.TwoSided ⋙
    (SingleObj.mapHom (K × K) K (.fst K K)).prod' (SingleObj.mapHom (K × K) K (.snd K K))

/-- The unit `BK → Hecke` of the groupoid `Hecke` over `BK`: the point `1`, `a ↦ (a, a)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
def HeckeGroupoid.unit (i : K →* G) : SingleObj K ⥤ i.HeckeGroupoid where
  obj _ := ActionCategory.objEquiv (K × K) i.TwoSided (1 : G)
  map {_ _} a := ⟨(a, a), show i a * 1 * (i a)⁻¹ = 1 by
    rw [_root_.mul_one, _root_.mul_inv_cancel]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `G × G` as the set acted on by `K × K × K`: the objects of `Hecke ×_{BK} Hecke`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
def TwoSidedPair (_ : K →* G) : Type _ := G × G

/-- The action `(a, b, c) • (g, g') = (i(a) g i(b)⁻¹, i(b) g' i(c)⁻¹)`: the middle factor acts on
the right of `g` and on the left of `g'`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
instance (i : K →* G) : MulAction (K × K × K) i.TwoSidedPair where
  smul p x := ((i p.1 * (show G × G from x).1 * (i p.2.1)⁻¹,
    i p.2.1 * (show G × G from x).2 * (i p.2.2)⁻¹) : G × G)
  one_smul (x : G × G) := show ((i 1 * x.1 * (i 1)⁻¹, i 1 * x.2 * (i 1)⁻¹) : G × G) = x by
    rw [map_one, inv_one, _root_.one_mul, _root_.mul_one, _root_.one_mul, _root_.mul_one]
  mul_smul p q (x : G × G) := show ((i (p.1 * q.1) * x.1 * (i (p.2.1 * q.2.1))⁻¹,
      i (p.2.1 * q.2.1) * x.2 * (i (p.2.2 * q.2.2))⁻¹) : G × G) =
    (i p.1 * (i q.1 * x.1 * (i q.2.1)⁻¹) * (i p.2.1)⁻¹,
      i p.2.1 * (i q.2.1 * x.2 * (i q.2.2)⁻¹) * (i p.2.2)⁻¹) by
    simp only [map_mul, mul_inv_rev, _root_.mul_assoc]

/-- The fibre product `Hecke ×_{BK} Hecke` over the middle leg (the second leg of the first
factor and the first leg of the second): the action groupoid of `K × K × K` on `G × G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
abbrev HeckeGroupoid.Composable (i : K →* G) : Type _ := ActionCategory (K × K × K) i.TwoSidedPair

/-- The convolution `Hecke ×_{BK} Hecke → Hecke` of the groupoid `Hecke` over `BK`:
`(g, g') ↦ g g'` on objects and `(a, b, c) ↦ (a, c)` on morphisms (the middle factor cancels).
See more: ben-zvi-sakellaridis-venkatesh-relative, §7.2.7, prose (following Definition 7.2.8).
Catalogue: rt-def-hecke-stack-hecke-groupoid. -/
def HeckeGroupoid.conv (i : K →* G) : HeckeGroupoid.Composable i ⥤ i.HeckeGroupoid where
  obj x := ActionCategory.objEquiv (K × K) i.TwoSided
    ((show G × G from x.back).1 * (show G × G from x.back).2)
  map {x y} f := ⟨((show K × K × K from f.val).1, (show K × K × K from f.val).2.2), by
    obtain ⟨⟨a, b, c⟩, h⟩ := f
    change ((i a * (show G × G from x.back).1 * (i b)⁻¹,
      i b * (show G × G from x.back).2 * (i c)⁻¹) : G × G) = y.back at h
    change i a * ((show G × G from x.back).1 * (show G × G from x.back).2) * (i c)⁻¹ =
      (show G × G from y.back).1 * (show G × G from y.back).2
    rw [← h]
    simp only [_root_.mul_assoc, inv_mul_cancel_left]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end MonoidHom

/-- The Tate-twisted dual `Γ^∨(1)`: the `k`-valued additive characters of `Γ`, `Hom(Γ, k^×)`,
which is `Hom(Γ, μ_∞(k))` for torsion `Γ`.
See more: glc-v-multiplicity-one, §8.3.1, equation (8.12).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
abbrev AddChar.TateDual (Γ k : Type u) [AddCommGroup Γ] [CommRing k] : Type u := AddChar Γ k

namespace CategoryTheory

/-- The local spectral Hecke stack of `r : L ⟶ M`: the fibre product `L ×_M L`, i.e. the
pullback of `r` along itself.
See more: glc-ii-kac-moody-fle, §E.2.1.
Catalogue: rt-def-local-hecke-stack. -/
abbrev localSpectralHeckeStack {D : Type*} [Category D] {L M : D} (r : L ⟶ M)
    [HasPullback r r] : D := pullback r r

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- For `r : A → B` of group objects, `A ×_B A → Fib(r) = A ×_B pt`, `(a, a') ↦ a' a⁻¹`.
See more: glc-v-multiplicity-one, §8.8.6, (8.39).
Catalogue: rt-con-local-hecke-stack-2. -/
def GrpObj.kernelPairDifference {A B : C} [GrpObj A] [GrpObj B] (r : A ⟶ B) [IsMonHom r]
    [HasPullback r r] [HasPullback r η[B]] : pullback r r ⟶ pullback r η[B] :=
  pullback.lift (pullback.snd r r / pullback.fst r r) (toUnit _) (by
    rw [GrpObj.div_comp, ← pullback.condition, div_self', Hom.one_def])

/-- The map (8.39) `Hecke^loc = X ×_Y X → Ge_Z(D) ×_{Ge_Z(D^×)} Ge_Z(D) → Ge_Z(D)_x`, for
`j : X = pt/L⁺G_ad → Y = pt/LG_ad` over `r : Ge_Z(D) → Ge_Z(D^×)` through `u`, `v`.
See more: glc-v-multiplicity-one, §8.8.6, (8.39).
Catalogue: rt-con-local-hecke-stack-2. -/
def GrpObj.heckeToGerbeFibre {X Y A B : C} [GrpObj A] [GrpObj B] (j : X ⟶ Y) (r : A ⟶ B)
    [IsMonHom r] (u : X ⟶ A) (v : Y ⟶ B) (w : j ≫ v = u ≫ r) [HasPullback j j]
    [HasPullback r r] [HasPullback r η[B]] : pullback j j ⟶ pullback r η[B] :=
  pullback.map j j r r u u v w w ≫ kernelPairDifference r

/-- A bilinear pairing `Y₁ × Y₂ → T` of group objects: multiplicative in each variable.
See more: glc-v-multiplicity-one, §8.3.1, equation (8.12).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
structure GrpObj.BilinearPairing (Y₁ Y₂ T : C) [GrpObj Y₁] [GrpObj Y₂] [GrpObj T] where
  /-- The pairing. -/ pair : Y₁ ⊗ Y₂ ⟶ T
  mul_left {W : C} (a a' : W ⟶ Y₁) (b : W ⟶ Y₂) :
    lift (a * a') b ≫ pair = lift a b ≫ pair * lift a' b ≫ pair
  mul_right {W : C} (a : W ⟶ Y₁) (b b' : W ⟶ Y₂) :
    lift a (b * b') ≫ pair = lift a b ≫ pair * lift a b' ≫ pair

namespace GrpObj.BilinearPairing

variable {Y₁ Y₂ T : C} [GrpObj Y₁] [GrpObj Y₂] [GrpObj T] (P : GrpObj.BilinearPairing Y₁ Y₂ T)

/-- The map `b ↦ ⟨y, b⟩` of a point `y` of `Y₁`.  Where the objects of `C` are prestacks of groupoids
up to equivalence and `T` classifies the `𝔾_m`-gerbes, this is the class of the gerbe `G_y` on `Y₂`.
See more: glc-v-multiplicity-one, §8.2.1, unnumbered.
Catalogue: rt-con-gm-gerbe-attached-point-commutative-group-prestack. -/
def gerbeLeft (y : 𝟙_ C ⟶ Y₁) : Y₂ ⟶ T := lift (toUnit Y₂ ≫ y) (𝟙 Y₂) ≫ P.pair

/-- The map `a ↦ ⟨a, y⟩` of a point `y` of `Y₂`: likewise the class of the gerbe `G_y` on `Y₁`.
See more: glc-v-multiplicity-one, §8.2.1, unnumbered.
Catalogue: rt-con-gm-gerbe-attached-point-commutative-group-prestack. -/
def gerbeRight (y : 𝟙_ C ⟶ Y₂) : Y₁ ⟶ T := lift (𝟙 Y₁) (toUnit Y₁ ≫ y) ≫ P.pair

end GrpObj.BilinearPairing

/-- A nondegenerate bilinear pairing of the shape of (8.12), `Ge_Γ(X) × Ge_{Γ^∨(1)}(X) → T`
(`T = Ge_{𝔾_m}(pt)`), for `Ge : A ↦ Ge_A(X)`. It is nondegenerate on both sides on generalised
elements: a `W`-point of either factor that pairs to `1` with the universal point of the other
is `1`. This is NOT the Verdier pairing (8.12) itself. Its construction from Verdier duality
`B²(C·(X, Γ)) × B²(C·(X, Γ^∨(1))) → B²(μ_∞) → B²𝔾_m` is not realised (no étale cohomology of
curves or Verdier duality), and `Ge` and the pairing are arbitrary data, so pairings that ignore
`Γ` and `X` also qualify. Perfectness is not implied. The two nondegeneracy fields are not part
of (8.12): they anticipate Theorem 8.3.3 (the pairing is of 2-Fourier–Mukai type), and they are
kept so that the trivial pairing is excluded.
See more: glc-v-multiplicity-one, §8.3.1, equation (8.12).
Catalogue: rt-con-verdier-duality-pairing-between-gerbe-stacks-tate-twisted-du. -/
structure NondegenerateGerbePairing (Ge : AddCommGrpCat.{u} ⥤ Grp C) (T : Grp C) (Γ k : Type u)
    [AddCommGroup Γ] [Finite Γ] [CommRing k] extends
    GrpObj.BilinearPairing (Ge.obj (.of Γ)).X (Ge.obj (.of (AddChar.TateDual Γ k))).X T.X where
  nondegenerate_left {W : C} (a : W ⟶ (Ge.obj (.of Γ)).X) :
    lift (fst W (Ge.obj (.of (AddChar.TateDual Γ k))).X ≫ a)
      (snd W (Ge.obj (.of (AddChar.TateDual Γ k))).X) ≫ pair = 1 → a = 1
  nondegenerate_right {W : C} (b : W ⟶ (Ge.obj (.of (AddChar.TateDual Γ k))).X) :
    lift (snd W (Ge.obj (.of Γ)).X) (fst W (Ge.obj (.of Γ)).X ≫ b) ≫ pair = 1 → b = 1

set_option linter.checkUnivs false in
/-- A multiplicative `A`-gerbe on a group `G`: a monoidal groupoid over `Discrete G` with
nonempty connected fibres, banded by `A` (`A ≃* Aut x`, natural in `x`, multiplicative).
See more: glc-ii-kac-moody-fle, §1.1.14.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
structure MultiplicativeGerbe (A : Type*) [CommGroup A] (G : Type*) [Group G] where
  /-- The total groupoid. -/ Tot : Type u
  [groupoid : Groupoid.{v} Tot] [monoidal : MonoidalCategory Tot]
  /-- The projection to `G`. -/ proj : Tot ⥤ Discrete G
  [proj_monoidal : proj.Monoidal]
  /-- The band. -/ band (x : Tot) : A ≃* Aut x
  exists_obj (g : G) : ∃ x, proj.obj x = ⟨g⟩
  nonempty_iso (x y : Tot) : proj.obj x = proj.obj y → Nonempty (x ≅ y)
  band_natural {x y : Tot} (f : x ≅ y) (a : A) : f.symm ≪≫ band x a ≪≫ f = band y a
  band_tensor (x y : Tot) (a b : A) : tensorIso (band x a) (band y b) = band (x ⊗ y) (a * b)

attribute [instance] MultiplicativeGerbe.groupoid MultiplicativeGerbe.monoidal
  MultiplicativeGerbe.proj_monoidal

/-- A multiplicative trivialisation of `𝒢` over `i : K →* G`: a monoidal section over `i`.
See more: glc-ii-kac-moody-fle, §1.1.14.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
structure MultiplicativeGerbe.Trivialization {A : Type*} [CommGroup A] {G : Type*} [Group G]
    (𝒢 : MultiplicativeGerbe.{u, v} A G) {K : Type*} [Group K] (i : K →* G) where
  /-- The section. -/ sect : Discrete K ⥤ 𝒢.Tot
  [sect_monoidal : sect.Monoidal]
  proj_sect (k : K) : 𝒢.proj.obj (sect.obj ⟨k⟩) = ⟨i k⟩

attribute [instance] MultiplicativeGerbe.Trivialization.sect_monoidal

set_option linter.checkUnivs false in
/-- A categorical representation of `𝒮`, an object of `A_G(D^*)` for `𝒮 = SHV(G_F)`: a category
with a monoidal left action of `𝒮` (`B_Ǧ(D^*) = 2IndCoh(Loc_Ǧ(D^*))` is not realised).
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
structure CategoricalRepresentation (𝒮 : Type*) [Category 𝒮] [MonoidalCategory 𝒮] where
  /-- The category. -/ carrier : Type u
  [cat : Category.{v} carrier] [act : MonoidalLeftAction 𝒮 carrier]

attribute [instance] CategoricalRepresentation.cat CategoricalRepresentation.act

/-- A 1-morphism of categorical representations: an `𝒮`-linear functor.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
structure CategoricalRepresentation.Hom {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮]
    (M N : CategoricalRepresentation.{u, v} 𝒮) where
  /-- The functor. -/ functor : M.carrier ⥤ N.carrier
  [linear : functor.LeftLinear 𝒮]

attribute [instance] CategoricalRepresentation.Hom.linear

namespace CategoricalRepresentation

variable {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮]

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

/-- The identity 1-morphism: `𝟭` with the identity lineator.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def Hom.id (M : CategoricalRepresentation.{u, v} 𝒮) : M.Hom M where
  functor := 𝟭 M.carrier
  linear :=
    { μₗ _ _ := 𝟙 _
      δₗ _ _ := 𝟙 _
      μₗ_comp_δₗ _ _ := Category.id_comp _
      δₗ_comp_μₗ _ _ := Category.id_comp _ }

/-- The composite `G ∘ F` of 1-morphisms, with lineator `a ⊙ G(F x) ⟶ G(a ⊙ F x) ⟶ G(F(a ⊙ x))`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def Hom.comp {M N P : CategoricalRepresentation.{u, v} 𝒮} (F : M.Hom N) (G : N.Hom P) :
    M.Hom P where
  functor := F.functor ⋙ G.functor
  linear :=
    { μₗ a x := μₗ G.functor a (F.functor.obj x) ≫ G.functor.map (μₗ F.functor a x)
      δₗ a x := G.functor.map (δₗ F.functor a x) ≫ δₗ G.functor a (F.functor.obj x)
      μₗ_naturality_left f x := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [μₗ_naturality_left_assoc, ← G.functor.map_comp, μₗ_naturality_left,
          G.functor.map_comp, Category.assoc]
      μₗ_naturality_right a x y f := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [μₗ_naturality_right_assoc, ← G.functor.map_comp, μₗ_naturality_right,
          G.functor.map_comp, Category.assoc]
      μₗ_associativity a b x := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [Category.assoc, ← G.functor.map_comp, μₗ_associativity, G.functor.map_comp,
          G.functor.map_comp, μₗ_associativity_assoc, MonoidalLeftAction.actionHomRight_comp,
          Category.assoc, μₗ_naturality_right_assoc]
      μₗ_unitality x := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [Category.assoc, ← G.functor.map_comp, ← μₗ_unitality, ← μₗ_unitality]
      δₗ_naturality_left f x := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [← G.functor.map_comp_assoc, δₗ_naturality_left, G.functor.map_comp, Category.assoc,
          δₗ_naturality_left, Category.assoc]
      δₗ_naturality_right a x y f := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [← G.functor.map_comp_assoc, δₗ_naturality_right, G.functor.map_comp, Category.assoc,
          δₗ_naturality_right, Category.assoc]
      δₗ_associativity a b x := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [Category.assoc, δₗ_associativity, ← G.functor.map_comp_assoc, δₗ_associativity,
          G.functor.map_comp, G.functor.map_comp, MonoidalLeftAction.actionHomRight_comp]
        simp only [Category.assoc]
        rw [δₗ_naturality_right_assoc]
      δₗ_unitality_inv x := by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        rw [← G.functor.map_comp_assoc, ← δₗ_unitality_inv]
        exact δₗ_unitality_inv _ _
      μₗ_comp_δₗ a x := by
        dsimp only [Functor.comp_obj]
        rw [Category.assoc, ← G.functor.map_comp_assoc, Functor.LeftLinear.μₗ_comp_δₗ,
          Functor.map_id, Category.id_comp, Functor.LeftLinear.μₗ_comp_δₗ]
      δₗ_comp_μₗ a x := by
        dsimp only [Functor.comp_obj]
        rw [Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ_assoc, ← G.functor.map_comp,
          Functor.LeftLinear.δₗ_comp_μₗ, Functor.map_id] }

/-- A 2-morphism of categorical representations: a natural transformation `τ : F ⟶ G` compatible
with the lineators, `(a ⊙ τ_x) ≫ μₗ G a x = μₗ F a x ≫ τ_{a ⊙ x}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
@[ext]
structure Hom₂ {M N : CategoricalRepresentation.{u, v} 𝒮} (F G : M.Hom N) where
  /-- The natural transformation. -/ nat : F.functor ⟶ G.functor
  comm (a : 𝒮) (x : M.carrier) :
    a ⊴ₗ nat.app x ≫ μₗ G.functor a x = μₗ F.functor a x ≫ nat.app (a ⊙ₗ x)

/-- The identity 2-morphism `𝟙 F`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def Hom₂.id {M N : CategoricalRepresentation.{u, v} 𝒮} (F : M.Hom N) : Hom₂ F F where
  nat := 𝟙 F.functor
  comm a x := by
    rw [NatTrans.id_app, NatTrans.id_app, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Category.comp_id]

/-- The vertical composite `τ ≫ σ` of 2-morphisms.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def Hom₂.vcomp {M N : CategoricalRepresentation.{u, v} 𝒮} {F G H : M.Hom N} (τ : Hom₂ F G)
    (σ : Hom₂ G H) : Hom₂ F H where
  nat := τ.nat ≫ σ.nat
  comm a x := by
    rw [NatTrans.comp_app, NatTrans.comp_app, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc, σ.comm, ← Category.assoc, τ.comm, Category.assoc]

/-- The category of 1-morphisms `M ⟶ N` and 2-morphisms.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
instance homCategory (M N : CategoricalRepresentation.{u, v} 𝒮) : Category (M.Hom N) where
  Hom := Hom₂
  id := Hom₂.id
  comp := Hom₂.vcomp
  id_comp τ := Hom₂.ext (Category.id_comp τ.nat)
  comp_id τ := Hom₂.ext (Category.comp_id τ.nat)
  assoc τ σ ω := Hom₂.ext (Category.assoc τ.nat σ.nat ω.nat)

/-- Left whiskering `F ◁ τ : F ≫ G ⟶ F ≫ H`, with components `τ_{F x}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def Hom₂.whiskerLeft {M N P : CategoricalRepresentation.{u, v} 𝒮} (F : M.Hom N)
    {G H : N.Hom P} (τ : Hom₂ G H) : Hom₂ (F.comp G) (F.comp H) where
  nat := Functor.whiskerLeft F.functor τ.nat
  comm a x := by
    change a ⊴ₗ τ.nat.app (F.functor.obj x) ≫ μₗ H.functor a (F.functor.obj x) ≫
        H.functor.map (μₗ F.functor a x) =
      (μₗ G.functor a (F.functor.obj x) ≫ G.functor.map (μₗ F.functor a x)) ≫
        τ.nat.app (F.functor.obj (a ⊙ₗ x))
    rw [← Category.assoc, τ.comm, Category.assoc, Category.assoc, NatTrans.naturality]

/-- Right whiskering `τ ▷ H : F ≫ H ⟶ G ≫ H`, with components `H(τ_x)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
def Hom₂.whiskerRight {M N P : CategoricalRepresentation.{u, v} 𝒮} {F G : M.Hom N}
    (τ : Hom₂ F G) (H : N.Hom P) : Hom₂ (F.comp H) (G.comp H) where
  nat := Functor.whiskerRight τ.nat H.functor
  comm a x := by
    change a ⊴ₗ H.functor.map (τ.nat.app x) ≫ μₗ H.functor a (G.functor.obj x) ≫
        H.functor.map (μₗ G.functor a x) =
      (μₗ H.functor a (F.functor.obj x) ≫ H.functor.map (μₗ F.functor a x)) ≫
        H.functor.map (τ.nat.app (a ⊙ₗ x))
    rw [μₗ_naturality_right_assoc, ← H.functor.map_comp, τ.comm, H.functor.map_comp,
      Category.assoc]

/-- The bicategory `A_G(D^*)` of categorical representations of `𝒮`: `𝒮`-linear functors and
`μₗ`-compatible natural transformations. Its equivalences (not isomorphisms of carriers) are the
equivalences of the local geometric Langlands conjecture; there is no strict `Category` instance.
See more: ben-zvi-sakellaridis-venkatesh-relative, §D.6, bullet [Local geometric].
Catalogue: rt-def-local-geometric-langlands-conjecture. -/
instance bicategory : Bicategory (CategoricalRepresentation.{u, v} 𝒮) :=
  have ext {M N : CategoricalRepresentation.{u, v} 𝒮} {F G : M.Hom N} {τ σ : F ⟶ G}
      (h : ∀ x, (Hom₂.nat τ).app x = (Hom₂.nat σ).app x) : τ = σ :=
    Hom₂.ext (NatTrans.ext (funext h))
  { Hom := Hom
    id := Hom.id
    comp := Hom.comp
    homCategory M N := CategoricalRepresentation.homCategory M N
    whiskerLeft := Hom₂.whiskerLeft
    whiskerRight := Hom₂.whiskerRight
    associator F G H :=
      { hom := Hom₂.mk (Functor.associator F.functor G.functor H.functor).hom (fun a x => by
          change a ⊴ₗ 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj x))) ≫
              (μₗ H.functor a _ ≫ H.functor.map (μₗ G.functor a _)) ≫
              H.functor.map (G.functor.map (μₗ F.functor a x)) =
            (μₗ H.functor a _ ≫ H.functor.map (μₗ G.functor a _ ≫
              G.functor.map (μₗ F.functor a x))) ≫ 𝟙 _
          rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id,
            H.functor.map_comp, Category.assoc])
        inv := Hom₂.mk (Functor.associator F.functor G.functor H.functor).inv (fun a x => by
          change a ⊴ₗ 𝟙 (H.functor.obj (G.functor.obj (F.functor.obj x))) ≫
              (μₗ H.functor a _ ≫ H.functor.map (μₗ G.functor a _ ≫
              G.functor.map (μₗ F.functor a x))) =
            ((μₗ H.functor a _ ≫ H.functor.map (μₗ G.functor a _)) ≫
              H.functor.map (G.functor.map (μₗ F.functor a x))) ≫ 𝟙 _
          rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id,
            H.functor.map_comp, Category.assoc])
        hom_inv_id := Hom₂.ext (Functor.associator F.functor G.functor H.functor).hom_inv_id
        inv_hom_id := Hom₂.ext (Functor.associator F.functor G.functor H.functor).inv_hom_id }
    leftUnitor F :=
      { hom := Hom₂.mk (Functor.leftUnitor F.functor).hom (fun a x => by
          change a ⊴ₗ 𝟙 (F.functor.obj x) ≫ μₗ F.functor a x =
            (μₗ F.functor a x ≫ F.functor.map (𝟙 _)) ≫ 𝟙 _
          rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id,
            Functor.map_id, Category.comp_id])
        inv := Hom₂.mk (Functor.leftUnitor F.functor).inv (fun a x => by
          change a ⊴ₗ 𝟙 (F.functor.obj x) ≫ μₗ F.functor a x ≫ F.functor.map (𝟙 _) =
            μₗ F.functor a x ≫ 𝟙 _
          rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id,
            Functor.map_id, Category.comp_id])
        hom_inv_id := Hom₂.ext (Functor.leftUnitor F.functor).hom_inv_id
        inv_hom_id := Hom₂.ext (Functor.leftUnitor F.functor).inv_hom_id }
    rightUnitor F :=
      { hom := Hom₂.mk (Functor.rightUnitor F.functor).hom (fun a x => by
          change a ⊴ₗ 𝟙 (F.functor.obj x) ≫ μₗ F.functor a x = (𝟙 _ ≫ μₗ F.functor a x) ≫ 𝟙 _
          rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id])
        inv := Hom₂.mk (Functor.rightUnitor F.functor).inv (fun a x => by
          change a ⊴ₗ 𝟙 (F.functor.obj x) ≫ 𝟙 _ ≫ μₗ F.functor a x = μₗ F.functor a x ≫ 𝟙 _
          rw [MonoidalLeftAction.actionHomRight_id, Category.id_comp, Category.comp_id,
            Category.id_comp])
        hom_inv_id := Hom₂.ext (Functor.rightUnitor F.functor).hom_inv_id
        inv_hom_id := Hom₂.ext (Functor.rightUnitor F.functor).inv_hom_id }
    whiskerLeft_id F G := Hom₂.ext (Functor.whiskerLeft_id' F.functor)
    whiskerLeft_comp F _ _ _ τ σ :=
      Hom₂.ext (Functor.whiskerLeft_comp F.functor (Hom₂.nat τ) (Hom₂.nat σ))
    id_whiskerLeft τ := ext fun _ =>
      (Category.comp_id _).symm.trans (Category.id_comp _).symm
    comp_whiskerLeft _ _ _ _ τ := ext fun _ =>
      (Category.comp_id _).symm.trans (Category.id_comp _).symm
    id_whiskerRight F G := Hom₂.ext (Functor.whiskerRight_id' G.functor)
    comp_whiskerRight τ σ H :=
      Hom₂.ext (Functor.whiskerRight_comp (Hom₂.nat τ) (Hom₂.nat σ) H.functor)
    whiskerRight_id τ := ext fun _ =>
      (Category.comp_id _).symm.trans (Category.id_comp _).symm
    whiskerRight_comp τ G H := ext fun _ =>
      (Category.comp_id _).symm.trans (Category.id_comp _).symm
    whisker_assoc F _ _ τ H := ext fun _ =>
      (Category.comp_id _).symm.trans (Category.id_comp _).symm
    whisker_exchange τ σ := ext fun _ => ((Hom₂.nat σ).naturality _).symm
    pentagon F G H I := ext fun _ => by
      change I.functor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rw [Functor.map_id, Category.id_comp, Category.id_comp]
    triangle F G := ext fun _ => by
      change 𝟙 _ ≫ 𝟙 _ = G.functor.map (𝟙 _)
      rw [Functor.map_id, Category.id_comp] }

end CategoricalRepresentation

end CategoryTheory

namespace AlgebraicGeometry

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The local Hecke stack `Hecke^loc_{G,x} = L⁺(G)_x \ L(G)_x / L⁺(G)_x` at `R` (the source:
`G = G_ad`): the Hecke groupoid of `L⁺G → LG`.
See more: glc-v-multiplicity-one, §8.8.6, (8.39).
Catalogue: rt-con-local-hecke-stack-2. -/
abbrev LoopGroup.LocalHeckeStack (R : Type*) [CommRing R] [Algebra k R] : Type _ :=
  (ArcGroup.toLoopGroup k H R).HeckeGroupoid

set_option linter.checkUnivs false in
/-- A multiplicative `μ₂`-gerbe on `L(G)` at `R` with a multiplicative trivialisation on `L⁺(G)`,
at a separably closed field `R` with `2 ≠ 0`: there the fibres (square roots of `det_g`) are
nonempty and connected; at a general test ring they are so only étale-locally.
See more: glc-ii-kac-moody-fle, §1.1.14.
Catalogue: rt-con-multiplicative-2-gerbe-loop-group-trivialized-arc-group. -/
abbrev LoopGroup.ArcTrivializedGerbe (R : Type*) [Field R] [IsSepClosed R] [NeZero (2 : R)]
    [Algebra k R] : Type _ :=
  Σ 𝒢 : MultiplicativeGerbe.{u, v} (rootsOfUnity 2 R) (LoopGroup k H R),
    𝒢.Trivialization (ArcGroup.toLoopGroup k H R)

end AlgebraicGeometry
