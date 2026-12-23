import Canon.AlgebraicGeometry.AffineGrassmannian.IwahoriGroup
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.CharacterSheaf
import Canon.Lemmas.ComplementaryLemmas.FunctorSheaves.MuTwo
import Canon.Lemmas.ComplementaryLemmas.SetSheaves.TorusHecke
import Canon.Lemmas.ComplementaryLemmas.SheafFormalism.PointRepresentation
import Canon.RepresentationTheory.GeometricLanglands.Satake

namespace CategoryTheory.ShriekSheafFormalism.SatakeSanity

noncomputable section

universe w v u

open MonoidalCategory CartesianMonoidalCategory ComplementaryLemmas ComplementaryLemmas.ShriekSheafFormalism
open scoped MonObj

/-- For sheaves of vector spaces on discrete spaces, the `G`-equivariant sheaves on a point are the
representations of the group `G`. For the group of order two there are two one-dimensional ones. -/
theorem nonempty_rep_equivalence (k : Type u) [CommRing k] (G : Type u) [Group G] :
    letI : ModObj (ModuleFamilies.groupObj G).X PUnit.{u + 1} := .trivialAction _ _
    Nonempty (Rep.{u} k G ≌ (ModuleFamilies.formalism k).CategoricalHecke
      (ModuleFamilies.groupObj G).X (X := PUnit.{u + 1}) ⊤) :=
  ⟨(ModuleFamilies.repFunctor k G).asEquivalence⟩

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {F : ShriekSheafFormalism.{w} C} [IsCoherent F] {K : C} [GrpObj K] {X : C} [ModObj K X]

/-- The lifting of the action by equal elements is the same. -/
theorem hom_congr (M : (IsCoherent.coherentPullback (F := F)).pseudofunctor.EquivariantObject K X)
    {T : C} {g g' : T ⟶ K} (e : g = g') {x y : T ⟶ X} (h : g • x = y) (h' : g' • x = y) :
    M.hom g x y h = M.hom g' x y h' := by
  subst e
  rfl

/-- The sheaf beneath an object of the categorical Hecke algebra is isomorphic to its translates. -/
theorem isEquivariant_forget {perv : ObjectProperty (F.D X)} (M : F.CategoricalHecke K perv) :
    F.IsEquivariant γ[K, X] ((EquivariantSheaf.forget K perv).obj M) := by
  have h : (fst K X) • snd K X = γ[K, X] := by simp [Hom.smul_def]
  have h' : (fst K X)⁻¹ • γ[K, X] = snd K X := by rw [← h, inv_smul_smul]
  refine ⟨⟨M.obj.hom _ _ _ h', M.obj.hom _ _ _ h, ?_, ?_⟩⟩
  · exact (M.obj.hom_comp _ _ _ _ _ h' h (by simp)).trans
      ((hom_congr M.obj (mul_inv_cancel _) _ (one_smul _ _)).trans (M.obj.hom_one _ _))
  · exact (M.obj.hom_comp _ _ _ _ _ h h' (by simp)).trans
      ((hom_congr M.obj (inv_mul_cancel _) _ (one_smul _ _)).trans (M.obj.hom_one _ _))

end

end CategoryTheory.ShriekSheafFormalism.SatakeSanity

namespace AlgebraicGeometry.AffineGrassmannian.SatakeSanity

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra WithConv ComplementaryLemmas
  ComplementaryLemmas.ShriekSheafFormalism

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {x : H}

/-- The character of `G = Spec H` of a group-like element `x`, on the points over an algebra. -/
def pointsCharacter (hx : IsGroupLikeElem k x) (R : Type u) [CommRing R] [Algebra k R] :
    Points k H R →* R where
  toFun g := g.1 x
  map_one' := by
    rw [Units.val_one, AlgHom.convOne_apply, hx.counit_eq_one, map_one]
  map_mul' g h := by
    rw [Units.val_mul, AlgHom.convMul_apply, hx.comul_eq_tmul_self]
    simp

/-- The character of the arc group through the evaluation at `t = 0`. -/
def arcCharacter (hx : IsGroupLikeElem k x) (R : CommAlgCat.{u} k) :
    (arcGroupFunctor k H).obj R →* R :=
  (pointsCharacter hx R).comp (ArcGroup.evalZero k H R)

theorem arcCharacter_map (hx : IsGroupLikeElem k x) {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (g : (arcGroupFunctor k H).obj R) :
    arcCharacter hx S ((arcGroupFunctor k H).map f g) = f.hom (arcCharacter hx R g) :=
  congrArg (pointsCharacter hx _) (EquivariantCrystal.evalZero_map k f g)

/-- The functions on the affine Grassmannian with the action of the arc group by a character of `G`.
-/
def characterObject (hx : IsGroupLikeElem k x) :
    SphericalHecke k H (FunctorSheaves.formalism (CommAlgCat.{u} k) k) ⊤ :=
  FunctorSheaves.characterSheaf (loopCosetFunctor k H) (arcCharacter hx) (arcCharacter_map hx)

/-- A nontrivial character of `G` gives an object of the spherical Hecke category that is not
isomorphic to the functions with the trivial action, though the underlying sheaves are the same. -/
theorem isEmpty_iso_characterObject (hx : IsGroupLikeElem k x) (h : x ≠ 1) :
    (sphericalSheaf k H _ ⊤).obj (characterObject (k := k) (H := H) .one) =
        (sphericalSheaf k H _ ⊤).obj (characterObject hx) ∧
      IsEmpty (characterObject (k := k) (H := H) .one ≅ characterObject hx) := by
  refine ⟨rfl, ⟨fun e => h ?_⟩⟩
  let R : CommAlgCat.{u} k := .of k H
  let g : ArcGroup k H R := Points.ofAlgHom k H ((Algebra.ofId H (PowerSeries H)).restrictScalars k)
  have := FunctorSheaves.eq_one_of_iso (hχ := arcCharacter_map hx)
    (fun (R : CommAlgCat.{u} k) (g : ArcGroup k H R) =>
      map_one (ArcGroup.evalZero k H R g).1.ofConv) e (R := R) g (QuotientGroup.mk 1 : _ ⧸ _)
    ((congrArg QuotientGroup.mk ((mul_one _).trans (one_mul _).symm)).trans
      (QuotientGroup.mk_mul_of_mem 1 ⟨g, rfl⟩))
  refine Eq.trans ?_ this
  change x = PowerSeries.constantCoeff (PowerSeries.C x)
  simp

/-- Over the field with two elements the loop group of `μ₂` has a single point, but its spherical
Hecke category has two objects that are not isomorphic and have the same underlying sheaf. So this
category does not depend only on the points over the base field. -/
theorem exists_isEmpty_iso_muTwo : Subsingleton (LoopGroup (ZMod 2) MuTwo.functions (ZMod 2)) ∧
    ∃ A B : SphericalHecke (ZMod 2) MuTwo.functions
        (FunctorSheaves.formalism (CommAlgCat (ZMod 2)) (ZMod 2)) ⊤,
      (sphericalSheaf _ _ _ _).obj A = (sphericalSheaf _ _ _ _).obj B ∧ IsEmpty (A ≅ B) :=
  ⟨inferInstance, _, _, isEmpty_iso_characterObject
    (MonoidAlgebra.isGroupLikeElem_of (Multiplicative.ofAdd (1 : ZMod 2))) fun h =>
      absurd (MonoidAlgebra.of_injective (h.trans (map_one _).symm)) (by decide)⟩

section HeckeAction

open ShriekSheafFormalism SetSheaves

/-- The families of modules over the points of the affine Grassmannian have twisted products. -/
theorem nonempty_twistedProduct (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H] :
    Nonempty ((valueFormalism k (CommAlgCat.of k k)).TwistedProduct
      (convolutionGrassmannian k H) ⊤) :=
  ⟨grassmannianTwistedProduct H⟩

/-- The affine Grassmannian of the multiplicative group over a field has the points `t^n`. For a
representation `V` of the dual group, with weight spaces `V_n`, the sheaf `H_V` has the stalk `V_n`
at `t^n`. Its action moves the support: `H_V ⋆ δ_m` has the stalk `V_(n - m)` at `t^n`. -/
theorem nonempty_heckeAction_gm (F : Type) [Field F]
    (T : (valueFormalism F (CommAlgCat.of F F)).TwistedProduct
      (convolutionGrassmannian F (LaurentPolynomial F)) ⊤)
    (V : FDComod F (LaurentPolynomial F)) (m n : ℤ) :
    Nonempty (stalkAt ((heckeAction T (m := snd _ _) trivial (gmSheaf F)).obj
        (skyscraper F (X := loopCosetFunctor F (LaurentPolynomial F)) (gmPoint F m), V))
          (gmPoint F n) ≅
      .of F (FDComod.weightSpace (BialgHom.id F (AddMonoidAlgebra F ℤ)) V (n - m))) :=
  ⟨gmHeckeIso F T V m n⟩

end HeckeAction

end

end AlgebraicGeometry.AffineGrassmannian.SatakeSanity
