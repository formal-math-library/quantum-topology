import Canon.AlgebraicGeometry.Stack.Artin.Geometric
import Canon.AlgebraicGeometry.Stack.Artin.Geometric.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RingHom.Smooth

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Stack.Artin.Geometric

open _root_.AlgebraicGeometry

section Classifying

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- The presentation `G ⇉ S` of the classifying stack `BG = [S/G]` of a smooth group
scheme `G` over `S`: source and target the structure map, composition the multiplication. -/
def classifying (hG : Smooth G.hom) : ArtinStack S where
  obj := S
  arr := G.left
  toBase := 𝟙 S
  src := G.hom
  tgt := G.hom
  unit := η[G].left
  inv := ι[G].left
  comp := μ[G].left
  src_toBase := rfl
  unit_src := Over.w η[G]
  unit_tgt := Over.w η[G]
  inv_src := Over.w ι[G]
  inv_tgt := Over.w ι[G]
  comp_src := (Over.w μ[G]).trans pullback.condition
  comp_tgt := Over.w μ[G]
  unit_comp := by
    exact congrArg CommaMorphism.left (one_mul (𝟙 G))
  comp_unit := by
    exact congrArg CommaMorphism.left (mul_one (𝟙 G))
  inv_comp := by
    exact (congrArg CommaMorphism.left (inv_mul_cancel (𝟙 G)) :)
  comp_inv := by
    exact (congrArg CommaMorphism.left (mul_inv_cancel (𝟙 G)) :)
  assoc := by
    let t : pullback (pullback.snd G.hom G.hom ≫ G.hom) G.hom ⟶ S := pullback.snd _ _ ≫ G.hom
    have hb : (pullback.fst _ _ ≫ pullback.snd G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc]; exact pullback.condition
    have ha : (pullback.fst _ _ ≫ pullback.fst G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc, pullback.condition (f := G.hom), ← Category.assoc]; exact hb
    let a : Over.mk t ⟶ G := Over.homMk _ ha
    let b : Over.mk t ⟶ G := Over.homMk _ hb
    let c : Over.mk t ⟶ G := Over.homMk (pullback.snd _ _) rfl
    have hP : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom =
        pullback.lift a.left b.left (ha.trans hb.symm) := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).symm
    have hL : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom ≫ μ[G].left =
        (a * b).left := by
      rw [hP]; rfl
    simp only [hL]
    exact congrArg CommaMorphism.left (mul_assoc a b c)
  smooth_src := hG
  smooth_tgt := hG

end Classifying

section Gm

open LaurentPolynomial

/-- The base `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹] = Spec ℤ[ℤ]` over `Spec ℤ`. -/
abbrev gm : Over specZ := (Spec (CommRingCat.of ℤ[T;T⁻¹])).asOver specZ

/-- The classifying stack `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]`, presented by the groupoid `𝔾ₘ ⇉ Spec ℤ`. -/
def bGm : ArtinStack specZ := classifying gm GeometricSanity.smooth_gm

/-- `B𝔾ₘ` has affine diagonal: `𝔾ₘ → Spec ℤ ×_ℤ Spec ℤ` is a morphism of affine schemes. -/
theorem hasAffineDiagonal_bGm : bGm.HasAffineDiagonal := by
  change IsAffineHom (pullback.lift gm.hom gm.hom _ : gm.left ⟶ pullback (𝟙 specZ) (𝟙 specZ))
  have e : (pullback.lift gm.hom gm.hom rfl : gm.left ⟶ pullback (𝟙 specZ) (𝟙 specZ)) =
      gm.hom ≫ inv (pullback.fst (𝟙 specZ) (𝟙 specZ)) := by
    rw [IsIso.eq_comp_inv, pullback.lift_fst]
  rw [e]
  have : IsAffineHom gm.hom := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
    infer_instance
  infer_instance

/-- The classifying stack `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]` is quasi-separated: its diagonal is affine,
hence quasi-compact and quasi-separated. It is an Artin stack with positive-dimensional
stabilisers, in the sense of the cited source (2, §4.1.9).
Catalogue: rt-def-quasi-compactness-quasi-separatedness-k-artin-stacks-k-repre. -/
theorem isQuasiSeparated_bGm : bGm.IsQuasiSeparated :=
  GeometricSanity.isQuasiSeparated_of_hasAffineDiagonal bGm hasAffineDiagonal_bGm

/-- The affine line `𝔸¹ = Spec ℤ[ℕ] = Spec ℤ[X]` over `Spec ℤ`, a monoid scheme under
multiplication (`X ↦ X ⊗ X`). -/
abbrev a1 : Over specZ := (Spec (CommRingCat.of (AddMonoidAlgebra ℤ ℕ))).asOver specZ

/-- The inclusion `𝔾ₘ → 𝔸¹` of monoid schemes, `Spec` of `ℤ[ℕ] → ℤ[ℤ]`, `X ↦ T`. -/
def gmToA1 : gm ⟶ a1 :=
  ((bialgSpec (CommRingCat.of ℤ)).map (CommBialgCat.ofHom
    (AddMonoidAlgebra.mapDomainBialgHom ℤ (Nat.castAddMonoidHom ℤ))).op).hom

instance : IsMonHom gmToA1 := Mon.Hom.isMonHom_hom _

/-- The scaling action of `𝔾ₘ` on `𝔸¹`, the regular action of the monoid `𝔸¹`
restricted along `𝔾ₘ → 𝔸¹`. -/
instance scaling : ModObj gm a1 :=
  letI : ModObj a1 a1 := .regular a1
  Mod.scalarRestriction gmToA1 a1

/-- The scaling action is `(t, x) ↦ t x`: include `t` into `𝔸¹`, then multiply in `𝔸¹`. -/
theorem smul_scaling : γ[gm, a1] = gmToA1 ▷ a1 ≫ μ[a1] := rfl

/-- `[𝔸¹ / 𝔾ₘ]`, the quotient of the affine line by `𝔾ₘ` acting by scaling, as a finite-type
quotient model `X̄ = X_n^l / G_N` over `Spec ℤ` (`G_N = 𝔾ₘ` smooth affine, `X_n^l = 𝔸¹` of
finite type), in the sense of Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §7.3.3.
Catalogue: rt-con-finite-type-artin-stack-models-x-n-l-shv-n-l. -/
def scalingModel : FiniteTypeQuotientModel specZ where
  group := gm
  space := a1
  smooth_group := GeometricSanity.smooth_gm
  isAffineHom_group := by
    change IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
    infer_instance
  locallyOfFiniteType_space := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ ℕ))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap]
    infer_instance
  quasiCompact_space := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap ℤ (AddMonoidAlgebra ℤ ℕ))))
    infer_instance

end Gm

end RT.Witnesses.AlgebraicGeometry.Stack.Artin.Geometric
