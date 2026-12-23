import Canon.AlgebraicGeometry.Stack.Artin
import Canon.AlgebraicGeometry.Stack.Artin.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RingHom.Smooth

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Stack.Artin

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

open LaurentPolynomial Polynomial

/-- The base `Spec ℤ`. -/
abbrev specZ : Scheme.{0} := Spec (CommRingCat.of ℤ)

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹] = Spec ℤ[ℤ]` over `Spec ℤ`. -/
abbrev gm : Over specZ := (Spec (CommRingCat.of ℤ[T;T⁻¹])).asOver specZ

/-- `𝔾ₘ → Spec ℤ` is smooth (`ℤ[T, T⁻¹]` is a localisation of `ℤ[X]`). -/
theorem smooth_gm : Smooth gm.hom := by
  have : Algebra.Smooth ℤ ℤ[X] := {}
  have : Algebra.Smooth ℤ[X] ℤ[T;T⁻¹] := Algebra.Smooth.of_isLocalization_Away (X : ℤ[X])
  have : Algebra.Smooth ℤ ℤ[T;T⁻¹] := Algebra.Smooth.comp ℤ ℤ[X] ℤ[T;T⁻¹]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact this

/-- `𝔾ₘ → Spec ℤ` is surjective (the unit section `Spec ℤ → 𝔾ₘ` splits it). -/
theorem surjective_gm : Surjective gm.hom :=
  ⟨fun x => ⟨η[gm].left x, by rw [← Scheme.Hom.comp_apply, Over.w η[gm]]; rfl⟩⟩

/-- The classifying stack `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]`, presented by the groupoid `𝔾ₘ ⇉ Spec ℤ`: one
object, automorphism group `𝔾ₘ` — the Artin, not Deligne–Mumford, stack of Frenkel, Lectures on
the Langlands program and conformal field theory, §3.3, p. 39 (line bundles have continuous
automorphism group the multiplicative group).
Catalogue: rt-def-artin-stack. -/
def bGm : ArtinStack specZ := classifying gm smooth_gm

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

/-- `B𝔾ₘ` satisfies the standing hypotheses of Beilinson–Drinfeld §7.3.1: smooth over `Spec ℤ`,
quasi-compact (the whole atlas `Spec ℤ` is quasi-compact), and condition (310) (affine
diagonal; `𝔾ₘ` is affine).
Catalogue: rt-def-algebraic-stack-affine-diagonal. -/
theorem isSmoothQuasiCompactAffineDiagonal_bGm : bGm.IsSmoothQuasiCompactAffineDiagonal where
  smooth := by change Smooth (𝟙 specZ); infer_instance
  quasiCompact := ⟨⊤, by
    rw [TopologicalSpace.Opens.coe_top]
    exact (isCompact_univ : IsCompact (Set.univ : Set specZ)), fun x =>
      ⟨bGm.unit x, trivial, by rw [← Scheme.Hom.comp_apply, bGm.unit_tgt]; rfl⟩⟩
  affineDiagonal := hasAffineDiagonal_bGm

attribute [local instance] smooth_gm surjective_gm in
/-- The morphism of presentations from the Čech groupoid `𝔾ₘ ×_ℤ 𝔾ₘ ⇉ 𝔾ₘ` of the smooth cover
`𝔾ₘ → Spec ℤ` to the trivial groupoid `Spec ℤ ⇉ Spec ℤ` (Moerdijk, Orbifolds as groupoids: the
Čech groupoid of a cover maps to the base).
Catalogue: rt-def-artin-stack. -/
def cechGmHom :
    (ArtinSanity.cech gm.hom).Hom (ArtinSanity.ofScheme (𝟙 specZ)) :=
  ArtinSanity.cechHom gm.hom

attribute [local instance] smooth_gm surjective_gm in
/-- The Čech groupoid of the smooth surjective cover `𝔾ₘ → Spec ℤ` is weakly (Morita) equivalent
to `Spec ℤ ⇉ Spec ℤ`: both present the stack `Spec ℤ`.
Catalogue: rt-def-artin-stack. -/
theorem isWeakEquivalence_cechGmHom : cechGmHom.IsWeakEquivalence :=
  ArtinSanity.isWeakEquivalence_cechHom gm.hom

end Gm

end RT.Witnesses.AlgebraicGeometry.Stack.Artin

