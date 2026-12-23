import Canon.AlgebraicGeometry.RationalMap.Space
import Canon.AlgebraicGeometry.RationalMap.Space.Sanity
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Opposite AlgebraicGeometry AlgebraicGeometry.Prestack

namespace RT.Witnesses
namespace AlgebraicGeometry.RationalMap.Space

section Trivial

open scoped MonObj
open CartesianMonoidalCategory

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]
variable (H T : D) [GrpObj H]

/-- The action of `H` on the product `H ⊗ T` which multiplies the `H`-coordinate on
the left and leaves `T` alone. -/
abbrev leftModObj :
    ModObj H (H ⊗ T) where
  smul := (α_ H H T).inv ≫ μ ▷ T
  one_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, MonObj.one_eq_one, MonObj.comp_one,
        leftUnitor_hom]
  mul_smul := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonObj.mul_eq_mul, MonObj.comp_mul, mul_assoc]

attribute [local instance]
  leftModObj

/-- The defining formula of the left action. -/
lemma left_smul :
    ModObj.smul (M := H) (X := H ⊗ T) = (α_ H H T).inv ≫ μ ▷ T :=
  rfl

/-- Acting on the left does not change the `T`-coordinate. -/
lemma left_smul_snd :
    ModObj.smul (M := H) (X := H ⊗ T) ≫ snd H T =
      snd H (H ⊗ T) ≫ snd H T := by
  rw [left_smul]
  simp

/-- Invertibility of the shear map `(g, h, y) ↦ ((g h, y), (h, y))`; the inverse
recovers `g` as the quotient of the two `H`-coordinates. -/
lemma isIso_left_shear [HasPullbacks D] :
    IsIso (pullback.lift
      (ModObj.smul (M := H) (X := H ⊗ T))
      (snd H (H ⊗ T)) (left_smul_snd H T)) := by
  refine ⟨lift
      ((pullback.fst (snd H T) (snd H T) ≫ fst H T) *
        (pullback.snd (snd H T) (snd H T) ≫ fst H T)⁻¹)
      (pullback.snd _ _), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, Category.id_comp, lift_fst, lift_snd, MonObj.comp_mul,
        GrpObj.comp_inv, pullback.lift_snd, pullback.lift_fst_assoc,
        pullback.lift_snd_assoc]
      simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
    · simp only [Category.assoc, lift_snd, pullback.lift_snd, Category.id_comp]
  · apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · simp [MonObj.comp_mul, MonObj.mul_eq_mul, left_smul]
      · simp [pullback.condition, left_smul]
    · simp only [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp]

variable {B : Scheme.{0}} (𝒦 V : Over B) [GrpObj 𝒦]

/-- The projection `𝒦 ×_B V → V` is surjective, being split by the unit of `𝒦`. -/
lemma surjective_snd :
    Surjective (snd 𝒦 V).left := by
  rw [Over.snd_left]
  let s : V.left ⟶ pullback 𝒦.hom V.hom :=
    pullback.lift (V.hom ≫ (η[𝒦]).left) (𝟙 V.left) (by simp)
  have hs : s ≫ pullback.snd 𝒦.hom V.hom = 𝟙 V.left := pullback.lift_snd _ _ _
  have : Surjective (s ≫ pullback.snd 𝒦.hom V.hom) := by
    rw [hs]
    infer_instance
  exact Surjective.of_comp s _

/-- For `𝒦` flat and locally of finite presentation, the product `𝒦 ×_B V → V`
viewed as the trivial `𝒦`-torsor over `V`. -/
def trivialTorsor [Flat 𝒦.hom] [LocallyOfFinitePresentation 𝒦.hom] :
    Scheme.Torsor 𝒦 V where
  tot := 𝒦 ⊗ V
  proj := snd 𝒦 V
  smul_proj := left_smul_snd 𝒦 V
  isIso_act := isIso_left_shear 𝒦 V
  flat := by
    rw [Over.snd_left]
    infer_instance
  surjective := surjective_snd 𝒦 V
  locallyOfFinitePresentation := by
    rw [Over.snd_left]
    infer_instance

end Trivial

/-- The field `ℚ`, as an object of commutative rings. -/
abbrev ringQ : CommRingCat.{0} :=
  .of ℚ

/-- The polynomial ring `ℚ[x]`, functions on the affine line. -/
abbrev ringA1 : CommRingCat.{0} :=
  .of (Polynomial ℚ)

/-- The structure morphism `𝔸¹_ℚ → Spec ℚ`, our curve. -/
abbrev affineLine :
    Spec ringA1 ⟶ Spec ringQ :=
  Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (Polynomial ℚ)

/-- The Laurent polynomials `ℚ[t, t⁻¹]`, the Hopf algebra of functions on `𝔾_m`. -/
abbrev ringGm : CommRingCat.{0} :=
  .of (LaurentPolynomial ℚ)

/-- The multiplicative group `𝔾_m` as a scheme over `Spec ℚ`. -/
abbrev gmQ : Over (Spec ringQ) :=
  (Spec ringGm).asOver (Spec ringQ)

instance : GrpObj (Over.mk gmQ.hom) :=
  inferInstanceAs (GrpObj gmQ)

instance : Flat gmQ.hom := by
  change Flat (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [Flat.SpecMap_iff]
  exact RingHom.flat_algebraMap_iff.2 inferInstance

instance :
    LocallyOfFinitePresentation gmQ.hom := by
  change LocallyOfFinitePresentation
    (Spec.map <| CommRingCat.ofHom <| algebraMap ℚ (LaurentPolynomial ℚ))
  rw [LocallyOfFinitePresentation.SpecMap_iff]; exact RingHom.finitePresentation_algebraMap.2
    (Algebra.FinitePresentation.of_finiteType.1 inferInstance)

/-- The base change of `𝔾_m` to the affine line, a constant group scheme
`𝔾_m × 𝔸¹ → 𝔸¹`. -/
abbrev gmA1 : Over (Spec ringA1) :=
  Over.mk (pullback.snd gmQ.hom affineLine)

instance : GrpObj gmA1 :=
  Over.grpObjMkPullbackSnd

instance : Flat gmA1.hom := by
  dsimp
  infer_instance

instance : LocallyOfFinitePresentation gmA1.hom := by
  dsimp
  infer_instance

/-- The base `B = Spec ℚ` itself, taken as the affine test scheme `S`. -/
abbrev testS :
    AffineOver (Spec ringQ) :=
  CostructuredArrow.mk
    (Y := AffineScheme.Spec.obj (op ringQ))
    (𝟙 (Spec ringQ))

/-- The fibre product `S ×_B X`, a copy of `𝔸¹_ℚ`, with its map to `X`. -/
abbrev curveS : Over (Spec ringA1) :=
  Over.mk (pullback.snd testS.hom affineLine)

/-- `E⁰`, the trivial torsor under `𝔾_m` over `S ×_B X`. -/
abbrev trivialGm : Scheme.Torsor gmA1 curveS :=
  trivialTorsor gmA1 curveS

/-- A scheme has at most one morphism to `Spec ℚ`, since a ring receives at most one
homomorphism from `ℚ`. -/
lemma hom_specQ_ext {V : Scheme.{0}} (a b : V ⟶ Spec ringQ) :
    a = b := by
  refine ext_of_isAffine ?_
  refine (cancel_epi (Scheme.ΓSpecIso ringQ).inv).1 (CommRingCat.hom_ext ?_)
  exact RingHom.ext_rat _ _

/-- The function `x` on `S ×_B X = 𝔸¹_ℚ`, pulled back from `X`. -/
def coord : Γ(curveS.left, ⊤) :=
  (pullback.snd testS.hom affineLine).appTop
    ((Scheme.ΓSpecIso ringA1).inv Polynomial.X)

/-- The non-vanishing locus of the coordinate, i.e. `𝔸¹_ℚ − {0}` inside `S ×_B X`. -/
abbrev punctured : curveS.left.Opens :=
  curveS.left.basicOpen coord

/-- Restricted to an open `V` contained in `𝔸¹_ℚ − {0}`, the coordinate becomes
invertible. -/
lemma isUnit_coord (V : curveS.left.Opens) (hV : V ≤ punctured) :
    IsUnit (V.ι.appTop coord) := by
  let S := V.toScheme
  have hall : S.basicOpen (V.ι.appTop coord) = ⊤ := by
    rw [← Scheme.preimage_basicOpen_top, eq_top_iff]
    exact (Scheme.Opens.ι_preimage_self V).symm.le.trans
      (Scheme.Hom.preimage_mono _ hV)
  have hpt : ∀ z : S, z ∈ S.basicOpen (V.ι.appTop coord) := fun z => by
    rw [hall]
    trivial
  exact RingedSpace.isUnit_of_isUnit_germ S.toRingedSpace ⊤ _
    (fun z _ => (Scheme.mem_basicOpen_top S _ z).1 (hpt z))

/-- Over an open `V ⊆ 𝔸¹_ℚ − {0}` the coordinate is a unit, hence a point of `𝔾_m`;
this is the corresponding section `t` of `E⁰`. -/
def coordSection (V : curveS.left.Opens) (hV : V ≤ punctured) :
    V.toScheme ⟶ trivialGm.tot.left :=
  let consts : ℚ →+* Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso ringQ).inv ≫ (V.ι ≫ curveS.hom ≫ affineLine).appTop).hom
  let evalAt : ringGm ⟶ Γ(V.toScheme, ⊤) :=
    CommRingCat.ofHom (LaurentPolynomial.eval₂ consts (isUnit_coord V hV).unit)
  let intoGm : V.toScheme ⟶ Spec ringGm := V.toScheme.toSpecΓ ≫ Spec.map evalAt
  let intoGmA1 : V.toScheme ⟶ gmA1.left :=
    pullback.lift intoGm (V.ι ≫ curveS.hom) (hom_specQ_ext _ _)
  pullback.lift intoGmA1 V.ι (pullback.lift_snd _ _ _)

lemma coordSection_proj (V : curveS.left.Opens) (hV : V ≤ punctured) :
    coordSection V hV ≫ trivialGm.proj.left = V.ι := by
  change _ ≫ (CartesianMonoidalCategory.snd gmA1 curveS).left = _
  rw [Over.snd_left]
  rw [coordSection, pullback.lift_snd]

instance : IsIso testS.hom :=
  inferInstanceAs (IsIso (𝟙 (Spec ringQ)))

/-- The point of `𝔸¹_ℚ` given by the zero ideal of `ℚ[x]`, its generic point. -/
def genericA1 : Spec ringA1 :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ))

/-- The same generic point, transported to `S ×_B X` along the isomorphism with
`𝔸¹_ℚ`. -/
def genericPt : curveS.left :=
  inv (pullback.snd testS.hom affineLine) genericA1

/-- The coordinate does not vanish at the generic point, so the latter belongs to
`𝔸¹_ℚ − {0}`. -/
lemma genericPt_mem :
    genericPt ∈ punctured := by
  let q := pullback.snd testS.hom affineLine
  have hq : q genericPt = genericA1 := by
    rw [genericPt, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  rw [punctured, coord]
  rw [← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  change q genericPt ∈ PrimeSpectrum.basicOpen Polynomial.X
  rw [hq]
  exact fun hX => Polynomial.X_ne_zero hX

/-- Admissibility in Gaitsgory's sense of the open `𝔸¹_ℚ − {0}`: for each
algebraically closed `k` and each `Spec k → S`, it has a point in the geometric fibre of
`S ×_B X → S`. -/
lemma punctured_admissible (k : Type) [Field k] [IsAlgClosed k]
    (s : Spec (.of k) ⟶ AffineScheme.forgetToScheme.obj testS.left) :
    Nonempty ↑(pullback s (punctured.ι ≫ pullback.fst testS.hom affineLine)) := by
  have hrange : genericPt ∈ Set.range punctured.ι := by
    rw [Scheme.Opens.range_ι]
    exact genericPt_mem
  obtain ⟨x, -⟩ := hrange
  obtain ⟨w, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := s) (g := punctured.ι ≫ pullback.fst testS.hom affineLine)
    (show Spec (.of k) from (default : PrimeSpectrum k))
    x (Subsingleton.elim (α := PrimeSpectrum ℚ) _ _)
  exact ⟨w⟩

/-- Take `G = 𝔾_m`, the curve `X = 𝔸¹_ℚ → Spec ℚ` and `S = Spec ℚ`.
This is the `S`-point `(E⁰, t)` of the naive Grassmannian `Gr`: the trivial `𝔾_m`-torsor `E⁰`
on `S ×_B X = 𝔸¹_ℚ`, with the generic trivialisation `t` represented by the coordinate. That
function is a unit on the admissible open `𝔸¹_ℚ − {0}`, and the section it defines has no
extension across `0`. -/
def grGm :
    NaiveGrassmannian affineLine gmA1 testS where
  torsor := trivialGm
  triv :=
    Quot.mk _
      ⟨⟨punctured, punctured_admissible⟩,
        ⟨coordSection punctured le_rfl,
          NaiveGrassmannian.section_comp_hom affineLine gmA1 trivialGm
            punctured.ι _ (coordSection_proj punctured le_rfl)⟩⟩
  triv_section :=
    ⟨_, rfl, coordSection_proj punctured le_rfl⟩

/-- MODEL (non-degenerate). The point `(E⁰, t)` of the naive Grassmannian (`G = 𝔾_m`,
`X = 𝔸¹_ℚ`) has an identity morphism, lying over `𝟙 : Spec ℚ ⟶ Spec ℚ`. Its underlying map is
the identity of `𝔾_m × 𝔸¹_ℚ`, which is equivariant and cartesian and fixes the germ of `t`. -/
def grGmHomId :
    NaiveGrassmannian.Hom affineLine gmA1 grGm grGm :=
  NaiveGrassmannian.Hom.id grGm

/-- Regarding the naive Grassmannian of `G = 𝔾_m` over `X = 𝔸¹_ℚ` as
a category fibred over affine `ℚ`-schemes, this is its object `(Spec ℚ, (E⁰, t))`. -/
def grGmTotal :
    NaiveGrassmannian.Total affineLine gmA1 where
  base := testS
  pt := grGm

end AlgebraicGeometry.RationalMap.Space
end RT.Witnesses
