import Canon.CategoryTheory.Triangulated.Recollement
import Canon.Lemmas.ComplementaryLemmas.AffineHecke.AdicRecollement
import Canon.Lemmas.ComplementaryLemmas.Coxeter.ParabolicLongest
import Canon.Lemmas.ComplementaryLemmas.Soergel.AntisphericalOperator
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Triangulated
import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.Standard
import Canon.RepresentationTheory.GeometricLanglands.Satake.Standard
import Canon.RepresentationTheory.Modular.ProjectiveCover
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

universe v u w

noncomputable section

open CategoryTheory Opposite Limits

namespace CategoryTheory.StratifiedCategory.StandardSanity

variable {ι : Type*} {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (S : StratifiedCategory ι D)
  {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : ι → W)

/-- Orthogonality: `Hom(j_{v!}, j_{w*}) = 0` for `v ≠ w` (strata are disjoint).
Catalogue: rt-def-standard-costandard-objects. -/
theorem subsingleton_standard_hom_costandard (L L' : ∀ i, S.Stratum i) {v w : ι} (h : v ≠ w) :
    Subsingleton (S.standard cs e L v ⟶ S.costandard cs e L' w) := by
  have hz := S.isZero_upperStar_lowerShriek h ((L v)⟦(cs.length (e v) : ℤ)⟧)
  exact ⟨fun f g => ((S.adjStar w).homEquiv _ _).symm.injective (hz.eq_of_src _ _)⟩

/-- `j_w^! j_{w!} = L_w[ℓ(w)]`: the standard object restricts to its stratum as `L_w[ℓ(w)]`.
Catalogue: rt-def-standard-costandard-objects. -/
theorem upperShriek_standard (L : ∀ i, S.Stratum i) (w : ι) :
    Nonempty ((S.upperShriek w).obj (S.standard cs e L w) ≅ (L w)⟦(cs.length (e w) : ℤ)⟧) := by
  have := S.isIso_unit w
  exact ⟨(asIso ((S.adjShriek w).unit.app ((L w)⟦(cs.length (e w) : ℤ)⟧))).symm⟩

/-- `j_w^* j_{w*} = L_w[ℓ(w)]`: the costandard object restricts to its stratum as `L_w[ℓ(w)]`.
Catalogue: rt-def-standard-costandard-objects. -/
theorem upperStar_costandard (L : ∀ i, S.Stratum i) (w : ι) :
    Nonempty ((S.upperStar w).obj (S.costandard cs e L w) ≅ (L w)⟦(cs.length (e w) : ℤ)⟧) := by
  have := S.isIso_counit w
  exact ⟨(asIso (S.adjStar w).counit).app ((L w)⟦(cs.length (e w) : ℤ)⟧)⟩

/-- `Hom(j_{w!}, j_{w*}) = End(L_w[ℓ(w)])` (`= k` for `L_w = ℚ_ℓ`): the `v = w`, `n = 0` case, by
`j^* ⊣ j_*` and the locally closed law `j_w^* j_{w!} ≅ 𝟭`.
Catalogue: rt-def-standard-costandard-objects. -/
theorem nonempty_hom_standard_costandard_equiv (L : ∀ i, S.Stratum i) (w : ι) :
    Nonempty ((S.standard cs e L w ⟶ S.costandard cs e L w) ≃
      ((L w)⟦(cs.length (e w) : ℤ)⟧ ⟶ (L w)⟦(cs.length (e w) : ℤ)⟧)) :=
  ⟨((S.adjStar w).homEquiv _ _).symm.trans
    (((S.lowerShriekCompUpperStarIso w).app ((L w)⟦(cs.length (e w) : ℤ)⟧)).homCongr
      (Iso.refl _))⟩

include S in
/-- Degenerate case: with no strata every object of `D` is zero (the strata cover `X`).
Catalogue: rt-def-standard-costandard-objects. -/
theorem isZero_of_isEmpty [IsEmpty ι] (K : D) : IsZero K :=
  S.isZero_of_upperStar K fun i => isEmptyElim i

/-- Orthogonality of `j^IW_{v!}` and `j^IW_{w*}` for distinct `v, w ∈ ᶠW`.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
theorem subsingleton_iwahoriWhittakerStandard_hom (J : Set B)
    (hJ : Finite (cs.parabolicSubgroup J)) (S : StratifiedCategory (cs.minRightCosetReps J) D)
    (L L' : ∀ w, S.Stratum w) {v w : cs.minRightCosetReps J} (h : v ≠ w) :
    Subsingleton (iwahoriWhittakerStandard cs J hJ S L v ⟶
      iwahoriWhittakerCostandard cs J hJ S L' w) :=
  subsingleton_standard_hom_costandard S cs _ L L' h

/-- The Iwahori–Whittaker orbit of `w ∈ ᶠW` is the `I`-orbit of `w₀ w`. Its dimension `ℓ(w₀ w)` is
`ℓ(w) + ℓ(w₀)`, the number `whittakerOrbitDim`.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
theorem length_parabolicLongestElement_mul (J : Set B) (hJ : Finite (cs.parabolicSubgroup J))
    (w : cs.minRightCosetReps J) :
    cs.length (cs.parabolicLongestElement J hJ * w) = cs.whittakerOrbitDim J w := by
  have h0 := ComplementaryLemmas.Coxeter.parabolicLongestElement_mem cs hJ
  have h : sSup (cs.length '' (cs.parabolicSubgroup J : Set W)) =
      cs.length (cs.parabolicLongestElement J hJ) :=
    IsGreatest.csSup_eq ⟨⟨_, h0, rfl⟩, by
      rintro _ ⟨x, hx, rfl⟩
      exact ComplementaryLemmas.Coxeter.length_le_parabolicLongestElement cs hJ hx⟩
  rw [ComplementaryLemmas.Antispherical.length_mul h0 w.2, CoxeterSystem.whittakerOrbitDim, h, add_comm]

/-- `j_w^! j^IW_{w!} = χ^*L_ψ[d]` with `d = ℓ(w) + ℓ(w₀)` the dimension of the orbit of `w ∈ ᶠW`.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
theorem upperShriek_iwahoriWhittakerStandard (J : Set B) (hJ : Finite (cs.parabolicSubgroup J))
    (S : StratifiedCategory (cs.minRightCosetReps J) D) (L : ∀ w, S.Stratum w)
    (w : cs.minRightCosetReps J) :
    Nonempty ((S.upperShriek w).obj (iwahoriWhittakerStandard cs J hJ S L w) ≅
      (L w)⟦(cs.whittakerOrbitDim J w : ℤ)⟧) := by
  rw [← length_parabolicLongestElement_mul cs J hJ w]
  exact upperShriek_standard S cs _ L w

/-- `j_w^* j^IW_{w*} = χ^*L_ψ[d]` with `d = ℓ(w) + ℓ(w₀)` the dimension of the orbit of `w ∈ ᶠW`.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
theorem upperStar_iwahoriWhittakerCostandard (J : Set B) (hJ : Finite (cs.parabolicSubgroup J))
    (S : StratifiedCategory (cs.minRightCosetReps J) D) (L : ∀ w, S.Stratum w)
    (w : cs.minRightCosetReps J) :
    Nonempty ((S.upperStar w).obj (iwahoriWhittakerCostandard cs J hJ S L w) ≅
      (L w)⟦(cs.whittakerOrbitDim J w : ℤ)⟧) := by
  rw [← length_parabolicLongestElement_mul cs J hJ w]
  exact upperStar_costandard S cs _ L w

/-- The case `w = 1` (the identity coset): the orbit is the open `I`-orbit of the finite flag
variety `G_O / I`, of dimension `ℓ(w₀)`.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
theorem iwahoriWhittaker_of_eq_one (J : Set B) (hJ : Finite (cs.parabolicSubgroup J))
    (S : StratifiedCategory (cs.minRightCosetReps J) D) (L : ∀ w, S.Stratum w)
    (w : cs.minRightCosetReps J) (h : (w : W) = 1) :
    iwahoriWhittakerStandard cs J hJ S L w = (S.lowerShriek w).obj
        ((L w)⟦(cs.length (cs.parabolicLongestElement J hJ) : ℤ)⟧) ∧
      iwahoriWhittakerCostandard cs J hJ S L w = (S.lowerStar w).obj
        ((L w)⟦(cs.length (cs.parabolicLongestElement J hJ) : ℤ)⟧) := by
  simp only [iwahoriWhittakerStandard, iwahoriWhittakerCostandard, standard, costandard, h, mul_one,
    and_self]

/-- Degenerate case `J = ∅`: `w₀ = 1`, and these are the standard and costandard objects of the
`I`-orbits themselves.
Catalogue: rt-def-iwahori-whittaker-standard-objects-pro-completions. -/
theorem iwahoriWhittaker_empty (hJ : Finite (cs.parabolicSubgroup ∅))
    (S : StratifiedCategory (cs.minRightCosetReps ∅) D) (L : ∀ w, S.Stratum w)
    (w : cs.minRightCosetReps ∅) :
    iwahoriWhittakerStandard cs ∅ hJ S L w = S.standard cs Subtype.val L w ∧
      iwahoriWhittakerCostandard cs ∅ hJ S L w = S.costandard cs Subtype.val L w := by
  have h := ComplementaryLemmas.Coxeter.parabolicLongestElement_mem cs hJ
  rw [CoxeterSystem.parabolicSubgroup, Set.image_empty, Subgroup.closure_empty,
    Subgroup.mem_bot] at h
  simp only [iwahoriWhittakerStandard, iwahoriWhittakerCostandard, standard, costandard, h, one_mul,
    and_self]

variable {k G : Type w} [CommRing k] [CommGroup G] (pr : ∀ i, Rep k G ⥤ S.Stratum i)

/-- Orthogonality: `Hom(Δ_v, ∇_w) = 0` for `v ≠ w`.
Catalogue: rt-def-free-monodromic-standard-objects-w-w. -/
theorem subsingleton_freeMonodromicStandard_hom {v w : ι} (h : v ≠ w) :
    Subsingleton
      (S.freeMonodromicStandard cs e pr v ⟶ S.freeMonodromicCostandard cs e pr w) := by
  have hz := S.isZero_upperStar_lowerShriek h
    (((pr v).obj (Rep.of (Representation.freeProunipotent k G)))⟦
      (cs.length (e v) + Module.finrank ℤ (Additive G) : ℤ)⟧)
  exact ⟨fun f g => ((S.adjStar w).homEquiv _ _).symm.injective (hz.eq_of_src _ _)⟩

/-- `j_w^! Δ_w = pr_w^* E[ℓ(w) + rank G]`: the shift is `dim F̃ℓ_w = ℓ(w) + dim T`, not `ℓ(w)`.
Catalogue: rt-def-free-monodromic-standard-objects-w-w. -/
theorem upperShriek_freeMonodromicStandard (w : ι) :
    Nonempty ((S.upperShriek w).obj (S.freeMonodromicStandard cs e pr w) ≅
      ((pr w).obj (Rep.of (Representation.freeProunipotent k G)))⟦
        (cs.length (e w) + Module.finrank ℤ (Additive G) : ℤ)⟧) := by
  have := S.isIso_unit w
  exact ⟨(asIso ((S.adjShriek w).unit.app
    (((pr w).obj (Rep.of (Representation.freeProunipotent k G)))⟦
      (cs.length (e w) + Module.finrank ℤ (Additive G) : ℤ)⟧))).symm⟩

/-- `j_w^* ∇_w = pr_w^* E[ℓ(w) + rank G]`.
Catalogue: rt-def-free-monodromic-standard-objects-w-w. -/
theorem upperStar_freeMonodromicCostandard (w : ι) :
    Nonempty ((S.upperStar w).obj (S.freeMonodromicCostandard cs e pr w) ≅
      ((pr w).obj (Rep.of (Representation.freeProunipotent k G)))⟦
        (cs.length (e w) + Module.finrank ℤ (Additive G) : ℤ)⟧) := by
  have := S.isIso_counit w
  exact ⟨(asIso (S.adjStar w).counit).app
    (((pr w).obj (Rep.of (Representation.freeProunipotent k G)))⟦
      (cs.length (e w) + Module.finrank ℤ (Additive G) : ℤ)⟧)⟩

/-- `Hom(Δ_w, ∇_w) = End(pr_w^* E[ℓ(w) + rank G])` (the completed group algebra of `π₁(T)` for
the source's `pr_w`), by `j_! ⊣ j^!` and the locally closed law `j_w^! j_{w*} ≅ 𝟭`.
Catalogue: rt-def-free-monodromic-standard-objects-w-w. -/
theorem nonempty_hom_freeMonodromicStandard_costandard_equiv (w : ι) :
    Nonempty ((S.freeMonodromicStandard cs e pr w ⟶ S.freeMonodromicCostandard cs e pr w) ≃
      (((pr w).obj (Rep.of (Representation.freeProunipotent k G)))⟦
          (cs.length (e w) + Module.finrank ℤ (Additive G) : ℤ)⟧ ⟶
        ((pr w).obj (Rep.of (Representation.freeProunipotent k G)))⟦
          (cs.length (e w) + Module.finrank ℤ (Additive G) : ℤ)⟧)) :=
  ⟨((S.adjShriek w).homEquiv _ _).trans ((Iso.refl _).homCongr
    ((S.lowerStarCompUpperShriekIso w).app _))⟩

/-- Degenerate case `G` trivial (rank `0`, `T` a point): `Δ_w`, `∇_w` are the ordinary standard and
costandard objects of `pr_w^* E`, shifted by `ℓ(w)` only.
Catalogue: rt-def-free-monodromic-standard-objects-w-w. -/
theorem freeMonodromic_of_subsingleton [Subsingleton G] (w : ι) :
    S.freeMonodromicStandard cs e pr w =
        S.standard cs e (fun i => (pr i).obj (Rep.of (Representation.freeProunipotent k G))) w ∧
      S.freeMonodromicCostandard cs e pr w =
        S.costandard cs e
          (fun i => (pr i).obj (Rep.of (Representation.freeProunipotent k G))) w := by
  simp only [freeMonodromicStandard, freeMonodromicCostandard, standard, costandard,
    Module.finrank_zero_of_subsingleton, Nat.cast_zero, add_zero, and_self]

end CategoryTheory.StratifiedCategory.StandardSanity

namespace ComplementaryLemmas.StandardObjects

attribute [local instance] StratifiedCategory.commShift_lowerShriek
  StratifiedCategory.commShift_lowerStar

variable {ι : Type*} {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (S : StratifiedCategory ι D)
  {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : ι → W)

/-- The standard object is the extension by zero of `L_w`, shifted by `ℓ(w)` in the category of
sheaves on the whole space: `j_{w!}(L_w[ℓ(w)]) = (j_{w!} L_w)[ℓ(w)]`. -/
theorem nonempty_standard_iso_shift (L : ∀ i, S.Stratum i) (w : ι) :
    Nonempty (S.standard cs e L w ≅ ((S.lowerShriek w).obj (L w))⟦(cs.length (e w) : ℤ)⟧) :=
  ⟨((S.lowerShriek w).commShiftIso (cs.length (e w) : ℤ)).app (L w)⟩

/-- The costandard object is the direct image of `L_w`, shifted by `ℓ(w)` in the category of sheaves
on the whole space: `j_{w*}(L_w[ℓ(w)]) = (j_{w*} L_w)[ℓ(w)]`. -/
theorem nonempty_costandard_iso_shift (L : ∀ i, S.Stratum i) (w : ι) :
    Nonempty (S.costandard cs e L w ≅ ((S.lowerStar w).obj (L w))⟦(cs.length (e w) : ℤ)⟧) :=
  ⟨((S.lowerStar w).commShiftIso (cs.length (e w) : ℤ)).app (L w)⟩

/-- `Ext^n(j_{v!}, j_{w*}) = 0` in every degree `n` for different strata `v` and `w`. -/
theorem subsingleton_standard_hom_costandard_shift (L L' : ∀ i, S.Stratum i) {v w : ι} (h : v ≠ w)
    (n : ℤ) : Subsingleton (S.standard cs e L v ⟶ (S.costandard cs e L' w)⟦n⟧) := by
  have hz := S.isZero_upperStar_lowerShriek h ((L v)⟦(cs.length (e v) : ℤ)⟧)
  let i := ((S.lowerStar w).commShiftIso n).app ((L' w)⟦(cs.length (e w) : ℤ)⟧)
  exact ⟨fun f g ↦ (cancel_mono i.inv).1 (((S.adjStar w).homEquiv _ _).symm.injective
    (hz.eq_of_src _ _))⟩

/-- `Ext^n(j_{w!}, j_{w*}) = Ext^n(L_w, L_w)` on the stratum: the two shifts by `ℓ(w)` cancel. For
the constant sheaf on an orbit this is its cohomology in degree `n`. -/
theorem nonempty_hom_standard_costandard_shift_equiv (L : ∀ i, S.Stratum i) (w : ι) (n : ℤ) :
    Nonempty ((S.standard cs e L w ⟶ (S.costandard cs e L w)⟦n⟧) ≃ (L w ⟶ (L w)⟦n⟧)) := by
  let m : ℤ := cs.length (e w)
  let a : (S.standard cs e L w ⟶ (S.costandard cs e L w)⟦n⟧) ≃
      (S.standard cs e L w ⟶ (S.lowerStar w).obj ((L w)⟦m⟧⟦n⟧)) :=
    (Iso.refl _).homCongr (((S.lowerStar w).commShiftIso n).app ((L w)⟦m⟧)).symm
  let b : (S.standard cs e L w ⟶ (S.lowerStar w).obj ((L w)⟦m⟧⟦n⟧)) ≃
      ((L w)⟦m⟧ ⟶ (L w)⟦m⟧⟦n⟧) :=
    ((S.adjStar w).homEquiv _ _).symm.trans
      (((S.lowerShriekCompUpperStarIso w).app ((L w)⟦m⟧)).homCongr (Iso.refl _))
  let c : ((L w)⟦m⟧ ⟶ (L w)⟦m⟧⟦n⟧) ≃ ((L w)⟦m⟧ ⟶ (L w)⟦n⟧⟦m⟧) :=
    (Iso.refl _).homCongr (shiftComm (L w) m n)
  let d : (L w ⟶ (L w)⟦n⟧) ≃ ((L w)⟦m⟧ ⟶ (L w)⟦n⟧⟦m⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor (S.Stratum w) m)).homEquiv
  exact ⟨(a.trans b).trans (c.trans d.symm)⟩

end ComplementaryLemmas.StandardObjects

namespace ComplementaryLemmas.TwoStrata

open Triangulated

/-- The categories of sheaves on the two strata: `true` is the open one, `false` the closed one. -/
abbrev Stratum (DF DU : Type u) : Bool → Type u
  | true => DU
  | false => DF

variable {DF DU : Type u} [Category.{v} DF] [Category.{v} DU]

instance : ∀ b, Category.{v} (Stratum DF DU b)
  | true => inferInstanceAs (Category.{v} DU)
  | false => inferInstanceAs (Category.{v} DF)

instance [Preadditive DF] [Preadditive DU] : ∀ b, Preadditive (Stratum DF DU b)
  | true => inferInstanceAs (Preadditive DU)
  | false => inferInstanceAs (Preadditive DF)

instance [HasZeroObject DF] [HasZeroObject DU] : ∀ b, HasZeroObject (Stratum DF DU b)
  | true => inferInstanceAs (HasZeroObject DU)
  | false => inferInstanceAs (HasZeroObject DF)

instance [HasShift DF ℤ] [HasShift DU ℤ] : ∀ b, HasShift (Stratum DF DU b) ℤ
  | true => inferInstanceAs (HasShift DU ℤ)
  | false => inferInstanceAs (HasShift DF ℤ)

variable [Preadditive DF] [Preadditive DU] [HasShift DF ℤ] [HasShift DU ℤ]

instance [∀ n : ℤ, (shiftFunctor DF n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive] :
    ∀ b (n : ℤ), (shiftFunctor (Stratum DF DU b) n).Additive
  | true, n => inferInstanceAs (shiftFunctor DU n).Additive
  | false, n => inferInstanceAs (shiftFunctor DF n).Additive

variable [HasZeroObject DF] [HasZeroObject DU] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DF] [Pretriangulated DU]

instance : ∀ b, Pretriangulated (Stratum DF DU b)
  | true => inferInstanceAs (Pretriangulated DU)
  | false => inferInstanceAs (Pretriangulated DF)

instance [IsTriangulated DF] [IsTriangulated DU] : ∀ b, IsTriangulated (Stratum DF DU b)
  | true => inferInstanceAs (IsTriangulated DU)
  | false => inferInstanceAs (IsTriangulated DF)

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (R : Recollement DF D DU)

/-- `j_!` of the open stratum and `i_* = i_!` of the closed one. -/
abbrev lowerShriek : ∀ b, Stratum DF DU b ⥤ D
  | true => R.jLowerShriek
  | false => R.iLowerStar

/-- `j^! = j^*` of the open stratum and `i^!` of the closed one. -/
abbrev upperShriek : ∀ b, D ⥤ Stratum DF DU b
  | true => R.jUpperStar
  | false => R.iUpperShriek

/-- `j^*` of the open stratum and `i^*` of the closed one. -/
abbrev upperStar : ∀ b, D ⥤ Stratum DF DU b
  | true => R.jUpperStar
  | false => R.iUpperStar

/-- `j_*` of the open stratum and `i_*` of the closed one. -/
abbrev lowerStar : ∀ b, Stratum DF DU b ⥤ D
  | true => R.jLowerStar
  | false => R.iLowerStar

/-- `j_{b!} ⊣ j_b^!`. -/
def adjShriek : ∀ b, lowerShriek R b ⊣ upperShriek R b
  | true => R.adjJShriek
  | false => R.adjIShriek

/-- `j_b^* ⊣ j_{b*}`. -/
def adjStar : ∀ b, upperStar R b ⊣ lowerStar R b
  | true => R.adjJ
  | false => R.adjI

instance : ∀ b, (lowerShriek R b).CommShift ℤ
  | true => R.commShift_jLowerShriek
  | false => R.commShift_iLowerStar

instance : ∀ b, (upperStar R b).CommShift ℤ
  | true => R.commShift_jUpperStar
  | false => R.commShift_iUpperStar

instance : ∀ b, (lowerShriek R b).IsTriangulated
  | true => R.isTriangulated_jLowerShriek
  | false => R.isTriangulated_iLowerStar

instance : ∀ b, (upperStar R b).IsTriangulated
  | true => R.isTriangulated_jUpperStar
  | false => R.isTriangulated_iUpperStar

/-- The extension by zero `j_!` of the open stratum restricts to zero on the closed one. -/
theorem isZero_iUpperStar_jLowerShriek (A : DU) :
    IsZero (R.iUpperStar.obj (R.jLowerShriek.obj A)) := by
  refine (IsZero.iff_id_eq_zero _).2 ((R.adjI.homEquiv _ _).injective
    ((R.adjJShriek.homEquiv _ _).injective ((R.isZero_jUpperStar_iLowerStar _).eq_of_tgt _ _)))

/-- The direct image `j_*` of the open stratum has no sections supported on the closed one. -/
theorem isZero_iUpperShriek_jLowerStar (A : DU) :
    IsZero (R.iUpperShriek.obj (R.jLowerStar.obj A)) := by
  refine (IsZero.iff_id_eq_zero _).2 ((R.adjIShriek.homEquiv _ _).symm.injective
    ((R.adjJ.homEquiv _ _).symm.injective ((R.isZero_jUpperStar_iLowerStar _).eq_of_src _ _)))

/-- An object whose restrictions to both strata vanish is zero. -/
theorem isZero_of_isZero {K : D} (hU : IsZero (R.jUpperStar.obj K))
    (hF : IsZero (R.iUpperStar.obj K)) : IsZero K := by
  obtain ⟨d, hd⟩ := R.exists_triangleJ K
  exact Pretriangulated.Triangle.isZero₂_of_isZero₁₃ _ hd (R.jLowerShriek.map_isZero hU)
    (R.iLowerStar.map_isZero hF)

variable [IsTriangulated D] [IsTriangulated DF] [IsTriangulated DU]

/-- A recollement of `D` by the sheaves on an open subspace and on its closed complement makes `D` a
stratified triangulated category with two strata: `true` is the open one, `false` the closed one. -/
def stratifiedCategory : StratifiedCategory Bool D where
  Stratum := Stratum DF DU
  lowerShriek := lowerShriek R
  upperShriek := upperShriek R
  upperStar := upperStar R
  lowerStar := lowerStar R
  commShift_upperShriek b := (adjShriek R b).rightAdjointCommShift ℤ
  commShift_lowerStar b := (adjStar R b).rightAdjointCommShift ℤ
  adjShriek := adjShriek R
  adjStar := adjStar R
  isTriangulated_adjShriek b := by
    let := (adjShriek R b).rightAdjointCommShift ℤ
    have := (adjShriek R b).commShift_of_leftAdjoint ℤ
    exact .mk inferInstance inferInstance (adjShriek R b).isTriangulated_rightAdjoint
  isTriangulated_adjStar b := by
    let := (adjStar R b).rightAdjointCommShift ℤ
    have := (adjStar R b).commShift_of_leftAdjoint ℤ
    exact .mk inferInstance inferInstance (adjStar R b).isTriangulated_rightAdjoint
  isIso_unit
    | true => R.isIso_adjJShriek_unit
    | false => R.isIso_adjIShriek_unit
  isIso_counit
    | true => R.isIso_adjJ_counit
    | false => R.isIso_adjI_counit
  lowerShriekCompUpperStarIso
    | true => (asIso R.adjJShriek.unit).symm
    | false => asIso R.adjI.counit
  lowerStarCompUpperShriekIso
    | true => asIso R.adjJ.counit
    | false => (asIso R.adjIShriek.unit).symm
  isZero_upperStar_lowerShriek {b b'} h A := match b, b', h with
    | true, false, _ => isZero_iUpperStar_jLowerShriek R A
    | false, true, _ => R.isZero_jUpperStar_iLowerStar A
  isZero_upperShriek_lowerStar {b b'} h A := match b, b', h with
    | true, false, _ => isZero_iUpperShriek_jLowerStar R A
    | false, true, _ => R.isZero_jUpperStar_iLowerStar A
  isZero_of_upperStar _ h := isZero_of_isZero R (h true) (h false)

section Converse

open ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] StratifiedCategory.preadditive StratifiedCategory.hasZeroObject
  StratifiedCategory.additive_shiftFunctor StratifiedCategory.pretriangulated
  StratifiedCategory.commShift_lowerShriek StratifiedCategory.commShift_upperShriek
  StratifiedCategory.commShift_upperStar StratifiedCategory.commShift_lowerStar
  StratifiedCategory.isTriangulated_adjShriek StratifiedCategory.isTriangulated_adjStar

variable (S : StratifiedCategory Bool D) (e : S.lowerShriek false ≅ S.lowerStar false)

include e in
/-- Two strata, the closed one `false` and the other `true`, cut the category into two pieces. -/
theorem isRecollement : IsRecollement (S.adjStar false) (S.adjStar true) := by
  have := S.isIso_counit false
  have := S.isIso_counit true
  exact {
    full := (S.adjStar false).fullyFaithfulROfIsIsoCounit.full
    faithful := (S.adjStar false).fullyFaithfulROfIsIsoCounit.faithful
    full' := (S.adjStar true).fullyFaithfulROfIsIsoCounit.full
    faithful' := (S.adjStar true).fullyFaithfulROfIsIsoCounit.faithful
    isZero_obj M := (S.isZero_upperStar_lowerShriek (by decide) M).of_iso
      ((S.upperStar true).mapIso (e.app M).symm)
    isZero_of_isZero h h' := S.isZero_of_upperStar _ (Bool.forall_bool.2 ⟨h, h'⟩) }

/-- A stratified triangulated category with a closed stratum `false` (`i_! ≅ i_*`) and an open
stratum `true` (`j^! ≅ j^*`) is a recollement. -/
def recollement (e' : S.upperShriek true ≅ S.upperStar true) :
    Recollement (S.Stratum false) D (S.Stratum true) :=
  have h := isRecollement S e
  have := h.full
  have := h.faithful
  have := h.full'
  have := h.faithful'
  let adjIShriek := (S.adjShriek false).ofNatIsoLeft e
  let adjJShriek := (S.adjShriek true).ofNatIsoRight e'
  let t : Adjunction.Triple (S.lowerShriek true) (S.upperStar true) (S.lowerStar true) :=
    ⟨adjJShriek, S.adjStar true⟩
  have := (t.fullyFaithfulEquiv.symm (.ofFullyFaithful (S.lowerStar true))).full
  have := (t.fullyFaithfulEquiv.symm (.ofFullyFaithful (S.lowerStar true))).faithful
  have := (S.isTriangulated_adjStar false).leftAdjoint_isTriangulated
  have := (S.isTriangulated_adjStar true).leftAdjoint_isTriangulated
  { iUpperStar := S.upperStar false
    iLowerStar := S.lowerStar false
    iUpperShriek := S.upperShriek false
    jLowerShriek := S.lowerShriek true
    jUpperStar := S.upperStar true
    jLowerStar := S.lowerStar true
    isTriangulated_iUpperStar := (S.isTriangulated_adjStar false).leftAdjoint_isTriangulated
    isTriangulated_iLowerStar := (S.isTriangulated_adjStar false).rightAdjoint_isTriangulated
    isTriangulated_iUpperShriek := (S.isTriangulated_adjShriek false).rightAdjoint_isTriangulated
    isTriangulated_jLowerShriek := (S.isTriangulated_adjShriek true).leftAdjoint_isTriangulated
    isTriangulated_jUpperStar := (S.isTriangulated_adjStar true).leftAdjoint_isTriangulated
    isTriangulated_jLowerStar := (S.isTriangulated_adjStar true).rightAdjoint_isTriangulated
    adjI := S.adjStar false
    adjIShriek := adjIShriek
    adjJShriek := adjJShriek
    adjJ := S.adjStar true
    isZero_jUpperStar_iLowerStar := h.isZero_obj
    exists_triangleJ := h.exists_triangle_counit adjJShriek
    exists_triangleI := h.exists_triangle_unit adjIShriek
    isIso_adjI_counit := S.isIso_counit false
    isIso_adjJ_counit := S.isIso_counit true }

end Converse

section Cells

open AlgebraicGeometry ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] {P : Scheme.{u}} {f : P ⟶ Spec (.of k)}
  (L : ProjectiveLine f)

/-- The flag variety of `SL₂`, a projective line over a field, with its two Bruhat cells: the affine
line (`true`) and the point at infinity (`false`), and the complexes of `ℓ`-adic sheaves on them. -/
def bruhatCells : StratifiedCategory Bool (AdicComplex ℓ P) :=
  stratifiedCategory (projectiveLineRecollement ℓ L)

/-- The constant sheaf on each Bruhat cell. -/
def constant : ∀ b, (bruhatCells ℓ L).Stratum b
  | true => AdicComplex.constant ℓ 𝔸(PUnit.{u + 1}; Spec (.of k))
  | false => AdicComplex.constant ℓ (Spec (.of k))

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (e : Bool → W)

/-- On the flag variety of `SL₂` the standard and the costandard object of the big cell differ. -/
theorem isEmpty_standard_iso_costandard :
    IsEmpty ((bruhatCells ℓ L).standard cs e (constant ℓ L) true ≅
      (bruhatCells ℓ L).costandard cs e (constant ℓ L) true) :=
  isEmpty_iso_projectiveLine ℓ L (cs.length (e true))

/-- On the flag variety of `SL₂` the standard and the costandard object of the closed cell agree. -/
theorem nonempty_standard_iso_costandard :
    Nonempty ((bruhatCells ℓ L).standard cs e (constant ℓ L) false ≅
      (bruhatCells ℓ L).costandard cs e (constant ℓ L) false) :=
  ⟨Iso.refl _⟩

end Cells

end ComplementaryLemmas.TwoStrata

namespace CoxeterSystem.StandardSanity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `W_{i} ⊆ {1, s_i}`. -/
theorem mem_parabolicSubgroup_singleton_aux (i : B) {u : W}
    (hu : u ∈ cs.parabolicSubgroup {i}) : u = 1 ∨ u = cs.simple i := by
  rw [CoxeterSystem.parabolicSubgroup, Set.image_singleton, Subgroup.mem_closure_singleton] at hu
  obtain ⟨n, rfl⟩ := hu
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · left
    rw [zpow_mul, zpow_two, cs.simple_mul_simple_self, one_zpow]
  · right
    rw [zpow_add_one, zpow_mul, zpow_two, cs.simple_mul_simple_self, one_zpow, one_mul]

/-- Test (rank one, `W_f = {1, s}`): `Ξ = T_s`, not `T_1`.
Catalogue: rt-not-objects-attached-longest-weyl-group-element. -/
theorem longestTilting_singleton (i : B) (hJ : Finite (cs.parabolicSubgroup {i})) {C : Type*}
    (T : W → C) : cs.longestTilting {i} hJ T = T (cs.simple i) := by
  obtain ⟨hmem, hmax⟩ : cs.parabolicLongestElement {i} hJ ∈ cs.parabolicSubgroup {i} ∧
      ∀ v ∈ cs.parabolicSubgroup {i}, cs.length v ≤ cs.length (cs.parabolicLongestElement {i} hJ) :=
    (Set.exists_max_image (cs.parabolicSubgroup {i} : Set W) cs.length
      (Set.toFinite (cs.parabolicSubgroup {i} : Set W))
      ⟨1, (cs.parabolicSubgroup {i}).one_mem⟩).choose_spec
  have hs : cs.simple i ∈ cs.parabolicSubgroup {i} :=
    Subgroup.subset_closure (Set.mem_image_of_mem _ (Set.mem_singleton i))
  rcases mem_parabolicSubgroup_singleton_aux cs i hmem with h | h
  · have := hmax _ hs
    rw [h, cs.length_one, cs.length_simple] at this
    omega
  · unfold CoxeterSystem.longestTilting
    rw [h]

/-- Degenerate case: for `J = ∅` (trivial finite Weyl group) `Ξ = T_1`.
Catalogue: rt-not-objects-attached-longest-weyl-group-element. -/
theorem longestTilting_empty (hJ : Finite (cs.parabolicSubgroup ∅)) {C : Type*} (T : W → C) :
    cs.longestTilting ∅ hJ T = T 1 := by
  have hmem : cs.parabolicLongestElement ∅ hJ ∈ cs.parabolicSubgroup ∅ :=
    (Set.exists_max_image (cs.parabolicSubgroup ∅ : Set W) cs.length
      (Set.toFinite (cs.parabolicSubgroup ∅ : Set W))
      ⟨1, (cs.parabolicSubgroup ∅).one_mem⟩).choose_spec.1
  have hbot : cs.parabolicSubgroup ∅ = ⊥ := by
    rw [CoxeterSystem.parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]
  unfold CoxeterSystem.longestTilting
  rw [Subgroup.mem_bot.mp (hbot.le hmem)]

end CoxeterSystem.StandardSanity

namespace CategoryTheory.StandardSanity

/-- A projective cover `Ξ ⟶ δ` of a projective object is an isomorphism (no `δ ⊕ δ ⟶ δ`).
Catalogue: rt-def-categorical-anti-spherical-projector. -/
theorem ProjectiveCover.isIso_π {P : Type*} [Category P] {δ : P} [Projective δ]
    (c : ProjectiveCover δ) : IsIso c.π := by
  obtain ⟨-, hepi, hess⟩ := c.isProjectiveCover
  have hs : Projective.factorThru (𝟙 δ) c.π ≫ c.π = 𝟙 δ := Projective.factorThru_comp _ _
  have : Epi (Projective.factorThru (𝟙 δ) c.π) :=
    hess _ (by rw [hs]; infer_instance)
  have : IsSplitMono (Projective.factorThru (𝟙 δ) c.π) := IsSplitMono.mk' ⟨c.π, hs⟩
  have := isIso_of_epi_of_isSplitMono (Projective.factorThru (𝟙 δ) c.π)
  have : IsIso (Projective.factorThru (𝟙 δ) c.π ≫ c.π) := by rw [hs]; infer_instance
  exact IsIso.of_isIso_comp_left (Projective.factorThru (𝟙 δ) c.π) c.π

/-- Degenerate case: a projective `δ` is its own projective cover (`π = 𝟙`).
Catalogue: rt-def-categorical-anti-spherical-projector. -/
theorem nonempty_projectiveCover_of_projective {P : Type*} [Category P] (δ : P) [Projective δ] :
    Nonempty (ProjectiveCover δ) :=
  ⟨⟨δ, 𝟙 δ, inferInstance, inferInstance, fun _ f h => by rwa [Category.comp_id] at h⟩⟩

/-- Uniqueness: for a perfect pairing (`F ↦ ⟨F, −⟩` fully faithful, i.e. `pairing.flip` full and
faithful) any two costandard objects `∇^μ` of `Δ^μ` are isomorphic.
Catalogue: rt-def-costandard-objects-whittaker-category-canonical-pairing. -/
theorem WhittakerCostandard.nonempty_iso {k : Type*} [Ring k] {W₁ W₂ : Type*}
    [Category.{v} W₁] [Preadditive W₁] [Linear k W₁] [Category W₂]
    {pairing : W₁ ⥤ W₂ ⥤ ModuleCat.{v} k} [pairing.flip.Full] [pairing.flip.Faithful] {Δ : W₁}
    (c c' : WhittakerCostandard k pairing Δ) : Nonempty (c.obj ≅ c'.obj) :=
  ⟨(Functor.FullyFaithful.ofFullyFaithful pairing.flip).preimageIso (c.iso ≪≫ c'.iso.symm)⟩

/-- For `Whit* = Whit!ᵒᵖ` with the pairing `⟨F, N⟩ = Hom(N, F)`, `∇^μ = Δ^μ`.
Catalogue: rt-def-costandard-objects-whittaker-category-canonical-pairing. -/
theorem exists_whittakerCostandard_hom (k : Type*) [Ring k] {C : Type*} [Category.{v} C]
    [Preadditive C] [Linear k C] (Δ : C) :
    ∃ c : WhittakerCostandard k (linearCoyoneda k C).flip Δ, c.obj = op Δ :=
  ⟨⟨op Δ, Iso.refl _⟩, rfl⟩

/-- Degenerate case `Δ^μ = 0`: the pairing against `∇^μ` vanishes, `⟨F, ∇^μ⟩ = 0` for every `F`.
Catalogue: rt-def-costandard-objects-whittaker-category-canonical-pairing. -/
theorem WhittakerCostandard.isZero_pairing_of_isZero {k : Type*} [Ring k] {W₁ W₂ : Type*}
    [Category.{v} W₁] [Preadditive W₁] [Linear k W₁] [Category W₂]
    {pairing : W₁ ⥤ W₂ ⥤ ModuleCat.{v} k} {Δ : W₁} (c : WhittakerCostandard k pairing Δ)
    (hΔ : IsZero Δ) (F : W₁) : IsZero ((pairing.obj F).obj c.obj) :=
  have : Subsingleton (Δ ⟶ F) := ⟨hΔ.eq_of_src⟩
  (ModuleCat.isZero_of_subsingleton (ModuleCat.of k (Δ ⟶ F))).of_iso (c.iso.app F)

end CategoryTheory.StandardSanity

namespace LieSubalgebra.StandardSanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `𝔤𝔩₂(ℚ)`. -/
abbrev gl2 := Matrix (Fin 2) (Fin 2) ℚ

/-- The trace form `(x, y) ↦ tr(xy)` on `𝔤𝔩₂(ℚ)`. -/
def traceForm : LinearMap.BilinForm ℚ gl2 :=
  LinearMap.mk₂ ℚ (fun x y => Matrix.trace (x * y))
    (fun a b c => by simp only [add_mul, Matrix.trace_add])
    (fun r a b => by simp only [Algebra.smul_mul_assoc, Matrix.trace_smul, smul_eq_mul])
    (fun a b c => by simp only [mul_add, Matrix.trace_add])
    (fun r a b => by simp only [Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul])

/-- The trace form evaluates as `traceForm x y = tr(xy)`. -/
theorem traceForm_apply (x y : gl2) : traceForm x y = Matrix.trace (x * y) := rfl

/-- The trace form is invariant: `tr(⁅x, y⁆ z) = -tr(y ⁅x, z⁆)`. -/
theorem traceForm_lieInvariant : traceForm.lieInvariant gl2 := fun x y z => by
  simp only [traceForm_apply, LieRing.of_associative_ring_bracket, sub_mul, mul_sub,
    Matrix.trace_sub, mul_assoc]
  rw [Matrix.trace_mul_comm x (y * z), mul_assoc]
  ring

/-- The trace form is nondegenerate: `tr(xy) = 0` for all `y` (or all `x`) forces `x = 0`
(resp. `y = 0`), tested on the elementary matrices. -/
theorem traceForm_nondegenerate : traceForm.Nondegenerate := by
  have key : ∀ x : gl2, (∀ y : gl2, Matrix.trace (x * y) = 0) → x = 0 := by
    intro x h
    have h00 := h !![1, 0; 0, 0]
    have h01 := h !![0, 1; 0, 0]
    have h10 := h !![0, 0; 1, 0]
    have h11 := h !![0, 0; 0, 1]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  refine ⟨fun x h => key x fun y => h y, fun y h => key y fun x => ?_⟩
  rw [← Matrix.trace_mul_comm]
  exact h x

/-- The Borel subalgebra `𝔟` of upper-triangular matrices. -/
def borel : LieSubalgebra ℚ gl2 where
  carrier := {x | x 1 0 = 0}
  add_mem' := by
    intro a b ha hb
    simp_all only [Fin.isValue, Set.mem_ofPred_eq, Matrix.add_apply, add_zero]
  zero_mem' := by simp only [Fin.isValue, Set.mem_ofPred_eq, Matrix.zero_apply]
  smul_mem' := by
    intro c x hx
    simp_all only [Fin.isValue, Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul, mul_zero]
  lie_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simp only [Fin.isValue, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hx,
      zero_mul, hy, mul_zero, add_zero, sub_self]

/-- `e₁₁`. -/ def e11 : gl2 := !![1, 0; 0, 0]
/-- `e₁₂`. -/ def e12 : gl2 := !![0, 1; 0, 0]
/-- `e₂₁`. -/ def e21 : gl2 := !![0, 0; 1, 0]

/-- `rad 𝔤 = 0`, so `(𝔤, 1) ∉ Ñ_G` (`tr(1·1) = 2 ≠ 0`).
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem top_one_not_mem_partialSpringer :
    ((⊤ : LieSubalgebra ℚ gl2), (1 : gl2)) ∉
      partialSpringer traceForm traceForm_lieInvariant traceForm_nondegenerate {⊤} := by
  intro h
  have h2 : ∀ n ∈ (⊤ : LieSubalgebra ℚ gl2).toSubmodule, traceForm n 1 = 0 := h.2.2
  have := h2 1 (LieSubalgebra.mem_top _)
  rw [traceForm_apply] at this
  simp only [mul_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
    OfNat.ofNat_ne_zero] at this

/-- `Ñ'_G` is the centre: `(𝔤, 1) ∈ Ñ'_G`.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem top_one_mem_partialSpringerCentral :
    ((⊤ : LieSubalgebra ℚ gl2), (1 : gl2)) ∈
      partialSpringerCentral traceForm traceForm_lieInvariant traceForm_nondegenerate {⊤} :=
  ⟨rfl, LieSubalgebra.mem_top _, fun y _ => by
    rw [show ⁅(1 : gl2), y⁆ = 0 by simp only [Ring.lie_def, one_mul, mul_one, sub_self]]
    exact zero_mem _⟩

/-- `Ñ'_G` is the centre: `(𝔤, e₁₁) ∉ Ñ'_G` (`⁅e₁₁, e₁₂⁆ = e₁₂ ≠ 0`).
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem top_e11_not_mem_partialSpringerCentral :
    ((⊤ : LieSubalgebra ℚ gl2), e11) ∉
      partialSpringerCentral traceForm traceForm_lieInvariant traceForm_nondegenerate {⊤} := by
  intro h
  have h3 : ∀ n ∈ (⊤ : LieSubalgebra ℚ gl2).toSubmodule, traceForm n ⁅e11, e12⁆ = 0 :=
    (h.2.2 e12 (LieSubalgebra.mem_top _)).2
  have := h3 e21 (LieSubalgebra.mem_top _)
  rw [traceForm_apply] at this
  simp only [e21, e11, e12, Ring.lie_def, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.vecMul_cons, Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul,
    Matrix.empty_vecMul, add_zero, Matrix.empty_mul, Equiv.symm_apply_apply, zero_add,
    Matrix.of_sub_of, Matrix.sub_cons, sub_self, sub_zero, Matrix.zero_empty, Matrix.of_zero,
    Matrix.vecMul_zero, Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one,
    one_ne_zero] at this

/-- The Levi of `𝔟` is a torus, so `(𝔟, e₁₁) ∈ Ñ'_B` although `⁅e₁₁, e₁₂⁆ ≠ 0`.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem borel_e11_mem_partialSpringerCentral :
    (borel, e11) ∈
      partialSpringerCentral traceForm traceForm_lieInvariant traceForm_nondegenerate {borel} := by
  refine ⟨rfl, (show e11 1 0 = 0 by
    simp only [e11, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]), fun y hy => ⟨?_, fun n hn => ?_⟩⟩
  · have hy' : y 1 0 = 0 := hy
    show (⁅e11, y⁆ : gl2) 1 0 = 0
    simp only [e11, Fin.isValue, Ring.lie_def, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hy', mul_zero, add_zero, zero_mul,
      Matrix.mul_apply, mul_one, sub_self]
  · have hy' : y 1 0 = 0 := hy
    have hn' : n 1 0 = 0 := hn
    rw [traceForm_apply]
    simp only [e11, Ring.lie_def, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.trace_fin_two, Fin.isValue, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Matrix.cons_val_zero, one_mul, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hy', mul_zero, add_zero, zero_mul, mul_one, sub_self, sub_zero, hn']

/-- `rad 𝔟 = 𝔫`, so `(𝔟, e₁₁) ∉ Ñ_B` (`tr(e₁₁ e₁₁) = 1`).
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem borel_e11_not_mem_partialSpringer :
    (borel, e11) ∉
      partialSpringer traceForm traceForm_lieInvariant traceForm_nondegenerate {borel} := by
  intro h
  have h2 : ∀ n ∈ borel.toSubmodule, traceForm n e11 = 0 := h.2.2
  have := h2 e11 (show e11 1 0 = 0 by
    simp only [e11, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one])
  rw [traceForm_apply] at this
  simp only [e11, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
    Matrix.head_cons, one_smul, Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero,
    Matrix.empty_mul, Equiv.symm_apply_apply, Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Pi.zero_apply, Matrix.cons_val_fin_one,
    Matrix.cons_val_one, one_ne_zero] at this

/-- `e₁₂ ∈ 𝔫 = rad 𝔟`, so `(𝔟, e₁₂) ∈ Ñ_B`.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem borel_e12_mem_partialSpringer :
    (borel, e12) ∈
      partialSpringer traceForm traceForm_lieInvariant traceForm_nondegenerate {borel} :=
  ⟨rfl, (show e12 1 0 = 0 by
    simp only [e12, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]), fun n hn => by
    have hn' : n 1 0 = 0 := hn
    rw [traceForm_apply]
    simp only [e12, Matrix.trace_fin_two, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.sum_univ_two, mul_zero,
      Matrix.cons_val_one, add_zero, hn', mul_one]⟩

/-- Non-instance: `e₂₁ ∉ 𝔟`, so `(𝔟, e₂₁) ∉ g̃_B`.
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem borel_e21_not_mem_partialGrothendieckSpringer :
    (borel, e21) ∉ partialGrothendieckSpringer {borel} := by
  intro h
  have : e21 1 0 = 0 := h.2
  simp only [e21, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, one_ne_zero] at this

/-- Characterisation: `Ñ_Q ⊆ Ñ'_Q ⊆ g̃_Q` for every nondegenerate invariant form `β`
(`β(n, ⁅x, y⁆) = β(⁅y, n⁆, x) = 0` for `x ∈ q ∩ q^⊥` and `n, y ∈ q`).
Catalogue: rt-con-partial-grothendieck-springer-resolutions-g-q-p-q-attached-p. -/
theorem partialSpringer_subset {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (β : LinearMap.BilinForm K L) (hβ : β.lieInvariant L) (hnd : β.Nondegenerate)
    (Q : Set (LieSubalgebra K L)) :
    partialSpringer β hβ hnd Q ⊆ partialSpringerCentral β hβ hnd Q ∧
      partialSpringerCentral β hβ hnd Q ⊆ partialGrothendieckSpringer Q := by
  refine ⟨fun p ⟨hQ, hx, hperp⟩ => ⟨hQ, hx, fun y hy => ⟨p.1.lie_mem hx hy, fun n hn => ?_⟩⟩,
    fun p ⟨hQ, hx, _⟩ => ⟨hQ, hx⟩⟩
  have h := hβ y n p.2
  rw [hperp _ (p.1.lie_mem hy hn), ← lie_skew, LinearMap.map_neg, neg_neg] at h
  exact h.symm

end LieSubalgebra.StandardSanity
