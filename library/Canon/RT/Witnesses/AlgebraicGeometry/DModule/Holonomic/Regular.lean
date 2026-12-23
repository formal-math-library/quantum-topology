import Canon.AlgebraicGeometry.DModule.Holonomic.Regular
import Canon.AlgebraicGeometry.DModule.Holonomic.Regular.Sanity
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Sheaves.Skyscraper

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Pretriangulated ZeroObject
open DModule.RegularSanity

namespace RT.Witnesses.AlgebraicGeometry.DModule.Holonomic.Regular

open Pretriangulated.Opposite

/-- Membership of `0` in an open set of the line, decided classically. -/
instance (U : Opens complexLine) : Decidable ((0 : complexLine) ∈ U) := Classical.dec _

/-- Sheaves of `ℂ`-vector spaces on the line. -/
abbrev LineSheaves : Type 1 := Sheaf (Opens.grothendieckTopology complexLine) (ModuleCat.{0} ℂ)

/-- The constant sheaf functor `A ↦ A_X` on the line. -/
abbrev constLine : ModuleCat.{0} ℂ ⥤ LineSheaves :=
  constantSheaf (Opens.grothendieckTopology complexLine) (ModuleCat.{0} ℂ)

/-- The skyscraper functor at `0 ∈ ℂ`. -/
abbrev skyLine : ModuleCat.{0} ℂ ⥤ LineSheaves :=
  skyscraperSheafFunctor (C := ModuleCat.{0} ℂ) (0 : complexLine)

/-- The skyscraper functor is left exact (a right adjoint). -/
instance : PreservesFiniteLimits skyLine :=
  inferInstanceAs (PreservesFiniteLimits (skyscraperSheafFunctor (C := ModuleCat.{0} ℂ)
    (0 : complexLine)))

/-- The skyscraper functor is additive (a right adjoint). -/
instance : skyLine.Additive := Functor.additive_of_preserves_binary_products _

/-- The solution functor on multiplicity spaces: `A ↦ A_X ⊕ A_0`, the solutions of
`(O_X ⊕ δ_0) ⊗ A` (`Sol(O_X) = ℂ_X`, `Sol(δ_0) = ℂ_0`). -/
def solLine : ModuleCat.{0} ℂ ⥤ LineSheaves where
  obj A := constLine.obj A ⊞ skyLine.obj A
  map f := biprod.map (constLine.map f) (skyLine.map f)
  map_id A := by apply biprod.hom_ext <;> simp
  map_comp f g := by apply biprod.hom_ext <;> simp

/-- `A ↦ A_X ⊕ A_0` is additive. -/
instance : solLine.Additive where
  map_add {A B f g} := by
    apply biprod.hom_ext
    · refine (?_ : _ = _).trans (Preadditive.add_comp _ _ _ _ _ _).symm
      simp [solLine]
      rfl
    · refine (?_ : _ = _).trans (Preadditive.add_comp _ _ _ _ _ _).symm
      simp [solLine]
      rfl

/-- Every short exact sequence of `ℂ`-vector spaces splits, so every additive functor out
of `ℂ`-vector spaces preserves short exact sequences. -/
theorem solLine_shortExact (S : ShortComplex (ModuleCat.{0} ℂ)) (hS : S.ShortExact) :
    (S.map solLine).ShortExact := by
  have : Projective S.X₃ := ModuleCat.projective_of_free (Module.Free.chooseBasis ℂ S.X₃)
  exact (hS.splittingOfProjective.map solLine).shortExact

/-- `A ↦ A_X ⊕ A_0` is exact. -/
theorem solLine_exact : PreservesFiniteLimits solLine ∧ PreservesFiniteColimits solLine :=
  (solLine.exact_tfae.out 0 3).1 solLine_shortExact

instance : PreservesFiniteLimits solLine := solLine_exact.1
instance : PreservesFiniteColimits solLine := solLine_exact.2
instance : solLine.PreservesHomology := ((solLine.exact_tfae.out 0 2).1 solLine_shortExact)

/-- The derived category of `ℂ`-vector spaces. -/
instance : HasDerivedCategory (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _

/-- The derived category of `LineSheaves`, the sheaves of `ℂ`-modules on the line, via
the standard `HasDerivedCategory` instance. -/
instance : HasDerivedCategory LineSheaves := HasDerivedCategory.standard _

/-- The `D_X`-complexes `(O_X ⊕ δ_0) ⊗ V`, `V` a complex of `ℂ`-vector spaces, through their
contravariant solutions: `D(Vect_ℂ)ᵒᵖ`. -/
abbrev LineDComplexes : Type 1 := (DerivedCategory (ModuleCat.{0} ℂ))ᵒᵖ

/-- The solution functor `S((O_X ⊕ δ_0) ⊗ V) = ℂ_X ⊗ V ⊕ ℂ_0 ⊗ V`, the derived functor of the
exact functor `A ↦ A_X ⊕ A_0`. -/
def lineSolution : LineDComplexesᵒᵖ ⥤ DerivedCategory LineSheaves :=
  unopUnop _ ⋙ solLine.mapDerivedCategory

/-- Every cohomology sheaf of a solution complex is `A_X ⊕ A_0` for a vector space `A`
(the functor `A ↦ A_X ⊕ A_0` is exact, so it commutes with cohomology). -/
theorem exists_iso_homology_lineSolution (M : LineDComplexes) (i : ℤ) :
    ∃ A : ModuleCat.{0} ℂ, Nonempty ((DerivedCategory.homologyFunctor LineSheaves i).obj
      (lineSolution.obj (op M)) ≅ solLine.obj A) := by
  let K := DerivedCategory.Q.objPreimage M.unop
  refine ⟨K.homology i, ⟨?_⟩⟩
  exact (DerivedCategory.homologyFunctor LineSheaves i).mapIso
      (solLine.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso M.unop).symm ≪≫
        solLine.mapDerivedCategoryFactors.app K) ≪≫
    (DerivedCategory.homologyFunctorFactors LineSheaves i).app _ ≪≫ (K.sc i).mapHomologyIso solLine

/-- A sheaf all of whose sections vanish is zero. -/
theorem isZero_sheaf {T : TopCat.{0}} (G : T.Sheaf (ModuleCat.{0} ℂ))
    (h : ∀ U, IsZero (G.obj.obj U)) : IsZero G :=
  (IsZero.iff_id_eq_zero G).2 (Sheaf.hom_ext (NatTrans.ext (funext fun U => (h U).eq_of_tgt _ _)))

/-- A sheaf on an empty space is zero. -/
theorem isZero_sheaf_of_isEmpty {T : TopCat.{0}} [IsEmpty T] (G : T.Sheaf (ModuleCat.{0} ℂ)) :
    IsZero G :=
  isZero_sheaf G fun U => by
    obtain rfl : U = op ⊥ := congrArg op (Subsingleton.elim _ _)
    exact (TopCat.Sheaf.isTerminalOfEmpty G).isZero

/-- Sheaves on the line have binary biproducts. -/
instance hasBinaryBiproducts_lineSheaves : HasBinaryBiproducts LineSheaves := inferInstance

section Pullback

variable {T : TopCat.{0}} (f : T ⟶ complexLine)

/-- Inverse image of sheaves on the line is additive (a left adjoint). -/
instance : (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f)
  Functor.additive_of_preservesBinaryBiproducts _

variable {f}

/-- The inverse image of the skyscraper at `0` along an open embedding missing `0` is
zero. -/
theorem isZero_pullback_sky (hf : Topology.IsOpenEmbedding f) (h0 : ∀ t, f t ≠ 0)
    (A : ModuleCat.{0} ℂ) : IsZero ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).obj
      (skyLine.obj A)) := by
  refine IsZero.of_iso ?_ ((hf.sheafPullbackIso (ModuleCat.{0} ℂ)).app _)
  refine isZero_sheaf _ fun U => ?_
  have hU : (0 : complexLine) ∉ hf.isOpenMap.functor.obj U.unop := by
    rintro ⟨t, -, ht⟩
    exact h0 t ht
  change IsZero (if (0 : complexLine) ∈ hf.isOpenMap.functor.obj U.unop then A else ⊤_ _)
  rw [if_neg hU]
  exact terminalIsTerminal.isZero

/-- The inverse image of `A_X ⊕ A_0` along an open embedding missing `0` is the constant
sheaf `A`, hence locally constant. -/
theorem isLocallyConstant_pullback_solLine (hf : Topology.IsOpenEmbedding f)
    (h0 : ∀ t, f t ≠ 0) (A : ModuleCat.{0} ℂ) :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f).obj (solLine.obj A)).IsLocallyConstant := by
  let P := TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) f
  have e₁ : P.obj (solLine.obj A) ≅ P.obj (constLine.obj A ⨿ skyLine.obj A) :=
    P.mapIso (biprod.isoCoprod (constLine.obj A) (skyLine.obj A))
  have e₂ : P.obj (constLine.obj A ⨿ skyLine.obj A) ≅ P.obj (constLine.obj A) ⨿
      P.obj (skyLine.obj A) := (PreservesColimitPair.iso P _ _).symm
  have e₃ : P.obj (constLine.obj A) ⨿ P.obj (skyLine.obj A) ≅ P.obj (constLine.obj A) :=
    (biprod.isoCoprod _ _).symm ≪≫ (isoBiprodZero (isZero_pullback_sky hf h0 A)).symm
  exact isLocallyConstant_of_iso_constantSheaf
    (e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ (constantSheafPullbackIso f).app A)

end Pullback

section Zero

variable (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The zero endofunctor `M ↦ 0`. -/
def zeroFunctor : C ⥤ C := (Functor.const C).obj 0

/-- The zero functor commutes with the shifts. -/
instance : (zeroFunctor C).CommShift ℤ where
  commShiftIso a := NatIso.ofComponents
    (fun _ => (isZero_zero C).iso ((shiftFunctor C a).map_isZero (isZero_zero C)))
    (fun _ => (isZero_zero C).eq_of_src _ _)
  commShiftIso_zero := by ext; exact (isZero_zero C).eq_of_src _ _
  commShiftIso_add _ _ := by ext; exact (isZero_zero C).eq_of_src _ _

/-- The zero functor is triangulated. -/
instance : (zeroFunctor C).IsTriangulated where
  map_distinguished _ _ :=
    distinguished_of_isZero_obj C _ (isZero_zero C) (isZero_zero C) (isZero_zero C)

/-- The data of `RΓ_[Z]`, `RΓ_[X|Z]` and the localisation triangle for one `Z`. -/
structure LocalPiece where
  /-- `RΓ_[Z]`. -/
  F : C ⥤ C
  /-- `RΓ_[Z]` commutes with the shifts. -/
  [commShift : F.CommShift ℤ]
  /-- `RΓ_[Z]` is triangulated. -/
  [isTriangulated : F.IsTriangulated]
  /-- `RΓ_[X|Z]`. -/
  G : C ⥤ C
  /-- `RΓ_[Z](M) → M`. -/
  ι : F ⟶ 𝟭 C
  /-- `M → RΓ_[X|Z](M)`. -/
  π : 𝟭 C ⟶ G
  /-- `RΓ_[X|Z](M) → RΓ_[Z](M)[1]`. -/
  δ : G ⟶ F ⋙ shiftFunctor C (1 : ℤ)
  /-- The localisation triangle is distinguished. -/
  distinguished (M : C) : Triangle.mk (ι.app M) (π.app M) (δ.app M) ∈ distTriang C

/-- `Z = X`: `RΓ_[X] = 𝟭`, `RΓ_[X|X] = 0`, triangle `M → M → 0 → M[1]`. -/
def topPiece : LocalPiece C where
  F := 𝟭 C
  G := zeroFunctor C
  ι := 𝟙 _
  π := { app := fun _ => 0 }
  δ := { app := fun _ => 0 }
  distinguished M := contractible_distinguished M

/-- `RΓ_[Z] = 0`, `RΓ_[X|Z] = 𝟭`, triangle `0 → M → M → 0`. -/
def botPiece : LocalPiece C where
  F := zeroFunctor C
  G := 𝟭 C
  ι := { app := fun _ => 0 }
  π := 𝟙 _
  δ := { app := fun _ => 0 }
  distinguished M := contractible_distinguished₁ M

end Zero

/-- The origin of the line, a closed subset. -/
def origin : Closeds complexLine := ⟨{0}, isClosed_singleton⟩

open Classical in
/-- The support of `(O_X ⊕ δ_0) ⊗ V`: the whole line, unless the complex is zero. -/
def lineSupport (M : LineDComplexes) : Closeds complexLine := if IsZero M then ⊥ else ⊤

/-- A complex whose support is not the line is zero. -/
theorem isZero_of_lineSupport_ne_top {M : LineDComplexes} (h : lineSupport M ≠ ⊤) : IsZero M := by
  by_contra hn
  exact h (if_neg hn)

open Classical in
/-- `RΓ_[Z]` and `RΓ_[X|Z]`: `RΓ_[X] = 𝟭`; for `Z ≠ X`, `RΓ_[Z] = 0`, `RΓ_[X|Z] = 𝟭`. -/
def linePiece (Z : Closeds complexLine) : LocalPiece LineDComplexes :=
  if Z = ⊤ then topPiece _ else botPiece _

/-- The complement of the origin in the line is open and misses `0`. -/
theorem isOpenEmbedding_top_sdiff_origin :
    Topology.IsOpenEmbedding (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of ↥(((⊤ : Closeds complexLine) : Set complexLine) \ (origin : Set complexLine)) ⟶
        complexLine) := by
  refine IsOpen.isOpenEmbedding_subtypeVal ?_
  rw [Closeds.coe_top, ← Set.compl_eq_univ_sdiff]
  exact isClosed_singleton.isOpen_compl

/-- `ℂ ∖ {0}` is dense in `ℂ`. -/
theorem closure_top_sdiff_origin :
    closure (((⊤ : Closeds complexLine) : Set complexLine) \ (origin : Set complexLine)) =
      ((⊤ : Closeds complexLine) : Set complexLine) := by
  rw [Closeds.coe_top, ← Set.compl_eq_univ_sdiff]
  exact (dense_compl_singleton (0 : ℂ)).closure_eq

/-- The solution complex of a zero complex is zero. -/
theorem isZero_lineSolution {M : LineDComplexes} (h : IsZero M) :
    IsZero (lineSolution.obj (op M)) :=
  Functor.map_isZero solLine.mapDerivedCategory (X := M.unop) h.unop

/-- Mebkhout's dévissage data on the complex line `X = ℂ` for the regular holonomic modules
`(O_X ⊕ δ_0) ⊗ V` (`V` a complex of `ℂ`-vector spaces; `𝒟 = D(Vect_ℂ)ᵒᵖ` through their
contravariant solutions). The solution complex is `S(M) = ℂ_X ⊗ V ⊕ ℂ_0 ⊗ V` (`Sol(O_X) = ℂ_X`,
`Sol(δ_0) = ℂ_0`), the derived functor of the exact functor `A ↦ A_X ⊕ A_0`; every nonzero `M`
has support `ℂ`, and its solutions are locally constant exactly off the origin, so
`sing(M) = {0}`. The closed analytic subsets of `ℂ` are the finite sets and `ℂ`, `Sing Y = ∅`,
`dim` is `⊥`, `0`, `1`; `RΓ_[ℂ] = 𝟭` and, for `Z ≠ ℂ`, `RΓ_[Z] = 0`, `RΓ_[X|Z] = 𝟭` with the
split localisation triangles `M → M → 0 → M[1]` and `0 → M → M → 0`.
See more: Mebkhout, *Une autre équivalence de catégories*, Remarque 2.3.2, p. 75 (`O_X`, the
`δ`-module at `0`). -/
def lineDeltaSolutionData : _root_.DModule.SolutionData LineDComplexes complexLine ℂ where
  solution := lineSolution
  solutionCommShift := by unfold lineSolution; infer_instance
  solution_isTriangulated := by unfold lineSolution; infer_instance
  support := lineSupport
  support_congr {M N} e := by
    unfold lineSupport
    by_cases h : IsZero N
    · rw [if_pos h, if_pos (h.of_iso e)]
    · rw [if_neg h, if_neg fun h' => h (h'.of_iso e.symm)]
  solution_vanishing M i := by
    by_cases h : IsZero M
    · have hs : lineSupport M = ⊥ := if_pos h
      refine Functor.map_isZero _ (IsZero.of_iso (isZero_homologyFunctor_obj_zero
        (A := LineSheaves) i) ((DerivedCategory.homologyFunctor LineSheaves i).mapIso
          (isZero_lineSolution h).isoZero))
    · have hs : lineSupport M = ⊤ := if_neg h
      have : IsEmpty ↥((lineSupport M : Set complexLine)ᶜ) :=
        have hall : ∀ y : complexLine, y ∈ (lineSupport M : Set complexLine) := fun y => by
          rw [hs, Closeds.coe_top]
          exact Set.mem_univ _
        ⟨fun x => x.2 (hall x)⟩
      exact isZero_sheaf_of_isEmpty _
  singularLocus _ := ⊥
  analytic := lineAnalytic
  analytic_bot := Or.inl (by rw [Closeds.coe_bot]; exact Set.finite_empty)
  analytic_top := Or.inr rfl
  analytic_support M := by
    by_cases h : IsZero M
    · exact Or.inl (by rw [show lineSupport M = ⊥ from if_pos h, Closeds.coe_bot]
                       exact Set.finite_empty)
    · exact Or.inr (if_neg h)
  analytic_singularLocus _ _ := Or.inl (by rw [Closeds.coe_bot]; exact Set.finite_empty)
  analytic_closure_singleton x := Or.inl (by
    rw [Closeds.coe_closure, closure_singleton]
    exact Set.finite_singleton x)
  analytic_sup Y Z hY hZ := by
    rcases hY with hY | rfl
    · rcases hZ with hZ | rfl
      · exact Or.inl (by rw [Closeds.coe_sup]; exact hY.union hZ)
      · exact Or.inr (sup_top_eq Y)
    · exact Or.inr (top_sup_eq Z)
  analytic_sInf s hs := by
    by_cases h : ∃ Z ∈ s, (Z : Set complexLine).Finite
    · obtain ⟨Z, hZs, hZf⟩ := h
      exact Or.inl (hZf.subset (SetLike.coe_subset_coe.2 (sInf_le hZs)))
    · exact Or.inr (sInf_eq_top.2 fun Z hZ => (hs Z hZ).resolve_left fun hf => h ⟨Z, hZ, hf⟩)
  singularLocus_le _ _ := bot_le
  closure_sdiff_singularLocus Y _ := closure_sdiff_bot_line Y
  dimension := lineDimension
  dimension_mono := lineDimension_mono
  dimension_lt := lineDimension_lt
  constructible M := by
    by_cases h : IsZero M
    · rw [show lineSupport M = ⊥ from if_pos h]
      exact ⟨⊥, Or.inl (by rw [Closeds.coe_bot]; exact Set.finite_empty), le_rfl, le_rfl,
        closure_sdiff_bot_line ⊥, fun _ x => absurd x.2.1 (by simp)⟩
    · rw [show lineSupport M = ⊤ from if_neg h]
      refine ⟨origin, Or.inl (Set.finite_singleton (0 : ℂ)), bot_le, le_top,
        closure_top_sdiff_origin, fun i => ?_⟩
      obtain ⟨A, ⟨e⟩⟩ := exists_iso_homology_lineSolution M i
      exact isLocallyConstant_of_iso ((TopCat.Sheaf.pullback _ _).mapIso e.symm)
        (isLocallyConstant_pullback_solLine isOpenEmbedding_top_sdiff_origin
          (fun t => t.2.2) A)
  localCohomology Z := (linePiece Z).F
  localCohomologyCommShift Z := (linePiece Z).commShift
  localCohomology_isTriangulated Z := (linePiece Z).isTriangulated
  localCohomologyι Z := (linePiece Z).ι
  support_localCohomology_le Z _ M := by
    by_cases hZ : Z = ⊤
    · exact hZ ▸ le_top
    · have : linePiece Z = botPiece _ := if_neg hZ
      rw [this]
      have hz : IsZero ((botPiece LineDComplexes).F.obj M) := isZero_zero _
      rw [show lineSupport ((botPiece LineDComplexes).F.obj M) = ⊥ from if_pos hz]
      exact bot_le
  isIso_localCohomologyι Z _ M hM := by
    by_cases hZ : Z = ⊤
    · have : linePiece Z = topPiece _ := if_pos hZ
      rw [this]
      exact inferInstanceAs (IsIso (𝟙 M))
    · have : linePiece Z = botPiece _ := if_neg hZ
      rw [this]
      exact isIso_of_source_target_iso_zero _ (isZero_zero _).isoZero
        (isZero_of_lineSupport_ne_top fun h => hZ (top_le_iff.1 (h ▸ hM))).isoZero
  localization Z := (linePiece Z).G
  localizationπ Z := (linePiece Z).π
  localizationδ Z := (linePiece Z).δ
  localization_distinguished Z _ M := (linePiece Z).distinguished M

/-- A complex `A[0]` with `A` nonzero is nonzero in the derived category. -/
theorem not_isZero_single {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C] {A : C}
    (hA : ¬ IsZero A) : ¬ IsZero ((DerivedCategory.singleFunctor C 0).obj A) := fun h =>
  hA (((DerivedCategory.homologyFunctor C 0).map_isZero h).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).app A).symm)

/-- The line `ℂ`, as a `ℂ`-vector space, is nonzero. -/
theorem not_isZero_complex : ¬ IsZero (ModuleCat.of ℂ ℂ) := fun h =>
  one_ne_zero (eq_zero_of_isZero h (1 : ℂ))

/-- The regular holonomic module `O_X ⊕ δ_0` on `ℂ`, through its solutions: the complex `ℂ[0]`
of `𝒟`. -/
def structureDeltaComplex : LineDComplexes :=
  op ((DerivedCategory.singleFunctor (ModuleCat.{0} ℂ) 0).obj (ModuleCat.of ℂ ℂ))

/-- `O_X ⊕ δ_0` is nonzero. -/
theorem not_isZero_structureDeltaComplex : ¬ IsZero structureDeltaComplex := fun h =>
  not_isZero_single not_isZero_complex h.unop

/-- `O_X ⊕ δ_0` is supported on the whole line. -/
theorem support_structureDeltaComplex :
    lineDeltaSolutionData.support structureDeltaComplex = ⊤ :=
  if_neg not_isZero_structureDeltaComplex

/-- Off the origin, `A_X ⊕ A_0` restricts to a locally constant sheaf on `Y ∖ {0}`,
`Y = ℂ`. -/
theorem isLocallyConstant_pullback_sdiff_origin {Y : Closeds complexLine} (hY : Y = ⊤)
    (A : ModuleCat.{0} ℂ) :
    ((TopCat.Sheaf.pullback (ModuleCat.{0} ℂ) (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
      TopCat.of ↥((Y : Set complexLine) \ (origin : Set complexLine)) ⟶ complexLine)).obj
        (solLine.obj A)).IsLocallyConstant := by
  subst hY
  exact isLocallyConstant_pullback_solLine isOpenEmbedding_top_sdiff_origin (fun t => t.2.2) A

/-- For a nonzero complex of the model, the origin is a singular support: off `0` the
solutions `A_X ⊕ A_0` restrict to the constant sheaf `A`. -/
theorem isSingularSupport_origin {M : LineDComplexes} (h : ¬ IsZero M) :
    lineDeltaSolutionData.IsSingularSupport M origin := by
  have hs : lineDeltaSolutionData.support M = ⊤ := if_neg h
  refine ⟨Or.inl (Set.finite_singleton (0 : ℂ)), bot_le, hs ▸ le_top, fun i => ?_⟩
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_homology_lineSolution M i
  exact isLocallyConstant_of_iso ((TopCat.Sheaf.pullback _ _).mapIso e.symm)
    (isLocallyConstant_pullback_sdiff_origin hs A)

/-- The singular support of `O_X ⊕ δ_0` lies in the origin. -/
theorem singularSupport_structureDeltaComplex_le :
    lineDeltaSolutionData.singularSupport structureDeltaComplex ≤ origin :=
  sInf_le (isSingularSupport_origin not_isZero_structureDeltaComplex)

/-- `SolutionData` is inhabited on `X = ℂ` by the model `(O_X ⊕ δ_0) ⊗ V`. -/
theorem nonempty_solutionData_line :
    Nonempty (_root_.DModule.SolutionData LineDComplexes complexLine ℂ) :=
  ⟨lineDeltaSolutionData⟩

end RT.Witnesses.AlgebraicGeometry.DModule.Holonomic.Regular
