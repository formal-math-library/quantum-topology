import Canon.GroupTheory.Coxeter.Bruhat
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Point
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.ProjectiveLine
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Standard
import Canon.Lemmas.ComplementaryLemmas.MixedStratification.Strata
import Canon.RepresentationTheory.Modular.Koszul.MixedDerived
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Determinant

open CategoryTheory Limits Triangulated

namespace CategoryTheory.MixedDerivedSanity

section KB

variable (A : Type*) [Category* A] [Preadditive A]

/-- Every object of `D^mix = K^b(A)` has a strictly bounded (above and below) complex.
Catalogue: rt-con-mixed-perverse-sheaves-bruhat-constructible-k-sheaves. -/
theorem mixedDerivedCategory_bounded (K : MixedDerivedCategory A) :
    ∃ a b : ℤ, CochainComplex.IsStrictlyGE K.obj.as a ∧ CochainComplex.IsStrictlyLE K.obj.as b :=
  K.2

/-- A complex with a nonzero term in every degree `i ≥ 0` is not an object of `K^b(A)`.
Catalogue: rt-con-mixed-perverse-sheaves-bruhat-constructible-k-sheaves. -/
theorem not_mixedDerivedCategory_of_unbounded_above (K : CochainComplex A ℤ)
    (hK : ∀ i, 0 ≤ i → ¬ IsZero (K.X i)) (L : MixedDerivedCategory A) : L.obj.as ≠ K := by
  rintro rfl
  obtain ⟨a, b, _, hb⟩ := L.2
  have : CochainComplex.IsStrictlyLE L.obj.as b := hb
  exact hK (max b 0 + 1) (by omega) (CochainComplex.isZero_of_isStrictlyLE L.obj.as b _ (by omega))

/-- `K^b(A)` is closed under the shifts `[n]`.
Catalogue: rt-con-mixed-perverse-sheaves-bruhat-constructible-k-sheaves. -/
theorem mixedDerivedCategory_shift (L : MixedDerivedCategory A) (n : ℤ) :
    ∃ L' : MixedDerivedCategory A, L'.obj.as = L.obj.as⟦n⟧ := by
  obtain ⟨a, b, ha, hb⟩ := L.2
  have : CochainComplex.IsStrictlyGE L.obj.as a := ha
  have : CochainComplex.IsStrictlyLE L.obj.as b := hb
  exact ⟨⟨(HomotopyCategory.quotient _ _).obj (L.obj.as⟦n⟧), a - n, b - n,
    CochainComplex.isStrictlyGE_shift L.obj.as a n (a - n) (by omega),
    CochainComplex.isStrictlyLE_shift L.obj.as b n (b - n) (by omega)⟩, rfl⟩

variable [HasZeroObject A]

/-- The single complex `X[0]` has `X` in degree `0`.
Catalogue: rt-con-construction-functor-via-realization-functor. -/
theorem single_obj_X_zero (X : A) :
    Nonempty (((MixedDerivedCategory.single A).obj X).obj.as.X 0 ≅ X) :=
  ⟨HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X⟩

/-- The single complex `X[0]` vanishes in every degree `i ≠ 0`.
Catalogue: rt-con-construction-functor-via-realization-functor. -/
theorem isZero_single_obj_X (X : A) (i : ℤ) (hi : i ≠ 0) :
    IsZero (((MixedDerivedCategory.single A).obj X).obj.as.X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X i hi

/-- `κ(X[0]) ≅ ι(κ̃′ X)`: the Koszul duality functor sends a single complex to the image of its
term under `κ̃′` followed by the inclusion.
Catalogue: rt-con-construction-functor-via-realization-functor. -/
theorem koszulDualityFunctor_obj_single {B D : Type*} [Category* B] [Preadditive B]
    [HasZeroObject B] [HasBinaryBiproducts B] [(HomotopyCategory.bounded B).IsTriangulated]
    [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : A ⥤ B) [F.Additive] {ι : B ⥤ D}
    (real : MixedDerivedCategory.Realization B ι) (X : A) :
    Nonempty ((MixedDerivedCategory.koszulDualityFunctor F real).obj
      ((MixedDerivedCategory.single A).obj X) ≅ ι.obj (F.obj X)) := by
  refine ⟨real.functor.mapIso ((ObjectProperty.fullyFaithfulι _).preimageIso ?_) ≪≫
    real.singleIso.app (F.obj X)⟩
  exact (HomotopyCategory.quotient _ _).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app X)

end KB

section FreeMonodromic

variable {A : Type*} [Category* A] [Preadditive A] {H : ℤ → ∀ X Y : A, AddSubgroup (X ⟶ Y)}

/-- A bounded cochain complex whose differentials have total bidegree `(1,0)`
(`d^{ij} ∈ H (j - i)`, used at `j = i + 1`) is a free-monodromic complex with `κ = 0` and
`δ^{ij} = d^{ij}`.
Catalogue: rt-con-mixed-derived-category-d-mix-pairs-differential. -/
def freeMonodromicOfCochainComplex (K : CochainComplex A ℤ) (a b : ℤ) (ha : K.IsStrictlyGE a)
    (hb : K.IsStrictlyLE b) (hd : ∀ i j, K.d i j ∈ H (j - i) (K.X i) (K.X j)) :
    FreeMonodromicComplex A 0 H where
  X := K.X
  lo := a
  hi := b
  isZero_X i hi := hi.elim (fun h ↦ K.isZero_of_isStrictlyGE a i h)
    (fun h ↦ K.isZero_of_isStrictlyLE b i h)
  δ := K.d
  δ_mem := hd
  δ_comp_δ i k := by
    simp only [HomologicalComplex.d_comp_d, Finset.sum_const_zero]
    split_ifs <;> simp

/-- A free-monodromic complex with `κ = 0` and `δ^{ij} = 0` unless `j = i + 1` is a
cochain complex with differential `δ^{i,i+1}`.
Catalogue: rt-con-mixed-derived-category-d-mix-pairs-differential. -/
def cochainComplexOfFreeMonodromic (F : FreeMonodromicComplex A 0 H)
    (hs : ∀ i j, j ≠ i + 1 → F.δ i j = 0) : CochainComplex A ℤ where
  X := F.X
  d := F.δ
  shape i j hij := hs i j fun h ↦ hij (by simp [h])
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    subst hij hjk
    have h := F.δ_comp_δ i (i + 1 + 1)
    rw [dif_neg (by omega)] at h
    by_cases hm : i + 1 ∈ Finset.Icc F.lo F.hi
    · rwa [Finset.sum_eq_single (i + 1) (fun j _ hj ↦ by rw [hs i j hj, zero_comp])
        (fun h' ↦ absurd hm h')] at h
    · have hz : IsZero (F.X (i + 1)) := by
        apply F.isZero_X
        simp only [Finset.mem_Icc, not_and_or, not_le] at hm
        omega
      rw [hz.eq_of_src (F.δ (i + 1) (i + 1 + 1)) 0, comp_zero]

/-- Characterisation (`κ = 0`): a bounded cochain complex, read as a free-monodromic complex
with `δ^{i,i+1} = d^i`, gives back the same complex.
Catalogue: rt-con-mixed-derived-category-d-mix-pairs-differential. -/
theorem cochainComplexOfFreeMonodromic_freeMonodromicOfCochainComplex (K : CochainComplex A ℤ)
    (a b : ℤ) (ha : K.IsStrictlyGE a) (hb : K.IsStrictlyLE b)
    (hd : ∀ i j, K.d i j ∈ H (j - i) (K.X i) (K.X j)) :
    cochainComplexOfFreeMonodromic (freeMonodromicOfCochainComplex K a b ha hb hd)
      (fun i j hij ↦ K.shape i j fun h ↦ hij h.symm) = K :=
  rfl

/-- Characterisation (`κ = 0`): a free-monodromic complex with `δ^{ij} = 0` unless `j = i + 1`
is a bounded cochain complex (supported in `[lo, hi]`), and reading it back gives the same object.
Catalogue: rt-con-mixed-derived-category-d-mix-pairs-differential. -/
theorem freeMonodromicOfCochainComplex_cochainComplexOfFreeMonodromic
    (F : FreeMonodromicComplex A 0 H) (hs : ∀ i j, j ≠ i + 1 → F.δ i j = 0) :
    ∃ (ha : (cochainComplexOfFreeMonodromic F hs).IsStrictlyGE F.lo)
      (hb : (cochainComplexOfFreeMonodromic F hs).IsStrictlyLE F.hi),
      freeMonodromicOfCochainComplex _ F.lo F.hi ha hb F.δ_mem = F :=
  ⟨(CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦ F.isZero_X i (Or.inl hi),
    (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦ F.isZero_X i (Or.inr hi), rfl⟩

/-- Non-existence: with curvature `κ = 𝟙` over `ℚ`, no free-monodromic complex is concentrated in
degree `0` with a finite odd-dimensional term (`δ^{00} ∘ δ^{00} = -1` would give
`det(δ^{00})² = -1`).
Catalogue: rt-con-mixed-derived-category-d-mix-pairs-differential. -/
theorem not_freeMonodromic_single_of_odd
    {H : ℤ → ∀ X Y : ModuleCat.{0} ℚ, AddSubgroup (X ⟶ Y)}
    (F : FreeMonodromicComplex (ModuleCat.{0} ℚ) (𝟙 (𝟭 _)) H) (hlo : F.lo = 0) (hhi : F.hi = 0)
    [Module.Finite ℚ (F.X 0)] (hodd : Odd (Module.finrank ℚ (F.X 0))) : False := by
  have h := F.δ_comp_δ 0 0
  rw [hlo, hhi] at h
  simp only [Finset.Icc_self, Finset.sum_singleton, dite_true, NatTrans.id_app,
    Functor.id_obj, eqToHom_refl, Category.comp_id] at h
  have h' : (F.δ 0 0).hom ∘ₗ (F.δ 0 0).hom = (-1 : ℚ) • LinearMap.id := by
    rw [neg_one_smul]
    exact congrArg ModuleCat.Hom.hom h
  have hdet := congrArg LinearMap.det h'
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, hodd.neg_one_pow] at hdet
  nlinarith [mul_self_nonneg (LinearMap.det (F.δ 0 0).hom)]

end FreeMonodromic

variable {Λ k D : Type*} [Field k] [Category* D] [Preadditive D] [Linear k D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : Λ → Type*} [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, Linear k (S w)]
  [∀ w, HasZeroObject (S w)] [∀ w, HasShift (S w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive] [∀ w, Pretriangulated (S w)]
  {le : Λ → Λ → Prop} (M : MixedStratification k D S le)

/-- The standard object `Δ_w` lies in `ᵖD^{≤0}`.
Catalogue: rt-def-perverse-t-structure. -/
theorem standard_perverseLE (w : Λ) : M.perverseLE 0 (M.standard w) := by
  intro v
  by_cases h : v = w
  · subst h
    exact ((M.tStratum v).le 0).prop_of_iso ((M.jShriekIStarIso v).app (M.E v)).symm
      (M.E_mem_heart v).1
  · exact ((M.tStratum v).isLE_of_isZero (M.isZero_iStar_jShriek h _) 0).le

/-- The costandard object `∇_w` lies in `ᵖD^{≥0}`.
Catalogue: rt-def-perverse-t-structure. -/
theorem costandard_perverseGE (w : Λ) : M.perverseGE 0 (M.costandard w) := by
  intro v
  by_cases h : v = w
  · subst h
    exact ((M.tStratum v).ge 0).prop_of_iso ((M.jStarIShriekIso v).app (M.E v)).symm
      (M.E_mem_heart v).2
  · exact ((M.tStratum v).isGE_of_isZero (M.isZero_iShriek_jStar h _) 0).ge

/-- `Perv` is stable under the Tate twists: `F` perverse implies `F⟨n⟩` perverse.
Catalogue: rt-def-perverse-t-structure. -/
theorem perverse_tate (n : ℤ) {F : D} (hF : M.perverse F) : M.perverse ((M.tate n).obj F) :=
  ⟨fun w ↦ ((M.tStratum w).le 0).prop_of_iso ((M.iStarTateIso w n).app F).symm
      (M.tateStratum_le w n _ (hF.1 w)),
    fun w ↦ ((M.tStratum w).ge 0).prop_of_iso ((M.iShriekTateIso w n).app F).symm
      (M.tateStratum_ge w n _ (hF.2 w))⟩

/-- The perverse halves are shifts of each other: `F ∈ ᵖD^{≤n}` gives `F[a] ∈ ᵖD^{≤n'}` for
`a + n' = n` (the strata functors commute with the shifts).
Catalogue: rt-def-perverse-t-structure. -/
theorem perverseLE_shift (n a n' : ℤ) (h : a + n' = n) {F : D} (hF : M.perverseLE n F) :
    M.perverseLE n' (F⟦a⟧) := fun w ↦
  ((M.tStratum w).le n').prop_of_iso (((M.iStar w).commShiftIso a).app F).symm
    ((M.tStratum w).le_shift n a n' h _ (hF w))

/-- The heart of a perverse t-structure is `Perv^mix`.
Catalogue: rt-not-hearts-perverse-t-structures-dual-mixed-derived-categories. -/
theorem heart_iff_perverse {t : TStructure D} (h : M.IsPerverseTStructure t) (F : D) :
    t.heart F ↔ M.perverse F := by
  obtain ⟨h₁, h₂⟩ := h 0
  change (t.le 0 ⊓ t.ge 0) F ↔ _
  rw [h₁, h₂]
  rfl

/-- Every Tate twist `f w⟨n⟩` of a generator has an `f`-flag.
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
theorem filteredBy_tate (f : Λ → D) (w : Λ) (n : ℤ) : M.filteredBy f ((M.tate n).obj (f w)) := by
  intro Q _ _ hQ
  exact Q.prop_of_iso ((shiftFunctorZero' D (-0 : ℤ) (by simp)).app _)
    (hQ 0 (Set.mem_singleton 0) _ (Or.inr ⟨w, n, ⟨Iso.refl _⟩⟩))

/-- Having an `f`-flag is invariant under isomorphism.
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
theorem filteredBy_of_iso (f : Λ → D) {X Y : D} (e : X ≅ Y) (hX : M.filteredBy f X) :
    M.filteredBy f Y :=
  fun Q _ _ hQ ↦ Q.prop_of_iso e (hX Q inferInstance inferInstance hQ)

/-- A tilting object has a costandard filtration.
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
theorem tilting_filteredBy_costandard {T : D} (h : M.tilting T) :
    M.filteredBy M.costandard T :=
  h.2

/-- Zero objects are perverse.
Catalogue: rt-not-hearts-perverse-t-structures-dual-mixed-derived-categories. -/
theorem perverse_of_isZero {X : D} (hX : IsZero X) : M.perverse X :=
  ⟨fun w ↦ ((M.tStratum w).isLE_of_isZero ((M.iStar w).map_isZero hX) 0).le,
    fun w ↦ ((M.tStratum w).isGE_of_isZero ((M.iShriek w).map_isZero hX) 0).ge⟩

/-- Zero objects have an `f`-flag (the empty flag).
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
theorem filteredBy_of_isZero (f : Λ → D) {X : D} (hX : IsZero X) : M.filteredBy f X := by
  intro Q _ _ hQ
  exact Q.prop_of_iso ((shiftFunctorZero' D (-0 : ℤ) (by simp)).app _)
    (hQ 0 (Set.mem_singleton 0) _ (Or.inl hX))

/-- Degenerate: zero objects are tilting (`Tilt` is additive).
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
theorem tilting_of_isZero {X : D} (hX : IsZero X) : M.tilting X :=
  ⟨⟨perverse_of_isZero M hX, filteredBy_of_isZero M _ hX⟩, filteredBy_of_isZero M _ hX⟩

/-- On a closed stratum (`w` minimal), `Δ_w` is tilting.
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
theorem standard_tilting_of_minimal (w : Λ) (hw : ∀ v, le v w → v = w) :
    M.tilting (M.standard w) := by
  obtain ⟨e⟩ := ComplementaryLemmas.MixedStratification.nonempty_jShriek_iso_jStar M w hw (M.E w)
  refine ⟨⟨⟨standard_perverseLE M w, fun v ↦ ?_⟩, ?_⟩, ?_⟩
  · exact ((M.tStratum v).ge 0).prop_of_iso ((M.iShriek v).mapIso e.symm)
      (costandard_perverseGE M w v)
  · exact filteredBy_of_iso M _ (M.tateZeroIso.app _) (filteredBy_tate M M.standard w 0)
  · exact filteredBy_of_iso M _ (M.tateZeroIso.app _ ≪≫ e.symm)
      (filteredBy_tate M M.costandard w 0)

/-- Zero objects are never `S_w`.
Catalogue: rt-con-categories-dmix-dmix-their-perverse-t-structures-indecomposa. -/
theorem not_isIndecomposableTilting_of_isZero (w : Λ) {T : D} (hT : IsZero T) :
    ¬ M.IsIndecomposableTilting w T :=
  fun h ↦ h.2.1.1 hT

/-- On a closed stratum (`w` minimal), `Δ_w` is `S_w`.
Catalogue: rt-con-categories-dmix-dmix-their-perverse-t-structures-indecomposa. -/
theorem isIndecomposableTilting_standard_of_minimal (w : Λ) (hw : ∀ v, le v w → v = w) :
    M.IsIndecomposableTilting w (M.standard w) :=
  ⟨standard_tilting_of_minimal M w hw, ComplementaryLemmas.MixedStratification.indecomposable_standard M w,
    ⟨(M.jShriekIStarIso w).app (M.E w)⟩,
    fun v hv ↦ M.isZero_iStar_jShriek (by rintro rfl; exact hv (M.isPartialOrder.refl v)) _⟩

section Bruhat

variable {B W : Type*} [Group W] {Mx : CoxeterMatrix B} (cs : CoxeterSystem Mx W)

/-- In the Bruhat order, `v ≤ 1` forces `v = 1`.
Catalogue: rt-def-perverse-t-structure. -/
theorem bruhatLE_one {v : W} (h : cs.BruhatLE v 1) : v = 1 := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨a, -, t, -, -, hlt⟩
  · exact h.symm
  · simp at hlt

variable {S : W → Type*} [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, Linear k (S w)]
  [∀ w, HasZeroObject (S w)] [∀ w, HasShift (S w) ℤ] [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive]
  [∀ w, Pretriangulated (S w)] (N : MixedStratification k D S cs.BruhatLE)

/-- On Bruhat strata, `Δ_1 ≅ ∇_1` (the stratum `X_1` is closed).
Catalogue: rt-def-perverse-t-structure. -/
theorem standard_one_iso_costandard : Nonempty (N.standard 1 ≅ N.costandard 1) :=
  ComplementaryLemmas.MixedStratification.nonempty_jShriek_iso_jStar N 1
    (fun _ hv ↦ bruhatLE_one cs hv) (N.E 1)

/-- On Bruhat strata, `∇_1` (`= Δ_1 = IC_1`) lies in `Perv^mix`.
Catalogue: rt-not-hearts-perverse-t-structures-dual-mixed-derived-categories. -/
theorem costandard_one_perverse : N.perverse (N.costandard 1) := by
  obtain ⟨e⟩ := standard_one_iso_costandard cs N
  exact ⟨fun v ↦ ((N.tStratum v).le 0).prop_of_iso ((N.iStar v).mapIso e)
    (standard_perverseLE N 1 v), costandard_perverseGE N 1⟩

/-- On Bruhat strata, `T_1 = Δ_1` is tilting (perverse, with both flags).
Catalogue: rt-not-subcategory-tilting-objects-tilt. -/
theorem standard_one_tilting : N.tilting (N.standard 1) := by
  obtain ⟨e⟩ := standard_one_iso_costandard cs N
  refine ⟨⟨⟨standard_perverseLE N 1, fun v ↦ ?_⟩, ?_⟩, ?_⟩
  · exact ((N.tStratum v).ge 0).prop_of_iso ((N.iShriek v).mapIso e.symm)
      (costandard_perverseGE N 1 v)
  · exact filteredBy_of_iso N _ (N.tateZeroIso.app _) (filteredBy_tate N N.standard 1 0)
  · exact filteredBy_of_iso N _ (N.tateZeroIso.app _ ≪≫ e.symm)
      (filteredBy_tate N N.costandard 1 0)

/-- `S_1` is supported on the point stratum `X_1`: `i_v^* S_1 = 0` for `v ≠ 1`.
Catalogue: rt-con-categories-dmix-dmix-their-perverse-t-structures-indecomposa. -/
theorem isIndecomposableTilting_one_isZero {T : D} (h : N.IsIndecomposableTilting 1 T) {v : W}
    (hv : v ≠ 1) : IsZero ((N.iStar v).obj T) :=
  h.2.2.2 v fun hle ↦ hv (bruhatLE_one cs hle)

/-- `S_w` restricts to `E_w` on its own stratum.
Catalogue: rt-con-categories-dmix-dmix-their-perverse-t-structures-indecomposa. -/
theorem isIndecomposableTilting_iStar_self {T : D} (w : W) (h : N.IsIndecomposableTilting w T) :
    Nonempty ((N.iStar w).obj T ≅ N.E w) :=
  h.2.2.1

end Bruhat

end CategoryTheory.MixedDerivedSanity

namespace ComplementaryLemmas

section

variable {Λ k D : Type*} [Field k] [Category* D] [Preadditive D] [Linear k D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {S : Λ → Type*} [∀ w, Category* (S w)] [∀ w, Preadditive (S w)] [∀ w, Linear k (S w)]
  [∀ w, HasZeroObject (S w)] [∀ w, HasShift (S w) ℤ]
  [∀ w (n : ℤ), (shiftFunctor (S w) n).Additive] [∀ w, Pretriangulated (S w)]
  {le : Λ → Λ → Prop} (M : MixedStratification k D S le)

/-- The conditions `ᵖD^{≤0}` and `ᵖD^{≥0}` on the strata define a t-structure.
Catalogue: rt-def-perverse-t-structure. -/
theorem exists_perverseTStructure [IsTriangulated D] :
    ∃ t : TStructure D, M.IsPerverseTStructure t :=
  MixedStratification.exists_isPerverseTStructure M

/-- The endomorphisms of `Δ_w` are the scalars; in particular `Δ_w ≠ 0`. Catches `E_w` an arbitrary
object of the heart, such as `0` or a sum of two constant sheaves.
Catalogue: rt-def-perverse-t-structure. -/
theorem standard_bijective_smul_id (w : Λ) :
    Function.Bijective fun c : k ↦ c • 𝟙 (M.standard w) :=
  MixedStratification.bijective_smul_id_standard M w

/-- Every object of a stratum is a finite direct sum of shifts of twists of `E_w`, as on an affine
space.
Catalogue: rt-def-perverse-t-structure. -/
theorem exists_iso_biproduct (w : Λ) (X : S w) : ∃ (N : ℕ) (i n : Fin N → ℤ),
    Nonempty (X ≅ ⨁ fun a ↦ ((M.tateStratum w (i a)).obj (M.E w))⟦n a⟧) :=
  MixedStratification.exists_iso_biproduct_tateStratum M w X

/-- Uniqueness: an object of the heart of `t_w` with scalar endomorphisms is a twist of `E_w`.
Catalogue: rt-def-perverse-t-structure. -/
theorem exists_iso_tateStratum {w : Λ} {X : S w} (hX : (M.tStratum w).heart X)
    (h : Function.Bijective fun c : k ↦ c • 𝟙 X) :
    ∃ n, Nonempty (X ≅ (M.tateStratum w n).obj (M.E w)) :=
  MixedStratification.exists_iso_tateStratum M w hX h

/-- Uniqueness: `t_w` is the only t-structure whose heart contains the twists of `E_w`.
Catalogue: rt-def-perverse-t-structure. -/
theorem eq_tStratum {w : Λ} {t : TStructure (S w)}
    (ht : ∀ n, t.heart ((M.tateStratum w n).obj (M.E w))) : t = M.tStratum w :=
  MixedStratification.eq_tStratum M w ht

/-- Non-instance: no twist `⟨n⟩`, `n ≠ 0`, is trivial, so an ungraded derived category with the
identity as twist is no mixed derived category.
Catalogue: rt-def-perverse-t-structure. -/
theorem isEmpty_tate_iso_id [Nonempty Λ] {n : ℤ} (hn : n ≠ 0) : IsEmpty (M.tate n ≅ 𝟭 D) := by
  obtain ⟨w⟩ := ‹Nonempty Λ›
  refine ⟨fun e ↦ (MixedStratification.indecomposable_standard M w).1 ?_⟩
  let e' : M.standard w ≅ ((M.tate n).obj (M.standard w))⟦(0 : ℤ)⟧ :=
    (e.app _).symm ≪≫ ((shiftFunctorZero D ℤ).app _).symm
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← e'.hom_inv_id, MixedStratification.standard_hom_tate_eq_zero M w (.inl hn) e'.hom, zero_comp]

end

section Point

universe w w' u

variable (k : Type u) [Field k] [HasDerivedCategory.{w} (GradedSpaces k)]

/-- Real example: the flag variety of a torus is a point, and its mixed perverse sheaves are the
complexes of finite-dimensional graded vector spaces with cohomology in degree `0` alone.
Catalogue: rt-not-hearts-perverse-t-structures-dual-mixed-derived-categories. -/
theorem pointStratification_perverse_iff (F : PointCategory k) :
    (pointStratification k).perverse F ↔ DerivedCategory.TStructure.t.onBounded.heart F :=
  ⟨fun h ↦ ⟨h.1 (), h.2 ()⟩, fun h ↦ ⟨fun _ ↦ h.1, fun _ ↦ h.2⟩⟩

/-- Real example: the projective line is the flag variety of `SL₂`. The point at infinity lies in the
closure of the affine line, so the stalk there of the costandard object of the line is not zero, and
the standard and costandard objects of the line differ.
Catalogue: rt-def-perverse-t-structure. -/
theorem lineStratification_isEmpty_standard_iso [HasDerivedCategory.{w'} (LineReps k)] : IsEmpty
    ((lineStratification k).standard true ≅ (lineStratification k).costandard true) :=
  ⟨fun e ↦ ((lineStratification k).le_iff false true).1 bot_le
    (((lineStratification k).isZero_iStar_jShriek (by decide) _).of_iso
      (((lineStratification k).iStar false).mapIso e.symm))⟩

end Point

end ComplementaryLemmas
