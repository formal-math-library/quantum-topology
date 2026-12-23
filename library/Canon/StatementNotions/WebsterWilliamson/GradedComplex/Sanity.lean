import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedTriangle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedUnique
import Canon.StatementNotions.WebsterWilliamson.FilteredObject
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle

/-!
# Tests of the complexes of graded pieces

* An object is its own graded piece for the filtration with one step, and only the zero object has
  no graded pieces.
* For a filtration with two steps the object is the fibre of the differential, and any fibre of the
  differential has such a filtration.
* A finite resolution of an object of an abelian category is a complex of graded pieces of the
  object in the derived category.
* The chromatographic complex of a finite filtration is a complex of graded pieces.
-/

namespace WebsterWilliamson.GradedComplex.Sanity

open CategoryTheory Limits Pretriangulated ZeroObject

noncomputable section

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {F : C} {K : CochainComplex C ℤ}

/-- The fibre of a map has a filtration with the two ends of the map as graded pieces and the map as
the boundary map between them, and it is the only object with such a filtration. -/
theorem isGradedComplex_iff_exists_triangle (hK : ∀ p, p ≠ 0 → p ≠ 1 → IsZero (K.X p)) :
    IsGradedComplex F K ↔ ∃ (f : F ⟶ K.X 0) (h : K.X 1 ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk f (K.d 0 1) h ∈ distTriang C := by
  refine ⟨fun h ↦ ?_, fun ⟨f, h, hT⟩ ↦ ?_⟩
  · obtain ⟨S, hS⟩ := h.exists_steps
    have hG (p : ℤ) (h₀ : p ≠ 0) (h₁ : p ≠ 1) : IsZero ((K.X p)⟦-p⟧) :=
      (shiftFunctor C (-p)).map_isZero (hK p h₀ h₁)
    have hT (p : ℤ) (hp : 2 ≤ p) : IsZero (S.T p) := by
      obtain ⟨b, hb⟩ := S.exists_isZero
      obtain h | h := le_total b p
      · exact hb p h
      induction p, h using Int.leInductionDown with
      | base => exact hb b le_rfl
      | pred p _ ih =>
        obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
        rw [add_sub_cancel_right] at hp ⊢
        exact Triangle.isZero₂_of_isZero₁₃ _ (S.distinguished p) (ih (by lia))
          (hG p (by lia) (by lia))
    have hι (p : ℤ) (hp : p ≤ 0) : IsIso (S.ι p) := by
      obtain ⟨a, ha⟩ := S.exists_isIso
      obtain h | h := le_total p a
      · exact ha p h
      induction p, h using Int.leInduction with
      | base => exact ha a le_rfl
      | succ p _ ih =>
        have := ih (by lia)
        have : IsIso (S.i p) := (Triangle.isZero₃_iff_isIso₁ _ (S.distinguished p)).1
          (hG p (by lia) (by lia))
        rw [← S.i_ι]
        infer_instance
    have h₀ := hι 0 le_rfl
    have h₁ : IsIso (S.g 1) := (Triangle.isZero₁_iff_isIso₂ _ (S.distinguished 1)).1
      (hT (1 + 1) (by lia))
    let z := shiftFunctorZero' C (-0 : ℤ) neg_zero
    let σ := shiftFunctorAdd' C (-(0 + 1) : ℤ) 1 (-0) (by lia)
    let e₁ : S.T 0 ≅ F := asIso (S.ι 0)
    let e₂ : (K.X 0)⟦(-0 : ℤ)⟧ ≅ K.X 0 := z.app _
    let e₃ : (S.T (0 + 1))⟦(1 : ℤ)⟧ ≅ K.X 1 :=
      (shiftFunctor C (1 : ℤ)).mapIso (asIso (S.g 1)) ≪≫ (σ.app (K.X 1)).symm ≪≫ z.app _
    have h₃ : S.δ 0 ≫ e₃.hom = e₂.hom ≫ K.d 0 1 := by
      change S.δ 0 ≫ (shiftFunctor C (1 : ℤ)).map (S.g (0 + 1)) ≫ σ.inv.app (K.X (0 + 1)) ≫
        z.hom.app (K.X (0 + 1)) = z.hom.app (K.X 0) ≫ K.d 0 (0 + 1)
      rw [reassoc_of% (hS 0), Iso.hom_inv_id_app_assoc]
      exact z.hom.naturality _
    let s := shiftFunctor C (1 : ℤ)
    refine ⟨e₁.inv ≫ S.g 0 ≫ e₂.hom, e₃.inv ≫ (-s.map (S.i 0)) ≫ s.map e₁.hom, ?_⟩
    refine isomorphic_distinguished _ (rot_of_distTriang _ (S.distinguished 0)) _
      (Triangle.isoMk _ _ e₁.symm e₂.symm e₃.symm ?_ ?_ ?_)
    · change (e₁.inv ≫ S.g 0 ≫ e₂.hom) ≫ e₂.inv = e₁.inv ≫ S.g 0
      simp
    · change K.d 0 1 ≫ e₃.inv = e₂.inv ≫ S.δ 0
      rw [Iso.comp_inv_eq, Category.assoc, h₃, Iso.inv_hom_id_assoc]
    · change (e₃.inv ≫ (-s.map (S.i 0)) ≫ s.map e₁.hom) ≫ s.map e₁.inv = e₃.inv ≫ (-s.map (S.i 0))
      simp [← Functor.map_comp]
  · exact isGradedComplex_of_distTriang hK hT

/-- Only the zero object has no graded pieces. -/
theorem isGradedComplex_zero_iff : IsGradedComplex F (0 : CochainComplex C ℤ) ↔ IsZero F := by
  have h₀ (p : ℤ) : IsZero ((0 : CochainComplex C ℤ).X p) :=
    (HomologicalComplex.eval C _ p).map_isZero (isZero_zero _)
  rw [isGradedComplex_iff_exists_triangle fun p _ _ ↦ h₀ p]
  exact ⟨fun ⟨_, _, hT⟩ ↦ Triangle.isZero₁_of_isZero₂₃ _ hT (h₀ 0) (h₀ 1), fun h ↦ ⟨0, 0,
    (Triangle.distinguished_iff_of_isZero₁ _ h).2
      (StatementNotions.WebsterWilliamson.isIso_of_isZero _ (h₀ 0) (h₀ 1))⟩⟩

/-- An object is its own graded piece. -/
theorem isGradedComplex_single :
    IsGradedComplex F ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj F) := by
  have h (p : ℤ) (hp : p ≠ 0) :
      IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj F).X p) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hp
  exact (isGradedComplex_iff_exists_triangle fun p hp _ ↦ h p hp).2
    ⟨(HomologicalComplex.singleObjXSelf _ 0 F).inv, 0,
      (Triangle.distinguished_iff_of_isZero₃ _ (h 1 one_ne_zero)).2 (Iso.isIso_inv _)⟩

/-- A finite resolution is a complex of graded pieces of the object that it resolves. -/
theorem isGradedComplex_resolution {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (L : CochainComplex A ℤ) (h₀ : ∀ p < 0, IsZero (L.X p)) (h : ∀ p > 0, L.ExactAt p) (s : ℕ)
    (hs : ∀ p ≥ (s : ℤ), IsZero (L.X p)) :
    IsGradedComplex ((DerivedCategory.singleFunctor A 0).obj (L.cycles 0))
      (((DerivedCategory.singleFunctor A 0).mapHomologicalComplex _).obj L) := by
  let D := DerivedCategory.singleFunctor A 0
  have hS (n : ℕ) : (ShortComplex.mk (L.iCycles n) (L.toCycles n ↑(n + 1)) (by
      simp [← cancel_mono (L.iCycles _)])).ShortExact := by
    have : Epi (L.toCycles n ↑(n + 1)) := Preadditive.epi_of_isZero_cokernel' _
      (L.homologyIsCokernel n ↑(n + 1) (by simp)) (h _ (by lia)).isZero_homology
    exact ⟨ShortComplex.exact_of_f_is_kernel _ (isKernelOfComp _ _ (L.cyclesIsKernel n ↑(n + 1)
      (by simp)) _ (L.toCycles_i _ _))⟩
  exact isGradedComplex_of_natSteps (fun p hp ↦ D.map_isZero (h₀ p hp))
    (fun n ↦ D.obj (L.cycles n)) (fun n ↦ D.map (L.iCycles n))
    (fun n ↦ D.map (L.toCycles n ↑(n + 1))) (fun n ↦ (hS n).singleδ)
    (fun n ↦ (hS n).singleTriangle_distinguished)
    (fun n ↦ (D.map_comp _ _).symm.trans (congrArg D.map (L.toCycles_i _ _))) s
    fun n hn ↦ D.map_isZero (.of_mono (L.iCycles n) (hs n (by lia)))

/-- **The chromatographic complex** of a finite filtration is a complex of graded pieces of the
filtered object. -/
theorem isGradedComplex_chromatographicComplex (W : Triangulated.SpectralObject C EInt) {a b : ℤ}
    (ha : ∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt))))
    (hb : ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) :
    IsGradedComplex (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤))
      (Supplements.WebsterWilliamson.chromatographicComplex W) :=
  SpectralObject.isGradedComplex_gradedComplex W ha hb

end

end WebsterWilliamson.GradedComplex.Sanity
