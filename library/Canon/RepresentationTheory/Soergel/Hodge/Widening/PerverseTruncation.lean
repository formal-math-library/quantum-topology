import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

open CategoryTheory Limits

namespace CategoryTheory.PerverseDecomposition.TruncationWidening

abbrev CQ : Type 1 := CochainComplex (ModuleCat.{0} ℚ) ℤ

instance instHasFiniteBiproductsCQ : HasFiniteBiproducts CQ :=
  HasFiniteBiproducts.of_hasFiniteProducts

noncomputable abbrev qPt : CQ :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

def IsNarrow : ObjectProperty CQ := fun K ↦ ∀ n, n ≠ 0 → n ≠ -1 → IsZero (K.X n)

theorem qPt_isZero_X {n : ℤ} (hn : n ≠ 0) : IsZero (qPt.X n) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hn

theorem qPt_isNarrow : IsNarrow qPt := fun _ hn _ ↦ qPt_isZero_X hn

theorem qPt_shift_isNarrow : IsNarrow (qPt⟦(1 : ℤ)⟧) := fun n _ hn' ↦
  (qPt_isZero_X (show n + 1 ≠ 0 by omega)).of_iso
    (CochainComplex.shiftFunctorObjXIso qPt 1 n (n + 1) rfl)

theorem isZero_of_X (K : CQ) (h : ∀ n, IsZero (K.X n)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  exact HomologicalComplex.hom_ext _ _ fun n ↦ (h n).eq_of_src _ _

theorem isZero_X_of_biprod {K L : CQ} (n : ℤ) (h : IsZero ((K ⊞ L).X n)) :
    IsZero (K.X n) ∧ IsZero (L.X n) := by
  constructor
  · rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (K.X n) = (biprod.inl (X := K) (Y := L) ≫ biprod.fst).f n := by
      rw [biprod.inl_fst, HomologicalComplex.id_f]
    rw [this, HomologicalComplex.comp_f, h.eq_zero_of_tgt ((biprod.inl : K ⟶ K ⊞ L).f n),
      zero_comp]
  · rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (L.X n) = (biprod.inr (X := K) (Y := L) ≫ biprod.snd).f n := by
      rw [biprod.inr_snd, HomologicalComplex.id_f]
    rw [this, HomologicalComplex.comp_f, h.eq_zero_of_tgt ((biprod.inr : L ⟶ K ⊞ L).f n),
      zero_comp]

theorem indecomposable_qPt : Indecomposable qPt := by
  have hQ : Indecomposable (ModuleCat.of ℚ ℚ) := indecomposable_of_simple _
  have eQ : ModuleCat.of ℚ ℚ ≅ qPt.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).symm
  refine ⟨fun h ↦ ?_, fun Y Z e ↦ ?_⟩
  · have h0 : IsZero (qPt.X 0) := by
      rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.id_f, h.eq_of_src (𝟙 qPt) 0,
        HomologicalComplex.zero_f]
    exact hQ.1 (h0.of_iso eQ)
  have eX : ∀ n, qPt.X n ≅ (Y ⊞ Z).X n := fun n ↦ (HomologicalComplex.eval _ _ n).mapIso e
  have hn : ∀ n, n ≠ 0 → IsZero (Y.X n) ∧ IsZero (Z.X n) := fun n hn ↦
    isZero_X_of_biprod n ((qPt_isZero_X hn).of_iso (eX n).symm)
  have eB : (Y ⊞ Z).X 0 ≅ Y.X 0 ⊞ Z.X 0 := (HomologicalComplex.eval _ _ 0).mapBiprod Y Z
  have e0 : ModuleCat.of ℚ ℚ ≅ Y.X 0 ⊞ Z.X 0 := eQ ≪≫ eX 0 ≪≫ eB
  rcases hQ.2 _ _ e0 with h0 | h0
  · left
    exact isZero_of_X Y fun n ↦ if h : n = 0 then h ▸ h0 else (hn n h).1
  · right
    exact isZero_of_X Z fun n ↦ if h : n = 0 then h ▸ h0 else (hn n h).2

theorem indecomposable_shift {K : CQ} (hK : Indecomposable K) (n : ℤ) :
    Indecomposable (K⟦n⟧) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor CQ (-n))
  refine ⟨fun h ↦ hK.1 ?_, fun Y Z e ↦ ?_⟩
  · exact (Functor.map_isZero (shiftFunctor CQ (-n)) h).of_iso
      ((shiftFunctorCompIsoId CQ n (-n) (add_neg_cancel n)).app K).symm
  have e' : K ≅ Y⟦-n⟧ ⊞ Z⟦-n⟧ :=
    ((shiftFunctorCompIsoId CQ n (-n) (add_neg_cancel n)).app K).symm ≪≫
      (shiftFunctor CQ (-n)).mapIso e ≪≫ (shiftFunctor CQ (-n)).mapBiprod Y Z
  rcases hK.2 _ _ e' with h | h
  · left
    exact (Functor.map_isZero (shiftFunctor CQ n) h).of_iso
      ((shiftFunctorCompIsoId CQ (-n) n (neg_add_cancel n)).app Y).symm
  · right
    exact (Functor.map_isZero (shiftFunctor CQ n) h).of_iso
      ((shiftFunctorCompIsoId CQ (-n) n (neg_add_cancel n)).app Z).symm

theorem isZero_biproduct {J : Type} [IsEmpty J] (f : J → CQ) [HasBiproduct f] : IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j ↦ isEmptyElim j)

noncomputable def decompZero : PerverseDecomposition IsNarrow qPt where
  ι := Unit
  obj _ := qPt
  shift _ := 0
  indecomposable _ := indecomposable_qPt
  perverse _ := qPt_isNarrow
  iso := ((shiftFunctorZero CQ ℤ).app qPt).symm ≪≫
    (biproductUniqueIso fun _ : Unit ↦ qPt⟦(0 : ℤ)⟧).symm

noncomputable def decompShift : PerverseDecomposition IsNarrow qPt where
  ι := Unit
  obj _ := qPt⟦(1 : ℤ)⟧
  shift _ := -1
  indecomposable _ := indecomposable_shift indecomposable_qPt 1
  perverse _ := qPt_shift_isNarrow
  iso := ((shiftFunctorCompIsoId CQ (1 : ℤ) (-1) (by norm_num)).app qPt).symm ≪≫
    (biproductUniqueIso fun _ : Unit ↦ (qPt⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧).symm

theorem isIso_decompShift_truncGEπ : IsIso (decompShift.truncGEπ 1) := by
  have h : ∀ a, decompShift.shift a < 0 := fun _ ↦ show (-1 : ℤ) < 0 by norm_num
  have : IsIso (biproduct.toSubtype decompShift.summand
      fun a ↦ ¬ -((1 : ℤ) - 1) ≤ decompShift.shift a) :=
    ⟨⟨biproduct.fromSubtype _ _, by ext a; simp [h], biproduct.fromSubtype_toSubtype _ _⟩⟩
  unfold PerverseDecomposition.truncGEπ
  exact IsIso.comp_isIso' inferInstance this

theorem not_isZero_decompShift_truncGE : ¬ IsZero (decompShift.truncGE 1) := fun hz ↦
  have := isIso_decompShift_truncGEπ
  indecomposable_qPt.1 (hz.of_iso (asIso (decompShift.truncGEπ 1)))

theorem isZero_decompZero_truncGE : IsZero (decompZero.truncGE 1) :=
  haveI : IsEmpty {a // ¬ -((1 : ℤ) - 1) ≤ decompZero.shift a} :=
    ⟨fun a ↦ a.2 (show -((1 : ℤ) - 1) ≤ 0 by norm_num)⟩
  isZero_biproduct _

theorem truncGE_depends_on_decomposition :
    IsEmpty (decompShift.truncGE 1 ≅ decompZero.truncGE 1) :=
  ⟨fun e ↦ not_isZero_decompShift_truncGE (isZero_decompZero_truncGE.of_iso e)⟩

theorem isZero_decompZero_perverseCohomology : IsZero (decompZero.perverseCohomology 1) :=
  haveI : IsEmpty {a // decompZero.shift a = -1} :=
    ⟨fun a ↦ absurd a.2 (show (0 : ℤ) ≠ -1 by norm_num)⟩
  Functor.map_isZero _ (isZero_biproduct _)

theorem not_isZero_decompShift_perverseCohomology :
    ¬ IsZero (decompShift.perverseCohomology 1) := by
  have h : ∀ a, decompShift.shift a = -1 := fun _ ↦ rfl
  have : IsIso (biproduct.fromSubtype decompShift.summand fun a ↦ decompShift.shift a = -1) :=
    ⟨⟨biproduct.toSubtype _ _, biproduct.fromSubtype_toSubtype _ _, by ext a; simp [h]⟩⟩
  intro hz
  apply (indecomposable_shift indecomposable_qPt 1).1
  exact hz.of_iso ((shiftFunctor CQ (1 : ℤ)).mapIso (asIso (biproduct.fromSubtype
    decompShift.summand fun a ↦ decompShift.shift a = -1) ≪≫ decompShift.iso.symm)).symm

theorem not_hom_vanishing :
    ¬ ∀ P Q : CQ, IsNarrow P → IsNarrow Q → ∀ i : ℤ, i < 0 → ∀ f : P ⟶ Q⟦i⟧, f = 0 := by
  intro h
  let e := (shiftFunctorCompIsoId CQ (1 : ℤ) (-1) (by norm_num)).app qPt
  have h0 : e.inv = 0 :=
    h qPt (qPt⟦(1 : ℤ)⟧) qPt_isNarrow qPt_shift_isNarrow (-1) (by norm_num) e.inv
  have hid : 𝟙 qPt = e.inv ≫ e.hom := e.inv_hom_id.symm
  apply indecomposable_qPt.1
  rw [IsZero.iff_id_eq_zero, hid, h0, zero_comp]

end CategoryTheory.PerverseDecomposition.TruncationWidening
