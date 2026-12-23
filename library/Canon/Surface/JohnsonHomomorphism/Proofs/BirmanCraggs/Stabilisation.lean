/-
Spin words carried from the first handles to a larger genus.
-/
import Canon.Lemmas.StableMappingClass.Torelli.FirstHandles
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.StandardStabiliser
import Canon.Lemmas.StableMappingClass.Twists.SeedWords
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinWord

/-!
# Spin words on the first handles

Extension along the first handles carries the first twist to the first twist and the classes of
curves to the same classes.  A spin word for the form restricted to the first handles goes to one
of the same residue.

## Main definitions

* `firstIdx`, `restrictForm`: the basis vectors of the first handles and the form on them.

## Main results

* `spinValues_ext`: values are kept by the extension.
-/

open Matrix
open Surface.Johnson (wordStabilizer expo)

noncomputable section

namespace StableMappingClass.BirmanCraggs

open StableMappingClass.Torelli (HandleFree)

variable {k g : ℕ} (hk : k ≤ g)

/-- The basis vectors of the first handles. -/
def firstIdx : Idx k → Idx g := Sum.map (Handles.firstHandles hk) (Handles.firstHandles hk)

/-- The vectors of the first handles in homology. -/
def firstIncl : Matrix (Idx g) (Idx k) ℤ :=
  (1 : Matrix (Idx g) (Idx g) ℤ).submatrix id (firstIdx hk)

/-- The form on the first handles. -/
def restrictForm (S : Matrix (Idx g) (Idx g) ℤ) : Matrix (Idx k) (Idx k) ℤ :=
  S.submatrix (firstIdx hk) (firstIdx hk)

/-- The form on the first handles as a product. -/
theorem restrictForm_eq (S : Matrix (Idx g) (Idx g) ℤ) :
    (firstIncl hk)ᵀ * S * firstIncl hk = restrictForm hk S := by
  ext x y
  simp [firstIncl, restrictForm, Matrix.mul_apply, Matrix.one_apply]

/-- The form on the first handles is a Seifert form. -/
theorem IsSeifertForm.restrictForm {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S) :
    IsSeifertForm (restrictForm hk S) := by
  ext x y
  have h := congrFun (congrFun hS (firstIdx hk x)) (firstIdx hk y)
  rcases x with i | i <;> rcases y with j | j <;>
    simpa [BirmanCraggs.restrictForm, firstIdx, Matrix.J, Matrix.one_apply] using h

/-- The value of the restricted form. -/
theorem qval_restrictForm (S : Matrix (Idx g) (Idx g) ℤ) (v : Idx k → ℤ) :
    qval (restrictForm hk S) v = qval S (firstIncl hk *ᵥ v) := by
  rw [qval, qval, ← restrictForm_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose]

/-- The exponents of an included word. -/
theorem expo_incl (a : HandleFree k) :
    (fun x => expo (Handles.incl (Handles.firstHandles hk) a) x) =
      firstIncl hk *ᵥ fun y => expo a y := by
  rw [Unimodular.expo_incl]
  induction expo a using Finsupp.induction_linear with
  | zero => ext x; simp [Matrix.mulVec, dotProduct]
  | add u v hu hv =>
    ext x
    have hu' := congrFun hu x
    have hv' := congrFun hv x
    simp only [map_add, Finsupp.add_apply, Matrix.mulVec, dotProduct, mul_add,
      Finset.sum_add_distrib] at hu' hv' ⊢
    rw [hu', hv']
  | single y n =>
    ext x
    simp [Unimodular.inclVec_single, firstIncl, firstIdx, Matrix.mulVec, dotProduct,
      Finsupp.single_apply, Matrix.one_apply, eq_comm]

variable [NeZero k] [NeZero g]

/-- The first twist extends to the first twist. -/
theorem ext_baseTwist : Handles.ext (Handles.firstHandles hk) (baseTwist k) = baseTwist g := by
  have hg : 0 < g := NeZero.pos g
  have hk' : 0 < k := NeZero.pos k
  refine Torelli.eq_ext_firstHandles hk (fun i hi => ?_) fun i hi hki => ?_
  · obtain ⟨hA, hB⟩ := Twists.chainTwist_zero_aGen (g := g) hg i
    obtain ⟨hA', hB'⟩ := Twists.chainTwist_zero_aGen (g := k) hk' i
    change _ = Handles.incl _ ((baseTwist k) (Torelli.handleA k i)) ∧
      _ = Handles.incl _ ((baseTwist k) (Torelli.handleB k i))
    simp only [baseTwist, hA, hB, hA', hB']
    refine ⟨((Torelli.incl_firstHandles_handle hk hi).1).symm, ?_⟩
    split_ifs
    · rw [map_mul, map_inv]
      exact congrArg₂ (fun a b => a * b⁻¹) (Torelli.incl_firstHandles_handle hk hk').2.symm
        (Torelli.incl_firstHandles_handle hk hk').1.symm
    · exact ((Torelli.incl_firstHandles_handle hk hi).2).symm
  · obtain ⟨hA, hB⟩ := Twists.chainTwist_zero_aGen (g := g) hg i
    rw [if_neg (by omega)] at hB
    exact ⟨hA, hB⟩

/-- The class of an extended conjugator. -/
theorem classOf_ext (h : MulAut (HandleFree k)) :
    classOf (Handles.ext (Handles.firstHandles hk) h) = firstIncl hk *ᵥ classOf h := by
  have e : (Sum.inl 0 : Idx g) = Sum.map (Handles.firstHandles hk) (Handles.firstHandles hk)
      (Sum.inl 0) := congrArg Sum.inl (Fin.ext (by simp [Handles.firstHandles]))
  have e' : (fun y => classOf h y) = fun y => expo (h (FreeGroup.of (Sum.inl 0))) y := by
    ext y
    simp [classOf, baseClass, actMatrix_apply]
  ext x
  rw [classOf, baseClass, Matrix.mulVec_single_one, Matrix.col_apply, actMatrix_apply, e,
    Handles.ext_apply, Handles.extHom_of_map]
  have := congrFun (expo_incl hk (h (FreeGroup.of (Sum.inl 0)))) x
  simp only [Surface.Johnson.expo_mul, Surface.Johnson.expo_inv, Finsupp.add_apply,
    Finsupp.neg_apply, MulEquiv.coe_toMonoidHom]
  rw [this, show classOf h = _ from e']
  ring

/-- **Values are kept by the extension along the first handles.** -/
theorem spinValues_ext {S : Matrix (Idx g) (Idx g) ℤ} {x : MulAut (HandleFree k)} {c : ZMod 2}
    (hx : (x, c) ∈ spinValues (restrictForm hk S)) :
    (Handles.ext (Handles.firstHandles hk) x, c) ∈ spinValues S := by
  obtain ⟨w, hw, hwx, hwc⟩ := hx
  dsimp only at hwx hwc
  set f := fun l : MulAut (HandleFree k) × ℤˣ => (Handles.ext (Handles.firstHandles hk) l.1, l.2)
  refine ⟨w.map f, fun l hl => ?_, ?_, ?_⟩
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨Handles.ext_mem_wordStabilizer _ (hw l' hl').1,
      by rw [classOf_ext, ← qval_restrictForm]; exact (hw l' hl').2⟩
  · dsimp only
    rw [← hwx, wordAut, wordAut, map_list_prod, List.map_reverse, List.map_map, List.map_map]
    refine congrArg (fun l : List (MulAut (HandleFree g)) => l.reverse.prod)
      (List.map_congr_left fun l _ => ?_)
    simp [f, letterAut, map_zpow, ext_baseTwist]
  · rw [← hwc]
    refine (residue_congr (S := S) (w := w.map f) (List.length_map _).symm
      (C := firstIncl hk * classMatrix w) (ε := signs w) (fun y j => ?_) fun j => ?_).symm.trans ?_
    · simp only [classMatrix, Matrix.of_apply, Fin.getElem_fin, List.getElem_map, Fin.val_cast, f,
        classOf_ext]
      rfl
    · simp [signs, f]
    · simp [residue, wordResidue, wordMatrix, ← restrictForm_eq hk, transpose_mul,
        Matrix.mul_assoc]

end StableMappingClass.BirmanCraggs
