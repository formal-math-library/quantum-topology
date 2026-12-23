/-
Words of twists that preserve a quadratic form on the homology of the free model.
-/
import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Lemmas.StableMappingClass.Twists.Chain
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.BaseTwist
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.WordMatrix

/-!
# Spin words

In the stabiliser of the surface word every twist about a non-separating curve is a conjugate
`h t h⁻¹` of the first twist `t` of the chain, about a curve of class `h a₀`.  A Seifert form `S`
gives the quadratic function `v ↦ vᵀ S v mod 2`; a spin word for it is a word of such twists whose
classes all have the value one.  Such a word has an even linking matrix, and when it acts trivially
on homology its residue is a homomorphism.

## Main definitions

* `letterAut`, `wordAut`: the automorphisms of a letter and of a word, the first applied first.
* `residue S w`: an eighth of the signature of the linking matrix modulo two.
* `IsSpinWord S w`: the letters are twists on classes of value one.
* `spinValues S`: the pairs of a product and the residue of a spin word with that product.

## Main results

* `spinValues_mul`: additivity for products in the kernel of the action.
* `spinValues_conj`: naturality.
-/

open Matrix
open Surface (surfaceRelator)
open StableMappingClass.Torelli (HandleFree)
open Surface.Johnson (Homology wordStabilizer expo form form_single)

noncomputable section

namespace StableMappingClass.BirmanCraggs

variable {g : ℕ}

/-- The indices of the standard basis of homology. -/
abbrev Idx (g : ℕ) := Fin g ⊕ Fin g

variable (g) in
/-- The matrix of the action on exponent vectors. -/
def actMatrix : MulAut (HandleFree g) →* Matrix (Idx g) (Idx g) ℤ where
  toFun α := LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne (Johnson.homAction g α).toLinearMap
  map_one' := by
    rw [map_one]
    exact LinearMap.toMatrixAlgEquiv_id _
  map_mul' α β := by
    rw [map_mul]
    exact LinearMap.toMatrixAlgEquiv_comp _ _ _

/-- The columns are the exponent vectors of the images. -/
theorem actMatrix_apply (α : MulAut (HandleFree g)) (x y : Idx g) :
    actMatrix g α x y = expo (α (FreeGroup.of y)) x := by
  simp [actMatrix, LinearMap.toMatrixAlgEquiv_apply, ← Johnson.homAction_expo]

/-- The word Torelli group acts trivially. -/
theorem actMatrix_eq_one {α : MulAut (HandleFree g)} (hα : α ∈ Johnson.wordTorelli g) :
    actMatrix g α = 1 := by
  ext x y
  rw [actMatrix_apply, (Johnson.mem_wordTorelli_iff.1 hα).2, Surface.Johnson.expo_of]
  simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

/-- An element of the stabiliser of the word preserves the intersection matrix. -/
theorem transpose_actMatrix_mul_J {α : MulAut (HandleFree g)} (hα : α ∈ wordStabilizer g) :
    (actMatrix g α)ᵀ * Matrix.J (Fin g) ℤ * actMatrix g α = Matrix.J (Fin g) ℤ := by
  have h := Johnson.form_linMap α.toMonoidHom hα
  ext x y
  have e : ∀ z : Idx g, FreeGroup.linMap α.toMonoidHom (Finsupp.single z 1) =
      ∑ p, actMatrix g α p z • Finsupp.single p (1 : ℤ) := fun z => by
    classical
    ext r
    rw [Surface.Johnson.linMap_single]
    simp [actMatrix_apply]
  have h' := h (Finsupp.single x 1) (Finsupp.single y 1)
  simp only [e, form_single, map_sum, map_zsmul, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] at h'
  rw [← h', Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- A Seifert form of the standard intersection pairing, `a i · b i = 1`. -/
def IsSeifertForm (S : Matrix (Idx g) (Idx g) ℤ) : Prop := S - Sᵀ = -Matrix.J (Fin g) ℤ

/-- The value modulo two of the quadratic function of a Seifert form. -/
def qval (S : Matrix (Idx g) (Idx g) ℤ) (v : Idx g → ℤ) : ZMod 2 := ((v ⬝ᵥ S *ᵥ v : ℤ) : ZMod 2)

/-- The Seifert form read through an automorphism. -/
def pullForm (S : Matrix (Idx g) (Idx g) ℤ) (α : MulAut (HandleFree g)) :
    Matrix (Idx g) (Idx g) ℤ :=
  (actMatrix g α)ᵀ * S * actMatrix g α

/-- A Seifert form read through the stabiliser is a Seifert form. -/
theorem IsSeifertForm.pullForm {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S)
    {α : MulAut (HandleFree g)} (hα : α ∈ wordStabilizer g) : IsSeifertForm (pullForm S α) := by
  unfold IsSeifertForm BirmanCraggs.pullForm at *
  rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, ← Matrix.sub_mul,
    ← Matrix.mul_sub, hS, Matrix.mul_neg, Matrix.neg_mul, transpose_actMatrix_mul_J hα]

/-- The quadratic function read through an automorphism. -/
theorem qval_pullForm (S : Matrix (Idx g) (Idx g) ℤ) (α : MulAut (HandleFree g)) (v : Idx g → ℤ) :
    qval (pullForm S α) v = qval S (actMatrix g α *ᵥ v) := by
  rw [qval, qval, pullForm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose]

variable [NeZero g]

/-- The first generator `a 0`, as a vector. -/
def baseClass (g : ℕ) [NeZero g] : Idx g → ℤ := Pi.single (.inl 0) 1

/-- The twist about `a 0` sends `b 0` to `b 0 a 0⁻¹` and fixes the other generators. -/
theorem baseTwist_of (x : Idx g) : baseTwist g (FreeGroup.of x) =
    if x = .inr 0 then Surface.Johnson.genB 0 * (Surface.Johnson.genA 0)⁻¹
      else FreeGroup.of x := by
  have h := Twists.chainTwist_even (0 : Fin g) x
  rwa [Fin.val_zero, Nat.mul_zero] at h

/-- The class of the curve of the conjugate of the twist by `h`. -/
def classOf (h : MulAut (HandleFree g)) : Idx g → ℤ := actMatrix g h *ᵥ baseClass g

/-- The twist of a letter, with its sign. -/
def letterAut (l : MulAut (HandleFree g) × ℤˣ) : MulAut (HandleFree g) :=
  l.1 * baseTwist g ^ (l.2 : ℤ) * l.1⁻¹

/-- The composite of a word, the first letter applied first. -/
def wordAut (w : List (MulAut (HandleFree g) × ℤˣ)) : MulAut (HandleFree g) :=
  (w.map letterAut).reverse.prod

/-- The classes of the letters of a word, as columns. -/
def classMatrix (w : List (MulAut (HandleFree g) × ℤˣ)) : Matrix (Idx g) (Fin w.length) ℤ :=
  Matrix.of fun x j => classOf w[j].1 x

/-- The signs of the letters of a word. -/
def signs (w : List (MulAut (HandleFree g) × ℤˣ)) : Fin w.length → ℤˣ := fun j => w[j].2

/-- An eighth of the signature of the linking matrix of a word, modulo two. -/
def residue (S : Matrix (Idx g) (Idx g) ℤ) (w : List (MulAut (HandleFree g) × ℤˣ)) : ZMod 2 :=
  wordResidue S (classMatrix w) (signs w)

/-- The letters are twists, in the stabiliser, about classes of value one. -/
def IsSpinWord (S : Matrix (Idx g) (Idx g) ℤ) (w : List (MulAut (HandleFree g) × ℤˣ)) : Prop :=
  ∀ l ∈ w, l.1 ∈ wordStabilizer g ∧ qval S (classOf l.1) = 1

/-- The pairs of an automorphism and the residue of a spin word whose product it is. -/
def spinValues (S : Matrix (Idx g) (Idx g) ℤ) : Set (MulAut (HandleFree g) × ZMod 2) :=
  {p | ∃ w, IsSpinWord S w ∧ wordAut w = p.1 ∧ residue S w = p.2}

/-- The base twist on homology is the transvection of its class. -/
theorem actMatrix_baseTwist_zpow (e : ℤˣ) :
    actMatrix g (baseTwist g ^ (e : ℤ)) =
      1 - (e : ℤ) • vecMulVec (baseClass g) (baseClass g ᵥ* -Matrix.J (Fin g) ℤ) := by
  set K := vecMulVec (baseClass g) (baseClass g ᵥ* -Matrix.J (Fin g) ℤ)
  have h1 : actMatrix g (baseTwist g) = 1 - K := by
    classical
    ext x y
    rw [actMatrix_apply, baseTwist_of]
    rcases y with j | j <;> rcases x with i | i <;>
      simp [K, vecMulVec_apply, baseClass, Matrix.neg_apply, Matrix.J,
        Matrix.one_apply, Pi.single_apply, Finsupp.single_apply] <;> split_ifs <;>
      simp_all [eq_comm]
  have hK : K * K = 0 := by
    have h0 : baseClass g ᵥ* -Matrix.J (Fin g) ℤ ⬝ᵥ baseClass g = 0 := by
      simp [baseClass, Matrix.J]
    simp [K, Matrix.vecMulVec_mul_vecMulVec, h0]
  rcases Int.units_eq_one_or e with rfl | rfl
  · simp [h1]
  · have h2 : (1 - K) * (1 + K) = 1 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hK]; abel
    have h3 : actMatrix g (baseTwist g)⁻¹ * actMatrix g (baseTwist g) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [h1] at h3
    have := Matrix.mul_assoc (actMatrix g (baseTwist g)⁻¹) (1 - K) (1 + K)
    rw [h3, h2, Matrix.one_mul, Matrix.mul_one] at this
    simp [← this]

/-- A letter on homology is the transvection of its class. -/
theorem actMatrix_letterAut {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S)
    {w : List (MulAut (HandleFree g) × ℤˣ)} {i : Fin w.length} (h : w[i].1 ∈ wordStabilizer g) :
    actMatrix g (letterAut w[i]) = letterMatrix S (classMatrix w) (signs w) i := by
  set H := actMatrix g w[i].1
  set J := -Matrix.J (Fin g) ℤ
  have hJ : Hᵀ * J * H = J := by
    rw [Matrix.mul_neg, Matrix.neg_mul]
    exact congrArg Neg.neg (transpose_actMatrix_mul_J h)
  have hinv : H * actMatrix g w[i].1⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [letterAut, map_mul, map_mul, actMatrix_baseTwist_zpow, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, hinv, letterMatrix, hS, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have e : (fun a => classMatrix w a i) = H *ᵥ baseClass g := rfl
  rw [e, Matrix.vecMul_vecMul]
  congr 3
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
  congr 1
  calc J * actMatrix g w[i].1⁻¹ = Hᵀ * J * H * actMatrix g w[i].1⁻¹ := by rw [hJ]
    _ = Hᵀ * J := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- A word whose product acts trivially is closed. -/
theorem isClosedWord_of_actMatrix {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S)
    {w : List (MulAut (HandleFree g) × ℤˣ)} (hw : ∀ l ∈ w, l.1 ∈ wordStabilizer g)
    (h1 : actMatrix g (wordAut w) = 1) : IsClosedWord S (classMatrix w) (signs w) := by
  refine (isClosedWord_iff_wordProduct_eq_one _ _ _ ?_).2 ?_
  · rw [hS, Matrix.det_neg]
    exact (IsUnit.pow _ isUnit_one.neg).mul (Matrix.isUnit_det_J _ _)
  · rw [← h1, wordAut, map_list_prod, List.map_reverse, wordProduct, List.map_map]
    refine congrArg (fun l : List (Matrix (Idx g) (Idx g) ℤ) => l.reverse.prod)
      (List.ext_getElem ?_ fun j h₁ h₂ => ?_)
    · simp
    · simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
      exact (actMatrix_letterAut hS (i := ⟨j, by simpa using h₂⟩)
        (hw _ (List.getElem_mem _))).symm

/-- Words with the same classes and signs have the same residue. -/
theorem residue_congr {S : Matrix (Idx g) (Idx g) ℤ} {n : ℕ} {w : List (MulAut (HandleFree g) × ℤˣ)}
    (hn : n = w.length) {C : Matrix (Idx g) (Fin n) ℤ} {ε : Fin n → ℤˣ}
    (hC : ∀ x j, C x j = classMatrix w x (Fin.cast hn j))
    (hε : ∀ j, ε j = signs w (Fin.cast hn j)) : wordResidue S C ε = residue S w := by
  subst hn
  rw [residue, show C = classMatrix w from Matrix.ext hC, show ε = signs w from funext hε]

/-- The values of a form have their classes of odd self-pairing. -/
theorem IsSpinWord.odd {S : Matrix (Idx g) (Idx g) ℤ} {w : List (MulAut (HandleFree g) × ℤˣ)}
    (h : IsSpinWord S w) (i : Fin w.length) :
    Odd (((classMatrix w)ᵀ * S * classMatrix w) i i) := by
  rw [Matrix.mul_assoc]
  exact ZMod.intCast_eq_one_iff_odd.1 (h _ (List.getElem_mem i.2)).2

/-- The residue of a concatenation of words, the first closed. -/
theorem residue_append {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S)
    {w w' : List (MulAut (HandleFree g) × ℤˣ)} (hw : IsSpinWord S w)
    (h1 : actMatrix g (wordAut w) = 1) : residue S (w ++ w') = residue S w + residue S w' := by
  have hc := isClosedWord_of_actMatrix hS (fun l hl => (hw l hl).1) h1
  rw [show residue S w + residue S w' = _ from (hc.wordResidue_append hw.odd).symm]
  refine (residue_congr List.length_append.symm (fun x j => ?_) fun j => ?_).symm <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp [classMatrix, signs, List.getElem_append_left, List.getElem_append_right]

/-- The product of a concatenation. -/
theorem wordAut_append (w w' : List (MulAut (HandleFree g) × ℤˣ)) :
    wordAut (w ++ w') = wordAut w' * wordAut w := by
  simp [wordAut]

/-- The empty word. -/
theorem one_mem_spinValues (S : Matrix (Idx g) (Idx g) ℤ) :
    ((1, 0) : MulAut (HandleFree g) × ZMod 2) ∈ spinValues S := by
  refine ⟨[], by simp [IsSpinWord], rfl, ?_⟩
  have : Canon.IntegralForm.signature
      (wordMatrix S (classMatrix ([] : List _)) (signs [])) = 0 := by
    have hp := sigPos_le_finrank (Canon.IntegralForm.realForm
      (wordMatrix S (classMatrix ([] : List _)) (signs [])))
    have hn := sigPos_le_finrank (-Canon.IntegralForm.realForm
      (wordMatrix S (classMatrix ([] : List _)) (signs [])))
    simp at hp hn
    simp [Canon.IntegralForm.signature, hp, hn]
  simp [residue, wordResidue, this]

/-- **Additivity.**  Values of products in the kernel of the action add. -/
theorem spinValues_mul {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S)
    {x y : MulAut (HandleFree g)} {c d : ZMod 2} (hx : (x, c) ∈ spinValues S)
    (hy : (y, d) ∈ spinValues S) (hy1 : actMatrix g y = 1) : (x * y, c + d) ∈ spinValues S := by
  obtain ⟨w, hw, hwx, hwc⟩ := hx
  obtain ⟨w', hw', hwy, hwd⟩ := hy
  refine ⟨w' ++ w, fun l hl => ?_, ?_, ?_⟩
  · rcases List.mem_append.1 hl with h | h
    exacts [hw' l h, hw l h]
  · rw [wordAut_append, hwx, hwy]
  · dsimp at *
    rw [residue_append hS hw' (by rw [hwy, hy1]), hwd, hwc, add_comm]

/-- The word with every letter carried by `k`. -/
def conjWord (k : MulAut (HandleFree g)) (w : List (MulAut (HandleFree g) × ℤˣ)) :
    List (MulAut (HandleFree g) × ℤˣ) := w.map fun l => (k * l.1, l.2)

/-- The product of a carried word is conjugate. -/
theorem wordAut_conjWord (k : MulAut (HandleFree g)) (w : List (MulAut (HandleFree g) × ℤˣ)) :
    wordAut (conjWord k w) = k * wordAut w * k⁻¹ := by
  induction w with
  | nil => simp [conjWord, wordAut]
  | cons l w ih =>
    have h : conjWord k (l :: w) = [(k * l.1, l.2)] ++ conjWord k w := rfl
    rw [h, wordAut_append, ih, show l :: w = [l] ++ w from rfl, wordAut_append]
    simp only [wordAut, List.map_cons, List.map_nil, List.reverse_singleton, List.prod_singleton,
      letterAut]
    group

/-- **Naturality.**  Carrying by `k` reads the form through `k`. -/
theorem spinValues_conj {S : Matrix (Idx g) (Idx g) ℤ} {k x : MulAut (HandleFree g)} {c : ZMod 2}
    (hk : k ∈ wordStabilizer g) (hx : (x, c) ∈ spinValues (pullForm S k)) :
    (k * x * k⁻¹, c) ∈ spinValues S := by
  obtain ⟨w, hw, hwx, hwc⟩ := hx
  refine ⟨conjWord k w, fun l hl => ?_, by rw [wordAut_conjWord, hwx], ?_⟩
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    refine ⟨mul_mem hk (hw l' hl').1, ?_⟩
    rw [← (hw l' hl').2, qval_pullForm, classOf, classOf, map_mul, ← mulVec_mulVec]
  · rw [← hwc]
    have hl : w.length = (conjWord k w).length := by simp [conjWord]
    refine (residue_congr (S := S) hl (C := actMatrix g k * classMatrix w) (ε := signs w)
      (fun y j => ?_) fun j => ?_).symm.trans ?_
    · simp only [classMatrix, conjWord, classOf, List.getElem_map, Fin.getElem_fin,
        map_mul, ← mulVec_mulVec]
      rfl
    · simp only [signs, conjWord, List.getElem_map, Fin.getElem_fin]
      rfl
    · simp [residue, wordResidue, wordMatrix, pullForm, transpose_mul, Matrix.mul_assoc]

end StableMappingClass.BirmanCraggs
