/-
Spin words of the bounding pair map in genus three.
-/
import Canon.Lemmas.StableMappingClass.Torelli.SegmentMaps
import Canon.Other.Proofs.Lemmas.LinearAlgebra.EvenUnimodular
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.IsotropicWord
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinPrograms
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.SpinWord

/-!
# The bounding pair map in genus three as a product of spin twists

The programs checked by the kernel are read as words in the stabiliser.

## Main results

* `exists_spinValues_bpMap_three`: for every Seifert form the bounding pair map of genus one has
  a spin word.
* `spinValues_bpMap_three_zero`: unless the form is of Arf invariant one on the first handle and
  even on the class of the pair, the spin word has residue zero.
-/

open Matrix Surface.Johnson StableMappingClass.WordTable

noncomputable section

namespace StableMappingClass.BirmanCraggs.GenusThree

open StableMappingClass.Torelli (HandleFree)

/-- The pairs of tables of the twists, then those of the inverses. -/
def allPairs : List (TablePair 3) :=
  (twistTables.attach.map fun p =>
      { images := p.1.1, preimages := p.1.2
        length_images := (comp_twistTables p.1 p.2).2.2.1.le
        length_preimages := (comp_twistTables p.1 p.2).2.2.2.le
        images_preimages := (comp_twistTables p.1 p.2).1
        preimages_images := (comp_twistTables p.1 p.2).2.1 }) ++
    twistTables.attach.map fun p =>
      { images := p.1.2, preimages := p.1.1
        length_images := (comp_twistTables p.1 p.2).2.2.2.le
        length_preimages := (comp_twistTables p.1 p.2).2.2.1.le
        images_preimages := (comp_twistTables p.1 p.2).2.1
        preimages_images := (comp_twistTables p.1 p.2).1 }

/-- The automorphisms of the programs. -/
def allAuts : List (MulAut (HandleFree 3)) := allPairs.map TablePair.aut

/-- The tables of the pairs are the listed ones. -/
theorem map_images_allPairs : allPairs.map TablePair.images = allTables := by
  simp [allPairs, allTables, List.map_attach_eq_pmap, List.map_pmap, List.pmap_eq_map]

/-- The tables represent the automorphisms. -/
theorem represents_allAuts (i : ℕ) :
    Represents (gen 3) (allTables.getD i (idTable 6)) (allAuts.getD i 1).toMonoidHom := by
  rw [← map_images_allPairs, allAuts, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_map]
  cases allPairs[i]? with
  | none => exact represents_idTable fun j hj => gen_eq_one hj
  | some P => exact P.represents

/-- The automorphisms fix the word. -/
theorem allAuts_mem : ∀ φ ∈ allAuts, φ ∈ wordStabilizer 3 := by
  intro φ hφ
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hφ
  exact P.aut_mem (subst_allTables _ (map_images_allPairs ▸ List.mem_map_of_mem hP))

/-- The element of a program. -/
def progAut (l : List ℕ) : MulAut (HandleFree 3) := program allAuts l

/-- The table of a program represents its element. -/
theorem represents_tableOf (l : List ℕ) :
    Represents (gen 3) (tableOf l) (progAut l).toMonoidHom :=
  represents_programTable (fun _ hj => gen_eq_one hj) represents_allAuts l

/-- The first table is that of the base twist. -/
theorem represents_baseTwist :
    Represents (gen 3) ([[0], [2], [4], [6, 1], [8], [10]]) (baseTwist 3).toMonoidHom := by
  refine represents_of_forall (by simp) fun y => ?_
  rw [MulEquiv.coe_toMonoidHom, baseTwist_of]
  rcases y with i | i <;> fin_cases i <;> simp [index, gen, eval, letter]

/-- The first automorphism is the base twist, its inverse the eighth. -/
theorem allAuts_baseTwist :
    allAuts.getD 0 1 = baseTwist 3 ∧ allAuts.getD 8 1 = (baseTwist 3)⁻¹ := by
  have h0 : allAuts.getD 0 1 = baseTwist 3 :=
    Represents.eq closure_range_gen (represents_allAuts 0) represents_baseTwist
  refine ⟨h0, h0 ▸ ?_⟩
  exact Represents.eq closure_range_gen (represents_allAuts 8) (Represents.inv
    (fun _ hj => gen_eq_one hj) (represents_allAuts 0) (by decide +kernel))

/-- The letter of a program and a sign. -/
def toLetter (a : List ℕ × Bool) : MulAut (HandleFree 3) × ℤˣ :=
  (progAut a.1, if a.2 then 1 else -1)

/-- The program of a letter gives its twist. -/
theorem progAut_letterProgram {a : List ℕ × Bool}
    (h : comp (tableOf a.1) (tableOf (invProgram a.1)) = idTable 6) :
    progAut (letterProgram a) = letterAut (toLetter a) := by
  have hi : progAut (invProgram a.1) = (progAut a.1)⁻¹ :=
    Represents.eq closure_range_gen (represents_tableOf _)
      (Represents.inv (fun _ hj => gen_eq_one hj) (represents_tableOf _) h)
  simp only [progAut] at hi
  rw [letterProgram, progAut, program_append, program, hi, letterAut, toLetter]
  cases a.2 <;> simp [progAut, mul_assoc, List.getD_eq_getElem?_getD] <;>
    simp [← List.getD_eq_getElem?_getD, allAuts_baseTwist]

/-- The program of a word gives its product. -/
theorem wordAut_map_toLetter {w : List (List ℕ × Bool)}
    (h : ∀ a ∈ w, comp (tableOf a.1) (tableOf (invProgram a.1)) = idTable 6) :
    wordAut (w.map toLetter) = progAut (wordProgram w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have e : wordProgram (a :: w) = wordProgram w ++ letterProgram a := by simp [wordProgram]
    rw [e, progAut, program_append, ← progAut, ← progAut,
      progAut_letterProgram (h a List.mem_cons_self),
      ← ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    simp [wordAut]

/-- A listed class as a vector. -/
def vectorOf (v : List ℤ) : Idx 3 → ℤ := fun x => v.getD (index 3 x) 0

/-- The class of a letter is the listed one. -/
theorem classOf_toLetter (a : List ℕ × Bool) :
    classOf (toLetter a).1 = vectorOf (classList a.1) := by
  ext x
  rw [classOf, baseClass, Matrix.mulVec_single_one, Matrix.col_apply, actMatrix_apply]
  have e := represents_tableOf a.1 0
  rw [show gen 3 0 = FreeGroup.of (Sum.inl (0 : Fin 3)) from gen_index (Sum.inl (0 : Fin 3))] at e
  rw [show (toLetter a).1 (FreeGroup.of (Sum.inl 0)) = _ from e, expo_eval_apply, vectorOf,
    classList]
  rcases x with i | i <;> fin_cases i <;> simp [index]

/-- The values of a form on the generators, as a list of zeros and ones. -/
def bitsOf (S : Matrix (Idx 3) (Idx 3) ℤ) : List ℕ :=
  [(.inl 0 : Idx 3), .inl 1, .inl 2, .inr 0, .inr 1, .inr 2].map fun x => (S x x % 2).toNat

/-- The listed values are among all forms. -/
theorem bitsOf_mem (S : Matrix (Idx 3) (Idx 3) ℤ) : bitsOf S ∈ allForms := by
  let x : Fin 6 → Idx 3 := ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
  have h := mem_allForms fun i => ⟨(S (x i) (x i) % 2).toNat, by omega⟩
  simpa [bitsOf, x, List.ofFn_succ] using h

/-- The quadratic function from the values on the generators. -/
theorem qval_eq {g : ℕ} {S : Matrix (Idx g) (Idx g) ℤ} (hS : IsSeifertForm S) (v : Idx g → ℤ) :
    qval S v = ((∑ x, S x x * v x + ∑ i, v (.inl i) * v (.inr i) : ℤ) : ZMod 2) := by
  set K : Matrix (Idx g) (Idx g) ℤ := Matrix.fromBlocks 0 1 0 0
  set P : Matrix (Idx g) (Idx g) ℤ := S - (diagonal fun x => S x x) - K
  have hK : K - Kᵀ = -Matrix.J (Fin g) ℤ := by
    simp [K, Matrix.J, Matrix.fromBlocks_transpose, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add]
  have hP : P.IsSymm := by
    rw [Matrix.IsSymm, eq_comm, ← sub_eq_zero]
    simp only [P, transpose_sub, diagonal_transpose]
    calc _ = (S - Sᵀ) - (K - Kᵀ) := by abel
      _ = 0 := by rw [hS, hK, sub_self]
  have h0 : ((v ⬝ᵥ P *ᵥ v : ℤ) : ZMod 2) = 0 := by
    have h := Canon.IntegralForm.quadratic_eq_sum_diagonal (B := P.map (Int.cast : ℤ → ZMod 2))
      (hP.map _) fun x => (v x : ZMod 2)
    have hd : ∀ x, P x x = 0 := by rintro (i | i) <;> simp [P, K]
    simp only [Matrix.map_apply, hd, Int.cast_zero, zero_mul, Finset.sum_const_zero] at h
    rw [← h]
    simp [dotProduct, mulVec]
  have hs : v ⬝ᵥ S *ᵥ v = v ⬝ᵥ P *ᵥ v + (∑ x, S x x * v x * v x) +
      ∑ i, v (.inl i) * v (.inr i) := by
    have hdK : (∑ x, S x x * v x * v x) = v ⬝ᵥ (diagonal fun x => S x x) *ᵥ v := by
      simp only [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun x _ => by ring
    have hKv : (∑ i, v (.inl i) * v (.inr i)) = v ⬝ᵥ K *ᵥ v := by
      simp [K, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hdK, hKv, ← dotProduct_add, ← add_mulVec, ← dotProduct_add, ← add_mulVec]
    congr 2
    simp only [P]
    abel
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  rw [qval, hs]
  push_cast
  rw [h0, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, hsq]

/-- The value of a form on a listed class, by the kernel's formula. -/
theorem qval_vectorOf {S : Matrix (Idx 3) (Idx 3) ℤ} (hS : IsSeifertForm S) {v : List ℤ}
    (h : valueAt (bitsOf S) v = 1) : qval S (vectorOf v) = 1 := by
  have hb : ∀ a : ℤ, ((max (a % 2) 0 : ℤ) : ZMod 2) = (a : ZMod 2) := fun a => by
    rw [max_eq_left (Int.emod_nonneg a two_ne_zero)]
    exact ZMod.intCast_mod a 2
  have h' := congrArg (Nat.cast : ℕ → ZMod 2) h
  rw [valueAt, ZMod.natCast_mod, Nat.cast_one] at h'
  have habs : ∀ a : ℤ, ((a.natAbs : ℕ) : ZMod 2) = (a : ZMod 2) := fun a => by
    rcases Int.natAbs_eq a with e | e <;> conv_rhs => rw [e]
    · simp
    · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]; simp
  rw [habs] at h'
  rw [qval_eq hS, ← h']
  simp [vectorOf, bitsOf, index, Fin.sum_univ_three, Fintype.sum_sum_type, List.range_succ,
    hb]
  ring

/-- The intersection number of two listed classes. -/
theorem meet_vectorOf {S : Matrix (Idx 3) (Idx 3) ℤ} (hS : IsSeifertForm S) (u v : List ℤ) :
    vectorOf u ⬝ᵥ (S - Sᵀ) *ᵥ vectorOf v = meet u v := by
  rw [hS]
  simp [vectorOf, meet, index, dotProduct, mulVec, Matrix.J, Fintype.sum_sum_type,
    Fin.sum_univ_three, Matrix.one_apply, List.range_succ]
  ring

/-- The bounding pair map of genus three. -/
abbrev bp : MulAut (HandleFree 3) := (Torelli.bpMap 0 1 (by norm_num : 1 < 3)).1

/-- The table of the bounding pair map. -/
theorem represents_bpMap : Represents (gen 3) bpTable bp.toMonoidHom := by
  refine represents_of_forall (by simp [bpTable]) fun y => ?_
  have e0 := (Torelli.bpMap_mem (g := 3) (p := 0) (h := 1) (hh := by norm_num) (i := 0) le_rfl
    Nat.one_pos).1
  have e1 := (Torelli.bpMap_pivot (g := 3) (p := 0) (h := 1) (hh := by norm_num) (Nat.zero_le 1)).1
  have e2 := (Torelli.bpMap_out (g := 3) (p := 0) (h := 1) (hh := by norm_num) (i := 2)
    (by norm_num) (Or.inr (by norm_num))).1
  simp only [Torelli.pivotWord, Torelli.seg_single] at e0 e1
  rw [MulEquiv.coe_toMonoidHom]
  rcases y with i | i <;> fin_cases i <;>
    simp [Torelli.handleA, Torelli.handleB] at e0 e1 e2 <;>
    simp [bpTable, index, gen, eval, letter, e0, e1, e2, commutatorElement_def, mul_assoc]

/-- The bounding pair map acts trivially on homology. -/
theorem actMatrix_bp : actMatrix 3 bp = 1 := by
  ext x y
  have e := represents_bpMap (index 3 y)
  rw [gen_index, MulEquiv.coe_toMonoidHom] at e
  rw [actMatrix_apply, e]
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [bpTable, index, gen, eval, letter, expo_mul, expo_inv, expo_of]

/-- A checked word which is odd for a form is a spin word of the bounding pair map. -/
theorem isSpinWord_map_toLetter {S : Matrix (Idx 3) (Idx 3) ℤ} (hS : IsSeifertForm S)
    {w : List (List ℕ × Bool)} (hw : w ∈ isotropicWords ++ chainWords)
    (hodd : ∀ a ∈ w, valueAt (bitsOf S) (classList a.1) = 1) :
    IsSpinWord S (w.map toLetter) ∧ wordAut (w.map toLetter) = bp := by
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    refine ⟨program_mem allAuts_mem _, ?_⟩
    rw [classOf_toLetter]
    exact qval_vectorOf hS (hodd a ha)
  · rw [wordAut_map_toLetter (comp_invProgram w hw)]
    refine Represents.eq closure_range_gen (represents_tableOf _) ?_
    rcases List.mem_append.1 hw with h | h
    · rw [programTable_isotropicWords w h]; exact represents_bpMap
    · rw [programTable_chainWords w h]; exact represents_bpMap

/-- **Every form has a spin word of the bounding pair map.** -/
theorem exists_spinValues_bpMap_three {S : Matrix (Idx 3) (Idx 3) ℤ} (hS : IsSeifertForm S) :
    ∃ c, (bp, c) ∈ spinValues S := by
  obtain ⟨w, hw, hodd⟩ := (exists_word_odd _ (bitsOf_mem S)).1
  exact ⟨_, w.map toLetter, (isSpinWord_map_toLetter hS hw hodd).1,
    (isSpinWord_map_toLetter hS hw hodd).2, rfl⟩

/-- **Residue zero.**  Unless the form is even on the class of the pair and odd on the first
handle, the bounding pair map is an isotropic spin word, of residue zero. -/
theorem spinValues_bpMap_three_zero {S : Matrix (Idx 3) (Idx 3) ℤ} (hS : IsSeifertForm S)
    (h : qval S (Pi.single (.inr 1) 1) = 1 ∨
      qval S (Pi.single (.inl 0) 1) * qval S (Pi.single (.inr 0) 1) = 0) :
    (bp, 0) ∈ spinValues S := by
  have hq : ∀ x : Idx 3, qval S (Pi.single x 1) = ((S x x % 2).toNat : ZMod 2) := fun x => by
    have e : ((S x x % 2).toNat : ℤ) = S x x % 2 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)
    calc qval S (Pi.single x 1) = ((S x x : ℤ) : ZMod 2) := by simp [qval]
      _ = (((S x x % 2).toNat : ℤ) : ZMod 2) := by rw [e]; exact (ZMod.intCast_mod _ 2).symm
      _ = _ := Int.cast_natCast _
  have hb : ∀ x, (S x x % 2).toNat = 0 ∨ (S x x % 2).toNat = 1 := fun x => by omega
  obtain ⟨w, hw, hodd⟩ := (exists_word_odd _ (bitsOf_mem S)).2 (by
    rw [hq, hq, hq] at h
    simp only [bitsOf]
    rcases hb (.inl 0) with ha | ha <;> rcases hb (.inr 0) with hb' | hb' <;>
      rcases hb (.inr 1) with hc | hc <;> simp [ha, hb', hc] at h ⊢)
  have hw' : w ∈ isotropicWords ++ chainWords := List.mem_append_left _ hw
  have h' := isSpinWord_map_toLetter hS hw' hodd
  refine ⟨w.map toLetter, h'.1, h'.2, ?_⟩
  refine (isClosedWord_of_actMatrix hS (fun l hl => (h'.1 l hl).1)
    (by rw [h'.2, actMatrix_bp])).wordResidue_eq_zero ?_ ?_
  · ext i j
    have hc : ∀ k : Fin (w.map toLetter).length,
        (fun x => classMatrix (w.map toLetter) x k) =
          vectorOf (classList (w[k.1]'(by simpa using k.2)).1) := fun k => by
      show classOf (w.map toLetter)[k.1].1 = _
      rw [List.getElem_map, classOf_toLetter]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    show (fun x => classMatrix (w.map toLetter) x i) ⬝ᵥ
      (S - Sᵀ) *ᵥ (fun x => classMatrix (w.map toLetter) x j) = 0
    rw [hc, hc, meet_vectorOf hS,
      meet_isotropicWords w hw _ (List.getElem_mem _) _ (List.getElem_mem _)]
  · rw [← sum_signs_isotropicWords w hw,
      ← Fin.sum_univ_getElem (w.map fun a => if a.2 then (1 : ℤ) else -1)]
    refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
    simp [signs, toLetter, apply_ite]

end StableMappingClass.BirmanCraggs.GenusThree
