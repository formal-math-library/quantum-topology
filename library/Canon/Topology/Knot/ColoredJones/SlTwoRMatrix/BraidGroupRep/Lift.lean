import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.Cancel
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.FarCommutation

noncomputable section

namespace ColoredGenerator

open QuantumSlTwo

def wordEquiv {m : ℕ} : List (Fin (m - 1) × Bool) →
    (SlTwoBraidRep.ColoredTensor m ≃ₗ[RatFunc ℚ] SlTwoBraidRep.ColoredTensor m)
  | [] => LinearEquiv.refl (RatFunc ℚ) (SlTwoBraidRep.ColoredTensor m)
  | l :: w => (wordEquiv w).trans (genEquiv l.1 l.2)

theorem wordEquiv_of {m : ℕ} (w : List (Fin (m - 1) × Bool)) (c : Fin m → ℕ)
    (x : TensorRep (RatFunc ℚ) c) :
    wordEquiv w (DirectSum.of _ c x) =
      DirectSum.of _ (braidWordColoring c w) (braidWordRep c w x) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change genEquiv l.1 l.2 (wordEquiv w (DirectSum.of _ c x)) = _
    rw [ih, genEquiv_of]
    rfl

theorem wordEquiv_eq_of_matrixCoord {m : ℕ} {w₁ w₂ : List (Fin (m - 1) × Bool)}
    (hcol : ∀ c : Fin m → ℕ, braidWordColoring c w₁ = braidWordColoring c w₂)
    (hco : ∀ c : Fin m → ℕ, matrixCoord (RatFunc ℚ) (braidWordRep c w₁) =
      matrixCoord (RatFunc ℚ) (braidWordRep c w₂)) :
    wordEquiv w₁ = wordEquiv w₂ := by
  refine LinearEquiv.toLinearMap_injective
    (DirectSum.linearMap_ext (RatFunc ℚ) fun c => LinearMap.ext fun x => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, wordEquiv_of, wordEquiv_of]
  exact of_congr_heq (hcol c)
    (apply_heq (hcol c) (BraidWordCoordinates.heq_of_matrixCoord (hcol c) (hco c)) x)

theorem wordEquiv_cancel {m : ℕ} (i : Fin (m - 1)) (ε : Bool) :
    wordEquiv [(i, ε), (i, !ε)] = wordEquiv [] :=
  wordEquiv_eq_of_matrixCoord (fun c => comp_strandSwap_strandSwap c i)
    (fun c => GeneratorCancel.generatorCancel m c i ε)

end ColoredGenerator


noncomputable section

namespace ColoredGenerator

open QuantumSlTwo

theorem swap_braid {m : ℕ} (l r t : Fin m) (hlr : l ≠ r) (hrt : r ≠ t) (hlt : l ≠ t)
    (k : Fin m) :
    Equiv.swap l r (Equiv.swap r t (Equiv.swap l r k)) =
      Equiv.swap r t (Equiv.swap l r (Equiv.swap r t k)) := by
  by_cases h1 : k = l
  · rw [h1]
    simp [Equiv.swap_apply_def, hlr, hlt, hrt.symm, hlt.symm]
  · by_cases h2 : k = r
    · rw [h2]
      simp [Equiv.swap_apply_def, hlr, hlt, hrt.symm, hlt.symm]
    · by_cases h3 : k = t
      · rw [h3]
        simp [Equiv.swap_apply_def, hlr, hlt, hrt.symm, hlt.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h2 h3,
          Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h2 h3]

theorem braidWordColoring_braidRel {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1))
    (hj : (j : ℕ) = i + 1) :
    braidWordColoring c [(i, true), (j, true), (i, true)] =
      braidWordColoring c [(j, true), (i, true), (j, true)] := by
  obtain ⟨jv, hjlt⟩ := j
  change jv = (i : ℕ) + 1 at hj
  subst hj
  funext k
  have hi := i.isLt
  let l : Fin m := ⟨i, by omega⟩
  let r : Fin m := ⟨i + 1, by omega⟩
  let t : Fin m := ⟨i + 1 + 1, by omega⟩
  have hlr : l ≠ r := fun h => absurd (congrArg Fin.val h) (by show ¬ ((i : ℕ) = i + 1); omega)
  have hrt : r ≠ t := fun h =>
    absurd (congrArg Fin.val h) (by show ¬ ((i : ℕ) + 1 = i + 1 + 1); omega)
  have hlt : l ≠ t := fun h =>
    absurd (congrArg Fin.val h) (by show ¬ ((i : ℕ) = i + 1 + 1); omega)
  exact congrArg c (swap_braid l r t hlr hrt hlt k)

theorem wordEquiv_braidRel (hBR : SlTwoBraidRep.GeneratorBraidRelStatement) {m : ℕ}
    (i j : Fin (m - 1)) (hj : (j : ℕ) = i + 1) :
    wordEquiv [(i, true), (j, true), (i, true)] = wordEquiv [(j, true), (i, true), (j, true)] :=
  wordEquiv_eq_of_matrixCoord (fun c => braidWordColoring_braidRel c i j hj)
    (fun c => hBR m c i j hj)

theorem swap_comm_apply {m : ℕ} (l r l' r' : Fin m) (h1 : l ≠ l') (h2 : l ≠ r') (h3 : r ≠ l')
    (h4 : r ≠ r') (k : Fin m) :
    Equiv.swap l r (Equiv.swap l' r' k) = Equiv.swap l' r' (Equiv.swap l r k) := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem braidWordColoring_farComm {m : ℕ} (c : Fin m → ℕ) (i j : Fin (m - 1))
    (hij : (i : ℕ) + 2 ≤ j) :
    braidWordColoring c [(i, true), (j, true)] = braidWordColoring c [(j, true), (i, true)] := by
  funext k
  change c (strandSwap j (strandSwap i k)) = c (strandSwap i (strandSwap j k))
  have hi := i.isLt
  have hj := j.isLt
  refine congrArg c (swap_comm_apply (⟨j, by omega⟩ : Fin m) ⟨j + 1, by omega⟩
    ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ?_ ?_ ?_ ?_ k)
  all_goals exact fun h => absurd (congrArg Fin.val h) (by simp; omega)

end ColoredGenerator


noncomputable section

namespace ColoredBraidLift

open QuantumSlTwo SlTwoBraidRep ColoredGenerator

theorem wordBraid_eq {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    SlTwoBraidRep.wordBraid w = SlTwoBraidRep.wordBraid w := rfl

theorem wordEquiv_farComm {m : ℕ} (i j : Fin (m - 1)) (hij : (i : ℕ) + 2 ≤ j) :
    wordEquiv [(i, true), (j, true)] = wordEquiv [(j, true), (i, true)] :=
  wordEquiv_eq_of_matrixCoord (fun c => braidWordColoring_farComm c i j hij)
    (fun c => GeneratorFarComm.farComm m c i j hij)

def gen (m : ℕ) (i : Fin (m - 1)) : ColoredTensor m ≃ₗ[RatFunc ℚ] ColoredTensor m :=
  genEquiv i true

theorem wordEquiv_two {m : ℕ} (i j : Fin (m - 1)) :
    wordEquiv [(i, true), (j, true)] = gen m i * gen m j := by
  simp only [wordEquiv, LinearEquiv.refl_trans, LinearEquiv.mul_eq_trans, gen]

theorem wordEquiv_three {m : ℕ} (i j k : Fin (m - 1)) :
    wordEquiv [(i, true), (j, true), (k, true)] = gen m i * (gen m j * gen m k) := by
  simp only [wordEquiv, LinearEquiv.refl_trans, LinearEquiv.mul_eq_trans, gen]

theorem gen_far {m : ℕ} (i j : Fin (m - 1)) (hij : (i : ℕ) + 2 ≤ j) :
    gen m i * gen m j = gen m j * gen m i := by
  rw [← wordEquiv_two, ← wordEquiv_two]
  exact wordEquiv_farComm i j hij

theorem gen_braid (hBR : GeneratorBraidRelStatement) {m : ℕ} (i j : Fin (m - 1))
    (hj : (j : ℕ) = i + 1) :
    gen m i * (gen m j * gen m i) = gen m j * (gen m i * gen m j) := by
  rw [← wordEquiv_three, ← wordEquiv_three]
  exact wordEquiv_braidRel hBR i j hj

theorem gen_relators (hBR : GeneratorBraidRelStatement) (m : ℕ) :
    ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, FreeGroup.lift (gen m) r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv,
    mul_inv_eq_one]
  simp only [map_list_prod, List.map_map, Function.comp_def, FreeGroup.lift_apply_of]
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.A (m - 1)).symmetric j i]
  by_cases hij : i = j
  · subst hij; rfl
  have hij' : i.val ≠ j.val := fun h : i.val = j.val => hij (Fin.ext h)
  by_cases hadj : j.val + 1 = i.val ∨ i.val + 1 = j.val
  · have hm : CoxeterMatrix.A (m - 1) i j = 3 := by
      show (if i = j then 1 else _) = 3
      rw [if_neg hij, if_pos hadj]
    rw [hm]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.cons_append, List.nil_append, List.concat_eq_append, CoxeterSystem.alternatingWord]
    rcases hadj with h | h
    · exact gen_braid hBR j i h.symm
    · exact (gen_braid hBR i j h.symm).symm
  · have hm : CoxeterMatrix.A (m - 1) i j = 2 := by
      show (if i = j then 1 else _) = 2
      rw [if_neg hij, if_neg hadj]
    rw [hm]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      List.cons_append, List.nil_append, List.concat_eq_append, CoxeterSystem.alternatingWord]
    by_cases hlt : i.val < j.val
    · have h2 : (i : ℕ) + 2 ≤ j := by omega
      exact gen_far i j h2
    · have h2 : (j : ℕ) + 2 ≤ i := by omega
      exact (gen_far j i h2).symm

def toHomOf (m : ℕ)
    (h : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, FreeGroup.lift (gen m) r = 1) :
    BraidGroup m →* (ColoredTensor m ≃ₗ[RatFunc ℚ] ColoredTensor m) :=
  PresentedGroup.toGroup h

theorem toHomOf_sigma (m : ℕ)
    (h : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, FreeGroup.lift (gen m) r = 1)
    (i : Fin (m - 1)) : toHomOf m h (BraidGroup.sigma i) = gen m i :=
  PresentedGroup.toGroup.of h

theorem toHomOf_wordBraid (m : ℕ)
    (h : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, FreeGroup.lift (gen m) r = 1)
    (w : List (Fin (m - 1) × Bool)) : toHomOf m h (SlTwoBraidRep.wordBraid w) = wordEquiv w := by
  rw [wordBraid_eq]
  induction w with
  | nil =>
    rw [show SlTwoBraidRep.wordBraid ([] : List (Fin (m - 1) × Bool)) = 1 from rfl, map_one]
    exact LinearEquiv.ext fun _ => rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    rw [BraidWordColoring.wordBraid_cons, map_mul, ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, toHomOf_sigma]
      exact LinearEquiv.ext fun _ => rfl
    · simp only [↓reduceIte, toHomOf_sigma]
      exact LinearEquiv.ext fun _ => rfl

def repOf (m : ℕ)
    (h : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, FreeGroup.lift (gen m) r = 1) :
    ColoredBraidRep m where
  toHom := toHomOf m h
  map_wordBraid c w x := by
    rw [toHomOf_wordBraid]
    exact wordEquiv_of w c x

def coloredBraidRep (hBR : GeneratorBraidRelStatement) (m : ℕ) : ColoredBraidRep m :=
  repOf m (gen_relators hBR m)

theorem braidGroupRep_of_generatorBraidRel :
    GeneratorBraidRelStatement → BraidGroupRepStatement :=
  fun hBR m => ⟨coloredBraidRep hBR m⟩

theorem gen_relators_of_subsingleton (m : ℕ) (hm : ∀ i j : Fin (m - 1), i = j) :
    ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet, FreeGroup.lift (gen m) r = 1 := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  obtain rfl := hm i j
  simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, mul_inv_cancel, map_one]

def coloredBraidRepTwo : ColoredBraidRep 2 :=
  repOf 2 (gen_relators_of_subsingleton 2 fun i j =>
    Fin.ext (by have := i.isLt; have := j.isLt; omega))

end ColoredBraidLift
