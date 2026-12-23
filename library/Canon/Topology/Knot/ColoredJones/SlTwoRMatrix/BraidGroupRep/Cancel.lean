import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.WordCoordinates
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.BraidingInverse

noncomputable section

namespace GeneratorCancel

open scoped TensorProduct

open QuantumSlTwo

theorem braiding_comp_toMatrix_apply (ε δ : Bool) (n₁ n₂ : ℕ) (a e : Fin n₁) (b f : Fin n₂) :
    LinearMap.toMatrix ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))
        ((weightBasis (RatFunc ℚ) n₁).tensorProduct (weightBasis _ n₂))
        (braiding ε n₂ n₁ ∘ₗ braiding δ n₁ n₂) (e, f) (a, b) =
      ∑ p : Fin n₂ × Fin n₁,
        braidingCoeff ε n₂ n₁ p.1 p.2 e f * braidingCoeff δ n₁ n₂ a b p.1 p.2 := by
  rw [LinearMap.toMatrix_comp _ ((weightBasis (RatFunc ℚ) n₂).tensorProduct (weightBasis _ n₁))]
  simp only [braiding, LinearMap.toMatrix_toLin, Matrix.mul_apply, Matrix.of_apply]

def PairCancel : Prop :=
  ∀ (ε : Bool) (n₁ n₂ : ℕ) (a e : Fin n₁) (b f : Fin n₂),
    ∑ p : Fin n₂ × Fin n₁,
        braidingCoeff ε n₂ n₁ p.1 p.2 e f * braidingCoeff (!ε) n₁ n₂ a b p.1 p.2 =
      if e = a ∧ f = b then 1 else 0

theorem pairCancel_of
    (hL : ∀ n₁ n₂ : ℕ, braiding false n₂ n₁ ∘ₗ braiding true n₁ n₂ = LinearMap.id)
    (hR : ∀ n₁ n₂ : ℕ, braiding true n₂ n₁ ∘ₗ braiding false n₁ n₂ = LinearMap.id) :
    PairCancel := by
  intro ε n₁ n₂ a e b f
  have h : braiding ε n₂ n₁ ∘ₗ braiding (!ε) n₁ n₂ = LinearMap.id := by
    cases ε
    · exact hL n₁ n₂
    · exact hR n₁ n₂
  rw [← braiding_comp_toMatrix_apply, h, LinearMap.toMatrix_id, Matrix.one_apply]
  simp only [Prod.mk.injEq]

theorem cancel_sum {m : ℕ} (c : Fin m → ℕ) (l r : Fin m) (hlr : l ≠ r) (ε : Bool)
    (H : PairCancel) (a b : Fin m → ℕ) :
    ∑ x : (∀ j, Fin ((c ∘ Equiv.swap l r) j)),
      (if (∀ j, (x j : ℕ) < (c ∘ Equiv.swap l r) j) ∧
          (∀ j, b j < ((c ∘ Equiv.swap l r) ∘ Equiv.swap l r) j) then
        (if ∀ j, j ≠ l → j ≠ r → b j = (x j : ℕ) then
          braidingCoeff ε ((c ∘ Equiv.swap l r) l) ((c ∘ Equiv.swap l r) r) (x l) (x r)
            (b l) (b r)
        else 0) else 0) *
      (if (∀ j, a j < c j) ∧ (∀ j, (x j : ℕ) < (c ∘ Equiv.swap l r) j) then
        (if ∀ j, j ≠ l → j ≠ r → (x j : ℕ) = a j then
          braidingCoeff (!ε) (c l) (c r) (a l) (a r) (x l) (x r)
        else 0) else 0) =
    if (∀ j, a j < c j) ∧ a = b then 1 else 0 := by
  have hsl : Equiv.swap l r l = r := Equiv.swap_apply_left l r
  have hsr : Equiv.swap l r r = l := Equiv.swap_apply_right l r
  have hsj : ∀ j, j ≠ l → j ≠ r → Equiv.swap l r j = j :=
    fun j h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have hcc : (c ∘ Equiv.swap l r) ∘ Equiv.swap l r = c :=
    funext fun j => by simp only [Function.comp_apply, Equiv.swap_apply_self]
  by_cases ha : ∀ j, a j < c j
  swap
  · rw [if_neg (fun h => ha h.1)]
    exact Finset.sum_eq_zero fun x _ => by simp only [ha, false_and, if_false, mul_zero]
  let e : Fin (c r) × Fin (c l) → ∀ j, Fin ((c ∘ Equiv.swap l r) j) := fun p j =>
    ⟨if j = l then p.1 else if j = r then p.2 else a j, by
      split_ifs with h1 h2
      · subst h1
        rw [Function.comp_apply, hsl]
        exact p.1.isLt
      · subst h2
        rw [Function.comp_apply, hsr]
        exact p.2.isLt
      · rw [Function.comp_apply, hsj j h1 h2]
        exact ha j⟩
  have he : Function.Injective e := by
    intro p q hpq
    have h1 := congrArg Fin.val (congrFun hpq l)
    have h2 := congrArg Fin.val (congrFun hpq r)
    simp only [e, if_true, hlr.symm, if_false] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  have hx2 : ∀ p j, j ≠ l → j ≠ r → (e p j : ℕ) = a j := by
    intro p j h1 h2
    simp only [e, h1, h2, if_false]
  have hxl : ∀ p : Fin (c r) × Fin (c l), (e p l : ℕ) = p.1 := by
    intro p
    simp only [e, if_true]
  have hxr : ∀ p : Fin (c r) × Fin (c l), (e p r : ℕ) = p.2 := by
    intro p
    simp only [e, hlr.symm, if_true, if_false]
  refine (Fintype.sum_of_injective e he _ _ ?_ fun _ => rfl).symm.trans ?_
  · intro x hx
    have hna : ¬ ∀ j, j ≠ l → j ≠ r → (x j : ℕ) = a j := by
      intro hxa
      apply hx
      refine ⟨(⟨x l, (x l).isLt.trans_eq (by rw [Function.comp_apply, hsl])⟩,
        ⟨x r, (x r).isLt.trans_eq (by rw [Function.comp_apply, hsr])⟩), ?_⟩
      funext j
      apply Fin.ext
      by_cases h1 : j = l
      · subst h1
        exact hxl _
      · by_cases h2 : j = r
        · subst h2
          exact hxr _
        · exact (hx2 _ j h1 h2).trans (hxa j h1 h2).symm
    simp only [hna, if_false, ite_self, mul_zero]
  · trans ∑ p : Fin (c r) × Fin (c l),
        if (∀ j, b j < c j) ∧ ∀ j, j ≠ l → j ≠ r → b j = a j then
          braidingCoeff ε (c r) (c l) p.1 p.2 (b l) (b r) *
            braidingCoeff (!ε) (c l) (c r) (a l) (a r) p.1 p.2
        else 0
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hx1 : ∀ j, (e p j : ℕ) < (c ∘ Equiv.swap l r) j := fun j => (e p j).isLt
      have hA : (∀ j, a j < c j) ∧ ∀ j, (e p j : ℕ) < (c ∘ Equiv.swap l r) j := ⟨ha, hx1⟩
      have hA' : ∀ j, j ≠ l → j ≠ r → (e p j : ℕ) = a j := hx2 p
      rw [if_pos hA, if_pos hA', hxl, hxr]
      have hcl : (c ∘ Equiv.swap l r) l = c r := by rw [Function.comp_apply, hsl]
      have hcr : (c ∘ Equiv.swap l r) r = c l := by rw [Function.comp_apply, hsr]
      rw [hcl, hcr]
      by_cases hB : (∀ j, b j < c j) ∧ ∀ j, j ≠ l → j ≠ r → b j = a j
      · have hC : (∀ j, (e p j : ℕ) < (c ∘ Equiv.swap l r) j) ∧
            ∀ j, b j < ((c ∘ Equiv.swap l r) ∘ Equiv.swap l r) j := ⟨hx1, by rw [hcc]; exact hB.1⟩
        have hC' : ∀ j, j ≠ l → j ≠ r → b j = (e p j : ℕ) :=
          fun j h1 h2 => (hB.2 j h1 h2).trans (hx2 p j h1 h2).symm
        rw [if_pos hB, if_pos hC, if_pos hC']
      · rw [if_neg hB]
        by_cases h3 : ∀ j, b j < ((c ∘ Equiv.swap l r) ∘ Equiv.swap l r) j
        · have h4 : ¬ ∀ j, j ≠ l → j ≠ r → b j = (e p j : ℕ) := fun h4 =>
            hB ⟨by rw [hcc] at h3; exact h3, fun j h1 h2 => (h4 j h1 h2).trans (hx2 p j h1 h2)⟩
          have hC : (∀ j, (e p j : ℕ) < (c ∘ Equiv.swap l r) j) ∧
              ∀ j, b j < ((c ∘ Equiv.swap l r) ∘ Equiv.swap l r) j := ⟨hx1, h3⟩
          rw [if_pos hC, if_neg h4, zero_mul]
        · have hC : ¬ ((∀ j, (e p j : ℕ) < (c ∘ Equiv.swap l r) j) ∧
              ∀ j, b j < ((c ∘ Equiv.swap l r) ∘ Equiv.swap l r) j) := fun h => h3 h.2
          rw [if_neg hC, zero_mul]
    · by_cases hB : (∀ j, b j < c j) ∧ ∀ j, j ≠ l → j ≠ r → b j = a j
      · simp only [if_pos hB]
        have h := H ε (c l) (c r) ⟨a l, ha l⟩ ⟨b l, hB.1 l⟩ ⟨a r, ha r⟩ ⟨b r, hB.1 r⟩
        simp only [Fin.mk.injEq] at h
        rw [h]
        refine if_congr ⟨fun h => ⟨ha, funext fun j => ?_⟩, fun h => ?_⟩ rfl rfl
        · by_cases h1 : j = l
          · subst h1
            exact h.1.symm
          · by_cases h2 : j = r
            · subst h2
              exact h.2.symm
            · exact (hB.2 j h1 h2).symm
        · rw [h.2]
          exact ⟨rfl, rfl⟩
      · simp only [if_neg hB, Finset.sum_const_zero]
        rw [if_neg]
        rintro ⟨-, rfl⟩
        exact hB ⟨ha, fun _ _ _ => rfl⟩

end GeneratorCancel


noncomputable section

namespace GeneratorCancel

open scoped TensorProduct

open QuantumSlTwo

theorem strand_ne {m : ℕ} (i : Fin (m - 1)) :
    (⟨i, by have := i.isLt; omega⟩ : Fin m) ≠ ⟨i + 1, by have := i.isLt; omega⟩ := by
  rw [Ne, Fin.mk.injEq]
  omega

theorem generatorCancel_of (H : PairCancel) : SlTwoBraidRep.GeneratorCancelStatement := by
  intro m c i ε
  funext a b
  show matrixCoord (RatFunc ℚ)
      (braidGenerator (c ∘ strandSwap i) i ε ∘ₗ (braidGenerator c i (!ε) ∘ₗ LinearMap.id)) a b =
    matrixCoord (RatFunc ℚ)
      (LinearMap.id : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c) a b
  rw [LinearMap.comp_id, BraidWordCoordinates.matrixCoord_comp, BraidWordCoordinates.matrixCoord_id]
  simp only [BraidWordCoordinates.matrixCoord_braidGenerator]
  exact cancel_sum c _ _ (strand_ne i) ε H a b

end GeneratorCancel


noncomputable section

namespace GeneratorCancel

open QuantumSlTwo

theorem pairCancel : PairCancel :=
  pairCancel_of braiding_false_comp_braiding_true braiding_true_comp_braiding_false

theorem generatorCancel : SlTwoBraidRep.GeneratorCancelStatement :=
  generatorCancel_of pairCancel

theorem generatorCancel' :
    ∀ (m : ℕ) (c : Fin m → ℕ) (i : Fin (m - 1)) (ε : Bool),
      matrixCoord (RatFunc ℚ) (braidWordRep c [(i, ε), (i, !ε)]) =
        matrixCoord (RatFunc ℚ) (braidWordRep c []) :=
  generatorCancel

theorem generatorCancel_iff : SlTwoBraidRep.GeneratorCancelStatement ↔
    ∀ (m : ℕ) (c : Fin m → ℕ) (i : Fin (m - 1)) (ε : Bool),
      matrixCoord (RatFunc ℚ) (braidWordRep c [(i, ε), (i, !ε)]) =
        matrixCoord (RatFunc ℚ) (braidWordRep c []) :=
  Iff.rfl

end GeneratorCancel


noncomputable section

namespace ColoredGenerator

open QuantumSlTwo

def genMap {m : ℕ} (i : Fin (m - 1)) (ε : Bool) :
    SlTwoBraidRep.ColoredTensor m →ₗ[RatFunc ℚ] SlTwoBraidRep.ColoredTensor m :=
  DirectSum.toModule (RatFunc ℚ) (Fin m → ℕ) (SlTwoBraidRep.ColoredTensor m) fun c =>
    DirectSum.lof (RatFunc ℚ) (Fin m → ℕ) (fun c => TensorRep (RatFunc ℚ) c)
      (c ∘ strandSwap i) ∘ₗ braidGenerator c i ε

theorem genMap_of {m : ℕ} (i : Fin (m - 1)) (ε : Bool) (c : Fin m → ℕ)
    (x : TensorRep (RatFunc ℚ) c) :
    genMap i ε (DirectSum.of _ c x) =
      DirectSum.of _ (c ∘ strandSwap i) (braidGenerator c i ε x) := by
  rw [genMap, ← DirectSum.lof_eq_of (RatFunc ℚ), DirectSum.toModule_lof]
  rfl

theorem of_congr_heq {m : ℕ} {c₁ c₂ : Fin m → ℕ} (h : c₁ = c₂)
    {x : TensorRep (RatFunc ℚ) c₁} {y : TensorRep (RatFunc ℚ) c₂} (hxy : x ≍ y) :
    (DirectSum.of _ c₁ x : SlTwoBraidRep.ColoredTensor m) = DirectSum.of _ c₂ y := by
  subst h
  rw [eq_of_heq hxy]

theorem apply_heq {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (h : c₁ = c₂)
    {A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁}
    {B : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₂} (hAB : A ≍ B)
    (x : TensorRep (RatFunc ℚ) c) : A x ≍ B x := by
  subst h
  rw [eq_of_heq hAB]

theorem comp_strandSwap_strandSwap {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1)) :
    (c ∘ strandSwap i) ∘ strandSwap i = c :=
  funext fun j => by simp only [Function.comp_apply, strandSwap, Equiv.swap_apply_self]

theorem braidGenerator_comp_heq_id {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1)) (ε : Bool) :
    braidGenerator (c ∘ strandSwap i) i (!ε) ∘ₗ braidGenerator c i ε ≍
      (LinearMap.id : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c) := by
  refine BraidWordCoordinates.heq_of_matrixCoord (comp_strandSwap_strandSwap c i) ?_
  have h := GeneratorCancel.generatorCancel m c i (!ε)
  rw [Bool.not_not] at h
  exact h

theorem genMap_not_comp {m : ℕ} (i : Fin (m - 1)) (ε : Bool) :
    genMap i (!ε) ∘ₗ genMap i ε = LinearMap.id := by
  refine DirectSum.linearMap_ext (RatFunc ℚ) fun c => LinearMap.ext fun x => ?_
  rw [LinearMap.id_comp, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
    genMap_of, genMap_of]
  exact of_congr_heq (comp_strandSwap_strandSwap c i)
    (apply_heq (comp_strandSwap_strandSwap c i) (braidGenerator_comp_heq_id c i ε) x)

def genEquiv {m : ℕ} (i : Fin (m - 1)) (ε : Bool) :
    SlTwoBraidRep.ColoredTensor m ≃ₗ[RatFunc ℚ] SlTwoBraidRep.ColoredTensor m :=
  LinearEquiv.ofLinearMap (genMap i ε) (genMap i (!ε))
    (by simpa only [Bool.not_not] using genMap_not_comp i (!ε)) (genMap_not_comp i ε)

theorem genEquiv_of {m : ℕ} (i : Fin (m - 1)) (ε : Bool) (c : Fin m → ℕ)
    (x : TensorRep (RatFunc ℚ) c) :
    genEquiv i ε (DirectSum.of _ c x) =
      DirectSum.of _ (c ∘ strandSwap i) (braidGenerator c i ε x) :=
  genMap_of i ε c x

theorem genEquiv_symm_apply {m : ℕ} (i : Fin (m - 1)) (ε : Bool)
    (v : SlTwoBraidRep.ColoredTensor m) :
    (genEquiv i ε).symm v = genEquiv i (!ε) v :=
  rfl

end ColoredGenerator
