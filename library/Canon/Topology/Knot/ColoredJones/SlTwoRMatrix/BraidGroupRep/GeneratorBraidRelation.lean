import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.BraidRelation
import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.YBLeft

noncomputable section

namespace BraidRelation

open QuantumSlTwo

instance windowCondDecidable {m : ℕ} (c : Fin m → ℕ) (l r t : Fin m) (a b : Fin m → ℕ) :
    Decidable (WindowCond c l r t a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem eval_left {m : ℕ} (c : Fin m → ℕ) (l r t : Fin m) (hlr : l ≠ r) (hrt : r ≠ t)
    (hlt : l ≠ t) (a b : Fin m → ℕ) (ha : ∀ k, a k < c k) (p q p' q' : ℕ) (hp : p < c r)
    (hq : q < c l) (hp' : p' < c t) (hq' : q' < c l) :
    (if (∀ k, Function.update (Function.update (Function.update (Function.update a l p) r q)
          r p') t q' k < ((c ∘ Equiv.swap l r) ∘ Equiv.swap r t) k) ∧
        (∀ k, b k < (((c ∘ Equiv.swap l r) ∘ Equiv.swap r t) ∘ Equiv.swap l r) k) then
      (if ∀ k, k ≠ l → k ≠ r → b k = Function.update (Function.update
          (Function.update (Function.update a l p) r q) r p') t q' k then
        braidingCoeff true (((c ∘ Equiv.swap l r) ∘ Equiv.swap r t) l)
          (((c ∘ Equiv.swap l r) ∘ Equiv.swap r t) r)
          (Function.update (Function.update (Function.update (Function.update a l p) r q)
            r p') t q' l)
          (Function.update (Function.update (Function.update (Function.update a l p) r q)
            r p') t q' r) (b l) (b r)
      else 0) else 0) =
      if WindowCond c l r t a b ∧ b t = q' then
        braidingCoeff true (c r) (c t) p p' (b l) (b r) else 0 := by
  have hx : ∀ k, Function.update (Function.update (Function.update (Function.update a l p) r q)
      r p') t q' k = if k = l then p else if k = r then p' else if k = t then q' else a k := by
    intro k
    by_cases h1 : k = l
    · rw [h1]
      simp [hlr, hlt]
    · by_cases h2 : k = r
      · rw [h2]
        simp [hrt, hlr.symm]
      · by_cases h3 : k = t
        · rw [h3]
          simp [hrt.symm, hlt.symm]
        · simp [h1, h2, h3]
  have hc2 : ∀ k, ((c ∘ Equiv.swap l r) ∘ Equiv.swap r t) k =
      if k = l then c r else if k = r then c t else if k = t then c l else c k := by
    intro k
    by_cases h1 : k = l
    · rw [h1]
      simp [Equiv.swap_apply_def, hlr, hlt]
    · by_cases h2 : k = r
      · rw [h2]
        simp [Equiv.swap_apply_def, hlr.symm, hrt.symm, hlt.symm]
      · by_cases h3 : k = t
        · rw [h3]
          simp [hrt.symm, hlt.symm]
        · simp [Equiv.swap_apply_def, h1, h2, h3]
  have hc3 : ∀ k, (((c ∘ Equiv.swap l r) ∘ Equiv.swap r t) ∘ Equiv.swap l r) k =
      if k = l then c t else if k = r then c r else if k = t then c l else c k := by
    intro k
    rw [Function.comp_apply, hc2]
    by_cases h1 : k = l
    · rw [h1]
      simp [hlr.symm]
    · by_cases h2 : k = r
      · rw [h2]
        simp [hlr.symm]
      · by_cases h3 : k = t
        · rw [h3]
          simp [Equiv.swap_apply_def, hrt.symm, hlt.symm]
        · simp [Equiv.swap_apply_def, h1, h2, h3]
  simp only [hx, hc2, hc3]
  simp only [if_true, hlr.symm, if_false, hlr, hrt, hlt]
  by_cases hW : WindowCond c l r t a b ∧ b t = q'
  · rw [if_pos hW]
    obtain ⟨⟨-, ⟨hbl, hbr, hbt⟩, hoff⟩, hbq⟩ := hW
    have h1 : (∀ k, (if k = l then p else if k = r then p' else if k = t then q' else a k) <
        if k = l then c r else if k = r then c t else if k = t then c l else c k) ∧
        ∀ k, b k < if k = l then c t else if k = r then c r else if k = t then c l else c k := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · split_ifs
        exacts [hp, hp', hq', ha k]
      · split_ifs with h1 h2 h3
        · subst h1
          exact hbl
        · subst h2
          exact hbr
        · subst h3
          exact hbt
        · rw [hoff k h1 h2 h3]
          exact ha k
    have h2 : ∀ k, k ≠ l → k ≠ r →
        b k = if k = l then p else if k = r then p' else if k = t then q' else a k := by
      intro k h1 h2
      rw [if_neg h1, if_neg h2]
      split_ifs with h3
      · subst h3
        exact hbq
      · exact hoff k h1 h2 h3
    rw [if_pos h1, if_pos h2]
  · rw [if_neg hW]
    split_ifs with h1 h2
    · exfalso
      apply hW
      refine ⟨⟨ha, ⟨?_, ?_, ?_⟩, fun k k1 k2 k3 => ?_⟩, ?_⟩
      · simpa using h1.2 l
      · simpa [hlr.symm] using h1.2 r
      · simpa [hlt.symm, hrt.symm] using h1.2 t
      · simpa [k1, k2, k3] using h2 k k1 k2
      · simpa [hlt.symm, hrt.symm] using h2 t hlt.symm hrt.symm
    · rfl
    · rfl

end BraidRelation


noncomputable section

namespace BraidRelation

open QuantumSlTwo

theorem eval_right {m : ℕ} (c : Fin m → ℕ) (l r t : Fin m) (hlr : l ≠ r) (hrt : r ≠ t)
    (hlt : l ≠ t) (a b : Fin m → ℕ) (ha : ∀ k, a k < c k) (p q p' q' : ℕ) (hp : p < c t)
    (hq : q < c r) (hp' : p' < c t) (hq' : q' < c l) :
    (if (∀ k, Function.update (Function.update (Function.update (Function.update a r p) t q)
          l p') r q' k < ((c ∘ Equiv.swap r t) ∘ Equiv.swap l r) k) ∧
        (∀ k, b k < (((c ∘ Equiv.swap r t) ∘ Equiv.swap l r) ∘ Equiv.swap r t) k) then
      (if ∀ k, k ≠ r → k ≠ t → b k = Function.update (Function.update
          (Function.update (Function.update a r p) t q) l p') r q' k then
        braidingCoeff true (((c ∘ Equiv.swap r t) ∘ Equiv.swap l r) r)
          (((c ∘ Equiv.swap r t) ∘ Equiv.swap l r) t)
          (Function.update (Function.update (Function.update (Function.update a r p) t q)
            l p') r q' r)
          (Function.update (Function.update (Function.update (Function.update a r p) t q)
            l p') r q' t) (b r) (b t)
      else 0) else 0) =
      if WindowCond c l r t a b ∧ b l = p' then
        braidingCoeff true (c l) (c r) q' q (b r) (b t) else 0 := by
  have hx : ∀ k, Function.update (Function.update (Function.update (Function.update a r p) t q)
      l p') r q' k = if k = l then p' else if k = r then q' else if k = t then q else a k := by
    intro k
    by_cases h1 : k = l
    · rw [h1]
      simp [hlr]
    · by_cases h2 : k = r
      · rw [h2]
        simp [hlr.symm]
      · by_cases h3 : k = t
        · rw [h3]
          simp [hrt.symm, hlt.symm]
        · simp [h1, h2, h3]
  have hc2 : ∀ k, ((c ∘ Equiv.swap r t) ∘ Equiv.swap l r) k =
      if k = l then c t else if k = r then c l else if k = t then c r else c k := by
    intro k
    by_cases h1 : k = l
    · rw [h1]
      simp
    · by_cases h2 : k = r
      · rw [h2]
        simp [Equiv.swap_apply_def, hlr, hlt, hlr.symm]
      · by_cases h3 : k = t
        · rw [h3]
          simp [Equiv.swap_apply_def, hrt.symm, hlt.symm]
        · simp [Equiv.swap_apply_def, h1, h2, h3]
  have hc3 : ∀ k, (((c ∘ Equiv.swap r t) ∘ Equiv.swap l r) ∘ Equiv.swap r t) k =
      if k = l then c t else if k = r then c r else if k = t then c l else c k := by
    intro k
    rw [Function.comp_apply, hc2]
    by_cases h1 : k = l
    · rw [h1]
      simp [Equiv.swap_apply_def, hlr, hlt]
    · by_cases h2 : k = r
      · rw [h2]
        simp [hlr.symm, hrt.symm, hlt.symm]
      · by_cases h3 : k = t
        · rw [h3]
          simp [hlr.symm, hrt.symm, hlt.symm]
        · simp [Equiv.swap_apply_def, h1, h2, h3]
  simp only [hx, hc2, hc3]
  simp only [if_true, hlr.symm, hrt.symm, hlt.symm, if_false, hrt]
  by_cases hW : WindowCond c l r t a b ∧ b l = p'
  · rw [if_pos hW]
    obtain ⟨⟨-, ⟨hbl, hbr, hbt⟩, hoff⟩, hbq⟩ := hW
    have h1 : (∀ k, (if k = l then p' else if k = r then q' else if k = t then q else a k) <
        if k = l then c t else if k = r then c l else if k = t then c r else c k) ∧
        ∀ k, b k < if k = l then c t else if k = r then c r else if k = t then c l else c k := by
      refine ⟨fun k => ?_, fun k => ?_⟩
      · split_ifs
        exacts [hp', hq', hq, ha k]
      · split_ifs with h1 h2 h3
        · subst h1
          exact hbl
        · subst h2
          exact hbr
        · subst h3
          exact hbt
        · rw [hoff k h1 h2 h3]
          exact ha k
    have h2 : ∀ k, k ≠ r → k ≠ t →
        b k = if k = l then p' else if k = r then q' else if k = t then q else a k := by
      intro k h2 h3
      rw [if_neg h2, if_neg h3]
      split_ifs with h1
      · subst h1
        exact hbq
      · exact hoff k h1 h2 h3
    rw [if_pos h1, if_pos h2]
  · rw [if_neg hW]
    split_ifs with h1 h2
    · exfalso
      apply hW
      refine ⟨⟨ha, ⟨?_, ?_, ?_⟩, fun k k1 k2 k3 => ?_⟩, ?_⟩
      · simpa using h1.2 l
      · simpa [hlr.symm] using h1.2 r
      · simpa [hlt.symm, hrt.symm] using h1.2 t
      · simpa [k1, k2, k3] using h2 k k2 k3
      · simpa [hlr, hlt] using h2 l hlr hlt
    · rfl
    · rfl

end BraidRelation


noncomputable section

namespace BraidRelation

open QuantumSlTwo SlTwoYangBaxter GeneratorCollapse

theorem generatorBraidRel_of_yangBaxter (hYB : SlTwoBraidRep.YangBaxterStatement) :
    SlTwoBraidRep.GeneratorBraidRelStatement := by
  intro m c i j hj
  obtain ⟨jv, hjlt⟩ := j
  change jv = (i : ℕ) + 1 at hj
  subst hj
  funext a b
  let J : Fin (m - 1) := ⟨(i : ℕ) + 1, hjlt⟩
  let l : Fin m := lft i
  let r : Fin m := rgt i
  let t : Fin m := rgt J
  have hlr : l ≠ r := lft_ne_rgt i
  have hrt : r ≠ t := fun h => absurd (congrArg Fin.val h) (by simp [r, t, J])
  have hlt : l ≠ t := fun h => absurd (congrArg Fin.val h) (by simp [l, t, J]; omega)
  change matrixCoord (RatFunc ℚ) (braidGenerator ((c ∘ strandSwap i) ∘ strandSwap J) i true ∘ₗ
      (braidGenerator (c ∘ strandSwap i) J true ∘ₗ (braidGenerator c i true ∘ₗ LinearMap.id))) a b =
    matrixCoord (RatFunc ℚ) (braidGenerator ((c ∘ strandSwap J) ∘ strandSwap i) J true ∘ₗ
      (braidGenerator (c ∘ strandSwap J) i true ∘ₗ (braidGenerator c J true ∘ₗ LinearMap.id))) a b
  rw [LinearMap.comp_id, LinearMap.comp_id, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  simp only [matrixCoord_comp_gen]
  refine (left_abstract c l r t hlr hrt hlt a b (WindowCond c l r t a b)
    (fun x => matrixCoord (RatFunc ℚ)
      (braidGenerator ((c ∘ strandSwap i) ∘ strandSwap J) i true) x b) ?_
    (fun h => h.2.1.2.2) (fun h => h.1)).trans ?_
  · intro ha p q p' q' hp hq hp' hq'
    show matrixCoord (RatFunc ℚ) (braidGenerator ((c ∘ strandSwap i) ∘ strandSwap J) i true) _ b =
      _
    rw [BraidWordCoordinates.matrixCoord_braidGenerator]
    exact eval_left c l r t hlr hrt hlt a b ha p q p' q' hp hq hp' hq'
  refine Eq.trans ?_ (right_abstract c l r t hlr hrt hlt a b (WindowCond c l r t a b)
    (fun x => matrixCoord (RatFunc ℚ)
      (braidGenerator ((c ∘ strandSwap J) ∘ strandSwap i) J true) x b) ?_
    (fun h => h.2.1.1) (fun h => h.1)).symm
  · split_ifs with hW
    · obtain ⟨ha, ⟨hbl, hbr, hbt⟩, -⟩ := hW
      have h := congrFun (congrFun (hYB ![c l, c r, c t]) ![a l, a r, a t]) ![b l, b r, b t]
      have hL := matrixCoord_left ![c l, c r, c t] ![a l, a r, a t] ![b l, b r, b t]
        (vec_lt (ha l) (ha r) (ha t)) (vec_lt hbl hbr hbt)
      have hR := matrixCoord_right ![c l, c r, c t] ![a l, a r, a t] ![b l, b r, b t]
        (vec_lt (ha l) (ha r) (ha t)) (vec_lt hbl hbr hbt)
      exact hL.symm.trans (h.trans hR)
    · rfl
  · intro ha p q p' q' hp hq hp' hq'
    show matrixCoord (RatFunc ℚ) (braidGenerator ((c ∘ strandSwap J) ∘ strandSwap i) J true) _ b =
      _
    rw [BraidWordCoordinates.matrixCoord_braidGenerator]
    exact eval_right c l r t hlr hrt hlt a b ha p q p' q' hp hq hp' hq'

theorem generatorBraidRel_of_yangBaxter' (hYB : SlTwoBraidRep.YangBaxterStatement) :
    ∀ (m : ℕ) (c : Fin m → ℕ) (i j : Fin (m - 1)), (j : ℕ) = i + 1 →
      matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true), (i, true)]) =
        matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true), (j, true)]) :=
  generatorBraidRel_of_yangBaxter hYB

theorem generatorBraidRel_iff : SlTwoBraidRep.GeneratorBraidRelStatement ↔
    ∀ (m : ℕ) (c : Fin m → ℕ) (i j : Fin (m - 1)), (j : ℕ) = i + 1 →
      matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true), (i, true)]) =
        matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true), (j, true)]) :=
  Iff.rfl

theorem generatorBraidRel : SlTwoBraidRep.GeneratorBraidRelStatement :=
  generatorBraidRel_of_yangBaxter SlTwoYangBaxter.yangBaxter

theorem generatorBraidRel' (m : ℕ) (c : Fin m → ℕ) (i j : Fin (m - 1)) (hj : (j : ℕ) = i + 1) :
    matrixCoord (RatFunc ℚ) (braidWordRep c [(i, true), (j, true), (i, true)]) =
      matrixCoord (RatFunc ℚ) (braidWordRep c [(j, true), (i, true), (j, true)]) :=
  generatorBraidRel m c i j hj

end BraidRelation
