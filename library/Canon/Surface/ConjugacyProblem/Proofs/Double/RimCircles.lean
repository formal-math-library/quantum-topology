/-
The polygons of the rim as circles.
-/
import Canon.Other.Proofs.Skein.LoopClass
import Canon.Surface.ConjugacyProblem.Proofs.Double.Marking
import Canon.Surface.ConjugacyProblem.Proofs.Double.RimCycles
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The circles of the rim

A cycle of rim edges is run through by a circle, one unit of the parameter to an edge.  The
circles of the cycles of a certificate are disjoint and make up the shared part, and in the first
copy each represents the class of the steps of its cycle.

* `cyclePoint`, `cycleCircle`: the polygon and its circle.
* `disjoint_rimCircle`, `iUnion_range_rimCircle`: the circles of a certificate.
* `loopRepresents_cycleCircle`: their classes.

This file contains lemmas and auxiliary definitions only.
-/

open AbstractSimplicialComplex Manifold3 Canon Set
open scoped Real

namespace NormalSurfaces.Conjugacy

variable {c : ℕ × List (List ℕ)}

/-- The weight of the corner `k` at a point of the circle of length `n`. -/
noncomputable def cornerWeight (n k : ℕ) (u : AddCircle (n : ℝ)) : ℝ :=
  max 0 (1 - ‖u - ((k : ℝ) : AddCircle (n : ℝ))‖)

/-- The following corner on a circle of `n` corners. -/
def cornerSucc (n k : ℕ) : ℕ := bif decide (k + 1 = n) then 0 else k + 1

theorem cornerSucc_lt {n k : ℕ} (hk : k < n) : cornerSucc n k < n := by
  unfold cornerSucc
  by_cases h : k + 1 = n <;> simp [h] <;> omega

theorem cornerWeight_coe {n k k' : ℕ} (hn : 3 ≤ n) (hk : k < n) (hk' : k' < n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : cornerWeight n k' (((k : ℝ) + s : ℝ) : AddCircle (n : ℝ)) =
      (if k' = k then 1 - s else 0) + if k' = cornerSucc n k then s else 0 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) ≠ 0 := by linarith
  have hsucc : cornerSucc n k ≠ k := by
    unfold cornerSucc
    by_cases h : k + 1 = n <;> simp [h]
    omega
  rw [cornerWeight, ← AddCircle.coe_sub]
  rcases eq_or_ne k' k with rfl | hne'
  · rw [if_pos rfl, if_neg hsucc.symm, add_zero, add_sub_cancel_left,
      (AddCircle.norm_coe_eq_abs_iff (n : ℝ) hne).2 (by
        rw [abs_of_nonneg hs0, abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]; linarith),
      abs_of_nonneg hs0, max_eq_right (by linarith)]
  rw [if_neg hne', zero_add]
  rcases eq_or_ne k' (cornerSucc n k) with rfl | hne''
  · rw [if_pos rfl]
    have hshift : ((((k : ℝ) + s) - (cornerSucc n k : ℕ) : ℝ) : AddCircle (n : ℝ)) =
        ((s - 1 : ℝ) : AddCircle (n : ℝ)) := by
      unfold cornerSucc
      by_cases h : k + 1 = n
      · have : (k : ℝ) + 1 = n := by exact_mod_cast h
        simp only [h, decide_true, cond_true, Nat.cast_zero, sub_zero]
        rw [show (k : ℝ) + s = s - 1 + n by linarith, AddCircle.coe_add_period]
      · simp only [h, decide_false, cond_false, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
    rw [hshift, (AddCircle.norm_coe_eq_abs_iff (n : ℝ) hne).2 (by
        rw [abs_of_nonpos (by linarith : s - 1 ≤ 0), abs_of_nonneg (by linarith : (0 : ℝ) ≤ n)]
        linarith), abs_of_nonpos (by linarith : s - 1 ≤ 0), max_eq_right (by linarith)]
    ring
  rw [if_neg hne'']
  refine max_eq_left (sub_nonpos.2 ?_)
  rw [AddCircle.norm_eq]
  set m := round ((n : ℝ)⁻¹ * ((k : ℝ) + s - k'))
  have h0 : (k : ℤ) - k' - m * n ≠ 0 := fun h => hne' (by
    rcases lt_trichotomy m 0 with hm | hm | hm
    · nlinarith
    · rw [hm] at h; omega
    · nlinarith)
  have h1 : (k : ℤ) - k' - m * n ≠ -1 := fun h => hne'' (by
    unfold cornerSucc
    have hm : m = 0 ∨ m = 1 := by
      rcases lt_or_ge m 0 with hm | hm
      · nlinarith
      · rcases lt_or_ge m 2 with hm' | hm'
        · omega
        · nlinarith
    rcases hm with hm | hm <;> rw [hm] at h <;>
      by_cases h' : k + 1 = n <;> simp [h'] <;> omega)
  have hd : (k : ℤ) - k' - m * n ≤ -2 ∨ 1 ≤ (k : ℤ) - k' - m * n := by omega
  rw [show (k : ℝ) + s - k' - m * n = (((k : ℤ) - k' - m * n : ℤ) : ℝ) + s by push_cast; ring]
  rcases hd with hd | hd
  · have : (((k : ℤ) - k' - m * n : ℤ) : ℝ) ≤ -2 := by exact_mod_cast hd
    exact le_abs.2 (.inr (by linarith))
  · have : (1 : ℝ) ≤ (((k : ℤ) - k' - m * n : ℤ) : ℝ) := by exact_mod_cast hd
    exact le_abs.2 (.inl (by linarith))

/-- The polygon through the labels of a list. -/
noncomputable def cyclePoint (c : ℕ × List (List ℕ)) (l : List ℕ)
    (u : AddCircle (l.length : ℝ)) : Fin (c.1 + 1) → ℝ :=
  fun i => ∑ k ∈ Finset.range l.length,
    if l.getD k 0 = (i : ℕ) then cornerWeight l.length k u else 0

theorem continuous_cyclePoint (l : List ℕ) : Continuous (cyclePoint c l) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun k _ => ?_
  split_ifs
  · exact continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).norm))
  · exact continuous_const

theorem mem_of_cyclePoint_ne_zero {l : List ℕ} {u : AddCircle (l.length : ℝ)} {i : Fin (c.1 + 1)}
    (h : cyclePoint c l u i ≠ 0) : (i : ℕ) ∈ l := by
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_range] at hk
  split_ifs at hne with h'
  · rw [← h', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    exact List.getElem_mem _
  · exact absurd rfl hne

theorem cyclePoint_coe {l : List ℕ} (hn : 3 ≤ l.length) {k : ℕ} (hk : k < l.length) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    cyclePoint c l (((k : ℝ) + s : ℝ) : AddCircle (l.length : ℝ)) =
      (1 - s) • labelPoint c.1 (l.getD k 0) + s • labelPoint c.1 (cycleNext l k) := by
  funext i
  simp only [cyclePoint, Pi.add_apply, Pi.smul_apply, labelPoint, smul_eq_mul]
  rw [Finset.sum_congr rfl fun k' hk' => show (if l.getD k' 0 = (i : ℕ) then _ else (0 : ℝ)) =
    (if k' = k then (1 - s) * (if (i : ℕ) = l.getD k' 0 then 1 else 0) else 0) +
      if k' = cornerSucc l.length k then s * (if (i : ℕ) = l.getD k' 0 then 1 else 0) else 0 by
    rw [cornerWeight_coe hn hk (Finset.mem_range.1 hk') hs0 hs1]
    by_cases h : l.getD k' 0 = (i : ℕ)
    · simp only [if_pos h, if_pos h.symm, mul_one]
    · simp only [if_neg h, if_neg (Ne.symm h), mul_zero, ite_self, add_zero]]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_range.2 hk), if_pos (Finset.mem_range.2 (cornerSucc_lt hk))]
  rfl

theorem exists_coe_eq {n : ℕ} (hn : 0 < n) (u : AddCircle (n : ℝ)) :
    ∃ k < n, ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ u = (((k : ℝ) + s : ℝ) : AddCircle (n : ℝ)) := by
  have : Fact (0 < (n : ℝ)) := ⟨by exact_mod_cast hn⟩
  obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico u
  exact ⟨⌊x⌋₊, (Nat.floor_lt hx.1).2 hx.2, x - ⌊x⌋₊, sub_nonneg.2 (Nat.floor_le hx.1),
    by linarith [Nat.lt_floor_add_one x], by rw [add_sub_cancel]⟩

/-- A list of labels that runs round a cycle of rim edges. -/
def IsRimCycle (c : ℕ × List (List ℕ)) (l : List ℕ) : Prop :=
  3 ≤ l.length ∧ l.Nodup ∧ ∀ k < l.length, isRimPair c (l.getD k 0) (cycleNext l k) = true

theorem inCommonFace_of_isRimPair {a b : ℕ} (h : isRimPair c a b = true) :
    inCommonFace c a b = true := by
  simp only [isRimPair, Bool.and_eq_true, List.any_eq_true, isTriangleAt_iff] at h
  obtain ⟨⟨-, m, hm, -, ⟨ha, ham⟩, hb, hbm⟩, -⟩ := h
  exact inCommonFace_iff.2 ⟨ha, hb, m, hm, ham, hbm⟩

variable {l : List ℕ}

theorem IsRimCycle.label_le (h : IsRimCycle c l) {k : ℕ} (hk : k < l.length) :
    l.getD k 0 ≤ c.1 ∧ cycleNext l k ≤ c.1 :=
  let ⟨ha, hb, _⟩ := inCommonFace_iff.1 (inCommonFace_of_isRimPair (h.2.2 k hk))
  ⟨ha, hb⟩

/-- The polygon runs through its edges. -/
theorem range_cyclePoint (h : IsRimCycle c l) :
    range (cyclePoint c l) = ⋃ k ∈ Finset.range l.length,
      faceSet c.1 [l.getD k 0, cycleNext l k] := by
  refine subset_antisymm ?_ (iUnion₂_subset fun k hk x hx => ?_)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨k, hk, s, hs0, hs1, rfl⟩ := exists_coe_eq (lt_of_lt_of_le (by omega) h.1) u
    rw [cyclePoint_coe h.1 hk hs0 hs1.le]
    exact mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, convex_faceSet _ _
      (labelPoint_mem (h.label_le hk).1 (by simp)) (labelPoint_mem (h.label_le hk).2 (by simp))
      (by linarith) hs0 (sub_add_cancel _ _)⟩
  · rw [Finset.mem_range] at hk
    obtain ⟨ha, hb⟩ := h.label_le hk
    have hlt : cycleNext l k < c.1 + 1 := Nat.lt_succ_of_le hb
    set s := x ⟨cycleNext l k, hlt⟩
    have hs : 0 ≤ s ∧ s ≤ 1 := mem_Icc_of_mem_stdSimplex hx.1 _
    have hne : l.getD k 0 ≠ cycleNext l k := fun e => by
      have := h.2.2 k hk
      rw [e] at this
      simp [isRimPair] at this
    refine ⟨(((k : ℝ) + s : ℝ) : AddCircle (l.length : ℝ)), ?_⟩
    rw [cyclePoint_coe h.1 hk hs.1 hs.2]
    refine eq_of_mem_pair (v := l.getD k 0) (convex_faceSet _ _ (labelPoint_mem ha (by simp))
      (labelPoint_mem hb (by simp)) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)) hx hb ?_
    simp only [Pi.add_apply, Pi.smul_apply, labelPoint, if_true, if_neg hne.symm, smul_eq_mul,
      mul_zero, mul_one, zero_add, s]

theorem cyclePoint_mem (h : IsRimCycle c l) (u : AddCircle (l.length : ℝ)) :
    cyclePoint c l u ∈ tetrahedraSpace c := by
  obtain ⟨k, hk, hu⟩ := mem_iUnion₂.1 ((range_cyclePoint h).subset (mem_range_self u))
  obtain ⟨-, -, m, hm, ham, hbm⟩ :=
    inCommonFace_iff.1 (inCommonFace_of_isRimPair (h.2.2 k (Finset.mem_range.1 hk)))
  exact faceSet_subset hm
    (List.cons_subset.2 ⟨ham, List.cons_subset.2 ⟨hbm, List.nil_subset _⟩⟩) hu

/-- The polygon has no double point. -/
theorem injective_cyclePoint (h : IsRimCycle c l) : Function.Injective (cyclePoint c l) := by
  obtain ⟨hn, hnd, -⟩ := id h
  intro u u' he
  obtain ⟨k, hk, s, hs0, hs1, rfl⟩ := exists_coe_eq (by omega) u
  obtain ⟨k', hk', s', hs0', hs1', rfl⟩ := exists_coe_eq (by omega) u'
  rw [cyclePoint_coe hn hk hs0 hs1.le, cyclePoint_coe hn hk' hs0' hs1'.le] at he
  have hget : ∀ {j}, j < l.length → ∀ {j'}, j' < l.length → l.getD j 0 = l.getD j' 0 → j = j' :=
    fun hj j' hj' e => by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem hj'] at e
      exact hnd.getElem_inj_iff.1 e
  have hnext : ∀ j, cycleNext l j = l.getD (cornerSucc l.length j) 0 := fun j => rfl
  have hval : ∀ {k k' : ℕ} {s s' : ℝ}, k < l.length → k' < l.length → 0 ≤ s → s < 1 →
      (1 - s) • labelPoint c.1 (l.getD k 0) + s • labelPoint c.1 (cycleNext l k) =
        (1 - s') • labelPoint c.1 (l.getD k' 0) + s' • labelPoint c.1 (cycleNext l k') →
      l.getD k 0 ≤ c.1 → k = k' ∧ 1 - s = 1 - s' ∨ k = cornerSucc l.length k' := by
    intro k k' s s' hk hk' hs0 hs1 he hle
    have := congrFun he ⟨l.getD k 0, Nat.lt_succ_of_le hle⟩
    have hsucc : cornerSucc l.length k ≠ k := by
      unfold cornerSucc
      by_cases h : k + 1 = l.length <;> simp [h]
      omega
    simp only [Pi.add_apply, Pi.smul_apply, labelPoint, if_true, smul_eq_mul, mul_one, hnext,
      if_neg fun e => hsucc (hget hk (cornerSucc_lt hk) e).symm, mul_zero, add_zero] at this
    by_cases h1 : l.getD k 0 = l.getD k' 0
    · have hkk := hget hk hk' h1
      subst hkk
      refine .inl ⟨rfl, ?_⟩
      rwa [if_pos rfl, if_neg fun e => hsucc (hget hk (cornerSucc_lt hk) e).symm, mul_one,
        mul_zero, add_zero] at this
    · by_cases h2 : l.getD k 0 = l.getD (cornerSucc l.length k') 0
      · exact .inr (hget hk (cornerSucc_lt hk') h2)
      · rw [if_neg h1, if_neg h2, mul_zero, mul_zero, add_zero] at this
        linarith
  have hle : ∀ {j}, j < l.length → l.getD j 0 ≤ c.1 := fun hj => (h.label_le hj).1
  rcases hval hk hk' hs0 hs1 he (hle hk) with ⟨rfl, hs⟩ | h1
  · rw [show s = s' by linarith]
  rcases hval hk' hk hs0' hs1' he.symm (hle hk') with ⟨rfl, hs⟩ | h2
  · rw [show s = s' by linarith]
  have hcase : ∀ {a b : ℕ}, a = cornerSucc l.length b → b + 1 = l.length ∧ a = 0 ∨ a = b + 1 :=
    fun {a b} e => by
      unfold cornerSucc at e
      by_cases h' : b + 1 = l.length
      · exact .inl ⟨h', by simpa [h'] using e⟩
      · exact .inr (by simpa [h'] using e)
  have := hcase h1
  have := hcase h2
  omega

/-- The polygon as a map of the circle of its length. -/
noncomputable def cycleMap (h : IsRimCycle c l) :
    C(AddCircle (l.length : ℝ), tetrahedraSpace c) where
  toFun u := ⟨cyclePoint c l u, cyclePoint_mem h u⟩
  continuous_toFun := (continuous_cyclePoint l).subtype_mk _

theorem IsRimCycle.length_ne_zero (h : IsRimCycle c l) : (l.length : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (by have := h.1; omega)

/-- The circle of a rim cycle. -/
noncomputable def cycleCircle (h : IsRimCycle c l) : C(Circle, tetrahedraSpace c) :=
  (cycleMap h).comp
    ((AddCircle.homeomorphCircle h.length_ne_zero).symm : C(Circle, AddCircle (l.length : ℝ)))

theorem cycleCircle_exp (h : IsRimCycle c l) (t : ℝ) :
    (cycleCircle h (Circle.exp (2 * π * t)) : Fin (c.1 + 1) → ℝ) =
      cyclePoint c l ((l.length * t : ℝ) : AddCircle (l.length : ℝ)) := by
  have hne := h.length_ne_zero
  show cyclePoint c l ((AddCircle.homeomorphCircle hne).symm _) = _
  congr 1
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

theorem injective_cycleCircle (h : IsRimCycle c l) : Function.Injective (cycleCircle h) :=
  fun _ _ e => Homeomorph.injective _ (injective_cyclePoint h (congrArg Subtype.val e))

theorem range_cycleCircle (h : IsRimCycle c l) :
    Subtype.val '' range (cycleCircle h) = ⋃ k ∈ Finset.range l.length,
      faceSet c.1 [l.getD k 0, cycleNext l k] := by
  rw [← range_comp, ← range_cyclePoint h]
  exact (Homeomorph.surjective _).range_comp (cyclePoint c l)

section Loops

variable [PathConnectedSpace (ListedDouble c)]

/-- **In the first copy the circle represents the class of its steps.** -/
theorem loopRepresents_cycleCircle (h : IsRimCycle c l) :
    LoopRepresents (fun t => sideEmb c false (cycleCircle h (Circle.exp (2 * π * t))))
      (walkClass c (cycleSteps l)).unop := by
  set n := l.length
  have hn : 0 < n := lt_of_lt_of_le (by omega) h.1
  let g : C(ℝ, tetrahedraSpace c) := ⟨fun x => ⟨cyclePoint c l (x : AddCircle (n : ℝ)),
    cyclePoint_mem h _⟩, ((continuous_cyclePoint l).comp continuous_quotient_mk').subtype_mk _⟩
  let G : C(ℝ, ListedDouble c) := (sideEmb c false).comp g
  set σ := baseTransport c
  have hprod : ∀ m ≤ n, σ.toFun ((Path.segment (0 : ℝ) m).map G.continuous) =
      (((cycleSteps l).take m).map (edgeVal σ)).prod := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [List.take_zero, List.map_nil, List.prod_nil, ← σ.map_refl (G 0)]
      exact toFun_congr σ fun t => by simp [Path.segment_apply]
    | succ m ih =>
      intro hm
      have hh : (Path.segment (0 : ℝ) (m + 1 : ℕ)).Homotopic
          ((Path.segment (0 : ℝ) m).trans (Path.segment (m : ℝ) (m + 1 : ℕ))) :=
        SimplyConnectedSpace.paths_homotopic _ _
      rw [σ.map_homotopic (hh.map G), Path.map_trans, σ.map_trans, ih (by omega),
        List.take_succ_eq_append_getElem (by simpa [cycleSteps] using hm : m < _),
        List.map_append, List.prod_append]
      refine congrArg _ ?_
      have hedge : (cycleSteps l)[m]'(by simpa [cycleSteps] using hm) =
          (false, l.getD m 0, cycleNext l m) := by simp [cycleSteps]
      rw [hedge, List.map_singleton, List.prod_singleton]
      have hgs : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (g (m + s) : Fin (c.1 + 1) → ℝ) =
          (1 - s) • labelPoint c.1 (l.getD m 0) + s • labelPoint c.1 (cycleNext l m) :=
        fun s h0 h1 => cyclePoint_coe h.1 hm h0 h1
      have h0 : (g m : Fin (c.1 + 1) → ℝ) = labelPoint c.1 (l.getD m 0) := by
        simpa using hgs 0 le_rfl zero_le_one
      have h1 : (g (m + 1 : ℕ) : Fin (c.1 + 1) → ℝ) = labelPoint c.1 (cycleNext l m) := by
        simpa using hgs 1 zero_le_one le_rfl
      rw [edgeVal, ← h0, ← h1]
      refine (segVal_eq (σ.comap (sideEmb c false))
        (γ := (Path.segment (m : ℝ) (m + 1 : ℕ)).map g.continuous) fun t => ?_).symm
      rw [h0, h1, ← hgs t t.2.1 t.2.2]
      show (g (Path.segment (m : ℝ) (m + 1 : ℕ) t) : Fin (c.1 + 1) → ℝ) = _
      congr 2
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
      ring
  let ℓ : Path ((fun t => sideEmb c false (cycleCircle h (Circle.exp (2 * π * t)))) 0)
      ((fun t => sideEmb c false (cycleCircle h (Circle.exp (2 * π * t)))) 0) :=
    { toFun := fun t => sideEmb c false (cycleCircle h (Circle.exp (2 * π * (t : ℝ))))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨ℓ, pathFromBase _, fun t => rfl, MulOpposite.op_injective ?_⟩
  have hℓ : σ.toFun ℓ = ((cycleSteps l).map (edgeVal σ)).prod := by
    have := hprod n le_rfl
    rw [List.take_of_length_le (by simp [cycleSteps, n])] at this
    rw [← this]
    refine toFun_congr σ fun t => congrArg (sideEmb c false) (Subtype.ext ?_)
    refine (cycleCircle_exp h t).trans ?_
    show _ = cyclePoint c l _
    congr 2
    simp [Path.segment_apply, AffineMap.lineMap_apply_module, n, mul_comm]
  have hwalk : walkClass c (cycleSteps l) = ((cycleSteps l).map (edgeVal σ)).prod := by
    rw [walkClass, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun g hg => edgeLift_stepVal σ ?_)
    simp only [cycleSteps, List.mem_map, List.mem_range] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    exact inCommonFace_of_isRimPair (h.2.2 k hk)
  rw [MulOpposite.op_unop, hwalk, ← hℓ]
  show FundamentalGroup.Concat.mk _ = _
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

end Loops

/-! ### The circles of a certificate -/

variable {z : DoubleCert}

theorem nodup_flatten_of_checks {L : List (List ℕ)}
    (h : ∀ i < L.flatten.length, ∀ j < L.flatten.length,
      i = j ∨ ¬ L.flatten.getD i 0 = L.flatten.getD j 0) : L.flatten.Nodup := by
  refine List.nodup_iff_injective_get.2 fun i j e => Fin.ext ((h i i.2 j j.2).resolve_right ?_)
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
    List.getElem?_eq_getElem j.2]
  simpa using e

theorem isRimCycle_getD (hz : checksCycles c z = true) (j : Fin z.2.2.1.length) :
    IsRimCycle c (z.2.2.1.getD j []) := by
  simp only [checksCycles, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz
  have hmem : z.2.2.1.getD j [] ∈ z.2.2.1 := by
    simp [List.getD_eq_getElem?_getD]
  refine ⟨(hz.1.1 _ hmem).1, ?_, (hz.1.1 _ hmem).2⟩
  exact ((List.nodup_flatten.1 (nodup_flatten_of_checks hz.1.2)).1 _ hmem)

/-- The circle of the cycle `j` of a certificate. -/
noncomputable def rimCircle (hz : checksCycles c z = true) (j : Fin z.2.2.1.length) :
    C(Circle, tetrahedraSpace c) :=
  cycleCircle (isRimCycle_getD hz j)

/-- The circles are disjoint. -/
theorem disjoint_rimCircle (hz : checksCycles c z = true) :
    Pairwise fun i j => Disjoint (range (rimCircle hz i)) (range (rimCircle hz j)) := by
  intro i j hij
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have he := congrArg Subtype.val hv
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (((rimCircle hz i u).2 |> mem_tetrahedraSpace.1).choose_spec.2.1.2.trans_ne one_ne_zero)
  have h1 : (a : ℕ) ∈ z.2.2.1.getD i [] := mem_of_cyclePoint_ne_zero ha
  have h2 : (a : ℕ) ∈ z.2.2.1.getD j [] :=
    mem_of_cyclePoint_ne_zero (fun h0 => ha ((congrFun he a).symm.trans h0))
  simp only [checksCycles, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hz
  have hpw := List.pairwise_iff_getElem.1
    (List.nodup_flatten.1 (nodup_flatten_of_checks hz.1.2)).2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.2,
    List.getElem?_eq_getElem j.2, Option.getD_some] at h1 h2
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hpw i j i.2 j.2 h h1 h2
  · exact hpw j i j.2 i.2 h h2 h1

/-- With a rim, the circles make up the shared part. -/
theorem iUnion_range_rimCircle (hz : checksCycles c z = true) (hne : rimPairs c ≠ []) :
    ⋃ j, Subtype.val '' range (rimCircle hz j) = faceSpace (sharedFamily c) := by
  have hz' := hz
  simp only [checksCycles, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, Bool.or_eq_true, List.any_eq_true] at hz'
  have hpair : ∀ {a b : ℕ}, isRimPair c a b = true → (a, b) ∈ rimPairs c := fun {a b} h => by
    obtain ⟨ha, hb, -⟩ := inCommonFace_iff.1 (inCommonFace_of_isRimPair h)
    simp [rimPairs, h, ha, hb]
  ext x
  simp only [rimCircle, range_cycleCircle, mem_iUnion, exists_prop, Finset.mem_range]
  constructor
  · rintro ⟨j, k, hk, hx⟩
    have hr := (isRimCycle_getD hz j).2.2 k hk
    obtain ⟨ha, hb, m, hm, ham, hbm⟩ := inCommonFace_iff.1 (inCommonFace_of_isRimPair hr)
    refine mem_iUnion₂.2 ⟨{⟨_, Nat.lt_succ_of_le ha⟩, ⟨_, Nat.lt_succ_of_le hb⟩},
      ⟨⟨Finset.insert_nonempty _ _, m, hm, fun y hy => ?_⟩,
        .inr ⟨_, hpair hr, fun y hy => ?_⟩⟩, hx.1,
        fun y hy => (mem_faceSet.1 hx).2 y fun h => hy ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      exact h
  · intro hx
    obtain ⟨s, ⟨-, hs⟩, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨p, hp, hsp⟩ := hs.resolve_left hne
    obtain ⟨l, hl, k, hk, hor⟩ := hz'.2 p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hget : z.2.2.1.getD j [] = z.2.2.1[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    refine ⟨⟨j, hj⟩, k, by rwa [hget], hxs.1, fun y hy => hxs.2 y fun h => hy ?_⟩
    rw [hget]
    rcases hor with e | e <;> rcases hsp y h with e' | e' <;> rw [← e] at e' <;> simp [e']

end NormalSurfaces.Conjugacy
