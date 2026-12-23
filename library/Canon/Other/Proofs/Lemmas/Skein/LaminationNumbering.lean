import Canon.Other.Proofs.Lemmas.Algebra.CommuteAeval
import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter
import Canon.Other.Proofs.Lemmas.Skein.MarkedSpecialization
import Canon.Other.Proofs.Skein.Marked.Lamination

/-!
# The numbering of the curves of an integer lamination

With marked points on the boundary, the classes of two curves of a lamination commute up to the
power of `v` given by twice their twist. So the quantum bangle, band and bracelet do not depend on
the order in which the curves are numbered.
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ}

section Algebra

variable {A : Type*} [Ring A] [Algebra R A]

/-- Commutation up to a power of `v` passes to powers. -/
lemma pow_mul_pow_of_twist {x y : A} {k : ℤ} (h : x * y = ((v ^ k : Rˣ) : R) • (y * x))
    (m n : ℕ) : x ^ m * y ^ n = ((v ^ (m * n * k) : Rˣ) : R) • (y ^ n * x ^ m) := by
  have key : ∀ {a b : A} {l : ℤ}, a * b = ((v ^ l : Rˣ) : R) • (b * a) →
      ∀ j : ℕ, a ^ j * b = ((v ^ (j * l) : Rˣ) : R) • (b * a ^ j) := by
    intro a b l hab j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc a b, hab, smul_mul_assoc, smul_smul,
        mul_assoc b a, ← pow_succ', ← Units.val_mul, ← zpow_add]
      push_cast
      ring_nf
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ y, ← mul_assoc, ih, smul_mul_assoc, mul_assoc (y ^ n), key h m, mul_smul_comm,
      smul_smul,
      ← mul_assoc, ← Units.val_mul, ← zpow_add]
    push_cast
    ring_nf

/-- The sum of `m` over the pairs of entries of a list, the earlier one first. -/
def pairSum {ι : Type*} (m : ι → ι → ℤ) : List ι → ℤ
  | [] => 0
  | a :: l => (l.map (m a)).sum + pairSum m l

/-- The product of elements that commute up to powers of `v`, times the power of `v` that makes
it symmetric, does not depend on the order. -/
lemma twisted_prod_eq_of_perm {ι : Type*} (m : ι → ι → ℤ) (f : ι → A)
    (hc : ∀ a b, a ≠ b → f a * f b = ((v ^ (2 * m a b) : Rˣ) : R) • (f b * f a))
    (hm : ∀ a b, a ≠ b → m b a = -m a b) {l l' : List ι} (h : l.Perm l') :
    ((v ^ (-pairSum m l) : Rˣ) : R) • (l.map f).prod =
      ((v ^ (-pairSum m l') : Rˣ) : R) • (l'.map f).prod := by
  induction h with
  | nil => rfl
  | cons a hl ih =>
    simp only [pairSum, List.map_cons, List.prod_cons, neg_add, zpow_add, Units.val_mul,
      (hl.map (m a)).sum_eq, mul_smul, ← mul_smul_comm, ih]
  | swap a b l =>
    simp only [pairSum, List.map_cons, List.prod_cons, List.sum_cons]
    by_cases hab : b = a
    · subst hab; rfl
    rw [← mul_assoc (f b), hc b a hab, smul_mul_assoc, smul_smul, ← mul_assoc (f a),
      ← Units.val_mul, ← zpow_add, hm b a hab]
    ring_nf
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- On an enumeration the pairs are those of increasing indices. -/
lemma pairSum_ofFn {ι : Type*} (m : ι → ι → ℤ) :
    ∀ {n : ℕ} (e : Fin n → ι),
      pairSum m (List.ofFn e) = ∑ i, ∑ j ∈ Finset.Ioi i, m (e i) (e j)
  | 0, _ => by simp [pairSum]
  | n + 1, e => by
    rw [List.ofFn_succ, pairSum, pairSum_ofFn m fun i => e i.succ, Fin.sum_univ_succ,
      List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply, Fin.sum_Ioi_zero, Fin.sum_Ioi_succ]

end Algebra

namespace CurveDiagram

variable (D : CurveDiagram S) {n : ℕ} (e : Fin n → Fin D.numCurves) (he : Function.Injective e)

/-- Some of the curves of a diagram. -/
def select : CurveDiagram S where
  numCurves := n
  isArc i := D.isArc (e i)
  curve i := D.curve (e i)
  isTransverse := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := D.isTransverse
    refine ⟨fun i => h₁ _, fun i => h₂ _, fun i => h₃ _, fun i => h₄ _, fun i => h₅ _,
      fun i j s hs t ht hst hne => h₆ _ _ s hs t ht hst fun h => hne ⟨he h.1, h.2⟩,
      fun i j k r hr s hs t ht hrs hst => ?_,
      fun i j hi hj a b hab hne => h₈ _ _ hi hj a b hab fun h => hne ⟨he h.1, h.2⟩⟩
    simpa only [he.eq_iff] using h₇ _ _ _ r hr s hs t ht hrs hst

end CurveDiagram

namespace IntegerLamination

variable (μ : IntegerLamination S) {i j : Fin μ.numCurves}

lemma eq_zero_or_one : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide

lemma injective_pair (hij : i ≠ j) : Function.Injective ![i, j] := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp_all

/-- Two curves of a lamination as a link, with constant heights. -/
def pairLink (hij : i ≠ j) (c : Fin 2 → ℝ) : Link S where
  toCurveDiagram := μ.toCurveDiagram.select ![i, j] (μ.injective_pair hij)
  height k _ := c k
  continuous_height _ := continuous_const
  periodic_height _ _ _ := rfl
  height_ne k l s hs t ht he hne := by
    obtain ⟨hkl, h⟩ := μ.isIrreducible.1 _ _ s hs t ht he
    exact absurd ⟨μ.injective_pair hij hkl, h⟩ hne

lemma not_isOver_componentLink (k : Fin μ.numCurves) (x : S.carrier) (u w) :
    ¬(μ.componentLink k).IsOver x u w := by
  rintro ⟨a, s, -, b, t, -, -, -, hlt, -, -⟩
  exact lt_irrefl (0 : ℝ) hlt

lemma disjoint_directions_single (hij : i ≠ j) (x : S.carrier) :
    Disjoint ((μ.single i).directions x) ((μ.single j).directions x) := by
  refine Set.disjoint_left.2 fun u ⟨a, s, hs, hx, hu⟩ ⟨b, t, ht, hy, hw⟩ => hij ?_
  exact (CurveDiagram.IsStrandDirection.unique (D := μ.toCurveDiagram) (i := i) (j := j) hu hw
    hs ht (hx.trans hy.symm)).1

lemma mk_mul_mk (hij : i ≠ j) {c : Fin 2 → ℝ} (hc : c 1 < c 0) :
    MullerAlgebra.mk R v (μ.componentLink i) * MullerAlgebra.mk R v (μ.componentLink j) =
      MullerAlgebra.mk R v (μ.pairLink hij c) := by
  have hs : Link.IsSuperposition (μ.componentLink i) (μ.componentLink j) (μ.pairLink hij c) := by
    refine ⟨⟨?_, μ.disjoint_directions_single hij⟩, fun x u w => ⟨?_, ?_⟩⟩
    · ext x
      simp only [CurveDiagram.mem_image, Set.mem_union]
      refine ⟨fun ⟨k, t, ht, hx⟩ => ?_, ?_⟩
      · obtain rfl | rfl := eq_zero_or_one k
        exacts [.inl ⟨(0 : Fin 1), t, ht, hx⟩, .inr ⟨(0 : Fin 1), t, ht, hx⟩]
      · rintro (⟨a, t, ht, hx⟩ | ⟨a, t, ht, hx⟩)
        exacts [⟨(0 : Fin 2), t, ht, hx⟩, ⟨(1 : Fin 2), t, ht, hx⟩]
    · rintro ⟨k, s, hs, l, t, ht, hk, hl, hlt, hu, hw⟩
      have : k = (0 : Fin 2) ∧ l = (1 : Fin 2) := by
        have h : c l < c k := hlt
        obtain rfl | rfl := eq_zero_or_one k <;> obtain rfl | rfl := eq_zero_or_one l
        exacts [absurd h (lt_irrefl _), ⟨rfl, rfl⟩, absurd h hc.asymm, absurd h (lt_irrefl _)]
      obtain ⟨rfl, rfl⟩ := this
      exact .inr (.inr ⟨⟨(0 : Fin 1), s, hs, hk, hu⟩, ⟨(0 : Fin 1), t, ht, hl, hw⟩⟩)
    · rintro (h | h | ⟨⟨a, s, hs, hx, hu⟩, b, t, ht, hy, hw⟩)
      · exact absurd h (μ.not_isOver_componentLink i x u w)
      · exact absurd h (μ.not_isOver_componentLink j x u w)
      · exact ⟨(0 : Fin 2), s, hs, (1 : Fin 2), t, ht, hx, hy, hc, hu, hw⟩
  rw [MullerAlgebra.mk, MullerAlgebra.mk, MullerAlgebra.mk, ← map_mul]
  exact RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨_, _, _, hs, rfl, rfl⟩)))

lemma not_isOver_pairLink (hij : i ≠ j) (c : Fin 2 → ℝ) {x : S.carrier} (hx : x ∉ S.marked)
    (u w : EuclideanSpace ℝ (Fin 2)) : ¬(μ.pairLink hij c).IsOver x u w := by
  rintro ⟨k, s, hs, l, t, ht, hk, hl, hlt, -, -⟩
  have hin : ∀ (k : Fin (μ.pairLink hij c).numCurves),
      ∀ s ∈ paramDomain ((μ.pairLink hij c).isArc k),
      (μ.pairLink hij c).curve k s = x → s ∈ innerDomain ((μ.pairLink hij c).isArc k) := by
    intro k s hs hk
    rcases mem_innerDomain_or_eq_endParam hs with h | ⟨h, b, rfl⟩
    · exact h
    · exact absurd ((μ.pairLink hij c).isTransverse.end_mem_marked h b) (hk ▸ hx)
  obtain ⟨hkl, -⟩ := μ.isIrreducible.1 _ _ s (hin k s hs hk) t (hin l t ht hl) (hk.trans hl.symm)
  obtain rfl := μ.injective_pair hij hkl
  exact lt_irrefl _ hlt

/-- Whether the end `a` of the curve `i` meets the end `b` of the curve `j` clockwise of it. -/
def MeetsClockwise (i j : Fin μ.numCurves) (a b : Bool) : Prop :=
  μ.curve i (endParam a) = μ.curve j (endParam b) ∧
    IsPositiveFrame (μ.curve i (endParam a)) (endVelocity S (μ.curve i) a)
      (endVelocity S (μ.curve j) b)

open Classical in
lemma pairTwist_eq (hS : S.BoundaryMarked) (hij : i ≠ j) : μ.pairTwist i j =
    if μ.isArc i = true ∧ μ.isArc j = true then ∑ a : Bool, ∑ b : Bool,
      ((if μ.MeetsClockwise i j a b then (1 : ℤ) else 0) -
        if μ.MeetsClockwise j i b a then 1 else 0) else 0 := by
  unfold pairTwist
  split_ifs with h
  swap
  · rfl
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hm : μ.curve i (endParam a) = μ.curve j (endParam b)
  · let p : μ.ends := ⟨(i, a), by simp [CurveDiagram.ends, h.1]⟩
    let q : μ.ends := ⟨(j, b), by simp [CurveDiagram.ends, h.2]⟩
    have hne : p ≠ q := fun e => hij (congrArg (fun r : μ.ends => r.1.1) e)
    have hf := CurveDiagram.frame_iff_not hS (a := p) (b := q) hm hne
    simp only [CurveDiagram.endPoint, CurveDiagram.endVec, p, q] at hf
    simp only [MeetsClockwise, ← hm, true_and]
    by_cases h' : IsPositiveFrame (μ.curve i (endParam a)) (endVelocity S (μ.curve i) a)
        (endVelocity S (μ.curve j) b)
    · simp [h', hf.1 h']
    · simp [h', not_not.1 (mt hf.2 h')]
  · simp [MeetsClockwise, hm, Ne.symm hm]

lemma pairTwist_swap (hS : S.BoundaryMarked) (hij : i ≠ j) :
    μ.pairTwist j i = -μ.pairTwist i j := by
  classical
  rw [μ.pairTwist_eq hS hij, μ.pairTwist_eq hS hij.symm]
  by_cases h : μ.isArc i = true ∧ μ.isArc j = true
  · rw [if_pos h, if_pos h.symm]
    simp only [Fintype.sum_bool]
    ring
  · rw [if_neg h, if_neg fun h' => h h'.symm, neg_zero]

open Classical in
lemma endpointTwist_pairLink (hij : i ≠ j) :
    (μ.pairLink hij ![1, 0]).endpointTwist - (μ.pairLink hij ![0, 1]).endpointTwist =
      2 * if μ.isArc i = true ∧ μ.isArc j = true then ∑ a : Bool, ∑ b : Bool,
        ((if μ.MeetsClockwise i j a b then (1 : ℤ) else 0) -
          if μ.MeetsClockwise j i b a then 1 else 0) else 0 := by
  classical
  have key : ∀ c : Fin 2 → ℝ, (μ.pairLink hij c).endpointTwist =
      ∑ k : Fin 2, ∑ a : Bool, if μ.isArc (![i, j] k) = true then
        ∑ l : Fin 2, ∑ b : Bool, if μ.isArc (![i, j] l) = true then
          (if μ.MeetsClockwise (![i, j] k) (![i, j] l) a b then
            ((SignType.sign (c k - c l) : SignType) : ℤ) else 0) else 0 else 0 := by
    intro c
    simp only [Link.endpointTwist, CurveDiagram.ends, Finset.sum_filter]
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun a _ => if_congr Iff.rfl ?_ rfl)
    exact (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun b _ => if_congr Iff.rfl (if_congr Iff.rfl rfl rfl) rfl)
  rw [key, key]
  simp only [Fin.sum_univ_two, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, sign_zero, zero_sub, sub_zero, sign_one, Left.sign_neg, SignType.coe_zero,
    SignType.coe_one, SignType.coe_neg, ite_self]
  by_cases hi : μ.isArc i = true <;> by_cases hj : μ.isArc j = true <;>
    simp only [hi, hj, if_true, if_false, and_self, false_and, and_false, Bool.false_eq_true] <;>
    (try split_ifs) <;> norm_num

/-- Two curves of a lamination commute up to the power of `v` given by twice their twist. -/
theorem mk_mul_mk_comm (hS : S.BoundaryMarked) (hij : i ≠ j) :
    MullerAlgebra.mk R v (μ.componentLink i) * MullerAlgebra.mk R v (μ.componentLink j) =
      ((v ^ (2 * μ.pairTwist i j) : Rˣ) : R) • (MullerAlgebra.mk R v (μ.componentLink j) *
        MullerAlgebra.mk R v (μ.componentLink i)) := by
  have hback : MullerAlgebra.mk R v (μ.componentLink j) * MullerAlgebra.mk R v (μ.componentLink i) =
      MullerAlgebra.mk R v (μ.pairLink hij ![0, 1]) := by
    rw [μ.mk_mul_mk hij.symm (c := ![1, 0]) (by simp)]
    refine RingQuot.mkAlgHom_rel R (.inl ⟨_, _, .of_eq ?_ ?_, rfl, rfl⟩)
    · ext x
      simp only [CurveDiagram.mem_image]
      constructor <;> rintro ⟨k, t, ht, hx⟩ <;> obtain rfl | rfl := eq_zero_or_one k
      exacts [⟨(1 : Fin 2), t, ht, hx⟩, ⟨(0 : Fin 2), t, ht, hx⟩,
        ⟨(1 : Fin 2), t, ht, hx⟩, ⟨(0 : Fin 2), t, ht, hx⟩]
    · funext x u w
      refine propext ⟨?_, ?_⟩ <;> rintro ⟨k, s, hs, l, t, ht, hk, hl, hlt, hu, hw⟩ <;>
      · obtain rfl | rfl := eq_zero_or_one k <;> obtain rfl | rfl := eq_zero_or_one l
        all_goals first
          | exact absurd hlt (lt_irrefl _)
          | exact absurd hlt (not_lt.2 zero_le_one)
          | exact ⟨(1 : Fin 2), s, hs, (0 : Fin 2), t, ht, hk, hl, zero_lt_one, hu, hw⟩
          | exact ⟨(0 : Fin 2), s, hs, (1 : Fin 2), t, ht, hk, hl, zero_lt_one, hu, hw⟩
  rw [μ.mk_mul_mk hij (c := ![1, 0]) (by simp), hback, μ.pairTwist_eq hS hij,
    ← μ.endpointTwist_pairLink hij, MullerAlgebra.mk, MullerAlgebra.mk, ← map_smul]
  exact RingQuot.mkAlgHom_rel R (.inr (.inr (.inr (.inl ⟨μ.pairLink hij ![1, 0],
    μ.pairLink hij ![0, 1], ⟨rfl, fun x hx' =>
    have hx : x ∉ S.marked := hx'.elim id fun h hm => h (hS hm)
    funext₂ fun u w => propext (iff_of_false (μ.not_isOver_pairLink hij _ hx u w)
      (μ.not_isOver_pairLink hij _ hx u w))⟩, rfl, rfl⟩))))

/-- A factor of the quantum product. -/
def factor (p : ℕ → R[X]) (k : Fin μ.numCurves) : MullerAlgebra S R v :=
  aeval (MullerAlgebra.mk R v (μ.componentLink k))
    (bif μ.isArc k then X ^ μ.weight k else p (μ.weight k))

lemma factor_mul_factor (hS : S.BoundaryMarked) (p : ℕ → R[X]) (hij : i ≠ j) :
    μ.factor (v := v) p i * μ.factor p j =
      ((v ^ (2 * ((μ.weight i * μ.weight j : ℤ) * μ.pairTwist i j)) : Rˣ) : R) •
        (μ.factor p j * μ.factor p i) := by
  have h := μ.mk_mul_mk_comm (R := R) (v := v) hS hij
  by_cases ha : μ.isArc i = true ∧ μ.isArc j = true
  · simp only [factor, ha.1, ha.2, cond_true, map_pow, aeval_X]
    rw [pow_mul_pow_of_twist h]
    ring_nf
  · have h0 : μ.pairTwist i j = 0 := if_neg ha
    rw [h0, mul_zero, zpow_zero, Units.val_one, one_smul] at h
    rw [h0, mul_zero, mul_zero, zpow_zero, Units.val_one, one_smul]
    exact commute_aeval h _ _

lemma quantumProduct_eq_pairSum (p : ℕ → R[X]) : μ.quantumProduct R v p =
    ((v ^ (-pairSum (fun a b => (μ.weight a * μ.weight b : ℤ) * μ.pairTwist a b)
      (List.ofFn id)) : Rˣ) : R) • ((List.ofFn id).map (μ.factor p)).prod := by
  rw [pairSum_ofFn, List.map_ofFn]
  rfl

/-- Laminations with matched curves of the same kind, class, integer and twists have the same
products. -/
theorem quantumProduct_eq_of_equiv (hS : S.BoundaryMarked) (ν : IntegerLamination S)
    (e : Fin μ.numCurves ≃ Fin ν.numCurves)
    (h : ∀ k, ν.isArc (e k) = μ.isArc k ∧ ν.weight (e k) = μ.weight k ∧
      MullerAlgebra.mk R v (ν.componentLink (e k)) = MullerAlgebra.mk R v (μ.componentLink k))
    (htw : ∀ a b, a ≠ b → ν.pairTwist (e a) (e b) = μ.pairTwist a b) (p : ℕ → R[X]) :
    μ.quantumProduct R v p = ν.quantumProduct R v p := by
  classical
  have hf : ∀ a, ν.factor (v := v) p (e a) = μ.factor p a := fun a => by
    rw [factor, factor, (h a).2.2, (h a).1, (h a).2.1]
  rw [μ.quantumProduct_eq_pairSum, ν.quantumProduct_eq_pairSum]
  have hperm : (List.ofFn (id : Fin ν.numCurves → _)).Perm (List.ofFn fun k => e k) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 Function.injective_id)
      (List.nodup_ofFn.2 e.injective)).2 fun a => ?_
    simp only [List.mem_ofFn]
    exact ⟨fun _ => ⟨e.symm a, e.apply_symm_apply a⟩, fun _ => ⟨a, rfl⟩⟩
  rw [twisted_prod_eq_of_perm _ (ν.factor p) (fun a b hab => ν.factor_mul_factor hS p hab)
    (fun a b hab => by rw [ν.pairTwist_swap hS hab]; ring) hperm, pairSum_ofFn, pairSum_ofFn,
    List.map_ofFn, List.map_ofFn]
  have hsum : ∑ a, ∑ b ∈ Finset.Ioi a, (ν.weight (e a) * ν.weight (e b) : ℤ) *
      ν.pairTwist (e a) (e b) =
      ∑ a, ∑ b ∈ Finset.Ioi a, (μ.weight a * μ.weight b : ℤ) * μ.pairTwist a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => by
      rw [(h a).2.1, (h b).2.1, htw a b (Finset.mem_Ioi.1 hb).ne]
  simp only [Function.comp_def, id, hf, hsum]

/-- Laminations which differ in the numbering of their curves have the same products. -/
theorem quantumProduct_eq_of_renumbering (hS : S.BoundaryMarked) (ν : IntegerLamination S)
    (e : Fin μ.numCurves ≃ Fin ν.numCurves)
    (h : ∀ k, ν.isArc (e k) = μ.isArc k ∧ ν.curve (e k) = μ.curve k ∧
      ν.weight (e k) = μ.weight k) (p : ℕ → R[X]) :
    μ.quantumProduct R v p = ν.quantumProduct R v p := by
  refine μ.quantumProduct_eq_of_equiv hS ν e (fun a => ⟨(h a).1, (h a).2.2, ?_⟩) (fun a b _ => ?_) p
  · refine RingQuot.mkAlgHom_rel R (.inl ⟨_, _, .of_eq ?_ (funext fun x => funext₂ fun u w =>
      propext (iff_of_false (ν.not_isOver_componentLink _ x u w)
        (μ.not_isOver_componentLink _ x u w))), rfl, rfl⟩)
    refine iUnion_congr fun k => ?_
    show ν.curve (e a) '' paramDomain (ν.isArc (e a)) = μ.curve a '' paramDomain (μ.isArc a)
    rw [(h a).1, (h a).2.1]
  · unfold pairTwist
    rw [(h a).1, (h b).1, (h a).2.1, (h b).2.1]

end IntegerLamination

end Canon.MarkedSurface
