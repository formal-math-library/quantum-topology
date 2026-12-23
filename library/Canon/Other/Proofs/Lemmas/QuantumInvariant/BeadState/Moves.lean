import Canon.Other.Proofs.Knot.Tangle.SlicedMove
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RMatrixSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Steps

/-!
# The value of a state of beads under local moves

The words on the two sides of a Turaev move other than the interchange of distant events give a
state the same value, the functional on the circles being cyclic: the second move is `R R⁻¹ = 1`,
the third is the Yang–Baxter equation, a slide uses that the antipode inverts the R-matrix and a
curl that a kink closed on either side gives the same element.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle BeadState

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

namespace BeadState

variable {L : NamedLine} {st : BeadState k H}

/-- A second leg on a point passes a leg on another point. -/
lemma put_put_comm (hw : IsWellFormed L st) {p q : ℕ × Bool} (hp : p ∈ L) (hq : q ∈ L)
    (hne : q ≠ p) (a b c : H) :
    ((st.put p a).put q b).put p c = (st.put p (a * c)).put q b := by
  rw [put_comm (hw.put p a) hq hp hne, put_put]

end BeadState

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v)

/-- The two legs at a crossing are the legs of a ribbon R-matrix with the same balanced element,
the first on the strand from the lower right. -/
lemma exists_crossing_rMatrix (o : Bool) :
    ∃ (R' : H ⊗[k] H) (v' : H) (hv' : IsRibbonElement R' v') (s : Finset (H × H)),
      balancedElement hv' = balancedElement hv ∧
      v' = (if o then v else ((hv.isUnit.unit⁻¹ : Hˣ) : H)) ∧
      R' = ∑ e ∈ s, e.1 ⊗ₜ[k] e.2 ∧
      ∀ (L : NamedLine) (st : BeadState k H) (x y : ℕ × Bool) (f : BeadState k H → k),
        IsWellFormed L st → x ∈ L → y ∈ L → x ≠ y →
        ∑ e ∈ crossingLegs hv o, f (crossState o x y e st) =
          ∑ e ∈ s, f ((st.put x e.2).put y e.1) := by
  cases o with
  | true =>
    exact ⟨R, v, hv, _, rfl, rfl, crossingElement_eq_sum hv true, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | false =>
    refine ⟨_, _, hv.reverse, (crossingLegs hv false).map (Equiv.prodComm H H).toEmbedding,
      IsRibbonElement.balancedElement_reverse hv, rfl, ?_, fun L st x y f hw hx hy hne => ?_⟩
    · have h := crossingElement_eq_sum hv false
      simp only [crossingElement, Bool.false_eq_true, if_false] at h
      rw [IsUniversalRMatrix.reverseElement, h]
      simp [map_sum, tensorFlip]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact congrArg f (put_comm hw hy hx hne.symm e.2 e.1)

variable (μ : H →ₗ[k] k) {κ : Type u} {A B : NamedLine} {st : BeadState k H}
  (w : List (Slice κ (NoCoupon κ)))

/-- A new arc joined at its start to an upward point only renames that point and puts the two
beads on it. -/
lemma value_join_cup_end {x p q : ℕ} (hw : IsWellFormed (A ++ (x, true) :: B) st)
    (hp : p ∉ (A ++ (x, true) :: B).map Prod.fst) (hq : q ∉ (A ++ (x, true) :: B).map Prod.fst)
    (c₀ c : H) :
    value hv μ w (A ++ (q, true) :: B) ((st.cup q p c₀).join μ x p c) =
      value hv μ w (A ++ (x, true) :: B) (st.bead (x, true) (c₀ * c)) := by
  set L := A ++ (x, true) :: B with hL
  have hx : (x, true) ∈ L := by simp [hL]
  have ha := hw.mem _ hx
  have hxa : st.partner x ≠ x := hw.partner_ne hx
  have hne : ∀ z ∈ L, z.1 ≠ p ∧ z.1 ≠ q := fun z hz =>
    ⟨fun e => hp (e ▸ fst_mem (b := z.2) hz), fun e => hq (e ▸ fst_mem (b := z.2) hz)⟩
  obtain ⟨hxp, hxq⟩ : x ≠ p ∧ x ≠ q := hne _ hx
  obtain ⟨hap, haq⟩ : st.partner x ≠ p ∧ st.partner x ≠ q := hne _ ha
  have hnd := hw.nodup
  rw [hL, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons] at hnd
  simp only [List.mem_append, not_or] at hnd
  refine value_congr hv μ w (ρ := update id x q) (hw.bead _ _) ⟨?_, ?_, ?_, fun z hz => ?_,
    fun z hz hz' => ?_⟩
  · simp only [hL, List.map_append, List.map_cons, Function.update_self]
    refine congrArg₂ _ ?_ (congrArg _ ?_) <;> refine ((List.map_congr_left fun z hz => ?_).trans
      (List.map_id' _)).symm
    · simp [Function.update_of_ne (fun e => hnd.1.1 (e ▸ fst_mem (b := z.2) hz) : z.1 ≠ x)]
    · simp [Function.update_of_ne (fun e => hnd.1.2 (e ▸ fst_mem (b := z.2) hz) : z.1 ≠ x)]
  · intro a ha' b hb' e
    simp only [Function.update_apply, id_eq] at e
    split_ifs at e with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · exact absurd e.symm fun e => hq (e ▸ hb')
    · exact absurd e fun e => hq (e ▸ ha')
    · exact e
  · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, hxp, hxq, hap,
      Function.update_of_ne]
  · obtain ⟨hzp, hzq⟩ := hne z hz
    have hzz := hw.partner_partner z hz
    have hxx : st.partner (st.partner x) = x := hw.partner_partner _ hx
    by_cases h₁ : z.1 = x
    · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, h₁, hxp, hxq,
        hap, hxa, Function.update_of_ne]
    · by_cases h₂ : z.1 = st.partner x
      · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, h₂, hxp,
          hxq, hap, haq, hxa, hxx, Function.update_of_ne]
      · have h₃ : st.partner z.1 ≠ x := fun e => h₂ (by rw [← hzz, e])
        simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, h₁, h₂, h₃,
          hzp, hzq, hxp, hxq, hap, Function.update_of_ne]
  · obtain ⟨hzp, hzq⟩ := hne z hz
    have h₁ : z.1 ≠ x := fun e => by simpa [hz'] using congrArg Prod.snd (hw.eq_of_fst hz hx e)
    by_cases h₂ : z.1 = st.partner x
    · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, BeadState.start,
        h₂, hxp, hxq, hap, hxa, Function.update_of_ne, mul_assoc]
    · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, BeadState.start,
        h₁, h₂, hzp, hxp, hxq, hap, Function.update_of_ne]

/-- A new arc joined at its end to a downward point only renames that point and puts the two
beads on it. -/
lemma value_join_cup_start {x p q : ℕ} (hw : IsWellFormed (A ++ (x, false) :: B) st)
    (hp : p ∉ (A ++ (x, false) :: B).map Prod.fst) (hq : q ∉ (A ++ (x, false) :: B).map Prod.fst)
    (hpq : p ≠ q) (c₀ c : H) :
    value hv μ w (A ++ (q, false) :: B) ((st.cup p q c₀).join μ p x c) =
      value hv μ w (A ++ (x, false) :: B) (st.bead (x, false) (c * c₀)) := by
  set L := A ++ (x, false) :: B with hL
  have hx : (x, false) ∈ L := by simp [hL]
  have ha := hw.mem _ hx
  have hxa : st.partner x ≠ x := hw.partner_ne hx
  have hne : ∀ z ∈ L, z.1 ≠ p ∧ z.1 ≠ q := fun z hz =>
    ⟨fun e => hp (e ▸ fst_mem (b := z.2) hz), fun e => hq (e ▸ fst_mem (b := z.2) hz)⟩
  obtain ⟨hxp, hxq⟩ : x ≠ p ∧ x ≠ q := hne _ hx
  obtain ⟨hap, haq⟩ : st.partner x ≠ p ∧ st.partner x ≠ q := hne _ ha
  have hnd := hw.nodup
  rw [hL, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons] at hnd
  simp only [List.mem_append, not_or] at hnd
  refine value_congr hv μ w (ρ := update id x q) (hw.bead _ _) ⟨?_, ?_, ?_, fun z hz => ?_,
    fun z hz hz' => ?_⟩
  · simp only [hL, List.map_append, List.map_cons, Function.update_self]
    refine congrArg₂ _ ?_ (congrArg _ ?_) <;> refine ((List.map_congr_left fun z hz => ?_).trans
      (List.map_id' _)).symm
    · simp [Function.update_of_ne (fun e => hnd.1.1 (e ▸ fst_mem (b := z.2) hz) : z.1 ≠ x)]
    · simp [Function.update_of_ne (fun e => hnd.1.2 (e ▸ fst_mem (b := z.2) hz) : z.1 ≠ x)]
  · intro a ha' b hb' e
    simp only [Function.update_apply, id_eq] at e
    split_ifs at e with h₁ h₂ h₂
    · exact h₁.trans h₂.symm
    · exact absurd e.symm fun e => hq (e ▸ hb')
    · exact absurd e fun e => hq (e ▸ ha')
    · exact e
  · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, hxp, hxq, hpq,
      hxq.symm, Function.update_of_ne]
  · obtain ⟨hzp, hzq⟩ := hne z hz
    have hzz := hw.partner_partner z hz
    have hxx : st.partner (st.partner x) = x := hw.partner_partner _ hx
    by_cases h₁ : z.1 = x
    · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, h₁, hxp, hxq,
        hpq, hxq.symm, hxa, haq.symm, Function.update_of_ne]
    · by_cases h₂ : z.1 = st.partner x
      · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, h₂, hxp,
          hxq, hpq, hxq.symm, hxa, hxx, Function.update_of_ne]
      · have h₃ : st.partner z.1 ≠ x := fun e => h₂ (by rw [← hzz, e])
        simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, h₁, h₂, h₃,
          hzp, hzq, hxp, hxq, hpq, hxq.symm, Function.update_of_ne]
  · obtain ⟨hzp, hzq⟩ := hne z hz
    by_cases h₁ : z.1 = x
    · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, BeadState.start,
        h₁, hxp, hxq, hpq, hxq.symm, Function.update_of_ne, mul_assoc]
    · simp [BeadState.join, BeadState.cup, BeadState.bead, BeadState.setWord, BeadState.start,
        h₁, hzq, hxp, hxq, hpq, hxq.symm, Function.update_of_ne]

variable {w} {t l r : List (TangleEnd κ)}

/-- The second move. -/
lemma value_crossingPair (a b : TangleEnd κ) (o : Bool)
    (hp : IsPath t w []) (hA : A.length = l.length) {x y : ℕ × Bool}
    (hL : (A ++ x :: y :: B).map Prod.snd = t.map Prod.snd)
    (hw : IsWellFormed (A ++ x :: y :: B) st) :
    value hv μ (⟨l, .crossing a b o, r⟩ :: ⟨l, .crossing b a !o, r⟩ :: w) (A ++ x :: y :: B) st =
      value hv μ w (A ++ x :: y :: B) st := by
  have hne : x ≠ y := fun e => by
    have h := hw.nodup
    simp [e, List.nodup_append] at h
  simp only [value_crossing hv μ a b o _ hA, value_crossing hv μ b a (!o) _ hA]
  have key : ∀ {p q : ℕ × Bool}, p ∈ A ++ x :: y :: B → q ∈ A ++ x :: y :: B → q ≠ p →
      ∑ e ∈ crossingLegs hv o, ∑ e' ∈ crossingLegs hv (!o), value hv μ w (A ++ x :: y :: B)
        ((((st.put p e.2).put q e.1).put p e'.2).put q e'.1) =
      value hv μ w (A ++ x :: y :: B) st := by
    intro p q hp' hq' hpq
    obtain ⟨F, hF⟩ := exists_bilinear_put hv μ hp hL hw hq' hp' hpq
    have h1 : crossingElement hv o * crossingElement hv (!o) = 1 := by
      cases o <;> simp [crossingElement]
    calc _ = ∑ e ∈ crossingLegs hv o, ∑ e' ∈ crossingLegs hv (!o),
          F ((e.1 ⊗ₜ[k] e.2) * (e'.1 ⊗ₜ[k] e'.2)) := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
          rw [put_put_comm hw hp' hq' hpq, put_put, Algebra.TensorProduct.tmul_mul_tmul, ← hF,
            put_comm hw hp' hq' hpq.symm]
      _ = F 1 := by
          rw [← h1, crossingElement_eq_sum hv o, crossingElement_eq_sum hv (!o),
            Finset.sum_mul_sum]
          simp only [map_sum]
      _ = _ := by rw [Algebra.TensorProduct.one_def, ← hF, put_one, put_one]
  cases o
  · exact key (p := y) (q := x) (by simp) (by simp) hne
  · exact key (p := x) (q := y) (by simp) (by simp) hne.symm

/-- The third move. -/
lemma value_triangle (a b c : TangleEnd κ)
    (hp : IsPath t w []) (hA : A.length = l.length) {x y z : ℕ × Bool}
    (hL : (A ++ z :: y :: x :: B).map Prod.snd = t.map Prod.snd)
    (hw : IsWellFormed (A ++ x :: y :: z :: B) st) :
    value hv μ (⟨l, .crossing a b true, [c] ++ r⟩ :: ⟨l ++ [b], .crossing a c true, r⟩ ::
        ⟨l, .crossing b c true, [a] ++ r⟩ :: w) (A ++ x :: y :: z :: B) st =
      value hv μ (⟨l ++ [a], .crossing b c true, r⟩ :: ⟨l, .crossing a c true, [b] ++ r⟩ ::
        ⟨l ++ [c], .crossing a b true, r⟩ :: w) (A ++ x :: y :: z :: B) st := by
  set L' := A ++ z :: y :: x :: B with hL'
  have hperm : (A ++ x :: y :: z :: B).Perm L' := by
    refine List.Perm.append_left A ?_
    exact ((List.Perm.swap y x _).trans ((List.Perm.swap z x B).cons y)).trans
      (List.Perm.swap z y _)
  have hw' := hw.of_perm hperm
  have hxy : x ≠ y := fun e => by
    have h := hw.nodup
    simp [e, List.nodup_append] at h
  have hxz : x ≠ z := fun e => by
    have h := hw.nodup
    simp [e, List.nodup_append] at h
  have hyz : y ≠ z := fun e => by
    have h := hw.nodup
    simp [e, List.nodup_append] at h
  have hx : x ∈ L' := by simp [hL']
  have hy : y ∈ L' := by simp [hL']
  have hz : z ∈ L' := by simp [hL']
  obtain ⟨F, hF⟩ := exists_trilinear_put hv μ hp hL hw' hz hy hx hyz.symm hxz.symm hxy.symm
  have hA₁ : ∀ (u : TangleEnd κ) (n : ℕ × Bool), (A ++ [n]).length = (l ++ [u]).length :=
    fun u n => by simp [hA]
  have hsnoc : ∀ (n : ℕ × Bool) (C : NamedLine), A ++ n :: C = (A ++ [n]) ++ C := fun n C => by
    simp
  have hlhs : value hv μ (⟨l, .crossing a b true, [c] ++ r⟩ :: ⟨l ++ [b], .crossing a c true, r⟩ ::
        ⟨l, .crossing b c true, [a] ++ r⟩ :: w) (A ++ x :: y :: z :: B) st =
      ∑ e ∈ crossingLegs hv true, ∑ f ∈ crossingLegs hv true, ∑ g ∈ crossingLegs hv true,
        value hv μ w L' (crossState true y z g (crossState true x z f
          (crossState true x y e st))) := by
    rw [value_crossing hv μ a b true _ hA]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsnoc y, value_crossing hv μ a c true _ (hA₁ b y)]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← hsnoc y, value_crossing hv μ b c true _ hA]
  have hrhs : value hv μ (⟨l ++ [a], .crossing b c true, r⟩ :: ⟨l, .crossing a c true, [b] ++ r⟩ ::
        ⟨l ++ [c], .crossing a b true, r⟩ :: w) (A ++ x :: y :: z :: B) st =
      ∑ e ∈ crossingLegs hv true, ∑ f ∈ crossingLegs hv true, ∑ g ∈ crossingLegs hv true,
        value hv μ w L' (crossState true x y g (crossState true x z f
          (crossState true y z e st))) := by
    rw [hsnoc x, value_crossing hv μ b c true _ (hA₁ a x)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hsnoc x, value_crossing hv μ a c true _ hA]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hsnoc z, value_crossing hv μ a b true _ (hA₁ c z), ← hsnoc z]
  rw [hlhs, hrhs]
  have hR := crossingElement_eq_sum hv true
  simp only [crossingElement, if_true] at hR
  have h12 := (congrArg (tensorLeg12 k) hR).trans (map_sum _ _ _)
  have h13 := (congrArg (tensorLeg13 k) hR).trans (map_sum _ _ _)
  have h23 := (congrArg (tensorLeg23 k) hR).trans (map_sum _ _ _)
  calc _ = F (tensorLeg23 k R * tensorLeg13 k R * tensorLeg12 k R) := by
        rw [h12, h13, h23, Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
        simp only [crossState_eq_put, if_true]
        rw [put_put_comm hw' hx hy hxy.symm, put_put_comm (hw'.put x _) hy hz hyz.symm, put_put,
          put_comm hw' hx hy hxy, put_comm (hw'.put y _) hx hz hxz, put_comm hw' hy hz hyz, hF]
        simp [tensorLeg12, tensorLeg13, tensorLeg23]
    _ = F (tensorLeg12 k R * tensorLeg13 k R * tensorLeg23 k R) := by
        rw [hv.isUniversalRMatrix.yangBaxter]
    _ = _ := by
        rw [h12, h13, h23, Finset.sum_mul_sum]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun e _ =>
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => Eq.symm ?_
        simp only [crossState_eq_put, if_true]
        rw [put_put_comm (hw'.put y _) hz hx hxz, put_put,
          put_comm ((hw'.put y _).put z _) hx hy hxy,
          put_put_comm hw' hy hz hyz.symm, put_comm hw' hy hz hyz, hF]
        simp [tensorLeg12, tensorLeg13, tensorLeg23]

/-- Straightening a strand with the maximum on the left. -/
lemma value_zigzagLeft (a : TangleEnd κ) (hA : A.length = l.length) {x : ℕ × Bool}
    (hx : x.2 = a.2) (hw : IsWellFormed (A ++ x :: B) st) :
    value hv μ (⟨l ++ [a], .cup a.flip, r⟩ :: ⟨l, .cap a, [a] ++ r⟩ :: w) (A ++ x :: B) st =
      value hv μ w (A ++ x :: B) st := by
  obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ x :: B)
  set p := freshName (A ++ x :: B)
  have e₁ : A ++ x :: B = (A ++ [x]) ++ B := by simp
  rw [e₁, value_cup hv μ (a.flip) _ (by simp [hA]) (e₁ ▸ hw) (e₁ ▸ n₁) (e₁ ▸ n₂) (by omega),
    ← e₁]
  simp only [List.append_assoc, List.singleton_append]
  rw [value_cap hv μ a _ hA (by simp [TangleEnd.flip, hx])]
  have hG := (isPivotalElement_balancedElement hv).isGroupLikeElem
  obtain ⟨x, up⟩ := x
  obtain ⟨c, _ | _⟩ := a <;> simp only at hx <;> subst hx <;>
    simp only [TangleEnd.flip, cupState, capState, cupValue, capValue, Bool.not_true,
      Bool.not_false, if_true, if_false, Bool.false_eq_true]
  · rw [value_join_cup_start hv μ w hw n₁ n₂ (by omega), one_mul, bead_one]
  · rw [value_join_cup_end hv μ w hw n₁ n₂, hG.mul_antipode_cancel, bead_one]

/-- Straightening a strand with the maximum on the right. -/
lemma value_zigzagRight (a : TangleEnd κ) (hA : A.length = l.length) {x : ℕ × Bool}
    (hx : x.2 = a.2) (hw : IsWellFormed (A ++ x :: B) st) :
    value hv μ (⟨l, .cup a, [a] ++ r⟩ :: ⟨l ++ [a], .cap a.flip, r⟩ :: w) (A ++ x :: B) st =
      value hv μ w (A ++ x :: B) st := by
  obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ x :: B)
  set p := freshName (A ++ x :: B)
  rw [value_cup hv μ a _ hA hw n₁ n₂ (by omega)]
  have e₁ : A ++ (p, a.2) :: (p + 1, !a.2) :: x :: B =
      (A ++ [(p, a.2)]) ++ (p + 1, !a.2) :: x :: B := by simp
  rw [e₁, value_cap hv μ (a.flip) _ (by simp [hA]) (by simp [hx])]
  simp only [List.append_assoc, List.singleton_append]
  have hG := (isPivotalElement_balancedElement hv).isGroupLikeElem
  obtain ⟨x, up⟩ := x
  obtain ⟨c, _ | _⟩ := a <;> simp only at hx <;> subst hx <;>
    simp only [cupState, capState, cupValue, capValue, Bool.not_true, Bool.not_false, if_true,
      if_false, Bool.false_eq_true]
  · rw [value_join_cup_start hv μ w hw n₂ n₁ (by omega), hG.antipode_mul_cancel, bead_one]
  · rw [value_join_cup_end hv μ w hw n₂ n₁, one_mul, bead_one]

/-- A strand passes over or under a minimum. -/
lemma value_slideCup (x a : TangleEnd κ) (o : Bool) (hp : IsPath t w [])
    (hA : A.length = l.length) {z : ℕ × Bool}
    (hL : A.map Prod.snd ++ a.2 :: (!a.2) :: z.2 :: B.map Prod.snd = t.map Prod.snd)
    (hw : IsWellFormed (A ++ z :: B) st) :
    value hv μ (⟨l ++ [x], .cup a, r⟩ :: ⟨l, .crossing x a o, [a.flip] ++ r⟩ ::
        ⟨l ++ [a], .crossing x a.flip o, r⟩ :: w) (A ++ z :: B) st =
      value hv μ (⟨l, .cup a, [x] ++ r⟩ :: w) (A ++ z :: B) st := by
  obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ z :: B)
  set n := freshName (A ++ z :: B) with hn
  set p : ℕ × Bool := (n, a.2) with hp₀
  set q : ℕ × Bool := (n + 1, !a.2) with hq₀
  set L' := A ++ p :: q :: z :: B with hL'
  set s₀ := cupState hv a.2 n (n + 1) st with hs₀
  have hw' : IsWellFormed L' s₀ := hw.cupState hv n₁ n₂ (by omega) a.2
  have e₁ : A ++ z :: B = (A ++ [z]) ++ B := by simp
  have e₂ : A ++ p :: z :: q :: B = (A ++ [p]) ++ z :: q :: B := by simp
  rw [value_cup hv μ a (l := l) _ hA hw n₁ n₂ (by omega)]
  rw [e₁, value_cup hv μ a _ (by simp [hA]) (e₁ ▸ hw) (e₁ ▸ n₁) (e₁ ▸ n₂) (by omega)]
  simp only [List.append_assoc, List.singleton_append]
  rw [value_crossing hv μ x a o _ hA]
  have hpm : p ∈ L' := by simp [hL']
  have hqm : q ∈ L' := by simp [hL']
  have hzm : z ∈ L' := by simp [hL']
  have hzp : z ≠ p := fun e => n₁ (by simp [e, hp₀])
  have hzq : z ≠ q := fun e => n₂ (by simp [e, hq₀])
  obtain ⟨R', v', hv', s, -, -, hs, hsum⟩ := exists_crossing_rMatrix hv o
  have hpq : p ≠ q := by simp [hp₀, hq₀]
  have hstep : ∀ st' : BeadState k H, IsWellFormed L' st' →
      value hv μ (⟨l ++ [a], .crossing x a.flip o, r⟩ :: w) (A ++ p :: z :: q :: B) st' =
        ∑ e ∈ s, value hv μ w L' ((st'.put z e.2).put q e.1) := fun st' h => by
    rw [e₂, value_crossing hv μ x a.flip o w (by simp [hA])]
    simp only [List.append_assoc, List.singleton_append]
    exact hsum L' st' z q _ h hzm hqm hzq
  rw [Finset.sum_congr rfl fun e _ => hstep _ (hw'.crossState o z p e)]
  rw [hsum L' s₀ z p (fun st' => ∑ e ∈ s, value hv μ w L' ((st'.put z e.2).put q e.1)) hw' hzm hpm
    hzp]
  -- the beads on the new arc are one bead at its start
  obtain ⟨u, d, hst, hud⟩ : ∃ (u d : ℕ), (∀ g₁ g₂ : H, (s₀.put p g₁).put q g₂ =
        (st.cup u d 1).put (d, false) (if a.2 then HopfAlgebra.antipode k g₁ * g₂ else
          HopfAlgebra.antipode k (HopfAlgebra.antipode k g₁ * g₂) * balancedElement hv)) ∧
      [(u, true), (d, false)].Perm [p, q] := by
    cases ha : a.2
    · refine ⟨n + 1, n, fun g₁ g₂ => ?_, by simpa [hp₀, hq₀, ha] using List.Perm.swap _ _ _⟩
      simp only [hs₀, hp₀, hq₀, ha, cupState, cupValue, Bool.false_eq_true, if_false,
        Bool.not_false, put_false, put_true, bead_cup_start, bead_cup_end, one_mul,
        HopfAlgebra.antipode_mul_antidistrib, mul_assoc,
        (isPivotalElement_balancedElement hv).mul_eq]
    · refine ⟨n, n + 1, fun g₁ g₂ => ?_, by simp [hp₀, hq₀, ha]⟩
      simp only [hs₀, hp₀, hq₀, ha, cupState, cupValue, if_true, Bool.not_true, put_false,
        put_true, bead_cup_start, bead_cup_end, mul_one, one_mul]
  have hperm : L'.Perm ((u, true) :: (d, false) :: (A ++ z :: B)) :=
    (List.perm_middle.trans (List.perm_middle.cons _)).trans (hud.symm.append_right _)
  have hwu : IsWellFormed L' (st.cup u d 1) := by
    have hud' : ∀ i ∈ [u, d], i ∉ (A ++ z :: B).map Prod.fst := fun i hi => by
      have : i ∈ [p, q].map Prod.fst := (hud.map Prod.fst).mem_iff.1 (by simpa using hi)
      simp [hp₀, hq₀] at this
      rcases this with rfl | rfl <;> assumption
    have hne : u ≠ d := fun e => by
      have h : ([(u, true), (d, false)].map Prod.fst).Nodup :=
        (hud.map Prod.fst).nodup_iff.2 (by simp [hp₀, hq₀])
      simp [e] at h
    exact (hw.cup (hud' u (by simp)) (hud' d (by simp)) hne 1).of_perm hperm.symm
  have hdm : (d, false) ∈ L' := hperm.mem_iff.2 (by simp)
  have hdz : (d, false) ≠ z := fun e => by
    have h := hwu.of_perm hperm |>.nodup
    simp [← e] at h
  obtain ⟨F, hF⟩ := exists_bilinear_put hv μ hp (by simpa [hL', hp₀, hq₀] using hL) hwu hzm hdm
    hdz.symm
  have hterm : ∀ e e' : H × H,
      value hv μ w L' ((((s₀.put z e.2).put p e.1).put z e'.2).put q e'.1) =
        F ((e.2 * e'.2) ⊗ₜ[k] (if a.2 then HopfAlgebra.antipode k e.1 * e'.1 else
          HopfAlgebra.antipode k (HopfAlgebra.antipode k e.1 * e'.1) * balancedElement hv)) := by
    intro e e'
    rw [put_put_comm hw' hzm hpm hzp.symm, put_comm hw' hzm hpm hzp,
      put_comm (hw'.put p _) hzm hqm hzq, hst, put_comm hwu hdm hzm hdz, hF]
  simp only [hterm]
  let Φ : H →ₗ[k] H := if a.2 then LinearMap.id else
    LinearMap.mulRight k (balancedElement hv) ∘ₗ HopfAlgebra.antipode k
  have hΦ : ∀ c : H, (if a.2 then c else HopfAlgebra.antipode k c * balancedElement hv) = Φ c :=
    fun c => by simp only [Φ]; cases a.2 <;> simp
  simp only [hΦ, ← LinearMap.lTensor_tmul, ← map_sum]
  have h₁ := congrArg (TensorProduct.comm k H H)
    (hv'.isUniversalRMatrix.sum_antipode_mul_tmul_mul hs)
  simp only [map_sum, TensorProduct.comm_tmul, Algebra.TensorProduct.one_def] at h₁
  rw [h₁, LinearMap.lTensor_tmul, ← hF, put_one]
  refine congrArg (value hv μ w L') ?_
  have h := hst 1 1
  rw [put_one, put_one, HopfAlgebra.antipode_one, one_mul, hΦ] at h
  exact h.symm


variable (w) in
/-- Beads on the two sides of a maximum act as one bead at the start of the joined arc, `μ` being
cyclic. -/
lemma value_join_beads (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) {M : NamedLine} {i j : ℕ}
    (hw : IsWellFormed ((i, true) :: (j, false) :: M) st) {c g g' g'' : H}
    (he : g'' * c = g' * c * g) :
    value hv μ w M (((st.bead (i, true) g).bead (j, false) g').join μ i j c) =
      value hv μ w M ((st.bead (j, false) g'').join μ i j c) := by
  rw [value_eq_of_agreesOn hv μ w (hw.join _)
      ((agreesOn_join_bead_end μ hμ hw (g' * c) g).trans
        (agreesOn_join_bead_start μ (hw.bead _ _) c g')), ← he,
    value_eq_of_agreesOn hv μ w (hw.join _) (agreesOn_join_bead_start μ hw c g'')]

/-- A strand passes over or under a maximum. -/
lemma value_slideCap (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) (x a : TangleEnd κ) (o : Bool)
    (hp : IsPath t (⟨l, .cap a, [x] ++ r⟩ :: w) []) (hA : A.length = l.length)
    {z p q : ℕ × Bool}
    (hL : (A ++ p :: q :: z :: B).map Prod.snd = t.map Prod.snd) (hpa : p.2 = a.2)
    (hqa : q.2 = !a.2) (hw : IsWellFormed (A ++ z :: p :: q :: B) st) :
    value hv μ (⟨l, .crossing x a o, [a.flip] ++ r⟩ :: ⟨l ++ [a], .crossing x a.flip o, r⟩ ::
        ⟨l, .cap a, [x] ++ r⟩ :: w) (A ++ z :: p :: q :: B) st =
      value hv μ (⟨l ++ [x], .cap a, r⟩ :: w) (A ++ z :: p :: q :: B) st := by
  set L₂ := A ++ p :: q :: z :: B with hL₂
  have hw₂ : IsWellFormed L₂ st :=
    hw.of_perm (((List.Perm.swap p z _).trans ((List.Perm.swap q z B).cons p)).append_left A)
  have hzp : z ≠ p := fun e => by
    have h := hw.nodup
    simp [e, List.nodup_append] at h
  have hzq : z ≠ q := fun e => by
    have h := hw.nodup
    simp [e, List.nodup_append] at h
  have hpq : p ≠ q := fun e => by simpa [hpa, hqa] using congrArg Prod.snd e
  have hqp : q.2 = !p.2 := by rw [hqa, hpa]
  have hpm : p ∈ L₂ := by simp [hL₂]
  have hqm : q ∈ L₂ := by simp [hL₂]
  have hzm : z ∈ L₂ := by simp [hL₂]
  have e₁ : ∀ (u : ℕ × Bool) (C : NamedLine), A ++ u :: C = (A ++ [u]) ++ C := fun u C => by simp
  obtain ⟨R', v', hv', s, -, -, hs, hsum⟩ := exists_crossing_rMatrix hv o
  rw [value_crossing hv μ x a o _ hA, e₁ z, value_cap hv μ a w (by simp [hA]) hqp]
  simp only [List.append_assoc, List.singleton_append]
  have hstep : ∀ st' : BeadState k H, IsWellFormed L₂ st' →
      value hv μ (⟨l ++ [a], .crossing x a.flip o, r⟩ :: ⟨l, .cap a, [x] ++ r⟩ :: w)
        (A ++ p :: z :: q :: B) st' =
        ∑ e ∈ s, value hv μ (⟨l, .cap a, [x] ++ r⟩ :: w) L₂ ((st'.put z e.2).put q e.1) :=
    fun st' h => by
      rw [e₁ p, value_crossing hv μ x a.flip o _ (by simp [hA])]
      simp only [List.append_assoc, List.singleton_append]
      exact hsum L₂ st' z q _ h hzm hqm hzq
  have hcap : ∀ st' : BeadState k H, value hv μ (⟨l, .cap a, [x] ++ r⟩ :: w) L₂ st' =
      value hv μ w (A ++ z :: B) (capState hv μ p q st') :=
    fun st' => value_cap hv μ a w hA hqp st'
  simp only [List.singleton_append] at hstep hcap
  rw [Finset.sum_congr rfl fun e _ => hstep _ (hw₂.crossState o z p e),
    hsum L₂ st z p (fun st' => ∑ e ∈ s, value hv μ (⟨l, .cap a, x :: r⟩ :: w) L₂
      ((st'.put z e.2).put q e.1)) hw₂ hzm hpm hzp, ← hcap]
  set g₀ := balancedElement hv
  have hg := isPivotalElement_balancedElement hv
  have hgS : g₀ * HopfAlgebra.antipode k g₀ = 1 := hg.isGroupLikeElem.mul_antipode_cancel
  have hmove : ∀ c : H, c * HopfAlgebra.antipode k g₀ =
      HopfAlgebra.antipode k g₀ * HopfAlgebra.antipode k (HopfAlgebra.antipode k c) := fun c => by
    calc c * HopfAlgebra.antipode k g₀
        = HopfAlgebra.antipode k g₀ * (g₀ * c) * HopfAlgebra.antipode k g₀ := by
          rw [← mul_assoc, hg.isGroupLikeElem.antipode_mul_cancel, one_mul]
      _ = _ := by rw [hg.mul_eq, mul_assoc, mul_assoc, hgS, mul_one]
  set d := if a.2 then q else p with hd
  obtain ⟨hdm, hdz⟩ : d ∈ L₂ ∧ z ≠ d := by
    rw [hd]
    split_ifs
    · exact ⟨hqm, hzq⟩
    · exact ⟨hpm, hzp⟩
  obtain ⟨F, hF⟩ := exists_bilinear_put hv μ hp hL hw₂ hzm hdm hdz
  let Φ : H →ₗ[k] H := if a.2 then
      LinearMap.mulRight k g₀ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k g₀) ∘ₗ
        HopfAlgebra.antipode k
    else LinearMap.id
  have hterm : ∀ e e' : H × H,
      value hv μ (⟨l, .cap a, x :: r⟩ :: w) L₂
          ((((st.put z e.2).put p e.1).put z e'.2).put q e'.1) =
        F ((e.2 * e'.2) ⊗ₜ[k] Φ (e.1 * HopfAlgebra.antipode k e'.1)) := by
    intro e e'
    rw [put_put_comm hw₂ hzm hpm hzp.symm, ← hF]
    set st₁ := st.put z (e.2 * e'.2)
    have hw₁ : IsWellFormed L₂ st₁ := hw₂.put _ _
    have hperm : L₂.Perm (p :: q :: (A ++ z :: B)) :=
      List.perm_middle.trans (List.perm_middle.cons _)
    simp only [List.singleton_append, hcap]
    obtain ⟨p, pu⟩ := p
    obtain ⟨q, qu⟩ := q
    simp only at hpa hqa
    subst hpa hqa
    simp only [Φ, hd, capState, capValue]
    cases ha : a.2 <;> simp only [ha, Bool.not_false, Bool.not_true] at *
    · simp only [Bool.false_eq_true, if_false, put_false, put_true,
        LinearMap.id_apply]
      rw [bead_comm hw₁ (p := (p, false)) (q := (q, true)) hpm hqm hpq]
      exact value_join_beads hv μ w hμ
        (hw₁.of_perm (hperm.trans (List.Perm.swap _ _ _))) (by simp)
    · simp only [if_true, put_false, put_true, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, LinearMap.mulRight_apply, HopfAlgebra.antipode_mul_antidistrib]
      refine value_join_beads hv μ w hμ (hw₁.of_perm hperm) ?_
      simp only [mul_assoc]
      rw [hgS, mul_one, ← mul_assoc e'.1, hmove]
      simp only [mul_assoc]
  simp only [hterm, ← LinearMap.lTensor_tmul, ← map_sum]
  have h₁ := congrArg (TensorProduct.comm k H H)
    (hv'.isUniversalRMatrix.sum_mul_antipode_tmul_mul hs)
  simp only [map_sum, TensorProduct.comm_tmul, Algebra.TensorProduct.one_def] at h₁
  rw [h₁, LinearMap.lTensor_tmul, ← hF, put_one]
  have hΦ1 : Φ 1 = 1 := by
    simp only [Φ]
    cases a.2 <;> simp [hg.isGroupLikeElem.antipode_mul_cancel, g₀]
  rw [hΦ1, put_one]
  rfl

/-- The curl on the right of a strand puts the inverse of the ribbon element on it, or the ribbon
element when the crossing is negative. -/
lemma value_curl_right (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) (a : TangleEnd κ) (o : Bool)
    (hp : IsPath t w []) (hA : A.length = l.length) {z : ℕ × Bool}
    (hL : (A ++ z :: B).map Prod.snd = t.map Prod.snd) (hz : z.2 = a.2)
    (hw : IsWellFormed (A ++ z :: B) st) :
    value hv μ (⟨l ++ [a], .cup a, r⟩ :: ⟨l, .crossing a a o, [a.flip] ++ r⟩ ::
        ⟨l ++ [a], .cap a, r⟩ :: w) (A ++ z :: B) st =
      value hv μ w (A ++ z :: B)
        (st.put z (if o then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v)) := by
  obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ z :: B)
  set n := freshName (A ++ z :: B) with hn
  have hg := isPivotalElement_balancedElement hv
  set g₀ := balancedElement hv with hg₀
  have e₁ : ∀ (u : ℕ × Bool) (C : NamedLine), A ++ u :: C = (A ++ [u]) ++ C := fun u C => by simp
  obtain ⟨R', v', hv', s, hbal, hv'', hs, hsum⟩ := exists_crossing_rMatrix hv o
  obtain ⟨z, zu⟩ := z
  simp only at hz
  subst hz
  have hzm : (z, a.2) ∈ A ++ (z, a.2) :: B := by simp
  have hzn : z ≠ n := fun e => n₁ (by simp [e])
  have hzn' : z ≠ n + 1 := fun e => n₂ (by simp [e])
  obtain ⟨F, hF⟩ := exists_linear_put hv μ hp hL hw hzm
  have hkink : ∑ e ∈ s, e.2 * g₀ * e.1 = if o then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v := by
    rw [hg₀, ← hbal, hv'.sum_mul_balancedElement_mul hs]
    subst hv''
    cases o
    · exact left_inv_eq_right_inv hv'.isUnit.val_inv_mul (Units.inv_mul hv.isUnit.unit)
    · rfl
  rw [← hkink, hF, map_sum]
  rw [e₁ (z, a.2), value_cup hv μ a _ (by simp [hA]) (e₁ (z, a.2) B ▸ hw)
    (e₁ (z, a.2) B ▸ n₁) (e₁ (z, a.2) B ▸ n₂) (by omega)]
  simp only [List.append_assoc, List.singleton_append]
  rw [value_crossing hv μ a a o _ hA]
  set L₁ := A ++ (z, a.2) :: (n, a.2) :: (n + 1, !a.2) :: B with hL₁
  set s₀ := cupState hv a.2 n (n + 1) st with hs₀
  have hw₁ : IsWellFormed L₁ s₀ := by
    have h := (e₁ (z, a.2) B ▸ hw : IsWellFormed ((A ++ [(z, a.2)]) ++ B) st).cupState hv
      (e₁ (z, a.2) B ▸ n₁) (e₁ (z, a.2) B ▸ n₂) (show n ≠ n + 1 by omega) a.2
    rwa [← e₁] at h
  have hpm : (n, a.2) ∈ L₁ := by simp [hL₁]
  have hzm₁ : (z, a.2) ∈ L₁ := by simp [hL₁]
  rw [hsum L₁ s₀ (z, a.2) (n, a.2) _ hw₁ hzm₁ hpm (by simp [hzn])]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [e₁ (n, a.2), value_cap hv μ a w (by simp [hA]) (by simp), ← hF,
    put_comm hw₁ hzm₁ hpm (by simp [hzn])]
  simp only [List.append_assoc, List.singleton_append]
  have hperm : L₁.Perm ((z, a.2) :: (n + 1, !a.2) :: (A ++ (n, a.2) :: B)) :=
    List.perm_middle.trans (((List.Perm.swap (n + 1, !a.2) (n, a.2) B).append_left A).trans
      List.perm_middle |>.cons _)
  have hw₂ := (hw₁.put (n, a.2) e.1).of_perm hperm
  cases ha : a.2 <;> simp only [ha, Bool.not_false, Bool.not_true] at *
  · simp only [hs₀, capState, capValue, cupState, cupValue, put_false, Bool.false_eq_true,
      if_false, bead_cup_start] at hw₂ ⊢
    have hw₂' := hw₂.of_perm (List.Perm.swap _ _ _)
    rw [value_eq_of_agreesOn hv μ w (hw₂'.join _) (agreesOn_join_bead_start μ hw₂' _ _),
      value_join_cup_start hv μ w hw n₂ n₁ (by omega)]
    simp only [mul_one, mul_assoc, hg₀]
  · simp only [hs₀, capState, capValue, cupState, cupValue, put_true, if_true, bead_cup_end,
      mul_one] at hw₂ ⊢
    rw [value_eq_of_agreesOn hv μ w (hw₂.join _) (agreesOn_join_bead_end μ hμ hw₂ _ _),
      value_join_cup_end hv μ w hw n₂ n₁]
    simp only [HopfAlgebra.antipode_mul_antidistrib, mul_assoc, hg₀]

/-- The curl on the right of a strand and the curl on its left give the same value. -/
lemma value_curl (hμ : ∀ a b : H, μ (a * b) = μ (b * a)) (a : TangleEnd κ) (o : Bool)
    (hp : IsPath t w []) (hA : A.length = l.length) {z : ℕ × Bool}
    (hL : (A ++ z :: B).map Prod.snd = t.map Prod.snd) (hz : z.2 = a.2)
    (hw : IsWellFormed (A ++ z :: B) st) :
    value hv μ (⟨l ++ [a], .cup a, r⟩ :: ⟨l, .crossing a a o, [a.flip] ++ r⟩ ::
        ⟨l ++ [a], .cap a, r⟩ :: w) (A ++ z :: B) st =
      value hv μ (⟨l, .cup a.flip, [a] ++ r⟩ :: ⟨l ++ [a.flip], .crossing a a o, r⟩ ::
        ⟨l, .cap a.flip, [a] ++ r⟩ :: w) (A ++ z :: B) st := by
  obtain ⟨n₁, n₂⟩ := freshName_notMem (A ++ z :: B)
  set n := freshName (A ++ z :: B) with hn
  have hg := isPivotalElement_balancedElement hv
  set g₀ := balancedElement hv with hg₀
  have hSS : HopfAlgebra.antipode k (HopfAlgebra.antipode k g₀) = g₀ :=
    (hg.isGroupLikeElem.isUnit.mul_left_inj).1 (hg.mul_eq g₀).symm
  have e₁ : ∀ (u : ℕ × Bool) (C : NamedLine), A ++ u :: C = (A ++ [u]) ++ C := fun u C => by simp
  obtain ⟨R', v', hv', s, hbal, hv'', hs, hsum⟩ := exists_crossing_rMatrix hv o
  obtain ⟨z, zu⟩ := z
  simp only at hz
  subst hz
  have hzm : (z, a.2) ∈ A ++ (z, a.2) :: B := by simp
  have hzn : z ≠ n := fun e => n₁ (by simp [e])
  have hzn' : z ≠ n + 1 := fun e => n₂ (by simp [e])
  obtain ⟨F, hF⟩ := exists_linear_put hv μ hp hL hw hzm
  have hright : value hv μ (⟨l, .cup a.flip, [a] ++ r⟩ :: ⟨l ++ [a.flip], .crossing a a o, r⟩ ::
      ⟨l, .cap a.flip, [a] ++ r⟩ :: w) (A ++ (z, a.2) :: B) st =
      ∑ e ∈ s, F (e.1 * HopfAlgebra.antipode k g₀ * e.2) := by
    rw [value_cup hv μ a.flip _ hA hw n₁ n₂ (by omega), e₁ (n, _),
      value_crossing hv μ a a o _ (by simp [hA])]
    simp only [List.append_assoc, List.singleton_append, TangleEnd.flip, Bool.not_not]
    set L₁ := A ++ (n, !a.2) :: (n + 1, a.2) :: (z, a.2) :: B with hL₁
    set s₀ := cupState hv (!a.2) n (n + 1) st with hs₀
    have hw₁ : IsWellFormed L₁ s₀ := by
      simpa [hL₁] using hw.cupState hv n₁ n₂ (by omega) (!a.2)
    have hqm : (n + 1, a.2) ∈ L₁ := by simp [hL₁]
    have hzm₁ : (z, a.2) ∈ L₁ := by simp [hL₁]
    rw [hsum L₁ s₀ (n + 1, a.2) (z, a.2) _ hw₁ hqm hzm₁ (by simp [hzn'.symm])]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [value_cap hv μ (a.1, !a.2) w hA (by simp), ← hF]
    have hperm : L₁.Perm ((n, !a.2) :: (z, a.2) :: (A ++ (n + 1, a.2) :: B)) :=
      List.perm_middle.trans (((List.Perm.swap (z, a.2) (n + 1, a.2) B).append_left A).trans
        List.perm_middle |>.cons _)
    have hw₂ := (hw₁.put (n + 1, a.2) e.2).of_perm hperm
    cases ha : a.2 <;> simp only [ha, Bool.not_false, Bool.not_true] at *
    · simp only [hs₀, capState, capValue, cupState, cupValue, put_false, if_true,
        bead_cup_start, one_mul] at hw₂ ⊢
      rw [value_eq_of_agreesOn hv μ w (hw₂.join _) (agreesOn_join_bead_start μ hw₂ _ _),
        value_join_cup_start hv μ w hw n₁ n₂ (by omega)]
    · simp only [hs₀, capState, capValue, cupState, cupValue, put_true, Bool.false_eq_true,
        if_false, bead_cup_end] at hw₂ ⊢
      have hw₂' := hw₂.of_perm (List.Perm.swap _ _ _)
      rw [value_eq_of_agreesOn hv μ w (hw₂'.join _) (agreesOn_join_bead_end μ hμ hw₂' _ _),
        value_join_cup_end hv μ w hw n₁ n₂]
      rw [hg₀] at hSS
      simp only [HopfAlgebra.antipode_mul_antidistrib, hSS, one_mul, mul_assoc, hg₀]
  have hkink := hv'.sum_kink_eq hs
  rw [hv'.sum_mul_balancedElement_mul hs, hbal] at hkink
  rw [value_curl_right hv μ hμ a o hp hA hL rfl hw, hright, ← map_sum, ← hkink, hF]
  subst hv''
  cases o
  · exact congrArg F (left_inv_eq_right_inv hv'.isUnit.val_inv_mul
      (Units.inv_mul hv.isUnit.unit)).symm
  · rfl

end Canon.BeadCalculus

end
