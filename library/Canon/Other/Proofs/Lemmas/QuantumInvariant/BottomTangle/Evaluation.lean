import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Moves
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Trace

/-!
# The evaluation of the closure of a bottom tangle

An ad-invariant functional `χ` gives the closure of a bottom tangle with framings `f` the number
that the functionals `x ↦ χ(v ^ (-f i) x)` give factor by factor to the universal invariant of the
bottom tangle. The closing arcs carry the balanced element `G` and a power of the ribbon element for
their curls, and the functional sees `G⁻¹ x G` as `x`.

## Main results

* `Canon.BottomTangleDiagram.adInvariantEvaluation_framedClosure`
* `Canon.BottomTangleDiagram.adInvariantEvaluation_framedClosure_zero`
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon

namespace BeadCalculus

open SlicedTangle SlicedTangle.StrandTrace BeadState BottomTangleDiagram

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- A line of pairs determines the pairs. -/
lemma pairsLine_injective : Function.Injective pairsLine
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | (a, b) :: P, (a', b') :: P', h => by
    simp only [pairsLine_cons, List.cons.injEq, Prod.mk.injEq, and_true] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [pairsLine_injective h]

section BottomLine

variable {n : ℕ}

/-- The left end point of the `i`-th pair of the bottom line. -/
def leftEnd (i : Fin n) : Fin (bottomEnds n).length :=
  ⟨2 * i.1, by have := i.2; simp; omega⟩

/-- The right end point of the `i`-th pair of the bottom line. -/
def rightEnd (i : Fin n) : Fin (bottomEnds n).length :=
  ⟨2 * i.1 + 1, by have := i.2; simp; omega⟩

/-- A list over the bottom line, taken pair by pair. -/
lemma ofFn_bottomEnds : ∀ {n : ℕ} {γ : Type*} (F : Fin (bottomEnds n).length → γ),
    List.ofFn F = (List.finRange n).flatMap fun i => [F (leftEnd i), F (rightEnd i)]
  | 0, _, _ => rfl
  | _ + 1, _, F => by
    refine List.ofFn_succ.trans ?_
    rw [List.ofFn_succ, ofFn_bottomEnds, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    rfl

/-- In a pair of the bottom line the left end points down and the right one up. -/
lemma get_bottomEnds : ∀ {n : ℕ} (i : Fin n),
    ((bottomEnds n).get (leftEnd i)).2 = false ∧ ((bottomEnds n).get (rightEnd i)).2 = true
  | _ + 1, ⟨0, _⟩ => ⟨rfl, rfl⟩
  | n + 1, ⟨i + 1, h⟩ => get_bottomEnds (n := n) ⟨i, Nat.succ_lt_succ_iff.1 h⟩

end BottomLine

/-- A functional on every factor of renumbered products of letters. -/
lemma lift_reindex_map_tprod {ι : Type*} {n : ℕ} (χ : Fin n → H →ₗ[k] k) (e : Fin n ≃ ι)
    (g : ι → TensorAlgebra k H) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap χ)
        (((PiTensorProduct.reindex k (fun _ : ι => H) e.symm).toLinearMap ∘ₗ
            PiTensorProduct.map fun _ => readFrom 0) (PiTensorProduct.tprod k g)) =
      ((List.finRange n).map fun i => χ i (readFrom 0 (g (e i)))).prod := by
  simp [Fin.prod_univ_def]

/-- The two points of the line at each of the arcs numbered by `I`. -/
def arcPoints (I : List ℕ) : NamedLine := I.flatMap fun i => [(4 * i, false), (4 * i + 3, true)]

/-- The pairs of bottom points below the arcs numbered by `I`. -/
def arcPairs (I : List ℕ) : List (ℕ × ℕ) := I.map fun i => (4 * i + 1, 4 * i + 2)

/-- The state after the arcs numbered by `I`, the arc `i` with the bead `c i`. -/
def arcsState (c : ℕ → H) : List ℕ → BeadState k H → BeadState k H
  | [], st => st
  | i :: I, st => arcsState c I (st.cup (4 * i + 3) (4 * i) (c i))

/-- Vertical strands whose bottom points are joined in pairs are arcs. -/
lemma closePairs_arcPairs {μ : H →ₗ[k] k} {c : ℕ → H} :
    ∀ {I : List ℕ} {st : BeadState k H}, I.Nodup →
    (∀ i ∈ I, st.partner (4 * i + 1) = 4 * i ∧ st.partner (4 * i + 2) = 4 * i + 3 ∧
      st.word (4 * i) = 1 ∧ st.word (4 * i + 2) = 1) →
    st.closePairs μ (fun x => c (x / 4)) (arcPairs I) = arcsState c I st
  | [], _, _, _ => rfl
  | i :: I, st, hI, h => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h i List.mem_cons_self
    have key : st.join μ (4 * i + 1) (4 * i + 2) (c ((4 * i + 1) / 4)) =
        st.cup (4 * i + 3) (4 * i) (c i) := by
      rw [show (4 * i + 1) / 4 = i by omega, join_open μ (by omega)]
      simp only [BeadState.cup, h₁, h₂, h₃, h₄, one_mul, mul_one, BeadState.mk.injEq, and_true]
      exact Function.update_comm (by omega) _ _ _
    change (st.join μ (4 * i + 1) (4 * i + 2) (c ((4 * i + 1) / 4))).closePairs μ
      (fun x => c (x / 4)) (arcPairs I) = _
    rw [key]
    refine closePairs_arcPairs (List.nodup_cons.1 hI).2 fun j hj => ?_
    have hji : j ≠ i := fun e => (List.nodup_cons.1 hI).1 (e ▸ hj)
    obtain ⟨g₁, g₂, g₃, g₄⟩ := h j (List.mem_cons_of_mem _ hj)
    simp only [BeadState.cup, Function.update_apply]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

variable {R : H ⊗[k] H} {v : H} (hv : IsRibbonElement R v) {μ : H →ₗ[k] k}
  (hμ : ∀ x y : H, μ (x * y) = μ (y * x))

include hμ

/-- A curl on a small arc multiplies its bead by the inverse of the ribbon element, or by the
ribbon element when it is negative; several curls do this several times. -/
lemma value_curls (pos : Bool) : ∀ (j : ℕ) (w : List (Slice Unit (NoCoupon Unit)))
    (l : List (TangleEnd Unit)) {A : NamedLine} {st : BeadState k H} {x y : ℕ} (c : H),
    A.map Prod.snd = l.map Prod.snd → IsPath (l ++ bottomEnds 1) w [] →
    IsWellFormed (A ++ [(x, false), (y, true)]) (st.cup y x c) →
    value hv μ ((curls pos j).slices.map (Slice.whisker · l []) ++ w)
        (A ++ [(x, false), (y, true)]) (st.cup y x c) =
      value hv μ w (A ++ [(x, false), (y, true)])
        (st.cup y x (c * (((if pos then hv.isUnit.unit⁻¹ else hv.isUnit.unit) ^ j : Hˣ) : H)))
  | 0, w, l, A, st, x, y, c, _, _, _ => by simp [curls, SlicedTangle.id]
  | j + 1, w, l, A, st, x, y, c, hA, hp, hw => by
    have hpath : IsPath (l ++ bottomEnds 1) ((curl pos).slices.map (Slice.whisker · l []) ++ w)
        [] := by
      have h := (curl pos).isPath.whisker l []
      simp only [List.append_nil] at h
      exact h.append hp
    rw [show (curls pos (j + 1)).slices = (curls pos j).slices ++ (curl pos).slices from rfl,
      List.map_append, List.append_assoc, value_curls pos j _ l c hA hpath hw]
    set u : Hˣ := if pos then hv.isUnit.unit⁻¹ else hv.isUnit.unit with hu
    set c' := c * ((u ^ j : Hˣ) : H)
    have hw' : IsWellFormed (A ++ [(x, false), (y, true)]) (st.cup y x c') :=
      ⟨hw.nodup, hw.mem, hw.partner_partner⟩
    have key := value_curl_right hv μ (κ := Unit) (w := w) (t := l ++ bottomEnds 1)
      (l := l ++ [((), false)]) (r := []) (A := A ++ [(x, false)]) (B := []) (z := (y, true))
      (st := st.cup y x c') hμ ((), true) pos hp
      (by simpa using congrArg List.length hA) (by simp [hA]) rfl (by simpa using hw')
    simp only [List.append_assoc, List.cons_append, List.nil_append] at key
    simp only [curl, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      Slice.whisker, List.append_nil]
    refine key.trans (congrArg _ ?_)
    rw [put_true, bead_cup_end,
      show (if pos then ((hv.isUnit.unit⁻¹ : Hˣ) : H) else v) = (u : H) by
        cases pos <;> rfl]
    have hS : HopfAlgebra.antipode k (u : H) = u := by
      cases pos
      exacts [hv.antipode_eq, hv.reverse.antipode_eq]
    have hc : Commute (u : H) c' := by
      cases pos
      exacts [hv.mem_center c', Commute.units_inv_left
        (show Commute (hv.isUnit.unit : H) c' from hv.mem_center c')]
    rw [hS, hc.eq, mul_assoc, ← Units.val_mul, ← pow_succ]

/-- Reading the small arcs with curls below a bottom line. -/
lemma value_arcs : ∀ (n m : ℕ) (f : Fin n → ℤ) (c : ℕ → H)
    (w : List (Slice Unit (NoCoupon Unit))) (l : List (TangleEnd Unit)) {A : NamedLine}
    {st : BeadState k H},
    (∀ i : Fin n, c (m + i) = balancedElement hv * ((hv.isUnit.unit ^ (-f i) : Hˣ) : H)) →
    A.map Prod.snd = l.map Prod.snd → IsPath (l ++ bottomEnds n) w [] →
    IsWellFormed A st → (∀ z ∈ A, z.1 < 4 * m) →
    value hv μ ((framedArcs f).slices.map (Slice.whisker · l []) ++ w) A st =
      value hv μ w (A ++ arcPoints (List.range' m n)) (arcsState c (List.range' m n) st)
  | 0, m, f, c, w, l, A, st, _, _, _, _, _ => by simp [framedArcs, arcPoints, arcsState]
  | n + 1, m, f, c, w, l, A, st, hc₀, hA, hp, hw, hlt => by
    set g : Fin n → ℤ := fun i => f i.succ
    set rest := (framedArcs g).slices.map (Slice.whisker · (l ++ bottomEnds 1) []) ++ w with hrest
    have hsl : (framedArcs f).slices.map (Slice.whisker · l []) ++ w =
        (⟨l, .cup ((), false), []⟩ : Slice Unit (NoCoupon Unit)) ::
          ((curls (decide (0 < f 0)) (f 0).natAbs).slices.map (Slice.whisker · l []) ++ rest) := by
      simp [hrest, g, framedArcs, framedArc, SlicedTangle.tensor, SlicedTangle.comp,
        Slice.whisker, List.map_map, Function.comp_def]
    have hprest : IsPath (l ++ bottomEnds 1) rest [] := by
      have h := (framedArcs g).isPath.whisker (l ++ bottomEnds 1) []
      simp only [List.append_nil] at h
      refine h.append ?_
      simpa [bottomEnds, List.replicate_succ] using hp
    have hn : ∀ x, 4 * m ≤ x → x ∉ (A ++ []).map Prod.fst := fun x hx hm => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      have := hlt z (by simpa using hz)
      omega
    have hlen : A.length = l.length := by simpa using congrArg List.length hA
    have hw₁ := IsWellFormed.cupState hv (p := 4 * m) (q := 4 * m + 3) (A := A) (B := [])
      (by simpa using hw) (hn (4 * m) le_rfl) (hn (4 * m + 3) (by omega)) (by omega) false
    have hc := value_cup hv μ (r := []) ((), false)
      ((curls (decide (0 < f 0)) (f 0).natAbs).slices.map (Slice.whisker · l []) ++ rest)
      (B := []) hlen (by simpa using hw) (hn (4 * m) le_rfl) (hn (4 * m + 3) (by omega))
      (by omega)
    rw [List.append_nil] at hc
    rw [hsl, hc]
    simp only [cupState, cupValue, Bool.false_eq_true, if_false, Bool.not_false] at hw₁ ⊢
    rw [value_curls hv hμ _ _ _ _ _ hA hprest hw₁]
    have hbead : balancedElement hv * (((if decide (0 < f 0) = true then hv.isUnit.unit⁻¹
        else hv.isUnit.unit) ^ (f 0).natAbs : Hˣ) : H) = c m := by
      rw [show c m = _ from hc₀ 0, show -f 0 = if 0 < f 0 then -((f 0).natAbs : ℤ) else
        ((f 0).natAbs : ℤ) by split_ifs <;> omega]
      by_cases h : 0 < f 0 <;>
        simp only [h, decide_true, decide_false, Bool.false_eq_true, if_true, if_false, zpow_neg,
          zpow_natCast, inv_pow]
    have hw₂ : IsWellFormed (A ++ [(4 * m, false), (4 * m + 3, true)])
        (st.cup (4 * m + 3) (4 * m) (c m)) := ⟨hw₁.nodup, hw₁.mem, hw₁.partner_partner⟩
    rw [hbead, hrest, value_arcs n (m + 1) g c w _ (fun i => ?_) (by simp [hA])
        (by simpa [bottomEnds, List.replicate_succ] using hp)
        hw₂ ?_]
    · simp [List.range'_succ, arcPoints, arcsState]
    · intro z hz
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | rfl | rfl
      · have := hlt z hz; omega
      · simp
      · show 4 * m + 3 < 4 * (m + 1)
        omega
    · rw [← hc₀ i.succ]; congr 1; simp; omega

end BeadCalculus

namespace BottomTangleDiagram

open BeadCalculus SlicedTangle SlicedTangle.StrandTrace BeadState

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- An ad-invariant functional gives the closure of a bottom tangle with the framings `f` what the
functionals `x ↦ χ(v ^ (-f i) x)` give, factor by factor, to the universal invariant of the bottom
tangle. -/
theorem adInvariantEvaluation_framedClosure (hv : IsRibbonElement R v) {χ : H →ₗ[k] k}
    (hχ : IsAdInvariant χ) {n : ℕ} (T : BottomTangleDiagram n) (f : Fin n → ℤ) :
    adInvariantEvaluation hv χ hχ (T.framedClosure f) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i =>
          χ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit ^ (-f i) : Hˣ) : H))
        (universalInvariant hv T) := by
  set μ := χ ∘ₗ LinearMap.mulLeft k (HopfAlgebra.antipode k (balancedElement hv)) with hμdef
  have hμ : ∀ x y : H, μ (x * y) = μ (y * x) := fun x y => by
    have := congrArg hχ.onCoinvariants
      (universalQuantumTrace_cyclic (isPivotalElement_balancedElement hv) x y)
    simpa [μ, hχ.onCoinvariants_apply] using this
  have hG : ∀ x, μ (x * balancedElement hv) = χ x := fun x => by
    rw [hμ]
    simp [μ, ← mul_assoc,
      (isPivotalElement_balancedElement hv).isGroupLikeElem.antipode_mul_cancel]
  let e := Equiv.ofBijective _ T.bijective_component
  let name : Fin (initial (bottomEnds n)).numPieces × Bool → ℕ :=
    fun e => 2 * e.1.1 + if e.2 then 1 else 0
  let base : BeadState k H := ⟨fun x => if x % 2 = 0 then x + 1 else x - 1, fun _ => 1, 1⟩
  set I := List.range' 0 n
  have hI : (List.finRange n).map Fin.val = I := by
    simp [I, List.range_eq_range']
  have hends : (lineEnds (initial (bottomEnds n))).map (fun e => (name e, e.2)) = arcPoints I := by
    rw [lineEnds, List.map_ofFn, ofFn_bottomEnds, arcPoints, ← hI, List.flatMap_map]
    refine List.flatMap_congr fun i _ => ?_
    obtain ⟨h₁, h₂⟩ := get_bottomEnds i
    simp only [leftEnd, rightEnd] at h₁ h₂
    simp [name, StrandTrace.top, initial, leftEnd, rightEnd, h₁, h₂, -List.get_eq_getElem]
    omega
  have hbot : (lineBottom (initial (bottomEnds n))).map (fun e => (name e, e.2)) =
      pairsLine (arcPairs I) := by
    rw [lineBottom, List.map_ofFn, ofFn_bottomEnds, pairsLine, arcPairs, ← hI, List.flatMap_map,
      List.flatMap_map]
    refine List.flatMap_congr fun i _ => ?_
    obtain ⟨h₁, h₂⟩ := get_bottomEnds i
    simp only [leftEnd, rightEnd] at h₁ h₂
    simp [name, StrandTrace.bottom, initial, leftEnd, rightEnd, h₁, h₂, -List.get_eq_getElem]
    omega
  have hmem : ∀ e : Fin (initial (bottomEnds n)).numPieces × Bool,
      e ∈ lineEnds (initial (bottomEnds n)) ++ lineBottom (initial (bottomEnds n)) := by
    rintro ⟨j, d⟩
    refine List.mem_append.2 ?_
    by_cases hd : d = ((bottomEnds n).get j).2
    · exact Or.inl (List.mem_ofFn.2 ⟨j, Prod.ext rfl hd.symm⟩)
    · exact Or.inr (List.mem_ofFn.2 ⟨j, Prod.ext rfl (Bool.eq_not_of_ne hd).symm⟩)
  have hm : Models μ name (lineEnds (initial (bottomEnds n)) ++ lineBottom (initial (bottomEnds n)))
      (fun _ => 1) (arcPoints I ++ pairsLine (arcPairs I)) base := by
    refine ⟨?_, ?_, fun x _ y _ hxy => ?_, fun x _ => hmem _, fun x _ => ?_,
      fun i _ => by simp [base], ?_⟩
    · rw [List.map_append, hends, hbot]
    · rw [List.nodup_append, lineEnds, lineBottom, List.nodup_ofFn, List.nodup_ofFn]
      refine ⟨?_, ?_, ?_⟩
      · exact fun a b h => (congrArg Prod.fst h :)
      · exact fun a b h => (congrArg Prod.fst h :)
      intro x hx y hy hxy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨rfl, h⟩ : i = j ∧ _ := hxy
      exact Bool.eq_not_self _ |>.mp h
    · rcases x with ⟨i, _ | _⟩ <;> rcases y with ⟨j, _ | _⟩ <;> simp [name] at hxy <;>
        first
          | omega
          | (refine Prod.ext (Fin.ext ?_) rfl; simp; omega)
    · rcases x with ⟨i, _ | _⟩ <;> simp [name, base]
    · exact (Finset.prod_eq_one fun i _ => by simp [hmem]).symm
  set c : ℕ → H := fun i => if h : i < n then
    balancedElement hv * ((hv.isUnit.unit ^ (-f ⟨i, h⟩) : Hˣ) : H) else 1 with hc
  have key := value_closePairs_eq hv hμ (fun x => c (x / 4)) (arcPairs I) T.diagram.slices
    T.diagram.isPath _ _
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun i =>
      χ ∘ₗ LinearMap.mulLeft k ((hv.isUnit.unit ^ (-f i) : Hˣ) : H)) ∘ₗ
      (PiTensorProduct.reindex k (fun _ : Fin T.diagram.strandTrace.numPieces => H)
        e.symm).toLinearMap ∘ₗ PiTensorProduct.map fun _ => readFrom 0) ?_
    (by simp [arcPoints, I]) hm
  · rw [← value_eq_adInvariantEvaluation hv hχ]
    have hclose : base.closePairs μ (fun x => c (x / 4)) (arcPairs I) =
        arcsState c I base :=
      closePairs_arcPairs List.nodup_range' fun i _ => by
        refine ⟨?_, ?_, rfl, rfl⟩ <;> simp [base] <;> omega
    rw [hclose, ← addWord_tprod hv (crossingLegs hv) (fun _ e => e.1) (fun _ e => e.2)
      (crossingElement_eq_sum hv)] at key
    refine Eq.trans ?_ key
    rw [show (T.framedClosure f).slices =
      (framedArcs f).slices.map (Slice.whisker · [] []) ++ T.diagram.slices by
        simp [BottomTangleDiagram.framedClosure]]
    have hw₀ : IsWellFormed ([] : NamedLine) base := ⟨by simp, by simp, by simp⟩
    rw [value_congr_id hv μ _ (st := base) (st' := ⟨_root_.id, fun _ => 1, 1⟩) hw₀ rfl (by simp)
        (by simp),
      value_arcs hv hμ n 0 f c _ [] (fun i => by simp [hc]) rfl
        (by simpa using T.diagram.isPath) hw₀ (by simp)]
    rfl
  · intro g name' st' hst
    have hline := hst.line
    rw [lineBottom, List.map_ofFn, ofFn_bottomEnds] at hline
    have hP : arcPairs I = (List.finRange n).map fun i =>
        (name' (e i, true), name' (e i, false)) := by
      refine pairsLine_injective (hline.trans ?_)
      rw [pairsLine, List.flatMap_map]
      refine List.flatMap_congr fun i _ => ?_
      obtain ⟨h₁, h₂⟩ := get_bottomEnds i
      simp only [Function.comp_apply, h₁, h₂, Bool.not_false, Bool.not_true]
      exact congrArg (fun x => [(name' (x, true), true), (name' (e i, false), false)])
        (T.component_pair i)
    have hall : ∀ x d, (x, d) ∈ lineBottom T.diagram.strandTrace := fun x d => by
      obtain ⟨i, rfl⟩ := e.surjective x
      obtain ⟨h₁, h₂⟩ := get_bottomEnds i
      simp only [lineBottom, List.mem_ofFn]
      cases d
      · exact ⟨rightEnd i, Prod.ext rfl (congrArg (! ·) h₂)⟩
      · exact ⟨leftEnd i, Prod.ext (T.component_pair i) (congrArg (! ·) h₁)⟩
    rw [scalar_closePairs fun q hq => ?_, hst.scalar, hP]
    · simp only [List.map_map]
      refine (congrArg (· * _) (Finset.prod_eq_one fun i _ => if_pos (hall i false))).trans ?_
      rw [one_mul]
      refine Eq.trans ?_ (lift_reindex_map_tprod _ e g).symm
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      have hname : name' (e i, true) = 4 * i.1 + 1 := by
        rw [arcPairs, ← hI, List.map_map] at hP
        exact (congrArg Prod.fst (List.map_inj_left.1 hP i (List.mem_finRange i))).symm
      simp only [Function.comp_apply, hst.word _ (hall (e i) false), hname,
        show (4 * i.1 + 1) / 4 = i.1 by omega, readFrom_zero, LinearMap.comp_apply,
        LinearMap.mulLeft_apply, hc, dif_pos i.2, Fin.eta]
      rw [← mul_assoc, hμ, ← mul_assoc, hG]
      rfl
    · rw [hP] at hq
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
      exact hst.partner (e i, true) (hall _ _)

/-- An ad-invariant functional gives the plain closure of a bottom tangle what it gives, factor by
factor, to the universal invariant of the bottom tangle. -/
theorem adInvariantEvaluation_framedClosure_zero (hv : IsRibbonElement R v) {χ : H →ₗ[k] k}
    (hχ : IsAdInvariant χ) {n : ℕ} (T : BottomTangleDiagram n) :
    adInvariantEvaluation hv χ hχ (T.framedClosure 0) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap fun _ => χ)
        (universalInvariant hv T) := by
  rw [T.adInvariantEvaluation_framedClosure hv hχ 0]
  simp

end BottomTangleDiagram

end Canon

end
