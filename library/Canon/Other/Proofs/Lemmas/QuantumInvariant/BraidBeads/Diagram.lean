import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Closing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BraidBeads.Value

/-!
# The bead value of a closed braid diagram

The state sum of a braid word read from the other side and closed up on its right, as the labelled
closures draw it, is the value of the closed word: each of the nested maxima puts a `G⁻¹` between
the top and the bottom of one position.

## Main results

* `Canon.BeadCalculus.value_cupsWord`, `Canon.BeadCalculus.value_capsWord`
* `Canon.BraidBeads.value_strandLine`: the value of the word and the maxima on strands with beads.
* `Canon.BraidBeads.value_closeUp_cutClosure`: the value of the closed diagram.
-/

noncomputable section

open scoped TensorProduct
open Function Equiv

namespace Canon

open SlicedTangle BeadCalculus BeadCalculus.BeadState

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) (μ : H →ₗ[k] k) {κ : Type u}

namespace BeadCalculus

/-- The state after a new arc from the second to the first point of each pair. -/
def openPairs : List (ℕ × ℕ) → BeadState k H → BeadState k H
  | [], st => st
  | e :: P, st => openPairs P (st.cup e.1 e.2 1)

omit [CommRing k] [HopfAlgebra k H] in
/-- New arcs change only the points of the pairs. -/
lemma openPairs_apply_of_notMem : ∀ (P : List (ℕ × ℕ)) (st : BeadState k H) (z : ℕ),
    z ∉ P.map Prod.fst ++ P.map Prod.snd →
      (openPairs P st).partner z = st.partner z ∧ (openPairs P st).word z = st.word z
  | [], _, _, _ => ⟨rfl, rfl⟩
  | e :: P, st, z, h => by
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append, not_or] at h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    obtain ⟨i₁, i₂⟩ := openPairs_apply_of_notMem P (st.cup e.1 e.2 1) z (by simp [h₂, h₄])
    rw [openPairs, i₁, i₂]
    simp [BeadState.cup, update_of_ne, h₁, h₃]

omit [CommRing k] [HopfAlgebra k H] in
/-- New arcs join the points of each pair and carry no beads. -/
lemma openPairs_spec : ∀ (P : List (ℕ × ℕ)) (st : BeadState k H),
    (P.map Prod.fst ++ P.map Prod.snd).Nodup → ∀ e ∈ P,
      (openPairs P st).partner e.1 = e.2 ∧ (openPairs P st).partner e.2 = e.1 ∧
        (openPairs P st).word e.2 = 1
  | d :: P, st, hn, e, he => by
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.nodup_middle,
      List.mem_append, List.mem_cons, not_or] at hn
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄, hn⟩ := hn
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨i₁, -⟩ := openPairs_apply_of_notMem P (st.cup e.1 e.2 1) e.1 (by simp [h₁, h₃])
      obtain ⟨j₁, j₂⟩ := openPairs_apply_of_notMem P (st.cup e.1 e.2 1) e.2 (by simp [h₄])
      rw [openPairs, i₁, j₁, j₂]
      simp [BeadState.cup, h₂]
    · exact openPairs_spec P _ hn e he

omit [CommRing k] [HopfAlgebra k H] in
/-- New arcs leave the finished circles alone. -/
lemma scalar_openPairs : ∀ (P : List (ℕ × ℕ)) (st : BeadState k H),
    (openPairs P st).scalar = st.scalar
  | [], _ => rfl
  | e :: P, st => scalar_openPairs P (st.cup e.1 e.2 1)

/-- Nested minima of strands that leave upwards on the left. -/
theorem value_cupsWord : ∀ (s l r : List (TangleEnd κ)) (P : List (ℕ × ℕ))
    (w : List (Slice κ (NoCoupon κ))) {A B : NamedLine} {st : BeadState k H},
    (∀ a ∈ s, a.2 = true) → P.length = s.length → A.length = l.length →
    IsWellFormed (A ++ B) st → (P.map Prod.fst ++ P.map Prod.snd).Nodup →
    (∀ z ∈ P.map Prod.fst ++ P.map Prod.snd, z ∉ (A ++ B).map Prod.fst) →
    value hv μ ((cupsWord s).map (Slice.whisker · l r) ++ w) (A ++ B) st =
      value hv μ w (A ++ ((P.map fun e => (e.1, true)) ++
        (P.reverse.map fun e => (e.2, false)) ++ B)) (openPairs P st)
  | [], l, r, P, w, A, B, st, _, hl, _, _, _, _ => by
    rw [List.length_eq_zero_iff.1 hl]; rfl
  | a :: s, l, r, [], w, A, B, st, _, hl, _, _, _, _ => by simp at hl
  | a :: s, l, r, e :: P, w, A, B, st, hs, hl, hA, hw, hn, hd => by
    have ha := hs a List.mem_cons_self
    simp only [List.map_cons, List.cons_append, List.nodup_cons, List.nodup_middle,
      List.mem_append, List.mem_cons, not_or] at hn hd
    obtain ⟨⟨h₁, h₂, h₃⟩, h₄, hn⟩ := hn
    have he₁ := hd e.1 (.inl rfl)
    have he₂ := hd e.2 (.inr (.inr (.inl rfl)))
    have hfirst : cupsWord (Coupon := NoCoupon κ) (a :: s) =
        ⟨[], .cup a, []⟩ :: (cupsWord s).map (Slice.whisker · [a] [a.flip]) := rfl
    rw [hfirst, List.map_cons, List.cons_append, List.map_map]
    simp only [Function.comp_def, Slice.whisker_whisker]
    rw [show (⟨[], .cup a, []⟩ : Slice κ (NoCoupon κ)).whisker l r = ⟨l, .cup a, r⟩ by
      simp [Slice.whisker]]
    have hw' := hw.cupState hv (p := e.1) (q := e.2) he₁ he₂ h₂ a.2
    rw [value_cup hv μ a _ hA hw he₁ he₂ h₂]
    rw [ha] at hw' ⊢
    simp only [cupState, cupValue, if_true, Bool.not_true] at hw' ⊢
    rw [show A ++ (e.1, true) :: (e.2, false) :: B =
      (A ++ [(e.1, true)]) ++ ((e.2, false) :: B) by simp] at hw' ⊢
    refine (value_cupsWord s (l ++ [a]) ([a.flip] ++ r) P w (fun b hb => hs b (.tail _ hb))
      (by simpa using hl) (by simp [hA]) hw' hn fun z hz => ?_).trans ?_
    · have h' := hd z (by
        rcases List.mem_append.1 hz with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr h)))
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, not_or] at h' ⊢
      refine ⟨⟨h'.1, ?_⟩, ?_, h'.2⟩
      · rintro rfl; exact (List.mem_append.1 hz).elim h₁ h₃
      · rintro rfl; exact (List.mem_append.1 hz).elim h₄.1 h₄.2
    · simp [openPairs, List.append_assoc]

/-- Joining pairs one list after the other. -/
lemma closePairs_append {c : ℕ → H} : ∀ (P Q : List (ℕ × ℕ)) (st : BeadState k H),
    st.closePairs μ c (P ++ Q) = (st.closePairs μ c P).closePairs μ c Q
  | [], _, _ => rfl
  | e :: P, Q, st => closePairs_append P Q (st.join μ e.1 e.2 (c e.1))

/-- Nested maxima of strands that arrive upwards on the left close the pairs from the inside. -/
theorem value_capsWord : ∀ (s l r : List (TangleEnd κ)) (P : List (ℕ × ℕ))
    (w : List (Slice κ (NoCoupon κ))) {A B : NamedLine} {st : BeadState k H},
    (∀ a ∈ s, a.2 = true) → P.length = s.length → A.length = l.length →
    value hv μ ((capsWord s).map (Slice.whisker · l r) ++ w)
        (A ++ ((P.map fun e => (e.1, true)) ++ (P.reverse.map fun e => (e.2, false)) ++ B)) st =
      value hv μ w (A ++ B)
        (st.closePairs μ (fun _ => HopfAlgebra.antipode k (balancedElement hv)) P.reverse)
  | [], l, r, P, w, A, B, st, _, hl, _ => by
    rw [List.length_eq_zero_iff.1 hl]; rfl
  | a :: s, l, r, [], w, A, B, st, _, hl, _ => by simp at hl
  | a :: s, l, r, e :: P, w, A, B, st, hs, hl, hA => by
    have ha := hs a List.mem_cons_self
    have hlast : capsWord (Coupon := NoCoupon κ) (a :: s) =
        (capsWord s).map (Slice.whisker · [a] [a.flip]) ++ [⟨[], .cap a, []⟩] := rfl
    rw [hlast, List.map_append, List.map_map, List.append_assoc]
    simp only [Function.comp_def, Slice.whisker_whisker]
    rw [show A ++ ((((e :: P).map fun e => (e.1, true)) ++
        ((e :: P).reverse.map fun e => (e.2, false))) ++ B) =
      (A ++ [(e.1, true)]) ++ ((P.map fun e => (e.1, true)) ++
        (P.reverse.map fun e => (e.2, false)) ++ ((e.2, false) :: B)) by simp]
    refine (value_capsWord s (l ++ [a]) ([a.flip] ++ r) P _ (fun b hb => hs b (.tail _ hb))
      (by simpa using hl) (by simp [hA])).trans ?_
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.append_assoc]
    rw [show (⟨[], .cap a, []⟩ : Slice κ (NoCoupon κ)).whisker l r = ⟨l, .cap a, r⟩ by
      simp [Slice.whisker], value_cap hv μ a _ hA (by simp), List.reverse_cons, closePairs_append]
    simp [capState, capValue, BeadState.closePairs]



end BeadCalculus

namespace BraidBeads

open BraidGroup BraidWord CableFormula
variable {n : ℕ}

/-- The name of the lower end of the strand from the position `p` at the top. -/
abbrev startName (p : Fin n) : ℕ := n + p

/-- The strands from the positions at the top carry `g`: the arc from the point `n + p` ends at
the point `p`. -/
def strandState (g : Fin n → H) : BeadState k H where
  partner z := if z < n then n + z else z - n
  word z := if h : n ≤ z ∧ z < n + n then g ⟨z - n, by omega⟩ else 1
  scalar := 1

/-- The line of upward points that has the upper end of the strand `ρ q` at the position `q`, the
positions from the other side. -/
def strandLine (ρ : Perm (Fin n)) : NamedLine := List.ofFn fun j => (((ρ j.rev : Fin n) : ℕ), true)

/-- The downward points beside it. -/
def returnLine (n : ℕ) : NamedLine := (List.finRange n).map fun q => (startName q, false)

omit [HopfAlgebra k H] in
lemma strandState_bead (g : Fin n → H) (p : Fin n) (h : H) :
    (strandState (k := k) g).bead ((p : ℕ), true) h =
      strandState (update g p (h * g p)) := by
  simp only [BeadState.bead, BeadState.setWord, BeadState.start, strandState, p.isLt, if_true]
  congr 1
  funext z
  by_cases hz : z = n + p
  · subst hz; simp
  rw [update_of_ne hz]
  by_cases hz' : n ≤ z ∧ z < n + n
  · rw [dif_pos hz', dif_pos hz', update_of_ne]
    intro e
    exact hz (by have := congrArg Fin.val e; simp at this; omega)
  · rw [dif_neg hz', dif_neg hz']

/-- The scalar after the positions in `qs` are closed up, `π` carrying each to the position above
the end of which it is joined and `ν p` naming the end of the strand from `p`: the value along
lists that run against `π`. -/
theorem scalar_closeStrands {c : H} (hμ : ∀ a b, μ (a * b) = μ (b * a)) :
    ∀ (qs : List (Fin n)) (π : Perm (Fin n)) (ν : Fin n → Fin n) (g : Fin n → H)
      (st : BeadState k H) (C : List (List (Fin n))),
      qs.Nodup → C.flatten.Perm qs → (∀ l ∈ C, l ≠ []) → (∀ l ∈ C, (l.rotate 1).map π = l) →
      (∀ p ∈ qs, st.partner (ν p) = startName p ∧ st.partner (startName p) = ν p ∧
        st.word (startName p) = g p) →
      Set.InjOn ν {p | p ∈ qs} →
      (st.closePairs μ (fun _ => c) (qs.map fun q => ((ν (π q) : ℕ), startName q))).scalar =
        st.scalar * listsValue μ C fun p => g p * c
  | [], π, ν, g, st, C, _, hC, hne, _, _, _ => by
    obtain rfl : C = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl =>
      hne l hl (List.flatten_eq_nil_iff.1 hC.eq_nil l hl)
    simp [BeadState.closePairs]
  | q :: qs, π, ν, g, st, C, hnd, hC, hne, hmap, hst, hinj => by
    obtain ⟨l, hl, hql⟩ := List.mem_flatten.1 (hC.mem_iff.2 List.mem_cons_self)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.1 hql
    set C' := C.erase l with hC'
    have hperm : C.Perm (l :: C') := List.perm_cons_erase hl
    -- start the cycle of `q` there
    have hrot : l.rotate i = q :: (l.rotate i).tail := by
      obtain ⟨hi, hi'⟩ := hi
      rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi, hi']
      rfl
    set t := (l.rotate i).tail with ht
    have htmap : ((q :: t).rotate 1).map π = q :: t := by
      rw [← hrot, List.rotate_rotate, add_comm, ← List.rotate_rotate, List.map_rotate,
        hmap l hl]
    have hflat : ((q :: t) :: C').flatten.Perm (q :: qs) := by
      refine List.Perm.trans ?_ hC
      refine List.Perm.trans ?_ (hperm.flatten).symm
      rw [← hrot, List.flatten_cons, List.flatten_cons]
      exact (l.rotate_perm i).append_right _
    have hval : listsValue μ C (fun p => g p * c) =
        μ (listWord (q :: t) fun p => g p * c) * listsValue μ C' fun p => g p * c := by
      rw [listsValue, (hperm.map _).prod_eq, List.map_cons, List.prod_cons, ← hrot,
        listWord_rotated hμ ⟨i, rfl⟩]
      rfl
    rw [List.flatten_cons, List.cons_append, List.perm_cons] at hflat
    obtain ⟨hqn, hnd⟩ := List.nodup_cons.1 hnd
    have hsub : ∀ m ∈ C', ∀ x ∈ m, x ∈ qs ∧ x ∉ t := fun m hm x hx => by
      have hx' : x ∈ C'.flatten := List.mem_flatten.2 ⟨m, hm, hx⟩
      exact ⟨hflat.subset (List.mem_append_right _ hx'),
        fun h => List.disjoint_of_nodup_append (hflat.symm.nodup hnd) h hx'⟩
    have hmap' : ∀ m ∈ C', (m.rotate 1).map π = m := fun m hm => hmap m (List.mem_of_mem_erase hm)
    have hne' : ∀ m ∈ C', m ≠ [] := fun m hm => hne m (List.mem_of_mem_erase hm)
    simp only [List.map_cons, BeadState.closePairs]
    rw [List.rotate_cons_succ, List.rotate_zero, List.map_append] at htmap
    rcases List.eq_nil_or_concat t with hnil | ⟨m, p, htc⟩
    · -- the strand closes into a circle
      rw [hnil] at htmap hflat hval
      have hπ : π q = q := by simpa using htmap
      rw [hπ, join_closed μ (hst q List.mem_cons_self).1, (hst q List.mem_cons_self).2.2]
      refine (scalar_closeStrands hμ qs π ν g { st with scalar := st.scalar * μ (g q * c) }
        C' hnd (by simpa using hflat) hne' hmap' (fun x hx => hst x (.tail _ hx))
        (hinj.mono fun x hx => .tail _ hx)).trans ?_
      rw [hval]
      simp [listWord, mul_assoc]
    · -- the strand is joined to the next one
      rw [List.concat_eq_append] at htc
      rw [htc] at htmap hflat hval hsub
      have htmap' : (m.map π ++ [π p]) ++ [π q] = (q :: m) ++ [p] := by simpa using htmap
      obtain ⟨htl, hπ'⟩ := List.append_inj' htmap' rfl
      have hπ : π q = p := by simpa using hπ'
      have hpm : p ∈ qs := hflat.subset (by simp)
      have hqp : π q ≠ q := fun e => hqn (e ▸ hπ ▸ hpm)
      obtain ⟨hp₁, hp₂, hp₃⟩ := hst p (.tail _ hpm)
      obtain ⟨hq₁, hq₂, hq₃⟩ := hst q List.mem_cons_self
      have hne₀ : st.partner (ν p) ≠ startName q := by
        rw [hp₁]
        exact fun e => hqp (hπ.trans (Fin.ext (by simpa [startName] using e)))
      rw [hπ, join_open μ hne₀, hp₁, hq₂, hq₃, hp₃]
      set ν' := update ν p (ν q) with hν'
      set g' := update g p (g q * c * g p) with hg'
      set σ := swap p q * π with hσ
      have hkey : (qs.map fun x => ((ν (π x) : ℕ), startName x)) =
          qs.map fun x => ((ν' (σ x) : ℕ), startName x) := List.map_congr_left fun x hx => by
        have hxq : x ≠ q := fun e => hqn (e ▸ hx)
        by_cases e : π x = q
        · simp [hσ, hν', e]
        · have hxp : π x ≠ p := fun h => hxq (π.injective (h.trans hπ.symm))
          simp [hσ, hν', swap_apply_of_ne_of_ne hxp e, hxp]
      have hσe : ∀ x, x ≠ q → π x ≠ q → σ x = π x := fun x h₁ h₂ =>
        swap_apply_of_ne_of_ne (fun h => h₁ (π.injective (h.trans hπ.symm))) h₂
      have hnd' := hflat.symm.nodup hnd
      rw [hkey]
      refine (scalar_closeStrands hμ qs σ ν' g' _ ((m ++ [p]) :: C') hnd hflat
        (fun l hl => ?_) (fun l hl => ?_) (fun x hx => ?_) (fun a ha b hb e => ?_)).trans ?_
      · rcases List.mem_cons.1 hl with rfl | hl
        exacts [by simp, hne' l hl]
      · rcases List.mem_cons.1 hl with rfl | hl
        · rcases m with _ | ⟨a, m⟩
          · simp only [List.map_nil, List.nil_append, List.cons.injEq, and_true] at htl
            simp [hσ, htl]
          · simp only [List.map_cons, List.cons_append, List.cons.injEq] at htl
            obtain ⟨ha, htail⟩ := htl
            have hσa : σ a = p := by rw [hσ, Perm.mul_apply, ha, swap_apply_right]
            have hw : (m ++ [p]).map σ = (m ++ [p]).map π := List.map_congr_left fun x hx => by
              have hxq : x ≠ q := fun e => hqn (hflat.subset
                (List.mem_append_left _ (List.mem_cons_of_mem _ (e ▸ hx))))
              refine hσe x hxq fun e => ?_
              have hnd'' := (List.nodup_append.1 hnd').1
              rw [List.cons_append, List.nodup_cons] at hnd''
              exact hnd''.1 (π.injective (e.trans ha.symm) ▸ hx)
            rw [List.cons_append, List.rotate_cons_succ, List.rotate_zero, List.map_append, hw]
            simp [hσa, htail]
        · refine (List.map_congr_left fun x hx => ?_).trans (hmap' l hl)
          rw [List.mem_rotate] at hx
          have hπx : π x ∈ l := by
            have := List.mem_map_of_mem (f := π) (List.mem_rotate.2 hx : x ∈ l.rotate 1)
            rwa [hmap' l hl] at this
          exact hσe x (fun e => hqn (e ▸ (hsub l hl x hx).1))
            fun e => hqn (e ▸ (hsub l hl _ hπx).1)
      · have hxq : x ≠ q := fun e => hqn (e ▸ hx)
        obtain ⟨h₁, h₂, h₃⟩ := hst x (.tail _ hx)
        by_cases e : x = p
        · subst e
          have : (ν q : ℕ) ≠ startName x := by simp only [startName]; omega
          simp [hν', hg', this.symm]
        · have a₁ : (ν x : ℕ) ≠ ν q := fun h =>
            hxq (hinj (List.mem_cons_of_mem _ hx) List.mem_cons_self (Fin.ext h))
          have a₂ : (ν x : ℕ) ≠ startName p := by simp only [startName]; omega
          have a₃ : startName x ≠ (ν q : ℕ) := by simp only [startName]; omega
          have a₄ : startName x ≠ startName p := fun h => e (Fin.ext (by simpa [startName] using h))
          refine ⟨?_, ?_, ?_⟩ <;>
            simp only [hν', hg', update_of_ne e, update_of_ne a₁, update_of_ne a₂, update_of_ne a₃,
              update_of_ne a₄, h₁, h₂, h₃]
      · have key : ∀ x ∈ qs, ν' x = ν q → x = p := fun x hx h => by
          by_contra e
          rw [hν', update_of_ne e] at h
          have hxq : x = q := hinj (List.mem_cons_of_mem _ hx) List.mem_cons_self h
          exact hqn (hxq ▸ hx)
        by_cases e₁ : a = p
        · subst e₁
          exact (key b hb (e.symm.trans (by simp [hν']))).symm
        · by_cases e₂ : b = p
          · subst e₂
            exact key a ha (e.trans (by simp [hν']))
          · rw [hν', update_of_ne e₁, update_of_ne e₂] at e
            exact hinj (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) e
      · rw [hval, listsValue_cons]
        have hd := hnd'
        rw [List.nodup_append] at hd
        obtain ⟨hmp, -, hdis⟩ := hd
        have hpm' : ∀ x ∈ m, x ≠ p := fun x hx e =>
          (List.nodup_append.1 hmp).2.2 x hx p (by simp) e
        have h₁ : listsValue μ C' (fun x => g' x * c) = listsValue μ C' fun x => g x * c :=
          listsValue_congr fun x hx => by
            rw [hg', update_of_ne (hdis p (by simp) x hx).symm]
        have h₂ : μ (listWord (m ++ [p]) fun x => g' x * c) =
            μ (listWord (q :: (m ++ [p])) fun x => g x * c) := by
          rw [listWord_cons, hμ (listWord _ _) (g q * c), listWord_append, listWord_append,
            listWord_congr (l := m) (g := fun x => g x * c) fun x hx => by
              rw [hg', update_of_ne (hpm' x hx)]]
          simp [listWord, hg', mul_assoc]
        rw [h₁, h₂]
/-- Two legs on different strands as a tensor of beads. -/
lemma legs_eq_tprod {ι : Type*} [DecidableEq ι] {p q : ι} (h : p ≠ q) (a b : H) :
    legs k p q (a ⊗ₜ[k] b) =
      PiTensorProduct.tprod k (update (update (1 : ι → H) q b) p a) := by
  rw [legs_tmul, single_eq_tprod, single_eq_tprod, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext r
  by_cases hp : r = p <;> by_cases hq : r = q <;>
    simp_all [Pi.mulSingle]

/-- Renaming twice. -/
lemma rename_rename (π τ : Perm (Fin n)) (x : ⨂[k] _ : Fin n, H) :
    rename π (rename τ x) = rename (π * τ) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, rename_tprod]
    rfl
  | add x y hx hy => simp [hx, hy]

/-- The beads of a word with one more letter in front. -/
lemma wordBeads_cons [NeZero n] (l : Fin (n - 1) × Bool) (w : BraidWord n) :
    wordBeads hv (l :: w : BraidWord n) = rename (Equiv.swap (left l.1) (right l.1))
      (wordBeads hv w) * BraidBeads.letterBeads hv l.2 (left l.1) (right l.1) := by
  rw [show (l :: w : BraidWord n) = ([l] ++ w : List _) from rfl, wordBeads_append,
    toPerm_ofWord_cons, ofWord_nil, map_one, mul_one]
  congr 1
  have hlt : (l.1 : ℕ) + 1 < n := by have := l.1.isLt; omega
  have h₀ : topName (l.1 : ℕ) = left l.1 :=
    Fin.ext (by simp [topName, left, Nat.mod_eq_of_lt (show (l.1 : ℕ) < n by omega)])
  have h₁ : topName ((l.1 : ℕ) + 1) = right l.1 :=
    Fin.ext (by simp [topName, right, Nat.mod_eq_of_lt hlt])
  simp [wordBeads, natLetters, strandBeads, h₀, h₁]

/-- Renaming by the identity. -/
lemma rename_one_perm (x : ⨂[k] _ : Fin n, H) : rename (1 : Perm (Fin n)) x = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    simp only [map_smul, rename_tprod]
    rfl
  | add x y hx hy => simp [hx, hy]

/-- The maxima on strands with beads: `μ` along the strands. -/
theorem value_capsWord_strandLine (hμ : ∀ a b, μ (a * b) = μ (b * a)) (ρ : Perm (Fin n))
    (g : Fin n → H) (s : List (TangleEnd κ)) (hs : ∀ a ∈ s, a.2 = true) (hl : s.length = n) :
    value hv μ (capsWord s) (strandLine ρ ++ returnLine n) (strandState g) =
      cycleTrace μ ρ⁻¹ (PiTensorProduct.tprod k g * closingBeads hv (Fin n)) := by
  set Q := (List.finRange n).map fun q => (((ρ q : Fin n) : ℕ), startName q) with hQ
  have h₁ : (Q.reverse.map fun e => (e.1, true)) = strandLine ρ := by
    refine List.ext_getElem (by simp [hQ, strandLine]) fun i hi _ => ?_
    simp only [hQ, List.length_map, List.length_reverse, List.length_finRange] at hi
    simp only [hQ, strandLine, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      List.getElem_ofFn, List.length_map, List.length_finRange]
    congr 4
    ext; simp
    omega
  have h₂ : (Q.reverse.reverse.map fun e => (e.2, false)) = returnLine n := by
    simp [hQ, returnLine, Function.comp_def]
  have h := value_capsWord hv μ s [] [] Q.reverse [] (A := []) (B := [])
    (st := strandState g) hs (by simp [hQ, hl]) rfl
  simp only [Slice.whisker_nil, List.map_id', List.append_nil, List.nil_append] at h
  rw [h₁, h₂] at h
  rw [h, List.reverse_reverse, closingBeads, PiTensorProduct.tprod_mul_tprod, cycleTrace_tprod]
  have hC := isCycleList_cycleList ρ⁻¹
  change BeadState.scalar _ = _
  refine (scalar_closeStrands μ hμ (List.finRange n) ρ id g (strandState g) (cycleList ρ⁻¹)
    (List.nodup_finRange n)
    ((List.perm_ext_iff_of_nodup hC.nodup (List.nodup_finRange n)).2 fun x => by simp [hC.mem])
    hC.ne_nil (fun l hl => ?_) (fun p _ => ?_) fun _ _ _ _ e => e).trans (one_mul _)
  · rw [← hC.map_eq l hl, List.map_map]
    simp [Function.comp_def]
  · simp [strandState, startName, p.isLt]

variable {m : ℕ}

/-- The letters, read from the other side, on strands with beads, then the maxima. -/
theorem value_strandLine (hμ : ∀ a b, μ (a * b) = μ (b * a)) (r s : List (TangleEnd κ))
    (hs : ∀ a ∈ s, a.2 = true) (hl : s.length = m + 1) :
    ∀ (w : BraidWord (m + 1)) (c : Fin (m + 1) → κ) (ρ : Perm (Fin (m + 1)))
      (g : Fin (m + 1) → H),
      value hv μ ((wordSlices c (w.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1))).map
          (Slice.whisker · [] r) ++ capsWord s)
          (strandLine ρ ++ returnLine (m + 1)) (strandState g) =
        cycleTrace μ (ρ * toPerm (ofWord w))⁻¹
          (rename ρ (wordBeads hv w) * PiTensorProduct.tprod k g * closingBeads hv (Fin (m + 1)))
  | [], c, ρ, g => by
    simp only [List.map_nil, wordSlices_nil, List.nil_append, wordBeads, natLetters,
      strandBeads_nil, map_one, one_mul, ofWord_nil, mul_one]
    exact value_capsWord_strandLine hv μ hμ ρ g s hs hl
  | (e, b) :: w, c, ρ, g => by
    have he : (e : ℕ) < m + 1 - 1 := e.isLt
    set a := ρ (left e) with ha
    set d := ρ (right e) with hd
    have had : a ≠ d := ρ.injective.ne (left_ne_right e)
    set A := (strandLine ρ).take e.rev.val with hA
    set B := (strandLine ρ).drop (e.rev.val + 2) ++ returnLine (m + 1) with hB
    have hAl : A.length = e.rev.val := by simp [hA, strandLine]; omega
    have hj₀ : (⟨e.rev.val, by omega⟩ : Fin (m + 1)).rev = right e := by
      ext; simp [right]; omega
    have hj₁ : (⟨e.rev.val + 1, by omega⟩ : Fin (m + 1)).rev = left e := by
      ext; simp [left]; omega
    have hsplit : ∀ τ : Perm (Fin (m + 1)), strandLine τ = (strandLine τ).take e.rev.val ++
        (((τ (right e) : Fin (m + 1)) : ℕ), true) :: (((τ (left e) : Fin (m + 1)) : ℕ), true) ::
          (strandLine τ).drop (e.rev.val + 2) := fun τ => by
      conv_lhs =>
        rw [← List.take_append_drop e.rev.val (strandLine τ),
          List.drop_eq_getElem_cons (by simp [strandLine]),
          List.drop_eq_getElem_cons (i := e.rev.val + 1) (by simp [strandLine]; omega)]
      simp only [strandLine, List.getElem_ofFn, hj₀, hj₁]
    have hsame : ∀ j : Fin (m + 1), (j : ℕ) ≠ e.rev.val → (j : ℕ) ≠ e.rev.val + 1 →
        ((ρ * swap (left e) (right e) : Perm _) j.rev) = ρ j.rev := fun j h₀ h₁ => by
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne]
      · exact fun h => h₁ (congrArg Fin.val ((Fin.rev_inj).1 (h.trans hj₁.symm)))
      · exact fun h => h₀ (congrArg Fin.val ((Fin.rev_inj).1 (h.trans hj₀.symm)))
    have hpre : strandLine ρ ++ returnLine (m + 1) =
        A ++ ((d : ℕ), true) :: ((a : ℕ), true) :: B := by
      rw [hsplit ρ, hA, hB]
      simp [List.append_assoc, ha, hd]
    have hpost : strandLine (ρ * swap (left e) (right e)) ++ returnLine (m + 1) =
        A ++ ((a : ℕ), true) :: ((d : ℕ), true) :: B := by
      rw [hsplit, hA, hB]
      have h₁ : (strandLine (ρ * swap (left e) (right e))).take e.rev.val =
          (strandLine ρ).take e.rev.val := List.ext_getElem (by simp [strandLine]) fun i h _ => by
        simp only [strandLine, List.length_take, List.length_ofFn, Nat.lt_min] at h
        simp only [strandLine, List.getElem_take, List.getElem_ofFn]
        rw [hsame _ ?_ ?_] <;> dsimp only <;> omega
      have h₂ : (strandLine (ρ * swap (left e) (right e))).drop (e.rev.val + 2) =
          (strandLine ρ).drop (e.rev.val + 2) :=
        List.ext_getElem (by simp [strandLine]) fun i h _ => by
        simp only [strandLine, List.length_drop, List.length_ofFn] at h
        simp only [strandLine, List.getElem_drop, List.getElem_ofFn]
        rw [hsame _ ?_ ?_] <;> dsimp only <;> omega
      rw [h₁, h₂]
      simp [List.append_assoc, ha, hd]
    have hcons : ((e, b) :: w : BraidWord (m + 1)).map (Prod.map Fin.rev _root_.id) =
        (e.rev, b) :: w.map (Prod.map Fin.rev _root_.id) := rfl
    rw [hcons]
    simp only [wordSlices_cons, List.map_cons, List.cons_append]
    rw [show (letterSlice (Coupon := NoCoupon κ) c (e.rev, b)).whisker [] r =
      ⟨(upEnds c).take e.rev, .crossing (c (Fin.castSucc e.rev), true) (c (Fin.succ e.rev), true) b,
        (upEnds c).drop (e.rev + 2) ++ r⟩ from rfl]
    rw [hpre, value_crossing hv μ _ _ _ _ (by simp [hAl, upEnds_eq_ofFn]; omega), ← hpost]
    set f : H × H → Fin (m + 1) → H := fun x => if b then
        update (update g d (HopfAlgebra.antipode k x.2 * g d)) a (HopfAlgebra.antipode k x.1 * g a)
      else
        update (update g a (HopfAlgebra.antipode k x.2 * g a)) d (HopfAlgebra.antipode k x.1 * g d)
    have hcs : ∀ x : H × H,
        crossState b ((d : ℕ), true) ((a : ℕ), true) x (strandState (k := k) g) =
          strandState (f x) := fun x => by
      cases b <;> simp [crossState, f, strandState_bead, update_of_ne, had, had.symm]
    simp only [hcs]
    rw [Finset.sum_congr rfl fun x _ =>
      value_strandLine hμ r s hs hl w (coloursAbove c e.rev) (ρ * swap (left e) (right e)) (f x),
      ← map_sum (cycleTrace μ _), ← Finset.sum_mul, ← Finset.mul_sum]
    have hf : ∑ x ∈ crossingLegs hv b, PiTensorProduct.tprod k (f x) =
        rename ρ (BraidBeads.letterBeads hv b (left e) (right e)) *
          PiTensorProduct.tprod k g := by
      have hlett : rename ρ (BraidBeads.letterBeads hv b (left e) (right e)) =
          if b then legs k a d (crossingElement hv b)
          else legs k d a (crossingElement hv b) := by
        unfold BraidBeads.letterBeads
        cases b <;> simp [rename_legs, ha, hd]
      rw [hlett, ← map_antipode_crossingElement hv b, crossingElement_eq_sum hv b]
      simp only [map_sum, TensorProduct.map_tmul]
      cases b
      · simp only [Bool.false_eq_true, if_false, f, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [legs_eq_tprod had.symm, PiTensorProduct.tprod_mul_tprod]
        refine congrArg _ (funext fun p => ?_)
        rw [Pi.mul_apply]
        by_cases h₁ : p = d
        · subst h₁; simp
        by_cases h₂ : p = a
        · subst h₂; simp [h₁]
        simp [h₁, h₂]
      · simp only [if_true, f, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [legs_eq_tprod had, PiTensorProduct.tprod_mul_tprod]
        refine congrArg _ (funext fun p => ?_)
        rw [Pi.mul_apply]
        by_cases h₁ : p = a
        · subst h₁; simp
        by_cases h₂ : p = d
        · subst h₂; simp [h₁]
        simp [h₁, h₂]
    rw [hf, wordBeads_cons, map_mul (rename ρ), rename_rename, toPerm_ofWord_cons]
    simp only [mul_assoc]

/-- The minima start the strands from the positions at the top, without beads. -/
theorem value_cupsWord_start (c : Fin (m + 1) → κ) (W : List (Slice κ (NoCoupon κ))) :
    value hv μ (cupsWord (upEnds c) ++ W) [] ⟨id, fun _ => 1, 1⟩ =
      value hv μ W (strandLine (1 : Perm (Fin (m + 1))) ++ returnLine (m + 1))
        (strandState (1 : Fin (m + 1) → H)) := by
  set s := upEnds c with hs
  have hup : ∀ a ∈ s, a.2 = true := by simp [hs, upEnds_eq_ofFn]
  have hl : s.length = m + 1 := by simp [hs, upEnds_eq_ofFn]
  set Q := (List.finRange (m + 1)).map fun q : Fin (m + 1) => ((q : ℕ), startName q) with hQ
  have hnd : (Q.reverse.map Prod.fst ++ Q.reverse.map Prod.snd).Nodup := by
    simp only [hQ, List.map_reverse, List.map_map, List.nodup_append, List.nodup_reverse]
    refine ⟨(List.nodup_finRange _).map fun a b e => Fin.ext e,
      (List.nodup_finRange _).map fun a b e => Fin.ext (by simpa [startName] using e),
      fun a ha b hb => ?_⟩
    simp [startName] at ha hb
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    omega
  have h₁ : (Q.reverse.map fun e => (e.1, true)) = strandLine (1 : Perm (Fin (m + 1))) := by
    refine List.ext_getElem (by simp [hQ, strandLine]) fun i hi _ => ?_
    simp only [hQ, List.length_map, List.length_reverse, List.length_finRange] at hi
    simp only [hQ, strandLine, List.getElem_map, List.getElem_reverse, List.getElem_finRange,
      List.getElem_ofFn, List.length_map, List.length_finRange]
    simp
  have h₂ : (Q.reverse.reverse.map fun e => (e.2, false)) = returnLine (m + 1) := by
    simp [hQ, returnLine, Function.comp_def]
  have key := value_cupsWord hv μ s [] [] Q.reverse
    W
    (A := []) (B := []) (st := (⟨id, fun _ => 1, 1⟩ : BeadState k H)) hup (by simp [hQ, hl]) rfl
    ⟨by simp, by simp, by simp⟩ hnd (by simp)
  simp only [List.nil_append, List.append_nil, h₁, h₂] at key
  have hstart : strandLine (1 : Perm (Fin (m + 1))) ++ returnLine (m + 1) =
      (Q.reverse.map fun e => (e.1, true)) ++ (Q.reverse.reverse.map fun e => (e.2, false)) := by
    rw [h₁, h₂]
  have hagree : AgreesOn (strandLine (1 : Perm (Fin (m + 1))) ++ returnLine (m + 1))
      (openPairs Q.reverse (⟨id, fun _ => 1, 1⟩ : BeadState k H))
      (strandState (k := k) (1 : Fin (m + 1) → H)) := by
    refine agreesOn_iff.2 ⟨by simp [scalar_openPairs, strandState], ?_, ?_⟩
    all_goals
      intro x hx
      rw [hstart, List.mem_append] at hx
      simp only [List.mem_map, List.mem_reverse, hQ, List.mem_finRange, true_and] at hx
      rcases hx with ⟨-, ⟨q, rfl⟩, rfl⟩ | ⟨-, ⟨q, rfl⟩, rfl⟩
      all_goals
        obtain ⟨e₁, e₂, e₃⟩ := openPairs_spec Q.reverse
          (⟨id, fun _ => 1, 1⟩ : BeadState k H) hnd ((q : ℕ), startName q) (by simp [hQ])
        simp only at e₁ e₂ e₃
        have := q.isLt
        simp [strandState, e₁, e₂, e₃, startName]
        try omega
  have hwf : IsWellFormed (strandLine (1 : Perm (Fin (m + 1))) ++ returnLine (m + 1))
      (openPairs Q.reverse (⟨id, fun _ => 1, 1⟩ : BeadState k H)) := by
    refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hstart, List.map_append, List.map_map, List.map_map]
      exact ((List.Perm.refl _).append ((List.reverse_perm _).map _)).nodup_iff.2 hnd
    all_goals
      rw [hstart, List.mem_append] at hx
      simp only [List.mem_map, List.mem_reverse, hQ, List.mem_finRange, true_and] at hx
      rcases hx with ⟨-, ⟨q, rfl⟩, rfl⟩ | ⟨-, ⟨q, rfl⟩, rfl⟩
      all_goals
        obtain ⟨e₁, e₂, -⟩ := openPairs_spec Q.reverse
          (⟨id, fun _ => 1, 1⟩ : BeadState k H) hnd ((q : ℕ), startName q) (by simp [hQ])
        simp only at e₁ e₂
        simp only [e₁, e₂, hstart]
        try simp [hQ]
  simp only [Slice.whisker_nil, List.map_id'] at key
  rw [key, ← value_eq_of_agreesOn hv μ _ hwf hagree]

/-- **The bead value of a closed braid.** The state sum of a word read from the other side and
closed up on its right is the value of the closed word. -/
theorem value_closeUp_cutClosure (hμ : ∀ a b, μ (a * b) = μ (b * a)) (c : Fin (m + 1) → κ)
    (w : BraidWord (m + 1))
    (h : topColours c (w.map (Prod.map Fin.rev _root_.id) : BraidWord (m + 1)) = c) :
    value hv μ (closeUp (cutClosure (Coupon := NoCoupon κ) c
        (w.map (Prod.map Fin.rev _root_.id)) h)).slices [] ⟨id, fun _ => 1, 1⟩ =
      closedWordValue hv μ w := by
  have hup : ∀ a ∈ upEnds c, a.2 = true := by simp [upEnds_eq_ofFn]
  have hl : (upEnds c).length = m + 1 := by simp [upEnds_eq_ofFn]
  rw [slices_closeUp_cutClosure]
  simp only [Slice.whisker_nil, List.map_id']
  rw [value_cupsWord_start, value_strandLine hv μ hμ (dualEnds (upEnds c)) _ hup hl w c 1 1]
  rw [closedWordValue, wordBeads, (commute_closingBeads hv (natLetters w) _
    (fun _ => CableFormula.add_two_le_of_mem_natLetters (w := w)) injOn_topName).eq, one_mul,
    rename_one_perm, ← PiTensorProduct.one_def, mul_one]

end BraidBeads

end Canon

end
