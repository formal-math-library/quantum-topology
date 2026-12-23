import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadState.Basic

/-!
# The value of a state of beads depends on the line only and linearly on each arc

States that agree up to names have the same value. On a path to the empty line the value is
linear in the product on each arc of the line, hence in each bead.
-/

noncomputable section

open scoped TensorProduct
open Function

namespace Canon.BeadCalculus

open SlicedTangle BeadState

universe u

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement R v) (μ : H →ₗ[k] k) {κ : Type u}

/-- A fresh name is not on the line. -/
lemma freshName_notMem (L : NamedLine) :
    freshName L ∉ L.map Prod.fst ∧ freshName L + 1 ∉ L.map Prod.fst := by
  constructor <;> intro h <;> obtain ⟨p, hp, e⟩ := List.mem_map.1 h <;>
    have := lt_freshName hp <;> omega

lemma mem_take_append {α : Type*} {L : List α} {n : ℕ} {x y : α} {B : List α}
    (h : L.drop n = x :: y :: B) : L = L.take n ++ x :: y :: B := by
  rw [← h, List.take_append_drop]

lemma BeadState.Agrees.crossState {ρ : ℕ → ℕ} {L L' : NamedLine} {st st' : BeadState k H}
    (h : Agrees ρ L L' st st') (hw : IsWellFormed L st) (o : Bool) {x y : ℕ × Bool} (hx : x ∈ L)
    (hy : y ∈ L) (e : H × H) :
    Agrees ρ L L' (crossState o x y e st)
      (crossState o (ρ x.1, x.2) (ρ y.1, y.2) e st') := by
  unfold BeadCalculus.crossState
  cases o
  · exact (h.bead hw hy _).bead (hw.bead _ _) hx _
  · exact (h.bead hw hx _).bead (hw.bead _ _) hy _

/-- States that agree up to names have the same value. -/
theorem value_congr : ∀ (w : List (Slice κ (NoCoupon κ))) {ρ : ℕ → ℕ} {L L' : NamedLine}
    {st st' : BeadState k H}, IsWellFormed L st → Agrees ρ L L' st st' →
    value hv μ w L' st' = value hv μ w L st
  | [], _, _, _, _, _, _, h => h.scalar
  | ⟨l, .crossing a b o, r⟩ :: w, ρ, L, L', st, st', hw, h => by
    simp only [value]
    rw [h.line, ← List.map_drop, ← List.map_take]
    rcases e : L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> simp only [List.map_cons, List.map_nil]
    have hL := mem_take_append e
    refine Finset.sum_congr rfl fun c _ => ?_
    have hp : L.Perm (L.take l.length ++ y :: x :: B) := by
      conv_lhs => rw [hL]
      exact (List.Perm.swap _ _ _).append_left _
    have hx : x ∈ L := by rw [hL]; simp
    have hy : y ∈ L := by rw [hL]; simp
    have := value_congr w ((hw.crossState o x y c).of_perm hp)
      ((h.crossState hw o hx hy c).of_perm hp)
    simpa [List.map_append] using this
  | ⟨l, .cup a, r⟩ :: w, ρ, L, L', st, st', hw, h => by
    simp only [value]
    obtain ⟨n₁, n₂⟩ := freshName_notMem L
    obtain ⟨m₁, m₂⟩ := freshName_notMem L'
    set p := freshName L
    set p' := freshName L'
    have hd : L'.take l.length = (L.take l.length).map (fun q => (ρ q.1, q.2)) ∧
        L'.drop l.length = (L.drop l.length).map (fun q => (ρ q.1, q.2)) := by
      rw [h.line]; simp [List.map_take, List.map_drop]
    set A := L.take l.length
    set B := L.drop l.length
    have hAB : A ++ B = L := List.take_append_drop _ _
    have hne : ∀ q ∈ L, q.1 ≠ p ∧ q.1 ≠ p + 1 := fun q hq =>
      ⟨fun e => n₁ (e ▸ fst_mem (b := q.2) hq), fun e => n₂ (e ▸ fst_mem (b := q.2) hq)⟩
    rw [hd.1, hd.2]
    rw [← hAB] at hw n₁ n₂
    have hwf := hw.cupState hv n₁ n₂ (by omega) a.2
    rw [hAB] at hw n₁ n₂
    have hmap : ∀ ρ₀ : ℕ → ℕ, (∀ q ∈ L, ρ₀ q.1 = ρ q.1) → ρ₀ p = p' → ρ₀ (p + 1) = p' + 1 →
        ((A ++ (p, a.2) :: (p + 1, !a.2) :: B).map fun q => (ρ₀ q.1, q.2)) =
          A.map (fun q => (ρ q.1, q.2)) ++
            (p', a.2) :: (p' + 1, !a.2) :: B.map (fun q => (ρ q.1, q.2)) := by
      intro ρ₀ e e₁ e₂
      simp only [List.map_append, List.map_cons, e₁, e₂]
      rw [List.map_congr_left (l := A) fun q hq => by rw [e q (hAB ▸ List.mem_append_left _ hq)],
        List.map_congr_left (l := B) fun q hq => by rw [e q (hAB ▸ List.mem_append_right _ hq)]]
    have hperm : ∀ q₁ q₂ : ℕ × Bool, (q₁ :: q₂ :: L).Perm (A ++ q₁ :: q₂ :: B) := fun q₁ q₂ =>
      hAB ▸ (List.perm_middle.trans (List.perm_middle.cons _)).symm
    rcases a with ⟨c, _ | _⟩
    · have key := ((h.cup hw n₂ n₁ (by omega) m₂ m₁ (by omega) (cupValue hv false)).of_perm
        ((List.Perm.swap _ _ _).trans (hperm (p, false) (p + 1, true))))
      refine (congrArg₂ (value hv μ w) ?_ rfl).trans (value_congr w hwf
          (by simpa [cupState] using key))
      have hm := hmap (update (update ρ (p + 1) (p' + 1)) p p')
        (fun q hq => by simp [Function.update_of_ne, hne q hq]) (by simp)
        (by simp [Function.update_of_ne])
      simpa [List.map_append] using hm.symm
    · have key := ((h.cup hw n₁ n₂ (by omega) m₁ m₂ (by omega) (cupValue hv true)).of_perm
        (hperm (p, true) (p + 1, false)))
      refine (congrArg₂ (value hv μ w) ?_ rfl).trans (value_congr w hwf
          (by simpa [cupState] using key))
      have hm := hmap (update (update ρ p p') (p + 1) (p' + 1))
        (fun q hq => by simp [Function.update_of_ne, hne q hq]) (by simp [Function.update_of_ne])
        (by simp)
      simpa [List.map_append] using hm.symm
  | ⟨l, .cap a, r⟩ :: w, ρ, L, L', st, st', hw, h => by
    simp only [value]
    rw [h.line, ← List.map_drop, ← List.map_take]
    rcases e : L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> simp only [List.map_cons, List.map_nil]
    split_ifs with hxy
    swap
    · rfl
    have hL := mem_take_append e
    have hp : L.Perm (x :: y :: (L.take l.length ++ B)) := by
      conv_lhs => rw [hL]
      exact List.perm_middle.trans (List.perm_middle.cons _)
    have hwf : IsWellFormed (L.take l.length ++ B) (capState hv μ x y st) :=
      IsWellFormed.capState hv (by rw [← hL]; exact hw) hxy
    rw [← List.map_append]
    refine value_congr w hwf (?_ : Agrees ρ _ _ _ _)
    rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp at hxy
    · exact (h.of_perm (hp.trans (List.Perm.swap _ _ _))).join
        (hw.of_perm (hp.trans (List.Perm.swap _ _ _))) _
    · exact (h.of_perm hp).join (hw.of_perm hp) _
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _, _, _, _ => nomatch box

/-- States that agree on the points of the line have the same value. -/
theorem value_congr_id (w : List (Slice κ (NoCoupon κ))) {L : NamedLine} {st st' : BeadState k H}
    (hw : IsWellFormed L st) (hs : st'.scalar = st.scalar)
    (hp : ∀ p ∈ L, st'.partner p.1 = st.partner p.1)
    (hd : ∀ p ∈ L, p.2 = false → st'.word p.1 = st.word p.1) :
    value hv μ w L st' = value hv μ w L st :=
  value_congr hv μ w hw ⟨by simp, fun _ _ _ _ e => e, hs, hp, hd⟩

/-- The factor of the finished circles comes out of the value. -/
theorem value_smul_scalar : ∀ (w : List (Slice κ (NoCoupon κ))) (L : NamedLine)
    (st : BeadState k H) (c : k),
    value hv μ w L { st with scalar := c * st.scalar } = c * value hv μ w L st
  | [], _, _, _ => rfl
  | ⟨l, .crossing a b o, r⟩ :: w, L, st, c => by
    simp only [value]
    rcases L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> (try simp only [mul_zero])
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Eq.trans ?_ (value_smul_scalar w _ _ c)
    cases o <;> rfl
  | ⟨l, .cup a, r⟩ :: w, L, st, c => by
    simp only [value]
    refine Eq.trans ?_ (value_smul_scalar w _ _ c)
    rcases a with ⟨_, _ | _⟩ <;> rfl
  | ⟨l, .cap a, r⟩ :: w, L, st, c => by
    simp only [value]
    rcases L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> (try simp only [mul_zero])
    split_ifs with hxy <;> (try simp only [mul_zero])
    refine Eq.trans ?_ (value_smul_scalar w _ _ c)
    congr 1
    unfold BeadCalculus.capState BeadState.join
    split_ifs <;> simp [mul_assoc]
  | ⟨_, .coupon box, _⟩ :: _, _, _, _ => nomatch box

/-- Replacing the product on an arc and putting a bead on it commute up to a linear map. -/
lemma bead_setWord (p : ℕ × Bool) (c : H) (st : BeadState k H) (z : ℕ) :
    ∃ φ : H →ₗ[k] H, ∀ u, (st.setWord z u).bead p c = (st.bead p c).setWord z (φ u) := by
  by_cases hz : st.start p = z
  · refine ⟨if p.2 then LinearMap.mulLeft k c else LinearMap.mulRight k c, fun u => ?_⟩
    have hs : (st.setWord z u).start p = z := hz
    simp only [BeadState.bead, hs, hz]
    cases p.2 <;> simp [BeadState.setWord]
  · refine ⟨LinearMap.id, fun u => ?_⟩
    have hs : (st.setWord z u).start p = st.start p := rfl
    simp only [BeadState.bead, hs]
    simp [BeadState.setWord, Function.update_of_ne hz, Function.update_comm hz]

/-- On a path to the empty line the value is linear in the product on each arc. -/
theorem exists_linear_setWord : ∀ (w : List (Slice κ (NoCoupon κ))) {t : List (TangleEnd κ)},
    IsPath t w [] → ∀ {L : NamedLine} {st : BeadState k H}, IsWellFormed L st →
    L.map Prod.snd = t.map Prod.snd → ∀ z, (z, false) ∈ L →
    ∃ F : H →ₗ[k] k, ∀ u, value hv μ w L (st.setWord z u) = F u
  | [], t, h, L, st, _, hL, z, hz => by
    cases h
    rcases L with _ | ⟨p, L⟩
    · simp at hz
    · simp at hL
  | ⟨l, .crossing a b o, r⟩ :: w, t, h, L, st, hw, hL, z, hz => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    simp only [Slice.src, Generator.src] at hL
    obtain ⟨x, y, B, e, hA, hx, hy, hB⟩ : ∃ x y B, L.drop l.length = x :: y :: B ∧
        (L.take l.length).map Prod.snd = l.map Prod.snd ∧ x.2 = a.2 ∧ y.2 = b.2 ∧
        B.map Prod.snd = r.map Prod.snd := by
      have e₁ := congrArg (List.drop l.length) hL
      have e₂ := congrArg (List.take l.length) hL
      rw [← List.map_drop] at e₁
      rw [← List.map_take] at e₂
      rcases e : L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> rw [e] at e₁ <;> simp at e₁ e₂
      refine ⟨x, y, B, rfl, ?_, e₁.1, e₁.2.1, e₁.2.2⟩
      simpa [List.map_take] using e₂
    have hp : L.Perm (L.take l.length ++ y :: x :: B) := by
      conv_lhs => rw [mem_take_append e]
      exact (List.Perm.swap _ _ _).append_left _
    have key : ∀ c : H × H, ∃ G : H →ₗ[k] k, ∀ u, value hv μ w
        (L.take l.length ++ y :: x :: B) (crossState o x y c (st.setWord z u)) = G u := by
      intro c
      obtain ⟨φ, hφ⟩ : ∃ φ : H →ₗ[k] H, ∀ u, crossState o x y c (st.setWord z u) =
          (crossState o x y c st).setWord z (φ u) := by
        cases o
        · obtain ⟨φ, hφ⟩ := bead_setWord y (leg (k := k) y.2 c.2) st z
          obtain ⟨ψ, hψ⟩ :=
            bead_setWord x (leg (k := k) x.2 c.1) (st.bead y (leg (k := k) y.2 c.2)) z
          refine ⟨ψ ∘ₗ φ, fun u => ?_⟩
          simp only [BeadCalculus.crossState, Bool.false_eq_true, if_false, hφ, hψ,
            LinearMap.comp_apply]
        · obtain ⟨φ, hφ⟩ := bead_setWord x (leg (k := k) x.2 c.2) st z
          obtain ⟨ψ, hψ⟩ :=
            bead_setWord y (leg (k := k) y.2 c.1) (st.bead x (leg (k := k) x.2 c.2)) z
          refine ⟨ψ ∘ₗ φ, fun u => ?_⟩
          simp only [BeadCalculus.crossState, if_true, hφ, hψ, LinearMap.comp_apply]
      obtain ⟨G, hG⟩ := exists_linear_setWord w h₂ ((hw.crossState o x y c).of_perm hp)
        (by simp [Slice.tgt, Generator.tgt, List.map_append, hA, hx, hy, hB]) z (hp.mem_iff.1 hz)
      exact ⟨G ∘ₗ φ, fun u => by rw [hφ, hG]; rfl⟩
    choose G hG using key
    refine ⟨∑ c ∈ crossingLegs hv o, G c, fun u => ?_⟩
    simp [value, e, hG]
  | ⟨l, .cup a, r⟩ :: w, t, h, L, st, hw, hL, z, hz => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    simp only [Slice.src, Generator.src, List.nil_append] at hL
    obtain ⟨n₁, n₂⟩ := freshName_notMem L
    have hne : z ≠ freshName L ∧ z ≠ freshName L + 1 :=
      ⟨fun e => n₁ (e ▸ fst_mem hz), fun e => n₂ (e ▸ fst_mem hz)⟩
    have hdir : (L.take l.length ++ (freshName L, a.2) :: (freshName L + 1, !a.2) ::
        L.drop l.length).map Prod.snd =
        (Slice.tgt (Coupon := NoCoupon κ) ⟨l, .cup a, r⟩).map Prod.snd := by
      simp [Slice.tgt, Generator.tgt, TangleEnd.flip, List.map_take, List.map_drop, hL]
    have hz' : (z, false) ∈ L.take l.length ++ (freshName L, a.2) :: (freshName L + 1, !a.2) ::
        L.drop l.length := by
      rw [← List.take_append_drop l.length L, List.mem_append] at hz
      simp only [List.mem_append, List.mem_cons]
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inr (Or.inr hz))
    rw [← List.take_append_drop l.length L] at hw n₁ n₂
    simp only [List.take_append_drop] at n₁ n₂
    obtain ⟨G, hG⟩ := exists_linear_setWord w h₂
      (hw.cupState hv (by rw [List.take_append_drop]; exact n₁)
        (by rw [List.take_append_drop]; exact n₂) (by omega) a.2) hdir z hz'
    refine ⟨G, fun u => ?_⟩
    simp only [value]
    rw [← hG]
    congr 1
    rcases a with ⟨_, _ | _⟩ <;>
      simp [cupState, BeadState.cup, BeadState.setWord, Function.update_comm hne.1,
        Function.update_comm hne.2]
  | ⟨l, .cap a, r⟩ :: w, t, h, L, st, hw, hL, z, hz => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    simp only [Slice.src, Generator.src] at hL
    obtain ⟨x, y, B, e, hA, hx, hy, hB⟩ : ∃ x y B, L.drop l.length = x :: y :: B ∧
        (L.take l.length).map Prod.snd = l.map Prod.snd ∧ x.2 = a.2 ∧ y.2 = !a.2 ∧
        B.map Prod.snd = r.map Prod.snd := by
      have e₁ := congrArg (List.drop l.length) hL
      have e₂ := congrArg (List.take l.length) hL
      rw [← List.map_drop] at e₁
      rw [← List.map_take] at e₂
      rcases e : L.drop l.length with _ | ⟨x, _ | ⟨y, B⟩⟩ <;> rw [e] at e₁ <;>
        simp [TangleEnd.flip] at e₁ e₂
      refine ⟨x, y, B, rfl, ?_, e₁.1, e₁.2.1, e₁.2.2⟩
      simpa [List.map_take] using e₂
    have hxy : y.2 = !x.2 := by rw [hx, hy]
    have hLe := mem_take_append e
    have hwf : IsWellFormed (L.take l.length ++ B) (capState hv μ x y st) :=
      IsWellFormed.capState hv (by rw [← hLe]; exact hw) hxy
    have hdir : (L.take l.length ++ B).map Prod.snd =
        (Slice.tgt (Coupon := NoCoupon κ) ⟨l, .cap a, r⟩).map Prod.snd := by
      simp [Slice.tgt, Generator.tgt, List.map_append, hA, hB]
    have hp : L.Perm (x :: y :: (L.take l.length ++ B)) := by
      conv_lhs => rw [hLe]
      exact List.perm_middle.trans (List.perm_middle.cons _)
    -- the upward and the downward of the two joined points
    obtain ⟨X, Y, c, hc, hpXY⟩ : ∃ X Y c,
        (∀ s : BeadState k H, capState hv μ x y s = s.join μ X Y c) ∧
          L.Perm ((X, true) :: (Y, false) :: (L.take l.length ++ B)) := by
      rcases x with ⟨x, _ | _⟩ <;> rcases y with ⟨y, _ | _⟩ <;> simp at hxy
      · exact ⟨y, x, _, fun s => rfl, hp.trans (List.Perm.swap _ _ _)⟩
      · exact ⟨x, y, _, fun s => rfl, hp⟩
    have hwXY := hw.of_perm hpXY
    have hzX : z ≠ X := fun e' => by
      have := congrArg Prod.snd (hw.eq_of_fst (p := (z, false)) (q := (X, true)) hz
        (hpXY.mem_iff.2 (by simp)) e')
      simp at this
    have ha := hwXY.mem (X, true) (by simp)
    suffices ∃ G : H →ₗ[k] k, ∀ u, value hv μ w (L.take l.length ++ B)
        (capState hv μ x y (st.setWord z u)) = G u by
      obtain ⟨G, hG⟩ := this
      exact ⟨G, fun u => by simp [value, e, hxy, hG]⟩
    rw [hc] at hwf
    simp only [hc]
    by_cases he : st.partner X = Y
    · by_cases hzY : z = Y
      · subst hzY
        refine ⟨value hv μ w (L.take l.length ++ B) st •
          μ ∘ₗ LinearMap.mulRight k c, fun u => ?_⟩
        have hwf₀ : IsWellFormed (L.take l.length ++ B) st := by
          simpa [BeadState.join, he] using (⟨hwf.nodup, hwf.mem, hwf.partner_partner⟩ :
            IsWellFormed (L.take l.length ++ B) (st.join μ X z c))
            |> fun h => ⟨h.nodup, by simpa [BeadState.join, he] using h.mem,
              by simpa [BeadState.join, he] using h.partner_partner⟩
        simp only [BeadState.join, BeadState.setWord, he, if_true, Function.update_self]
        simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply,
          LinearMap.mulRight_apply]
        rw [mul_comm st.scalar, mul_comm (value hv μ w _ st), ← value_smul_scalar]
        refine value_congr_id hv μ w ⟨hwf₀.nodup, hwf₀.mem, hwf₀.partner_partner⟩ rfl
          (fun _ _ => rfl) fun q hq _ => ?_
        have : q.1 ≠ z := fun e' => by
          have hn := hwXY.nodup
          rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
          exact hn.2.1 (e' ▸ fst_mem (b := q.2) hq)
        simp [Function.update_of_ne this]
      · have hzL : (z, false) ∈ L.take l.length ++ B := by
          have := hpXY.mem_iff.1 hz
          simp [hzY] at this
          simpa using this
        obtain ⟨G, hG⟩ := exists_linear_setWord w h₂ hwf hdir z hzL
        refine ⟨G, fun u => ?_⟩
        rw [← hG]
        congr 1
        simp [BeadState.join, BeadState.setWord, he, Function.update_of_ne (Ne.symm hzY)]
    · have haL : (st.partner X, false) ∈ L.take l.length ++ B := by
        simp at ha
        simpa [he] using ha
      have hax : st.partner X ≠ Y := he
      by_cases hzY : z = Y
      · subst hzY
        obtain ⟨G, hG⟩ := exists_linear_setWord w h₂ hwf hdir _ haL
        refine ⟨G ∘ₗ LinearMap.mulRight k (c * st.word (st.partner X)), fun u => ?_⟩
        rw [LinearMap.comp_apply, ← hG]
        refine value_congr_id hv μ w ?_ ?_ ?_ ?_
        · exact (hwf.setWord _ _)
        · simp [BeadState.join, BeadState.setWord, he]
        · intro q _; simp [BeadState.join, BeadState.setWord, he]
        · intro q hq _
          have : q.1 ≠ z := fun e' => by
            have hn := hwXY.nodup
            rw [List.map_cons, List.map_cons, List.nodup_cons, List.nodup_cons] at hn
            exact hn.2.1 (e' ▸ fst_mem (b := q.2) hq)
          by_cases h₂ : q.1 = st.partner X
          · simp [BeadState.join, BeadState.setWord, he, h₂, mul_assoc]
          · simp [BeadState.join, BeadState.setWord, he, Function.update_of_ne h₂,
              Function.update_of_ne this]
      · have hzL : (z, false) ∈ L.take l.length ++ B := by
          have := hpXY.mem_iff.1 hz
          simp [hzY] at this
          simpa using this
        obtain ⟨G, hG⟩ := exists_linear_setWord w h₂ hwf hdir z hzL
        by_cases hza : z = st.partner X
        · refine ⟨G ∘ₗ LinearMap.mulLeft k (st.word Y * c), fun u => ?_⟩
          rw [LinearMap.comp_apply, ← hG]
          congr 1
          simp [BeadState.join, BeadState.setWord, ← hza, hzY,
            Function.update_of_ne (Ne.symm hzY), mul_assoc]
        · refine ⟨G, fun u => ?_⟩
          rw [← hG]
          congr 1
          simp [BeadState.join, BeadState.setWord, he, Function.update_of_ne (Ne.symm hzY),
            Function.update_of_ne (Ne.symm hza), Function.update_comm hza]
  | ⟨_, .coupon box, _⟩ :: _, _, _, _, _, _, _, _, _ => nomatch box

end Canon.BeadCalculus

end
