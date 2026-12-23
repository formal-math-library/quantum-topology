import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Orientations
import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Iso

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace RMoves

variable {P}

/-- A top arc can be erased, up to the normalisation. -/
theorem norm_erase_top (ih : ∀ n, P.IH n) (s : OCode) (A : s.Arc) (hA : A.IsTop)
    (hs : s.M.Planar) (he : (s.M.erase A.cross).Planar) :
    P.norm s.M = P.norm (s.M.erase A.cross) := by
  have hlt : s.card < s.card + 1 := Nat.lt_succ_self _
  cases hm : A.mark with
  | none =>
    obtain ⟨U, hU, hC, hUc⟩ := Params.P6.closed_of_mark_none s A hA hm
    have := (ih (s.card + 1)).ctop s hlt hs U hU hC
    rwa [hUc] at this
  | some d =>
    have hN' : (s.erase A.cross).card < s.card + 1 := by
      show Fintype.card (s.M.erase A.cross).C < _
      rw [LinkCode.card_erase]; exact Nat.lt_succ_of_le (Nat.sub_le _ _)
    let A' : (s.erase A.cross).Arc := ⟨d, 0⟩
    have hA'c : ∀ c, c ∉ A'.cross := fun c hc => by
      obtain ⟨j, hj, _⟩ := (Params.P6.mem_cross _ A' c).1 hc
      exact absurd hj (Nat.not_lt_zero _)
    refine (ih (s.card + 1)).top s _ hlt hN' hs he A A' hA
      ⟨⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun c hc => absurd hc (hA'c c)⟩
      ⟨(Params.P6.eraseNil _ A'.cross hA'c).toIso, ?_⟩
    · obtain ⟨j, hj⟩ := Params.P6.mark_some s A d hm
      show s.o.out (d.1.1, d.2) = false
      rw [hj]; exact (Params.P6.inc_pow s A.start j).2 hA.1.1
    · rw [hm, Params.P6.mark_len_zero _ A' rfl (hA'c _)]
      simp only [Params.P6.eraseNil, OIso.ofLegEquiv, Iso.ofLegEquiv, A']
      exact congrArg some (Prod.ext rfl (add_zero d.2))

/-- Equal normalised values give the values up to a power of `a`. -/
theorem value_of_norm (M M' : LinkCode) (h : P.norm M = P.norm M') :
    P.value M = ((P.a ^ (M.swU - M'.swU) : Rˣ) : R) * P.value M' := by
  unfold KParams.norm at h
  have h2 := congrArg (fun r => ((P.a ^ M.swU : Rˣ) : R) * r) h
  simp only [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, one_mul] at h2
  rw [h2, sub_eq_add_neg]

/-- The four values of a function on `ZMod 4`. -/
def tab (a₀ a₁ a₂ a₃ : ZMod 4) (i : ZMod 4) : ZMod 4 :=
  if i = 0 then a₀ else if i = 1 then a₁ else if i = 2 then a₂ else a₃

/-- The orbit of `0` under `f ∘ smoothConn b` (at most three legs) is closed and misses a leg. -/
theorem orbit_misses_tab : ∀ a₀ a₁ a₂ a₃ : ZMod 4,
    (∀ i, tab a₀ a₁ a₂ a₃ (tab a₀ a₁ a₂ a₃ i) = i) →
    (∀ i, tab a₀ a₁ a₂ a₃ i ≠ i) →
    ∀ b : Bool, (∃ j, ¬ (j = 0 ∨ j = tab a₀ a₁ a₂ a₃ (smoothConn b 0) ∨
        j = tab a₀ a₁ a₂ a₃ (smoothConn b (tab a₀ a₁ a₂ a₃ (smoothConn b 0))))) ∧
      ∀ i, (i = 0 ∨ i = tab a₀ a₁ a₂ a₃ (smoothConn b 0) ∨
        i = tab a₀ a₁ a₂ a₃ (smoothConn b (tab a₀ a₁ a₂ a₃ (smoothConn b 0)))) →
      (tab a₀ a₁ a₂ a₃ (smoothConn b i) = 0 ∨
        tab a₀ a₁ a₂ a₃ (smoothConn b i) = tab a₀ a₁ a₂ a₃ (smoothConn b 0) ∨
        tab a₀ a₁ a₂ a₃ (smoothConn b i) =
          tab a₀ a₁ a₂ a₃ (smoothConn b (tab a₀ a₁ a₂ a₃ (smoothConn b 0)))) := by
  decide +kernel

/-- Every smoothing of a crossing has a crossing or a free circle. -/
theorem smooth_nonempty (M : LinkCode) (g : M.C) (b : Bool) : (M.smooth g b).IsNonempty := by
  by_cases hc : Nonempty (M.smooth g b).C
  · exact Or.inl hc
  right
  have hall : ∀ c : M.C, c = g := by
    intro c
    by_contra hne
    exact hc ⟨(⟨c, by simpa using hne⟩ : {c // c ∉ ({g} : Finset M.C)})⟩
  set conn : M.C × ZMod 4 → M.C × ZMod 4 := fun d => (d.1, smoothConn b d.2) with hconn
  suffices h2 : 2 ≤ M.loopOrbits {g} conn by
    show 0 < M.free + M.loopOrbits {g} conn / 2
    omega
  set f : ZMod 4 → ZMod 4 := fun i => (M.α (g, i)).2 with hf
  have hα : ∀ i, M.α (g, i) = (g, f i) := fun i => Prod.ext (hall _) rfl
  have hff : ∀ i, f (f i) = i := by
    intro i
    have := M.α_α (g, i)
    rw [hα, hα] at this
    exact (Prod.mk.inj this).2
  have hfne : ∀ i, f i ≠ i := fun i h => M.α_ne (g, i) (by rw [hα, h])
  have htab : ∀ i, tab (f 0) (f 1) (f 2) (f 3) i = f i := by
    intro i; fin_cases i <;> rfl
  obtain ⟨⟨j, hj⟩, hcl⟩ := orbit_misses_tab (f 0) (f 1) (f 2) (f 3)
    (fun i => by rw [htab, htab]; exact hff i) (fun i => by rw [htab]; exact hfne i) b
  simp only [htab] at hj hcl
  have hw : ∀ d : M.C × ZMod 4, M.walk {g} conn d = (g, f (smoothConn b d.2)) := by
    rintro ⟨c, i⟩
    obtain rfl := hall c
    rw [walk_apply, effConn_of_mem _ _ _ (connOK_smooth _ c b) _ (by simp)]
    exact hα _
  have hwn : ∀ (m : ℕ) (d : M.C × ZMod 4), (d.2 = 0 ∨ d.2 = f (smoothConn b 0) ∨
      d.2 = f (smoothConn b (f (smoothConn b 0)))) →
      (((M.walk {g} conn ^ m) d).2 = 0 ∨ ((M.walk {g} conn ^ m) d).2 = f (smoothConn b 0) ∨
        ((M.walk {g} conn ^ m) d).2 = f (smoothConn b (f (smoothConn b 0)))) := by
    intro m
    induction m with
    | zero => intro d h; exact h
    | succ m ih =>
      intro d h
      rw [pow_succ', Equiv.Perm.mul_apply, hw]
      exact hcl _ (ih d h)
  have hsc : ∀ y, (M.walk {g} conn).SameCycle (g, 0) y → (y.2 = 0 ∨
      y.2 = f (smoothConn b 0) ∨ y.2 = f (smoothConn b (f (smoothConn b 0)))) := by
    intro y h
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    exact hwn m _ (Or.inl rfl)
  unfold loopOrbits
  apply Finset.one_lt_card.2
  have hmem : ∀ x : M.C × ZMod 4,
      (Finset.univ.filter fun e => (M.walk {g} conn).SameCycle x e) ∈
      (Finset.univ.filter fun d : M.C × ZMod 4 => ∀ e, (M.walk {g} conn).SameCycle d e →
        e.1 ∈ ({g} : Finset M.C)).image
        fun d => Finset.univ.filter fun e => (M.walk {g} conn).SameCycle d e := by
    intro x
    refine Finset.mem_image_of_mem _ ?_
    simp [hall]
  refine ⟨_, hmem (g, 0), _, hmem (g, j), fun heq => hj (hsc (g, j) ?_)⟩
  have h0 : ((g, j) : M.C × ZMod 4) ∈ Finset.univ.filter fun e =>
      (M.walk {g} conn).SameCycle (g, j) e :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
  rw [← heq, Finset.mem_filter] at h0
  exact h0.2

/-- Codes differing only in the number of free circles. -/
theorem code_free (M : LinkCode) (m n : ℕ) (h : m = n) :
    ({ M with free := m } : LinkCode) = { M with free := n } := by
  subst h; rfl

/-- Smoothing commutes with adding a free circle. -/
theorem smooth_addFree (M : LinkCode) (g : M.C) (b : Bool) :
    M.addFree.smooth g b = (M.smooth g b).addFree :=
  code_free (M.smooth g b) _ _ (Nat.add_right_comm _ _ _)

/-- The stacked value gains a factor `δ` from a free circle. -/
theorem stacked_addFree (t : OCode) (h : 0 < t.ncomp) :
    P.stacked t.addFree = P.δ * P.stacked t := by
  unfold stacked
  have hsw : t.addFree.sw = t.sw := rfl
  have hn : t.addFree.ncomp = t.ncomp + 1 := rfl
  obtain ⟨m, hm⟩ : ∃ m, t.ncomp = m + 1 := ⟨t.ncomp - 1, by omega⟩
  rw [hsw, hn, hm, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
  ring

/-- The skein terms gain a factor `δ` from a free circle, given it one level down. -/
theorem terms_addFree (L : LinkCode → R) (n : ℕ)
    (hL : ∀ u : LinkCode, u.card = n → u.Planar → u.IsNonempty → L u.addFree = P.δ * L u)
    (M : LinkCode) (hM : M.Planar) (g : M.C) (hc : M.card = n + 1) :
    P.terms L M.addFree g = P.δ * P.terms L M g := by
  have hu : ∀ b, (M.smooth g b).card = n := fun b => by
    show Fintype.card (M.smooth g b).C = n
    rw [card_smooth]
    exact Nat.sub_eq_of_eq_add hc
  unfold terms
  rw [smooth_addFree, smooth_addFree,
    hL _ (hu false) (Params.P3.planar_smooth_code M g false hM) (smooth_nonempty M g false),
    hL _ (hu true) (Params.P3.planar_smooth_code M g true hM) (smooth_nonempty M g true)]
  ring

/-- The value along a base gains a factor `δ` from a free circle. -/
theorem valueAtN_addFree (L : LinkCode → R) (n : ℕ)
    (hL : ∀ u : LinkCode, u.card = n → u.Planar → u.IsNonempty → L u.addFree = P.δ * L u) :
    ∀ (k : ℕ) (t : OCode) (b : t.Starts), t.card = n + 1 → t.M.Planar →
      P.valueAtN L t.addFree b k = P.δ * P.valueAtN L t b k := by
  intro k
  induction k with
  | zero =>
    intro t b ht _
    obtain ⟨c⟩ : Nonempty t.M.C := Fintype.card_pos_iff.1 (by unfold OCode.card at ht; omega)
    exact stacked_addFree t (Params.P1.ncomp_pos t c)
  | succ k ih =>
    intro t b ht hP
    rw [valueAtN.eq_2]
    erw [valueAtN.eq_2 P L t.addFree b k]
    rw [Params.P1.firstBad_addFree]
    cases hg : t.firstBad b with
    | none =>
      obtain ⟨c⟩ : Nonempty t.M.C := Fintype.card_pos_iff.1 (by unfold OCode.card at ht; omega)
      exact stacked_addFree t (Params.P1.ncomp_pos t c)
    | some g =>
      simp only
      have e1 : P.valueAtN L (t.addFree.switch g) (t.addFree.bswitch b g) k =
          P.valueAtN L (t.switch g).addFree (t.bswitch b g) k := rfl
      have e2 : P.terms L t.addFree.M g = P.terms L t.M.addFree g := rfl
      rw [e1, e2, ih (t.switch g) _ ht (planar_switch t.M g hP),
        terms_addFree L n hL t.M hP g ht]
      ring

/-- A free circle multiplies the value by `δ`, by induction on the crossings. -/
theorem value_addFree_aux (ih : ∀ n, P.IH n) (n : ℕ) :
    ∀ M : LinkCode, M.card = n → M.Planar → M.IsNonempty →
      P.value M.addFree = P.δ * P.value M := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro M hn hM hne
  obtain ⟨o⟩ := orientation_nonempty M
  let s : OCode := ⟨M, o⟩
  have hv : s.Valid s.stdBase := Classical.epsilon_spec (Params.valid_exists s)
  have h1 : P.valueAt s.addFree s.stdBase = P.value M.addFree :=
    (ih (M.card + 1)).indep M.addFree (Nat.lt_succ_self _) hM s.addFree.o s.stdBase hv
  have h2 : P.valueAt s s.stdBase = P.value M :=
    (ih (M.card + 1)).indep M (Nat.lt_succ_self _) hM o s.stdBase hv
  rw [← h1, ← h2]
  unfold valueAt
  show P.valueAtN P.value s.addFree s.stdBase s.card = _
  rcases Nat.eq_zero_or_eq_succ_pred n with h0 | hs
  · have hc : s.card = 0 := hn.trans h0
    rw [hc]
    refine stacked_addFree s ?_
    have hf : 0 < M.free := by
      rcases hne with hc | hf
      · have : 0 < s.card := Fintype.card_pos_iff.2 hc
        omega
      · exact hf
    show 0 < s.ncycles + M.free
    omega
  · refine RMoves.valueAtN_addFree P.value (n - 1) (fun u hu huP hune => ?_) _ s _
      (hn.trans hs) hM
    exact ihn _ (by omega) u hu huP hune

end RMoves

/-- Isomorphism invariance. -/
theorem value_iso (ih : ∀ n, P.IH n) (M M' : LinkCode) (hM : M.Planar) (hM' : M'.Planar)
    (e : Iso M M') : P.value M = P.value M' :=
  P.value_iso_lt (ih (M.card + 1)) M M' (Nat.lt_succ_self _) hM hM' e

/-- A curl contributes `a ^ ε`, with `ε` its sign for any orientation. -/
theorem value_curl (ih : ∀ n, P.IH n) (M : LinkCode) (o : M.Orientation) (x : M.C) (k : ZMod 4)
    (hM : M.Planar) (he : (M.erase {x}).Planar) (hx : M.α (x, k) = (x, k + 1)) :
    P.value M = ((P.a ^ (M.sign o x : ℤ) : Rˣ) : R) * P.value (M.erase {x}) := by
  let s : OCode := ⟨M, o⟩
  have hc := Params.P6.overArc_cross s x
  have key := RMoves.norm_erase_top ih s _ (Params.P6.overArc_top s x) hM (by rw [hc]; exact he)
  rw [hc] at key
  rw [RMoves.value_of_norm _ _ key, ← sw_eq_swU M o, ← sw_eq_swU _ (o.erase {x}),
    show (⟨M.erase {x}, o.erase {x}⟩ : OCode) = s.erase {x} from rfl]
  erw [Params.P6.sw_erase s {x}]
  rw [Finset.filter_singleton, if_pos (Params.P6.self_curl s x k hx), Finset.sum_singleton,
    add_sub_cancel_right]
  rfl

/-- A free circle added to a nonempty code multiplies the value by `δ`. -/
theorem value_addFree (ih : ∀ n, P.IH n) (M : LinkCode) (hM : M.Planar) (h : M.IsNonempty) :
    P.value M.addFree = P.δ * P.value M :=
  RMoves.value_addFree_aux ih _ M rfl hM h

/-- A bigon can be erased. -/
theorem value_bigon (ih : ∀ n, P.IH n) (M : LinkCode) (x y : M.C) (k l : ZMod 4)
    (hM : M.Planar) (he : (M.erase {x, y}).Planar) (hxy : x ≠ y)
    (h₁ : M.α (x, k) = (y, l)) (h₂ : M.α (x, k + 1) = (y, l - 1))
    (hkl : (k - l).val % 2 = 0) : P.value M = P.value (M.erase {x, y}) := by
  obtain ⟨o⟩ := orientation_nonempty M
  let s : OCode := ⟨M, o⟩
  have par : ∀ k l : ZMod 4, (k - l).val % 2 = 0 →
      (k.val % 2 = 0 → l.val % 2 = 0 ∧ (k + 1).val % 2 = 1 ∧ (l - 1).val % 2 = 1) ∧
      (k.val % 2 = 1 → l.val % 2 = 1 ∧ (k + 1).val % 2 = 0 ∧ (l - 1).val % 2 = 0) := by
    decide
  have e1 := Params.P6.sameCycle_edge s x y k l h₁
  have e2 := Params.P6.sameCycle_edge s x y (k + 1) (l - 1) h₂
  obtain ⟨u, v, huv, hpair, hnext⟩ : ∃ u v : s.M.C, u ≠ v ∧
      ({u, v} : Finset s.M.C) = {x, y} ∧ s.next (s.overIn u) = s.overIn v := by
    have hov : ∀ i j : ZMod 4, s.M.α (x, i) = (y, j) → i.val % 2 = 1 → j.val % 2 = 1 →
        ∃ u v : s.M.C, u ≠ v ∧ ({u, v} : Finset s.M.C) = {x, y} ∧
          s.next (s.overIn u) = s.overIn v := by
      intro i j h hi hj
      rcases Params.P6.next_edge s x y i j h with h' | h'
      · rw [Params.P6.incAt_odd s x i hi, Params.P6.incAt_odd s y j hj] at h'
        exact ⟨x, y, hxy, rfl, h'⟩
      · rw [Params.P6.incAt_odd s x i hi, Params.P6.incAt_odd s y j hj] at h'
        exact ⟨y, x, hxy.symm, Finset.pair_comm _ _, h'⟩
    rcases Params.P6.parity k with hk | hk
    · obtain ⟨_, h1, h2⟩ := (par k l hkl).1 hk
      exact hov _ _ h₂ h1 h2
    · exact hov _ _ h₁ hk ((par k l hkl).2 hk).1
  have hc := Params.P6.overArc2_cross s u v hnext
  rw [hpair] at hc
  have key := RMoves.norm_erase_top ih s _ (Params.P6.overArc2_top s u v huv hnext) hM
    (by rw [hc]; exact he)
  rw [hc] at key
  have hself : s.Self x ↔ s.Self y := by
    unfold OCode.Self
    rcases Params.P6.parity k with hk | hk
    · obtain ⟨hl, h1, h2⟩ := (par k l hkl).1 hk
      rw [Params.P6.incAt_even s x k hk, Params.P6.incAt_even s y l hl] at e1
      rw [Params.P6.incAt_odd s x _ h1, Params.P6.incAt_odd s y _ h2] at e2
      exact ⟨fun h => (e1.symm.trans h).trans e2, fun h => (e1.trans h).trans e2.symm⟩
    · obtain ⟨hl, h1, h2⟩ := (par k l hkl).2 hk
      rw [Params.P6.incAt_odd s x k hk, Params.P6.incAt_odd s y l hl] at e1
      rw [Params.P6.incAt_even s x _ h1, Params.P6.incAt_even s y _ h2] at e2
      exact ⟨fun h => (e2.symm.trans h).trans e1, fun h => (e2.trans h).trans e1.symm⟩
  have hsign : (s.sign y : ℤ) = - (s.sign x : ℤ) := by
    rw [Params.P6.sign_eq_sgnF, Params.P6.sign_eq_sgnF]
    refine Params.P6.sgnF_bigon _ _ _ _ k l hkl ?_ ?_
    · rw [← Params.P6.out_crossF, ← Params.P6.out_crossF, ← h₁, s.o.edge]
    · rw [← Params.P6.out_crossF, ← Params.P6.out_crossF, ← h₂, s.o.edge]
  have hsum : ∑ c ∈ ({x, y} : Finset s.M.C).filter s.Self, (s.sign c : ℤ) = 0 := by
    by_cases hX : s.Self x
    · rw [Finset.filter_true_of_mem (fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hX
        · rw [Finset.mem_singleton.1 hc]; exact hself.1 hX),
        Finset.sum_pair hxy, hsign, add_neg_cancel]
    · rw [Finset.filter_false_of_mem (fun c hc => by
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hX
        · rw [Finset.mem_singleton.1 hc]; exact fun h => hX (hself.2 h)),
        Finset.sum_empty]
  rw [RMoves.value_of_norm _ _ key, ← sw_eq_swU M o, ← sw_eq_swU _ (o.erase {x, y}),
    show (⟨M.erase {x, y}, o.erase {x, y}⟩ : OCode) = s.erase {x, y} from rfl]
  erw [Params.P6.sw_erase s {x, y}]
  rw [hsum, zero_add, sub_self, zpow_zero, Units.val_one, one_mul]

/-- The third Reidemeister move on a layered triangle. -/
theorem value_r3 (ih : ∀ n, P.IH n) (M : LinkCode) (t : M.Triangle) (ht : t.Layered)
    (hM : M.Planar) (hr : (LinkCode.r3 t).Planar) : P.value M = P.value (LinkCode.r3 t) := by
  obtain ⟨o⟩ := orientation_nonempty M
  let s : OCode := ⟨M, o⟩
  obtain ⟨u, v, u', v', huv, huv', hT, hT', hn, hn'⟩ := Params.P6.r3_top s t ht
  obtain ⟨i, hi⟩ := Params.P6.r3_arcRel s t ht hM u v u' v' hT hT' hn hn'
  have key := (ih (s.card + 1)).top s (Params.P6.r3Code s t) (Nat.lt_succ_self _)
    (Nat.lt_succ_self _) hM hr _ _ (Params.P6.overArc2_top s u v huv hn)
    (Params.P6.overArc2_top (Params.P6.r3Code s t) u' v' huv' hn') ⟨i.toIso, hi⟩
  rw [RMoves.value_of_norm _ _ key, ← sw_eq_swU M o, ← sw_eq_swU _ (o.r3 t)]
  erw [Params.P6.sw_r3 s t]
  rw [sub_self, zpow_zero, Units.val_one, one_mul]

end KParams

end Khovanov.Code
