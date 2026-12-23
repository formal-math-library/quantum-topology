import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Defs

namespace Khovanov.Code
open LinkCode

namespace UOrient
open Equiv LinkCode

variable {M : LinkCode}

/-- The opposite leg at the same crossing. -/
def sh (M : LinkCode) : Perm (M.C × ZMod 4) := Equiv.prodCongrRight fun _ => Equiv.addRight 2

theorem sh_apply (d : M.C × ZMod 4) : sh M d = (d.1, d.2 + 2) := rfl

theorem strand_apply (d : M.C × ZMod 4) : M.strand d = M.α (sh M d) := rfl

theorem sh_sh (d : M.C × ZMod 4) : sh M (sh M d) = d := by
  obtain ⟨c, i⟩ := d
  change ((c, i + 2 + 2) : M.C × ZMod 4) = (c, i)
  rw [add_assoc, show (2 : ZMod 4) + 2 = 0 by decide, add_zero]

theorem sh_ne (d : M.C × ZMod 4) : sh M d ≠ d := by
  intro h
  have h2 : (2 : ZMod 4) = 0 := by simpa [sh_apply] using congrArg Prod.snd h
  exact absurd h2 (by decide)

theorem sh_inv (d : M.C × ZMod 4) : (sh M)⁻¹ d = sh M d := by
  rw [Perm.inv_eq_iff_eq, sh_sh]

theorem α_eq_strand (d : M.C × ZMod 4) : M.α d = M.strand (sh M d) := by
  rw [strand_apply, sh_sh]

theorem conj_strand : sh M * M.strand * (sh M)⁻¹ = M.strand⁻¹ := by
  ext1 d
  rw [eq_comm, Perm.inv_eq_iff_eq, Perm.mul_apply, Perm.mul_apply, sh_inv]
  change d = M.α (sh M (sh M (M.α (sh M (sh M d)))))
  rw [sh_sh, sh_sh, M.α_α]

theorem sameCycle_sh (x y : M.C × ZMod 4) :
    M.strand.SameCycle (sh M x) (sh M y) ↔ M.strand.SameCycle x y := by
  rw [← Perm.sameCycle_inv, ← conj_strand, Perm.sameCycle_conj, sh_inv, sh_inv, sh_sh, sh_sh]

theorem sh_zpow (j : ℤ) (x : M.C × ZMod 4) :
    sh M ((M.strand ^ j) x) = (M.strand ^ (-j)) (sh M x) := by
  have h := congrArg (fun f : Perm _ => f (sh M x)) (congrArg (· ^ j) (conj_strand (M := M)))
  simpa only [conj_zpow, inv_zpow', Perm.mul_apply, sh_inv, sh_sh] using h

/-- The two strand cycles through opposite legs are different. -/
theorem not_sameCycle_sh (d : M.C × ZMod 4) : ¬ M.strand.SameCycle d (sh M d) := by
  rintro ⟨i, hi⟩
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' i
  · apply sh_ne ((M.strand ^ j) d)
    rw [sh_zpow, ← hi, ← Perm.mul_apply, ← zpow_add, show -j + 2 * j = j by ring]
  · apply M.α_ne ((M.strand ^ (j + 1)) d)
    have he : sh M ((M.strand ^ j) d) = (M.strand ^ (j + 1)) d := by
      rw [sh_zpow, ← hi, ← Perm.mul_apply, ← zpow_add, show -j + (2 * j + 1) = j + 1 by ring]
    rw [← he]
    change M.strand ((M.strand ^ j) d) = sh M ((M.strand ^ j) d)
    rw [he, ← Perm.mul_apply, ← zpow_one_add, add_comm]

/-- The least index, in a fixed enumeration of the legs, on the strand cycle of `d`. -/
noncomputable def low (M : LinkCode) (d : M.C × ZMod 4) : ℕ :=
  ((Finset.univ.filter (M.strand.SameCycle d)).image
    fun e => (Fintype.equivFin (M.C × ZMod 4) e : ℕ)).min'
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ d, .refl _ _⟩)⟩

theorem low_spec (d : M.C × ZMod 4) :
    ∃ e, M.strand.SameCycle d e ∧ (Fintype.equivFin _ e : ℕ) = low M d := by
  have hm : low M d ∈ (Finset.univ.filter (M.strand.SameCycle d)).image
      fun e => (Fintype.equivFin (M.C × ZMod 4) e : ℕ) := Finset.min'_mem _ _
  obtain ⟨e, he, h⟩ := Finset.mem_image.1 hm
  exact ⟨e, (Finset.mem_filter.1 he).2, h⟩

theorem low_le {d e : M.C × ZMod 4} (h : M.strand.SameCycle d e) :
    low M d ≤ Fintype.equivFin _ e :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ e, h⟩))

theorem low_congr {d e : M.C × ZMod 4} (h : M.strand.SameCycle d e) : low M d = low M e := by
  obtain ⟨d', hd, hd'⟩ := low_spec d
  obtain ⟨e', he, he'⟩ := low_spec e
  have h1 := low_le (h.trans he)
  have h2 := low_le (h.symm.trans hd)
  omega

theorem low_sh_ne (d : M.C × ZMod 4) : low M d ≠ low M (sh M d) := by
  intro h
  obtain ⟨d', hd, hd'⟩ := low_spec d
  obtain ⟨e', he, he'⟩ := low_spec (sh M d)
  have : d' = e' := (Fintype.equivFin _).injective (Fin.ext (by omega))
  exact not_sameCycle_sh d (hd.trans (this ▸ he.symm))

/-- An orientation: a leg is outgoing iff the `low` of its strand cycle exceeds that of the
opposite leg. -/
noncomputable def orient (M : LinkCode) : M.Orientation where
  out d := decide (low M (sh M d) < low M d)
  opp c i := by
    change decide (low M (sh M (sh M (c, i))) < low M (sh M (c, i))) = _
    rw [sh_sh]
    have := low_sh_ne (M := M) (c, i)
    rcases lt_or_gt_of_ne this with h | h
    · simp [h, Nat.lt_asymm h]
    · simp [h, Nat.lt_asymm h]
  edge d := by
    have h1 : low M (M.α d) = low M (sh M d) := by
      rw [α_eq_strand]; exact (low_congr (Perm.sameCycle_apply_right.2 (.refl _ _))).symm
    have h2 : low M (sh M (M.α d)) = low M d := by
      apply low_congr
      have h := (Perm.sameCycle_apply_right (f := M.strand) (x := sh M (M.α d))
        (y := sh M (M.α d))).2 (.refl _ _)
      rwa [strand_apply, sh_sh, M.α_α] at h
    rw [h1, h2]
    have := low_sh_ne (M := M) d
    rcases lt_or_gt_of_ne this with h | h
    · simp [h, Nat.lt_asymm h]
    · simp [h, Nat.lt_asymm h]

theorem out_sh (o : M.Orientation) (d : M.C × ZMod 4) : o.out (sh M d) = !o.out d :=
  o.opp d.1 d.2

theorem out_strand (o : M.Orientation) (d : M.C × ZMod 4) : o.out (M.strand d) = o.out d := by
  rw [strand_apply, o.edge, out_sh, Bool.not_not]

theorem out_sameCycle (o : M.Orientation) {d e : M.C × ZMod 4} (h : M.strand.SameCycle d e) :
    o.out e = o.out d := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, out_strand, ih]

theorem onComp_sh (d e : M.C × ZMod 4) : M.OnComp d (sh M e) ↔ M.OnComp d e := by
  unfold OnComp
  rw [← sh_apply, ← sameCycle_sh d, sh_sh, sameCycle_sh, or_comm]

theorem onComp_strand (d e : M.C × ZMod 4) : M.OnComp d (M.strand e) ↔ M.OnComp d e := by
  unfold OnComp
  rw [Perm.sameCycle_apply_right, Perm.sameCycle_apply_right]

theorem onComp_α (d e : M.C × ZMod 4) : M.OnComp d (M.α e) ↔ M.OnComp d e := by
  rw [α_eq_strand, onComp_strand, onComp_sh]

theorem onComp_trans {d e f : M.C × ZMod 4} (h : M.OnComp d e) (h' : M.strand.SameCycle e f) :
    M.OnComp d f :=
  h.imp (fun h => h.trans h') (fun h => h.trans h')

theorem onComp_self (d : M.C × ZMod 4) : M.OnComp d d := Or.inl (.refl _ _)

/-- `o` reversed on the component of the leg `d`. -/
def rev (o : M.Orientation) (d : M.C × ZMod 4) : M.Orientation where
  out e := xor (o.out e) (decide (M.OnComp d e))
  opp c i := by
    have h := onComp_sh d (c, i)
    rw [sh_apply] at h
    change xor (o.out (sh M (c, i))) _ = _
    rw [out_sh]
    by_cases hc : M.OnComp d (c, i) <;> simp [hc, h]
  edge e := by
    rw [o.edge]
    by_cases hc : M.OnComp d e <;> simp [hc, onComp_α]

theorem rev_out (o : M.Orientation) (d e : M.C × ZMod 4) :
    (rev o d).out e = xor (o.out e) (decide (M.OnComp d e)) := rfl

theorem orientation_ext {o o' : M.Orientation} (h : ∀ e, o.out e = o'.out e) : o = o' := by
  cases o; cases o'; congr; funext e; exact h e

theorem eq_rev {o o' : M.Orientation} {d : M.C × ZMod 4} (h : M.Reversed o o' d) :
    o' = rev o d :=
  orientation_ext fun e => h e

/-- Two orientations agree at legs on one component, or differ at all of them. -/
theorem out_eq_iff (o o' : M.Orientation) {d e : M.C × ZMod 4} (h : M.OnComp d e) :
    o.out e = o'.out e ↔ o.out d = o'.out d := by
  obtain ⟨c, i⟩ := d
  rcases h with h | h
  · rw [out_sameCycle o h, out_sameCycle o' h]
  · rw [out_sameCycle o h, out_sameCycle o' h, o.opp, o'.opp, Bool.not_inj_iff]

/-- The legs where two orientations differ. -/
def diff (o o' : M.Orientation) : Finset (M.C × ZMod 4) :=
  Finset.univ.filter fun e => o.out e ≠ o'.out e

theorem mem_diff (o o' : M.Orientation) (e : M.C × ZMod 4) :
    e ∈ diff o o' ↔ o.out e ≠ o'.out e := by
  simp [diff]

theorem diff_rev_ssubset (o o' : M.Orientation) {d : M.C × ZMod 4} (hd : d ∈ diff o o') :
    diff (rev o d) o' ⊂ diff o o' := by
  have hd' := (mem_diff o o' d).1 hd
  refine (Finset.ssubset_iff_of_subset ?_).2 ⟨d, hd, ?_⟩
  · intro e he
    rw [mem_diff, rev_out] at he
    rw [mem_diff]
    by_cases hc : M.OnComp d e
    · exact fun h => hd' ((out_eq_iff o o' hc).1 h)
    · simpa [hc] using he
  · rw [mem_diff, rev_out, decide_eq_true (onComp_self d)]
    revert hd'
    cases o.out d <;> cases o'.out d <;> simp

theorem connected_aux {X : Type*} (F : M.Orientation → X)
    (hF : ∀ o o' d, M.Reversed o o' d → F o = F o') (o' : M.Orientation) :
    ∀ n (o : M.Orientation), (diff o o').card ≤ n → F o = F o' := by
  intro n
  induction n with
  | zero =>
    intro o h
    have he : diff o o' = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 h)
    have : o = o' := orientation_ext fun e => by
      by_contra hne
      have := (mem_diff o o' e).2 hne
      rw [he] at this
      exact absurd this (Finset.notMem_empty e)
    rw [this]
  | succ n ih =>
    intro o h
    rcases (diff o o').eq_empty_or_nonempty with he | ⟨d, hd⟩
    · exact ih o (by rw [he]; simp)
    · rw [hF o (rev o d) d fun e => rfl]
      have := Finset.card_lt_card (diff_rev_ssubset o o' hd)
      exact ih _ (by omega)

theorem sh_c0 (c : M.C) : ((c, 2) : M.C × ZMod 4) = sh M (c, 0) := by
  rw [sh_apply, zero_add]

theorem sh_c1 (c : M.C) : ((c, 3) : M.C × ZMod 4) = sh M (c, 1) := by
  rw [sh_apply]; rfl

theorem underIn_rev (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C) :
    (⟨M, rev o d⟩ : OCode).underIn c =
      if M.OnComp d (c, 0) then sh M ((⟨M, o⟩ : OCode).underIn c)
      else (⟨M, o⟩ : OCode).underIn c := by
  unfold OCode.underIn
  rw [rev_out, sh_c0]
  by_cases hp : M.OnComp d (c, 0) <;> cases ho : o.out (c, 0) <;> simp [hp, sh_sh]

theorem overIn_rev (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C) :
    (⟨M, rev o d⟩ : OCode).overIn c =
      if M.OnComp d (c, 1) then sh M ((⟨M, o⟩ : OCode).overIn c)
      else (⟨M, o⟩ : OCode).overIn c := by
  unfold OCode.overIn
  rw [rev_out, sh_c1]
  by_cases hp : M.OnComp d (c, 1) <;> cases ho : o.out (c, 1) <;> simp [hp, sh_sh]

theorem onComp_underIn (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C) :
    M.OnComp d ((⟨M, o⟩ : OCode).underIn c) ↔ M.OnComp d (c, 0) := by
  unfold OCode.underIn
  split
  · rw [sh_c0, onComp_sh]
  · rfl

theorem onComp_overIn (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C) :
    M.OnComp d ((⟨M, o⟩ : OCode).overIn c) ↔ M.OnComp d (c, 1) := by
  unfold OCode.overIn
  split
  · rw [sh_c1, onComp_sh]
  · rfl

theorem not_sameCycle_of {d x y : M.C × ZMod 4} (hx : M.OnComp d x) (hy : ¬ M.OnComp d y) :
    ¬ M.strand.SameCycle x y :=
  fun h => hy (onComp_trans hx h)

theorem self_rev (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C) :
    (⟨M, rev o d⟩ : OCode).Self c ↔ (⟨M, o⟩ : OCode).Self c := by
  unfold OCode.Self
  rw [underIn_rev, overIn_rev]
  change M.strand.SameCycle _ _ ↔ M.strand.SameCycle _ _
  have hu := onComp_underIn o d c
  have hv := onComp_overIn o d c
  by_cases h0 : M.OnComp d (c, 0) <;> by_cases h1 : M.OnComp d (c, 1) <;>
    simp only [h0, h1, if_true, if_false]
  · exact sameCycle_sh _ _
  · exact iff_of_false (not_sameCycle_of ((onComp_sh _ _).2 (hu.2 h0)) (hv.not.2 h1))
      (not_sameCycle_of (hu.2 h0) (hv.not.2 h1))
  · exact iff_of_false (fun h => not_sameCycle_of ((onComp_sh _ _).2 (hv.2 h1)) (hu.not.2 h0)
      h.symm) (fun h => not_sameCycle_of (hv.2 h1) (hu.not.2 h0) h.symm)

theorem sign_rev (o : M.Orientation) (d : M.C × ZMod 4) (c : M.C)
    (h : M.OnComp d (c, 0) ↔ M.OnComp d (c, 1)) : M.sign (rev o d) c = M.sign o c := by
  have h3 : M.OnComp d (c, 3) ↔ M.OnComp d (c, 1) := by rw [sh_c1, onComp_sh]
  have o3 : o.out (c, 3) = !o.out (c, 1) := o.opp c 1
  unfold LinkCode.sign
  simp only [rev_out]
  by_cases hp : M.OnComp d (c, 0) <;> by_cases ho : o.out (c, 0) = true <;>
    by_cases ho1 : o.out (c, 1) = true <;> simp_all

theorem sw_rev (o : M.Orientation) (d : M.C × ZMod 4) :
    (⟨M, rev o d⟩ : OCode).sw = (⟨M, o⟩ : OCode).sw := by
  unfold OCode.sw
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hs : (⟨M, o⟩ : OCode).Self c
  · rw [if_pos ((self_rev o d c).2 hs), if_pos hs, OCode.sign, OCode.sign, sign_rev]
    have hu := onComp_underIn o d c
    have hv := onComp_overIn o d c
    exact hu.symm.trans ⟨fun h => onComp_trans h hs, fun h => onComp_trans h hs.symm⟩ |>.trans hv
  · rw [if_neg (mt (self_rev o d c).1 hs), if_neg hs]

end UOrient

namespace KParams

/-- Every code has an orientation. -/
theorem orientation_nonempty (M : LinkCode) : Nonempty M.Orientation := by
  exact ⟨UOrient.orient M⟩

/-- Orientations are connected by reversals of single components. -/
theorem orientations_connected {X : Type*} (M : LinkCode) (F : M.Orientation → X)
    (hF : ∀ o o' d, M.Reversed o o' d → F o = F o') (o o' : M.Orientation) : F o = F o' := by
  exact UOrient.connected_aux F hF o' _ o le_rfl

/-- The self-writhe does not depend on the orientation. -/
theorem sw_eq_swU (M : LinkCode) (o : M.Orientation) : (⟨M, o⟩ : OCode).sw = M.swU := by
  unfold LinkCode.swU
  rw [dif_pos ⟨o⟩]
  exact orientations_connected M (fun o => (⟨M, o⟩ : OCode).sw)
    (fun o o' d h => by rw [UOrient.eq_rev h, UOrient.sw_rev]) o _

end KParams

end Khovanov.Code
