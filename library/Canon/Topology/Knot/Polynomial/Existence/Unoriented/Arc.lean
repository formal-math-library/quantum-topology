import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Orientations
import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Iso

namespace Khovanov.Code
open LinkCode OCode

namespace KParams
namespace ArcRepl

section comp
variable (M : LinkCode)

/-- The opposite leg at the same crossing. -/
def opp2 (d : M.C × ZMod 4) : M.C × ZMod 4 := (d.1, d.2 + 2)

theorem opp2_opp2 (d : M.C × ZMod 4) : opp2 M (opp2 M d) = d := by
  obtain ⟨c, i⟩ := d
  simp only [opp2, Prod.mk.injEq, true_and]
  have : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  exact this i

theorem strand_apply (d : M.C × ZMod 4) : M.strand d = M.α (opp2 M d) := rfl

theorem strand_rev (d : M.C × ZMod 4) : M.strand (opp2 M (M.strand d)) = opp2 M d := by
  rw [strand_apply, opp2_opp2, strand_apply, M.α_α]

theorem strand_pow_rev (n : ℕ) (d : M.C × ZMod 4) :
    (M.strand ^ n) (opp2 M ((M.strand ^ n) d)) = opp2 M d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (M.strand ^ (n + 1)) d = M.strand ((M.strand ^ n) d) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [h, pow_succ, Equiv.Perm.mul_apply, strand_rev, ih]

theorem sameCycle_rev {d e : M.C × ZMod 4} (h : M.strand.SameCycle d e) :
    M.strand.SameCycle (opp2 M e) (opp2 M d) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨n, by rw [zpow_natCast, strand_pow_rev]⟩

theorem onComp_iff (d e : M.C × ZMod 4) :
    M.OnComp d e ↔ M.strand.SameCycle d e ∨ M.strand.SameCycle (opp2 M d) e := Iff.rfl

theorem onComp_refl (d : M.C × ZMod 4) : M.OnComp d d := Or.inl (Equiv.Perm.SameCycle.refl _ _)

theorem onComp_symm {d e : M.C × ZMod 4} (h : M.OnComp d e) : M.OnComp e d := by
  rw [onComp_iff] at h ⊢
  rcases h with h | h
  · exact Or.inl h.symm
  · have := sameCycle_rev M h
    rw [opp2_opp2] at this
    exact Or.inr this

theorem onComp_trans {d e f : M.C × ZMod 4} (h₁ : M.OnComp d e) (h₂ : M.OnComp e f) :
    M.OnComp d f := by
  rw [onComp_iff] at h₁ h₂ ⊢
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr ((sameCycle_rev M h₁).symm.trans h₂)
  · exact Or.inr (h₁.trans h₂)
  · have := sameCycle_rev M h₁
    rw [opp2_opp2] at this
    exact Or.inl (this.symm.trans h₂)

theorem onComp_opp2 (d e : M.C × ZMod 4) : M.OnComp (opp2 M d) e ↔ M.OnComp d e := by
  unfold OnComp
  rw [show ((opp2 M d).1, (opp2 M d).2 + 2) = opp2 M (opp2 M d) from rfl, opp2_opp2]
  exact or_comm

theorem onComp_α (d e : M.C × ZMod 4) : M.OnComp (M.α d) e ↔ M.OnComp d e := by
  have h1 : M.strand (opp2 M d) = M.α d := by rw [strand_apply, opp2_opp2]
  have h2 : M.strand (opp2 M (M.α d)) = d := by rw [strand_apply, opp2_opp2, M.α_α]
  constructor
  · intro h
    exact onComp_trans M (Or.inr ⟨1, by rw [zpow_one]; exact h1⟩) h
  · intro h
    exact onComp_trans M (Or.inr ⟨1, by rw [zpow_one]; exact h2⟩) h

end comp

section flip
variable {M : LinkCode} (o : M.Orientation) (F : M.C × ZMod 4 → Bool)

/-- The orientation `o` reversed where `F` holds (`F` constant on components). -/
def xorOrient (hF : ∀ d e, M.OnComp d e → F d = F e) : M.Orientation where
  out d := xor (o.out d) (F d)
  opp c i := by
    rw [o.opp, hF (c, i + 2) (c, i) ((onComp_opp2 M (c, i) _).2 (onComp_refl M _))]
    cases o.out (c, i) <;> cases F (c, i) <;> rfl
  edge d := by
    rw [o.edge, hF (M.α d) d ((onComp_α M d _).2 (onComp_refl M _))]
    cases o.out d <;> cases F d <;> rfl

end flip

section core
variable (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
  (i : Iso (N.M.erase A.cross) (N'.M.erase A'.cross))

/-- A leg of the erasure as a leg of the code. -/
def embL (x : (N'.M.erase A'.cross).C × ZMod 4) : N'.M.C × ZMod 4 := (x.1.1, x.2)

/-- Where the orientation of the second code disagrees with the carried one. -/
def dif (x : (N'.M.erase A'.cross).C × ZMod 4) : Bool :=
  xor ((N'.o.erase A'.cross).out x) ((orient i (N.o.erase A.cross)).out x)

theorem dif_opp2 (x : (N'.M.erase A'.cross).C × ZMod 4) :
    dif N N' A A' i (opp2 _ x) = dif N N' A A' i x := by
  unfold dif opp2
  rw [Orientation.opp, Orientation.opp]
  cases (N'.o.erase A'.cross).out x <;> cases (orient i (N.o.erase A.cross)).out x <;> rfl

theorem dif_strand (x : (N'.M.erase A'.cross).C × ZMod 4) :
    dif N N' A A' i ((N'.M.erase A'.cross).strand x) = dif N N' A A' i x := by
  rw [strand_apply, ← dif_opp2 N N' A A' i x]
  unfold dif
  rw [Orientation.edge, Orientation.edge]
  cases (N'.o.erase A'.cross).out (opp2 _ x) <;>
    cases (orient i (N.o.erase A.cross)).out (opp2 _ x) <;> rfl

theorem dif_sameCycle {x y : (N'.M.erase A'.cross).C × ZMod 4}
    (h : (N'.M.erase A'.cross).strand.SameCycle x y) : dif N N' A A' i x = dif N N' A A' i y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih (Equiv.Perm.SameCycle.refl _ _ |>.trans ⟨n, by rw [zpow_natCast]⟩), pow_succ',
      Equiv.Perm.mul_apply, dif_strand]

theorem dif_onComp {x y : (N'.M.erase A'.cross).C × ZMod 4}
    (h : (N'.M.erase A'.cross).OnComp x y) : dif N N' A A' i x = dif N N' A A' i y := by
  rcases h with h | h
  · exact dif_sameCycle N N' A A' i h
  · rw [← dif_sameCycle N N' A A' i h]
    exact (dif_opp2 N N' A A' i x).symm

theorem onComp_of_emb {x y : (N'.M.erase A'.cross).C × ZMod 4}
    (h : N'.M.OnComp (embL N' A' x) (embL N' A' y)) : (N'.M.erase A'.cross).OnComp x y := by
  rcases h with h | h
  · exact Or.inl ((Params.P6.sameCycle_erase N' A'.cross x y).2 h)
  · exact Or.inr ((Params.P6.sameCycle_erase N' A'.cross (opp2 _ x) y).2 h)

theorem dif_emb {x y : (N'.M.erase A'.cross).C × ZMod 4}
    (h : N'.M.OnComp (embL N' A' x) (embL N' A' y)) : dif N N' A A' i x = dif N N' A A' i y :=
  dif_onComp N N' A A' i (onComp_of_emb N' A' h)

open Classical in
/-- The reversal pattern: components meeting a leg of the erasure where the orientations
disagree. -/
noncomputable def flipF (d : N'.M.C × ZMod 4) : Bool :=
  decide (∃ x, N'.M.OnComp d (embL N' A' x) ∧ dif N N' A A' i x = true)

theorem flipF_comp (d e : N'.M.C × ZMod 4) (h : N'.M.OnComp d e) :
    flipF N N' A A' i d = flipF N N' A A' i e := by
  unfold flipF
  congr 1
  exact propext ⟨fun ⟨x, hx, h'⟩ => ⟨x, onComp_trans _ (onComp_symm _ h) hx, h'⟩,
    fun ⟨x, hx, h'⟩ => ⟨x, onComp_trans _ h hx, h'⟩⟩

theorem flipF_emb (x : (N'.M.erase A'.cross).C × ZMod 4) :
    flipF N N' A A' i (embL N' A' x) = dif N N' A A' i x := by
  unfold flipF
  by_cases h : dif N N' A A' i x = true
  · rw [h, decide_eq_true_iff]
    exact ⟨x, onComp_refl _ _, h⟩
  · rw [Bool.not_eq_true] at h
    rw [h, decide_eq_false_iff_not]
    rintro ⟨y, hy, h'⟩
    rw [← dif_emb N N' A A' i hy, h] at h'
    exact Bool.false_ne_true h'

/-- The re-oriented second code. -/
noncomputable def ro : N'.M.Orientation :=
  xorOrient N'.o (flipF N N' A A' i) (flipF_comp N N' A A' i)

theorem ro_erase (x : (N'.M.erase A'.cross).C × ZMod 4) :
    ((ro N N' A A' i).erase A'.cross).out x = (orient i (N.o.erase A.cross)).out x := by
  change xor (N'.o.out (embL N' A' x)) (flipF N N' A A' i (embL N' A' x)) = _
  rw [flipF_emb]
  unfold dif
  change xor (N'.o.out (embL N' A' x)) (xor (N'.o.out (embL N' A' x)) _) = _
  cases N'.o.out (embL N' A' x) <;> simp

/-- The erasures are oriented-isomorphic for the re-oriented second code. -/
def roIso : OIso (N.o.erase A.cross) ((ro N N' A A' i).erase A'.cross) where
  toIso := i
  out_eq c k := by
    rw [ro_erase]
    exact (oisoOrient i (N.o.erase A.cross)).out_eq c k

theorem symm_leg_leg {M M' : LinkCode} (φ : Iso M M') (d : M.C × ZMod 4) :
    φ.symm.leg (φ.leg d) = d := by
  simp [Iso.leg, Iso.symm, add_assoc, φ.r_add_r]

theorem pass_onComp (j : ℕ) : N'.M.OnComp A'.start (A'.pass j) :=
  Or.inl ⟨j, by rw [zpow_natCast]; rfl⟩

theorem mem_cross_of_lt (j : ℕ) (hj : j < A'.len) : (A'.pass j).1 ∈ A'.cross :=
  Finset.mem_image.2 ⟨A'.pass j, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩, rfl⟩

/-- The re-orientation keeps the component of the second arc. -/
theorem flipF_arc (hA : A.OK) (hA' : A'.OK) (hi : A.mark.map i.leg = A'.mark)
    (d : N'.M.C × ZMod 4) (hd : N'.M.OnComp A'.start d) : flipF N N' A A' i d = false := by
  by_contra hne
  rw [Bool.not_eq_false] at hne
  obtain ⟨x, hx, hdx⟩ := of_decide_eq_true hne
  have hsx : N'.M.OnComp A'.start (embL N' A' x) := onComp_trans _ hd hx
  obtain ⟨y, hy, hdy⟩ : ∃ y, N'.M.strand.SameCycle A'.start (embL N' A' y) ∧
      dif N N' A A' i y = true := by
    rcases onComp_symm _ hsx with h | h
    · exact ⟨x, h.symm, hdx⟩
    · exact ⟨opp2 _ x, h.symm, by rw [dif_opp2]; exact hdx⟩
  obtain ⟨k, hk, hke⟩ := Params.P4B.exists_pow_lt N' (x := A'.start) hy
  have hkc : (A'.pass k).1 ∉ A'.cross := by
    rw [show A'.pass k = embL N' A' y from hke]; exact y.1.2
  have hlen : A'.len ≤ k := by
    by_contra hlt
    exact hkc (mem_cross_of_lt N' A' k (by omega))
  cases hm' : A'.mark with
  | none => exact hkc (Params.O3.mark_none N' A' hm' k (by omega) hlen)
  | some m' =>
    obtain ⟨m, hm, hmm⟩ : ∃ m : (N.M.erase A.cross).C × ZMod 4, A.mark = some m ∧
        i.leg m = m' := by
      rw [hm'] at hi
      cases h : A.mark with
      | none => rw [h] at hi; cases hi
      | some m => rw [h] at hi; exact ⟨m, rfl, Option.some_injective _ hi⟩
    obtain ⟨j, hj⟩ := Params.O3.mark_some N' A' m' hm'
    obtain ⟨j', hj'⟩ := Params.O3.mark_some N A m hm
    have hdm : dif N N' A A' i m' = false := by
      unfold dif
      have h1 : (N'.o.erase A'.cross).out m' = false := by
        change N'.o.out (m'.1.1, m'.2) = false
        rw [hj]; exact Params.P4B.inc_pass A' hA' j
      have h2 : (orient i (N.o.erase A.cross)).out m' = false := by
        change N.o.out ((i.symm.leg m').1.1, (i.symm.leg m').2) = false
        rw [← hmm, symm_leg_leg, hj']; exact Params.P4B.inc_pass A hA j'
      rw [h1, h2]; rfl
    have hym : N'.M.OnComp (embL N' A' y) (embL N' A' m') :=
      Or.inl (hy.symm.trans ⟨j, by rw [zpow_natCast]; exact hj.symm⟩)
    rw [dif_emb N N' A A' i hym, hdm] at hdy
    exact Bool.false_ne_true hdy

theorem ro_agree (hA : A.OK) (hA' : A'.OK) (hi : A.mark.map i.leg = A'.mark)
    (d : N'.M.C × ZMod 4) (hd : N'.M.OnComp A'.start d) : (ro N N' A A' i).out d = N'.o.out d := by
  change xor _ (flipF N N' A A' i d) = _
  rw [flipF_arc N N' A A' i hA hA' hi d hd, Bool.xor_false]

theorem comp_pair (c : N'.M.C) (k : ZMod 4)
    (h : N'.M.OnComp A'.start (c, k) ∨ N'.M.OnComp A'.start (c, k + 2)) :
    N'.M.OnComp A'.start (c, k) := by
  rcases h with h | h
  · exact h
  · exact onComp_symm _ ((onComp_opp2 _ (c, k) _).1 (onComp_symm _ h))

theorem overIn_eq (hA : A.OK) (hA' : A'.OK) (hi : A.mark.map i.leg = A'.mark) (c : N'.M.C)
    (h : N'.M.OnComp A'.start (c, 1) ∨ N'.M.OnComp A'.start (c, 1 + 2)) :
    (⟨N'.M, ro N N' A A' i⟩ : OCode).overIn c = N'.overIn c := by
  unfold OCode.overIn
  rw [show (⟨N'.M, ro N N' A A' i⟩ : OCode).o.out (c, 1) = N'.o.out (c, 1) from
    ro_agree N N' A A' i hA hA' hi _ (comp_pair N' A' c 1 h)]

theorem underIn_eq (hA : A.OK) (hA' : A'.OK) (hi : A.mark.map i.leg = A'.mark) (c : N'.M.C)
    (h : N'.M.OnComp A'.start (c, 0) ∨ N'.M.OnComp A'.start (c, 0 + 2)) :
    (⟨N'.M, ro N N' A A' i⟩ : OCode).underIn c = N'.underIn c := by
  unfold OCode.underIn
  rw [show (⟨N'.M, ro N N' A A' i⟩ : OCode).o.out (c, 0) = N'.o.out (c, 0) from
    ro_agree N N' A A' i hA hA' hi _ (comp_pair N' A' c 0 h)]

theorem overIn_comp (s : OCode) (c : s.M.C) (d : s.Leg) (h : s.M.OnComp d (s.overIn c)) :
    s.M.OnComp d (c, 1) ∨ s.M.OnComp d (c, 1 + 2) := by
  unfold OCode.overIn at h
  split_ifs at h
  · exact Or.inr h
  · exact Or.inl h

theorem underIn_comp (s : OCode) (c : s.M.C) (d : s.Leg) (h : s.M.OnComp d (s.underIn c)) :
    s.M.OnComp d (c, 0) ∨ s.M.OnComp d (c, 0 + 2) := by
  unfold OCode.underIn at h
  split_ifs at h
  · exact Or.inr h
  · exact Or.inl h

end core

section arcs
variable {N N' : OCode} {A : N.Arc} {A' : N'.Arc}

/-- Top arc replacement data can be made oriented by re-orienting the second code. -/
theorem reorient_top (hA : A.IsTop) (hA' : A'.IsTop) (hr : N.UArcRel N' A A') :
    ∃ (o : N'.M.Orientation) (B : (⟨N'.M, o⟩ : OCode).Arc), B.IsTop ∧
      N.ArcRel ⟨N'.M, o⟩ A B := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨⟨hinc, hinj⟩, htop⟩ := hA'
  have hok : A'.OK := ⟨hinc, hinj⟩
  refine ⟨ro N N' A A' i, ⟨A'.start, A'.len⟩, ⟨⟨?_, hinj⟩, fun c hc => ?_⟩, roIso N N' A A' i, hi⟩
  · change (ro N N' A A' i).out A'.start = false
    rw [ro_agree N N' A A' i hA.1 hok hi _ (onComp_refl _ _)]; exact hinc
  · obtain ⟨j, hj, hjo, hju⟩ := htop c hc
    have hov := overIn_eq N N' A A' i hA.1 hok hi c
      (overIn_comp N' c _ (hjo ▸ pass_onComp N' A' j))
    refine ⟨j, hj, hjo.trans hov.symm, fun j' hj' h => hju j' hj' (h.trans ?_)⟩
    exact underIn_eq N N' A A' i hA.1 hok hi c
      (underIn_comp ⟨N'.M, ro N N' A A' i⟩ c _ (h ▸ pass_onComp N' A' j'))

/-- Bottom arc replacement data can be made oriented by re-orienting the second code. -/
theorem reorient_bot (hA : A.IsBottom) (hA' : A'.IsBottom) (hr : N.UArcRel N' A A') :
    ∃ (o : N'.M.Orientation) (B : (⟨N'.M, o⟩ : OCode).Arc), B.IsBottom ∧
      N.ArcRel ⟨N'.M, o⟩ A B := by
  obtain ⟨i, hi⟩ := hr
  obtain ⟨⟨hinc, hinj⟩, hbot⟩ := hA'
  have hok : A'.OK := ⟨hinc, hinj⟩
  refine ⟨ro N N' A A' i, ⟨A'.start, A'.len⟩, ⟨⟨?_, hinj⟩, fun c hc => ?_⟩, roIso N N' A A' i, hi⟩
  · change (ro N N' A A' i).out A'.start = false
    rw [ro_agree N N' A A' i hA.1 hok hi _ (onComp_refl _ _)]; exact hinc
  · obtain ⟨j, hj, hju, hjo⟩ := hbot c hc
    have hun := underIn_eq N N' A A' i hA.1 hok hi c
      (underIn_comp N' c _ (hju ▸ pass_onComp N' A' j))
    refine ⟨j, hj, hju.trans hun.symm, fun j' hj' h => hjo j' hj' (h.trans ?_)⟩
    exact overIn_eq N N' A A' i hA.1 hok hi c
      (overIn_comp ⟨N'.M, ro N N' A A' i⟩ c _ (h ▸ pass_onComp N' A' j'))

end arcs

section reverse

/-- The orientation `o` reversed on the component of the leg `d`. -/
def revO {M : LinkCode} (o : M.Orientation) (d : M.C × ZMod 4) : M.Orientation :=
  xorOrient o (fun e => decide (M.OnComp d e)) fun e e' h => by
    simp only [decide_eq_decide]
    exact ⟨fun h' => onComp_trans M h' h, fun h' => onComp_trans M h' (onComp_symm M h)⟩

theorem revO_out {M : LinkCode} (o : M.Orientation) (d e : M.C × ZMod 4) :
    (revO o d).out e = xor (o.out e) (decide (M.OnComp d e)) := rfl

/-- Agreement with the orientation on the component of a top arc keeps it top. -/
theorem top_of_agree {N' : OCode} {A' : N'.Arc} (hA' : A'.IsTop) (o : N'.M.Orientation)
    (hag : ∀ e, N'.M.OnComp A'.start e → o.out e = N'.o.out e) :
    (⟨A'.start, A'.len⟩ : (⟨N'.M, o⟩ : OCode).Arc).IsTop := by
  obtain ⟨⟨hinc, hinj⟩, htop⟩ := hA'
  have hov : ∀ c, N'.M.OnComp A'.start (c, 1) ∨ N'.M.OnComp A'.start (c, 1 + 2) →
      (⟨N'.M, o⟩ : OCode).overIn c = N'.overIn c := fun c h => by
    unfold OCode.overIn
    rw [show (⟨N'.M, o⟩ : OCode).o.out (c, 1) = N'.o.out (c, 1) from
      hag _ (comp_pair N' A' c 1 h)]
  have hun : ∀ c, N'.M.OnComp A'.start (c, 0) ∨ N'.M.OnComp A'.start (c, 0 + 2) →
      (⟨N'.M, o⟩ : OCode).underIn c = N'.underIn c := fun c h => by
    unfold OCode.underIn
    rw [show (⟨N'.M, o⟩ : OCode).o.out (c, 0) = N'.o.out (c, 0) from
      hag _ (comp_pair N' A' c 0 h)]
  refine ⟨⟨?_, hinj⟩, fun c hc => ?_⟩
  · change o.out A'.start = false
    rw [hag _ (onComp_refl _ _)]; exact hinc
  · obtain ⟨j, hj, hjo, hju⟩ := htop c hc
    have h1 := hov c (overIn_comp N' c _ (hjo ▸ pass_onComp N' A' j))
    refine ⟨j, hj, hjo.trans h1.symm, fun j' hj' h => hju j' hj' (h.trans ?_)⟩
    exact hun c (underIn_comp ⟨N'.M, o⟩ c _ (h ▸ pass_onComp N' A' j'))

/-- Agreement with the orientation on the component of a bottom arc keeps it bottom. -/
theorem bot_of_agree {N' : OCode} {A' : N'.Arc} (hA' : A'.IsBottom) (o : N'.M.Orientation)
    (hag : ∀ e, N'.M.OnComp A'.start e → o.out e = N'.o.out e) :
    (⟨A'.start, A'.len⟩ : (⟨N'.M, o⟩ : OCode).Arc).IsBottom := by
  obtain ⟨⟨hinc, hinj⟩, hbot⟩ := hA'
  have hov : ∀ c, N'.M.OnComp A'.start (c, 1) ∨ N'.M.OnComp A'.start (c, 1 + 2) →
      (⟨N'.M, o⟩ : OCode).overIn c = N'.overIn c := fun c h => by
    unfold OCode.overIn
    rw [show (⟨N'.M, o⟩ : OCode).o.out (c, 1) = N'.o.out (c, 1) from
      hag _ (comp_pair N' A' c 1 h)]
  have hun : ∀ c, N'.M.OnComp A'.start (c, 0) ∨ N'.M.OnComp A'.start (c, 0 + 2) →
      (⟨N'.M, o⟩ : OCode).underIn c = N'.underIn c := fun c h => by
    unfold OCode.underIn
    rw [show (⟨N'.M, o⟩ : OCode).o.out (c, 0) = N'.o.out (c, 0) from
      hag _ (comp_pair N' A' c 0 h)]
  refine ⟨⟨?_, hinj⟩, fun c hc => ?_⟩
  · change o.out A'.start = false
    rw [hag _ (onComp_refl _ _)]; exact hinc
  · obtain ⟨j, hj, hju, hjo⟩ := hbot c hc
    have h1 := hun c (underIn_comp N' c _ (hju ▸ pass_onComp N' A' j))
    refine ⟨j, hj, hju.trans h1.symm, fun j' hj' h => hjo j' hj' (h.trans ?_)⟩
    exact hov c (overIn_comp ⟨N'.M, o⟩ c _ (h ▸ pass_onComp N' A' j'))

theorem emb_onComp (N' : OCode) (A' : N'.Arc) {x y : (N'.M.erase A'.cross).C × ZMod 4}
    (h : (N'.M.erase A'.cross).OnComp x y) : N'.M.OnComp (embL N' A' x) (embL N' A' y) := by
  rcases h with h | h
  · exact Or.inl ((Params.P6.sameCycle_erase N' A'.cross x y).1 h)
  · exact Or.inr ((Params.P6.sameCycle_erase N' A'.cross (opp2 _ x) y).1 h)

theorem strand_leg {M M' : LinkCode} (φ : Iso M M') (x : M.C × ZMod 4) :
    M'.strand (φ.leg x) = φ.leg (M.strand x) := by
  rw [strand_apply, strand_apply, ← Iso.α_leg]
  congr 1
  exact (Iso.leg_add_two φ x).symm

theorem strand_pow_leg {M M' : LinkCode} (φ : Iso M M') (n : ℕ) (x : M.C × ZMod 4) :
    (M'.strand ^ n) (φ.leg x) = φ.leg ((M.strand ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, strand_leg, ← Equiv.Perm.mul_apply,
      ← pow_succ']

theorem onComp_leg {M M' : LinkCode} (φ : Iso M M') {x y : M.C × ZMod 4} (h : M.OnComp x y) :
    M'.OnComp (φ.leg x) (φ.leg y) := by
  have hs : ∀ {u v}, M.strand.SameCycle u v → M'.strand.SameCycle (φ.leg u) (φ.leg v) :=
    fun {u v} h => by
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨n, by rw [zpow_natCast, strand_pow_leg]⟩
  rcases h with h | h
  · exact Or.inl (hs h)
  · refine Or.inr ?_
    have := hs h
    rwa [show φ.leg (x.1, x.2 + 2) = ((φ.leg x).1, (φ.leg x).2 + 2) from
      Iso.leg_add_two φ x] at this

theorem onComp_leg_iff {M M' : LinkCode} (φ : Iso M M') (x y : M.C × ZMod 4) :
    M'.OnComp (φ.leg x) (φ.leg y) ↔ M.OnComp x y := by
  refine ⟨fun h => ?_, onComp_leg φ⟩
  have := onComp_leg φ.symm h
  rwa [symm_leg_leg, symm_leg_leg] at this

/-- Reversing corresponding components keeps the erasures oriented-isomorphic. -/
def revIso (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (x0 : (N.M.erase A.cross).C × ZMod 4) :
    OIso ((revO N.o (embL N A x0)).erase A.cross)
      ((revO N'.o (embL N' A' (i.leg x0))).erase A'.cross) where
  toIso := i.toIso
  out_eq c k := by
    change xor (N'.o.out (embL N' A' (i.leg (c, k))))
        (decide (N'.M.OnComp (embL N' A' (i.leg x0)) (embL N' A' (i.leg (c, k))))) =
      xor (N.o.out (embL N A (c, k))) (decide (N.M.OnComp (embL N A x0) (embL N A (c, k))))
    have h1 : N'.o.out (embL N' A' (i.leg (c, k))) = N.o.out (embL N A (c, k)) := i.out_eq c k
    have h2 : N'.M.OnComp (embL N' A' (i.leg x0)) (embL N' A' (i.leg (c, k))) ↔
        N.M.OnComp (embL N A x0) (embL N A (c, k)) :=
      ⟨fun h => emb_onComp N A ((onComp_leg_iff i.toIso _ _).1 (onComp_of_emb N' A' h)),
        fun h => emb_onComp N' A' ((onComp_leg_iff i.toIso _ _).2 (onComp_of_emb N A h))⟩
    rw [h1, decide_eq_decide.2 h2]

theorem sign_xor {M : LinkCode} (o : M.Orientation) (F : M.C × ZMod 4 → Bool)
    (hF : ∀ d e, M.OnComp d e → F d = F e) (c : M.C) (h1 : F (c, 1) = F (c, 3))
    (hne : F (c, 1) = !F (c, 0)) :
    decide (M.sign (xorOrient o F hF) c = -1) = !decide (M.sign o c = -1) := by
  have e2 : o.out (c, 2) = !o.out (c, 0) := o.opp c 0
  have e3 : o.out (c, 3) = !o.out (c, 1) := o.opp c 1
  unfold LinkCode.sign
  change decide ((if xor (o.out (c, if xor (o.out (c, 0)) (F (c, 0)) then 3 else 1))
      (F (c, if xor (o.out (c, 0)) (F (c, 0)) then 3 else 1)) then 1 else -1 : ℤˣ) = -1) = _
  cases hu : o.out (c, 0) <;> cases hf : F (c, 0) <;> cases hv : o.out (c, 1) <;>
    simp [hf, hv, e3, ← h1, hne]

theorem sameCycle_of_onComp (s : OCode) {u v : s.Leg} (hu : s.Inc u) (hv : s.Inc v)
    (h : s.M.OnComp u v) : s.next.SameCycle u v := by
  rcases h with h | h
  · exact h
  · exfalso
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have h2 := (Params.P4B.inc_pow s (opp2 s.M u) n).1 hv
    unfold OCode.Inc at hu h2
    change s.o.out (u.1, u.2 + 2) = false at h2
    rw [s.o.opp, hu] at h2
    exact Bool.noConfusion h2

theorem not_onComp_01 (s : OCode) (c : s.M.C) (hs : ¬ s.Self c) : ¬ s.M.OnComp (c, 0) (c, 1) := by
  intro h
  apply hs
  refine sameCycle_of_onComp s (Params.O4.underIn_inc s c) (Params.O4.overIn_inc s c) ?_
  have hu : s.M.OnComp (s.underIn c) (c, 0) := by
    unfold OCode.underIn; split_ifs
    · exact (onComp_opp2 _ (c, 0) _).2 (onComp_refl _ _)
    · exact onComp_refl _ _
  have hv : s.M.OnComp (c, 1) (s.overIn c) := by
    unfold OCode.overIn; split_ifs
    · exact onComp_symm _ ((onComp_opp2 _ (c, 1) _).2 (onComp_refl _ _))
    · exact onComp_refl _ _
  exact onComp_trans _ hu (onComp_trans _ h hv)

/-- A leg of the erasure on the component of the arc stays there on the other side. -/
theorem comp_transfer (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
    (i : Iso (N.M.erase A.cross) (N'.M.erase A'.cross))
    (hi : A.mark.map i.leg = A'.mark) (x : (N.M.erase A.cross).C × ZMod 4)
    (hx : N.M.OnComp A.start (embL N A x)) : N'.M.OnComp A'.start (embL N' A' (i.leg x)) := by
  obtain ⟨y, hy, hyx⟩ : ∃ y, N.M.strand.SameCycle A.start (embL N A y) ∧
      (N.M.erase A.cross).OnComp y x := by
    rcases onComp_symm _ hx with h | h
    · exact ⟨x, h.symm, onComp_refl _ _⟩
    · exact ⟨opp2 _ x, h.symm, (onComp_opp2 _ x _).2 (onComp_refl _ _)⟩
  obtain ⟨k, hk, hke⟩ := Params.P4B.exists_pow_lt N (x := A.start) hy
  have hkc : (A.pass k).1 ∉ A.cross := by
    rw [show A.pass k = embL N A y from hke]; exact y.1.2
  have hlen : A.len ≤ k := by
    by_contra hlt
    exact hkc (mem_cross_of_lt N A k (by omega))
  cases hm : A.mark with
  | none => exact absurd (Params.O3.mark_none N A hm k (by omega) hlen) hkc
  | some m =>
    have hm' : A'.mark = some (i.leg m) := by rw [← hi, hm]; rfl
    obtain ⟨j, hj⟩ := Params.O3.mark_some N A m hm
    obtain ⟨j', hj'⟩ := Params.O3.mark_some N' A' _ hm'
    have hsm : N.M.strand.SameCycle A.start (embL N A m) :=
      ⟨j, by rw [zpow_natCast]; exact hj.symm⟩
    have hmy : (N.M.erase A.cross).OnComp m y := onComp_of_emb N A (Or.inl (hsm.symm.trans hy))
    have h2 := emb_onComp N' A' (onComp_leg i (onComp_trans _ hmy hyx))
    exact onComp_trans _ (Or.inl ⟨j', by rw [zpow_natCast]; exact hj'.symm⟩) h2

/-- At a crossing between two components, off the arcs of oriented arc data, one component can
be reversed on both sides so that the arcs keep their direction, the erasures stay
oriented-isomorphic, and the sign at the crossing changes. -/
theorem rev_data (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) (hs : ¬ N.Self c) :
    ∃ (o₁ : N.M.Orientation) (o₁' : N'.M.Orientation)
      (i₁ : OIso (o₁.erase A.cross) (o₁'.erase A'.cross)),
      (i₁.e ⟨c, hc⟩).1 = (i.e ⟨c, hc⟩).1 ∧
      A.mark.map (fun d => (i₁.e d.1, d.2 + i₁.r d.1)) = A'.mark ∧
      (∀ e, N.M.OnComp A.start e → o₁.out e = N.o.out e) ∧
      (∀ e, N'.M.OnComp A'.start e → o₁'.out e = N'.o.out e) ∧
      decide (N.M.sign o₁ c = -1) = !decide (N.M.sign N.o c = -1) := by
  have h01 := not_onComp_01 N c hs
  let k : ZMod 4 := if N.M.OnComp A.start (c, 0) then 1 else 0
  have hk : ¬ N.M.OnComp A.start (c, k) := by
    by_cases h0 : N.M.OnComp A.start (c, 0)
    · simp only [k, if_pos h0]
      exact fun h1 => h01 (onComp_trans _ (onComp_symm _ h0) h1)
    · simp only [k, if_neg h0]; exact h0
  let x0 : (N.M.erase A.cross).C × ZMod 4 := (⟨c, hc⟩, k)
  let φ : Iso (N.M.erase A.cross) (N'.M.erase A'.cross) := i.toIso
  have hmk : ∀ mk : Option ((N.M.erase A.cross).C × ZMod 4),
      Option.map φ.symm.leg (Option.map φ.leg mk) = mk := fun mk => by
    cases mk <;> simp [symm_leg_leg]
  have hk' : ¬ N'.M.OnComp A'.start (embL N' A' (φ.leg x0)) := fun h => by
    have := comp_transfer N' N A' A φ.symm (by rw [← hi]; exact hmk A.mark) _ h
    rw [symm_leg_leg] at this
    exact hk this
  have hag : ∀ (s : OCode) (a d : s.Leg), ¬ s.M.OnComp a d → ∀ e, s.M.OnComp a e →
      (revO s.o d).out e = s.o.out e := fun s a d hd e he => by
    rw [revO_out, decide_eq_false (fun h => hd (onComp_trans _ he (onComp_symm _ h))),
      Bool.xor_false]
  refine ⟨revO N.o (c, k), revO N'.o (embL N' A' (φ.leg x0)), revIso N N' A A' i x0, rfl,
    hi, hag N _ _ hk, hag N' _ _ hk', ?_⟩
  have hF : ∀ e, decide (N.M.OnComp (c, k) (c, e + 2)) = decide (N.M.OnComp (c, k) (c, e)) :=
    fun e => decide_eq_decide.2 ⟨fun h => onComp_trans _ h
      ((onComp_opp2 _ (c, e) _).2 (onComp_refl _ _)), fun h =>
      onComp_trans _ h (onComp_symm _ ((onComp_opp2 _ (c, e) _).2 (onComp_refl _ _)))⟩
  refine sign_xor N.o _ _ c (hF 1).symm ?_
  by_cases h0 : N.M.OnComp A.start (c, 0)
  · have e1 : k = 1 := if_pos h0
    rw [e1, decide_eq_true (onComp_refl _ _),
      decide_eq_false (fun h => h01 (onComp_symm _ h))]; rfl
  · have e1 : k = 0 := if_neg h0
    rw [e1, decide_eq_true (onComp_refl _ _), decide_eq_false h01]; rfl

end reverse

end ArcRepl
end KParams

end Khovanov.Code

namespace Khovanov.Code
open LinkCode OCode Params.O3

namespace ArcCarry

section carry
variable {N : OCode} (c : N.M.C) (x : Bool)

/-- The leg of the code under a leg of a smoothing. -/
def up (d : (N.M.smooth c x).C × ZMod 4) : N.Leg := (d.1.1, d.2)

theorem up_inj {d e : (N.M.smooth c x).C × ZMod 4} (h : up c x d = up c x e) : d = e := by
  obtain ⟨⟨y, hy⟩, i⟩ := d
  obtain ⟨⟨z, hz⟩, j⟩ := e
  simp only [up, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem next_up (o₁ : (N.M.smooth c x).Orientation) (d : (N.M.smooth c x).C × ZMod 4)
    (h : (N.next (up c x d)).1 ≠ c) : up c x ((⟨_, o₁⟩ : OCode).next d) = N.next (up c x d) := by
  have h' : (N.M.α (d.1.1, d.2 + 2)).1 ∉ ({c} : Finset N.M.C) := by
    rw [Finset.mem_singleton]; exact h
  have := LinkCode.splice_α_one N.M {c} (fun d => (d.1, smoothConn x d.2)) (d.1, d.2 + 2) h'
  change up c x ((N.M.splice {c} _).α (d.1, d.2 + 2)) = _
  rw [this]; rfl

/-- An arc not starting at `c`, carried to the smoothing at `c` with orientation `o₁`. -/
def tr (A : N.Arc) (h : A.start.1 ≠ c) (o₁ : (N.M.smooth c x).Orientation) :
    (⟨_, o₁⟩ : OCode).Arc :=
  ⟨(⟨A.start.1, by simpa using h⟩, A.start.2), A.len⟩

variable (A : N.Arc) (hc : c ∉ A.cross) (h : A.start.1 ≠ c) (o₁ : (N.M.smooth c x).Orientation)

include hc in
theorem tr_pass (j : ℕ) (hj : j < A.len ∨ j = 0) :
    up c x ((tr c x A h o₁).pass j) = A.pass j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj' : j + 1 < A.len := by omega
    have ih' := ih (Or.inl (by omega))
    have hn : (N.next (up c x ((tr c x A h o₁).pass j))).1 ≠ c := by
      rw [ih']
      intro he
      apply hc
      rw [← he]
      exact (mem_cross N A _).2 ⟨j + 1, hj', by
        show ((N.next ^ (j + 1)) A.start).1 = _
        rw [pow_succ', Equiv.Perm.mul_apply]; rfl⟩
    show up c x (((⟨_, o₁⟩ : OCode).next ^ (j + 1)) _) = (N.next ^ (j + 1)) A.start
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    exact (next_up c x o₁ _ hn).trans (congrArg N.next ih')

include hc in
theorem tr_cross (y : (N.M.smooth c x).C) : y ∈ (tr c x A h o₁).cross ↔ y.1 ∈ A.cross := by
  rw [mem_cross, mem_cross]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, by rw [← tr_pass c x A hc h o₁ j (Or.inl hj)]; rfl⟩
  · rintro ⟨j, hj, hy⟩
    exact ⟨j, hj, Subtype.ext (by
      rw [← hy, ← tr_pass c x A hc h o₁ j (Or.inl hj)]; rfl)⟩

/-- Orientations are constant along strands. -/
theorem out_next (t : OCode) (e : t.Leg) : t.o.out (t.next e) = t.o.out e := by
  show t.o.out (t.M.α (e.1, e.2 + 2)) = _
  rw [t.o.edge, t.o.opp, Bool.not_not]

theorem out_next_pow (t : OCode) (e : t.Leg) (k : ℕ) : t.o.out ((t.next ^ k) e) = t.o.out e := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, out_next, ih]

theorem underIn_cases (t : OCode) (z : t.M.C) :
    t.underIn z = (z, 0) ∨ t.underIn z = (z, 0 + 2) := by
  unfold OCode.underIn
  split_ifs
  · exact Or.inr (Prod.ext rfl (show (2 : ZMod 4) = 0 + 2 by decide))
  · exact Or.inl rfl

theorem overIn_cases (t : OCode) (z : t.M.C) :
    t.overIn z = (z, 1) ∨ t.overIn z = (z, 1 + 2) := by
  unfold OCode.overIn
  split_ifs
  · exact Or.inr (Prod.ext rfl (show (3 : ZMod 4) = 1 + 2 by decide))
  · exact Or.inl rfl

variable (hA : A.OK) (hout : o₁.out (tr c x A h o₁).start = false)
include hc hA hout

/-- Along the carried arc the orientation agrees with the old one. -/
theorem agree (y : (N.M.smooth c x).C) (k : ZMod 4) (j : ℕ) (hj : j < A.len)
    (hp : A.pass j = (y.1, k) ∨ A.pass j = (y.1, k + 2)) : o₁.out (y, k) = N.o.out (y.1, k) := by
  have hV : o₁.out ((tr c x A h o₁).pass j) = false :=
    (out_next_pow ⟨_, o₁⟩ _ j).trans hout
  have hU : N.o.out (A.pass j) = false := (out_next_pow N _ j).trans hA.1
  have hP := tr_pass c x A hc h o₁ j (Or.inl hj)
  rcases hp with hp | hp
  · have e : (y, k) = (tr c x A h o₁).pass j := up_inj c x (by rw [hP, hp]; rfl)
    rw [e, hV]
    rw [hp] at hU
    exact hU.symm
  · have e : (y, k + 2) = (tr c x A h o₁).pass j := up_inj c x (by rw [hP, hp]; rfl)
    have h1 := o₁.opp y k
    have h2 := N.o.opp y.1 k
    rw [e, hV] at h1
    rw [hp] at hU
    rw [hU] at h2
    have a1 : o₁.out (y, k) = true := by
      cases hh : o₁.out (y, k)
      · rw [hh] at h1; exact absurd h1 (by decide)
      · rfl
    have a2 : N.o.out (y.1, k) = true := by
      cases hh : N.o.out (y.1, k)
      · rw [hh] at h2; exact absurd h2 (by decide)
      · rfl
    rw [a1, a2]

theorem up_underIn (y : (N.M.smooth c x).C) (j : ℕ) (hj : j < A.len)
    (hp : A.pass j = up c x ((⟨_, o₁⟩ : OCode).underIn y) ∨ A.pass j = N.underIn y.1) :
    up c x ((⟨_, o₁⟩ : OCode).underIn y) = N.underIn y.1 := by
  have ha : o₁.out (y, 0) = N.o.out (y.1, 0) := by
    refine agree c x A hc h o₁ hA hout y 0 j hj ?_
    rcases hp with hp | hp
    · rcases underIn_cases (⟨_, o₁⟩ : OCode) y with e | e <;> rw [e] at hp <;> [left; right] <;>
        exact hp
    · rcases underIn_cases N y.1 with e | e <;> rw [e] at hp <;> [left; right] <;> exact hp
  unfold OCode.underIn
  rw [ha]
  split_ifs <;> rfl

theorem up_overIn (y : (N.M.smooth c x).C) (j : ℕ) (hj : j < A.len)
    (hp : A.pass j = up c x ((⟨_, o₁⟩ : OCode).overIn y) ∨ A.pass j = N.overIn y.1) :
    up c x ((⟨_, o₁⟩ : OCode).overIn y) = N.overIn y.1 := by
  have ha : o₁.out (y, 1) = N.o.out (y.1, 1) := by
    refine agree c x A hc h o₁ hA hout y 1 j hj ?_
    rcases hp with hp | hp
    · rcases overIn_cases (⟨_, o₁⟩ : OCode) y with e | e <;> rw [e] at hp <;> [left; right] <;>
        exact hp
    · rcases overIn_cases N y.1 with e | e <;> rw [e] at hp <;> [left; right] <;> exact hp
  unfold OCode.overIn
  rw [ha]
  split_ifs <;> rfl

theorem tr_ok : (tr c x A h o₁).OK := by
  refine ⟨hout, fun i hi j hj hij => hA.2 i hi j hj ?_⟩
  rw [← tr_pass c x A hc h o₁ i (Or.inl hi), ← tr_pass c x A hc h o₁ j (Or.inl hj), hij]

omit hA in
theorem tr_top (hT : A.IsTop) : (tr c x A h o₁).IsTop := by
  refine ⟨tr_ok c x A hc h o₁ hT.1 hout, fun y hy => ?_⟩
  obtain ⟨i, hi, hpi, hlt⟩ := hT.2 y.1 ((tr_cross c x A hc h o₁ y).1 hy)
  refine ⟨i, hi, up_inj c x ?_, fun j hj hpj => hlt j hj ?_⟩
  · rw [tr_pass c x A hc h o₁ i (Or.inl hi), up_overIn c x A hc h o₁ hT.1 hout y i hi
      (Or.inr hpi), hpi]
  · have e := tr_pass c x A hc h o₁ j (Or.inl hj)
    rw [hpj] at e
    rw [← e, up_underIn c x A hc h o₁ hT.1 hout y j hj (Or.inl e.symm)]

omit hA in
theorem tr_bottom (hB : A.IsBottom) : (tr c x A h o₁).IsBottom := by
  refine ⟨tr_ok c x A hc h o₁ hB.1 hout, fun y hy => ?_⟩
  obtain ⟨j, hj, hpj, hlt⟩ := hB.2 y.1 ((tr_cross c x A hc h o₁ y).1 hy)
  refine ⟨j, hj, up_inj c x ?_, fun i hi hpi => hlt i hi ?_⟩
  · rw [tr_pass c x A hc h o₁ j (Or.inl hj), up_underIn c x A hc h o₁ hB.1 hout y j hj
      (Or.inr hpj), hpj]
  · have e := tr_pass c x A hc h o₁ i (Or.inl hi)
    rw [hpi] at e
    rw [← e, up_overIn c x A hc h o₁ hB.1 hout y i hi (Or.inl e.symm)]

end carry

section walk
variable (N : OCode) (c : N.M.C) (x : Bool)

/-- The connection of the smoothed strand: the smoothing `x` at `c`, straight through
elsewhere. -/
def κx (e : N.Leg) : N.Leg :=
  if e.1 = c then (e.1, smoothConn x e.2) else (e.1, e.2 + 2)

theorem κx_κx (e : N.Leg) : κx N c x (κx N c x e) = e := by
  have key : ∀ b i, smoothConn b (smoothConn b i) = i := by decide
  unfold κx
  by_cases h : e.1 = c
  · simp only [h, if_true, key]
    exact Prod.ext h.symm rfl
  · simp only [h, if_false]
    refine Prod.ext rfl ?_
    show e.2 + 2 + 2 = e.2
    rw [add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]

/-- The strand successor of the smoothing at `c`, before skipping the legs at `c`. -/
def Gx : Equiv.Perm N.Leg := N.M.αPerm * Function.Involutive.toPerm (κx N c x) (κx_κx N c x)

theorem Gx_off (e : N.Leg) (h : e.1 ≠ c) : Gx N c x e = N.next e := by
  show N.M.α (κx N c x e) = _
  rw [κx, if_neg h]; rfl

theorem Gx_on (e : N.Leg) (h : e.1 = c) : Gx N c x e = N.M.α (e.1, smoothConn x e.2) := by
  show N.M.α (κx N c x e) = _
  rw [κx, if_pos h]

/-- The strand successor of the smoothing is the first return of `Gx` off `c`. -/
theorem xnext_hit (o₁ : (N.M.smooth c x).Orientation) (d : (N.M.smooth c x).C × ZMod 4) :
    Hit (Gx N c x) (fun e => e.1 = c) (up c x d) (up c x ((⟨_, o₁⟩ : OCode).next d)) := by
  obtain ⟨n, hn, hk⟩ := (N.M.spliceα_eq_iff {c}
    (fun d => (d.1, smoothConn x d.2)) (d.1, d.2 + 2)
    ((⟨_, o₁⟩ : OCode).next d)).1 rfl
  have key : ∀ k ≤ n, (N.M.walk {c} (fun d => (d.1, smoothConn x d.2)) ^ (k + 1))
      (d.1.1, d.2 + 2) = (Gx N c x ^ (k + 1)) (up c x d) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hd : d.1.1 ≠ c := by simpa using d.1.2
      rw [zero_add, pow_one, pow_one, LinkCode.walk_apply,
        LinkCode.effConn_of_not_mem _ _ _ _ (by simpa using hd), Gx_off N c x _ hd]
      rfl
    | succ k ih =>
      intro hkn
      have hm := hk k (by omega)
      rw [ih (by omega)] at hm
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), LinkCode.walk_apply,
        LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _ hm,
        pow_succ' (Gx N c x) (k + 1), Equiv.Perm.mul_apply, Gx_on N c x _ (by simpa using hm)]
  refine ⟨⟨n, (key n le_rfl).symm.trans hn, fun k hk' => ?_⟩, ?_⟩
  · have := hk k hk'
    rw [key k hk'.le] at this
    simpa using this
  · have := ((⟨_, o₁⟩ : OCode).next d).1.2
    simpa [up] using this

/-- The walk of the smoothing `x` at `g`. -/
def sWalkx (E : OCode) (g : E.M.C) (x : Bool) : Equiv.Perm E.Leg :=
  E.M.walk {g} fun d => (d.1, smoothConn x d.2)

open Classical in
/-- Where the strand entering along `m` continues after the smoothing `x` at `g`: `m` itself
off `g`, else the first leg off `g` reached by the smoothing walk (`none`: a free circle). -/
noncomputable def smarkx (E : OCode) (g : E.M.C) (x : Bool) :
    Option E.Leg → Option ((E.M.smooth g x).C × ZMod 4)
  | none => none
  | some m =>
    if h : m.1 = g then
      if hx : ∃ n, ((sWalkx E g x ^ (n + 1)) m).1 ≠ g then
        some (⟨((sWalkx E g x ^ (Nat.find hx + 1)) m).1, by
          simpa using Nat.find_spec hx⟩, ((sWalkx E g x ^ (Nat.find hx + 1)) m).2)
      else none
    else some (⟨m.1, by simpa using h⟩, m.2)

/-- The smoothing walk of the erasure, from a leg at `c`, is the first return of `Gx` off the
erased crossings. -/
theorem swalk_hit (A : N.Arc) (hc : c ∉ A.cross) (m : (N.erase A.cross).Leg)
    (hm : m.1 = ⟨c, hc⟩) :
    Hit (Gx N c x) (fun e => e.1 ∈ A.cross) (dn m)
      (dn (sWalkx (N.erase A.cross) ⟨c, hc⟩ x m)) := by
  obtain ⟨⟨mc, hmc⟩, mi⟩ := m
  have hm' : mc = c := congrArg Subtype.val hm
  subst hm'
  set y : (N.erase A.cross).Leg := (⟨mc, hmc⟩, smoothConn x mi)
  have hsw : sWalkx (N.erase A.cross) ⟨mc, hc⟩ x (⟨mc, hmc⟩, mi) =
      (N.erase A.cross).M.α y := by
    unfold sWalkx
    rw [LinkCode.walk_apply]
    congr 1
    exact LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _
      (Finset.mem_singleton.2 (Subtype.ext rfl))
  rw [hsw]
  obtain ⟨n, hn, hk⟩ := (N.M.spliceα_eq_iff A.cross (fun d => (d.1, d.2 + 2)) y
    ((N.erase A.cross).M.α y)).1 rfl
  have key : ∀ k ≤ n, (N.M.walk A.cross (fun d => (d.1, d.2 + 2)) ^ (k + 1)) (y.1.1, y.2) =
      (Gx N mc x ^ (k + 1)) (dn (⟨⟨mc, hmc⟩, mi⟩ : (N.erase A.cross).Leg)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [zero_add, pow_one, pow_one, LinkCode.walk_apply,
        LinkCode.effConn_of_not_mem _ _ _ _ hmc, Gx_on N mc x _ rfl]
      rfl
    | succ k ih =>
      intro hkn
      have hm := hk k (by omega)
      rw [ih (by omega)] at hm
      have hne : ((Gx N mc x ^ (k + 1)) (dn (⟨⟨mc, hmc⟩, mi⟩ : (N.erase A.cross).Leg))).1 ≠
          mc := fun h => hmc (h ▸ hm)
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), LinkCode.walk_apply,
        LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_erase _ _) _ hm,
        pow_succ' (Gx N mc x) (k + 1), Equiv.Perm.mul_apply, Gx_off N mc x _ hne]
      rfl
  refine ⟨⟨n, (key n le_rfl).symm.trans hn, fun k hk' => ?_⟩, ?_⟩
  · have := hk k hk'
    rwa [key k hk'.le] at this
  · exact ((N.erase A.cross).M.α y).1.2

end walk

/-- The continued mark as a first return of the smoothing walk. -/
theorem smarkx_eq (E : OCode) (g : E.M.C) (x : Bool) (m : E.Leg) (hm : m.1 = g)
    (y : (E.M.smooth g x).C × ZMod 4) :
    smarkx E g x (some m) = some y ↔ Hit (sWalkx E g x) (fun d => d.1 = g) m (y.1.1, y.2) := by
  classical
  simp only [smarkx, dif_pos hm]
  split_ifs with hx
  · have hH : Hit (sWalkx E g x) (fun d => d.1 = g) m ((sWalkx E g x ^ (Nat.find hx + 1)) m) :=
      ⟨⟨Nat.find hx, rfl, fun k hk => by
        by_contra hc; exact Nat.find_min hx hk hc⟩, Nat.find_spec hx⟩
    constructor
    · rintro hxe
      cases hxe
      exact hH
    · intro h
      have := hit_unique hH h
      obtain ⟨⟨x1, hx1⟩, x2⟩ := y
      congr 1
      have h1 := congrArg Prod.fst this
      have h2 := congrArg Prod.snd this
      exact Prod.ext (Subtype.ext h1) h2
  · simp only [false_iff]
    rintro ⟨⟨n, hn, -⟩, hne⟩
    exact hx ⟨n, by rw [hn]; exact hne⟩

/-- Marks after the smoothing `x` off an arc not starting at the smoothed crossing: the mark of
the carried arc lies over the leg where the strand of the old mark continues. -/
theorem mark_smooth (N : OCode) (A : N.Arc) (hA : A.OK) (c : N.M.C) (hc : c ∉ A.cross)
    (h : A.start.1 ≠ c) (x : Bool) (o₁ : (N.M.smooth c x).Orientation)
    (hout : o₁.out (tr c x A h o₁).start = false) :
    (tr c x A h o₁).mark.map (fun d => (d.1.1.1, d.2)) =
      (smarkx (N.erase A.cross) ⟨c, hc⟩ x A.mark).map (fun d => (d.1.1.1, d.2)) := by
  set B := tr c x A h o₁ with hBdef
  rcases Nat.eq_zero_or_pos A.len with h0 | hl
  · have hB0 : B.start.1 ∉ B.cross := fun hx => by
      obtain ⟨j, hj, -⟩ := (mem_cross _ B _).1 hx
      exact absurd hj (by simp [B, tr, h0])
    have hA0 : A.start.1 ∉ A.cross := fun hx => by
      obtain ⟨j, hj, -⟩ := (mem_cross _ A _).1 hx; omega
    rw [mark_len_zero _ B (by simp [B, tr, h0]) hB0, mark_len_zero _ A h0 hA0]
    simp only [Option.map_some, smarkx]
    split_ifs with h' <;> first | exact absurd (congrArg Subtype.val h') h | rfl
  have hp : up c x (B.pass (A.len - 1)) = A.pass (A.len - 1) :=
    tr_pass c x A hc h o₁ _ (Or.inl (by omega))
  have hpc : (A.pass (A.len - 1)).1 ≠ c := fun he =>
    hc (he ▸ (mem_cross N A _).2 ⟨A.len - 1, by omega, rfl⟩)
  have hR : ∀ y : (N.M.smooth c x).C × ZMod 4, (up c x y).1 ∈ A.cross ↔ y.1 ∈ B.cross :=
    fun y => (tr_cross c x A hc h o₁ y.1).symm
  have hBok : B.OK := tr_ok c x A hc h o₁ hA hout
  have hL : ∀ y, (B.mark.map fun d => (d.1.1.1, d.2)) = some y ↔
      Hit (Gx N c x) (fun e => e.1 = c ∨ e.1 ∈ A.cross) (A.pass (A.len - 1)) y := by
    intro y
    have e1 : (B.mark.map fun d => (d.1.1.1, d.2)) = (B.mark.map dn).map (up c x) := by
      rw [Option.map_map]; rfl
    rw [e1, map_eq_some]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' := (mark_eq _ B hBok hl z).1 hz
      rw [← hp]
      exact hit_lift (f := Gx N c x) (g := (⟨_, o₁⟩ : OCode).next) (ι := up c x)
        (Pa := fun e => e.1 = c) (R := fun e => e.1 ∈ A.cross)
        (P' := fun e => e.1 ∈ B.cross) (S := fun _ => True)
        (fun e _ => xnext_hit N c x o₁ e) (fun _ _ => trivial) hR _ _ trivial hz'
    · rintro ⟨⟨n, hn, hk⟩, hy⟩
      obtain ⟨z, hz, rfl⟩ := hit_proj (f := Gx N c x) (g := (⟨_, o₁⟩ : OCode).next)
        (ι := up c x) (Pa := fun e => e.1 = c) (R := fun e => e.1 ∈ A.cross)
        (P' := fun e => e.1 ∈ B.cross) (S := fun _ => True)
        (fun e _ => xnext_hit N c x o₁ e) (fun _ _ => trivial) hR n _ y trivial
        (by rw [hp]; exact hn) (fun k hk' => by rw [hp]; exact hk k hk') hy
      exact ⟨z, (mark_eq _ B hBok hl z).2 hz, rfl⟩
  apply Option.ext
  intro y
  rw [hL y]
  have hGN : ∀ b, Hit N.next (fun e => e.1 ∈ A.cross) (A.pass (A.len - 1)) b ↔
      Hit (Gx N c x) (fun e => e.1 ∈ A.cross) (A.pass (A.len - 1)) b := by
    intro b
    have hPT : ∀ e : N.Leg, e.1 ∈ A.cross → e.1 ≠ c := fun e he hce => hc (hce ▸ he)
    exact ⟨fun H => ⟨reach_congr (T := fun e => e.1 ≠ c) hPT
        (fun e he => Gx_off N c x e he) hpc H.1, H.2⟩,
      fun H => ⟨reach_congr (T := fun e => e.1 ≠ c) hPT
        (fun e he => (Gx_off N c x e he).symm) hpc H.1, H.2⟩⟩
  cases hm : A.mark with
  | none =>
    simp only [smarkx, Option.map_none, reduceCtorEq, iff_false]
    intro H
    rw [hit_or_comm] at H
    obtain ⟨b, hb, -⟩ := hit_split H.1 (fun hy => H.2 (Or.inl hy))
    have := (mark_eq N A hA hl b).2 ((hGN b).2 hb)
    rw [hm] at this
    exact absurd this (by simp)
  | some d0 =>
    have hG0 : Hit (Gx N c x) (fun e => e.1 ∈ A.cross) (A.pass (A.len - 1)) (dn d0) :=
      (hGN _).1 ((mark_eq N A hA hl _).1 (by rw [hm]; rfl))
    by_cases hd : d0.1 = ⟨c, hc⟩
    · have hc0 : (dn d0).1 = c := congrArg Subtype.val hd
      rw [hit_or_comm, hit_comp hG0 hc0, map_eq_some]
      have hR' : ∀ e : (N.erase A.cross).Leg, (dn e).1 = c ↔ e.1 = ⟨c, hc⟩ := fun e =>
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      constructor
      · intro H
        obtain ⟨⟨n, hn, hk⟩, hy⟩ := H
        obtain ⟨z, hz, rfl⟩ := hit_proj (f := Gx N c x)
          (g := sWalkx (N.erase A.cross) ⟨c, hc⟩ x)
          (ι := dn) (Pa := fun e => e.1 ∈ A.cross) (R := fun e => e.1 = c)
          (P' := fun e => e.1 = ⟨c, hc⟩) (S := fun e => e.1 = ⟨c, hc⟩)
          (fun e he => swalk_hit N c x A hc e he) (fun _ h => h) hR' n d0 _ hd hn hk hy
        refine ⟨(⟨z.1, Finset.notMem_singleton.2 hz.2⟩, z.2),
          (smarkx_eq _ _ x d0 hd _).2 hz, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact hit_lift (f := Gx N c x) (g := sWalkx (N.erase A.cross) ⟨c, hc⟩ x)
          (ι := dn) (Pa := fun e => e.1 ∈ A.cross) (R := fun e => e.1 = c)
          (P' := fun e => e.1 = ⟨c, hc⟩) (S := fun e => e.1 = ⟨c, hc⟩)
          (fun e he => swalk_hit N c x A hc e he) (fun _ h => h) hR' d0 (y.1.1, y.2) hd
          ((smarkx_eq _ _ x d0 hd _).1 hy)
    · have hs : smarkx (N.erase A.cross) ⟨c, hc⟩ x (some d0) =
          some (⟨d0.1, Finset.notMem_singleton.2 hd⟩, d0.2) := by
        simp only [smarkx, dif_neg hd]
      rw [hs, Option.map_some, Option.some.injEq]
      have hoff : ¬ ((dn d0).1 = c ∨ (dn d0).1 ∈ A.cross) := fun hh =>
        hh.elim (fun he => hd (Subtype.ext he)) hG0.2
      have hH : Hit (Gx N c x) (fun e => e.1 = c ∨ e.1 ∈ A.cross) (A.pass (A.len - 1))
          (dn d0) := ⟨reach_mono (fun _ h => Or.inr h) hG0.1, hoff⟩
      exact ⟨fun H => hit_unique hH H, fun he => he ▸ hH⟩

theorem leg_trans {M M' M'' : LinkCode} (φ : Iso M M') (ψ : Iso M' M'') (d : M.C × ZMod 4) :
    (φ.trans ψ).leg d = ψ.leg (φ.leg d) :=
  Prod.ext rfl (add_assoc _ _ _).symm

theorem leg_symm' {M M' : LinkCode} (φ : Iso M M') (d : M.C × ZMod 4) :
    φ.symm.leg (φ.leg d) = d := by
  refine Prod.ext (φ.e.symm_apply_apply d.1) ?_
  change d.2 + φ.r d.1 + φ.r (φ.e.symm (φ.e d.1)) = d.2
  rw [φ.e.symm_apply_apply, add_assoc, φ.r_add_r, add_zero]

theorem leg_symm {M M' : LinkCode} (φ : Iso M M') (d : M'.C × ZMod 4) :
    φ.leg (φ.symm.leg d) = d := by
  refine Prod.ext (φ.e.apply_symm_apply d.1) ?_
  change d.2 + φ.r (φ.e.symm d.1) + φ.r (φ.e.symm d.1) = d.2
  rw [add_assoc, φ.r_add_r, add_zero]

/-- Splices along the same crossings with the same effective connection are isomorphic. -/
def spliceCongr {M : LinkCode} {S T : Finset M.C} {conn conn' : M.C × ZMod 4 → M.C × ZMod 4}
    (hS : ∀ c, c ∈ T ↔ c ∈ S) (hc : ∀ d, M.effConn T conn' d = M.effConn S conn d) :
    Iso (M.splice S conn) (M.splice T conn') :=
  Iso.ofLegEquiv (spliceLeg (Equiv.refl M.C) (Equiv.refl _) (fun _ => rfl) hS conn conn')
    (splice_α_conj (Equiv.refl M.C) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hS hc)
    (fun _ _ => rfl) (fun _ => Or.inl rfl)
    (by
      change M.free + _ = M.free + _
      rw [loopOrbits_conj (Equiv.refl M.C) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hS hc])

/-- Smoothing at `c` and erasing `S ∌ c` commute, keeping every crossing and leg number. -/
def seIso (M : LinkCode) (c : M.C) (x : Bool) (S : Finset M.C) (hcS : c ∉ S)
    (S' : Finset (M.smooth c x).C) (hS : ∀ y, y ∈ S' ↔ y.1 ∈ S) :
    Iso ((M.smooth c x).erase S') ((M.erase S).smooth ⟨c, hcS⟩ x) :=
  have hT1 : ∀ y, y ∈ M.joinSet {c} (fun d => (d.1, smoothConn x d.2)) S' ↔ y = c ∨ y ∈ S :=
    fun y => by
      refine (mem_joinSet_iff M {c} (fun d => (d.1, smoothConn x d.2)) S' y).trans ?_
      constructor
      · rintro (h | ⟨h, h'⟩)
        · exact Or.inl (Finset.mem_singleton.1 h)
        · exact Or.inr ((hS _).1 h')
      · rintro (h | h)
        · exact Or.inl (Finset.mem_singleton.2 h)
        · by_cases hy : y = c
          · exact Or.inl (Finset.mem_singleton.2 hy)
          · exact Or.inr ⟨by simpa using hy, (hS _).2 h⟩
  have hT2 : ∀ y, y ∈ M.joinSet S (fun d => (d.1, d.2 + 2)) {⟨c, hcS⟩} ↔ y ∈ S ∨ y = c :=
    fun y => mem_joinSet_singleton _ _ _ _ y
  (M.spliceSplice {c} (fun d => (d.1, smoothConn x d.2)) S' (fun d => (d.1, d.2 + 2))).trans
    ((spliceCongr (fun y => (hT2 y).trans (or_comm.trans (hT1 y).symm)) (fun d => by
      refine (effConn_join _ _ _ _ _ d).trans ((joinConn_local _ _ (fun i => i + 2)
        (M.connOK_erase S) _ (smoothConn x)
        ((M.erase S).connOK_smooth ⟨c, hcS⟩ _) d).trans (Eq.trans ?_
        ((joinConn_local _ _ (smoothConn x) (M.connOK_smooth c _) _
          (fun i => i + 2) ((M.smooth c x).connOK_erase S')
          d).symm.trans (effConn_join _ _ _ _ _ d).symm)))
      by_cases h1 : d.1 = c
      · have h2 : d.1 ∉ S := h1 ▸ hcS
        exact ((if_neg h2).trans (if_pos ((hT2 _).2 (Or.inr h1)))).trans
          (if_pos (Finset.mem_singleton.2 h1)).symm
      · have hc1 : d.1 ∉ ({c} : Finset M.C) := fun h => h1 (Finset.mem_singleton.1 h)
        by_cases h2 : d.1 ∈ S
        · exact (if_pos h2).trans ((if_neg hc1).trans (if_pos ((hT1 _).2 (Or.inr h2)))).symm
        · exact ((if_neg h2).trans (if_neg fun h => ((hT2 _).1 h).elim h2 h1)).trans
            ((if_neg hc1).trans (if_neg fun h => ((hT1 _).1 h).elim h1 h2)).symm)).trans
      (M.spliceSplice S (fun d => (d.1, d.2 + 2)) {⟨c, hcS⟩}
        (fun d => (d.1, smoothConn x d.2))).symm)

theorem seIso_leg (M : LinkCode) (c : M.C) (x : Bool) (S : Finset M.C) (hcS : c ∉ S)
    (S' : Finset (M.smooth c x).C) (hS : ∀ y, y ∈ S' ↔ y.1 ∈ S)
    (d : ((M.smooth c x).erase S').C × ZMod 4) :
    ((seIso M c x S hcS S' hS).leg d).1.1.1 = d.1.1.1 ∧ ((seIso M c x S hcS S' hS).leg d).2 = d.2 :=
  ⟨rfl, by show d.2 + (0 + (0 + 0)) = d.2; simp⟩

/-- Every leg is incoming for some orientation, once there is one. -/
theorem exists_inc (M : LinkCode) (o : M.Orientation) (s : M.C × ZMod 4) :
    ∃ o' : M.Orientation, o'.out s = false := by
  by_cases h : o.out s = false
  · exact ⟨o, h⟩
  · refine ⟨KParams.ArcRepl.revO o s, ?_⟩
    have hs : M.OnComp s s := Or.inl (Equiv.Perm.SameCycle.refl _ _)
    rw [KParams.ArcRepl.revO_out, decide_eq_true hs]
    simpa using h

/-- The data left by the smoothing `x` on one side: a carried arc whose erasure is the smoothing
of the old erasure, matching the marks; or a free circle at the smoothed crossing. -/
def SDatax (N : OCode) (A : N.Arc) (c : N.M.C) (hc : c ∉ A.cross) (x : Bool) : Prop :=
  (∃ (o₁ : (N.M.smooth c x).Orientation) (B : (⟨_, o₁⟩ : OCode).Arc), B.OK ∧
    (A.IsTop → B.IsTop) ∧ (A.IsBottom → B.IsBottom) ∧
    ∃ φ : Iso ((N.M.smooth c x).erase B.cross) ((N.erase A.cross).M.smooth ⟨c, hc⟩ x),
      B.mark.map φ.leg = smarkx (N.erase A.cross) ⟨c, hc⟩ x A.mark) ∨
  (smarkx (N.erase A.cross) ⟨c, hc⟩ x A.mark = none ∧
    Nonempty (Iso (N.M.smooth c x) ((N.erase A.cross).M.smooth ⟨c, hc⟩ x)))

theorem sdata (N : OCode) (A : N.Arc) (hA : A.OK) (c : N.M.C) (hc : c ∉ A.cross) (x : Bool)
    (hO : ∀ M : LinkCode, Nonempty M.Orientation) : SDatax N A c hc x := by
  by_cases h0 : A.len = 0 ∧ A.start.1 = c
  ·
    have hS : ∀ y, y ∉ A.cross := fun y hy => by
      obtain ⟨j, hj, -⟩ := (mem_cross N A y).1 hy; omega
    let ψ0 : Iso (N.M.smooth c x) ((N.erase A.cross).M.smooth ⟨c, hc⟩ x) :=
      (eraseNil N A.cross hS).toIso.smooth c x
    cases hsm : smarkx (N.erase A.cross) ⟨c, hc⟩ x A.mark with
    | none => exact Or.inr ⟨hsm, ⟨ψ0⟩⟩
    | some y =>
      left
      obtain ⟨o₁, hout⟩ := exists_inc _ (hO _).some (ψ0.symm.leg y)
      let B : (⟨_, o₁⟩ : OCode).Arc := ⟨ψ0.symm.leg y, 0⟩
      have hB0 : ∀ z, z ∉ B.cross := fun z hz => by
        obtain ⟨j, hj, -⟩ := (mem_cross _ B z).1 hz; exact absurd hj (Nat.not_lt_zero _)
      have hBok : B.OK := ⟨hout, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      refine ⟨o₁, B, hBok, fun _ => ⟨hBok, fun z hz => absurd hz (hB0 z)⟩,
        fun _ => ⟨hBok, fun z hz => absurd hz (hB0 z)⟩,
        (eraseNil _ B.cross hB0).toIso.symm.trans ψ0, ?_⟩
      have e1 : ((⟨B.start.1, hB0 _⟩, B.start.2) :
          ((N.M.smooth c x).erase B.cross).C × ZMod 4) =
          (eraseNil _ B.cross hB0).toIso.leg B.start := Prod.ext rfl (add_zero _).symm
      rw [mark_len_zero _ B rfl (hB0 _), hsm]
      refine congrArg some ((leg_trans _ _ _).trans ?_)
      exact (congrArg (fun z => ψ0.leg ((eraseNil _ B.cross hB0).toIso.symm.leg z)) e1).trans
        ((congrArg ψ0.leg (leg_symm' _ _)).trans (leg_symm _ _))
  · have h : A.start.1 ≠ c := by
      intro hs
      by_cases hl : A.len = 0
      · exact h0 ⟨hl, hs⟩
      · exact hc (hs ▸ (mem_cross N A _).2 ⟨0, by omega, rfl⟩)
    left
    obtain ⟨o₁, hout⟩ := exists_inc _ (hO _).some
      ((⟨A.start.1, by simpa using h⟩, A.start.2) : (N.M.smooth c x).C × ZMod 4)
    have hcr := tr_cross c x A hc h o₁
    refine ⟨o₁, tr c x A h o₁, tr_ok c x A hc h o₁ hA hout, tr_top c x A hc h o₁ hout,
      tr_bottom c x A hc h o₁ hout, seIso N.M c x A.cross hc _ hcr, ?_⟩
    have hinj : Function.Injective
        (fun d : ((N.erase A.cross).M.smooth ⟨c, hc⟩ x).C × ZMod 4 => (d.1.1.1, d.2)) := by
      rintro ⟨⟨⟨y, hy⟩, hy'⟩, i⟩ ⟨⟨⟨z, hz⟩, hz'⟩, j⟩ hyz
      simp only [Prod.mk.injEq] at hyz
      obtain ⟨rfl, rfl⟩ := hyz
      rfl
    apply Option.map_injective hinj
    refine Eq.trans ?_ (mark_smooth N A hA c hc h x o₁ hout)
    refine (Option.map_map _ _ _).trans ?_
    exact congrArg (fun f => Option.map f _) (funext fun d =>
      Prod.ext (seIso_leg N.M c x A.cross hc _ hcr d).1 (seIso_leg N.M c x A.cross hc _ hcr d).2)

theorem smooth_leg {M M' : LinkCode} (φ : Iso M M') (g : M.C) (x : Bool)
    (d : (M.smooth g x).C × ZMod 4) :
    ((φ.smooth g x).leg d).1.1 = φ.e d.1.1 ∧ ((φ.smooth g x).leg d).2 = d.2 + φ.r d.1.1 :=
  ⟨rfl, by simp [Iso.smooth, Iso.splice, Iso.ofSplice, Iso.ofLegEquiv, spliceLeg, Iso.legEquiv,
    Iso.leg]⟩

theorem sWalkx_pow (E E' : OCode) (φ : Iso E.M E'.M) (g : E.M.C) (x : Bool) (n : ℕ)
    (d : E.Leg) : (sWalkx E' (φ.e g) x ^ n) (φ.leg d) = φ.leg ((sWalkx E g x ^ n) d) := by
  have hS : ∀ c', φ.e c' ∈ ({φ.e g} : Finset E'.M.C) ↔ c' ∈ ({g} : Finset E.M.C) := by simp
  have hc : ∀ d : E.Leg, d.1 ∈ ({g} : Finset E.M.C) →
      (fun d : E'.Leg => (d.1, smoothConn x d.2)) (φ.leg d) =
        φ.leg ((fun d : E.Leg => (d.1, smoothConn x d.2)) d) := fun d _ => by
    have key : ∀ b (i r : ZMod 4), (r = 0 ∨ r = 2) →
        smoothConn b (i + r) = smoothConn b i + r := by decide
    simp only [Iso.leg, key x d.2 _ (φ.r_even d.1)]
  exact walk_pow_conj φ.legEquiv φ.α_leg (φ.effConn_leg hS hc) n d

theorem smarkx_iso (E E' : OCode) (φ : Iso E.M E'.M) (g : E.M.C) (x : Bool)
    (m : Option E.Leg) :
    (smarkx E g x m).map (φ.smooth g x).leg = smarkx E' (φ.e g) x (m.map φ.leg) := by
  have hfst : ∀ d : E.Leg, (φ.leg d).1 = φ.e g ↔ d.1 = g := fun d => φ.e.apply_eq_iff_eq
  cases m with
  | none => rfl
  | some m =>
    simp only [Option.map_some, smarkx]
    by_cases hm : m.1 = g
    · have hm' : (φ.leg m).1 = φ.e g := (hfst m).2 hm
      rw [dif_pos hm, dif_pos hm']
      have key : ∀ n, ((sWalkx E' (φ.e g) x ^ (n + 1)) (φ.leg m)).1 ≠ φ.e g ↔
          ((sWalkx E g x ^ (n + 1)) m).1 ≠ g := fun n => by
        rw [sWalkx_pow E E' φ g x]; exact not_congr (hfst _)
      by_cases hx : ∃ n, ((sWalkx E g x ^ (n + 1)) m).1 ≠ g
      · have hx' : ∃ n, ((sWalkx E' (φ.e g) x ^ (n + 1)) (φ.leg m)).1 ≠ φ.e g :=
          hx.imp fun n hn => (key n).2 hn
        rw [dif_pos hx, dif_pos hx']
        have hf : Nat.find hx' = Nat.find hx := Nat.find_congr' (fun {n} => key n)
        simp only [Option.map_some, Option.some.injEq]
        have hl := smooth_leg φ g x
          (⟨((sWalkx E g x ^ (Nat.find hx + 1)) m).1, by simpa using Nat.find_spec hx⟩,
            ((sWalkx E g x ^ (Nat.find hx + 1)) m).2)
        refine Prod.ext (Subtype.ext ?_) ?_
        · refine hl.1.trans ?_
          dsimp only
          rw [hf, sWalkx_pow E E' φ g x]; rfl
        · refine hl.2.trans ?_
          dsimp only
          rw [hf, sWalkx_pow E E' φ g x]; rfl
      · have hx' : ¬ ∃ n, ((sWalkx E' (φ.e g) x ^ (n + 1)) (φ.leg m)).1 ≠ φ.e g :=
          fun ⟨n, hn⟩ => hx ⟨n, (key n).1 hn⟩
        rw [dif_neg hx, dif_neg hx']
        rfl
    · have hm' : ¬ (φ.leg m).1 = φ.e g := mt (hfst m).1 hm
      rw [dif_neg hm, dif_neg hm']
      have hl := smooth_leg φ g x (⟨m.1, by simpa using hm⟩, m.2)
      simp only [Option.map_some, Option.some.injEq]
      exact Prod.ext (Subtype.ext hl.1) hl.2

theorem map_map3 {α β γ δ : Type*} (x : Option α) (f : α → β) (g : β → γ) (k : γ → δ) :
    ((x.map f).map g).map k = x.map fun d => k (g (f d)) := by
  cases x <;> rfl

theorem map_leg_none {M M' : LinkCode} (φ : Iso M M') (m : Option (M.C × ZMod 4))
    (h : m.map φ.leg = none) : m = none := by
  cases m
  · rfl
  · simp at h

/-- Either smoothing at corresponding crossings off the arcs of arc replacement data carries
related arcs; or one side carries an arc with no mark whose erasure is the other smoothing; or
the smoothings are isomorphic. -/
theorem commonx (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.OK) (hA' : A'.OK)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) (x : Bool) (hO : ∀ M : LinkCode, Nonempty M.Orientation) :
    (∃ (o₁ : (N.M.smooth c x).Orientation)
      (o₁' : (N'.M.smooth (i.e ⟨c, hc⟩).1 x).Orientation)
      (B : (⟨_, o₁⟩ : OCode).Arc) (B' : (⟨_, o₁'⟩ : OCode).Arc),
      (A.IsTop → B.IsTop) ∧ (A.IsBottom → B.IsBottom) ∧
      (A'.IsTop → B'.IsTop) ∧ (A'.IsBottom → B'.IsBottom) ∧
      OCode.UArcRel ⟨_, o₁⟩ ⟨_, o₁'⟩ B B') ∨
    (∃ (o₁' : (N'.M.smooth (i.e ⟨c, hc⟩).1 x).Orientation) (B' : (⟨_, o₁'⟩ : OCode).Arc),
      B'.OK ∧ B'.mark = none ∧ (A'.IsTop → B'.IsTop) ∧ (A'.IsBottom → B'.IsBottom) ∧
      Nonempty (Iso ((N'.M.smooth (i.e ⟨c, hc⟩).1 x).erase B'.cross) (N.M.smooth c x))) ∨
    (∃ (o₁ : (N.M.smooth c x).Orientation) (B : (⟨_, o₁⟩ : OCode).Arc),
      B.OK ∧ B.mark = none ∧ (A.IsTop → B.IsTop) ∧ (A.IsBottom → B.IsBottom) ∧
      Nonempty (Iso ((N.M.smooth c x).erase B.cross) (N'.M.smooth (i.e ⟨c, hc⟩).1 x))) ∨
    Nonempty (Iso (N.M.smooth c x) (N'.M.smooth (i.e ⟨c, hc⟩).1 x)) := by
  set ψ := i.toIso.smooth ⟨c, hc⟩ x
  have hs : (smarkx (N.erase A.cross) ⟨c, hc⟩ x A.mark).map ψ.leg =
      smarkx (N'.erase A'.cross) ⟨(i.e ⟨c, hc⟩).1, (i.e ⟨c, hc⟩).2⟩ x A'.mark :=
    (smarkx_iso _ _ i.toIso _ x A.mark).trans (congrArg _ hi)
  rcases sdata N A hA c hc x hO with ⟨o₁, B, hB, hBt, hBb, φ, hφ⟩ | ⟨hn, ⟨φ⟩⟩ <;>
    rcases sdata N' A' hA' (i.e ⟨c, hc⟩).1 (i.e ⟨c, hc⟩).2 x hO with
      ⟨o₁', B', hB', hBt', hBb', φ', hφ'⟩ | ⟨hn', ⟨φ'⟩⟩
  · refine Or.inl ⟨o₁, o₁', B, B', hBt, hBb, hBt', hBb', φ.trans (ψ.trans φ'.symm), ?_⟩
    have h1 : B.mark.map (φ.trans (ψ.trans φ'.symm)).leg =
        ((B.mark.map φ.leg).map ψ.leg).map φ'.symm.leg :=
      (congrArg (fun f => Option.map f B.mark) (funext fun d =>
        (leg_trans φ _ d).trans (leg_trans ψ _ _))).trans (map_map3 _ _ _ _).symm
    have h2 : ((B.mark.map φ.leg).map ψ.leg).map φ'.symm.leg =
        (B'.mark.map φ'.leg).map φ'.symm.leg :=
      (congrArg (fun t => (t.map ψ.leg).map φ'.symm.leg) hφ).trans
        (congrArg (fun t => t.map φ'.symm.leg) (hs.trans hφ'.symm))
    refine h1.trans (h2.trans ?_)
    exact (Option.map_map _ _ _).trans
          ((congrArg (fun f => Option.map f B'.mark) (funext fun d => leg_symm' φ' d)).trans
            Option.map_id')
  · refine Or.inr (Or.inr (Or.inl ⟨o₁, B, hB, ?_, hBt, hBb, ⟨φ.trans (ψ.trans φ'.symm)⟩⟩))
    exact map_leg_none φ _ (hφ.trans (map_leg_none ψ _ (hs.trans hn')))
  · refine Or.inr (Or.inl ⟨o₁', B', hB', ?_, hBt', hBb', ⟨φ'.trans (ψ.symm.trans φ.symm)⟩⟩)
    exact map_leg_none φ' _ (hφ'.trans (hs.symm.trans ((congrArg (Option.map ψ.leg) hn).trans
      rfl)))
  · exact Or.inr (Or.inr (Or.inr ⟨φ.trans (ψ.trans φ'.symm)⟩))

end ArcCarry

end Khovanov.Code

namespace Khovanov.Code
open LinkCode OCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace ArcRepl

/-- Smoothings after top arc replacement: a top pair, a closed top component on one side, or
isomorphic codes. -/
def TopData (S S' : OCode) : Prop :=
  (∃ (B : S.Arc) (B' : S'.Arc), B.IsTop ∧ B'.IsTop ∧ S.UArcRel S' B B') ∨
  (∃ U : S'.Arc, U.IsTop ∧ U.Closed ∧ Nonempty (Iso (S'.M.erase U.cross) S.M)) ∨
  (∃ U : S.Arc, U.IsTop ∧ U.Closed ∧ Nonempty (Iso (S.M.erase U.cross) S'.M)) ∨
  Nonempty (Iso S.M S'.M)

/-- Smoothings after bottom arc replacement: a bottom pair, a closed bottom component on one
side, or isomorphic codes. -/
def BotData (S S' : OCode) : Prop :=
  (∃ (B : S.Arc) (B' : S'.Arc), B.IsBottom ∧ B'.IsBottom ∧ S.UArcRel S' B B') ∨
  (∃ U : S'.Arc, U.IsBottom ∧ U.Closed ∧ Nonempty (Iso (S'.M.erase U.cross) S.M)) ∨
  (∃ U : S.Arc, U.IsBottom ∧ U.Closed ∧ Nonempty (Iso (S.M.erase U.cross) S'.M)) ∨
  Nonempty (Iso S.M S'.M)

/-- The half of the component of a self-crossing `c` that the oriented smoothing cuts off with
the under pass: legs whose strand meets the cycle of `sig` through the under pass. -/
def Fh (N : OCode) (c : N.M.C) (e : N.Leg) : Prop :=
  (Params.O4.sig N c).SameCycle (N.underIn c) e ∨
    (Params.O4.sig N c).SameCycle (N.underIn c) (e.1, e.2 + 2)

open Classical in
/-- The orientation of `N` reversed on that half, on the legs of a smoothing at `c`. -/
noncomputable def outH (N : OCode) (c : N.M.C) (x : Bool)
    (d : (N.M.smooth c x).C × ZMod 4) : Bool :=
  xor (N.o.out (d.1.1, d.2)) (decide (Fh N c (d.1.1, d.2)))

theorem Fh_opp (N : OCode) (c : N.M.C) (e : N.Leg) : Fh N c (e.1, e.2 + 2) ↔ Fh N c e := by
  unfold Fh
  rw [add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero, or_comm]

open Classical in
theorem outH_opp (N : OCode) (c : N.M.C) (x : Bool) (y : (N.M.smooth c x).C) (i : ZMod 4) :
    outH N c x (y, i + 2) = !outH N c x (y, i) := by
  have h : Fh N c (y.1, i + 2) ↔ Fh N c (y.1, i) := Fh_opp N c (y.1, i)
  show xor (N.o.out (y.1, i + 2)) (decide (Fh N c (y.1, i + 2))) =
    !xor (N.o.out (y.1, i)) (decide (Fh N c (y.1, i)))
  have h' : decide (Fh N c (y.1, i + 2)) = decide (Fh N c (y.1, i)) := decide_eq_decide.2 h
  rw [N.o.opp, h']
  cases N.o.out (y.1, i) <;> simp

/-- Legs on the cycle of `sig` through the under pass are incoming. -/
theorem inc_of_sc (N : OCode) (c : N.M.C) (e : N.Leg)
    (h : (Params.O4.sig N c).SameCycle (N.underIn c) e) : N.Inc e := by
  obtain ⟨k, rfl⟩ := (Params.O4.sc_iff_nat _ _ _).1 h
  exact Params.O4.inc_sig_pow N c _ (Params.O4.underIn_inc N c) k

theorem Fh_inc (N : OCode) (c : N.M.C) (e : N.Leg) (he : N.Inc e) :
    Fh N c e ↔ (Params.O4.sig N c).SameCycle (N.underIn c) e := by
  refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
  have h1 := inc_of_sc N c _ h'
  unfold OCode.Inc at he h1
  rw [N.o.opp, he] at h1
  exact absurd h1 (by decide)

theorem Fh_u (N : OCode) (c : N.M.C) : Fh N c (N.underIn c) :=
  Or.inl (Equiv.Perm.SameCycle.refl _ _)

theorem Fh_v (N : OCode) (c : N.M.C) (hs : N.Self c) : ¬ Fh N c (N.overIn c) := fun h =>
  Params.O4.not_sameCycle_uv hs ((Fh_inc N c _ (Params.O4.overIn_inc N c)).1 h)

theorem inc_opp (N : OCode) (e : N.Leg) (h : N.o.out e = true) : N.Inc (e.1, e.2 + 2) := by
  unfold OCode.Inc; rw [N.o.opp, h]; rfl

theorem inc_α (N : OCode) (e : N.Leg) (h : N.o.out e = true) : N.Inc (N.M.α e) := by
  unfold OCode.Inc; rw [N.o.edge, h]; rfl

theorem next_opp (N : OCode) (e : N.Leg) : N.next (e.1, e.2 + 2) = N.M.α e := by
  show N.M.α (e.1, e.2 + 2 + 2) = N.M.α e
  rw [add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]

/-- Across an edge whose outgoing end is off `c`, the half does not change. -/
theorem Fh_α_off (N : OCode) (c : N.M.C) (e : N.Leg) (he : e.1 ≠ c) (ho : N.o.out e = true) :
    Fh N c (N.M.α e) ↔ Fh N c e := by
  have h2 := inc_opp N e ho
  have hsig : Params.O4.sig N c (e.1, e.2 + 2) = N.M.α e :=
    (Params.O4.sig_ne N c (e.1, e.2 + 2) he).trans (next_opp N e)
  rw [Fh_inc N c _ (inc_α N e ho), ← Fh_opp N c e, Fh_inc N c _ h2, ← hsig,
    Equiv.Perm.sameCycle_apply_right]

/-- Across an edge whose outgoing end is at `c`, the half changes. -/
theorem Fh_α_at (N : OCode) (c : N.M.C) (hs : N.Self c) (e : N.Leg) (he : e.1 = c)
    (ho : N.o.out e = true) : Fh N c (N.M.α e) ↔ ¬ Fh N c e := by
  have hw := inc_opp N e ho
  have hτ : Params.O4.sig N c (Params.O4.tau N c (e.1, e.2 + 2)) = N.M.α e := by
    show N.next (Params.O4.tau N c (Params.O4.tau N c (e.1, e.2 + 2))) = _
    rw [Params.O4.tau_apply, Params.O4.tau_apply, Params.O4.tauF_inv N c, next_opp]
  rw [Fh_inc N c _ (inc_α N e ho), ← hτ, Equiv.Perm.sameCycle_apply_right, ← Fh_opp N c e]
  rcases Params.O4.inc_cases N _ hw with h | h
  · have h' : (e.1, e.2 + 2) = N.underIn c := h.trans (by rw [he])
    rw [h', (Params.O4.tau_local N c).1]
    exact ⟨fun h'' => absurd h'' (Params.O4.not_sameCycle_uv hs), fun h'' => absurd (Fh_u N c) h''⟩
  · have h' : (e.1, e.2 + 2) = N.overIn c := h.trans (by rw [he])
    rw [h', (Params.O4.tau_local N c).2.1]
    exact ⟨fun _ => Fh_v N c hs, fun _ => Equiv.Perm.SameCycle.refl _ _⟩

open Classical in
/-- Across any edge, the half changes exactly when the outgoing end is at `c`. -/
theorem Fh_edge (N : OCode) (c : N.M.C) (hs : N.Self c) (e : N.Leg) :
    decide (Fh N c (N.M.α e)) = xor (decide (Fh N c e))
      (decide (if N.o.out e then e.1 = c else (N.M.α e).1 = c)) := by
  cases ho : N.o.out e
  · have ho' : N.o.out (N.M.α e) = true := by rw [N.o.edge, ho]; rfl
    have hαα : N.M.α (N.M.α e) = e := N.M.α_α e
    simp only [Bool.false_eq_true, if_false]
    by_cases hc : (N.M.α e).1 = c
    · have := Fh_α_at N c hs _ hc ho'
      rw [hαα] at this
      rw [decide_eq_true hc]
      by_cases h1 : Fh N c e
      · rw [decide_eq_true h1, decide_eq_false (fun h2 => (this.1 h1) h2)]; rfl
      · rw [decide_eq_false h1, decide_eq_true (by_contra fun h2 => h1 (this.2 h2))]; rfl
    · have := Fh_α_off N c _ hc ho'
      rw [hαα] at this
      rw [decide_eq_false hc, Bool.xor_false]
      exact decide_eq_decide.2 this.symm
  · simp only [if_true]
    by_cases hc : e.1 = c
    · have := Fh_α_at N c hs e hc ho
      rw [decide_eq_true hc]
      by_cases h1 : Fh N c e
      · rw [decide_eq_true h1, decide_eq_false (fun h2 => (this.1 h2) h1)]; rfl
      · rw [decide_eq_false h1, decide_eq_true (this.2 h1)]; rfl
    · have := Fh_α_off N c e hc ho
      rw [decide_eq_false hc, Bool.xor_false]
      exact decide_eq_decide.2 this

/-- The non-oriented smoothing joins legs of the same direction. -/
theorem conn_out (M : LinkCode) (o : M.Orientation) (c : M.C) (i : ZMod 4) :
    o.out (c, smoothConn (!decide (M.sign o c = -1)) i) = o.out (c, i) := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.opp c 0
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.opp c 1
  set u := o.out (c, 0) with hu
  set v := o.out (c, 1) with hv
  have hF : ∀ j, o.out (c, j) = crossF u v j := by
    intro j; fin_cases j
    · exact hu.symm
    · exact hv.symm
    · exact h2
    · exact h3
  simp only [LinkCode.sign, hF]
  have key : ∀ (u v : Bool) (i : ZMod 4), crossF u v (smoothConn (!decide
      ((if crossF u v (if crossF u v 0 = true then 3 else 1) = true then 1 else -1 : ℤˣ) = -1))
      i) = crossF u v i := by decide
  exact key u v i

/-- Two different incoming legs at `c` lie on different halves. -/
theorem Fh_pair (N : OCode) (c : N.M.C) (hs : N.Self c) (a b : N.Leg) (ha : N.Inc a)
    (hb : N.Inc b) (ha1 : a.1 = c) (hb1 : b.1 = c) (hab : a ≠ b) : Fh N c a ↔ ¬ Fh N c b := by
  have hu := Fh_u N c
  have hv := Fh_v N c hs
  rcases Params.O4.inc_cases N a ha with h1 | h1 <;>
    rcases Params.O4.inc_cases N b hb with h2 | h2 <;> rw [ha1] at h1 <;> rw [hb1] at h2 <;>
      subst h1 h2
  · exact absurd rfl hab
  · exact ⟨fun _ => hv, fun _ => hu⟩
  · exact ⟨fun h => absurd h hv, fun h => absurd hu h⟩
  · exact absurd rfl hab

open Classical in
/-- The non-oriented smoothing joins legs at `c` on different halves. -/
theorem Fh_conn (N : OCode) (c : N.M.C) (hs : N.Self c) (q : N.Leg) (hq : q.1 = c) :
    decide (Fh N c (q.1, smoothConn (!decide (N.M.sign N.o c = -1)) q.2)) =
      !decide (Fh N c q) := by
  set q' : N.Leg := (q.1, smoothConn (!decide (N.M.sign N.o c = -1)) q.2)
  have hne : q' ≠ q := fun h => by
    have key : ∀ b i, smoothConn b i ≠ i := by decide
    exact key _ _ (congrArg Prod.snd h)
  have hout : N.o.out q' = N.o.out q := by
    obtain ⟨qc, qi⟩ := q
    simp only at hq
    subst hq
    exact conn_out N.M N.o qc qi
  have key : Fh N c q' ↔ ¬ Fh N c q := by
    cases ho : N.o.out q
    · exact Fh_pair N c hs q' q (by unfold OCode.Inc; rw [hout, ho]) ho hq hq hne
    · have h1 := inc_opp N q ho
      have h2 := inc_opp N q' (hout.trans ho)
      rw [← Fh_opp N c q, ← Fh_opp N c q']
      refine Fh_pair N c hs _ _ h2 h1 hq hq fun h => hne ?_
      have h1 := congrArg (fun p : N.Leg => p.1) h
      have h2 := congrArg (fun p : N.Leg => p.2) h
      exact Prod.ext h1 (add_right_cancel h2)
  by_cases h : Fh N c q
  · rw [decide_eq_true h, decide_eq_false (fun h' => key.1 h' h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (key.2 h)]; rfl

/-- The reversed half gives an orientation of the non-oriented smoothing at a self-crossing:
the edges of the smoothing join legs of opposite directions. -/
theorem half_edge (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) (d : (N.M.smooth c x).C × ZMod 4) :
    outH N c x ((N.M.smooth c x).α d) = !outH N c x d := by
  classical
  set conn : N.Leg → N.Leg := fun e => (e.1, smoothConn x e.2) with hconn
  obtain ⟨n, hn, hk⟩ := (N.M.spliceα_eq_iff {c} conn d ((N.M.smooth c x).α d)).1 rfl
  set W := N.M.walk {c} conn with hWdef
  set p0 : N.Leg := (d.1.1, d.2) with hp0def
  have hp0 : p0.1 ≠ c := by simpa using d.1.2
  have hW : ∀ e : N.Leg, W e = N.M.α (if e.1 = c then conn e else e) := by
    intro e
    rw [hWdef, LinkCode.walk_apply]
    by_cases h : e.1 = c
    · rw [if_pos h, LinkCode.effConn_of_mem _ _ _ (LinkCode.connOK_smooth _ _ _) _
        (Finset.mem_singleton.2 h)]
    · rw [if_neg h, LinkCode.effConn_of_not_mem _ _ _ _ (by simpa using h)]
  have step : ∀ k, (W ^ (k + 1)) p0 = W ((W ^ k) p0) := fun k => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hcout : ∀ e : N.Leg, e.1 = c → N.o.out (conn e) = N.o.out e := by
    rintro ⟨ec, ei⟩ he
    simp only at he
    subst he
    show N.o.out (ec, smoothConn x ei) = _
    rw [hx]
    exact conn_out N.M N.o ec ei
  have hcF : ∀ e : N.Leg, e.1 = c → decide (Fh N c (conn e)) = !decide (Fh N c e) :=
    fun e he => by
      show decide (Fh N c (e.1, smoothConn x e.2)) = _
      rw [hx]
      exact Fh_conn N c hs e he
  have hfin : ((W ^ (n + 1)) p0).1 ≠ c := by
    rw [hn]; simpa using ((N.M.smooth c x).α d).1.2
  have inv : ∀ k, 1 ≤ k → k ≤ n → ((W ^ k) p0).1 = c ∧
      decide (Fh N c ((W ^ k) p0)) = xor (decide (Fh N c p0)) (!N.o.out p0) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      have hat : ((W ^ (k + 1)) p0).1 = c := Finset.mem_singleton.1 (hk k (by omega))
      refine ⟨hat, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [zero_add, pow_one, hW, if_neg hp0] at hat ⊢
        rw [Fh_edge N c hs p0]
        cases ho : N.o.out p0
        · simp [hat]
        · simp [hp0]
      · obtain ⟨hprev, hB⟩ := ih (by omega) (by omega)
        rw [step, hW, if_pos hprev] at hat ⊢
        have hq1 : (conn ((W ^ k) p0)).1 = c := hprev
        rw [Fh_edge N c hs _, hcF _ hprev, hB]
        have hd : decide (if N.o.out (conn ((W ^ k) p0)) = true then (conn ((W ^ k) p0)).1 = c
            else (N.M.α (conn ((W ^ k) p0))).1 = c) = true := by
          split_ifs <;> simp [hq1, hat]
        rw [hd]
        simp
  show xor (N.o.out (((N.M.smooth c x).α d).1.1, ((N.M.smooth c x).α d).2))
      (decide (Fh N c (((N.M.smooth c x).α d).1.1, ((N.M.smooth c x).α d).2))) =
    !xor (N.o.out p0) (decide (Fh N c p0))
  rw [← hn]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [zero_add, pow_one, hW, if_neg hp0] at hfin ⊢
    rw [Fh_edge N c hs p0, N.o.edge]
    cases ho : N.o.out p0
    · simp [hfin]
    · simp [hp0]
  · obtain ⟨hprev, hB⟩ := inv n hpos le_rfl
    rw [step, hW, if_pos hprev] at hfin ⊢
    have hq1 : (conn ((W ^ n) p0)).1 = c := hprev
    rw [Fh_edge N c hs _, hcF _ hprev, N.o.edge, hcout _ hprev]
    have hd : decide (if N.o.out ((W ^ n) p0) = true then (conn ((W ^ n) p0)).1 = c
        else (N.M.α (conn ((W ^ n) p0))).1 = c) = N.o.out ((W ^ n) p0) := by
      cases N.o.out ((W ^ n) p0) <;> simp [hq1, hfin]
    rw [hd, hB]
    generalize N.o.out ((W ^ n) p0) = a
    generalize N.o.out p0 = a0
    generalize decide (Fh N c p0) = f0
    cases a <;> cases a0 <;> cases f0 <;> rfl

/-- The orientation of the non-oriented smoothing at a self-crossing reversed on one half. -/
noncomputable def halfO (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) : (N.M.smooth c x).Orientation where
  out := outH N c x
  opp := outH_opp N c x
  edge := half_edge N c hs x hx

open Classical in
/-- An incoming leg, or its opposite leg on the reversed half. -/
noncomputable def star (N : OCode) (c : N.M.C) (a : N.Leg) : N.Leg :=
  if Fh N c a then (a.1, a.2 + 2) else a

/-- The strand successor of the non-oriented smoothing, before skipping the legs at `c`, joins
the starred incoming legs exactly as the strand successor of `N` joins the legs. -/
theorem gx_star (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) (a b : N.Leg) (ha : N.Inc a) (hb : N.Inc b)
    (hac : a.1 ≠ c) (hbc : b.1 ≠ c) :
    (ArcCarry.Gx N c x).SameCycle (star N c a) (star N c b) ↔ N.next.SameCycle a b := by
  classical
  set G := ArcCarry.Gx N c x with hG
  have hv : N.Inc (N.overIn c) := Params.O4.overIn_inc N c
  have hu : N.Inc (N.underIn c) := Params.O4.underIn_inc N c
  have hrr := Params.O4.rr_lt hs
  have hr0 := Params.O4.rr_pos hs
  have hwr := Params.O4.w_rr hs
  have onK : ∀ e : N.Leg, N.Inc e → Fh N c e → N.next.SameCycle (N.overIn c) e := fun e he hf =>
    hs.symm.trans ((Params.O4.sameCycle_sig_iff hs hu).1 ((Fh_inc N c e he).1 hf)).1
  have offK : ∀ e : N.Leg, N.Inc e → ¬ N.next.SameCycle (N.overIn c) e → ∀ k,
      (G ^ k) e = (N.next ^ k) e := by
    intro e he hK k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact ArcCarry.Gx_off N c x _ (Params.O4.off_cycle hs he hK k).1
  have fwd : ∀ m i, Params.O4.rr N c < i → i + m ≤ Params.O4.per N c →
      (G ^ m) (Params.O4.w N c i) = Params.O4.w N c (i + m) := by
    intro m
    induction m with
    | zero => intro i _ _; rfl
    | succ m ih =>
      intro i hi him
      rw [pow_succ', Equiv.Perm.mul_apply, ih i hi (by omega), ArcCarry.Gx_off N c x _
        (Params.O4.w_ne_x hs (by omega) (by omega) (by omega)), Params.O4.w_succ]
      rfl
  have bwd1 : ∀ j, j + 1 < Params.O4.rr N c →
      G ((Params.O4.w N c (j + 1)).1, (Params.O4.w N c (j + 1)).2 + 2) =
        ((Params.O4.w N c j).1, (Params.O4.w N c j).2 + 2) := by
    intro j hj
    have hne := Params.O4.w_ne_x hs (i := j + 1) (by omega) (by omega) (by omega)
    rw [ArcCarry.Gx_off N c x ((Params.O4.w N c (j + 1)).1, (Params.O4.w N c (j + 1)).2 + 2) hne,
      next_opp, ← Params.O4.w_succ]
    exact N.M.α_α _
  have bwd : ∀ m i, 1 ≤ i → i + m < Params.O4.rr N c → (G ^ m)
      ((Params.O4.w N c (i + m)).1, (Params.O4.w N c (i + m)).2 + 2) =
        ((Params.O4.w N c i).1, (Params.O4.w N c i).2 + 2) := by
    intro m
    induction m with
    | zero => intro i _ _; rfl
    | succ m ih =>
      intro i hi him
      rw [pow_succ, Equiv.Perm.mul_apply, show i + (m + 1) = (i + m) + 1 by omega,
        bwd1 (i + m) (by omega), ih i hi (by omega)]
  have hvc : (N.overIn c).1 = c := Params.O4.overIn_fst N c
  have huc : (N.underIn c).1 = c := Params.O4.underIn_fst N c
  have hc2 : G ((N.overIn c).1, (N.overIn c).2 + 2) = Params.O4.w N c (Params.O4.rr N c + 1) := by
    set q : N.Leg := ((N.overIn c).1, (N.overIn c).2 + 2) with hq
    have hq1 : q.1 = c := hvc
    have hqo : N.o.out q = true := by
      rw [hq, N.o.opp]; unfold OCode.Inc at hv; rw [hv]; rfl
    set q' : N.Leg := (q.1, smoothConn x q.2) with hq'
    have hq'o : N.o.out q' = true := by
      have : N.o.out q' = N.o.out q := by
        obtain ⟨qc, qi⟩ := q
        simp only at hq1
        subst hq1
        rw [hq', hx]
        exact conn_out N.M N.o qc qi
      rw [this, hqo]
    have hne : q' ≠ q := fun h => by
      have key : ∀ b i, smoothConn b i ≠ i := by decide
      exact key _ _ (congrArg Prod.snd h)
    have hi := inc_opp N q' hq'o
    have hq'u : (q'.1, q'.2 + 2) = N.underIn c := by
      rcases Params.O4.inc_cases N _ hi with h | h
      · exact h.trans (by rw [show (q'.1, q'.2 + 2).1 = c from hq1])
      · exfalso
        apply hne
        have h' : (q'.1, q'.2 + 2) = N.overIn c :=
          h.trans (by rw [show (q'.1, q'.2 + 2).1 = c from hq1])
        refine Prod.ext (h'.symm ▸ rfl : q'.1 = (N.overIn c).1).symm.symm ?_
        have h2 := congrArg Prod.snd h'
        simp only at h2
        rw [hq]
        show q'.2 = (N.overIn c).2 + 2
        rw [← h2, add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]
    have key : ((N.underIn c).1, (N.underIn c).2 + 2) = q' := by
      rw [← hq'u]
      refine Prod.ext rfl ?_
      show q'.2 + 2 + 2 = q'.2
      rw [add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]
    rw [ArcCarry.Gx_on N c x q hq1, ← Params.O4.w_succ, hwr]
    show N.M.α q' = N.M.α ((N.underIn c).1, (N.underIn c).2 + 2)
    rw [key]
  have scn : ∀ (p q : N.Leg) (k : ℕ), (G ^ k) p = q → G.SameCycle p q := fun p q k h =>
    ⟨(k : ℤ), by rw [zpow_natCast]; exact h⟩
  have hK : ∀ e : N.Leg, N.Inc e → e.1 ≠ c → N.next.SameCycle (N.overIn c) e →
      G.SameCycle (star N c e) (N.overIn c) := by
    intro e he hec heK
    obtain ⟨i, hi, rfl⟩ := Params.O4.w_of_sameCycle N c heK
    have hi0 : i ≠ 0 := fun h => hec (by rw [h]; exact hvc)
    have hir : i ≠ Params.O4.rr N c := fun h => hec (by rw [h, hwr]; exact huc)
    have hend : G.SameCycle (Params.O4.w N c (Params.O4.rr N c + 1)) (N.overIn c) := by
      refine scn _ _ (Params.O4.per N c - (Params.O4.rr N c + 1)) ?_
      rw [fwd _ _ (by omega) (by omega), show Params.O4.rr N c + 1 +
        (Params.O4.per N c - (Params.O4.rr N c + 1)) = Params.O4.per N c by omega,
        Params.O4.w_per]
    rcases Nat.lt_or_gt_of_ne hir with hlt | hgt
    · have hF : Fh N c (Params.O4.w N c i) := (Fh_inc N c _ (Params.O4.w_inc N c i)).2
        ⟨(i : ℤ), by rw [zpow_natCast]; exact Params.O4.sig_pow_u hs i (by omega) hlt.le⟩
      rw [star, if_pos hF]
      have h1 : G.SameCycle ((Params.O4.w N c i).1, (Params.O4.w N c i).2 + 2)
          ((Params.O4.w N c 1).1, (Params.O4.w N c 1).2 + 2) := by
        refine scn _ _ (i - 1) ?_
        have := bwd (i - 1) 1 le_rfl (by omega)
        rwa [show 1 + (i - 1) = i by omega] at this
      have h2 : G ((Params.O4.w N c 1).1, (Params.O4.w N c 1).2 + 2) =
          ((N.overIn c).1, (N.overIn c).2 + 2) := bwd1 0 (by omega)
      have h3 : G.SameCycle ((Params.O4.w N c 1).1, (Params.O4.w N c 1).2 + 2)
          ((N.overIn c).1, (N.overIn c).2 + 2) := scn _ _ 1 (by rw [pow_one]; exact h2)
      have h4 : G.SameCycle ((N.overIn c).1, (N.overIn c).2 + 2)
          (Params.O4.w N c (Params.O4.rr N c + 1)) := scn _ _ 1 (by rw [pow_one]; exact hc2)
      exact h1.trans ((h3.trans h4).trans hend)
    · have hF : ¬ Fh N c (Params.O4.w N c i) := fun hF => by
        have h1 := (Fh_inc N c _ (Params.O4.w_inc N c i)).1 hF
        have h2 : (Params.O4.sig N c).SameCycle (N.overIn c) (Params.O4.w N c i) := by
          refine ⟨((i - (Params.O4.rr N c + 1) + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, pow_succ, Equiv.Perm.mul_apply, Params.O4.sig_v hs,
            Params.O4.runQ hs _ (by omega)]
          congr 1; omega
        exact Params.O4.not_sameCycle_uv hs (h1.trans h2.symm)
      rw [star, if_neg hF]
      refine scn _ _ (Params.O4.per N c - i) ?_
      rw [fwd _ _ hgt (by omega), show i + (Params.O4.per N c - i) = Params.O4.per N c by omega,
        Params.O4.w_per]
  have hopp : ∀ e : N.Leg, N.M.OnComp (N.overIn c) (e.1, e.2 + 2) ↔
      N.M.OnComp (N.overIn c) e := fun e =>
    ⟨fun h => onComp_symm N.M ((onComp_opp2 N.M e _).1 (onComp_symm N.M h)),
      fun h => onComp_symm N.M ((onComp_opp2 N.M e _).2 (onComp_symm N.M h))⟩
  have hcInc : ∀ e : N.Leg, N.Inc e → e.1 = c → N.M.OnComp (N.overIn c) e := by
    intro e he hec
    rcases Params.O4.inc_cases N e he with h | h <;> rw [hec] at h <;> rw [h]
    · exact Or.inl hs.symm
    · exact onComp_refl N.M _
  have hcK : ∀ e : N.Leg, e.1 = c → N.M.OnComp (N.overIn c) e := by
    intro e hec
    cases ho : N.o.out e
    · exact hcInc e ho hec
    · exact (hopp e).1 (hcInc _ (inc_opp N e ho) hec)
  have hT : ∀ e, N.M.OnComp (N.overIn c) e → N.M.OnComp (N.overIn c) (G e) := by
    intro e h
    show N.M.OnComp (N.overIn c) (N.M.α (ArcCarry.κx N c x e))
    refine onComp_symm N.M ((onComp_α N.M _ _).2 (onComp_symm N.M ?_))
    unfold ArcCarry.κx
    split_ifs with hec
    · exact hcK _ hec
    · exact (hopp e).2 h
  have hTk : ∀ k e, N.M.OnComp (N.overIn c) e → N.M.OnComp (N.overIn c) ((G ^ k) e) := by
    intro k
    induction k with
    | zero => intro e h; exact h
    | succ k ih =>
      intro e h
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hT _ (ih e h)
  have toK : ∀ p q : N.Leg, N.Inc q → N.next.SameCycle (N.overIn c) p →
      G.SameCycle (star N c p) (star N c q) → N.next.SameCycle (N.overIn c) q := by
    intro p q hq hpK h
    have h0 : N.M.OnComp (N.overIn c) (star N c p) := by
      unfold star
      split_ifs
      · exact (hopp p).2 (Or.inl hpK)
      · exact Or.inl hpK
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    have h1 := hTk k _ h0
    rw [hk] at h1
    have h2 : N.M.OnComp (N.overIn c) q := by
      unfold star at h1
      split_ifs at h1
      · exact (hopp q).1 h1
      · exact h1
    exact sameCycle_of_onComp N hv hq h2
  have hstar : ∀ e : N.Leg, N.Inc e → ¬ N.next.SameCycle (N.overIn c) e → star N c e = e :=
    fun e he hK => by
      unfold star
      rw [if_neg (fun hF => hK (onK e he hF))]
  constructor
  · intro h
    by_cases haK : N.next.SameCycle (N.overIn c) a
    · exact haK.symm.trans (toK a b hb haK h)
    · by_cases hbK : N.next.SameCycle (N.overIn c) b
      · exact absurd (toK b a ha hbK h.symm) haK
      · rw [hstar a ha haK, hstar b hb hbK] at h
        obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
        rw [offK a ha haK k] at hk
        exact ⟨(k : ℤ), by rw [zpow_natCast]; exact hk⟩
  · intro h
    by_cases haK : N.next.SameCycle (N.overIn c) a
    · exact (hK a ha hac haK).trans (hK b hb hbc (haK.trans h)).symm
    · have hbK : ¬ N.next.SameCycle (N.overIn c) b := fun hb' => haK (hb'.trans h.symm)
      rw [hstar a ha haK, hstar b hb hbK]
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      rw [← offK a ha haK k] at hk
      exact scn _ _ k hk

/-- Strand cycles of a smoothing are the cycles of `ArcCarry.Gx` away from `c`. -/
theorem sameCycle_S (N : OCode) (c : N.M.C) (x : Bool) (o₁ : (N.M.smooth c x).Orientation)
    (a b : (N.M.smooth c x).C × ZMod 4) :
    (⟨_, o₁⟩ : OCode).next.SameCycle a b ↔
      (ArcCarry.Gx N c x).SameCycle (ArcCarry.up c x a) (ArcCarry.up c x b) := by
  have hnext : ∀ d : (N.M.smooth c x).C × ZMod 4, ∃ n,
      ArcCarry.up c x ((⟨_, o₁⟩ : OCode).next d) =
        (ArcCarry.Gx N c x ^ (n + 1)) (ArcCarry.up c x d) ∧
        ∀ k < n, ((ArcCarry.Gx N c x ^ (k + 1)) (ArcCarry.up c x d)).1 = c := fun d => by
    obtain ⟨⟨n, hn, hk⟩, -⟩ := ArcCarry.xnext_hit N c x o₁ d
    exact ⟨n, hn.symm, hk⟩
  have hne : ∀ d : (N.M.smooth c x).C × ZMod 4, (ArcCarry.up c x d).1 ≠ c := fun d => by
    simpa [ArcCarry.up] using d.1.2
  constructor
  · intro h
    suffices H : ∀ n : ℕ, (ArcCarry.Gx N c x).SameCycle (ArcCarry.up c x a)
        (ArcCarry.up c x (((⟨_, o₁⟩ : OCode).next ^ n) a)) by
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact H n
    intro n
    induction n with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      obtain ⟨m, hm, _⟩ := hnext (((⟨_, o₁⟩ : OCode).next ^ n) a)
      rw [hm]
      exact ih.trans (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))
  · intro h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    induction n using Nat.strong_induction_on generalizing a with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero, Equiv.Perm.one_apply] at hn
        rw [ArcCarry.up_inj c x hn]
      · obtain ⟨m, hm, hk⟩ := hnext a
        have hle : m + 1 ≤ n := by
          by_contra hlt
          have := hk (n - 1) (by omega)
          rw [Nat.sub_add_cancel hpos, hn] at this
          exact hne b this
        have h2 : (ArcCarry.Gx N c x ^ (n - (m + 1))) (ArcCarry.up c x ((⟨_, o₁⟩ : OCode).next a)) =
            ArcCarry.up c x b := by
          rw [hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle, hn]
        exact Equiv.Perm.SameCycle.trans
          (⟨1, by simp⟩ : (⟨_, o₁⟩ : OCode).next.SameCycle a ((⟨_, o₁⟩ : OCode).next a))
          (ih _ (by omega) _ ⟨((n - (m + 1) : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩ h2)

open Classical in
theorem up_underIn_half (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) (d : (N.M.smooth c x).C) :
    ArcCarry.up c x ((⟨_, halfO N c hs x hx⟩ : OCode).underIn d) = star N c (N.underIn d.1) := by
  have hF : Fh N c (N.underIn d.1) ↔ Fh N c (d.1, 0) := by
    unfold OCode.underIn
    split_ifs
    · exact Fh_opp N c (d.1, 0)
    · exact Iff.rfl
  unfold star
  rw [if_congr hF rfl rfl]
  show ArcCarry.up c x (if outH N c x (d, 0) then (d, 2) else (d, 0)) = _
  unfold outH OCode.underIn
  cases ho : N.o.out (d.1, 0) <;> by_cases hf : Fh N c (d.1, 0) <;>
    simp [hf, ArcCarry.up] <;> decide

open Classical in
theorem up_overIn_half (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) (d : (N.M.smooth c x).C) :
    ArcCarry.up c x ((⟨_, halfO N c hs x hx⟩ : OCode).overIn d) = star N c (N.overIn d.1) := by
  have hF : Fh N c (N.overIn d.1) ↔ Fh N c (d.1, 1) := by
    unfold OCode.overIn
    split_ifs
    · exact Fh_opp N c (d.1, 1)
    · exact Iff.rfl
  unfold star
  rw [if_congr hF rfl rfl]
  show ArcCarry.up c x (if outH N c x (d, 1) then (d, 3) else (d, 1)) = _
  unfold outH OCode.overIn
  cases ho : N.o.out (d.1, 1) <;> by_cases hf : Fh N c (d.1, 1) <;>
    simp [hf, ArcCarry.up] <;> decide

/-- For the reversed half, the self-crossings of the smoothing are the old ones. -/
theorem half_self (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) (d : (N.M.smooth c x).C) :
    (⟨_, halfO N c hs x hx⟩ : OCode).Self d ↔ N.Self d.1 := by
  have hd : d.1 ≠ c := by simpa using d.2
  unfold OCode.Self
  rw [sameCycle_S, up_underIn_half, up_overIn_half]
  exact gx_star N c hs x hx _ _ (Params.O4.underIn_inc N d.1) (Params.O4.overIn_inc N d.1)
    (by rw [Params.O4.underIn_fst]; exact hd) (by rw [Params.O4.overIn_fst]; exact hd)

theorem Fh_under (N : OCode) (y : N.M.C) (c : N.M.C) :
    Fh N c (y, 0) ↔ (Params.O4.sig N c).SameCycle (N.underIn c) (N.underIn y) := by
  rw [← Fh_inc N c _ (Params.O4.underIn_inc N y)]
  unfold OCode.underIn
  split_ifs
  · exact (Fh_opp N c (y, 0)).symm
  · exact Iff.rfl

theorem Fh_over (N : OCode) (y : N.M.C) (c : N.M.C) :
    Fh N c (y, 1) ↔ (Params.O4.sig N c).SameCycle (N.underIn c) (N.overIn y) := by
  rw [← Fh_inc N c _ (Params.O4.overIn_inc N y)]
  unfold OCode.overIn
  split_ifs
  · exact (Fh_opp N c (y, 1)).symm
  · exact Iff.rfl

open Classical in
theorem half_sign (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) (d : (N.M.smooth c x).C) (hd : N.Self d.1) :
    ((⟨_, halfO N c hs x hx⟩ : OCode).sign d : ℤ) =
      if (Params.O4.sig N c).SameCycle (N.underIn d.1) (N.overIn d.1) then (N.sign d.1 : ℤ)
      else -(N.sign d.1 : ℤ) := by
  have hsc : (Params.O4.sig N c).SameCycle (N.underIn d.1) (N.overIn d.1) ↔
      (Fh N c (d.1, 0) ↔ Fh N c (d.1, 1)) := by
    rw [Params.O4.sameCycle_sig_iff hs (Params.O4.underIn_inc N d.1), Fh_under, Fh_over]
    exact and_iff_right hd
  have e3 : ∀ j : ZMod 4, j = 3 → N.o.out (d.1, j) = !N.o.out (d.1, 1) := fun j hj => by
    subst hj; exact N.o.opp d.1 1
  have f3 : Fh N c (d.1, 3) ↔ Fh N c (d.1, 1) := Fh_opp N c (d.1, 1)
  have h0 : outH N c x (d, 0) = xor (N.o.out (d.1, 0)) (decide (Fh N c (d.1, 0))) := rfl
  have h1 : outH N c x (d, 1) = xor (N.o.out (d.1, 1)) (decide (Fh N c (d.1, 1))) := rfl
  have h3 : outH N c x (d, 3) = xor (!N.o.out (d.1, 1)) (decide (Fh N c (d.1, 1))) := by
    show xor (N.o.out (d.1, 3)) (decide (Fh N c (d.1, 3))) = _
    rw [e3 3 rfl, decide_eq_decide.2 f3]
  have eS : ((⟨_, halfO N c hs x hx⟩ : OCode).sign d : ℤ) =
      ((if (if xor (N.o.out (d.1, 0)) (decide (Fh N c (d.1, 0)))
        then xor (!N.o.out (d.1, 1)) (decide (Fh N c (d.1, 1)))
        else xor (N.o.out (d.1, 1)) (decide (Fh N c (d.1, 1)))) then 1 else -1 : ℤˣ) : ℤ) := by
    show ((if outH N c x (d, if outH N c x (d, 0) then 3 else 1) then 1 else -1 : ℤˣ) : ℤ) = _
    rw [h0]
    split_ifs <;> simp_all
  have eN : (N.sign d.1 : ℤ) = ((if (if N.o.out (d.1, 0) then !N.o.out (d.1, 1)
      else N.o.out (d.1, 1)) then 1 else -1 : ℤˣ) : ℤ) := by
    show ((if N.o.out (d.1, if N.o.out (d.1, 0) then 3 else 1) then 1 else -1 : ℤˣ) : ℤ) = _
    split_ifs <;> simp_all
  have key : ∀ a b fu fo : Bool,
      ((if (if xor a fu then xor (!b) fo else xor b fo) then 1 else -1 : ℤˣ) : ℤ) =
        if fu = fo then ((if (if a then !b else b) then 1 else -1 : ℤˣ) : ℤ)
        else -((if (if a then !b else b) then 1 else -1 : ℤˣ) : ℤ) := by
    intro a b fu fo
    cases a <;> cases b <;> cases fu <;> cases fo <;> simp
  rw [eS, eN, key]
  have hf : decide (Fh N c (d.1, 0)) = decide (Fh N c (d.1, 1)) ↔
      (Params.O4.sig N c).SameCycle (N.underIn d.1) (N.overIn d.1) := by
    rw [hsc, decide_eq_decide]
  by_cases hq : (Params.O4.sig N c).SameCycle (N.underIn d.1) (N.overIn d.1)
  · rw [if_pos hq, if_pos (hf.2 hq)]
  · rw [if_neg hq, if_neg (mt hf.1 hq)]

/-- Sums over the crossings of a smoothing are sums over the other crossings. -/
theorem sum_sub (M : LinkCode) (c : M.C) (x : Bool) (Φ : M.C → Prop) [DecidablePred Φ]
    (g : M.C → ℤ) :
    ∑ y ∈ (Finset.univ : Finset (M.smooth c x).C).filter (fun y => Φ y.1), g y.1 =
      ∑ d ∈ Finset.univ.filter (fun d => d ≠ c ∧ Φ d), g d := by
  rw [Finset.sum_filter]
  have e : Finset.univ.filter (fun d => d ≠ c ∧ Φ d) =
      (Finset.univ.filter (fun d => d ∉ ({c} : Finset M.C))).filter Φ := by
    ext d; simp
  rw [e, Finset.sum_filter,
    Finset.sum_subtype (p := fun d => d ∉ ({c} : Finset M.C)) _ (fun d => by simp)]
  rfl

/-- At a self-crossing, the non-oriented smoothing with any orientation changes the self-writhe
by twice the change of the oriented smoothing plus the sign. -/
theorem sw_other (N : OCode) (c : N.M.C) (hs : N.Self c) (x : Bool)
    (hx : x = !decide (N.M.sign N.o c = -1)) (o₁ : (N.M.smooth c x).Orientation) :
    (⟨_, o₁⟩ : OCode).sw - N.sw = 2 * ((N.smooth c).sw - N.sw) + (N.sign c : ℤ) := by
  have hoh : ∀ d, ((⟨_, halfO N c hs x hx⟩ : OCode).Self d ↔ N.Self d.1) ∧ (N.Self d.1 →
      ((⟨_, halfO N c hs x hx⟩ : OCode).sign d : ℤ) =
        if (Params.O4.sig N c).SameCycle (N.underIn d.1) (N.overIn d.1) then (N.sign d.1 : ℤ)
        else -(N.sign d.1 : ℤ)) := fun d =>
    ⟨half_self N c hs x hx d, half_sign N c hs x hx d⟩
  set oh := halfO N c hs x hx
  classical
  set sg : N.M.C → Prop := fun d => (Params.O4.sig N c).SameCycle (N.underIn d) (N.overIn d)
  set h : N.M.C → ℤ := fun d => if sg d then (N.sign d : ℤ) else -(N.sign d : ℤ)
  have hsg : ∀ d, sg d → N.Self d := fun d hd =>
    ((Params.O4.sameCycle_sig_iff hs (Params.O4.underIn_inc N d)).1 hd).1
  have e1 : (⟨_, o₁⟩ : OCode).sw = ∑ d ∈ Finset.univ.filter (fun d => d ≠ c ∧ N.Self d), h d := by
    rw [(sw_eq_swU _ o₁).trans (sw_eq_swU _ oh).symm, ← sum_sub N.M c x N.Self h]
    unfold OCode.sw
    refine Finset.sum_congr (Finset.filter_congr fun y _ => (hoh y).1) fun y hy => ?_
    exact (hoh y).2 (Finset.mem_filter.1 hy).2
  have e2 := Params.O4.sw_smooth_sig N c
  rw [e1, e2, OCode.sw, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have key : ∀ d, ((if d ≠ c ∧ N.Self d then h d else 0) -
      (if N.Self d then (N.sign d : ℤ) else 0)) -
      2 * ((if d ≠ c ∧ sg d then (N.sign d : ℤ) else 0) -
        (if N.Self d then (N.sign d : ℤ) else 0)) =
      if d = c then (N.sign c : ℤ) else 0 := by
    intro d
    by_cases hd : d = c
    · subst hd; simp [hs]; ring
    · by_cases h1 : N.Self d
      · by_cases h2 : sg d
        · simp [hd, h1, h2, h]
        · simp [hd, h1, h2, h]; ring
      · have h2 : ¬ sg d := fun h' => h1 (hsg d h')
        simp [hd, h1, h2]
  have := Finset.sum_congr rfl (fun d (_ : d ∈ Finset.univ) => key d)
  rw [Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ _)] at this
  rw [← this, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  ring

/-- Either smoothing off a top arc, in parallel on both sides: top data for suitable
orientations. -/
theorem data_top (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.IsTop) (hA' : A'.IsTop)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) (x : Bool) :
    ∃ (o₁ : (N.M.smooth c x).Orientation) (o₁' : (N'.M.smooth (i.e ⟨c, hc⟩).1 x).Orientation),
      TopData ⟨_, o₁⟩ ⟨_, o₁'⟩ := by
  rcases ArcCarry.commonx N N' A A' hA.1 hA'.1 i hi c hc x orientation_nonempty with
    ⟨o₁, o₁', B, B', h1, -, h2, -, hr⟩ | ⟨o₁', B', hok, hm, h1, -, ⟨j⟩⟩ |
    ⟨o₁, B, hok, hm, h1, -, ⟨j⟩⟩ | ⟨j⟩
  · exact ⟨o₁, o₁', Or.inl ⟨B, B', h1 hA, h2 hA', hr⟩⟩
  · obtain ⟨U, hU, hC, hUc⟩ := (Params.O3.closed_ext _ B' hok hm).1 (h1 hA')
    obtain ⟨o₁⟩ := orientation_nonempty (N.M.smooth c x)
    exact ⟨o₁, o₁', Or.inr (Or.inl ⟨U, hU, hC, hUc ▸ ⟨j⟩⟩)⟩
  · obtain ⟨U, hU, hC, hUc⟩ := (Params.O3.closed_ext _ B hok hm).1 (h1 hA)
    obtain ⟨o₁'⟩ := orientation_nonempty (N'.M.smooth (i.e ⟨c, hc⟩).1 x)
    exact ⟨o₁, o₁', Or.inr (Or.inr (Or.inl ⟨U, hU, hC, hUc ▸ ⟨j⟩⟩))⟩
  · obtain ⟨o₁⟩ := orientation_nonempty (N.M.smooth c x)
    obtain ⟨o₁'⟩ := orientation_nonempty (N'.M.smooth (i.e ⟨c, hc⟩).1 x)
    exact ⟨o₁, o₁', Or.inr (Or.inr (Or.inr j))⟩

/-- Either smoothing off a bottom arc, in parallel on both sides: bottom data for suitable
orientations. -/
theorem data_bot (N N' : OCode) (A : N.Arc) (A' : N'.Arc) (hA : A.IsBottom)
    (hA' : A'.IsBottom) (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) (x : Bool) :
    ∃ (o₁ : (N.M.smooth c x).Orientation) (o₁' : (N'.M.smooth (i.e ⟨c, hc⟩).1 x).Orientation),
      BotData ⟨_, o₁⟩ ⟨_, o₁'⟩ := by
  rcases ArcCarry.commonx N N' A A' hA.1 hA'.1 i hi c hc x orientation_nonempty with
    ⟨o₁, o₁', B, B', -, h1, -, h2, hr⟩ | ⟨o₁', B', hok, hm, -, h1, ⟨j⟩⟩ |
    ⟨o₁, B, hok, hm, -, h1, ⟨j⟩⟩ | ⟨j⟩
  · exact ⟨o₁, o₁', Or.inl ⟨B, B', h1 hA, h2 hA', hr⟩⟩
  · obtain ⟨U, hU, hC, hUc⟩ := (Params.O3.closed_ext _ B' hok hm).2 (h1 hA')
    obtain ⟨o₁⟩ := orientation_nonempty (N.M.smooth c x)
    exact ⟨o₁, o₁', Or.inr (Or.inl ⟨U, hU, hC, hUc ▸ ⟨j⟩⟩)⟩
  · obtain ⟨U, hU, hC, hUc⟩ := (Params.O3.closed_ext _ B hok hm).2 (h1 hA)
    obtain ⟨o₁'⟩ := orientation_nonempty (N'.M.smooth (i.e ⟨c, hc⟩).1 x)
    exact ⟨o₁, o₁', Or.inr (Or.inr (Or.inl ⟨U, hU, hC, hUc ▸ ⟨j⟩⟩))⟩
  · obtain ⟨o₁⟩ := orientation_nonempty (N.M.smooth c x)
    obtain ⟨o₁'⟩ := orientation_nonempty (N'.M.smooth (i.e ⟨c, hc⟩).1 x)
    exact ⟨o₁, o₁', Or.inr (Or.inr (Or.inr j))⟩

open Params Params.P4A in
/-- Sign and self-crossing transfer through arc replacement data. -/
theorem sign_self_transfer (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o) (c : N.M.C) (hc : c ∉ A.cross) :
    N'.M.sign N'.o (i.e ⟨c, hc⟩).1 = N.M.sign N.o c ∧ (N'.Self (i.e ⟨c, hc⟩).1 ↔ N.Self c) := by
  have hc' : (i.e ⟨c, hc⟩).1 ∉ A'.cross := (i.e ⟨c, hc⟩).2
  refine ⟨?_, ?_⟩
  · change N'.sign _ = N.sign c
    rw [← sign_erase N' A'.cross _ hc', ← sign_erase N A.cross c hc]
    exact sign_oiso _ _ i _
  · rw [← self_erase N' A'.cross _ hc', ← self_erase N A.cross c hc]
    exact self_oiso _ _ i _

/-- The self-writhe changes of the non-oriented smoothing at a self-crossing agree on both sides
once the oriented ones do. -/
theorem sw_other_pair (N N' : OCode) (A : N.Arc) (A' : N'.Arc)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o) (c : N.M.C) (hc : c ∉ A.cross)
    (hs : N.Self c)
    (hor : (N.smooth c).sw - N.sw = (N'.smooth (i.e ⟨c, hc⟩).1).sw - N'.sw)
    (o₁ : (N.M.smooth c (!decide (N.M.sign N.o c = -1))).Orientation)
    (o₁' : (N'.M.smooth (i.e ⟨c, hc⟩).1 (!decide (N.M.sign N.o c = -1))).Orientation) :
    (⟨_, o₁⟩ : OCode).sw - N.sw = (⟨_, o₁'⟩ : OCode).sw - N'.sw := by
  obtain ⟨hsg, hself⟩ := sign_self_transfer N N' A A' i c hc
  have h1 := sw_other N c hs _ rfl o₁
  have h2 := sw_other N' _ (hself.2 hs) _ (by rw [hsg]) o₁'
  have h3 : (N'.sign (i.e ⟨c, hc⟩).1 : ℤ) = (N.sign c : ℤ) := congrArg _ hsg
  rw [h1, h2, h3, hor]

/-- The unoriented smoothing at a self-crossing off a top arc, in parallel on both sides:
equal self-writhe changes and top data, for suitable orientations. -/
theorem other_smooth_top (N N' : OCode) (hN : N.M.Planar) (hN' : N'.M.Planar) (A : N.Arc)
    (A' : N'.Arc) (hA : A.IsTop) (hA' : A'.IsTop)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) (hs : N.Self c) :
    ∃ (o₁ : (N.M.smooth c (!decide (N.M.sign N.o c = -1))).Orientation)
      (o₁' : (N'.M.smooth (i.e ⟨c, hc⟩).1 (!decide (N.M.sign N.o c = -1))).Orientation),
      (⟨_, o₁⟩ : OCode).sw - N.sw = (⟨_, o₁'⟩ : OCode).sw - N'.sw ∧
        TopData ⟨_, o₁⟩ ⟨_, o₁'⟩ := by
  obtain ⟨o₁, o₁', hd⟩ := data_top N N' A A' hA hA' i hi c hc _
  exact ⟨o₁, o₁', sw_other_pair N N' A A' i c hc hs
    (Params.O4.sw_smooth_top N N' hN hN' A A' hA hA' i hi c hc) o₁ o₁', hd⟩

/-- The unoriented smoothing at a self-crossing off a bottom arc, in parallel on both sides:
equal self-writhe changes and bottom data, for suitable orientations. -/
theorem other_smooth_bot (N N' : OCode) (hN : N.M.Planar) (hN' : N'.M.Planar) (A : N.Arc)
    (A' : N'.Arc) (hA : A.IsBottom) (hA' : A'.IsBottom)
    (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark)
    (c : N.M.C) (hc : c ∉ A.cross) (hs : N.Self c) :
    ∃ (o₁ : (N.M.smooth c (!decide (N.M.sign N.o c = -1))).Orientation)
      (o₁' : (N'.M.smooth (i.e ⟨c, hc⟩).1 (!decide (N.M.sign N.o c = -1))).Orientation),
      (⟨_, o₁⟩ : OCode).sw - N.sw = (⟨_, o₁'⟩ : OCode).sw - N'.sw ∧
        BotData ⟨_, o₁⟩ ⟨_, o₁'⟩ := by
  obtain ⟨o₁, o₁', hd⟩ := data_bot N N' A A' hA hA' i hi c hc _
  exact ⟨o₁, o₁', sw_other_pair N N' A A' i c hc hs
    (Params.O4.bot_smooth_sw N N' hN hN' A A' hA hA' i hi c hc _ rfl) o₁ o₁', hd⟩

theorem zpow_mul' (x y : ℤ) :
    ((P.a ^ x : Rˣ) : R) * ((P.a ^ y : Rˣ) : R) = ((P.a ^ (x + y) : Rˣ) : R) := by
  rw [← Units.val_mul, ← zpow_add]

theorem value_eq_norm (M : LinkCode) : P.value M = ((P.a ^ M.swU : Rˣ) : R) * P.norm M := by
  unfold norm
  rw [← mul_assoc, zpow_mul', add_neg_cancel, zpow_zero, Units.val_one, one_mul]

theorem swU_iso (M M' : LinkCode) (e : Iso M M') : M.swU = M'.swU := by
  by_cases h : Nonempty M.Orientation
  · let s : OCode := ⟨M, h.some⟩
    let t : OCode := ⟨M', orient e h.some⟩
    let ψ : OIso s.o t.o := oisoOrient e h.some
    rw [← sw_eq_swU M h.some, ← sw_eq_swU M' (orient e h.some)]
    exact (Params.P2.sw_oiso ψ).symm
  · have h' : ¬ Nonempty M'.Orientation := fun ⟨o'⟩ => h ⟨orient e.symm o'⟩
    simp [LinkCode.swU, h, h']

theorem norm_iso_lt {n : ℕ} (ih : P.IH n) (M M' : LinkCode) (hM : M.card < n)
    (hMP : M.Planar) (hM'P : M'.Planar) (e : Iso M M') : P.norm M = P.norm M' := by
  unfold norm
  rw [P.value_iso_lt ih M M' hM hMP hM'P e, swU_iso M M' e]

theorem card_erase_le (M : LinkCode) (S : Finset M.C) : (M.erase S).card ≤ M.card := by
  change Fintype.card (M.erase S).C ≤ Fintype.card M.C
  rw [LinkCode.card_erase]
  exact Nat.sub_le _ _

/-- Top data below the level gives equal normalised values. -/
theorem norm_of_topData {n : ℕ} (ih : P.IH n) (S S' : OCode) (hS : S.card < n)
    (hS' : S'.card < n) (hP : S.M.Planar) (hP' : S'.M.Planar) (h : TopData S S') :
    P.norm S.M = P.norm S'.M := by
  rcases h with ⟨B, B', hB, hB', hr⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨e⟩
  · exact ih.top _ _ hS hS' hP hP' B B' hB hB' hr
  · rw [ih.ctop _ hS' hP' U hU hC]
    exact (norm_iso_lt P ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hS')
      (Params.P3.planar_erase_closed U hP' hC) hP e).symm
  · rw [ih.ctop _ hS hP U hU hC]
    exact norm_iso_lt P ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hS)
      (Params.P3.planar_erase_closed U hP hC) hP' e
  · exact norm_iso_lt P ih _ _ hS hP hP' e.some

/-- The common induction for arc replacement, on unoriented normalised values. -/
theorem norm_eq_of_steps (Q : ℕ → OCode → OCode → Prop)
    (hstep : ∀ k N N', Q k N N' →
      (P.value N.M = P.stacked N ∧ P.value N'.M = P.stacked N' ∧ N.ncomp = N'.ncomp) ∨
      ∃ (c : N.M.C) (c' : N'.M.C), (∃ j < k, Q j (N.switch c) (N'.switch c')) ∧
        P.value N.M = P.κ * P.value (N.M.switch c) + P.terms P.value N.M c ∧
        P.value N'.M = P.κ * P.value (N'.M.switch c') + P.terms P.value N'.M c' ∧
        (N.M.switch c).swU - N.M.swU = (N'.M.switch c').swU - N'.M.swU ∧
        ∀ x, ((P.a ^ ((N.M.smooth c x).swU - N.M.swU) : Rˣ) : R) * P.norm (N.M.smooth c x) =
          ((P.a ^ ((N'.M.smooth c' x).swU - N'.M.swU) : Rˣ) : R) * P.norm (N'.M.smooth c' x))
    (k : ℕ) : ∀ N N', Q k N N' → P.norm N.M = P.norm N'.M := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro N N' hQ
  have key : ∀ M : LinkCode, P.norm M = ((P.a ^ (-M.swU) : Rˣ) : R) * P.value M := fun _ => rfl
  rcases hstep k N N' hQ with ⟨h1, h2, h3⟩ | ⟨c, c', ⟨j, hj, hQ'⟩, h1, h2, hw, hm⟩
  · rw [key, key, h1, h2, stacked, stacked, ← mul_assoc, ← mul_assoc, zpow_mul', zpow_mul',
      ← sw_eq_swU N.M N.o, ← sw_eq_swU N'.M N'.o, neg_add_cancel, neg_add_cancel, h3]
  · have e1 := IH j hj _ _ hQ'
    rw [key, key, h1, h2, terms, terms, value_eq_norm P (N.M.switch c),
      value_eq_norm P (N'.M.switch c'), value_eq_norm P (N.M.smooth c false),
      value_eq_norm P (N'.M.smooth c' false), value_eq_norm P (N.M.smooth c true),
      value_eq_norm P (N'.M.smooth c' true)]
    change _ * (_ * (_ * P.norm (N.switch c).M) + _) = _ * (_ * (_ * P.norm (N'.switch c').M) + _)
    rw [e1]
    have r : ∀ (s s1 s2 s3 : ℤ) (n1 n2 n3 : R), ((P.a ^ (-s) : Rˣ) : R) *
        (P.κ * (((P.a ^ s1 : Rˣ) : R) * n1) + P.z * (((P.a ^ s2 : Rˣ) : R) * n2 -
          P.κ * (((P.a ^ s3 : Rˣ) : R) * n3))) =
        P.κ * (((P.a ^ (s1 - s) : Rˣ) : R) * n1) + P.z * (((P.a ^ (s2 - s) : Rˣ) : R) * n2 -
          P.κ * (((P.a ^ (s3 - s) : Rˣ) : R) * n3)) := by
      intro s s1 s2 s3 n1 n2 n3
      have hz : ∀ t : ℤ, ((P.a ^ (t - s) : Rˣ) : R) =
          ((P.a ^ (-s) : Rˣ) : R) * ((P.a ^ t : Rˣ) : R) := fun t => by
        rw [zpow_mul', neg_add_eq_sub]
      rw [hz, hz, hz]
      ring
    rw [r, r, hw, hm false, hm true]

theorem indep_le {n : ℕ} (ih : P.IH n) (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M)
    (M : LinkCode) (hM : M.card ≤ n) : P.IndepAt M :=
  (lt_or_eq_of_le hM).elim (ih.indep M) (hind M)

theorem skein_le {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M) (N : OCode) (hN : N.card ≤ n)
    (hP : N.M.Planar) (c : N.M.C) :
    P.value N.M = P.κ * P.value (N.M.switch c) + P.terms P.value N.M c := by
  obtain ⟨b, hb⟩ := Params.valid_exists N
  have hS : P.SwitchAt N := (lt_or_eq_of_le hN).elim (ih.switch N) (hsw N)
  rw [← indep_le P ih hind N.M hN hP N.o b hb, hS hP b hb c]
  exact congrArg (fun v => P.κ * v + P.terms P.value N.M c)
    (indep_le P ih hind (N.M.switch c) hN (planar_switch N.M c hP) (N.o.switch c) _
      (Params.valid_bswitch N b c hb))

theorem value_desc {n : ℕ} (ih : P.IH n) (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M)
    (N : OCode) (hN : N.card ≤ n) (hP : N.M.Planar) (b : N.Starts) (hb : N.Valid b)
    (hd : N.Desc b) : P.value N.M = P.stacked N := by
  rw [← indep_le P ih hind N.M hN hP N.o b hb]
  exact valueAt_desc P N b hd

theorem swU_eq (s : OCode) : s.M.swU = s.sw := (sw_eq_swU s.M s.o).symm

open Params Params.P4A in
/-- The oriented smoothing at a crossing off the arcs of oriented top data gives equal terms. -/
theorem smooth_term_top_or {n : ℕ} (ih : P.IH n) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) (hP : N.M.Planar) (hP' : N'.M.Planar) (A : N.Arc) (A' : N'.Arc)
    (hA : A.IsTop) (hA' : A'.IsTop) (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark) (c : N.M.C)
    (hc : c ∉ A.cross) (c' : N'.M.C) (hc' : c' = (i.e ⟨c, hc⟩).1) (x : Bool)
    (hx : x = decide (N.M.sign N.o c = -1)) :
    ((P.a ^ ((N.M.smooth c x).swU - N.M.swU) : Rˣ) : R) * P.norm (N.M.smooth c x) =
      ((P.a ^ ((N'.M.smooth c' x).swU - N'.M.swU) : Rˣ) : R) * P.norm (N'.M.smooth c' x) := by
  subst hc'
  set c' : N'.M.C := (i.e ⟨c, hc⟩).1 with hc'
  have hc'A : c' ∉ A'.cross := (i.e ⟨c, hc⟩).2
  have hsg : N'.M.sign N'.o c' = N.M.sign N.o c := by
    change N'.sign c' = N.sign c
    rw [hc', ← sign_erase N' A'.cross _ hc'A, ← sign_erase N A.cross c hc]
    exact sign_oiso _ _ i _
  have hl : ∀ y, (N.M.smooth c y).card < n := fun y =>
    lt_of_lt_of_le (ArcRepl.card_smooth_lt N.M c y) hN
  have hl' : ∀ y, (N'.M.smooth c' y).card < n := fun y =>
    lt_of_lt_of_le (ArcRepl.card_smooth_lt N'.M c' y) hN'
  subst hx
  conv_rhs => rw [← hsg]
  change ((P.a ^ ((N.smooth c).M.swU - N.M.swU) : Rˣ) : R) * P.norm (N.smooth c).M =
    ((P.a ^ ((N'.smooth c').M.swU - N'.M.swU) : Rˣ) : R) * P.norm (N'.smooth c').M
  rw [swU_eq (N.smooth c), swU_eq N, swU_eq (N'.smooth c'), swU_eq N',
    sw_smooth_top N N' hP hP' A A' hA hA' i hi c hc]
  congr 1
  refine norm_of_topData P ih _ _ (hl _) (hl' _) (planar_smooth N c hP)
    (planar_smooth N' c' hP') ?_
  rcases arc_smooth N N' A A' hA hA' i hi c hc with
    ⟨B, B', hB, hB', ⟨j, hj⟩⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨B, B', hB, hB', j.toIso, hj⟩
  · exact Or.inr (Or.inl ⟨U, hU, hC, ⟨e.toIso⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨U, hU, hC, ⟨e.toIso⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e.toIso⟩))

open Params Params.P4A in
/-- Both smoothings at a crossing off the arcs of oriented top data give equal terms. -/
theorem smooth_term_top {n : ℕ} (ih : P.IH n) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) (hP : N.M.Planar) (hP' : N'.M.Planar) (A : N.Arc) (A' : N'.Arc)
    (hA : A.IsTop) (hA' : A'.IsTop) (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark) (c : N.M.C)
    (hc : c ∉ A.cross) (x : Bool) :
    ((P.a ^ ((N.M.smooth c x).swU - N.M.swU) : Rˣ) : R) * P.norm (N.M.smooth c x) =
      ((P.a ^ ((N'.M.smooth (i.e ⟨c, hc⟩).1 x).swU - N'.M.swU) : Rˣ) : R) *
        P.norm (N'.M.smooth (i.e ⟨c, hc⟩).1 x) := by
  by_cases hx : x = decide (N.M.sign N.o c = -1)
  · exact smooth_term_top_or P ih N N' hN hN' hP hP' A A' hA hA' i hi c hc _ rfl x hx
  have hx' : x = !decide (N.M.sign N.o c = -1) := by
    revert hx; cases x <;> cases decide (N.M.sign N.o c = -1) <;> simp
  by_cases hs : N.Self c
  · subst hx'
    set c' : N'.M.C := (i.e ⟨c, hc⟩).1 with hc'
    have hl : ∀ y, (N.M.smooth c y).card < n := fun y =>
      lt_of_lt_of_le (ArcRepl.card_smooth_lt N.M c y) hN
    have hl' : ∀ y, (N'.M.smooth c' y).card < n := fun y =>
      lt_of_lt_of_le (ArcRepl.card_smooth_lt N'.M c' y) hN'
    obtain ⟨o₁, o₁', hw, hd⟩ := other_smooth_top N N' hP hP' A A' hA hA' i hi c hc hs
    rw [swU_eq N, swU_eq N', show (N.M.smooth c _).swU = (⟨_, o₁⟩ : OCode).sw from
      (sw_eq_swU _ o₁).symm, show (N'.M.smooth c' _).swU = (⟨_, o₁'⟩ : OCode).sw from
      (sw_eq_swU _ o₁').symm, hw]
    congr 1
    exact norm_of_topData P ih ⟨_, o₁⟩ ⟨_, o₁'⟩ (hl _) (hl' _)
      (Params.P3.planar_smooth_code _ _ _ hP) (Params.P3.planar_smooth_code _ _ _ hP') hd
  · obtain ⟨o₁, o₁', i₁, he, hi₁, hag, hag', hsg₁⟩ := rev_data N N' A A' i hi c hc hs
    exact smooth_term_top_or P ih ⟨N.M, o₁⟩ ⟨N'.M, o₁'⟩ hN hN' hP hP' ⟨A.start, A.len⟩
      ⟨A'.start, A'.len⟩ (top_of_agree hA o₁ hag) (top_of_agree hA' o₁' hag') i₁ hi₁ c hc _
      he.symm x (hx'.trans hsg₁.symm)

open Params Params.P4A in
/-- Top arc replacement up to level `n`, for oriented arc data. -/
theorem top_oriented {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) (hP : N.M.Planar) (hP' : N'.M.Planar) (A : N.Arc) (A' : N'.Arc)
    (hA : A.IsTop) (hA' : A'.IsTop) (hr : N.ArcRel N' A A') : P.norm N.M = P.norm N'.M := by
  let Q : ℕ → OCode → OCode → Prop := fun k N N' => N.M.Planar ∧ N'.M.Planar ∧
    N.card ≤ n ∧ N'.card ≤ n ∧ ∃ (A : N.Arc) (A' : N'.Arc), A.IsTop ∧ A'.IsTop ∧
      N.ArcRel N' A A' ∧ ∃ b, N.Valid b ∧ b.head? = some A.start ∧ nbad N b ≤ k
  obtain ⟨b, hb, hh⟩ := exists_first N A hA.1
  refine norm_eq_of_steps P Q ?_ (nbad N b) N N'
    ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hh, le_rfl⟩
  rintro k N N' ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hh, hk⟩
  by_cases hd : N.Desc b
  · left
    obtain ⟨b', hb', hd'⟩ := desc_transfer N N' A A' hA hA' hr b hb hh hd
    obtain ⟨i, -⟩ := hr
    refine ⟨value_desc P ih hind N hN hP b hb hd, value_desc P ih hind N' hN' hP' b' hb' hd', ?_⟩
    rw [← ncomp_erase N A.cross, ← ncomp_erase N' A'.cross]
    exact ncomp_oiso _ _ i
  · right
    obtain ⟨c, hc⟩ := not_forall_not.1 hd
    have hcA : c ∉ A.cross := fun h => not_bad_of_top N A hA b hb hh c h hc
    obtain ⟨i, hi⟩ := hr
    set c' : N'.M.C := (i.e ⟨c, hcA⟩).1 with hc'
    have hcA' : c' ∉ A'.cross := (i.e ⟨c, hcA⟩).2
    have hsg : N.sign c = N'.sign c' := by
      rw [hc', ← sign_erase N' A'.cross _ hcA', ← sign_erase N A.cross c hcA]
      exact (sign_oiso _ _ i _).symm
    have hself : N'.Self c' ↔ N.Self c := by
      rw [← self_erase N' A'.cross _ hcA', ← self_erase N A.cross c hcA]
      exact self_oiso _ _ i _
    refine ⟨c, c', ⟨nbad (N.switch c) (N.bswitch b c),
      lt_of_lt_of_le (nbad_switch N b hb c hc) hk, planar_switch N c hP,
      planar_switch N' c' hP', hN, hN', aswitch A c, aswitch A' c',
      isTop_switch N A hA c hcA, isTop_switch N' A' hA' c' hcA',
      arcRel_switch N N' A A' i hi c hcA,
      N.bswitch b c, valid_bswitch N b c hb, head_bswitch N A b hh c, le_rfl⟩,
      skein_le P ih hsw hind N hN hP c, skein_le P ih hsw hind N' hN' hP' c', ?_,
      smooth_term_top P ih N N' hN hN' hP hP' A A' hA hA' i hi c hcA⟩
    change (N.switch c).M.swU - N.M.swU = (N'.switch c').M.swU - N'.M.swU
    rw [swU_eq, swU_eq, swU_eq, swU_eq, sw_switch, sw_switch, ← hsg]
    by_cases h : N.Self c
    · rw [if_pos h, if_pos (hself.2 h)]; ring
    · rw [if_neg h, if_neg (mt hself.1 h)]; ring

/-- Bottom data below the level gives equal normalised values. -/
theorem norm_of_botData {n : ℕ} (ih : P.IH n) (S S' : OCode) (hS : S.card < n)
    (hS' : S'.card < n) (hP : S.M.Planar) (hP' : S'.M.Planar) (h : BotData S S') :
    P.norm S.M = P.norm S'.M := by
  rcases h with ⟨B, B', hB, hB', hr⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨e⟩
  · exact ih.bot _ _ hS hS' hP hP' B B' hB hB' hr
  · rw [ih.cbot _ hS' hP' U hU hC]
    exact (norm_iso_lt P ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hS')
      (Params.P3.planar_erase_closed U hP' hC) hP e).symm
  · rw [ih.cbot _ hS hP U hU hC]
    exact norm_iso_lt P ih _ _ (lt_of_le_of_lt (card_erase_le _ _) hS)
      (Params.P3.planar_erase_closed U hP hC) hP' e
  · exact norm_iso_lt P ih _ _ hS hP hP' e.some

open Params Params.P4B in
/-- The oriented smoothing at a crossing off the arcs of oriented bottom data gives equal terms. -/
theorem smooth_term_bot_or {n : ℕ} (ih : P.IH n) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) (hP : N.M.Planar) (hP' : N'.M.Planar) (A : N.Arc) (A' : N'.Arc)
    (hA : A.IsBottom) (hA' : A'.IsBottom) (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark) (c : N.M.C)
    (hc : c ∉ A.cross) (c' : N'.M.C) (hc' : c' = (i.e ⟨c, hc⟩).1) (x : Bool)
    (hx : x = decide (N.M.sign N.o c = -1)) :
    ((P.a ^ ((N.M.smooth c x).swU - N.M.swU) : Rˣ) : R) * P.norm (N.M.smooth c x) =
      ((P.a ^ ((N'.M.smooth c' x).swU - N'.M.swU) : Rˣ) : R) * P.norm (N'.M.smooth c' x) := by
  obtain ⟨-, hsg, -⟩ := bot_switch N N' A A' hA hA' i hi c hc c' hc'
  change N'.M.sign N'.o c' = N.M.sign N.o c at hsg
  have hl : ∀ y, (N.M.smooth c y).card < n := fun y =>
    lt_of_lt_of_le (ArcRepl.card_smooth_lt N.M c y) hN
  have hl' : ∀ y, (N'.M.smooth c' y).card < n := fun y =>
    lt_of_lt_of_le (ArcRepl.card_smooth_lt N'.M c' y) hN'
  subst hx
  conv_rhs => rw [← hsg]
  change ((P.a ^ ((N.smooth c).M.swU - N.M.swU) : Rˣ) : R) * P.norm (N.smooth c).M =
    ((P.a ^ ((N'.smooth c').M.swU - N'.M.swU) : Rˣ) : R) * P.norm (N'.smooth c').M
  rw [swU_eq (N.smooth c), swU_eq N, swU_eq (N'.smooth c'), swU_eq N',
    bot_smooth_sw N N' hP hP' A A' hA hA' i hi c hc c' hc']
  congr 1
  refine norm_of_botData P ih _ _ (hl _) (hl' _) (planar_smooth N c hP)
    (planar_smooth N' c' hP') ?_
  rcases bot_smooth N N' A A' hA hA' i hi c hc c' hc' with
    ⟨B, B', hB, hB', ⟨j, hj⟩⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨U, hU, hC, ⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact Or.inl ⟨B, B', hB, hB', j.toIso, hj⟩
  · exact Or.inr (Or.inr (Or.inl ⟨U, hU, hC, ⟨e.toIso⟩⟩))
  · exact Or.inr (Or.inl ⟨U, hU, hC, ⟨e.toIso⟩⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨e.toIso⟩))

open Params Params.P4B in
/-- Both smoothings at a crossing off the arcs of oriented bottom data give equal terms. -/
theorem smooth_term_bot {n : ℕ} (ih : P.IH n) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) (hP : N.M.Planar) (hP' : N'.M.Planar) (A : N.Arc) (A' : N'.Arc)
    (hA : A.IsBottom) (hA' : A'.IsBottom) (i : OIso (N.erase A.cross).o (N'.erase A'.cross).o)
    (hi : A.mark.map (fun d => (i.e d.1, d.2 + i.r d.1)) = A'.mark) (c : N.M.C)
    (hc : c ∉ A.cross) (x : Bool) :
    ((P.a ^ ((N.M.smooth c x).swU - N.M.swU) : Rˣ) : R) * P.norm (N.M.smooth c x) =
      ((P.a ^ ((N'.M.smooth (i.e ⟨c, hc⟩).1 x).swU - N'.M.swU) : Rˣ) : R) *
        P.norm (N'.M.smooth (i.e ⟨c, hc⟩).1 x) := by
  by_cases hx : x = decide (N.M.sign N.o c = -1)
  · exact smooth_term_bot_or P ih N N' hN hN' hP hP' A A' hA hA' i hi c hc _ rfl x hx
  have hx' : x = !decide (N.M.sign N.o c = -1) := by
    revert hx; cases x <;> cases decide (N.M.sign N.o c = -1) <;> simp
  by_cases hs : N.Self c
  · subst hx'
    set c' : N'.M.C := (i.e ⟨c, hc⟩).1 with hc'
    have hl : ∀ y, (N.M.smooth c y).card < n := fun y =>
      lt_of_lt_of_le (ArcRepl.card_smooth_lt N.M c y) hN
    have hl' : ∀ y, (N'.M.smooth c' y).card < n := fun y =>
      lt_of_lt_of_le (ArcRepl.card_smooth_lt N'.M c' y) hN'
    obtain ⟨o₁, o₁', hw, hd⟩ := other_smooth_bot N N' hP hP' A A' hA hA' i hi c hc hs
    rw [swU_eq N, swU_eq N', show (N.M.smooth c _).swU = (⟨_, o₁⟩ : OCode).sw from
      (sw_eq_swU _ o₁).symm, show (N'.M.smooth c' _).swU = (⟨_, o₁'⟩ : OCode).sw from
      (sw_eq_swU _ o₁').symm, hw]
    congr 1
    exact norm_of_botData P ih ⟨_, o₁⟩ ⟨_, o₁'⟩ (hl _) (hl' _)
      (Params.P3.planar_smooth_code _ _ _ hP) (Params.P3.planar_smooth_code _ _ _ hP') hd
  · obtain ⟨o₁, o₁', i₁, he, hi₁, hag, hag', hsg₁⟩ := rev_data N N' A A' i hi c hc hs
    exact smooth_term_bot_or P ih ⟨N.M, o₁⟩ ⟨N'.M, o₁'⟩ hN hN' hP hP' ⟨A.start, A.len⟩
      ⟨A'.start, A'.len⟩ (bot_of_agree hA o₁ hag) (bot_of_agree hA' o₁' hag') i₁ hi₁ c hc _
      he.symm x (hx'.trans hsg₁.symm)

open Params Params.P4B in
/-- Bottom arc replacement up to level `n`, for oriented arc data. -/
theorem bot_oriented {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) (hP : N.M.Planar) (hP' : N'.M.Planar) (A : N.Arc) (A' : N'.Arc)
    (hA : A.IsBottom) (hA' : A'.IsBottom) (hr : N.ArcRel N' A A') :
    P.norm N.M = P.norm N'.M := by
  let Q : ℕ → OCode → OCode → Prop := fun k N N' => N.M.Planar ∧ N'.M.Planar ∧
    N.card ≤ n ∧ N'.card ≤ n ∧ ∃ (A : N.Arc) (A' : N'.Arc), A.IsBottom ∧ A'.IsBottom ∧
      N.ArcRel N' A A' ∧ ∃ b, N.Valid b ∧ ArcLast A b ∧ nbad A b ≤ k
  obtain ⟨b, hb, hl⟩ := arcLast_exists N A hA.1
  refine norm_eq_of_steps P Q ?_ (nbad A b) N N'
    ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hl, le_rfl⟩
  rintro k N N' ⟨hP, hP', hN, hN', A, A', hA, hA', hr, b, hb, hl, hk⟩
  by_cases h0 : nbad A b = 0
  · left
    obtain ⟨b', hb', hl', h0'⟩ := arcRel_base N N' A A' hA hA' hr b hb hl
    obtain ⟨i, -⟩ := hr
    refine ⟨value_desc P ih hind N hN hP b hb (desc_of_nbad N A hA b hb hl h0),
      value_desc P ih hind N' hN' hP' b' hb' (desc_of_nbad N' A' hA' b' hb' hl' (h0' ▸ h0)),
      ?_⟩
    rw [← ncomp_erase N A.cross, ← ncomp_erase N' A'.cross]
    exact ncomp_oiso _ _ i
  · right
    obtain ⟨i, hi⟩ := hr
    obtain ⟨g, hg, hgb⟩ := exists_bad N A b (by omega)
    set g' : N'.M.C := (i.e (⟨g, hg⟩ : {c // c ∉ A.cross})).1 with hg'
    obtain ⟨hr', hsg, hself⟩ := bot_switch N N' A A' hA hA' i hi g hg g' hg'
    have hA'g : g' ∉ A'.cross := (i.e (⟨g, hg⟩ : {c // c ∉ A.cross})).2
    have hcount := swArc_nbad N g A hg b hgb
    refine ⟨g, g', ⟨nbad (swArc N g A) (N.bswitch b g), by omega, planar_switch N g hP,
      planar_switch N' g' hP', hN, hN', swArc N g A, swArc N' g' A', swArc_bottom N g A hA hg,
      swArc_bottom N' g' A' hA' hA'g, hr', _, valid_bswitch N b g hb, swArc_last N g A b hl,
      le_rfl⟩, skein_le P ih hsw hind N hN hP g, skein_le P ih hsw hind N' hN' hP' g', ?_,
      smooth_term_bot P ih N N' hN hN' hP hP' A A' hA hA' i hi g hg⟩
    change (N.switch g).M.swU - N.M.swU = (N'.switch g').M.swU - N'.M.swU
    rw [swU_eq, swU_eq, swU_eq, swU_eq]
    exact sw_switch_eq N N' g g' hsg hself

end ArcRepl

open ArcRepl in
/-- Top arc replacement up to level `n`. -/
theorem top_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) : P.TopPair N N' := by
  intro hP hP' A A' hA hA' hr
  obtain ⟨o, B, hB, hrB⟩ := reorient_top hA hA' hr
  exact top_oriented P ih hsw hind N ⟨N'.M, o⟩ hN hN' hP hP' A B hA hB hrB

open ArcRepl in
/-- Bottom arc replacement up to level `n`. -/
theorem bot_step {n : ℕ} (ih : P.IH n) (hsw : ∀ t : OCode, t.card = n → P.SwitchAt t)
    (hind : ∀ M : LinkCode, M.card = n → P.IndepAt M) (N N' : OCode) (hN : N.card ≤ n)
    (hN' : N'.card ≤ n) : P.BotPair N N' := by
  intro hP hP' A A' hA hA' hr
  obtain ⟨o, B, hB, hrB⟩ := reorient_bot hA hA' hr
  exact bot_oriented P ih hsw hind N ⟨N'.M, o⟩ hN hN' hP hP' A B hA hB hrB

end KParams

end Khovanov.Code
