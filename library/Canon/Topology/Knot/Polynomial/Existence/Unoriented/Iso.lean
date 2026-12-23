import Canon.Topology.Knot.Polynomial.Existence.Unoriented.Defs

namespace Khovanov.Code
open LinkCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

/-- The value is the value along the chosen orientation and its fixed base. -/
theorem value_eq_std (M : LinkCode) (h : Nonempty M.Orientation) :
    P.value M = P.valueAt ⟨M, h.some⟩ (OCode.stdBase _) := by
  unfold value valueAt
  generalize hn : M.card = n
  cases n with
  | zero =>
    simp only [valN, valStd, dif_pos h]
    change P.valueAtN _ _ _ M.card = P.valueAtN _ _ _ M.card
    rw [hn]; rfl
  | succ n =>
    simp only [valN, valStd, dif_pos h]
    change P.valueAtN _ _ _ M.card = P.valueAtN _ _ _ M.card
    rw [hn]
    exact valueAtN_congr P (P.valN n) P.value n
      (fun u hu => by show _ = P.valN u.card u; rw [hu]) _ _ _ hn

/-- One recursion step along a valid base. -/
theorem valueAt_bad (s : OCode) (b : s.Starts) (_hb : s.Valid b) (g : s.M.C)
    (hg : s.firstBad b = some g) :
    P.valueAt s b = P.κ * P.valueAt (s.switch g) (s.bswitch b g) + P.terms P.value s.M g := by
  have hlt := Params.P1.nbad_switch_lt s g b (Params.P1.firstBad_bad s b g hg)
  have hle := Params.P1.nbad_le s b
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
  unfold valueAt
  rw [hk, valueAtN.eq_2, hg]
  simp only
  rw [show (s.switch g).card = k + 1 from hk,
    valueAtN_stable P _ _ _ k (by omega) (k + 1) (by omega)]

/-- A descending base gives the stacked value. -/
theorem valueAt_desc (s : OCode) (b : s.Starts) (hb : s.Desc b) :
    P.valueAt s b = P.stacked s := by
  unfold valueAt
  rcases Nat.eq_zero_or_eq_succ_pred s.card with h | h <;> rw [h]
  · rfl
  · simp only [valueAtN, Params.P1.firstBad_desc s b hb]

/-- The fixed base is valid. -/
theorem stdBase_valid (s : OCode) : s.Valid s.stdBase :=
  Classical.epsilon_spec (Params.valid_exists s)

end KParams

end Khovanov.Code

namespace Khovanov.Code
open LinkCode OCode

namespace KParams
variable {R : Type*} [CommRing R] (P : KParams R)

namespace ArcRepl

/-- An orientation carried along an isomorphism. -/
def orient {M M' : LinkCode} (φ : Iso M M') (o : M.Orientation) : M'.Orientation where
  out d := o.out (φ.symm.leg d)
  opp c i := by
    rw [show ((c, i + 2) : M'.C × ZMod 4) = ((c, i).1, (c, i).2 + 2) from rfl,
      Iso.leg_add_two]
    exact o.opp _ _
  edge d := by rw [← Iso.α_leg]; exact o.edge _

/-- An isomorphism is oriented for the carried orientation. -/
def oisoOrient {M M' : LinkCode} (φ : Iso M M') (o : M.Orientation) : OIso o (orient φ o) where
  toIso := φ
  out_eq c i := by
    show o.out (φ.symm.leg (φ.e c, i + φ.r c)) = o.out (c, i)
    simp [Iso.leg, Iso.symm, add_assoc, φ.r_add_r]

theorem stacked_oiso {s t : OCode} (φ : OIso s.o t.o) : P.stacked t = P.stacked s := by
  unfold stacked
  rw [Params.P2.sw_oiso φ, Params.P2.ncomp_oiso φ]

theorem card_smooth_lt (M : LinkCode) (c : M.C) (b : Bool) : (M.smooth c b).card < M.card := by
  have hpos : 0 < M.card := Fintype.card_pos_iff.2 ⟨c⟩
  have : (M.smooth c b).card = M.card - 1 := LinkCode.card_smooth M c b
  omega

/-- The value along a base is carried by oriented isomorphisms, given invariance below. -/
theorem valueAtN_oiso {m : ℕ} (H : ∀ u v : LinkCode, u.card < m → u.Planar → v.Planar →
    Nonempty (Iso u v) → P.value u = P.value v) :
    ∀ (k : ℕ) (s t : OCode) (φ : OIso s.o t.o) (b : s.Starts), s.card = m → s.M.Planar →
      s.Valid b →
        P.valueAtN P.value s b k = P.valueAtN P.value t (b.map (Params.P2.oisoConj φ).L) k := by
  intro k
  induction k with
  | zero =>
    intro s t φ b _ _ _
    exact (stacked_oiso P φ).symm
  | succ k ih =>
    intro s t φ b hs hP hb
    simp only [valueAtN]
    rw [Params.P2.firstBad_oiso φ b hb]
    cases hg : s.firstBad b with
    | none => exact (stacked_oiso P φ).symm
    | some g =>
      simp only [Option.map_some]
      rw [Params.P2.bswitch_oiso, ← ih (s.switch g) (t.switch (φ.e g))
        (Params.P2.oisoSwitch φ g) (s.bswitch b g) hs (LinkCode.planar_switch _ _ hP)
        ((Params.P2.switchConj s g).valid_map b hb)]
      have hv : ∀ x, P.value (s.M.smooth g x) = P.value (t.M.smooth (φ.e g) x) := fun x =>
        H _ _ (hs ▸ card_smooth_lt s.M g x) (Params.P3.planar_smooth_code _ _ _ hP)
          (Params.P3.planar_smooth_code _ _ _ (φ.toIso.planar hP)) ⟨φ.toIso.smooth g x⟩
      rw [terms, terms, hv, hv]

theorem value_of_none (M : LinkCode) (h : ¬ Nonempty M.Orientation) : P.value M = 0 := by
  unfold value
  cases M.card <;> simp [valN, valStd, h]

end ArcRepl

open ArcRepl in
/-- Isomorphism invariance below level `n`. -/
theorem value_iso_lt {n : ℕ} (ih : P.IH n) (M M' : LinkCode) (hM : M.card < n)
    (hMP : M.Planar) (hM'P : M'.Planar) (e : Iso M M') : P.value M = P.value M' := by
  suffices H : ∀ m, m < n → ∀ M M' : LinkCode, M.card = m → M.Planar → M'.Planar →
      Nonempty (Iso M M') → P.value M = P.value M' from H _ hM M M' rfl hMP hM'P ⟨e⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro hm M M' hs hsP htP ⟨φ⟩
  by_cases h : Nonempty M.Orientation
  · let s : OCode := ⟨M, h.some⟩
    let t : OCode := ⟨M', orient φ h.some⟩
    let ψ : OIso s.o t.o := oisoOrient φ h.some
    have hb := stdBase_valid s
    have hc := (Params.P2.oisoConj ψ).card_eq
    rw [value_eq_std P M h, valueAt, valueAtN_oiso P (m := m)
      (fun u v hu hu' hv' huv => IH _ hu (by omega) u v rfl hu' hv' huv) s.card s t ψ _ hs hsP
      hb, ← ih.indep M' (by have : M'.card = m := hc.trans hs; omega) htP _ _
        ((Params.P2.oisoConj ψ).valid_map _ hb), valueAt, hc]
  · have h' : ¬ Nonempty M'.Orientation := fun ⟨o'⟩ => h ⟨orient φ.symm o'⟩
    rw [value_of_none P M h, value_of_none P M' h']

end KParams

end Khovanov.Code
