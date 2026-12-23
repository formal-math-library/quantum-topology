import Canon.Other.Proofs.Lemmas.Skein.BandModel.TurnCircle
import Canon.Other.Proofs.Lemmas.Skein.BandModel.TurnHomotopy
import Canon.Other.Proofs.Lemmas.Skein.Bullock.CycleSplice
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.TurnState

/-!
# Pulling a turn out of a crossingless diagram

A turn of a crossingless diagram whose far ends lie on two chords is pulled through its band: the
five pieces from the first chord through the turn to the second are homotopic to the one chord that
joins their far ends, so the skein changes by a scalar only. With the case of a small circle this
gives the rule for turns.
-/

noncomputable section

open Set Filter Function Canon.ChordCalculus
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BandModel

open BandData IsShadowFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {G : BandData F} (R : Type*) [CommRing R] (A : Rˣ)
  {l m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

/-- Crossingless diagrams with the same ports and mates have the same skein. -/
theorem diagramSkein_eq_of_isCrossingless (hG : IsBandGraph o G) (hl : IsState G.sideDisc l)
    (hm : IsState G.sideDisc m) (hcl : IsCrossingless G.sidePos l)
    (hcm : IsCrossingless G.sidePos m) (he : ∀ p, p ∈ ends l ↔ p ∈ ends m)
    (hmate : mate l = mate m) : diagramSkein o R A G l = diagramSkein o R A G m := by
  obtain ⟨κ, hΛ, hΛ'⟩ := ((hG.eventually_isAdmissible_flatLayout hl hcl (ρ := fun _ => 1)
    fun _ _ => one_pos).and (hG.eventually_isAdmissible_flatLayout hm hcm (ρ := fun _ => 1)
      fun _ _ => one_pos)).exists
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hΛ
  rw [diagramSkein_eq o R A hG hl hΛ hL,
    diagramSkein_eq o R A hG hm hΛ' (hL.trans (supportSet_congr he hmate))]

/-- A crossingless diagram with a turn has the skein of the diagram with the turn pulled out times
a scalar, when a direction starts at the first port of the turn. -/
theorem exists_diagramSkein_turn_join_of_start (hE : Module.finrank ℝ E = 2) (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc l) (hm : IsState G.sideDisc m) (hcl : IsCrossingless G.sidePos l)
    (hcm : IsCrossingless G.sidePos m) {a b x y : Port (Fin G.numEdges)} (hab : side a = side b)
    (hinner : ∀ q ∈ ends l, ¬Between (key G.sidePos a, key G.sidePos b) (key G.sidePos q))
    (hnd : [a, b, partner a, partner b, x, y].Nodup) (hx : x ∈ ends l) (ha : a ∈ ends l)
    (hmab : mate l a = b) (hmx : mate l x = partner a) (hmy : mate l (partner b) = y)
    (hxy : mate m x = y)
    (hends : ∀ p, p ∈ ends m ↔
      p ∈ ends l ∧ p ≠ a ∧ p ≠ b ∧ p ≠ partner a ∧ p ≠ partner b)
    (hmate : ∀ p ∈ ends m, p ≠ x → p ≠ y → mate m p = mate l p)
    {S : Set (Port (Fin G.numEdges))} (hS : ∀ p ∈ S, p ∈ ends l)
    (hSm : ∀ p ∈ ends l, p ∈ S ↔ mate l p ∉ S) (hSp : ∀ p ∈ S, partner (mate l p) ∈ S)
    (haS : a ∈ S) :
    ∃ u : R, diagramSkein o R A G l = u • diagramSkein o R A G m := by
  classical
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  obtain ⟨⟨nab, naa, nab', nax, nay⟩, ⟨nba, nbb, nbx, nby⟩, ⟨naab, naax, naay⟩, ⟨nbbx, nbby⟩,
    nxy⟩ := hnd'
  have hbe : b ∈ ends l := hmab ▸ (hl.mate_spec ha).1
  have hpb : partner b ∈ ends l := hl.partner_mem b hbe
  have hye : y ∈ ends l := hmy ▸ (hl.mate_spec hpb).1
  have hxm : x ∈ ends m := (hends x).2 ⟨hx, Ne.symm nax, Ne.symm nbx, Ne.symm naax, Ne.symm nbbx⟩
  have hym : y ∈ ends m := (hends y).2 ⟨hye, Ne.symm nay, Ne.symm nby, Ne.symm naay, Ne.symm nbby⟩
  have hpp : ∀ p : Port (Fin G.numEdges), partner (partner p) = p := fun p => by simp [partner]
  have hmyx : mate m y = x := hxy ▸ (hm.mate_spec hxm).2.1
  have hmly : mate l y = partner b := hmy ▸ (hl.mate_spec hpb).2.1
  have hmlb : mate l b = a := hmab ▸ (hl.mate_spec ha).2.1
  have hmla : mate l (partner a) = x := hmx ▸ (hl.mate_spec hx).2.1
  -- the direction at the six ports
  have hbS : b ∉ S := hmab ▸ (hSm a ha).1 haS
  have hpbS : partner b ∈ S := hmab ▸ hSp a haS
  have hxS : x ∈ S := by
    have hfin : Finite S := ((List.finite_toSet (ends l)).subset hS).to_subtype
    obtain ⟨⟨⟨q, hq⟩, c⟩, he⟩ := (bijective_pieceSucc (G := G) hl hS hSp).2 (⟨a, haS⟩, false)
    cases c <;> simp [pieceSucc] at he
    have hm' : mate l q = partner a := by rw [← he, hpp]
    rw [← hmla, ← hm', (hl.mate_spec (hS q hq)).2.1]
    exact hq
  have hyS : y ∉ S := hmy ▸ (hSm _ hpb).1 hpbS
  have haaS : partner a ∉ S := hmx ▸ (hSm x hx).1 hxS
  -- the direction of the new diagram
  set S' : Set (Port (Fin G.numEdges)) := S \ {a, partner b}
  have hS'S : ∀ {p}, p ∈ S' → p ∈ S ∧ p ≠ a ∧ p ≠ partner b := fun {p} h =>
    ⟨h.1, fun e => h.2 (.inl e), fun e => h.2 (.inr e)⟩
  have hS'mem : ∀ {p}, p ∈ S → p ≠ a → p ≠ partner b → p ∈ S' := fun h h₁ h₂ =>
    ⟨h, by simp [h₁, h₂]⟩
  have hS'e : ∀ p ∈ S', p ∈ ends m := fun p hp => by
    obtain ⟨h, h₁, h₂⟩ := hS'S hp
    exact (hends p).2 ⟨hS p h, h₁, fun e => hbS (e ▸ h), fun e => haaS (e ▸ h), h₂⟩
  have hmate' : ∀ p ∈ ends m, p ≠ x → p ≠ y →
      mate m p = mate l p ∧ mate l p ≠ x ∧ mate l p ≠ y := by
    intro p hp h₁ h₂
    obtain ⟨hpe, -, -, n₁, n₂⟩ := (hends p).1 hp
    refine ⟨hmate p hp h₁ h₂, fun e => n₁ ?_, fun e => n₂ ?_⟩
    · rw [← (hl.mate_spec hpe).2.1, e, hmx]
    · rw [← (hl.mate_spec hpe).2.1, e, hmly]
  have hS'm : ∀ p ∈ ends m, p ∈ S' ↔ mate m p ∉ S' := by
    intro p hp
    obtain ⟨hpe, n₁, n₂, n₃, n₄⟩ := (hends p).1 hp
    by_cases h₁ : p = x
    · subst h₁
      rw [hxy]
      exact iff_of_true (hS'mem hxS n₁ n₄) fun h => hyS (hS'S h).1
    by_cases h₂ : p = y
    · subst h₂
      rw [hmyx]
      exact iff_of_false (fun h => hyS (hS'S h).1) fun h =>
        h (hS'mem hxS (Ne.symm nax) (Ne.symm nbbx))
    obtain ⟨e, -, -⟩ := hmate' p hp h₁ h₂
    obtain ⟨-, m₁, -, -, m₄⟩ := (hends _).1 (hm.mate_spec hp).1
    rw [e] at m₁ m₄ ⊢
    exact ⟨fun h h' => (hSm p hpe).1 (hS'S h).1 (hS'S h').1,
      fun h => hS'mem ((hSm p hpe).2 fun h' => h (hS'mem h' m₁ m₄)) n₁ n₄⟩
  have hS'p : ∀ p ∈ S', partner (mate m p) ∈ S' := by
    intro p hp
    have hpm := hS'e p hp
    obtain ⟨hpS, -, -⟩ := hS'S hp
    by_cases h₁ : p = x
    · subst h₁
      rw [hxy, ← hmy]
      refine hS'mem (hSp _ hpbS) (fun e => naay ?_) fun e => nby ?_ <;> rw [hmy] at e
      · rw [← e, hpp]
      · rw [← hpp b, ← e, hpp]
    have h₂ : p ≠ y := fun e => hyS (e ▸ hpS)
    obtain ⟨e, -, -⟩ := hmate' p hpm h₁ h₂
    obtain ⟨-, -, n₂, n₃, -⟩ := (hends _).1 (hm.mate_spec hpm).1
    rw [e] at n₂ n₃ ⊢
    refine hS'mem (hSp p hpS) (fun h => n₃ ?_) fun h => n₂ ?_
    · rw [← h, hpp]
    · rw [← hpp (mate l p), h, hpp]
  -- the two layouts
  have hr := hG.isAdmissible_rankLayout hl
  set Λr := G.rankLayout l
  let dist' : Port (Fin G.numEdges) → Port (Fin G.numEdges) → ℝ := fun p q =>
    ‖G.foot Λr q - G.foot Λr p‖
  let ρ : Port (Fin G.numEdges) → ℝ := fun p =>
    if p = x ∨ p = y then dist' p (mate l p) / dist' p (mate m p) else 1
  have hd : ∀ {n}, IsState G.sideDisc n → ∀ p ∈ ends n, 0 < dist' p (mate n p) := by
    intro n hn p hp
    have hne := ((hG.isAdmissible_rankLayout hn).chordData hn hG hp).ne
    exact norm_pos_iff.2 (sub_ne_zero.2 fun h => hne h.symm)
  have hρ : ∀ p ∈ ends m, 0 < ρ p := by
    intro p hp
    simp only [ρ]
    split_ifs with h
    · exact div_pos (hd hl p ((hends p).1 hp).1) (hd hm p hp)
    · exact one_pos
  obtain ⟨κ, hΛ, hΛ'⟩ := ((hG.eventually_isAdmissible_flatLayout hl hcl (ρ := fun _ => 1)
    fun _ _ => one_pos).and (hG.eventually_isAdmissible_flatLayout hm hcm hρ)).exists
  set Λ := G.flatLayout (κ • fun _ => (1 : ℝ))
  set Λ' := G.flatLayout (κ • ρ)
  have hspeed : ∀ p ∈ ends m, G.speed Λ' m p = G.speed Λ l p := by
    intro p hp
    show κ * ρ p * dist' p (mate m p) = κ * 1 * dist' p (mate l p)
    simp only [ρ]
    split_ifs with h
    · have := (hd hm p hp).ne'
      field_simp
    · rw [not_or] at h
      rw [(hmate' p hp h.1 h.2).1]
  -- the two families of pieces
  have hfin : Finite S := ((List.finite_toSet (ends l)).subset hS).to_subtype
  have hfin' : Finite S' := ((List.finite_toSet (ends m)).subset hS'e).to_subtype
  set succ : Equiv.Perm (S × Bool) :=
    Equiv.ofBijective (G.pieceSucc l S hSp) (bijective_pieceSucc hl hS hSp)
  set succ' : Equiv.Perm (S' × Bool) :=
    Equiv.ofBijective (G.pieceSucc m S' hS'p) (bijective_pieceSucc hm hS'e hS'p)
  set P : S × Bool → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun w t => G.piece I Λ l S w t.2
  set P' : S' × Bool → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun w t => G.piece I Λ' m S' w t.2
  have hP : IsShadowFamily succ P := hΛ.isShadowFamily hG hl hcl hS hSm hSp fun _ => rfl
  have hP' : IsShadowFamily succ' P' := hΛ'.isShadowFamily hG hm hcm hS'e hS'm hS'p fun _ => rfl
  have hxS' : x ∈ S' := hS'mem hxS (Ne.symm nax) (Ne.symm nbbx)
  let z : S' × Bool := (⟨x, hxS'⟩, false)
  let φ : S' × Bool → S × Bool := fun w =>
    if w.1.1 = x ∧ w.2 = true then (⟨partner b, hpbS⟩, true) else (⟨w.1, w.1.2.1⟩, w.2)
  have hφ : ∀ w : S' × Bool, ¬(w.1.1 = x ∧ w.2 = true) → φ w = (⟨w.1, w.1.2.1⟩, w.2) := fun w h =>
    if_neg h
  have hφt : φ (⟨x, hxS'⟩, true) = (⟨partner b, hpbS⟩, true) := if_pos ⟨rfl, rfl⟩
  have hφz : φ z = (⟨x, hxS⟩, false) := hφ z (by simp [z])
  have s₁ : succ (φ z) = (⟨x, hxS⟩, true) := by simp [hφz, succ, pieceSucc]
  have s₂ : succ (⟨x, hxS⟩, true) = (⟨a, haS⟩, false) := by simp [succ, pieceSucc, hmx, hpp]
  have s₃ : succ (⟨a, haS⟩, false) = (⟨a, haS⟩, true) := by simp [succ, pieceSucc]
  have s₄ : succ (⟨a, haS⟩, true) = (⟨partner b, hpbS⟩, false) := by simp [succ, pieceSucc, hmab]
  have s₅ : succ (⟨partner b, hpbS⟩, false) = (⟨partner b, hpbS⟩, true) := by
    simp [succ, pieceSucc]
  have p₂ : (succ ^ 2) (φ z) = (⟨a, haS⟩, false) := by
    rw [pow_two, Equiv.Perm.mul_apply, s₁, s₂]
  have p₃ : (succ ^ 3) (φ z) = (⟨a, haS⟩, true) := by
    rw [pow_succ', Equiv.Perm.mul_apply, p₂, s₃]
  have p₄ : (succ ^ 4) (φ z) = (⟨partner b, hpbS⟩, false) := by
    rw [pow_succ', Equiv.Perm.mul_apply, p₃, s₄]
  have z₁ : succ' z = (⟨x, hxS'⟩, true) := by simp [z, succ', pieceSucc]
  have hsplice : IsSplice succ succ' P P' φ z 4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟨p, hp⟩, c⟩ ⟨⟨q, hq⟩, d⟩ h
      simp only [φ] at h
      split_ifs at h with h₁ h₂ h₂ <;> simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      · obtain ⟨rfl, rfl⟩ := h₁
        obtain ⟨rfl, rfl⟩ := h₂
        rfl
      · exact absurd h.1.symm (hS'S hq).2.2
      · exact absurd h.1 (hS'S hp).2.2
      · obtain ⟨rfl, rfl⟩ := h
        rfl
    · rintro ⟨⟨p, hp⟩, c⟩ hne
      obtain ⟨hpS, -, -⟩ := hS'S hp
      by_cases hpx : p = x
      · subst hpx
        cases c
        · exact absurd rfl hne
        · rw [hφt, hφ (succ' _) (by simp [succ', pieceSucc])]
          simp [succ, succ', pieceSucc, hmy, hxy]
      · have e := (hmate' p (hS'e p hp) hpx fun e => hyS (e ▸ hpS)).1
        rw [hφ _ (by simp [hpx])]
        cases c
        · rw [hφ (succ' _) (by simp [succ', pieceSucc, hpx])]
          simp [succ, succ', pieceSucc]
        · rw [hφ (succ' _) (by simp [succ', pieceSucc])]
          simp [succ, succ', pieceSucc, e]
    · rw [pow_succ', Equiv.Perm.mul_apply, p₄, s₅, z₁, hφt]
    · rintro ⟨⟨p, hp⟩, c⟩
      constructor
      · intro hout
        have key : (p = x ∧ c = true) ∨ p = a ∨ (p = partner b ∧ c = false) := by
          by_contra hk
          simp only [not_or] at hk
          refine hout ?_
          by_cases hb : p = partner b
          · subst hb
            cases c
            · exact absurd ⟨rfl, rfl⟩ hk.2.2
            · exact ⟨_, hφt⟩
          · exact ⟨(⟨p, hS'mem hp hk.2.1 hb⟩, c), hφ _ hk.1⟩
        rcases key with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩
        · exact ⟨1, one_pos, by norm_num, by rw [pow_one, s₁]⟩
        · cases c
          · exact ⟨2, two_pos, by norm_num, p₂.symm⟩
          · exact ⟨3, by norm_num, by norm_num, p₃.symm⟩
        · exact ⟨4, by norm_num, le_rfl, p₄.symm⟩
      · rintro ⟨i, h₁, h₂, e⟩ ⟨w, hw⟩
        simp only [φ] at hw
        interval_cases i <;> simp only [pow_one, s₁, p₂, p₃, p₄] at e <;> rw [e] at hw <;>
          split_ifs at hw with h <;> simp only [Prod.mk.injEq, Subtype.mk.injEq] at hw
        all_goals first
          | exact nbbx hw.1
          | exact nab' hw.1.symm
          | exact (hS'S w.1.2).2.1 hw.1
          | exact (hS'S w.1.2).2.2 hw.1
          | exact h ⟨hw.1, hw.2⟩
          | exact Bool.noConfusion hw.2
    · rw [z₁]
      simp [z]
    · rintro ⟨⟨p, hp⟩, c⟩ hne τ -
      obtain ⟨hpS, -, -⟩ := hS'S hp
      have hpm := hS'e p hp
      by_cases hpx : p = x
      · subst hpx
        cases c
        · exact absurd rfl hne
        · rw [hφt]
          simp only [P, P', piece, if_true, hxy, hmy]
          rw [strandPoint_congr (Λ' := Λ') (Λ := Λ) (l := l) rfl rfl rfl fun c =>
            hspeed _ (G.mem_both hm hym c)]
      · obtain ⟨e, e₁, e₂⟩ := hmate' p hpm hpx fun e => hyS (e ▸ hpS)
        rw [hφ _ (by simp [hpx])]
        cases c <;> simp only [P, P', piece, Bool.false_eq_true, if_false, if_true, e]
        · rw [chordPoint_congr (Λ' := Λ') (Λ := Λ) rfl rfl rfl rfl e]
          · have : p ≠ y := fun h => hyS (h ▸ hpS)
            simp [Λ, Λ', flatLayout, ρ, hpx, this]
          · simp [Λ, Λ', flatLayout, ρ, e₁, e₂]
        · have hq := e ▸ (hm.mate_spec hpm).1
          rw [strandPoint_congr (Λ' := Λ') (Λ := Λ) (l := l) rfl rfl rfl fun c =>
            hspeed _ (G.mem_both hm hq c)]
  -- the homotopy over the five pieces
  obtain ⟨τ₀, hτ₀, T, hT, hT01, hTends, havoid⟩ := exists_turnHomotopy (I := I) hG hΛ hl hΛ' hm
    ha hx hxm hab hmab hmx hmy hxy hnd hinner rfl (hspeed x hxm) (hspeed y hym)
  have hpath : ∀ (i : ℕ) τ, τ ∈ Icc (0 : ℝ) 1 →
      shadowPath succ P (φ z) (τ + i) = (P ((succ ^ i) (φ z)) (0, τ)).proj.1 := by
    intro i τ hτ
    rw [show (i : ℝ) = ((i : ℤ) : ℝ) by simp, shadowPath_add_intCast, zpow_natCast,
      hP.shadowPath_eq _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
  have hT0 : ∀ v ∈ Icc (0 : ℝ) 1, T (0, v) = shadowPath succ P (φ z) ((4 + 1) * v) := by
    intro v hv
    set i := min ⌊5 * v⌋₊ 4
    have hi : i ≤ 4 := min_le_right _ _
    have hτ : 5 * v - i ∈ Icc (0 : ℝ) 1 := by
      have h1 : (i : ℝ) ≤ 5 * v :=
        (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (by linarith [hv.1]))
      refine ⟨by linarith, ?_⟩
      rcases le_total ⌊5 * v⌋₊ 4 with hle | hle
      · rw [show i = ⌊5 * v⌋₊ from min_eq_left hle]
        linarith [Nat.lt_floor_add_one (5 * v)]
      · rw [show i = 4 from min_eq_right hle]
        push_cast
        linarith [hv.2]
    obtain ⟨t₀, t₁, t₂, t₃, t₄, -⟩ := hT01 _ hτ
    rw [show ((4 : ℝ) + 1) * v = 5 * v - i + i by ring, hpath i _ hτ,
      show ((0 : ℝ), v) = (0, (i + (5 * v - i)) / 5) by rw [add_sub_cancel]; ring_nf]
    interval_cases i
    · simpa [P, piece, hφz] using t₀
    · simpa [P, piece, s₁, hmx] using t₁
    · simpa [P, piece, p₂] using t₂
    · simpa [P, piece, p₃, hmab] using t₃
    · simpa [P, piece, p₄] using t₄
  obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hΛ
  obtain ⟨L', hL'⟩ := exists_link (I := I) hG hm hΛ'
  rw [diagramSkein_eq o R A hG hl hΛ hL, diagramSkein_eq o R A hG hm hΛ' hL']
  refine hsplice.exists_mk_eq_smul hE o R A hP hP' hτ₀ T hT (fun v hv => ?_) (fun v hv => ?_)
    (fun s hs => ?_) (fun s hs => ?_) (fun t ht => ?_)
    (hL.trans (hΛ.iUnion_piece hl hS hSm hSp).symm)
    (hL'.trans (hΛ'.iUnion_piece hm hS'e hS'm hS'p).symm)
  · simpa using hT0 v hv
  · rw [hP'.shadowPath_eq _ ⟨by linarith [hv.1], by linarith [hv.2]⟩, (hT01 v hv).2.2.2.2.2]
    rfl
  · rw [(hTends s hs).1, hP.shadowPath_eq _ ⟨by norm_num, by norm_num⟩]
    simp [P, piece, hφz]
  · rw [(hTends s hs).2, show (((4 : ℕ) : ℝ) + 1) = 1 + ((4 : ℕ) : ℝ) by ring,
      hpath 4 1 ⟨zero_le_one, le_rfl⟩, p₄]
    simp [P, piece]
  · rw [z₁, hφt]
    simpa [P, piece, hmy] using havoid t ht

/-- A crossingless diagram with a turn has the skein of the diagram with the turn pulled out times
a scalar. -/
theorem exists_diagramSkein_turn_join (hE : Module.finrank ℝ E = 2) (hG : IsBandGraph o G)
    (hl : IsState G.sideDisc l) (hm : IsState G.sideDisc m) (hcl : IsCrossingless G.sidePos l)
    (hcm : IsCrossingless G.sidePos m) {a b x y : Port (Fin G.numEdges)} (hab : side a = side b)
    (hinner : ∀ q ∈ ends l, ¬Between (key G.sidePos a, key G.sidePos b) (key G.sidePos q))
    (hnd : [a, b, partner a, partner b, x, y].Nodup) (hx : x ∈ ends l) (ha : a ∈ ends l)
    (hmab : mate l a = b) (hmx : mate l x = partner a) (hmy : mate l (partner b) = y)
    (hxy : mate m x = y)
    (hends : ∀ p, p ∈ ends m ↔
      p ∈ ends l ∧ p ≠ a ∧ p ≠ b ∧ p ≠ partner a ∧ p ≠ partner b)
    (hmate : ∀ p ∈ ends m, p ≠ x → p ≠ y → mate m p = mate l p) :
    ∃ u : R, diagramSkein o R A G l = u • diagramSkein o R A G m := by
  obtain ⟨S, hS, hSm, hSp⟩ := hl.exists_starts
  by_cases haS : a ∈ S
  · exact exists_diagramSkein_turn_join_of_start R A hE hG hl hm hcl hcm hab hinner hnd hx ha
      hmab hmx hmy hxy hends hmate hS hSm hSp haS
  have hb : b ∈ ends l := hmab ▸ (hl.mate_spec ha).1
  have hpb := hl.partner_mem b hb
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  have hxm : x ∈ ends m := (hends x).2 ⟨hx, Ne.symm hnd'.1.2.2.2.1, Ne.symm hnd'.2.1.2.2.1,
    Ne.symm hnd'.2.2.1.2.1, Ne.symm hnd'.2.2.2.1.1⟩
  refine exists_diagramSkein_turn_join_of_start R A hE hG hl hm hcl hcm hab.symm
    (fun q hq h => hinner q hq (Or.symm h)) ?_ (hmy ▸ (hl.mate_spec hpb).1) hb
    (hmab ▸ (hl.mate_spec ha).2.1) (hmy ▸ (hl.mate_spec hpb).2.1) (hmx ▸ (hl.mate_spec hx).2.1)
    (hxy ▸ (hm.mate_spec hxm).2.1)
    (fun p => (hends p).trans (by tauto)) (fun p hp h₁ h₂ => hmate p hp h₂ h₁) hS hSm hSp
    (by_contra fun h => haS ((hSm a ha).2 (hmab.symm ▸ h)))
  exact ((List.Perm.swap _ _ _).trans (((((List.Perm.swap y x []).cons _).cons _).trans
    (List.Perm.swap _ _ _)).cons _ |>.cons _)).nodup_iff.1 hnd

/-- A turn of a crossingless diagram can be taken out, leaving a smaller diagram and a scalar. -/
theorem IsBandGraph.exists_diagramSkein_turn (hE : Module.finrank ℝ E = 2) (hG : IsBandGraph o G)
    {a b : Port (Fin G.numEdges)} {rest : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    (hl : IsState G.sideDisc ((a, b) :: rest)) (hab : side a = side b)
    (hinner : ∀ q ∈ ends ((a, b) :: rest),
      ¬Between (key G.sidePos a, key G.sidePos b) (key G.sidePos q))
    (hcl : IsCrossingless G.sidePos ((a, b) :: rest)) :
    ∃ l', IsState G.sideDisc l' ∧ l'.length < rest.length + 1 ∧
      (∀ p ∈ ends l', p ∈ ends ((a, b) :: rest)) ∧
      (∀ cut, cutCount cut l' ≤ cutCount cut ((a, b) :: rest)) ∧
      ∃ u : R, diagramSkein o R A G ((a, b) :: rest) = u • diagramSkein o R A G l' := by
  have perm : ∀ {l'}, List.Perm ((a, b) :: rest) l' →
      IsState G.sideDisc l' ∧ IsCrossingless G.sidePos l' ∧
        diagramSkein o R A G ((a, b) :: rest) = diagramSkein o R A G l' := fun {l'} hp => by
    have hcl' : IsCrossingless G.sidePos l' := fun u hu v hv =>
      hcl u (hp.mem_iff.2 hu) v (hp.mem_iff.2 hv)
    exact ⟨hl.perm hp, hcl', diagramSkein_eq_of_isCrossingless R A hG hl (hl.perm hp) hcl hcl'
      (fun p => (ends_perm hp).mem_iff) (mate_congr fun p q => by simp [hp.mem_iff])⟩
  by_cases h : mate rest (partner a) = partner b
  · obtain ⟨c, r, hp, hc, hr, -, hcut⟩ := hl.drop_turn_circle hab hcl h
    obtain ⟨hl', hcl', e⟩ := perm (hp.cons (a, b))
    obtain ⟨u, hu⟩ := exists_diagramSkein_turn_circle hE R A hG hl' hr hc hab hcl'
    refine ⟨r, hr, by simp [hp.length_eq], fun p hp' => ?_, hcut, u, e.trans hu⟩
    exact (ends_perm (hp.cons (a, b))).mem_iff.2 (by simp [hp'])
  · obtain ⟨r, hnd, ⟨c, d, hp, hc, hd⟩, hm, hcm, hcut⟩ :=
      hl.join_turn hG.sidePos_injective hab hinner hcl h
    set x := mate rest (partner a)
    set y := mate rest (partner b)
    obtain ⟨hl', hcl', e⟩ := perm (hp.cons (a, b))
    have hperm : (ends ((a, b) :: c :: d :: r)).Perm
        (a :: b :: partner a :: partner b :: x :: y :: ends r) := by
      refine List.perm_iff_count.2 fun p => ?_
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp [List.count_cons] <;> omega
    have hmem : ∀ p, p ∈ ends ((a, b) :: c :: d :: r) ↔
        p = a ∨ p = b ∨ p = partner a ∨ p = partner b ∨ p = x ∨ p = y ∨ p ∈ ends r := fun p => by
      rw [hperm.mem_iff]
      simp only [List.mem_cons]
    have hsub : ∀ p ∈ ends ((x, y) :: r), p ∈ ends ((a, b) :: c :: d :: r) := fun p hp' => by
      simp only [ends_cons, List.mem_cons] at hp'
      exact (hmem p).2 (by tauto)
    obtain ⟨hma, -⟩ := mate_of_mem hl'.nodup (c := (a, b)) (by simp)
    obtain ⟨hc₁, hc₂⟩ := mate_of_mem hl'.nodup (c := c) (by simp)
    obtain ⟨hd₁, hd₂⟩ := mate_of_mem hl'.nodup (c := d) (by simp)
    have hx : mate ((a, b) :: c :: d :: r) x = partner a := by
      rcases hc with rfl | rfl <;> assumption
    have hy : mate ((a, b) :: c :: d :: r) (partner b) = y := by
      rcases hd with rfl | rfl <;> assumption
    have hout : ∀ p ∈ [a, b, partner a, partner b], p ∉ ends ((x, y) :: r) := by
      intro p hp' hp''
      have hn := hperm.nodup_iff.1 hl'.nodup
      have := List.nodup_append.1
        (show ([a, b, partner a, partner b] ++ (x :: y :: ends r)).Nodup by simpa using hn)
      exact this.2.2 p hp' p (by simpa using hp'') rfl
    obtain ⟨u, hu⟩ := exists_diagramSkein_turn_join R A hE hG hl' hm hcl' hcm hab
      (fun q hq => hinner q ((ends_perm (hp.cons (a, b))).mem_iff.2 hq)) hnd
      ((hmem x).2 (by simp)) ((hmem a).2 (by simp)) hma hx hy
      (mate_of_mem hm.nodup (c := (x, y)) (by simp)).1
      (fun p => ⟨fun h' => ⟨hsub p h', fun e => hout p (by simp [e]) h',
          fun e => hout p (by simp [e]) h', fun e => hout p (by simp [e]) h',
          fun e => hout p (by simp [e]) h'⟩, fun ⟨h', n₁, n₂, n₃, n₄⟩ => by
        simp only [ends_cons, List.mem_cons]
        exact (((((hmem p).1 h').resolve_left n₁).resolve_left n₂).resolve_left n₃).resolve_left
          n₄⟩)
      fun p hp' h₁ h₂ => by
        have hp'' : p ∈ ends r := by
          simp only [ends_cons, List.mem_cons] at hp'
          tauto
        obtain ⟨z, hz, hzp⟩ := List.mem_flatMap.1 hp''
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
        obtain ⟨m₁, m₂⟩ := mate_of_mem hm.nodup (List.mem_cons_of_mem (x, y) hz)
        obtain ⟨l₁, l₂⟩ := mate_of_mem hl'.nodup
          (show z ∈ (a, b) :: c :: d :: r by simp [hz])
        rcases hzp with rfl | rfl
        exacts [m₁.trans l₁.symm, m₂.trans l₂.symm]
    refine ⟨(x, y) :: r, hm, by simp [hp.length_eq], fun p hp' => ?_, hcut, u, e.trans hu⟩
    exact (ends_perm (hp.cons (a, b))).mem_iff.2 (hsub p hp')

end Canon.Skein.BandModel

end
