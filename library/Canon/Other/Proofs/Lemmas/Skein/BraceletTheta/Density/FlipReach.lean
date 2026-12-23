import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Density.Descent
import Canon.Other.Proofs.Skein.ChekhovFock.Seed

/-!
# Reaches after a flip

When the edge of a side is flipped, the exponent changes by the piecewise linear rule of mutation
and the reach of each outer side of the square moves by the part of that change which the side
carries. So the crossings with all other edges stay, and the new edge has the flipped crossings.

## Main results

* `Canon.TriangleGluing.IsFlip.exists_isFlipSides`
* `Canon.TriangleGluing.IsFlip.exists_isFanReach`
* `Canon.TriangleGluing.flipExponent_eq`
-/

noncomputable section

open Function

namespace Canon.TriangleGluing

variable {E F F' : Type*}

open scoped Classical in
/-- The mutated exponent at the edge `i`: the opposite there, and elsewhere the positive part of
`x i` is added once for each corner in which `i` follows the edge and the negative part once for
each corner in which it comes before. -/
def flipExponent (G : TriangleGluing E F) (i : E) (x : E → ℤ) (j : E) : ℤ :=
  if j = i then -x i
  else x j + G.cornerCount i j * max 0 (x i) + G.cornerCount j i * min 0 (x i)

variable (G : TriangleGluing E F) (G' : TriangleGluing E F')

/-- The sides of `G` are carried to those of the gluing `G'` flipped at the side `h`: the square of
`h` is cut along the other diagonal and the other faces are kept. -/
structure IsFlipSides (h : F × Fin 3) (σ : F × Fin 3 ≃ F' × Fin 3) : Prop where
  /-- The flipped side is interior. -/
  not_isBoundarySide : ¬G.IsBoundarySide h
  /-- Its two faces differ. -/
  fst_ne : (G.glueSide h).1 ≠ h.1
  /-- Each side keeps its edge. -/
  side_eq : ∀ s, G'.side (σ s).1 (σ s).2 = G.side s.1 s.2
  /-- The side after the new diagonal in the first new face. -/
  next_self : nextSide (σ h) = σ (prevSide (G.glueSide h))
  /-- The first new face has the new diagonal after the side following the old one. -/
  next_next : nextSide (σ (nextSide h)) = σ h
  /-- The sides of the second new face in their order. -/
  next_prev : nextSide (σ (prevSide h)) = σ (nextSide (G.glueSide h))
  /-- The side after the new diagonal in the second new face. -/
  next_glue : nextSide (σ (G.glueSide h)) = σ (prevSide h)
  /-- The second new face has the new diagonal after the side following the old one. -/
  next_next_glue : nextSide (σ (nextSide (G.glueSide h))) = σ (G.glueSide h)
  /-- The sides of the first new face in their order. -/
  next_prev_glue : nextSide (σ (prevSide (G.glueSide h))) = σ (nextSide h)
  /-- The other faces are kept. -/
  next_other : ∀ s, s.1 ≠ h.1 → s.1 ≠ (G.glueSide h).1 → nextSide (σ s) = σ (nextSide s)

variable {G G'} {x : E → ℤ} {ρ : F × Fin 3 → ℤ} {h : F × Fin 3}

open scoped Classical in
/-- The part of the change of exponent at the flip of the edge of `h` that a side carries. -/
def flipShift (G : TriangleGluing E F) (x : E → ℤ) (h s : F × Fin 3) : ℤ :=
  (if G.side (nextSide s).1 (nextSide s).2 = G.side h.1 h.2 then max 0 (x (G.side h.1 h.2)) else 0)
    + if G.side (prevSide s).1 (prevSide s).2 = G.side h.1 h.2 then min 0 (x (G.side h.1 h.2))
      else 0

lemma side_eq_side_iff {s : F × Fin 3} :
    G.side s.1 s.2 = G.side h.1 h.2 ↔ s = h ∨ s = G.glueSide h := by
  refine ⟨fun e => ?_, ?_⟩
  · by_cases hs : s = h
    · exact .inl hs
    · exact .inr (glueSide_eq_of_side_eq hs e).symm
  · rintro (rfl | rfl)
    exacts [rfl, side_glueSide h]

/-- Only the corners with the edge count in the mutated exponent of an interior edge. -/
lemma flipExponent_side [Finite F] {s : F × Fin 3} (hs : ¬G.IsBoundarySide s)
    (hne : G.side s.1 s.2 ≠ G.side h.1 h.2) :
    G.flipExponent (G.side h.1 h.2) x (G.side s.1 s.2) =
      x (G.side s.1 s.2) + G.flipShift x h s + G.flipShift x h (G.glueSide s) := by
  classical
  have hgs : G.glueSide s ≠ s := fun e => hs (glueSide_eq_self_iff.1 e)
  have hcount : ∀ (turn : F × Fin 3 → F × Fin 3),
      {p : F × Fin 3 | G.side (turn p).1 (turn p).2 = G.side h.1 h.2 ∧
        G.side p.1 p.2 = G.side s.1 s.2}.ncard =
      (if G.side (turn s).1 (turn s).2 = G.side h.1 h.2 then 1 else 0) +
        if G.side (turn (G.glueSide s)).1 (turn (G.glueSide s)).2 = G.side h.1 h.2
          then 1 else 0 := by
    intro turn
    have hset : {p : F × Fin 3 | G.side (turn p).1 (turn p).2 = G.side h.1 h.2 ∧
        G.side p.1 p.2 = G.side s.1 s.2} = ↑(({s, G.glueSide s} : Finset (F × Fin 3)).filter
          fun p => G.side (turn p).1 (turn p).2 = G.side h.1 h.2) := by
      ext p
      simp only [side_eq_side_iff (s := p) (h := s), Finset.coe_filter, Finset.mem_insert,
        Finset.mem_singleton, Set.mem_ofPred_eq]
      exact and_comm
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_pair hgs.symm]
  have h₁ : G.cornerCount (G.side h.1 h.2) (G.side s.1 s.2) = _ := hcount nextSide
  have h₂ : G.cornerCount (G.side s.1 s.2) (G.side h.1 h.2) = _ :=
    (Set.ncard_congr (t := {p : F × Fin 3 | G.side (prevSide p).1 (prevSide p).2 = G.side h.1 h.2 ∧
        G.side p.1 p.2 = G.side s.1 s.2}) (fun p _ => nextSide p)
      (fun p hp => ⟨by simpa [prevSide_nextSide] using hp.2, hp.1⟩)
      (fun p q _ _ e => by simpa using congrArg prevSide e)
      fun p hp => ⟨prevSide p, show _ ∧ _ from ⟨(congrArg (fun q : F × Fin 3 => G.side q.1 q.2)
        (nextSide_prevSide p)).trans hp.2, hp.1⟩, nextSide_prevSide p⟩).trans (hcount prevSide)
  rw [flipExponent, if_neg hne, h₁, h₂, flipShift, flipShift]
  split_ifs <;> push_cast <;> ring

namespace IsFlipSides

variable {σ : F × Fin 3 ≃ F' × Fin 3} (H : G.IsFlipSides G' h σ)
include H

lemma symm : G.IsFlipSides G' (G.glueSide h) σ := by
  have hi := involutive_glueSide (G := G) h
  refine ⟨?_, ?_, H.side_eq, ?_, H.next_next_glue, ?_, ?_, ?_, ?_, fun s h₁ h₂ =>
    H.next_other s (by rwa [hi] at h₂) h₁⟩
  · rw [IsBoundarySide, side_glueSide]
    exact H.not_isBoundarySide
  all_goals rw [hi]
  exacts [H.fst_ne.symm, H.next_glue, H.next_prev_glue, H.next_self, H.next_next, H.next_prev]

omit H in
lemma prev_of_next {s t : F × Fin 3} (e : nextSide (σ s) = σ t) : prevSide (σ t) = σ s := by
  rw [← e, prevSide_nextSide]

/-- Gluing commutes with the bijection of sides. -/
lemma glueSide_apply (s : F × Fin 3) : G'.glueSide (σ s) = σ (G.glueSide s) := by
  by_cases e : G.glueSide s = s
  · rw [e]
    by_contra hne
    obtain ⟨u, hu⟩ := σ.surjective (G'.glueSide (σ s))
    rw [← hu] at hne
    refine hne (congrArg σ ?_)
    by_contra hus
    have := glueSide_eq_of_side_eq (G := G) hus
      ((H.side_eq u).symm.trans (by rw [hu, side_glueSide, H.side_eq]))
    exact hus (this ▸ e)
  · exact glueSide_eq_of_side_eq (σ.injective.ne e) (by rw [H.side_eq, H.side_eq, side_glueSide])

variable [Finite F] [Finite F']

lemma isBoundarySide_iff (s : F × Fin 3) : G'.IsBoundarySide (σ s) ↔ G.IsBoundarySide s := by
  rw [← glueSide_eq_self_iff, ← glueSide_eq_self_iff, H.glueSide_apply, σ.injective.eq_iff]

omit [Finite F] [Finite F'] in
/-- The values of the shift on the square. -/
lemma flipShift_next : G.flipShift x h (nextSide h) = min 0 (x (G.side h.1 h.2)) ∧
    G.flipShift x h (prevSide h) = max 0 (x (G.side h.1 h.2)) := by
  have hne : ∀ {t : F × Fin 3}, t.1 = h.1 → t ≠ h → G.side t.1 t.2 ≠ G.side h.1 h.2 :=
    fun {t} e e' e'' => (side_eq_side_iff.1 e'').elim e' fun e₃ => H.fst_ne (e₃ ▸ e)
  constructor
  · rw [flipShift, prevSide_nextSide, if_pos rfl, nextSide_nextSide,
      if_neg (hne (t := prevSide h) rfl fun e => by
        have := congrArg Prod.snd e
        simp [prevSide] at this), zero_add]
  · rw [flipShift, nextSide_prevSide, if_pos rfl, prevSide_prevSide,
      if_neg (hne (t := nextSide h) rfl fun e => by
        have := congrArg Prod.snd e
        simp [nextSide] at this), add_zero]

omit H [Finite F] [Finite F'] in
/-- The shift vanishes off the square. -/
lemma flipShift_eq_zero {s : F × Fin 3} (h₁ : s.1 ≠ h.1) (h₂ : s.1 ≠ (G.glueSide h).1) :
    G.flipShift x h s = 0 := by
  have : ∀ t : F × Fin 3, t.1 = s.1 → G.side t.1 t.2 ≠ G.side h.1 h.2 := fun t e e' =>
    (side_eq_side_iff.1 e').elim (fun e₃ => h₁ (e₃ ▸ e.symm)) fun e₃ => h₂ (e₃ ▸ e.symm)
  rw [flipShift, if_neg (this (nextSide s) rfl), if_neg (this (prevSide s) rfl), add_zero]

omit H [Finite F] [Finite F'] in
/-- The shift does not depend on the side of the flipped edge. -/
lemma flipShift_glueSide (s : F × Fin 3) :
    G.flipShift x (G.glueSide h) s = G.flipShift x h s := by
  rw [flipShift, flipShift, side_glueSide]

/-- The reaches after the flip, given by their values. -/
lemma isFanReach (hρ : G.IsFanReach x ρ) {ρ' : F' × Fin 3 → ℤ}
    (hh : ρ' (σ h) = max 0 (G.fanShift x ρ (nextSide h) + max 0 (-x (G.side h.1 h.2))))
    (hg : ρ' (σ (G.glueSide h)) =
      max 0 (G.fanShift x ρ (nextSide (G.glueSide h)) + max 0 (-x (G.side h.1 h.2))))
    (hs : ∀ s, G.side s.1 s.2 ≠ G.side h.1 h.2 → ρ' (σ s) = ρ s + G.flipShift x h s) :
    G'.IsFanReach (G.flipExponent (G.side h.1 h.2) x) ρ' ∧
      ∀ s, G.side s.1 s.2 ≠ G.side h.1 h.2 →
        G'.fanShift (G.flipExponent (G.side h.1 h.2) x) ρ' (σ s) =
          G.fanShift x ρ s - G.flipShift x h s := by
  set x' := G.flipExponent (G.side h.1 h.2) x
  have hF : ∀ s, G.side s.1 s.2 ≠ G.side h.1 h.2 →
      G'.fanShift x' ρ' (σ s) = G.fanShift x ρ s - G.flipShift x h s := fun s hne => by
    by_cases hb : G.IsBoundarySide s
    · rw [fanShift_of_isBoundarySide hb, fanShift_of_isBoundarySide ((H.isBoundarySide_iff s).2 hb),
        hs s hne]
      ring
    · rw [fanShift_of_not_isBoundarySide hb,
        fanShift_of_not_isBoundarySide (mt (H.isBoundarySide_iff s).1 hb), H.glueSide_apply,
        H.side_eq, hs _ (by rwa [side_glueSide]),
        show x' (G.side s.1 s.2) = _ from flipExponent_side hb hne]
      ring
  refine ⟨fun p => ?_, hF⟩
  obtain ⟨s, rfl⟩ := σ.surjective p
  -- the three sides met from the flipped side `h`, and by symmetry the other three
  have key : ∀ {k : F × Fin 3}, G.IsFlipSides G' k σ →
      G.side k.1 k.2 = G.side h.1 h.2 →
      ρ' (σ k) = max 0 (G.fanShift x ρ (nextSide k) + max 0 (-x (G.side h.1 h.2))) →
      ρ' (σ (G.glueSide k)) =
        max 0 (G.fanShift x ρ (nextSide (G.glueSide k)) + max 0 (-x (G.side h.1 h.2))) →
      (∀ s, G.flipShift x k s = G.flipShift x h s) →
      ∀ s, s = k ∨ s = nextSide k ∨ s = prevSide k →
        ρ' (σ s) = max 0 (G'.fanShift x' ρ' (prevSide (σ s))) := by
    intro k K hk hρk hρg hδ
    have hne : ∀ t, t.1 = k.1 ∨ t.1 = (G.glueSide k).1 → t ≠ k → t ≠ G.glueSide k →
        G.side t.1 t.2 ≠ G.side h.1 h.2 := fun t _ e₁ e₂ e =>
      (side_eq_side_iff.1 (hk ▸ e)).elim e₁ e₂
    have hn : ∀ u : F × Fin 3, nextSide u ≠ u ∧ prevSide u ≠ u := fun u => by
      constructor <;> intro e <;> simpa [nextSide, prevSide] using congrArg Prod.snd e
    have ha := hne (nextSide k) (.inl rfl) (hn k).1 fun e => K.fst_ne (congrArg Prod.fst e).symm
    have hb := hne (prevSide k) (.inl rfl) (hn k).2 fun e => K.fst_ne (congrArg Prod.fst e).symm
    have hd := hne (prevSide (G.glueSide k)) (.inr rfl)
      (fun e => K.fst_ne (show (prevSide (G.glueSide k)).1 = k.1 from congrArg Prod.fst e)) (hn _).2
    have d₁ := K.flipShift_next (x := x)
    have d₂ := K.symm.flipShift_next (x := x)
    rw [hδ, hδ, hk] at d₁
    rw [flipShift_glueSide, flipShift_glueSide, hδ, hδ, side_glueSide, hk] at d₂
    have hkb : ¬G.IsBoundarySide k := K.not_isBoundarySide
    have hgb := K.symm.not_isBoundarySide
    rintro s (rfl | rfl | rfl)
    · rw [prev_of_next K.next_next, hF _ ha, hρk, d₁.1]
      omega
    · rw [prev_of_next K.next_prev_glue, hF _ hd, hs _ ha, d₁.1, d₂.2, hρ (nextSide k),
        prevSide_nextSide, fanShift_of_not_isBoundarySide hkb, hk, hρ (G.glueSide k)]
      omega
    · rw [prev_of_next K.next_glue,
        fanShift_of_not_isBoundarySide (mt (K.isBoundarySide_iff _).1 hgb), K.glueSide_apply,
        involutive_glueSide, K.side_eq, side_glueSide, hk, hρk, hs _ hb, d₁.2,
        hρ (prevSide k), prevSide_prevSide,
        show x' (G.side h.1 h.2) = -x (G.side h.1 h.2) from if_pos rfl]
      omega
  have k₁ := key H rfl hh hg fun _ => rfl
  have k₂ := key H.symm (side_glueSide h) hg (by rw [involutive_glueSide]; exact hh)
    flipShift_glueSide
  have hcases : ∀ (k t : F × Fin 3), t.1 = k.1 → t = k ∨ t = nextSide k ∨ t = prevSide k := by
    intro k t e
    rcases (show ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 by decide) k.2 t.2 with e' | e' | e'
    exacts [.inl (Prod.ext e e'), .inr (.inl (Prod.ext e e')), .inr (.inr (Prod.ext e e'))]
  by_cases h₁ : s.1 = h.1
  · exact k₁ s (hcases h s h₁)
  by_cases h₂ : s.1 = (G.glueSide h).1
  · exact k₂ s (hcases _ s h₂)
  have hp : prevSide (σ s) = σ (prevSide s) := prev_of_next (by
    rw [H.next_other (prevSide s) h₁ h₂, nextSide_prevSide])
  have hne : ∀ t : F × Fin 3, t.1 = s.1 → G.side t.1 t.2 ≠ G.side h.1 h.2 := fun t e e' =>
    (side_eq_side_iff.1 e').elim (fun e₃ => h₁ (e₃ ▸ e.symm)) fun e₃ => h₂ (e₃ ▸ e.symm)
  rw [hp, hs s (hne s rfl), hF _ (hne (prevSide s) rfl), flipShift_eq_zero h₁ h₂,
    flipShift_eq_zero (s := prevSide s) h₁ h₂, add_zero, sub_zero]
  exact hρ s

/-- After the flip there are reaches with the old crossings off the flipped edge and the flipped
crossings on it. -/
theorem exists_isFanReach (hρ : G.IsFanReach x ρ) :
    ∃ ρ', G'.IsFanReach (G.flipExponent (G.side h.1 h.2) x) ρ' ∧
      (∀ s, G.side s.1 s.2 ≠ G.side h.1 h.2 →
        G'.crossings (G.flipExponent (G.side h.1 h.2) x) ρ' (σ s) = G.crossings x ρ s) ∧
      ∀ s, G.side s.1 s.2 = G.side h.1 h.2 →
        G'.crossings (G.flipExponent (G.side h.1 h.2) x) ρ' (σ s) = G.flipCrossings x ρ h := by
  classical
  let ρ' : F' × Fin 3 → ℤ := fun p =>
    if G.side (σ.symm p).1 (σ.symm p).2 = G.side h.1 h.2
    then max 0 (G.fanShift x ρ (nextSide (σ.symm p)) + max 0 (-x (G.side h.1 h.2)))
    else ρ (σ.symm p) + G.flipShift x h (σ.symm p)
  have hρ' : ∀ s, ρ' (σ s) = if G.side s.1 s.2 = G.side h.1 h.2
      then max 0 (G.fanShift x ρ (nextSide s) + max 0 (-x (G.side h.1 h.2)))
      else ρ s + G.flipShift x h s := fun s => by simp [ρ']
  have hh : ρ' (σ h) = max 0 (G.fanShift x ρ (nextSide h) + max 0 (-x (G.side h.1 h.2))) := by
    rw [hρ', if_pos rfl]
  have hg : ρ' (σ (G.glueSide h)) = max 0 (G.fanShift x ρ (nextSide (G.glueSide h)) +
      max 0 (-x (G.side h.1 h.2))) := by
    rw [hρ', if_pos (side_glueSide h)]
  obtain ⟨hreach, hF⟩ := H.isFanReach hρ hh hg fun s hs => by rw [hρ', if_neg hs]
  refine ⟨ρ', hreach, fun s hs => ?_, fun s hs => ?_⟩
  · rw [crossings, crossings, hF s hs, hρ', if_neg hs]
    congr 1
    ring
  · have hσh : G'.crossings (G.flipExponent (G.side h.1 h.2) x) ρ' (σ h) =
        G.flipCrossings x ρ h := by
      rw [crossings, fanShift_of_not_isBoundarySide
        (mt (H.isBoundarySide_iff _).1 H.not_isBoundarySide), H.glueSide_apply, H.side_eq,
        flipExponent, if_pos rfl, hh, hg, flipCrossings]
      congr 1
      ring
    rcases side_eq_side_iff.1 hs with rfl | rfl
    · exact hσh
    · rw [← H.glueSide_apply, IsFanReach.crossings_glueSide, hσh]

end IsFlipSides

/-- A flip of gluings carries sides as a flip of the square does. -/
theorem IsFlip.exists_isFlipSides [Finite F] {i : E} (hf : G.IsFlip G' i) :
    ∃ h σ, G.side h.1 h.2 = i ∧ G.IsFlipSides G' h σ := by
  classical
  obtain ⟨j, k, l, m, T₁, T₂, π, hne, ⟨d₁, h₁⟩, ⟨d₂, h₂⟩, ⟨e₁, k₁⟩, ⟨e₂, k₂⟩, hrest⟩ := hf
  let d : F → Fin 3 := fun f => if f = T₁ then d₁ else if f = T₂ then d₂ else 0
  let e : F → Fin 3 := fun f => if f = T₁ then e₁ else if f = T₂ then e₂ else
    if hf : f ≠ T₁ ∧ f ≠ T₂ then (hrest f hf.1 hf.2).choose else 0
  let τ : Equiv.Perm (F × Fin 3) := Equiv.swap (T₁, 0) (T₁, 1) * Equiv.swap (T₁, 1) (T₂, 0) *
    Equiv.swap (T₂, 0) (T₂, 1)
  let σ : F × Fin 3 ≃ F' × Fin 3 :=
    ((Equiv.prodShear (Equiv.refl F) fun f => Equiv.addRight (d f)).trans τ).trans
      (Equiv.prodShear π fun f => Equiv.addRight (-e f))
  have hσ : ∀ f n, σ (f, n) = (π (τ (f, n + d f)).1, (τ (f, n + d f)).2 - e (τ (f, n + d f)).1) :=
    fun f n => by simp [σ, Equiv.prodShear, sub_eq_add_neg]
  have hd : d T₁ = d₁ ∧ d T₂ = d₂ ∧ e T₁ = e₁ ∧ e T₂ = e₂ := by simp [d, e, hne.symm]
  have t₁₀ : τ (T₁, 0) = (T₁, 1) := by simp [τ, Equiv.swap_apply_def, hne]
  have t₁₁ : τ (T₁, 1) = (T₂, 0) := by simp [τ, Equiv.swap_apply_def, hne, hne.symm]
  have t₁₂ : τ (T₁, 2) = (T₁, 2) := by simp [τ, Equiv.swap_apply_def, hne]
  have t₂₀ : τ (T₂, 0) = (T₂, 1) := by simp [τ, Equiv.swap_apply_def, hne.symm]
  have t₂₁ : τ (T₂, 1) = (T₁, 0) := by simp [τ]
  have t₂₂ : τ (T₂, 2) = (T₂, 2) := by simp [τ, Equiv.swap_apply_def, hne.symm]
  have tf : ∀ f u, f ≠ T₁ → f ≠ T₂ → τ (f, u) = (f, u) := fun f u hf₁ hf₂ => by
    simp [τ, Equiv.swap_apply_def, hf₁, hf₂]
  have s₁ : ∀ u, σ (T₁, u - d₁) = (π (τ (T₁, u)).1, (τ (T₁, u)).2 - e (τ (T₁, u)).1) := fun u => by
    rw [hσ, hd.1, sub_add_cancel]
  have s₂ : ∀ u, σ (T₂, u - d₂) = (π (τ (T₂, u)).1, (τ (T₂, u)).2 - e (τ (T₂, u)).1) := fun u => by
    rw [hσ, hd.2.1, sub_add_cancel]
  have hside : ∀ s, G'.side (σ s).1 (σ s).2 = G.side s.1 s.2 := by
    rintro ⟨f, n⟩
    by_cases hf₁ : f = T₁
    · subst hf₁
      obtain ⟨u, rfl⟩ : ∃ u, n = u - d₁ := ⟨n + d₁, (add_sub_cancel_right n d₁).symm⟩
      rw [s₁]
      fin_cases u <;>
        simp [t₁₀, t₁₁, t₁₂, hd.2.2.1, hd.2.2.2, k₁, k₂, h₁]
    by_cases hf₂ : f = T₂
    · subst hf₂
      obtain ⟨u, rfl⟩ : ∃ u, n = u - d₂ := ⟨n + d₂, (add_sub_cancel_right n d₂).symm⟩
      rw [s₂]
      fin_cases u <;>
        simp [t₂₀, t₂₁, t₂₂, hd.2.2.1, hd.2.2.2, k₁, k₂, h₂]
    · rw [hσ, tf f _ hf₁ hf₂]
      simp only [d, e, hf₁, hf₂, if_false, ne_eq, not_false_iff, and_self, dif_pos, add_zero]
      rw [(hrest f hf₁ hf₂).choose_spec, sub_add_cancel]
  have hi : G.side T₁ (2 - d₁) = i ∧ G.side T₂ (2 - d₂) = i := by simp [h₁, h₂]
  have hg : G.glueSide (T₁, 2 - d₁) = (T₂, 2 - d₂) :=
    glueSide_eq_of_side_eq (fun e => hne (congrArg Prod.fst e).symm) (hi.2.trans hi.1.symm)
  have r₀ : ∀ c : Fin 3, (2 - c) + 1 = 0 - c ∧ (2 - c) + 2 = 1 - c ∧ (0 - c) + 1 = 1 - c ∧
      (1 - c) + 1 = 2 - c := by decide
  refine ⟨(T₁, 2 - d₁), σ, hi.1, ⟨?_, ?_, hside, ?_, ?_, ?_, ?_, ?_, ?_, fun s hs₁ hs₂ => ?_⟩⟩
  · rw [← glueSide_eq_self_iff, hg]
    exact fun e => hne (congrArg Prod.fst e).symm
  · rw [hg]
    exact hne.symm
  all_goals simp only [hg, nextSide, prevSide, r₀, s₁, s₂, t₁₀, t₁₁, t₁₂, t₂₀, t₂₁, t₂₂,
    hd.2.2.1, hd.2.2.2]
  rw [hg] at hs₂
  obtain ⟨f, n⟩ := s
  rw [hσ, hσ, tf f _ hs₁ hs₂, tf f _ hs₁ hs₂]
  exact Prod.ext rfl (by simp only; abel)

/-- Reaches after a flip of gluings. -/
theorem IsFlip.exists_isFanReach [Finite F] [Finite F'] {i : E} (hf : G.IsFlip G' i)
    (hρ : G.IsFanReach x ρ) {k : F × Fin 3} (hk : G.side k.1 k.2 = i) :
    ∃ (σ : F × Fin 3 ≃ F' × Fin 3) (ρ' : F' × Fin 3 → ℤ),
      (∀ s, G'.side (σ s).1 (σ s).2 = G.side s.1 s.2) ∧
      G'.IsFanReach (G.flipExponent i x) ρ' ∧
      (∀ s, G.side s.1 s.2 ≠ i →
        G'.crossings (G.flipExponent i x) ρ' (σ s) = G.crossings x ρ s) ∧
      ∀ s, G.side s.1 s.2 = i →
        G'.crossings (G.flipExponent i x) ρ' (σ s) = G.flipCrossings x ρ k := by
  obtain ⟨h, σ, rfl, H⟩ := hf.exists_isFlipSides
  obtain ⟨ρ', h₁, h₂, h₃⟩ := H.exists_isFanReach hρ
  refine ⟨σ, ρ', H.side_eq, h₁, h₂, fun s hs => (h₃ s hs).trans ?_⟩
  rcases side_eq_side_iff.1 hk with rfl | rfl
  · rfl
  · rw [flipCrossings, flipCrossings, involutive_glueSide, side_glueSide]
    congr 1
    ring

/-- On a gluing without cycles of corners the mutated exponent is that of the exchange matrix. -/
theorem flipExponent_eq [Fintype E] [Finite F] (hc : ∀ k, ¬Relation.TransGen G.NextCorner k k)
    {i j : E} (hi : i ∈ G.interiorEdges) (hji : j ≠ i) :
    G.flipExponent i x j = x j + max 0 (G.clusterExchangeMatrix j ⟨i, hi⟩) * max 0 (x i) +
      max 0 (-G.clusterExchangeMatrix j ⟨i, hi⟩) * min 0 (x i) := by
  classical
  suffices h : G.cornerCount i j = 0 ∨ G.cornerCount j i = 0 by
    rw [flipExponent, if_neg hji]
    simp only [clusterExchangeMatrix, skewAdjacency, Matrix.of_apply]
    rcases h with h | h <;> simp [h]
  by_contra hne
  push Not at hne
  obtain ⟨s, hs, hsj⟩ := Set.nonempty_of_ncard_ne_zero hne.1
  obtain ⟨u, hu, hui⟩ := Set.nonempty_of_ncard_ne_zero hne.2
  change G.side (nextSide u).1 (nextSide u).2 = j at hu
  change G.side (nextSide s).1 (nextSide s).2 = i at hs
  have hint : ∀ p : F × Fin 3, G.side p.1 p.2 = i → ¬G.IsBoundarySide p := fun p e hb => by
    rw [IsBoundarySide, IsBoundaryEdge, e] at hb
    have h2 : G.IsInteriorEdge i := by simpa [interiorEdges] using hi
    rw [IsInteriorEdge] at h2
    omega
  by_cases e : nextSide u = s
  · rcases side_eq_side_iff.1 (hs.trans hui.symm) with e' | e'
    · have := congrArg Prod.snd (e'.trans (congrArg prevSide e ▸ (prevSide_nextSide u).symm))
      simp [nextSide, prevSide] at this
    · refine fst_glueSide_ne hc (hint u hui) ?_
      rw [← e', ← e]
      rfl
  · replace hu := hu.trans hsj.symm
    have hs' : ¬G.IsBoundarySide s := fun hb =>
      e ((side_eq_side_iff.1 hu).elim id (·.trans (glueSide_eq_self_iff.2 hb)))
    replace e := (side_eq_side_iff.1 hu).resolve_left e
    rcases side_eq_side_iff.1 (hs.trans hui.symm) with e' | e'
    · refine fst_glueSide_ne hc hs' ?_
      rw [← e, ← e']
      rfl
    · obtain ⟨q, -, hq⟩ := exists_isBoundarySide_turn hc nextSide (.inl rfl) s
      have hcyc : (G.glueSide ∘ nextSide) s = u := by rw [comp_apply, e', involutive_glueSide]
      have hcyc' : (G.glueSide ∘ nextSide) u = s := by rw [comp_apply, e, involutive_glueSide]
      have key : ∀ q, (G.glueSide ∘ nextSide)^[q] s = s ∨ (G.glueSide ∘ nextSide)^[q] s = u :=
        fun q => by
          induction q with
          | zero => exact .inl rfl
          | succ q ih =>
            rw [iterate_succ_apply']
            rcases ih with ih | ih <;> rw [ih]
            exacts [.inr hcyc, .inl hcyc']
      rcases key q with h' | h' <;> rw [h'] at hq
      exacts [hint _ hs hq, hs' (by rwa [IsBoundarySide, hu] at hq)]

end Canon.TriangleGluing

end
