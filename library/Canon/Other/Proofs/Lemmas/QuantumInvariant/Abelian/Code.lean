import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SmoothingSigns
import Canon.Other.Proofs.Lemmas.QuantumInvariant.DoubletDirections
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LevelValueTurned
import Canon.Other.Proofs.Lemmas.QuantumInvariant.UnrolledPlainInvariance

/-!
# The renormalised value of codes with two-dimensional strands

The strands of a code are coloured by typical modules `V_α` and by the two-dimensional module.
With a number `ω` of square `-1`, the renormalised value is normalised by the twists and by the
parity of the strands of the second kind so that at a crossing of two of them it obeys the
Kauffman relation at `A = ω q^(1/2)`, whatever the directions of these strands.

## Main definitions

* `Canon.UnrolledWeightModule.abelianColour`, `wordValue`, `codeWeight`, `codeValue`

## Main results

* `Canon.UnrolledWeightModule.codeValue_eq`
* `Canon.UnrolledWeightModule.codeValue_skein`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace UnrolledWeightModule

open SlicedTangle RenormalizedInvariant CodeValue LinkDiagram

variable (r : ℕ) [r.AtLeastTwo] {ι : Type} [DecidableEq ι] (α : ι → ℂ) (ω : ℂˣ)

/-- The colours: the modules `V_α` and the two-dimensional module. -/
def abelianColour : ι ⊕ Unit → UnrolledWeightModule r :=
  Sum.elim (fun i => highestWeightModule r (α i)) fun _ => doublet r

/-- The number `q^(1/2)` as a unit. -/
def halfQ : ℂˣ := Units.mk0 (qPow r (1 / 2)) (qPow_ne_zero _ _)

/-- The twist scalars of the colours. -/
def abelianTwist : ι ⊕ Unit → ℂˣ := Sum.elim (twistUnits r α) fun _ => -halfQ r ^ 3

/-- The framing factor `-A³` of the two-dimensional strands, at `A = ω q^(1/2)`. -/
def framingUnit : ι ⊕ Unit → ℂˣ := Sum.elim (fun _ => 1) fun _ => -(ω * halfQ r) ^ 3

open Classical in
/-- The renormalised value of a word over the twists, with the sign of the two-dimensional
strands; zero when there is none. -/
def wordValue (w : Word (ι ⊕ Unit)) : ℂ :=
  if h : ∃ hp : IsPath [] w [], ∃ x, IsLevelValue (typicalTrace r)
      ((⟨w, hp⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x
  then h.snd.choose *
    (((selfWeight (abelianTwist r α) w)⁻¹ * turningParity (Sum.inr ()) w : ℂˣ) : ℂ)
  else 0

/-- The framing factors of the crossings of a code. -/
def codeWeight (D : LinkDiagram) [D.Colouring (ι ⊕ Unit)] : ℂˣ :=
  ∏ c, selfWeight (framingUnit r ω) (D.slotWord c 0)

open Classical in
/-- The normalised value of a code; zero when no word is one. -/
def codeValue (D : LinkDiagram) [D.Colouring (ι ⊕ Unit)] : ℂ :=
  if h : ∃ w, D.HasValue w then wordValue r α h.choose * (codeWeight r ω D : ℂ) else 0

variable {r α ω}

omit [DecidableEq ι] in
theorem twist_hom_abelianColour : ∀ k : ι ⊕ Unit,
    (RibbonCategory.twist (abelianColour r α k)).hom =
      (abelianTwist r α k : ℂ) • 𝟙 (abelianColour r α k)
  | .inl i => twist_hom_highestWeightModule (α i)
  | .inr _ => by
    refine twist_doublet.trans (congrArg (· • 𝟙 (doublet r)) ?_)
    simp [abelianTwist, halfQ]

theorem wordValue_eq {w : Word (ι ⊕ Unit)} (hp : IsPath [] w []) {x : ℂ}
    (hx : IsLevelValue (typicalTrace r)
      ((⟨w, hp⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x) :
    wordValue r α w =
      x * (((selfWeight (abelianTwist r α) w)⁻¹ * turningParity (Sum.inr ()) w : ℂˣ) : ℂ) := by
  have h : ∃ hp : IsPath [] w [], ∃ x, IsLevelValue (typicalTrace r)
      ((⟨w, hp⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x := ⟨hp, x, hx⟩
  rw [wordValue, dif_pos h,
    isLevelValue_unique isModifiedTrace_typicalTrace h.snd.choose_spec hx]

theorem wordValue_eq_zero {w : Word (ι ⊕ Unit)}
    (h : ∀ hp : IsPath [] w [], ∀ x, ¬ IsLevelValue (typicalTrace r)
      ((⟨w, hp⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x) :
    wordValue r α w = 0 :=
  dif_neg fun ⟨hp, x, hx⟩ => h hp x hx

/-- Plain isotopy keeps the value of a word. -/
theorem wordValue_congr {w w' : Word (ι ⊕ Unit)} (h : PlainIsotopic [] [] w w') :
    wordValue r α w = wordValue r α w' := by
  obtain ⟨hp, hp', e⟩ := h
  by_cases hx : ∃ x, IsLevelValue (typicalTrace r)
      ((⟨w, hp⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x
  · obtain ⟨x, hx⟩ := hx
    have hx' := (isLevelValue_of_scalarTwist (d := ⟨w, hp⟩) (d' := ⟨w', hp'⟩) (abelianColour r α)
      (abelianTwist r α) twist_hom_abelianColour ⟨hp, hp', e⟩ x).1 hx
    rw [wordValue_eq hp hx, wordValue_eq hp' hx',
      turningParity_eq_of_plainIsotopic (G := ℂˣ) (Sum.inr ()) ⟨hp, hp', e⟩]
    push_cast
    field_simp
  · rw [wordValue_eq_zero fun _ x hx₁ => hx ⟨x, hx₁⟩, wordValue_eq_zero fun _ x hx₁ => ?_]
    exact hx ⟨_, (isLevelValue_of_scalarTwist (d := ⟨w', hp'⟩) (d' := ⟨w, hp⟩) (abelianColour r α)
      (abelianTwist r α) twist_hom_abelianColour (PlainIsotopic.symm ⟨hp, hp', e⟩) x).1 hx₁⟩

/-- The value of a planar code from any of its values. -/
theorem codeValue_eq {D : LinkDiagram} [D.Colouring (ι ⊕ Unit)] (hP : D.IsPlanar)
    {w : Word (ι ⊕ Unit)} (hw : D.HasValue w) :
    codeValue r α ω D = wordValue r α w * (codeWeight r ω D : ℂ) := by
  have h : ∃ w, D.HasValue w := ⟨w, hw⟩
  rw [codeValue, dif_pos h, wordValue_congr (HasValue.unique hP h.choose_spec hw)]

/-- The factors together: the sign and the weights `-A³` over the twists. -/
def skeinWeight (r : ℕ) [r.AtLeastTwo] (α : ι → ℂ) (ω : ℂˣ) : ι ⊕ Unit → ℂˣ :=
  framingUnit r ω * (abelianTwist r α)⁻¹

omit [DecidableEq ι] in
theorem skeinWeight_inr (hω : (ω : ℂ) ^ 2 = -1) : skeinWeight r α ω (Sum.inr ()) = -ω := by
  ext
  have h : qPow r (1 / 2) ≠ 0 := qPow_ne_zero _ _
  simp only [skeinWeight, framingUnit, abelianTwist, halfQ, Pi.mul_apply, Pi.inv_apply,
    Sum.elim_inr, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_pow_eq_pow_val,
    Units.val_mk0]
  field_simp
  linear_combination hω

/-- The sign times the skein weights gives the value with the framing factors. -/
theorem wordValue_mul_selfWeight {w : Word (ι ⊕ Unit)} (hp : IsPath [] w []) {x : ℂ}
    (hx : IsLevelValue (typicalTrace r)
      ((⟨w, hp⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x) :
    wordValue r α w * ((selfWeight (framingUnit r ω) w : ℂˣ) : ℂ) =
      x * ((framedWeight (Sum.inr ()) (skeinWeight r α ω) w : ℂˣ) : ℂ) := by
  rw [wordValue_eq hp hx, mul_assoc, ← Units.val_mul, framedWeight, skeinWeight, selfWeight_mul]
  congr 2
  rw [show selfWeight (abelianTwist r α)⁻¹ w = (selfWeight (abelianTwist r α) w)⁻¹ from
    eq_inv_of_mul_eq_one_left (by
      rw [← selfWeight_mul, inv_mul_cancel]
      exact mul_eq_left.1 ((selfWeight_mul 1 1 w).symm.trans (by rw [one_mul])))]
  simp only [mul_assoc, mul_comm]

omit [DecidableEq ι] in
theorem eq_doublet_of_eq_inr {κ₂ : Type} {g : κ₂ → ι ⊕ Unit} {s : κ₂ → Bool}
    (hs : ∀ q, s q = true → g q = Sum.inr ()) (q : κ₂) (hq : s q = true) :
    (abelianColour r α ∘ g) q = doublet r :=
  congrArg (abelianColour r α) (hs q hq)

omit [DecidableEq ι] in
/-- A word with reversed strands in the colours of the modules is a turned word. -/
theorem colourStrands_redirect {κ₂ : Type} (g : κ₂ → ι ⊕ Unit) (s : κ₂ → Bool)
    (x : Slice κ₂ (NoCoupon κ₂)) :
    ((x.redirect g s).colourStrands (abelianColour r α) :
        Slice _ (CouponColour (UnrolledWeightModule r))) =
      x.turned (redirectEnd (abelianColour r α ∘ g) s) := by
  obtain ⟨l, x, m⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [Slice.redirect, Generator.redirect, Slice.colourStrands, Generator.colourStrands,
      Slice.turned, Generator.turned, Slice.mapEnds, Generator.mapEnds, redirectEnd]

omit [DecidableEq ι] in
private lemma map_colourStrands_full {κ₂ : Type} (g : κ₂ → ι ⊕ Unit) (s : κ₂ → Bool)
    (b a : Word κ₂) (W : Word (ι ⊕ Unit)) (L R : List (TangleEnd κ₂)) :
    ((b.map (Slice.redirect g s) ++ (W.map (Slice.whisker · (L.map (redirectEnd g s))
      (R.map (redirectEnd g s))) ++ a.map (Slice.redirect g s))).map
        (Slice.colourStrands (abelianColour r α)) :
        List (Slice _ (CouponColour (UnrolledWeightModule r)))) =
      b.map (Slice.turned (redirectEnd (abelianColour r α ∘ g) s)) ++
        ((W.map (Slice.colourStrands (abelianColour r α))).map
          (Slice.whisker · (L.map (redirectEnd (abelianColour r α ∘ g) s))
            (R.map (redirectEnd (abelianColour r α ∘ g) s))) ++
          a.map (Slice.turned (redirectEnd (abelianColour r α ∘ g) s))) := by
  simp [Function.comp_def, colourStrands_redirect, Slice.colourStrands_whisker, redirectEnd]
  exact fun _ _ => rfl

omit [DecidableEq ι] in
private lemma coloursFrom_map {κ₂ : Type} (g : κ₂ → ι ⊕ Unit) (s : κ₂ → Bool)
    {E : List (TangleEnd κ₂)} {W : Word (ι ⊕ Unit)}
    (hW : ColoursFrom [] (E.map (redirectEnd g s)) W) :
    ColoursFrom [] (E.map (redirectEnd (abelianColour r α ∘ g) s))
      (W.map (Slice.colourStrands (abelianColour r α)) :
        List (Slice _ (CouponColour (UnrolledWeightModule r)))) := by
  intro x hx a ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [Slice.tgt_colourStrands] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  have hm := hW y hy b hb
  simp only [List.nil_append, List.map_map, List.mem_map, Function.comp_apply] at hm ⊢
  obtain ⟨z, hz, e⟩ := hm
  exact ⟨z, hz, congrArg (abelianColour r α) e⟩

open Classical in
/-- The values of all fillings of a place, with strands of the two-dimensional module reversed at
will, are one linear form of the morphisms filled in, times their weights. -/
theorem exists_linearMap_wordValue {κ₂ : Type} (g : κ₂ → ι ⊕ Unit) {b a : Word κ₂}
    {L R E : List (TangleEnd κ₂)} (hb : IsPath [] b (L ++ R))
    (ha : IsPath (L ++ (E ++ R)) a []) :
    ∃ Λ : (endsObject (abelianColour r α ∘ g) [] ⟶ endsObject (abelianColour r α ∘ g) E) →ₗ[ℂ] ℂ,
      ∀ (s : κ₂ → Bool) (hs : ∀ q, s q = true → g q = Sum.inr ()) (W : Word (ι ⊕ Unit)),
        IsPath [] W (E.map (redirectEnd g s)) → ColoursFrom [] (E.map (redirectEnd g s)) W →
        ∀ hW : IsPath [] (W.map (Slice.colourStrands (abelianColour r α)))
          (E.map (redirectEnd (abelianColour r α ∘ g) s)),
        wordValue r α (b.map (Slice.redirect g s) ++ (W.map (Slice.whisker ·
            (L.map (redirectEnd g s)) (R.map (redirectEnd g s))) ++ a.map (Slice.redirect g s))) *
          ((selfWeight (framingUnit r ω) (b.map (Slice.redirect g s) ++ (W.map (Slice.whisker ·
            (L.map (redirectEnd g s)) (R.map (redirectEnd g s))) ++
              a.map (Slice.redirect g s))) : ℂˣ) : ℂ) =
        Λ (evalPath id couponColour _ hW ≫
            (lineTurn (reversalIso (eq_doublet_of_eq_inr hs)) E).inv) *
          ((framedWeight (Sum.inr ()) (skeinWeight r α ω) (b.map (Slice.redirect g s) ++
            (W.map (Slice.whisker · (L.map (redirectEnd g s)) (R.map (redirectEnd g s))) ++
              a.map (Slice.redirect g s))) : ℂˣ) : ℂ) := by
  have hpath : ∀ (s : κ₂ → Bool) (W : Word (ι ⊕ Unit)), IsPath [] W (E.map (redirectEnd g s)) →
      IsPath [] (b.map (Slice.redirect g s) ++ (W.map (Slice.whisker ·
        (L.map (redirectEnd g s)) (R.map (redirectEnd g s))) ++ a.map (Slice.redirect g s))) [] :=
    fun s W hW => (show IsPath [] (b.map (Slice.redirect g s))
        (L.map (redirectEnd g s) ++ R.map (redirectEnd g s)) by simpa using hb.redirect g s).append
      ((show IsPath (L.map (redirectEnd g s) ++ R.map (redirectEnd g s)) _
          (L.map (redirectEnd g s) ++ (E.map (redirectEnd g s) ++ R.map (redirectEnd g s))) by
          simpa using hW.whisker (L.map (redirectEnd g s)) (R.map (redirectEnd g s))).append
        (by simpa using ha.redirect g s))
  by_cases hex : ∃ (s : κ₂ → Bool) (hs : ∀ q, s q = true → g q = Sum.inr ())
      (W : Word (ι ⊕ Unit)) (hW : IsPath [] W (E.map (redirectEnd g s))),
      ColoursFrom [] (E.map (redirectEnd g s)) W ∧ ∃ x, IsLevelValue (typicalTrace r)
        ((⟨_, hpath s W hW⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x
  · obtain ⟨s₀, hs₀, W₀, hW₀, hc₀, x₀, hx₀⟩ := hex
    obtain ⟨Λ, hΛ⟩ := exists_linearMap_isLevelValue_turned (F := abelianColour r α ∘ g)
      (ModifiedTraceConstruction.isObjectIdeal_rightIdealGeneratedBy _)
      isModifiedTrace_typicalTrace hb ha
      (T₀ := redirectEnd (abelianColour r α ∘ g) s₀) (redirectEnd_flip _ s₀) (fun _ => rfl)
      (fun e => reversalIso (eq_doublet_of_eq_inr hs₀) e)
      (w₀ := W₀.map (Slice.colourStrands (abelianColour r α)))
      (by have h := hW₀.colourStrands (Coupon := CouponColour (UnrolledWeightModule r))
            (abelianColour r α)
          rw [List.map_map] at h
          exact h)
      (coloursFrom_map g s₀ hc₀) (map_colourStrands_full g s₀ b a W₀ L R) hx₀
    refine ⟨Λ, fun s hs W hp hc hW => ?_⟩
    exact wordValue_mul_selfWeight (hpath s W hp) (hΛ (fun _ => rfl)
      (matchesDualities_reversalIso (eq_doublet_of_eq_inr hs)) hW
      (map_colourStrands_full g s b a W L R))
  · refine ⟨0, fun s hs W hp hc hW => ?_⟩
    rw [wordValue_eq_zero fun h x hx => hex ⟨s, hs, W, hp, hc, x, hx⟩, zero_mul,
      LinearMap.zero_apply, zero_mul]


section Skein

variable {D E EA EB : LinkDiagram} [D.Colouring (ι ⊕ Unit)] [E.Colouring (ι ⊕ Unit)]
  [EA.Colouring (ι ⊕ Unit)] [EB.Colouring (ι ⊕ Unit)] {c : Fin D.numCrossings}

omit [DecidableEq ι] in
theorem inv_skeinWeight (hω : (ω : ℂ) ^ 2 = -1) :
    (skeinWeight r α ω (Sum.inr ()))⁻¹ = -skeinWeight r α ω (Sum.inr ()) := by
  rw [skeinWeight_inr hω, inv_eq_iff_mul_eq_one]
  ext
  push_cast
  linear_combination -hω

private lemma isCrossingWeight_selfFactor (θ : ι ⊕ Unit → ℂˣ) :
    IsCrossingWeight (Slice.selfFactor θ) :=
  ⟨fun x l r => by simp [Slice.selfFactor, Slice.whisker], fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The sign and weight of a filled place in terms of those of the filling. -/
private lemma framedWeight_full (hω : (ω : ℂ) ^ 2 = -1) {κ₂ : Type} (g : κ₂ → ι ⊕ Unit)
    {s : κ₂ → Bool} (hs : ∀ q, s q = true → g q = Sum.inr ()) {b a : Word κ₂}
    {L R F : List (TangleEnd κ₂)} (hb : IsPath [] b (L ++ R))
    (ha : IsPath (L ++ (F ++ R)) a []) (hk : ∀ x ∈ F, g x.1 = Sum.inr ())
    (hl : Even F.length) (hm : Even (F.countP fun b => s b.1))
    (W : Word (ι ⊕ Unit)) (l r' : List (TangleEnd _)) :
    framedWeight (Sum.inr ()) (skeinWeight r α ω) (b.map (Slice.redirect g s) ++
        (W.map (Slice.whisker · l r') ++ a.map (Slice.redirect g s))) =
      framedWeight (Sum.inr ()) (skeinWeight r α ω) (b.map (Slice.redirect g fun _ => false)) *
        framedWeight (Sum.inr ()) (skeinWeight r α ω) (a.map (Slice.redirect g fun _ => false)) *
        (reversalParity (Sum.inr ()) g s F *
          framedWeight (Sum.inr ()) (skeinWeight r α ω) W) := by
  have hb' := framedWeight_redirect (k := Sum.inr ()) (θ := skeinWeight r α ω) hs
    (inv_skeinWeight hω) hb
  have ha' := framedWeight_redirect (k := Sum.inr ()) (θ := skeinWeight r α ω) hs
    (inv_skeinWeight hω) ha
  rw [reversalParity_middle (G := ℂˣ) (k := Sum.inr ()) (g := g) (s := s) (E := F) (by
    rwa [List.countP_eq_length.2 fun x hx => by simpa using hk x hx]) hm] at ha'
  simp only [reversalParity, mul_one] at hb' ha'
  rw [framedWeight_append, framedWeight_append, framedWeight_whisker, ha', ← hb']
  simp only [mul_assoc, mul_left_comm, mul_comm]

variable {b : Bool} {e : {d // d ≠ c} ≃ Fin E.numCrossings}
  {rev : Fin D.numCrossings × Bool → Bool}

/-- The value of a smoothing through the hole at the crossing. -/
private lemma exists_codeValue_bypass (h : IsBypassCode D E (Sum.inr ()) c b e rev)
    (hPE : E.IsPlanar) (hc : ∀ k, D.colour (c, k) = Sum.inr ())
    (H : Hole (D.runEnd (ι ⊕ Unit) c) [(c, 0), (c, 3), (c, 2), (c, 1)])
    (hH : ∀ (s : D.RunColour (ι ⊕ Unit) c → Bool)
      (W : Vertex (redirectEnd (D.runColour c) s ∘ D.runEnd (ι ⊕ Unit) c))
      (hW : W.slots = [(c, 0), (c, 3), (c, 2), (c, 1)]),
      Value ((D.runEdges (ι ⊕ Unit) c).redirect (D.runColour c) s)
        (W.cls ::ₘ (D.runRest c).map fun v => (v.redirect (D.runColour c) s).cls)
        ((H.redirect (D.runColour c) s).plug W hW).word)
    (hw : ∀ {M : Type} [CommMonoid M] (F : Slice (D.RunColour (ι ⊕ Unit) c) (NoCoupon _) → M),
      IsCrossingWeight F →
      H.weight F = ((D.runRest c).map fun v => (v.word.map F).prod).prod) :
    ∃ s : D.RunColour (ι ⊕ Unit) c → Bool, (∀ q, s q = true → D.runColour c q = Sum.inr ()) ∧
      (∀ k, redirectEnd (D.runColour c) s (D.runEnd _ c (D.arcPartner b (c, k))) =
        (redirectEnd (D.runColour c) s (D.runEnd _ c (c, k))).flip) ∧
      ∀ W, W = smoothingWord b
          (fun k => redirectEnd (D.runColour c) s (D.runEnd _ c (c, k))) →
        codeValue r α ω E =
          wordValue r α (H.before.map (Slice.redirect (D.runColour c) s) ++
              (W.map (Slice.whisker · (H.left.map (redirectEnd (D.runColour c) s))
                (H.right.map (redirectEnd (D.runColour c) s))) ++
                H.after.map (Slice.redirect (D.runColour c) s))) *
            ((selfWeight (framingUnit r ω) (H.before.map (Slice.redirect (D.runColour c) s) ++
              (W.map (Slice.whisker · (H.left.map (redirectEnd (D.runColour c) s))
                (H.right.map (redirectEnd (D.runColour c) s))) ++
                H.after.map (Slice.redirect (D.runColour c) s))) : ℂˣ) : ℂ) := by
  obtain ⟨s, hs, hsk, haway, harc⟩ := h.exists_runsReversed hc
  refine ⟨s, hs, harc, fun W hW => ?_⟩
  subst hW
  obtain ⟨w, hv, hiso⟩ := h.exists_hasValue_smoothing hc H (hH s) hsk haway harc
  rw [codeValue_eq hPE hv, ← wordValue_congr hiso]
  congr 2
  have hW : selfWeight (framingUnit r ω) (smoothingWord b
      fun k => redirectEnd (D.runColour c) s (D.runEnd (ι ⊕ Unit) c (c, k))) = 1 := by
    cases b <;> simp [smoothingWord, selfWeight, Slice.selfFactor]
  rw [selfWeight_append, selfWeight_append, selfWeight_whisker, hW, one_mul,
    ← selfWeight_append, show selfWeight (framingUnit r ω) _ =
      (H.redirect (D.runColour c) s).weight (Slice.selfFactor (framingUnit r ω)) from rfl,
    weight_redirect_runs H hw _ _ (isCrossingWeight_selfFactor _), codeWeight,
    ← e.prod_comp]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [haway ⟨(d.1, 3), d.2⟩, haway ⟨(d.1, 0), d.2⟩]
  unfold movedSlot
  cases hr : rev (d.1, false)
  · exact (show selfWeight _ (E.slotWord (e d) 0) = _ from rfl)
  · exact ((selfWeight_slotWord E _ (e d) 0).trans (selfWeight_slotWord E _ (e d) 2).symm)

omit [E.Colouring (ι ⊕ Unit)] in
/-- At a crossing of strands of the two-dimensional module the normalised values obey the
Kauffman relation. -/
theorem codeValue_skein (hω : (ω : ℂ) ^ 2 = -1) (hP : D.IsPlanar) (hPA : EA.IsPlanar)
    (hPB : EB.IsPlanar) (hc : ∀ k, D.colour (c, k) = Sum.inr ())
    {eA : {d // d ≠ c} ≃ Fin EA.numCrossings} {revA : Fin D.numCrossings × Bool → Bool}
    (hA : IsBypassCode D EA (Sum.inr ()) c false eA revA)
    {eB : {d // d ≠ c} ≃ Fin EB.numCrossings} {revB : Fin D.numCrossings × Bool → Bool}
    (hB : IsBypassCode D EB (Sum.inr ()) c true eB revB) :
    codeValue r α ω D = (ω : ℂ) * qPow r (1 / 2) * codeValue r α ω EA +
      ((ω : ℂ) * qPow r (1 / 2))⁻¹ * codeValue r α ω EB := by
  obtain ⟨H, h0, hH, hHD, hw⟩ := D.exists_hole_runs (κ := ι ⊕ Unit) c hP
  set g := D.runColour (κ := ι ⊕ Unit) c with hg
  set a := fun k => D.runEnd (ι ⊕ Unit) c (c, k) with ha
  have hafter : IsPath (H.left ++ ([a 0, a 3, a 2, a 1] ++ H.right)) H.after [] := by
    simpa [h0, ha] using H.isPath_after
  obtain ⟨Λ, hΛ⟩ := exists_linearMap_wordValue (r := r) (α := α) (ω := ω) g H.isPath_before hafter
  obtain ⟨sA, hsA, harcA, hvA⟩ :=
    exists_codeValue_bypass (r := r) (α := α) (ω := ω) hA hPA hc H (fun _ => hH g _) hw
  obtain ⟨sB, hsB, harcB, hvB⟩ :=
    exists_codeValue_bypass (r := r) (α := α) (ω := ω) hB hPB hc H (fun _ => hH g _) hw
  have hk : ∀ k, g (a k).1 = Sum.inr () := hc
  have hF : ∀ k, (abelianColour r α ∘ g) (a k).1 = doublet r := fun k =>
    congrArg (abelianColour r α) (hk k)
  have hd₀ : (a 0).2 = false := rfl
  have hd₂ : (a 2).2 = true := rfl
  have hd₁ : (a 1).2 = !(a 3).2 := D.isOutgoing_opposite (c, 3)
  have hf : ∀ q : D.RunColour (ι ⊕ Unit) c, (fun _ => false) q = true → g q = Sum.inr () :=
    fun _ h => absurd h Bool.false_ne_true
  let WX : Word (ι ⊕ Unit) :=
    crossingWord (redirectEnd g (fun _ => false) (a 3)) (redirectEnd g (fun _ => false) (a 0)) true
  let WA : Word (ι ⊕ Unit) := smoothingWord false fun k => redirectEnd g sA (a k)
  let WB : Word (ι ⊕ Unit) := smoothingWord true fun k => redirectEnd g sB (a k)
  have hA₁ : redirectEnd g sA (a 1) = (redirectEnd g sA (a 0)).flip := harcA 0
  have hA₂ : redirectEnd g sA (a 2) = (redirectEnd g sA (a 3)).flip := harcA 3
  have hB₁ : redirectEnd g sB (a 1) = (redirectEnd g sB (a 2)).flip := by
    simpa [ha, UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner] using harcB 2
  have hB₃ : redirectEnd g sB (a 3) = (redirectEnd g sB (a 0)).flip := by
    simpa [ha, UnorientedDiagram.arcPartner, UnorientedDiagram.smoothPartner] using harcB 0
  have hpX : IsPath [] WX (([a 0, a 3, a 2, a 1]).map (redirectEnd g fun _ => false)) := by
    have h₂ : redirectEnd g (fun _ => false) (a 2) =
        (redirectEnd g (fun _ => false) (a 0)).flip := by
      simp only [ha, hg, redirect_runEnd]
      exact D.slotEnd_opposite c 0
    have h₁ : redirectEnd g (fun _ => false) (a 1) =
        (redirectEnd g (fun _ => false) (a 3)).flip := by
      simp only [ha, hg, redirect_runEnd]
      exact D.slotEnd_opposite c 3
    simpa [WX, h₁, h₂] using isPath_crossingWord (redirectEnd g (fun _ => false) (a 3))
      (redirectEnd g (fun _ => false) (a 0)) true
  have hpA : IsPath [] WA (([a 0, a 3, a 2, a 1]).map (redirectEnd g sA)) := by
    simp [WA, smoothingWord, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hA₁, hA₂]
  have hpB : IsPath [] WB (([a 0, a 3, a 2, a 1]).map (redirectEnd g sB)) := by
    simp [WB, smoothingWord, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, hB₁, hB₃]
  have hcol : ∀ (s : D.RunColour (ι ⊕ Unit) c → Bool) (W : Word (ι ⊕ Unit)),
      (∀ x ∈ W, ∀ e ∈ x.tgt, e.1 = Sum.inr ()) →
      ColoursFrom [] (([a 0, a 3, a 2, a 1]).map (redirectEnd g s)) W :=
    fun s W h x hx e he => by simp [h x hx e he, redirectEnd, hk]
  have hX' := hΛ (fun _ => false) hf WX hpX (hcol _ _ (by
    simp [WX, crossingWord, cupsWord, Slice.whisker, Slice.tgt, Generator.tgt, redirectEnd,
      TangleEnd.flip, hk]))
  have hA' := hΛ sA hsA WA hpA (hcol _ _ (by
    simp [WA, smoothingWord, Slice.tgt, Generator.tgt, redirectEnd, TangleEnd.flip, hk]))
  have hB' := hΛ sB hsB WB hpB (hcol _ _ (by
    simp [WB, smoothingWord, Slice.tgt, Generator.tgt, redirectEnd, TangleEnd.flip, hk]))
  have hpath : ∀ {s : D.RunColour (ι ⊕ Unit) c → Bool} {W : Word (ι ⊕ Unit)},
      IsPath [] W (([a 0, a 3, a 2, a 1]).map (redirectEnd g s)) →
      IsPath [] (W.map (Slice.colourStrands (abelianColour r α)) :
        List (Slice _ (CouponColour (UnrolledWeightModule r))))
        (([a 0, a 3, a 2, a 1]).map (redirectEnd (abelianColour r α ∘ g) s)) := fun hp => by
    have h := hp.colourStrands (Coupon := CouponColour (UnrolledWeightModule r))
      (abelianColour r α)
    rw [List.map_map] at h
    exact h
  have hskein := evalPath_crossing_smoothings (hF 0) (hF 1) (hF 2) (hF 3)
    (eq_doublet_of_eq_inr hf) (eq_doublet_of_eq_inr hsA) (eq_doublet_of_eq_inr hsB)
    (hpath hpX) (hpath hpA) (hpath hpB)
  have hword : (D.runCrossing c).word = WX := by
    simp only [WX, ha, hg, redirect_runEnd]
    rfl
  have hweight : selfWeight (framingUnit r ω)
      (H.before.map (Slice.redirect g fun _ => false) ++
        (WX.map (Slice.whisker · (H.left.map (redirectEnd g fun _ => false))
          (H.right.map (redirectEnd g fun _ => false))) ++
            H.after.map (Slice.redirect g fun _ => false))) = codeWeight r ω D := by
    rw [selfWeight_append, selfWeight_append, selfWeight_whisker, mul_left_comm,
      ← selfWeight_append, show selfWeight (framingUnit r ω)
        (H.before.map (Slice.redirect g fun _ => false) ++
          H.after.map (Slice.redirect g fun _ => false)) =
        (H.redirect g fun _ => false).weight (Slice.selfFactor (framingUnit r ω)) from rfl,
      weight_redirect_runs H hw _ _ (isCrossingWeight_selfFactor _), codeWeight,
      Fintype.prod_eq_mul_prod_subtype_ne _ c]
    refine congrArg₂ (· * ·) (by rw [← hword]; rfl) (Finset.prod_congr rfl fun d _ => ?_)
    simp only [hg, redirect_runEnd]
    rfl
  have hX'' := hX' (hpath hpX)
  rw [hweight] at hX''
  have hHD' : D.HasValue (H.before.map (Slice.redirect g fun _ => false) ++
      (WX.map (Slice.whisker · (H.left.map (redirectEnd g fun _ => false))
        (H.right.map (redirectEnd g fun _ => false))) ++
          H.after.map (Slice.redirect g fun _ => false))) := by
    rw [← hword]
    exact hHD
  have hD := (codeValue_eq hP hHD').trans hX''
  have hEA : codeValue r α ω EA = _ := (hvA WA rfl).trans (hA' (hpath hpA))
  have hEB : codeValue r α ω EB = _ := (hvB WB rfl).trans (hB' (hpath hpB))
  have hkF : ∀ x ∈ [a 0, a 3, a 2, a 1], g x.1 = Sum.inr () := by simp [hk]
  have hlen : Even [a 0, a 3, a 2, a 1].length := ⟨2, rfl⟩
  have hnested := nested_sign (skeinWeight r α ω) (hk 0) (hk 1) (hk 2) (hk 3) hd₀ hd₂ hd₁ hA₁ hA₂
  have hside := side_sign (skeinWeight r α ω) (hk 0) (hk 1) (hk 2) (hk 3) hd₀ hd₂ hd₁ hB₁ hB₃
  have hcross := crossing_sign (skeinWeight r α ω) (hk 0) (hk 3) hd₀ (inv_skeinWeight hω)
  have hX0 : Even ([a 0, a 3, a 2, a 1].countP fun _ => false) := by simp
  rw [hD, hEA, hEB,
    framedWeight_full hω g hf H.isPath_before hafter hkF hlen hX0 WX,
    framedWeight_full hω g hsA H.isPath_before hafter hkF hlen hnested.1 WA,
    framedWeight_full hω g hsB H.isPath_before hafter hkF hlen hside.1 WB]
  have e₁ : WA = smoothingWord false ![redirectEnd g sA (a 0), redirectEnd g sA (a 1),
      redirectEnd g sA (a 2), redirectEnd g sA (a 3)] :=
    congrArg (smoothingWord false) (funext fun k => by fin_cases k <;> rfl)
  have e₂ : WB = smoothingWord true ![redirectEnd g sB (a 0), redirectEnd g sB (a 1),
      redirectEnd g sB (a 2), redirectEnd g sB (a 3)] :=
    congrArg (smoothingWord true) (funext fun k => by fin_cases k <;> rfl)
  rw [← e₁] at hnested
  rw [← e₂] at hside
  rw [hnested.2, hside.2, hcross, skeinWeight_inr hω,
    show (reversalParity (Sum.inr ()) g (fun _ => false) [a 0, a 3, a 2, a 1] : ℂˣ) = 1 by
      simp [reversalParity]]
  have key : ∀ (x y z : ℂ) (K : ℂˣ), x = qPow r (1 / 2) • y + (qPow r (1 / 2))⁻¹ • z →
      x * ((K * (1 * - -ω) : ℂˣ) : ℂ) = (ω : ℂ) * qPow r (1 / 2) * (y * ((K * 1 : ℂˣ) : ℂ)) +
        ((ω : ℂ) * qPow r (1 / 2))⁻¹ * (z * ((K * -1 : ℂˣ) : ℂ)) := by
    intro x y z K hx
    have hq : qPow r (1 / 2) ≠ 0 := qPow_ne_zero _ _
    subst hx
    push_cast
    simp only [smul_eq_mul]
    field_simp
    linear_combination z * hω
  exact key _ _ _ _ ((congrArg Λ hskein).trans ((map_add Λ _ _).trans
    (congrArg₂ (· + ·) (map_smul Λ _ _) (map_smul Λ _ _))))

end Skein


end UnrolledWeightModule

end Canon
