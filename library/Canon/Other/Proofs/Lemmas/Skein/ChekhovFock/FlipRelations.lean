import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.FlipMap

/-!
# The relations between diagonal exchanges on the Chekhov–Fock algebras

The rule of a diagonal exchange determines its map. These maps satisfy the relations of the modular
groupoid: an exchange is undone by the exchange back, two exchanges without a common face commute,
and five exchanges in a pentagon compose to the renaming of its two diagonals. The hypotheses name
the sides of the squares and pentagons only as edges, so any of these may coincide.

## Main results

* `Canon.TriangleGluing.IsDiagonalExchangeMap.eq`
* `Canon.TriangleGluing.exchangeHom_involution`, `Canon.TriangleGluing.exchangeHom_comm`,
  `Canon.TriangleGluing.exchangeHom_pentagon`
-/

namespace Canon

open BasedQuantumTorus

namespace BasedQuantumTorus

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {R : Type*} [CommRing R] [IsDomain R] {u : Rˣ}
variable {L : Matrix ι ι ℤ} {L' : Matrix κ κ ℤ} {L'' : Matrix μ μ ℤ}

/-- Two changes of lattice, each followed by a mutation endomorphism, compose to the two
endomorphisms after the composite change of lattice. -/
theorem mutationAlgHom_mapFraction_comp (hL : L.transpose = -L) (hL' : L'.transpose = -L')
    (v : ι → ℤ) (hv : v ≠ 0) (w : κ → ℤ) (hw : w ≠ 0) (H : (κ → ℤ) →+ (ι → ℤ))
    (hH : Function.Injective H) (hωH : ∀ a b, H a ⬝ᵥ L.mulVec (H b) = a ⬝ᵥ L'.mulVec b)
    (K : (μ → ℤ) →+ (κ → ℤ)) (hK : Function.Injective K)
    (hωK : ∀ a b, K a ⬝ᵥ L'.mulVec (K b) = a ⬝ᵥ L''.mulVec b) :
    ((mutationAlgHom (u := u) hL v hv).comp
        (mapFraction H (fun a b => congrArg (u ^ ·) (hωH a b)) hH)).comp
      ((mutationAlgHom hL' w hw).comp
        (mapFraction K (fun a b => congrArg (u ^ ·) (hωK a b)) hK)) =
      ((mutationAlgHom hL v hv).comp (mutationAlgHom hL (H w) ((map_ne_zero_iff H hH).2 hw))).comp
        (mapFraction (H.comp K)
          (fun a b => congrArg (u ^ ·) ((hωH _ _).trans (hωK a b))) (hH.comp hK)) := by
  rw [AlgHom.comp_assoc, ← AlgHom.comp_assoc (mapFraction H _ hH),
    mapFraction_comp_mutationAlgHom hL' hL H hH hωH w hw, AlgHom.comp_assoc,
    mapFraction_comp (u := u), ← AlgHom.comp_assoc]

/-- The five endomorphisms met around a pentagon compose to a product of two transvections. -/
theorem mutationAlgHom_five (hL : L.transpose = -L) (a b : ι → ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) (h : a ⬝ᵥ L.mulVec b = 1) (c : ι → ℤ) :
    mutationAlgHom (u := u) hL a ha (mutationAlgHom hL (a + b) hab (mutationAlgHom hL b hb
      (mutationAlgHom hL (-a) (neg_ne_zero.2 ha) (mutationAlgHom hL (-(a + b)) (neg_ne_zero.2 hab)
        (toFractionRing u L (monomial u L c)))))) =
      toFractionRing u L (monomial u L (transvection L b (transvection L a c))) := by
  set z := toFractionRing u L (monomial u L c) with hz
  have p := AlgHom.congr_fun (mutationAlgHom_pentagon (u := u) hL a b ha hb hab h)
  simp only [AlgHom.comp_apply] at p
  rw [← p, ← AlgHom.comp_apply (mutationAlgHom hL a ha), mutationAlgHom_comp_neg,
    ← AlgHom.comp_apply (mapFraction (transvection L a) _ _),
    mapFraction_comp_mutationAlgHom hL hL (transvection L a) (transvection_bijective hL a).1
      (dotProduct_mulVec_transvection hL a) _ (neg_ne_zero.2 hab), AlgHom.comp_apply, hz,
    mapFraction_monomial]
  have hb' : transvection L a (-(a + b)) = -b := by
    simp [transvection, Matrix.mulVec_neg, Matrix.mulVec_add, dotProduct_neg, dotProduct_add, h,
      dotProduct_mulVec_self hL a]
  simp only [hb']
  rw [← AlgHom.comp_apply (mutationAlgHom hL b hb), mutationAlgHom_comp_neg, mapFraction_monomial]

end BasedQuantumTorus

namespace TriangleGluing

variable {E E' F F' F₁ F₂ F₃ F₄ F₅ : Type*} [Fintype E] [DecidableEq E]
variable [Fintype E'] [DecidableEq E'] {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- Two maps with the rule of the diagonal exchange agree on every generator, for a labelling of
the square that falls under one of the displayed cases. -/
theorem IsDiagonalExchangeMap.eq_fractionGen {G : TriangleGluing E F} {G' : TriangleGluing E' F'}
    {e : E' ≃ E} {i j k l m : E}
    {Φ Ψ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}
    (hΦ : IsDiagonalExchangeMap G G' q e i Φ) (hΨ : IsDiagonalExchangeMap G G' q e i Ψ)
    (hsq : G.IsSquare i j k l m) (hc : j = k ∨ j = l ∨ j = m ∨ k = m ∨ (k ≠ l ∧ l ≠ m)) (h : E) :
    Φ (G'.fractionGen q (e.symm h)) = Ψ (G'.fractionGen q (e.symm h)) := by
  obtain ⟨t₁, t₂, t₃, t₄⟩ := not_three_sides_of_square hsq
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := hΦ.2 j k l m hsq
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉⟩ := hΨ.2 j k l m hsq
  by_cases hh : h = i ∨ (h ≠ j ∧ h ≠ k ∧ h ≠ l ∧ h ≠ m)
  · by_cases hi : h = i
    · subst hi; exact a₀.trans b₀.symm
    · obtain ⟨n₁, n₂, n₃, n₄⟩ := hh.resolve_left hi
      exact (a₁ h hi n₁ n₂ n₃ n₄).trans (b₁ h hi n₁ n₂ n₃ n₄).symm
  have hs : h = j ∨ h = k ∨ h = l ∨ h = m :=
    Decidable.byContradiction fun hne => hh (Or.inr (by simpa only [not_or] using hne))
  clear hh a₀ b₀ a₁ b₁
  rcases eq_or_ne j k with e₁ | e₁
  · subst e₁
    by_cases e₂ : l = m
    · subst e₂
      obtain ⟨u₁, u₂⟩ := a₆ rfl rfl
      obtain ⟨v₁, v₂⟩ := b₆ rfl rfl
      rcases hs with rfl | rfl | rfl | rfl
      exacts [u₁.trans v₁.symm, u₁.trans v₁.symm, u₂.trans v₂.symm, u₂.trans v₂.symm]
    · obtain ⟨u₁, u₂, u₃⟩ := a₄ rfl e₂
      obtain ⟨v₁, v₂, v₃⟩ := b₄ rfl e₂
      rcases hs with rfl | rfl | rfl | rfl
      exacts [u₁.trans v₁.symm, u₁.trans v₁.symm, u₂.trans v₂.symm, u₃.trans v₃.symm]
  rcases eq_or_ne j l with e₂ | e₂
  · subst e₂
    by_cases e₃ : k = m
    · subst e₃
      obtain ⟨u₁, u₂⟩ := a₅ rfl rfl
      obtain ⟨v₁, v₂⟩ := b₅ rfl rfl
      rcases hs with rfl | rfl | rfl | rfl
      exacts [u₁.trans v₁.symm, u₂.trans v₂.symm, u₁.trans v₁.symm, u₂.trans v₂.symm]
    · obtain ⟨u₁, u₂, u₃⟩ := a₃ rfl e₃
      obtain ⟨v₁, v₂, v₃⟩ := b₃ rfl e₃
      rcases hs with rfl | rfl | rfl | rfl
      exacts [u₁.trans v₁.symm, u₂.trans v₂.symm, u₁.trans v₁.symm, u₃.trans v₃.symm]
  rcases eq_or_ne j m with e₃ | e₃
  · subst e₃
    by_cases e₄ : k = l
    · subst e₄
      obtain ⟨u₁, u₂⟩ := a₉ rfl rfl
      obtain ⟨v₁, v₂⟩ := b₉ rfl rfl
      rcases hs with rfl | rfl | rfl | rfl
      exacts [u₁.trans v₁.symm, u₂.trans v₂.symm, u₂.trans v₂.symm, u₁.trans v₁.symm]
    · obtain ⟨u₁, u₂, u₃⟩ := a₈ rfl e₄
      obtain ⟨v₁, v₂, v₃⟩ := b₈ rfl e₄
      rcases hs with rfl | rfl | rfl | rfl
      exacts [u₁.trans v₁.symm, u₂.trans v₂.symm, u₃.trans v₃.symm, u₁.trans v₁.symm]
  rcases eq_or_ne k m with e₄ | e₄
  · subst e₄
    obtain ⟨u₁, u₂, u₃⟩ := a₇ rfl e₂
    obtain ⟨v₁, v₂, v₃⟩ := b₇ rfl e₂
    rcases hs with rfl | rfl | rfl | rfl
    exacts [u₁.trans v₁.symm, u₃.trans v₃.symm, u₂.trans v₂.symm, u₃.trans v₃.symm]
  obtain ⟨e₅, e₆⟩ : k ≠ l ∧ l ≠ m :=
    (((hc.resolve_left e₁).resolve_left e₂).resolve_left e₃).resolve_left e₄
  obtain ⟨u₁, u₂, u₃, u₄⟩ := a₂ e₁ e₂ e₃ e₅ e₄ e₆
  obtain ⟨v₁, v₂, v₃, v₄⟩ := b₂ e₁ e₂ e₃ e₅ e₄ e₆
  rcases hs with rfl | rfl | rfl | rfl
  exacts [u₁.trans v₁.symm, u₂.trans v₂.symm, u₃.trans v₃.symm, u₄.trans v₄.symm]

/-- The rule of a diagonal exchange determines its map. -/
theorem IsDiagonalExchangeMap.eq {G : TriangleGluing E F} {G' : TriangleGluing E' F'} {e : E' ≃ E}
    {i : E} {Φ Ψ : FractionRing q G'.skewAdjacency →ₐ[R] FractionRing q G.skewAdjacency}
    (hΦ : IsDiagonalExchangeMap G G' q e i Φ) (hΨ : IsDiagonalExchangeMap G G' q e i Ψ) :
    Φ = Ψ := by
  obtain ⟨j, k, l, m, T₁, T₂, -, hne, r₁, r₂, -⟩ := hΦ.1
  refine fractionAlgHom_ext_gen fun g => ?_
  obtain ⟨h, rfl⟩ := e.symm.surjective g
  by_cases hc : j = k ∨ j = l ∨ j = m ∨ k = m ∨ (k ≠ l ∧ l ≠ m)
  · exact hΦ.eq_fractionGen q hΨ ⟨T₁, T₂, hne, r₁, r₂⟩ hc h
  · refine hΦ.eq_fractionGen q hΨ ⟨T₂, T₁, hne.symm, r₂, r₁⟩ ?_ h
    rcases eq_or_ne l m with e' | e'
    · exact Or.inl e'
    rcases eq_or_ne k l with e'' | e''
    · exact Or.inr (Or.inr (Or.inl e''.symm))
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr ⟨e'', e'⟩)))) hc

variable (G : TriangleGluing E F)

omit [DecidableEq E] in
/-- The value of the form at two basis exponents. -/
theorem single_dotProduct_mulVec_single [DecidableEq E] (a b : E) :
    (Pi.single a 1 : E → ℤ) ⬝ᵥ G.skewAdjacency.mulVec (Pi.single b 1) = G.skewAdjacency a b := by
  simp [Matrix.mulVec_single]

/-- The transvection of the form of a gluing at a basis exponent, on a basis exponent. -/
theorem transvection_single_single (a b : E) :
    transvection G.skewAdjacency (Pi.single a 1) (Pi.single b 1) =
      Pi.single b 1 - G.skewAdjacency a b • Pi.single a 1 := by
  rw [← G.single_dotProduct_mulVec_single a b]
  rfl

/-- The change of exponents of an exchange, on a basis exponent, with named edge types equal. -/
theorem exchangeExponent_refl_single (i k m h : E) :
    exchangeExponent (Equiv.refl E) i k m (Pi.single h 1) =
      Pi.single h 1 + exchangeShift i k m h • Pi.single i 1 := by
  have := exchangeExponent_single (Equiv.refl E) i k m h
  rw [← mul_one (exchangeShift i k m h), ← smul_eq_mul, Pi.single_smul] at this
  simpa [-zsmul_eq_mul] using this

/-- `ExchangedForm G G' i k m`: the skew adjacency matrix of `G'` is that of `G` after the
exchange of `i` with sides `k, m`. -/
abbrev ExchangedForm (G' : TriangleGluing E F') (i k m : E) : Prop :=
  ∀ h g, G'.skewAdjacency ((Equiv.refl E).symm h) ((Equiv.refl E).symm g) = G.skewAdjacency h g +
    exchangeShift i k m h * G.skewAdjacency i g - exchangeShift i k m g * G.skewAdjacency i h

variable {G} {G₁ : TriangleGluing E F₁} {G₂ : TriangleGluing E F₂} {G₃ : TriangleGluing E F₃}
variable {G₄ : TriangleGluing E F₄} {G₅ : TriangleGluing E F₅} {G' : TriangleGluing E F'}

/-- The change of lattice of an exchange moves past a mutation endomorphism. -/
theorem mapFraction_exchangeExponent_mutationAlgHom {i k m : E} (hk : k ≠ i) (hm : m ≠ i)
    (hG : G.ExchangedForm G' i k m) (w : E → ℤ) (hw : w ≠ 0)
    (z : FractionRing q G'.skewAdjacency) :
    mapFraction (exchangeExponent (Equiv.refl E) i k m)
        (fun a b => congrArg (q ^ ·) (dotProduct_mulVec_exchangeExponent _ i k m hG a b))
        (exchangeExponent_injective _ hk hm)
        (mutationAlgHom G'.skewAdjacency_transpose w hw z) =
      mutationAlgHom G.skewAdjacency_transpose (exchangeExponent (Equiv.refl E) i k m w)
        ((map_ne_zero_iff _ (exchangeExponent_injective _ hk hm)).2 hw)
        (mapFraction (exchangeExponent (Equiv.refl E) i k m)
          (fun a b => congrArg (q ^ ·) (dotProduct_mulVec_exchangeExponent _ i k m hG a b))
          (exchangeExponent_injective _ hk hm) z) :=
  AlgHom.congr_fun (mapFraction_comp_mutationAlgHom G'.skewAdjacency_transpose
    G.skewAdjacency_transpose _ (exchangeExponent_injective _ hk hm)
    (dotProduct_mulVec_exchangeExponent _ _ _ _ hG) w hw) z

/-- An exchange followed by the exchange back fixes every generator: if `i` has sides `j, k, l, m`
in the first gluing, it is exchanged back with `j, l` in the places of `k, m`. -/
theorem exchangeHom_involution [Fintype F] {i j k l m : E} (hsq : G.IsSquare i j k l m)
    (hk : k ≠ i) (hm : m ≠ i) (hj : j ≠ i) (hl : l ≠ i)
    (h₁ : G.ExchangedForm G₁ i k m) (h₂ : G₁.ExchangedForm G₂ i j l) (h : E) :
    G.exchangeHom q G₁ (Equiv.refl E) hk hm h₁
      (G₁.exchangeHom q G₂ (Equiv.refl E) hj hl h₂ (G₂.fractionGen q h)) = G.fractionGen q h := by
  have hii : G.skewAdjacency i i = 0 := by simp [skewAdjacency]
  have hneg : exchangeExponent (Equiv.refl E) i k m (Pi.single i 1) = -Pi.single i 1 := by
    rw [exchangeExponent_refl_single,
      show exchangeShift i k m i = -2 by simp [exchangeShift, hk, hm]]
    module
  simp only [exchangeHom]
  rw [← AlgHom.comp_apply, mutationAlgHom_mapFraction_comp _ _ _ _ _ _ _
    _ (dotProduct_mulVec_exchangeExponent _ i k m h₁) _ _
    (dotProduct_mulVec_exchangeExponent _ i j l h₂)]
  simp only [hneg]
  rw [mutationAlgHom_comp_neg, AlgHom.comp_apply, fractionGen, fractionGen, gen, gen,
    mapFraction_monomial, mapFraction_monomial, AddMonoidHom.comp_apply,
    exchangeExponent_refl_single, map_add, map_zsmul, exchangeExponent_refl_single,
    exchangeExponent_refl_single, map_add, map_add, map_zsmul, map_zsmul, map_add, map_zsmul,
    transvection_single_single, transvection_single_single, hii,
    skewAdjacency_row_of_square hsq]
  congr 2
  have hci : exchangeShift i k m i = -2 := by simp [exchangeShift, hk, hm]
  rw [hci]
  by_cases hh : i = h
  · subst hh
    simp only [exchangeShift, if_neg hj, if_neg hk, if_neg hl, if_neg hm, if_pos]
    module
  · simp only [exchangeShift, if_neg hh]
    module

/-- Exchanges of two edges neither of which is a side of the square of the other commute: `a` has
sides `k, m` and `b` has `k', m'` in the places that gain, before and after the other exchange. -/
theorem exchangeHom_comm {a b k m k' m' : E} (hab : G.skewAdjacency a b = 0) (hne : a ≠ b)
    (hk : k ≠ a) (hm : m ≠ a) (hk' : k' ≠ b) (hm' : m' ≠ b)
    (hkb : k ≠ b) (hmb : m ≠ b) (hka : k' ≠ a) (hma : m' ≠ a)
    (h₁ : G.ExchangedForm G₁ a k m) (h₂ : G₁.ExchangedForm G₂ b k' m')
    (h₃ : G.ExchangedForm G₃ b k' m') (h₄ : G₃.ExchangedForm G₄ a k m) (h : E) :
    G.exchangeHom q G₁ (Equiv.refl E) hk hm h₁
      (G₁.exchangeHom q G₂ (Equiv.refl E) hk' hm' h₂ (G₂.fractionGen q h)) =
    G.exchangeHom q G₃ (Equiv.refl E) hk' hm' h₃
      (G₃.exchangeHom q G₄ (Equiv.refl E) hk hm h₄ (G₄.fractionGen q h)) := by
  have e₁ : exchangeShift a k m b = 0 := by simp [exchangeShift, hkb, hmb, hne]
  have e₂ : exchangeShift b k' m' a = 0 := by simp [exchangeShift, hka, hma, hne.symm]
  have f₁ : exchangeExponent (Equiv.refl E) a k m (Pi.single b 1) = Pi.single b 1 := by
    rw [exchangeExponent_refl_single, e₁, zero_smul, add_zero]
  have f₂ : exchangeExponent (Equiv.refl E) b k' m' (Pi.single a 1) = Pi.single a 1 := by
    rw [exchangeExponent_refl_single, e₂, zero_smul, add_zero]
  simp only [exchangeHom]
  rw [← AlgHom.comp_apply, mutationAlgHom_mapFraction_comp _ _ _ _ _ _ _
    _ (dotProduct_mulVec_exchangeExponent _ a k m h₁) _ _
    (dotProduct_mulVec_exchangeExponent _ b k' m' h₂)]
  conv_rhs =>
    rw [← AlgHom.comp_apply, mutationAlgHom_mapFraction_comp _ _ _ _ _ _
      _ _ (dotProduct_mulVec_exchangeExponent _ b k' m' h₃) _ _
      (dotProduct_mulVec_exchangeExponent _ a k m h₄)]
  simp only [f₁, f₂]
  rw [mutationAlgHom_comm _ _ _ _ _ ((G.single_dotProduct_mulVec_single a b).trans hab)]
  simp only [AlgHom.comp_apply, fractionGen, gen, mapFraction_monomial, AddMonoidHom.comp_apply]
  congr 4
  simp only [exchangeExponent_refl_single, map_add, map_zsmul, e₁, e₂, zero_smul, add_zero]
  abel

/-- The pentagon relation. In `G` the pentagon with sides `s 0, …, s 4`, met anticlockwise, has
the diagonals `a` and `b` from its first corner, with `a` before `b`, so that the rows of `a` and
`b` are `hrowa`, `hrowb`; the diagonals are exchanged in turn, `a, b, a, b, a`, with the sides in
the places that gain as displayed. Then each generator goes to that of its edge with `a` and `b`
exchanged; any of the sides may coincide. -/
theorem exchangeHom_pentagon {a b : E} {s : Fin 5 → E} (hab : a ≠ b) (hsa : ∀ t, s t ≠ a)
    (hsb : ∀ t, s t ≠ b)
    (hrowa : ∀ g, G.skewAdjacency a g = -(if s 2 = g then 1 else 0) +
      (if s 1 = g then 1 else 0) - (if s 0 = g then 1 else 0) + (if b = g then 1 else 0))
    (hrowb : ∀ g, G.skewAdjacency b g = -(if a = g then 1 else 0) + (if s 4 = g then 1 else 0) -
      (if s 3 = g then 1 else 0) + (if s 2 = g then 1 else 0))
    (h₁ : G.ExchangedForm G₁ a (s 1) b) (h₂ : G₁.ExchangedForm G₂ b (s 4) a)
    (h₃ : G₂.ExchangedForm G₃ a (s 2) b) (h₄ : G₃.ExchangedForm G₄ b (s 0) a)
    (h₅ : G₄.ExchangedForm G₅ a (s 3) b) (h : E) :
    G.exchangeHom q G₁ (Equiv.refl E) (hsa 1) hab.symm h₁
      (G₁.exchangeHom q G₂ (Equiv.refl E) (hsb 4) hab h₂
        (G₂.exchangeHom q G₃ (Equiv.refl E) (hsa 2) hab.symm h₃
          (G₃.exchangeHom q G₄ (Equiv.refl E) (hsb 0) hab h₄
            (G₄.exchangeHom q G₅ (Equiv.refl E) (hsa 3) hab.symm h₅ (G₅.fractionGen q h))))) =
      G.fractionGen q (Equiv.swap a b h) := by
  have hσab : G.skewAdjacency a b = 1 := by simp [hrowa b, hsb]
  have hσba : G.skewAdjacency b a = -1 := by simp [hrowb a, hsa]
  have hσaa : G.skewAdjacency a a = 0 := by simp [skewAdjacency]
  have hσbb : G.skewAdjacency b b = 0 := by simp [skewAdjacency]
  set H₁ := exchangeExponent (Equiv.refl E) a (s 1) b with hH₁
  set H₂ := exchangeExponent (Equiv.refl E) b (s 4) a with hH₂
  set H₃ := exchangeExponent (Equiv.refl E) a (s 2) b with hH₃
  set H₄ := exchangeExponent (Equiv.refl E) b (s 0) a with hH₄
  set H₅ := exchangeExponent (Equiv.refl E) a (s 3) b with hH₅
  set A : E → ℤ := Pi.single a 1 with hA
  set B : E → ℤ := Pi.single b 1 with hB
  have cab : ∀ {x : E}, x ≠ a → exchangeShift a x b b = 1 + if x = b then 1 else 0 := fun _ => by
    simp [exchangeShift, hab, add_comm]
  have cba : ∀ {x : E}, x ≠ b → exchangeShift b x a a = 1 + if x = a then 1 else 0 := fun _ => by
    simp [exchangeShift, hab.symm, add_comm]
  have iA : ∀ x : E, x ≠ a → x ≠ b → exchangeExponent (Equiv.refl E) a x b A = -A ∧
      exchangeExponent (Equiv.refl E) a x b B = A + B ∧
      exchangeExponent (Equiv.refl E) b x a A = A + B ∧
      exchangeExponent (Equiv.refl E) b x a B = -B := fun x xa xb => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [exchangeExponent_refl_single, exchangeShift] <;>
      simp only [xa, xb, hab, hab.symm, if_false, if_true, hA, hB] <;> module
  obtain ⟨a₁, b₁, -, -⟩ := iA (s 1) (hsa 1) (hsb 1)
  obtain ⟨-, -, a₂, b₂⟩ := iA (s 4) (hsa 4) (hsb 4)
  obtain ⟨a₃, b₃, -, -⟩ := iA (s 2) (hsa 2) (hsb 2)
  obtain ⟨-, -, a₄, b₄⟩ := iA (s 0) (hsa 0) (hsb 0)
  rw [← hH₁] at a₁ b₁
  rw [← hH₂] at a₂ b₂
  rw [← hH₃] at a₃ b₃
  rw [← hH₄] at a₄ b₄
  have v₂ : H₁ B = A + B := b₁
  have v₃ : H₁ (H₂ A) = B := by simp only [map_add, a₁, b₁, a₂]; abel
  have v₄ : H₁ (H₂ (H₃ B)) = -A := by
    simp only [map_add, map_neg, a₁, b₁, a₂, b₂, b₃]; abel
  have v₅ : H₁ (H₂ (H₃ (H₄ A))) = -(A + B) := by
    simp only [map_add, map_neg, a₁, b₁, a₂, b₂, a₃, b₃, a₄]; abel
  have hA0 : A ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  have hB0 : B ≠ 0 := Pi.single_ne_zero_iff.2 one_ne_zero
  have hAB : A + B ≠ 0 := fun h₀ => by simpa [A, B, hab] using congrFun h₀ a
  simp only [exchangeHom]
  rw [← AlgHom.comp_apply ((mutationAlgHom G₃.skewAdjacency_transpose _ _).comp _),
    mutationAlgHom_mapFraction_comp _ _ _ _ _ _ _ _
      (dotProduct_mulVec_exchangeExponent _ b (s 0) a h₄) _ _
      (dotProduct_mulVec_exchangeExponent _ a (s 3) b h₅)]
  simp only [AlgHom.comp_apply, fractionGen, gen, mapFraction_monomial, AddMonoidHom.comp_apply]
  rw [mapFraction_exchangeExponent_mutationAlgHom q (hsa 2) hab.symm h₃,
    mapFraction_exchangeExponent_mutationAlgHom q (hsa 2) hab.symm h₃,
    mapFraction_exchangeExponent_mutationAlgHom q (hsb 4) hab h₂,
    mapFraction_exchangeExponent_mutationAlgHom q (hsb 4) hab h₂,
    mapFraction_exchangeExponent_mutationAlgHom q (hsb 4) hab h₂,
    mapFraction_exchangeExponent_mutationAlgHom q (hsa 1) hab.symm h₁,
    mapFraction_exchangeExponent_mutationAlgHom q (hsa 1) hab.symm h₁,
    mapFraction_exchangeExponent_mutationAlgHom q (hsa 1) hab.symm h₁,
    mapFraction_exchangeExponent_mutationAlgHom q (hsa 1) hab.symm h₁,
    mapFraction_monomial, mapFraction_monomial, mapFraction_monomial]
  simp only [← hH₁, ← hH₂, ← hH₃, ← hH₄, ← hH₅, ← hA, ← hB, v₂, v₃, v₄, v₅]
  rw [mutationAlgHom_five G.skewAdjacency_transpose A B hA0 hB0 hAB
    ((G.single_dotProduct_mulVec_single a b).trans hσab)]
  congr 2
  have tA : transvection G.skewAdjacency B (transvection G.skewAdjacency A A) = A + B := by
    rw [hA, hB, transvection_single_single, hσaa, zero_smul, sub_zero, transvection_single_single,
      hσba]
    module
  have tB : transvection G.skewAdjacency B (transvection G.skewAdjacency A B) = -A := by
    rw [hA, hB, transvection_single_single, hσab, map_sub, map_zsmul, transvection_single_single,
      transvection_single_single, hσba, hσbb]
    module
  rcases eq_or_ne h a with rfl | ha'
  · rw [Equiv.swap_apply_left, hH₅, exchangeExponent_refl_single, ← hA, ← hB,
      show exchangeShift h (s 3) b h = -2 by simp [exchangeShift, hsa, hab.symm]]
    simp only [map_add, map_zsmul, map_neg, a₁, b₁, a₂, b₂, a₃, b₃, a₄, tA, tB]
    module
  rcases eq_or_ne h b with rfl | hb'
  · rw [Equiv.swap_apply_right, hH₅, exchangeExponent_refl_single, ← hA, ← hB,
      show exchangeShift a (s 3) h h = 1 by simp [exchangeShift, hsb, hab]]
    simp only [map_add, map_zsmul, map_neg, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄, tA, tB]
    module
  rw [Equiv.swap_apply_of_ne_of_ne ha' hb']
  have th : transvection G.skewAdjacency B (transvection G.skewAdjacency A (Pi.single h 1)) =
      Pi.single h 1 - G.skewAdjacency b h • B - G.skewAdjacency a h • (A + B) := by
    rw [hA, hB, transvection_single_single, map_sub, map_zsmul, transvection_single_single,
      transvection_single_single, hσba]
    module
  have sh : ∀ x i j : E, i ≠ h → j ≠ h → exchangeShift i x j h = if x = h then 1 else 0 :=
    fun x i j hi hj => by simp [exchangeShift, hi, hj]
  have c₁ : H₁ (Pi.single h 1) = _ := exchangeExponent_refl_single a (s 1) b h
  have c₂ : H₂ (Pi.single h 1) = _ := exchangeExponent_refl_single b (s 4) a h
  have c₃ : H₃ (Pi.single h 1) = _ := exchangeExponent_refl_single a (s 2) b h
  have c₄ : H₄ (Pi.single h 1) = _ := exchangeExponent_refl_single b (s 0) a h
  have c₅ : H₅ (Pi.single h 1) = _ := exchangeExponent_refl_single a (s 3) b h
  simp only [c₁, c₂, c₃, c₄, c₅, map_add, map_zsmul]
  simp only [← hA, ← hB, sh _ a b ha'.symm hb'.symm, sh _ b a hb'.symm ha'.symm, a₁, b₁, a₂, b₂,
    a₃, b₃, a₄, map_add, map_neg, tA, tB, th, hrowa h, hrowb h,
    if_neg ha'.symm, if_neg hb'.symm]
  module

end TriangleGluing

end Canon
