import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredLinkInvariance

/-!
# Coloured numbers of links that differ only in their framings

Braids that close, with labels, to one link with two framings have coloured numbers that differ by
the twists of the colours, to the differences of the framing numbers.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_zpow_mul_of_labelEquiv`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_mul_of_isLabelledClosure_reframed`
-/

noncomputable section

namespace Canon.LusztigSpecialisation

open BraidGroup BraidWord TracedBraid

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

/-- The self crossings of the strands of a closure add up the twists of the framings. -/
theorem crossingLabelSum_selfCrossingExponent {F : SpatialFramedLink}
    {g : Fin F.numComponents → I → ℕ} {n : ℕ} {u : BraidWord n} {f : Fin n → Fin F.numComponents}
    (hl : (ofWord u).IsLabelledClosure F f) :
    crossingLabelSum (selfCrossingExponent D g) u f =
      ∑ j, F.framingNumber j * weylTwistExponent D (g j) := by
  classical
  refine (hl.crossingLabelSum_eq selfCrossingExponent_comm id).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [selfCrossingExponent, Ne.symm hl])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp [selfCrossingExponent, SpatialFramedLink.linkingMatrix]

/-- A braid that differs by labelled Markov moves from a closure of a framed link has the coloured
number of the link, up to the twists of the framings and of its own self crossings. -/
theorem IsColouredInvariant.eq_zpow_mul_of_labelEquiv (hD : D.IsFiniteType) {F : SpatialFramedLink}
    {g : Fin F.numComponents → I → ℕ} {n m : ℕ} {β : BraidGroup n} {w' : BraidWord m}
    {f : Fin n → Fin F.numComponents} {f' : Fin m → Fin F.numComponents}
    (hl : β.IsLabelledClosure F f) {h₁ h₂ : ℕ → Fin F.numComponents}
    (hh₁ : ∀ p : Fin n, h₁ p = f p) (hh₂ : ∀ p : Fin m, h₂ p = f' p)
    (h : LabelEquiv 0 ((⟨n, β⟩ : Σ n, BraidGroup n), h₁) (⟨m, ofWord w'⟩, h₂)) {a b : k}
    (ha : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β f a)
    (hb : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) (ofWord w') f' b) :
    a = ((s ^ ((∑ j, F.framingNumber j * weylTwistExponent D (g j)) -
        crossingLabelSum (selfCrossingExponent D g) w' f') : kˣ) : k) * b := by
  classical
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  set ζ₀ : (RatFunc ℚ)ˣ := qVar ^ D.weightDenominator with hζ₀def
  have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
    simpa using evalLaurent_qVar_pow_injective one_pos
  obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD (s := qVar) hζ₀def.symm (ofWord u) f
    ha.2.2.2.1
  obtain ⟨z', hz'⟩ := exists_isColouredInvariant_weylModule g hD (s := qVar) hζ₀def.symm
    (ofWord w') f' hb.2.2.2.1
  refine IsColouredInvariant.eq_zpow_mul_of_generic hD hq ?_ hz' ha hb
  suffices e : z = ((qVar ^ ((∑ j, F.framingNumber j * weylTwistExponent D (g j)) -
      crossingLabelSum (selfCrossingExponent D g) w' f') : (RatFunc ℚ)ˣ) : RatFunc ℚ) * z' from
    e ▸ hz
  have e := IsColouredInvariant.eq_of_labelEquiv (g := g) (evalLaurent_qVar_pow_injective
    D.weightDenominator_pos) hD hζ₀def.symm h (w := u) (w' := w') rfl rfl (a := z) (b := z')
    (by simpa only [hh₁] using hz) (by simpa only [hh₂] using hz')
  simp only [hh₁, hh₂] at e
  rw [crossingLabelSum_selfCrossingExponent hl] at e
  rw [zpow_sub, Units.val_mul, Units.val_inv_eq_inv_val, mul_right_comm, ← div_eq_mul_inv,
    eq_div_iff (Units.ne_zero _)]
  linear_combination e

/-- Changing the framings of a link multiplies its coloured numbers by powers of the twists. -/
theorem IsColouredInvariant.eq_mul_of_isLabelledClosure_reframed (hD : D.IsFiniteType) {M : Link}
    {φ φ' : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ i, IsFraming (M.curve i) (φ i)} {hφ' : ∀ i, IsFraming (M.curve i) (φ' i)}
    {g : Fin M.numComponents → I → ℕ} {n m : ℕ} {β : BraidGroup n} {γ : BraidGroup m}
    {f : Fin n → Fin M.numComponents} {f' : Fin m → Fin M.numComponents}
    (hl : β.IsLabelledClosure ⟨M, φ, hφ⟩ f) (hl' : γ.IsLabelledClosure ⟨M, φ', hφ'⟩ f') {a b : k}
    (ha : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β f a)
    (hb : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) γ f' b) :
    b = ((s ^ ∑ j, ((⟨M, φ', hφ'⟩ : SpatialFramedLink).framingNumber j -
        (⟨M, φ, hφ⟩ : SpatialFramedLink).framingNumber j) * weylTwistExponent D (g j) : kˣ) : k) *
      a := by
  classical
  rcases isEmpty_or_nonempty (Fin M.numComponents) with hJ | ⟨⟨j⟩⟩
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun hn => hJ.false (f ⟨0, hn⟩)
    obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hn => hJ.false (f' ⟨0, hn⟩)
    obtain ⟨u, rfl⟩ := ofWord_surjective β
    obtain ⟨u', rfl⟩ := ofWord_surjective γ
    obtain rfl : u = u' := by
      rcases u with _ | ⟨l, _⟩
      · rcases u' with _ | ⟨l, _⟩
        · rfl
        · exact l.1.elim0
      · exact l.1.elim0
    obtain rfl : f = f' := Subsingleton.elim _ _
    simp [ha.unique hD hb]
  let ext : ∀ {n : ℕ}, (Fin n → Fin M.numComponents) → ℕ → Fin M.numComponents := fun h q =>
    if hq : q < _ then h ⟨q, hq⟩ else j
  have hext : ∀ {n : ℕ} (h : Fin n → Fin M.numComponents) (p : Fin n), ext h p = h p :=
    fun h p => dif_pos p.isLt
  obtain ⟨u, rfl⟩ := ofWord_surjective β
  have h := hl'.labelEquiv hl (hext f') (hext f)
  have e := IsColouredInvariant.eq_zpow_mul_of_labelEquiv (g := g) hD (F := ⟨M, φ', hφ'⟩) hl'
    (hext f') (hext f) h hb ha
  rw [crossingLabelSum_selfCrossingExponent hl] at e
  rw [e]
  congr 4
  simp only [sub_mul, Finset.sum_sub_distrib]

end Canon.LusztigSpecialisation

end
