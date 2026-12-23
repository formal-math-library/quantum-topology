import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Slide.OrientedBraidForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.CableSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ReversedValues
import Canon.Other.Proofs.Manifold.Surgery.OrientedSlide

/-!
# The colour `Ω_g` at the root of a level is a strong handle slide colour

At the root of a level a component coloured `Ω_g` may be slid over by any other component, whatever
the colours of the others, and `Ω_g` does not see directions. So it is a strong handle slide
colour.

## Main results

* `Canon.SpatialFramedLink.IsBandedAlong.sum_prod_mul_eq`
* `Canon.CartanDatum.IsNormalisedSimple.isStrongHandleSlideColour_kirbyCandidate`
-/

noncomputable section

namespace Canon

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

namespace SpatialFramedLink

/-- **A banding at the root of a level.** The weighted sums of the values in the weights of the
alcove agree when the weights at the component slid over are a multiple of the quantum
dimensions, and the banded component keeps its direction or is weighted like that one. -/
theorem IsBandedAlong.sum_prod_mul_eq (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}]
    {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
    {i j : Fin A.numComponents} {ε : ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hAB : A.IsBandedAlong B e i j ε ψ)
    (K : Fin A.numComponents → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ)
    {c : ℂ} (hK : ∀ a, K j a = c * D.levelCharacter ℓ a.1 0)
    (hi : KeepsFraming (ψ '' bandCube) (A.curve i) (deriv (A.curve i))
        (B.curve (e i)) (deriv (B.curve (e i))) ∨ K i = K j)
    {x y : (Fin A.numComponents →
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ}
    (hx : ∀ h, D.IsLinkColourValue (D.kirbyLevelRoot ℓ) A
      (fun l => Finsupp.single (h l).1 1) (x h))
    (hy : ∀ h, D.IsLinkColourValue (D.kirbyLevelRoot ℓ) B
      (fun l => Finsupp.single (h (e.symm l)).1 1) (y h)) :
    ∑ h, (∏ l, K l (h l)) * x h = ∑ h, (∏ l, K l (h l)) * y h := by
  classical
  obtain ⟨σ, hσ0, hσ⟩ := hD.exists_alcoveDuality hℓd hℓ
  obtain ⟨n, u, w, e₀, M, f, s, N, d, L, g, φ, hφ, r, e₁, r', e₂, χ, hA, hB, he, hr, hri, hf,
    hlow, hup, hs, hN, hd, hg, hlab, hfr⟩ := hAB.exists_word
  have hij : e₁ i ≠ e₁ j := fun h => hAB.1 (e₁.injective h)
  -- turning the colours of reversed components, on the components of `M`
  let τ : Bool → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} ≃
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} :=
    fun b => bif b then σ else Equiv.refl _
  have hτ : ∀ b a, τ b a = if b then σ a else a := fun b a => by cases b <;> rfl
  let Φ : (Fin A.numComponents → Bool) → (Fin M.numComponents →
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) ≃ (Fin A.numComponents →
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) := fun ρ =>
    (Equiv.arrowCongr e₁.symm (Equiv.refl _)).trans (Equiv.piCongrRight fun k => τ (ρ k))
  have hΦ : ∀ ρ ψ k, Φ ρ ψ k = τ (ρ k) (ψ (e₁ k)) := fun ρ ψ k => rfl
  have hKτ : ∀ b a, K j (τ b a) = K j a := fun b a => by
    cases b
    · rfl
    · rw [hK, hK]
      exact congrArg (c * ·) (hσ0 a)
  have key := hD.sum_prod_mul_eq_of_slide hℓd hℓ hij hf hlow hup hs hN hd hg χ hlab hfr
    (fun l a => K (e₁.symm l) (τ (r (e₁.symm l)) a)) (c := c)
    (fun a => by simp only [e₁.symm_apply_apply, hKτ, hK])
    (x := fun ψ => x (Φ r ψ)) (y := fun ψ => y (Φ (r' ∘ e) ψ)) (fun ψ => by
      obtain ⟨z, hz⟩ := CartanDatum.exists_isLinkColourValue hD.1.1 (D.kirbyLevelRoot ℓ)
        (A.reverseComponents r) fun k => Finsupp.single (ψ (e₁ k)).1 1
      have hxz : x (Φ r ψ) = z := (hx _).unique (by
        simpa only [hΦ, hτ] using hσ A r (fun k => ψ (e₁ k)) z hz)
      rw [hxz]
      convert hz.of_isIsotopicVia hA using 4 with l
      exact congrArg (fun k => Finsupp.single (ψ k).1 (1 : ℂ))
        (e₁.apply_symm_apply l).symm) fun ψ => by
      obtain ⟨z, hz⟩ := CartanDatum.exists_isLinkColourValue hD.1.1 (D.kirbyLevelRoot ℓ)
        (B.reverseComponents r') fun l => Finsupp.single (ψ (e₁ (e.symm l))).1 1
      have hyz : y (Φ (r' ∘ e) ψ) = z := (hy _).unique (by
        simpa only [hΦ, hτ, Function.comp_apply, e.apply_symm_apply] using
          hσ B r' (fun l => ψ (e₁ (e.symm l))) z hz)
      have h₂ : ∀ l, e₁ (e.symm (e₂.symm l)) = χ.symm l := fun l => by
        rw [χ.eq_symm_apply, ← he, e.apply_symm_apply, e₂.apply_symm_apply]
      rw [hyz]
      convert hz.of_isIsotopicVia hB using 4 with l
      exact congrArg (fun k => Finsupp.single (ψ k).1 (1 : ℂ)) (h₂ l).symm
  have hKr : ∀ k a, K k (τ (r' (e k)) a) = K k (τ (r k) a) := fun k a => by
    rcases eq_or_ne k i with rfl | hk
    · rcases hi with hi | hi
      · rw [hri hi]
      · rw [hi, hKτ, hKτ]
    · rw [hr k hk]
  have hsum : ∀ (ρ : Fin A.numComponents → Bool), (∀ k a, K k (τ (ρ k) a) = K k (τ (r k) a)) →
      ∀ v : (Fin A.numComponents →
        {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ,
      ∑ h, (∏ l, K l (h l)) * v h =
        ∑ ψ, (∏ l, K (e₁.symm l) (τ (r (e₁.symm l)) (ψ l))) * v (Φ ρ ψ) := fun ρ hρ v => by
    rw [← (Φ ρ).sum_comp]
    refine Finset.sum_congr rfl fun ψ _ => congrArg (· * _) ?_
    rw [← e₁.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [e₁.symm_apply_apply, hΦ]
    exact hρ k _
  rw [hsum r (fun _ _ => rfl) x, hsum (r' ∘ e) hKr y]
  exact key

end SpatialFramedLink

namespace CartanDatum

/-- **The colour `Ω_g` at the root of a level is a strong handle slide colour.** -/
theorem IsNormalisedSimple.isStrongHandleSlideColour_kirbyCandidate (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) :
    D.IsStrongHandleSlideColour (D.kirbyLevelRoot ℓ) (D.kirbyCandidate (D.kirbyLevelRoot ℓ)) := by
  classical
  have hfin := hD.1.1
  have hℓ0 : ℓ ≠ 0 :=
    (lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ).ne'
  let _ : Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} :=
    (hD.1.finite_natCast_mem_fundamentalAlcove ℓ).fintype
  obtain ⟨σ, hσ0, hσ⟩ := hD.exists_alcoveDuality hℓd hℓ
  obtain ⟨a, c, -, hΩ, hexp⟩ := hD.exists_alcoveExpansion hℓd hℓ
  set ζ := D.kirbyLevelRoot ℓ
  set Ω := D.kirbyCandidate ζ
  -- a banding over a component coloured `Ω`, the others in any colours
  have slide : ∀ (A B : SpatialFramedLink) (e : Fin A.numComponents ≃ Fin B.numComponents)
      (i j : Fin A.numComponents) (ε : ℝ)
      (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (C : Fin A.numComponents → Colour I ℂ) (x y : ℂ),
      A.IsBandedAlong B e i j ε ψ → C j = Ω →
      (SpatialFramedLink.KeepsFraming (ψ '' bandCube) (A.curve i) (deriv (A.curve i))
          (B.curve (e i)) (deriv (B.curve (e i))) ∨ C i = Ω) →
      D.IsLinkColourValue ζ A C x → D.IsLinkColourValue ζ B (C ∘ e.symm) y → x = y :=
    fun A B e i j ε ψ C x y hs hj hi hx hy => by
    choose v hv using fun h : Fin A.numComponents →
        {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
      exists_isLinkColourValue hfin ζ A fun l => Finsupp.single (h l).1 1
    choose v' hv' using fun h : Fin B.numComponents →
        {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
      exists_isLinkColourValue hfin ζ B fun l => Finsupp.single (h l).1 1
    rw [hx.eq_sum_alcove hexp hv, hy.eq_sum_alcove hexp hv',
      hs.sum_prod_mul_eq hD hℓd hℓ (fun l n => (C l).sum fun w r => r * a w n) (c := c)
        (fun n => by rw [hj, hΩ]) (hi.imp_right fun hi => funext fun n => by rw [hi, hj]) hv
        (fun h => hv' (h ∘ e.symm))]
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun h => ?_
    refine congrArg (· * _) (Fintype.prod_equiv e _ _ fun l => ?_)
    simp
  -- reversals
  have reverse : ∀ (F : SpatialFramedLink) (r : Fin F.numComponents → Bool) (x y : ℂ),
      D.IsLinkColourValue ζ F (fun _ => Ω) x →
      D.IsLinkColourValue ζ (F.reverseComponents r) (fun _ => Ω) y → x = y :=
    fun F r x y hx hy => by
    choose v hv using fun h : Fin F.numComponents →
        {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
      exists_isLinkColourValue hfin ζ F fun l => Finsupp.single (h l).1 1
    choose v' hv' using fun h : Fin F.numComponents →
        {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
      exists_isLinkColourValue hfin ζ (F.reverseComponents r) fun l => Finsupp.single (h l).1 1
    rw [hx.eq_sum_alcove hexp hv, hy.eq_sum_alcove hexp hv']
    let Φ := Equiv.piCongrRight fun l => bif r l then σ else Equiv.refl _
    have hΦ : ∀ h l, Φ h l = if r l then σ (h l) else h l := fun h l => by
      show (bif r l then σ else Equiv.refl _) (h l) = _
      cases r l <;> rfl
    refine (Fintype.sum_equiv Φ _ _ fun h => ?_).symm
    refine congrArg₂ (· * ·) ?_ ((hv _).unique (by simpa only [hΦ] using hσ F r h _ (hv' h))).symm
    refine Finset.prod_congr rfl fun (l : Fin F.numComponents) _ => ?_
    show Ω.sum (fun w q => q * a w (h l)) = Ω.sum fun w q => q * a w (Φ h l)
    rw [hΩ, hΩ, hΦ]
    split_ifs
    · rw [hσ0]
    · rfl
  have unoriented : ∀ {A B : SpatialFramedLink} {x y : ℂ}, A.IsIsotopicUnoriented B →
      D.IsLinkColourValue ζ A (fun _ => Ω) x → D.IsLinkColourValue ζ B (fun _ => Ω) y → x = y :=
    fun {A B x y} h hx hy => by
    obtain ⟨r, hr⟩ := h
    obtain ⟨z, hz⟩ := exists_isLinkColourValue hfin ζ (A.reverseComponents r) fun _ => Ω
    exact (reverse A r x z hx hz).trans ((hz.of_isIsotopic hr).unique hy)
  refine ⟨⟨⟨hfin, isOfFinOrder_kirbyLevelRoot hfin.connectionIndex_pos.ne' hℓ0⟩, reverse,
    fun F F' x y h hx hy => ?_⟩,
    fun A B e i j C x y ⟨ε, ψ, hb, hdir⟩ hj _ => slide A B e i j ε ψ C x y hb hj (.inl hdir)⟩
  obtain ⟨A, B, hFA, ⟨e, i, j, ε, ψ, hb⟩, hBF⟩ := h
  obtain ⟨p, hp⟩ := exists_isLinkColourValue hfin ζ A fun _ => Ω
  obtain ⟨q, hq⟩ := exists_isLinkColourValue hfin ζ B fun _ => Ω
  exact (unoriented hFA hx hp).trans
    ((slide A B e i j ε ψ _ p q hb rfl (.inr rfl) hp hq).trans (unoriented hBF hq hy))

end CartanDatum

end Canon

end
