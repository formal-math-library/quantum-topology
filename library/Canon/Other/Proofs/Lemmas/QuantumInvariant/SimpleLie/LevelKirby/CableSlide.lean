import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredReframing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.WordSlide

/-!
# A slide in braid form at the root of a level

At the root of a level a slide of one component over another, drawn by the cable of a braid with
one curl on the slid component, keeps the sum over the colourings by the alcove of the values,
when the weights at the component slid over are a multiple of the quantum dimensions.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.sum_prod_mul_eq_of_slide`
-/

noncomputable section

namespace Canon

open BraidGroup BraidWord CableFormula LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- **The slide in braid form.** The component `i` of the closed braid `M` slides over `j`, and
the cable `L`, framed once more at the image of `i`, is the result. -/
theorem CartanDatum.IsNormalisedSimple.sum_prod_mul_eq_of_slide (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}]
    {M L : SpatialFramedLink} {i j : Fin M.numComponents} (hij : i ≠ j) {n : ℕ}
    {u w : BraidWord (n + 1)} {e : Fin (n + 1 - 1)} {f : Fin (n + 1) → Fin M.numComponents}
    (hf : IsLabelledClosure (ofWord (u ++ (e, true) :: w : BraidWord (n + 1))) M f)
    (hlow : f (toPerm (ofWord u) (left e)) = j) (hup : f (toPerm (ofWord u) (right e)) = i)
    {s : Fin (n + 1) → ℕ} (hs : ∀ p, s p = if f p = j then 2 else 1)
    {N d : ℕ} (hN : ∑ p, s p = N + 1) (hd : d = 0 ∨ d = 1)
    {g : Fin (N + 1) → Fin L.numComponents}
    (hg : IsLabelledClosure (ofWord (toWord (N + 1) (blockLetters u s ++
      ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
        blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) L g)
    (χ : Fin M.numComponents ≃ Fin L.numComponents)
    (hlab : ∀ (P : Fin (N + 1)) (p : Fin (n + 1)) (a : ℕ), a < s p →
      (P : ℕ) = blockStart s p + a → g P = χ (if f p = j ∧ a + d = 1 then i else f p))
    {φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hφ : ∀ l, IsFraming (L.curve l) (φ l)}
    (hfr : ∀ l, (⟨L.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (χ l) =
      L.framingNumber (χ l) + if l = i then 1 else 0)
    (K : Fin M.numComponents → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ)
    {c : ℂ} (hK : ∀ a, K j a = c * D.levelCharacter ℓ a.1 0)
    {x y : (Fin M.numComponents →
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ}
    (hx : ∀ h, D.IsLinkColourValue (D.kirbyLevelRoot ℓ) M
      (fun l => Finsupp.single (h l).1 1) (x h))
    (hy : ∀ h, D.IsLinkColourValue (D.kirbyLevelRoot ℓ) ⟨L.toLink, φ, hφ⟩
      (fun l => Finsupp.single (h (χ.symm l)).1 1) (y h)) :
    ∑ h, (∏ l, K l (h l)) * x h = ∑ h, (∏ l, K l (h l)) * y h := by
  classical
  have hfin := hD.1.1
  set ζ := D.quantumParameter (D.kirbyLevelRoot ℓ) with hζ
  set q := D.rMatrixRoot (D.kirbyLevelRoot ℓ) with hq
  have hqζ : q ^ D.weightDenominator = ζ := hfin.rMatrixRoot_pow _
  choose v hv using fun h : Fin M.numComponents →
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
    exists_isColouredInvariant_weylModule (k := ℂ) (fun l => (h l).1) hfin hqζ
      (ofWord (toWord (N + 1) (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
          blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) (χ.symm ∘ g)
      fun p => congrArg χ.symm ((hg.apply_eq_iff _ p).2
        (Equiv.Perm.SameCycle.refl _ _).apply_left)
  -- the twist of the new framing
  have hyv : ∀ h, y h = ((q ^ weylTwistExponent D (h i).1 : ℂˣ) : ℂ) * v h := fun h => by
    obtain ⟨m, γ, f', hl'⟩ := BraidGroup.exists_isLabelledClosure ⟨L.toLink, φ, hφ⟩
    obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule (k := ℂ)
      (fun l => (h (χ.symm l)).1) hfin hqζ _ g
      fun p => (hg.apply_eq_iff _ p).2 (Equiv.Perm.SameCycle.refl _ _).apply_left
    rw [← hz.eq_of_rename (g := fun l => (h l).1) hfin χ.symm (hv h),
      hz.eq_mul_of_isLabelledClosure_reframed (M := L.toLink) (φ := L.framing) (hφ := L.isFraming)
        hfin hg hl' ((hy h).isColouredInvariant_of_single hl'),
      Finset.sum_eq_single (χ i)]
    · rw [hfr, if_pos rfl, χ.symm_apply_apply, add_sub_cancel_left, one_mul]
    · intro l _ hl
      obtain ⟨l, rfl⟩ := χ.surjective l
      rw [hfr, if_neg fun h' => hl (congrArg χ h'), add_zero, sub_self, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  let W : (Fin M.numComponents → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ :=
    fun h => ∏ l ∈ Finset.univ.erase j, K l (h l)
  have hprod : ∀ h, ∏ l, K l (h l) = c * (weightedCharacterSum D ζ (WeylModule D ζ (h j).1) q
      D.weylVector * W h) := fun h => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hK, D.levelCharacter_zero, mul_assoc]
  have key := hD.sum_weightedCharacterSum_mul_slide hℓd hℓ
    (hfin.quantumParameter_kirbyLevelRoot ℓ) (hfin.rMatrixRoot_kirbyLevelRoot ℓ) f u w e hij W
    (fun ψ t => Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
    hf.topColours_rev (fun p p' hp hp' => (hf.apply_eq_iff p p').1 (hp.trans hp'.symm)) hlow hup s
    hs hN hd (χ.symm ∘ g)
    (fun P p a ha hP => by rw [Function.comp_apply, hlab P p a ha hP, χ.symm_apply_apply]) x v
    (fun h => (hx h).isColouredInvariant_of_single hf) hv
  calc ∑ h, (∏ l, K l (h l)) * x h
      = c * ∑ h, weightedCharacterSum D ζ (WeylModule D ζ (h j).1) q D.weylVector * W h * x h := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by rw [hprod]; ring
    _ = _ := by
        rw [key, Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => by rw [hprod, hyv]; ring

end Canon

end
