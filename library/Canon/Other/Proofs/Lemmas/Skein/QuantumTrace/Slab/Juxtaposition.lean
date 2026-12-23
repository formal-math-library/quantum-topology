import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBesideCode
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBesideTurns
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Product

/-!
# The value of slab bands side by side

The value of two straight bands side by side, the first left of the second, at two pairs of states
is the product of their values at the states.

## Main results

* `Canon.QuantumTrace.slabValue_besideShift`
-/

noncomputable section

open Set

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m n' m' a l a' l' : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ W : Fin a ⊕ Fin l → ℝ → E} {e' : Fin a' × Fin 2 ≃ Fin n' ⊕ Fin m'}
  {γ' W' : Fin a' ⊕ Fin l' → ℝ → E}

/-- The points of the tangle of a straight band are the values of its curves. -/
lemma IsStraightBand.mem_image_tangle (h : IsStraightBand e γ W) {q : E} :
    q ∈ h.tangle.image ↔ ∃ c, ∃ t ∈ slabTimes c, γ c t = q := by
  simp only [h.image_tangle, slabFramedPoints, mem_image, mem_iUnion, Prod.exists, Prod.mk.injEq]
  grind

namespace QuantumTrace

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- The value of generic straight bands with a straight juxtaposition. -/
private lemma slabValue_besideShift_of_isGeneric {L : ℝ → ℝ} (hL : ContDiff ℝ (⊤ : ℕ∞) L)
    (hL₀ : L 0 = n) (hL₁ : L 1 = m) (h : IsStraightBand e γ W) (h' : IsStraightBand e' γ' W')
    (hg : h.tangle.IsGeneric) (hg' : h'.tangle.IsGeneric) (hl : IsLeftOf γ (levelShift L γ'))
    (hb : IsStraightBand (besideEnds e e') (besideShift L (γ, W) (γ', W')).1
      (besideShift L (γ, W) (γ', W')).2)
    (s : Fin n → ℤˣ) (s' : Fin n' → ℤˣ) (t : Fin m → ℤˣ) (t' : Fin m' → ℤˣ) :
    slabValue ω (besideEnds e e') (besideShift L (γ, W) (γ', W')) (Fin.append s s')
        (Fin.append t t') =
      slabValue ω e (γ, W) s t * slabValue ω e' (γ', W') s' t' := by
  have hgb := isGeneric_besideShift hL h h' hb hl hg hg'
  obtain ⟨D, F, hD, hF, hx⟩ := h.exists_code hg
  obtain ⟨D', F', hD', hF', hx'⟩ := h'.exists_code hg'
  obtain ⟨G, K, hG, hK, hxb⟩ := hb.exists_code hgb
  have ev := hx.slabValue_eq ω
  have ev' := hx'.slabValue_eq ω
  have evb := hxb.slabValue_eq ω
  obtain rfl : K = F + F' := hK.unique (hasTurns_besideShift hL h h' hb hg' hgb hF hF')
  have himage : hb.tangle.image = h.tangle.image ∪
      (fun x => x + EuclideanSpace.single 0 (L (x 2))) '' h'.tangle.image := by
    ext q
    simp only [mem_union, mem_image, h.mem_image_tangle, h'.mem_image_tangle, hb.mem_image_tangle]
    constructor
    · rintro ⟨c, u, hu, rfl⟩
      obtain ⟨c, rfl⟩ := (besideComponent a l a' l').surjective c
      rw [slabTimes_besideComponent] at hu
      rcases c with c | c
      · exact .inl ⟨c, u, hu, by simp [besideShift]⟩
      · exact .inr ⟨_, ⟨c, u, hu, rfl⟩, by simp [besideShift, levelShift]⟩
    · rintro (⟨c, u, hu, rfl⟩ | ⟨_, ⟨c, u, hu, rfl⟩, rfl⟩)
      · exact ⟨besideComponent a l a' l' (.inl c), u, by rwa [slabTimes_besideComponent],
          by simp [besideShift]⟩
      · exact ⟨besideComponent a l a' l' (.inr c), u, by rwa [slabTimes_besideComponent],
          by simp [besideShift, levelShift]⟩
  have hleft : ∀ p ∈ h.tangle.image, ∀ q ∈ h'.tangle.image, p 2 = q 2 →
      p 0 < q 0 + L (q 2) := fun p hp q hq he => by
    obtain ⟨c, u, hu, rfl⟩ := h.mem_image_tangle.1 hp
    obtain ⟨d, v, hv, rfl⟩ := h'.mem_image_tangle.1 hq
    simpa [levelShift] using hl c d u hu v hv (by simpa [levelShift] using he)
  obtain ⟨X, hX, κ, hbeside⟩ :=
    hD.exists_isBeside hD' hG (hL.differentiable (by simp)) hL₀ hL₁ hleft himage
  rw [show besideShift L (γ, W) (γ', W') =
    ((besideShift L (γ, W) (γ', W')).1, (besideShift L (γ, W) (γ', W')).2) from rfl, evb, ev, ev']
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [← biangleMatrix_eq_of_isIso ω hX, biangleMatrix_append ω hbeside hD.isPlanar hD'.isPlanar
    (hX.isPlanar_iff.2 hG.isPlanar), zpow_add, Units.val_mul]
  ring

/-- **The value of bands side by side.** At two pairs of states the value of two straight bands,
the first left of the second, is the product of their values. -/
theorem slabValue_besideShift {L : ℝ → ℝ} (hL : ContDiff ℝ (⊤ : ℕ∞) L) (h : IsStraightBand e γ W)
    (h' : IsStraightBand e' γ' W') (hl : IsLeftOf γ (levelShift L γ'))
    (s : Fin n → ℤˣ) (s' : Fin n' → ℤˣ) (t : Fin m → ℤˣ) (t' : Fin m' → ℤˣ) :
    slabValue ω (besideEnds e e') (besideShift L (γ, W) (γ', W')) (Fin.append s s')
        (Fin.append t t') =
      slabValue ω e (γ, W) s t * slabValue ω e' (γ', W') s' t' := by
  obtain ⟨γ₁, W₁, h₁, hom, hg⟩ := h.exists_generic
  obtain ⟨γ₁', W₁', h₁', hom', hg'⟩ := h'.exists_generic
  obtain ⟨L₁, hL₁, ⟨δ, hδ, hLn, hLm⟩, hl₁, hb⟩ := h₁.exists_beside h₁'
  obtain ⟨M, hM₀, hM₁, homM⟩ := (hom.eventually_beside hom').exists
  have key := ((slabHomotopic_besideShift (p := (γ, W)) (q := (γ', W')) h.toIsSlabBand
    h'.toIsSlabBand hL contDiff_const hl hM₀).trans homM).trans
      (slabHomotopic_besideShift h₁.toIsSlabBand h₁'.toIsSlabBand contDiff_const hL₁ hM₁ hl₁)
  rw [slabValue_eq_of_homotopic ω key, slabValue_eq_of_homotopic ω hom,
    slabValue_eq_of_homotopic ω hom']
  exact slabValue_besideShift_of_isGeneric ω hL₁ (hLn 0 (by linarith)) (hLm 1 (by linarith))
    h₁ h₁' hg hg' hl₁ hb s s' t t'

end QuantumTrace

end Canon

end
