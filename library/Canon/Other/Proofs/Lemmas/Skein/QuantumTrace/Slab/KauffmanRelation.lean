import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBoxEnds
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBoxGeneric
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabClearBox
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.Kauffman
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelColumn

/-!
# The skein relation of slab bands in any chart

Three slab bands that are the models of a crossing and its two smoothings in one chart are carried
to straight bands that are these models in one clear straight box and then put in general position
keeping the models, so their values are in the skein relation.

## Main results

* `Canon.QuantumTrace.slabValue_kauffman`
-/

noncomputable section

open Set

namespace Canon.QuantumTrace

open Skein.SpaceBracket (hasTail_crossing hasTail_smoothingA hasTail_smoothingB)

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n m a l a₁ l₁ a₂ l₂ : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m}
  {e₁ : Fin a₁ × Fin 2 ≃ Fin n ⊕ Fin m} {e₂ : Fin a₂ × Fin 2 ≃ Fin n ⊕ Fin m}
  {γ W : Fin a ⊕ Fin l → ℝ → E} {γ₁ W₁ : Fin a₁ ⊕ Fin l₁ → ℝ → E}
  {γ₂ W₂ : Fin a₂ ⊕ Fin l₂ → ℝ → E} {φ : E → E} {K : Set (E × E)}
  {R : Type*} [CommRing R] (ω : Rˣ)

/-- **The skein relation of slab bands in one chart.** -/
theorem slabValue_kauffman
    (hφ : IsSlabChart φ) (h : IsSlabBand e γ W) (h₁ : IsSlabBand e₁ γ₁ W₁)
    (h₂ : IsSlabBand e₂ γ₂ W₂) (hX : IsSlabModel φ Skein.crossingModel K γ W)
    (hA : IsSlabModel φ Skein.smoothingModelA K γ₁ W₁)
    (hB : IsSlabModel φ Skein.smoothingModelB K γ₂ W₂) :
    slabValue ω e (γ, W) = (smoothingWeight ω true : R) • slabValue ω e₁ (γ₁, W₁) +
      (smoothingWeight ω false : R) • slabValue ω e₂ (γ₂, W₂) := by
  obtain ⟨p, ε, K₀, hε, hlo, hhi, hclear, hflat, hbox⟩ :=
    hφ.exists_clearBox h hX Skein.SpaceBracket.axes
  obtain ⟨γa, Wa, ha, hha, hma⟩ := hbox hasTail_crossing h hX
  obtain ⟨γb, Wb, hb, hhb, hmb⟩ := hbox hasTail_smoothingA h₁ hA
  obtain ⟨γc, Wc, hc, hhc, hmc⟩ := hbox hasTail_smoothingB h₂ hB
  obtain ⟨r, hεr, hr⟩ := exists_between (lt_min (lt_min (show ε < 2 * ε by linarith) hlo)
    (show ε < 1 - p 2 by linarith))
  obtain ⟨⟨hr₂, hrlo⟩, hrhi⟩ := (lt_min_iff.1 hr).imp_left lt_min_iff.1
  obtain ⟨K₁, hK₁, hflat₁, ⟨γd, Wd, hd, hhd, hmd⟩, ⟨γe, We, he, hhe, hme⟩,
    ⟨γf, Wf, hf, hhf, hmf⟩⟩ := IsSlabModel.exists_straight_ends ha hb hc hma hmb hmc hε hεr.le hrlo
      (by linarith) hclear fun x hx h0 h2 => hflat x hx (h0.trans hr₂) (h2.trans hr₂)
  obtain ⟨γx, hx, K₂, hgx, hhx, hmx, hK₂, hfollow⟩ := hmd.exists_generic_box hd hε hεr hrlo.le
    (by linarith) subset_rfl hK₁ hflat₁
  obtain ⟨γy, Wy, hy, hhy, hmy⟩ := hfollow he.toIsSlabBand hme
  obtain ⟨γz, Wz, hz, hhz, hmz⟩ := hfollow hf.toIsSlabBand hmf
  rw [slabValue_eq_of_homotopic ω ((hha.trans hhd).trans hhx),
    slabValue_eq_of_homotopic ω ((hhb.trans hhe).trans hhy),
    slabValue_eq_of_homotopic ω ((hhc.trans hhf).trans hhz)]
  exact slabValue_kauffman_of_straight ω hx hy hz hgx
    (hx.isGeneric_of_smoothing (β := false) hy hgx hε hK₂ hmx hmy)
    (hx.isGeneric_of_smoothing (β := true) hz hgx hε hK₂ hmx hmz) hε hK₂ hmx hmy hmz

end Canon.QuantumTrace
