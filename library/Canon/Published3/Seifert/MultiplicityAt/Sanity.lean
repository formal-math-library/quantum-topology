/-
Tests for the multiplicity of a fibre.
-/
import Canon.Lemmas.Manifold3.SeifertMultiplicity
import Canon.Published3.Seifert.MultiplicityAt
import Canon.Topology.ThreeManifold.SeifertFibered.Sanity

/-!
# Tests for `Published3.Seifert.HasMultiplicityAt`

* The multiplicity is unique (`hasMultiplicityAt_unique`), and the fibre is a circle
  (`nonempty_fibre_homeomorph_circle`).
* Link: the projection of a Seifert fibration has at every point exactly the multiplicity that the
  fibration records (`hasMultiplicityAt_proj_iff`).
* Examples: the projection of the fibred solid torus of type `(k, n)` has multiplicity `n` at the
  centre (`hasMultiplicityAt_localModel`), the projection of a product has multiplicity `1`
  everywhere (`hasMultiplicityAt_fst`).
* Non-example: a constant map has no multiplicity (`not_hasMultiplicityAt_const`).
-/

namespace Published3.Seifert

open Set Topology

variable {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]

/-- Property. A fibre has one multiplicity only. -/
theorem hasMultiplicityAt_unique {Ψ : M → B} {b : B} {m n : ℕ} (hm : HasMultiplicityAt Ψ b m)
    (hn : HasMultiplicityAt Ψ b n) : m = n := by
  obtain ⟨hm0, U, hU, hb, k, hk, φ, ψ, h0, h⟩ := hm
  obtain ⟨hn0, U', hU', hb', k', hk', φ', ψ', h0', h'⟩ := hn
  exact SeifertModel.eq_of_charts hU' hb hb' hm0.ne' hn0.ne' hk hk' φ ψ h0 h φ' ψ' h0' h'

/-- Property. A fibre with a multiplicity is a circle. -/
theorem nonempty_fibre_homeomorph_circle {Ψ : M → B} {b : B} {n : ℕ}
    (hn : HasMultiplicityAt Ψ b n) : Nonempty (Ψ ⁻¹' {b} ≃ₜ Circle) := by
  obtain ⟨hn, U, -, hb, k, -, φ, ψ, h0, h⟩ := hn
  have hmem : ∀ x : Ψ ⁻¹' {b}, (x : M) ∈ Ψ ⁻¹' U := fun x => by
    show Ψ x ∈ U
    rw [show Ψ x = b from x.2]
    exact hb
  have hcore : ∀ x : Ψ ⁻¹' {b}, (φ ⟨x, hmem x⟩).1 = 0 := fun x => by
    have h1 := h ⟨x, hmem x⟩
    have h2 : (⟨Ψ x, hmem x⟩ : U) = ⟨b, hb⟩ := Subtype.ext x.2
    rw [h2, h0, SeifertFibration.localModel] at h1
    exact (pow_eq_zero_iff hn.ne').1 ((mul_eq_zero.1 h1.symm).resolve_right (Circle.coe_ne_zero _))
  have hfib : ∀ u : Circle, Ψ (φ.symm ((0 : ℂ), u) : M) = b := fun u => by
    have h1 := h (φ.symm ((0 : ℂ), u))
    rw [φ.apply_symm_apply, SeifertFibration.localModel, zero_pow hn.ne', zero_mul] at h1
    exact congrArg Subtype.val (ψ.injective (h1.trans h0.symm))
  exact ⟨{ toFun := fun x => (φ ⟨x, hmem x⟩).2
           invFun := fun u => ⟨(φ.symm ((0 : ℂ), u) : M), hfib u⟩
           left_inv := fun x => Subtype.ext (by
             show ((φ.symm ((0 : ℂ), (φ ⟨x, hmem x⟩).2)) : M) = x
             rw [← hcore x, Prod.mk.eta, φ.symm_apply_apply])
           right_inv := fun u => by
             show (φ ⟨(φ.symm ((0 : ℂ), u) : M), _⟩).2 = u
             rw [Subtype.coe_eta, φ.apply_symm_apply]
           continuous_toFun := continuous_snd.comp (φ.continuous.comp
             (continuous_subtype_val.subtype_mk _))
           continuous_invFun := (continuous_subtype_val.comp (φ.symm.continuous.comp
             (continuous_const.prodMk continuous_id))).subtype_mk _ }⟩

/-- Link. The projection of a Seifert fibration has the multiplicities that the fibration
records. -/
theorem hasMultiplicityAt_proj_iff [T2Space M] [T2Space B] (S : SeifertFibration M B) (b : B)
    (n : ℕ) : HasMultiplicityAt S.proj b n ↔ n = S.multiplicity b := by
  have h : HasMultiplicityAt S.proj b (S.multiplicity b) :=
    ⟨SeifertFiberedSanity.SeifertFibration.multiplicity_pos S b, S.exists_localModel b⟩
  exact ⟨fun h' => hasMultiplicityAt_unique h' h, fun h' => h' ▸ h⟩

/-- Example. The projection of the fibred solid torus of type `(k, n)` has multiplicity `n` at the
centre of the disc of fibres. -/
theorem hasMultiplicityAt_localModel {k : ℤ} {n : ℕ} (hn : 0 < n) (hk : IsCoprime k (n : ℤ)) :
    HasMultiplicityAt (SeifertFibration.localModel k n) 0 n :=
  ⟨hn, univ, isOpen_univ, mem_univ 0, k, hk,
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _), Homeomorph.Set.univ ℂ, rfl,
    fun _ => rfl⟩

/-- Example. The fibres of the product `ℂ × S¹` are regular. -/
theorem hasMultiplicityAt_fst (b : ℂ) : HasMultiplicityAt (Prod.fst : ℂ × Circle → ℂ) b 1 :=
  (hasMultiplicityAt_proj_iff SeifertFiberedSanity.productFibration b 1).2 rfl

/-- Non-example. A constant map to the plane has no multiplicity at any point. -/
theorem not_hasMultiplicityAt_const (a b : ℂ) (n : ℕ) :
    ¬ HasMultiplicityAt (fun _ : M => a) b n := by
  rintro ⟨hn, U, -, hb, k, -, φ, ψ, -, h⟩
  have h1 := (h (φ.symm (0, 1))).symm.trans (h (φ.symm (1, 1)))
  simp [SeifertFibration.localModel, hn.ne'] at h1

end Published3.Seifert
