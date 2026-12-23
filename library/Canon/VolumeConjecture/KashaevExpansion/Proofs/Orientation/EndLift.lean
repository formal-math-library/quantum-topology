/-
The lifted end of a torus end climbs the horoball of its cusp.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeCuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists

/-!
# Heights on the lifted end

Let cusp data of a group have as meridian the inverse of the second period of a lifted torus end.
Deep in the end the lift lies in some translate of the horoball, one translate for the whole
connected piece; this translate holds two lifts that differ by a period, so it is the horoball
itself, and the height of the lift in the frame of the cusp tends to infinity.

## Main results

* `VolumeConjecture.Expansion.Orientation.exists_forall_height_gt`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace VolumeConjecture.Expansion.Orientation

open Canon Canon.UpperHalfSpace3

variable {X : Type*} [TopologicalSpace X]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {q : UpperHalfSpace3 → X}
  {e : C(Torus × Ioc (0 : ℝ) 1, X)} {L : C(EndCover, UpperHalfSpace3)}
  {δ : Multiplicative (ℤ × ℤ) →* Γ} {g : SL(2, ℂ)} {h : ℝ} {τ : ℂ} {m l : Γ}

/-- An element that moves a translation of the lattice to a translation of the lattice, both
non-trivial, keeps the cusp: it carries high points to high points, so it is in the lattice. -/
theorem exists_eq_lattice_of_conj
    (hD : IsCuspData Γ (fun _ : Unit => g) (fun _ => h) (fun _ => m) (fun _ => l) (fun _ => τ))
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {γ : Γ} {a b : ℤ}
    (hγ : γ * m⁻¹ * γ⁻¹ = m ^ a * l ^ b) : ∃ i j : ℤ, γ = m ^ i * l ^ j := by
  obtain ⟨B, hB⟩ := hlift γ
  set A := g⁻¹ * B * g with hA
  set v : ℂ := b * τ + a * 1
  have hγA : ∀ p : UpperHalfSpace3, g⁻¹ • γ • p = A • g⁻¹ • p := fun p => by
    rw [hA, mul_smul, mul_smul, smul_inv_smul, show γ • p = γ.1 p from rfl, ← hB,
      toIsometryEquiv_apply]
  have hcomm : ∀ p : UpperHalfSpace3,
      A • translationMatrix (-1) • p = translationMatrix v • A • p := fun p => by
    obtain ⟨r, rfl⟩ : ∃ r, g⁻¹ • r = p := ⟨g • p, inv_smul_smul g p⟩
    have h1 : translationMatrix (-1) • g⁻¹ • r = g⁻¹ • m⁻¹ • r := by
      have := hD.lattice_smul () (-1) 0 r
      simpa [zpow_neg, zpow_one] using this.symm
    rw [h1, ← hγA, ← hγA, ← hD.lattice_smul () a b, ← hγ, mul_smul, mul_smul, inv_smul_smul]
  have hA10 : A 1 0 = 0 := by
    have key : toIsometryEquiv (A * translationMatrix (-1)) =
        toIsometryEquiv (translationMatrix v * A) :=
      IsometryEquiv.ext fun p => by
        rw [toIsometryEquiv_apply, toIsometryEquiv_apply, mul_smul A,
          mul_smul (translationMatrix v), hcomm]
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq key with k | k
    · have h11 := congrArg (fun M : SL(2, ℂ) => M 1 1) k
      simpa [Matrix.mul_apply, Fin.sum_univ_two, translationMatrix_coe] using h11
    · have h10 := congrArg (fun M : SL(2, ℂ) => M 1 0) k
      simp [Matrix.mul_apply, Fin.sum_univ_two, translationMatrix_coe, Matrix.vecMul,
        dotProduct] at h10
      linear_combination h10 / 2
  have hN : 0 < Complex.normSq (A 1 1) := Complex.normSq_pos.2 fun h0 => by
    have := A.2
    rw [Matrix.det_fin_two, hA10, h0] at this
    simp at this
  have hh : 0 < h := hD.height_pos ()
  set r := h + h * Complex.normSq (A 1 1)
  have hr : 0 < r := by positivity
  obtain ⟨-, i, j, hij⟩ := hD.eq_of_height_le () () γ (g • (⟨0, r, hr⟩ : UpperHalfSpace3))
    (by
      rw [inv_smul_smul]
      exact le_add_of_nonneg_right (by positivity))
    (by
      rw [hγA, inv_smul_smul, smul_height_of_apply_one_zero hA10, le_div_iff₀ hN]
      exact le_add_of_nonneg_left hh.le)
  exact ⟨i, j, hij⟩

/-- **The lifted end climbs the cusp.** -/
theorem exists_forall_height_gt
    (hD : IsCuspData Γ (fun _ : Unit => g) (fun _ => h) (fun _ => m) (fun _ => l) (fun _ => τ))
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hq : IsQuotientCoveringMap q Γ) (he : IsClosedEmbedding e)
    (hL : ∀ w, q (L w) = e (endExp w))
    (hδ : ∀ n w, L (endShift n w) = δ (Multiplicative.ofAdd n) • L w)
    (hm : δ (Multiplicative.ofAdd (0, 1)) = m⁻¹) (H : ℝ) :
    ∃ r ∈ Ioc (0 : ℝ) 1, ∀ w : EndCover, (w.2 : ℝ) < r → H < (g⁻¹ • L w).height := by
  obtain ⟨K, hK, hKcov⟩ := hD.exists_isCompact
  set H' := max H h
  have hhH : h ≤ H' := le_max_right _ _
  have hab : LinearIndependent ℝ ![(1 : ℂ), τ] := LinearIndependent.pair_iff.2 fun s t hst => by
    have him := congrArg Complex.im hst
    simp [hD.tau_im_ne_zero ()] at him
    have hre := congrArg Complex.re hst
    simp [him] at hre
    exact ⟨hre, him⟩
  obtain ⟨K₁, hK₁, -, hband⟩ := exists_compact_band hab (h₁ := H') (hD.height_pos ())
  -- deep in the end every lift has a translate high in the horoball
  have hC : IsCompact (e ⁻¹' (q '' (K ∪ (fun p => g • p) '' K₁))) :=
    he.isCompact_preimage ((hK.union (hK₁.image (continuous_const_smul g))).image
      hq.isCoveringMap.continuous)
  obtain ⟨r, hr, hrC⟩ : ∃ r ∈ Ioc (0 : ℝ) 1,
      ∀ x ∈ e ⁻¹' (q '' (K ∪ (fun p => g • p) '' K₁)), r ≤ (x.2 : ℝ) := by
    rcases (e ⁻¹' (q '' (K ∪ (fun p => g • p) '' K₁))).eq_empty_or_nonempty with hE | hne
    · exact ⟨1, ⟨one_pos, le_rfl⟩, fun x hx => absurd hx (by simp [hE])⟩
    · obtain ⟨x, hx, hmin⟩ := hC.exists_isMinOn hne
        (f := fun x => (x.2 : ℝ)) (by fun_prop)
      exact ⟨x.2, x.2.2, fun y hy => hmin hy⟩
  refine ⟨r, hr, fun w hw => (le_max_left H h).trans_lt ?_⟩
  let U : Γ → Set EndCover := fun γ => {w | H' < (g⁻¹ • γ • L w).height}
  have hU : ∀ γ, IsOpen (U γ) := fun γ => isOpen_lt continuous_const
    (continuous_height.comp ((continuous_const_smul g⁻¹).comp (γ.1.continuous.comp L.continuous)))
  have hcov : ∀ w : EndCover, (w.2 : ℝ) < r → ∃ γ, w ∈ U γ := fun w hw => by
    obtain ⟨γ, hγ | ⟨-, hγ⟩⟩ := hKcov (L w)
    · exact absurd (hrC (endExp w) ⟨_, Or.inl hγ, (hq.map_smul γ).trans (hL w)⟩) (not_le.2 hw)
    refine ⟨γ, show H' < _ from lt_of_not_ge fun hle => not_le.2 hw (hrC (endExp w) ?_)⟩
    obtain ⟨p, hp, j, k, hjk⟩ := hband _ ⟨hγ.le, hle⟩
    refine ⟨g • p, Or.inr ⟨p, hp, rfl⟩, ?_⟩
    refine (congrArg q (?_ : g • p = ((m ^ j * l ^ k)⁻¹ * γ) • L w)).trans
      ((hq.map_smul _).trans (hL w))
    rw [mul_smul, eq_inv_smul_iff, ← smul_inv_smul g ((m ^ j * l ^ k) • g • p),
      hD.lattice_smul () j k, inv_smul_smul, ← smul_inv_smul g (γ • L w), hjk]
    congr 3
    ring
  have hsame : ∀ γ γ' w₀, w₀ ∈ U γ → w₀ ∈ U γ' → U γ = U γ' := fun γ γ' w₀ h1 h2 => by
    obtain ⟨-, heq⟩ := hD.eq_of_height_le_height (i := ()) (j := ())
      (hhH.trans (le_of_lt h1)) (hhH.trans (le_of_lt h2))
    ext w
    simp only [U, mem_ofPred_eq, heq]
  have hW : IsPreconnected {w : EndCover | (w.2 : ℝ) < r} := by
    have hI : IsPreconnected {s : Ioc (0 : ℝ) 1 | (s : ℝ) < r} := by
      refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      have : Subtype.val '' {s : Ioc (0 : ℝ) 1 | (s : ℝ) < r} = Ioo 0 r :=
        ext fun s => ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2.1, hx⟩,
          fun hs => ⟨⟨s, hs.1, hs.2.le.trans hr.2⟩, hs.2, rfl⟩⟩
      rw [this]
      exact isPreconnected_Ioo
    simpa [Set.univ_prod] using isPreconnected_univ.prod hI
  obtain ⟨γ, hγ⟩ := hcov w hw
  have hall : ∀ w' : EndCover, (w'.2 : ℝ) < r → w' ∈ U γ := by
    intro w' hw'
    by_contra hne
    have hsub : {w : EndCover | (w.2 : ℝ) < r} ⊆ U γ ∪ ⋃ γ' ∈ {γ' | U γ' ≠ U γ}, U γ' := by
      intro x hx
      obtain ⟨γ', hγ'⟩ := hcov x hx
      by_cases heq : U γ' = U γ
      · exact Or.inl (heq ▸ hγ')
      · exact Or.inr (mem_biUnion (show γ' ∈ {γ' | U γ' ≠ U γ} from heq) hγ')
    obtain ⟨x, -, hx1, hx2⟩ := hW (U γ) (⋃ γ' ∈ {γ' | U γ' ≠ U γ}, U γ') (hU γ)
      (isOpen_biUnion fun _ _ => hU _) hsub ⟨w, hw, hγ⟩
      ⟨w', hw', (hsub hw').resolve_left hne⟩
    simp only [mem_iUnion] at hx2
    obtain ⟨γ', hne', hx'⟩ := hx2
    exact hne' (hsame _ _ _ hx' hx1)
  -- two lifts in it differ by the meridian, so this translate is the horoball itself
  have h2 : H' < (g⁻¹ • γ • L (endShift (0, 1) w)).height := hall _ hw
  rw [hδ, hm] at h2
  obtain ⟨-, a, b, hab'⟩ := hD.eq_of_height_le () () (γ * m⁻¹ * γ⁻¹) (γ • L w)
    (hhH.trans (le_of_lt hγ)) (by
      rw [mul_smul, mul_smul, inv_smul_smul]
      exact hhH.trans (le_of_lt h2))
  obtain ⟨i, j, rfl⟩ := exists_eq_lattice_of_conj hD hlift hab'
  rwa [← hD.height_lattice_smul () i j (L w)]

end VolumeConjecture.Expansion.Orientation

end
