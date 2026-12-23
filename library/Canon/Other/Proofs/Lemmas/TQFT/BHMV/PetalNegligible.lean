import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Negligible
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ChordEigenvector
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ColourCut
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalBottom

/-!
# Negligible morphisms and the vectors of petals

In the window over the legs of the petals closed by a matching the vector of the composite with a
morphism of the row is the value of the morphism. At a root of unity the colour one below the
order kills the negligible values, so a morphism into a row followed by a negligible one has
vector zero in the state space.

## Main results

* `Canon.BHMVPlanar.mkQ_petalVector_comp_eq_zero`
-/

noncomputable section

open Set Function CategoryTheory
open Canon.PlanarMatching (petalSize loopCount)
open Canon.Skein.LineKink (framed)
open Canon.Skein.Encircling (planarLift)
open Canon.Skein.BoxAlgebra (outsideBox)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {K : Type*} [Field K] {A : Kˣ} {δ : K}

section Window

variable {ξ η : ℝ → ℝ} {hξs : ContDiff ℝ ∞ ξ} {hξ' : ∀ t, 0 < deriv ξ t}
  {hηs : ContDiff ℝ ∞ η} {hη' : ∀ t, 0 < deriv η t}
  {hξ : ∀ t, ξ t ∈ Ioo (3 / 2 : ℝ) (3 * g + 3 / 2)}
  {hη : ∀ t, η t ∈ Ioo (-(26 / 25) : ℝ) (-(101 / 100))}
  {a : Fin g → ℕ} {D : PlanarMatching 0 (petalSize a)} {x : Fin (petalSize a) → ℝ}

/-- The value of the window over the legs is the vector of the composite. -/
theorem val_eq_petalVector_comp (hg : 0 < g) (hx : ∀ r, ξ (x r) = petalRow a r)
    (hx1 : ∀ r, |x r| < 1)
    {L₀ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL₀ : (inSpace L₀).support = framed (𝓡 3) (slabMap id) '' planarLift (petalNet a D))
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    {val : TemperleyLieb δ (petalSize a) →ₗ[K]
      SkeinModule (standardHandlebodyOrientation [g]) K A}
    (hval : Skein.BoxAlgebra.IsRowValue (legWindow hξs hξ' hηs hη' hξ hη)
      (outsideBox (legWindow hξs hξ' hηs hη' hξ hη) L₀) x val)
    (z : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)) :
    val z = petalVector A δ a (TL.diagram δ D ≫ z) := by
  have hrow := (exists_legRow hξs hξ' hηs hη' hξ hη hx hx1 hL₀).1
  refine LinearMap.congr_fun (show val =
      (petalVector A δ a).comp (Linear.leftComp K _ (TL.diagram δ D)) from
    (TL.basis δ _ _).ext fun E => ?_) z
  obtain ⟨c, L, hre⟩ := hrow.exists_realises (isLineFibred_regionProj g) E
  obtain ⟨lo, U, hlo, hU, hsupp, hUb, S, hS, hband⟩ :=
    exists_legBottom hξs hξ' hηs hη' hξ hη hx hx1 hL₀ hre
  have e := (hval E c L hre).symm.trans (mk_eq_pow_smul_petalVector (A := A)
    (xr := 3 * g + 3 / 2) (yl := -(31 / 20)) (by linarith) (by norm_num)
    (by nlinarith [show (1 : ℝ) ≤ g from Nat.one_le_cast.2 hg]) hδA hU
    (fun q hq => ⟨by linarith [(hUb q hq).1], (hUb q hq).2.1, by linarith [(hUb q hq).2.2]⟩)
    (fun q hq h => ?_) hsupp)
  rotate_left
  · refine (hband q hq (lt_of_lt_of_le (hη (-1)).2 h)).resolve_left ?_
    rintro ⟨w, -, rfl⟩
    exact absurd h (not_le.2 (hη w.2).2)
  rw [TL.basis_apply]
  refine smul_right_injective _ (pow_ne_zero c hδ) (e.trans ?_)
  show _ = δ ^ c • petalVector A δ a (TL.diagram δ D ≫ TL.diagram δ E)
  rw [TL.diagram_comp, map_smul, smul_smul, pow_add]

end Window

open Skein.BoxAlgebra in
/-- **Negligible morphisms kill.** At `orderOf (A ^ 4) = r` a morphism into a row of petals
followed by a negligible one has vector zero in the state space. -/
theorem mkQ_petalVector_comp_eq_zero {r : ℕ} (hr : 2 ≤ r) (hA : orderOf (A ^ 4) = r)
    (hrK : (r : K) ≠ 0) (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0)
    (a : Fin g → ℕ) (x : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
    {z : TLCat.of δ (petalSize a) ⟶ TLCat.of δ (petalSize a)} (hz : TL.IsNegligible z) :
    (Submodule.mkQ _ (petalVector A δ a (x ≫ z)) : bhmvStateSpace K A [g]) = 0 := by
  induction x using TL.hom_induction with
  | h0 => simp
  | hadd f f' hf hf' => rw [Preadditive.add_comp, map_add, map_add, hf, hf', add_zero]
  | hsingle D c =>
    rw [Linear.smul_comp, map_smul, map_smul]
    refine smul_eq_zero_of_right _ ?_
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · have e : LinearMap.id (R := K) = (TL.closureTrace (X := TLCat.of δ 0)).smulRight
          (𝟙 (TLCat.of δ 0)) := (TL.basis δ 0 0).ext fun F => by
        rw [TL.basis_apply, show F = PlanarMatching.id 0 from PlanarMatching.ext (funext fun w =>
          w.elim Fin.elim0 Fin.elim0), TL.diagram_id]
        simp [TL.closureTrace_id]
      have h := LinearMap.congr_fun e z
      change z = TL.closureTrace (X := TLCat.of δ 0) z • 𝟙 (TLCat.of δ 0) at h
      have h0 := hz (𝟙 _)
      rw [Category.id_comp] at h0
      rw [show z = 0 from h.trans (by erw [h0]; exact zero_smul _ _), Limits.comp_zero, map_zero,
        map_zero]
    obtain ⟨ξ, η, y, hξs, hξ', hηs, hη', hξ, hη, hy, hy1⟩ := exists_bandCharts hg a
    obtain ⟨L₀, hL₀⟩ := exists_link_petalNet a D
    have hrow := (exists_legRow hξs hξ' hηs hη' hξ hη hy hy1 hL₀).1
    obtain ⟨val, hval⟩ := hrow.exists_isRowValue (A := A) (by simp)
      (isIntervalBundleWithZeroSection_regionProj g) hδA hδ
    rw [← val_eq_petalVector_comp hg hy hy1 hL₀ hδA hδ hval]
    exact mem_killed.1 (negligible_mem_killed (by simp)
      (isIntervalBundleWithZeroSection_regionProj g) hδA hδ hr hA hrK
      (fun J i Q hQ => mkQ_threadEach_eq_zero hr hA hrK J Q i hQ) (z := End.of z) hz y)
      _ _ val hrow hval

end Canon.BHMVPlanar

end
