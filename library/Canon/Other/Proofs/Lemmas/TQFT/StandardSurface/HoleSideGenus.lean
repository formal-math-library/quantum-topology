import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.GenusOnePair
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The genera of the two sides of a hole

The loops round and across the holes of a side of the vertical plane through a hole are
independent, so that side has at least the genus given by their number. As the genera of the two
sides add up to one less than that of the surface, the side before hole `k` has genus `k` and the
side after it genus `g - 1 - k`.

## Main results

* `Canon.StandardSurface.isSurfaceOfType_holeSide`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff unitInterval

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g k : ℕ}

/-- Twice the number of holes in a side is at most the rank `2 h + 1` of its first homology. -/
theorem card_le_genus_holeSide {τ : Bool} {h : ℕ} (L : Finset ℕ)
    (hL : ∀ l ∈ L, l < g ∧ 1 ≤ sign τ * (holeAbscissa l - holeAbscissa k))
    (hS : IsSurfaceOfType h 2 (holeSide g k τ)) : L.card ≤ h := by
  obtain ⟨Φ, hΦ⟩ := exists_commHom (g := g)
    (fun i => Multiplicative.ofAdd fun l : L => if i = l then ((1 : ℤ), (0 : ℤ)) else 0)
    fun i => Multiplicative.ofAdd fun l : L => if i = l then ((0 : ℤ), (1 : ℤ)) else 0
  let ψ : AbelianizedFundamentalGroup (Surface g) (base g) →+ (L → ℤ × ℤ) :=
    MonoidHom.toAdditiveLeft (Abelianization.lift Φ)
  have hψ : ∀ w, ψ (abelianizedClass w) = (Φ w).toAdd := fun w => by
    simp [ψ, abelianizedClass]
  let hS' := AddEquiv.ofBijective (hurewiczHom (base g))
    (EulerSpider.bijective_hurewiczHom (x := base g))
  let ιS : C(holeSide g k τ, Surface g) := ⟨Subtype.val, continuous_subtype_val⟩
  let T : singularHomology 1 (holeSide g k τ) →+ (L → ℤ × ℤ) :=
    ψ.comp (hS'.symm.toAddMonoidHom.comp (singularHomologyMap 1 ιS))
  have key : ∀ (γ : ℝ → Surface g) u, LoopRepresents γ u → (∀ t, γ t ∈ holeSide g k τ) →
      (Φ u).toAdd ∈ T.range := fun γ u hγ hmem => by
    obtain ⟨ℓ, hℓ, hc⟩ := exists_loopCycleClass_eq hγ
    let p : Path (⟨γ 0, hmem 0⟩ : holeSide g k τ) ⟨γ 0, hmem 0⟩ :=
      { toFun := fun t => ⟨ℓ t, (hℓ t).symm ▸ hmem t⟩
        continuous_toFun := ℓ.continuous.subtype_mk _
        source' := Subtype.ext ℓ.source
        target' := Subtype.ext ℓ.target }
    refine ⟨loopCycleClass p, ?_⟩
    have hp : singularHomologyMap 1 ιS (loopCycleClass p) =
        hurewiczHom (base g) (abelianizedClass u) := by
      rw [singularHomologyMap_loopCycleClass, ← hc]
      exact congrArg loopCycleClass (Path.ext rfl)
    rw [← hψ]
    show ψ (hS'.symm (singularHomologyMap 1 ιS (loopCycleClass p))) = _
    rw [hp]
    exact congrArg ψ (hS'.symm_apply_apply (abelianizedClass u))
  have hsurj : T.range = ⊤ := by
    have hgen : ∀ (l : L) (v : ℤ × ℤ), Pi.single l v ∈ T.range := fun l v => by
      obtain ⟨hl, hside⟩ := hL l l.2
      obtain ⟨a, ha, hac⟩ := exists_holeCircle (g := g) hl
      obtain ⟨b, hb, hbc, -⟩ := exists_meridianCircle (g := g) hl
      have h1 : Pi.single l ((1 : ℤ), (0 : ℤ)) ∈ T.range := by
        have := key _ _ ha fun t => by
          show 0 ≤ sign τ * (incl (a t) 0 - holeAbscissa k)
          rw [hac]
          have h1 := Real.neg_one_le_cos (2 * Real.pi * t)
          have h2 := Real.cos_le_one (2 * Real.pi * t)
          simp only [holeAbscissa] at hside ⊢
          cases τ <;> simp [sign] at hside ⊢ <;> linarith
        rw [map_inv, show upperLoop g l = (loops g).x l from rfl, (hΦ l hl).1] at this
        convert neg_mem this using 1
        funext m
        by_cases hm : m = l
        · subst hm; simp
        · simp [hm, Ne.symm hm]
      have h2 : Pi.single l ((0 : ℤ), (1 : ℤ)) ∈ T.range := by
        have := key _ _ hb fun t => by
          show 0 ≤ sign τ * (incl (b t) 0 - holeAbscissa k)
          rw [(hbc t).1]
          exact zero_le_one.trans hside
        rw [show arcLoop g l = (loops g).s l from rfl, (hΦ l hl).2] at this
        convert this using 1
        funext m
        by_cases hm : m = l
        · subst hm; simp
        · simp [hm, Ne.symm hm]
      have : Pi.single l v = v.1 • Pi.single (M := fun _ : L => ℤ × ℤ) l ((1 : ℤ), (0 : ℤ)) +
          v.2 • Pi.single (M := fun _ : L => ℤ × ℤ) l ((0 : ℤ), (1 : ℤ)) := by
        rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
        simp
      rw [this]
      exact add_mem (zsmul_mem h1 _) (zsmul_mem h2 _)
    refine eq_top_iff.2 fun w _ => ?_
    rw [← Finset.univ_sum_single w]
    exact sum_mem fun l _ => hgen l _
  have := hS.connectedSpace
  have := hS.orientable.1.locallyPathConnectedSpace
  have : PathConnectedSpace (holeSide g k τ) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ : Nonempty (holeSide g k τ) := inferInstance
  obtain ⟨e⟩ := hS.firstHomology x₀
  let E := e.symm.trans (AddEquiv.ofBijective (hurewiczHom x₀)
    (EulerSpider.bijective_hurewiczHom (x := x₀)))
  let T' : (Fin (2 * h + (2 - 1)) → ℤ) →ₗ[ℤ] (L → ℤ × ℤ) :=
    (T.comp E.toAddMonoidHom).toIntLinearMap
  have hT : Surjective T' := fun w => by
    obtain ⟨z, hz⟩ : w ∈ T.range := hsurj ▸ AddSubgroup.mem_top w
    exact ⟨E.symm z, by simp [T', hz]⟩
  have := T'.finrank_le_finrank_of_surjective hT
  rw [Module.finrank_pi_fintype] at this
  simp [Module.finrank_prod] at this
  omega

/-- The side before hole `k` has genus `k`, the side after it genus `g - 1 - k`. -/
theorem isSurfaceOfType_holeSide (hk : k < g) (τ : Bool) :
    IsSurfaceOfType (if τ then g - 1 - k else k) 2 (holeSide g k τ) := by
  obtain ⟨hl, hhl⟩ := exists_isSurfaceOfType_holeSide (g := g) hk false
  obtain ⟨hr, hhr⟩ := exists_isSurfaceOfType_holeSide (g := g) hk true
  have hsum := genus_holeSide hk hhl hhr
  have h1 := card_le_genus_holeSide (Finset.range k) (fun l hl' => by
    have : (l : ℝ) + 1 ≤ k := by exact_mod_cast Finset.mem_range.1 hl'
    exact ⟨(Finset.mem_range.1 hl').trans hk, by simp [sign, holeAbscissa]; linarith⟩) hhl
  have h2 := card_le_genus_holeSide (Finset.Ioo k g) (fun l hl' => by
    obtain ⟨h, h'⟩ := Finset.mem_Ioo.1 hl'
    have : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    exact ⟨h', by simp [sign, holeAbscissa]; linarith⟩) hhr
  simp at h1 h2
  have e1 : hl = k := by omega
  have e2 : hr = g - 1 - k := by omega
  cases τ
  exacts [e1 ▸ hhl, e2 ▸ hhr]

end Canon.StandardSurface

end
