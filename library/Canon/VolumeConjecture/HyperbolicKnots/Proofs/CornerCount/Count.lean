import Canon.Lemmas.FurtherNotions.IdealDegree.CountOfDegreeOne
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.CornerCount.CuspCoordinate
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.FaceGluing

/-!
# The count of glued ideal tetrahedra, read at a cusp

Ideal tetrahedra glued by the group of an oriented hyperbolic manifold of finite volume cover almost
every point equally often, counted with signs.  This count divides the sum over the tetrahedra of
every integral invariant cocycle.  So it is `1` or `-1` if the sum of the values at the corners in
one cusp is a unit, and then the volume of the tetrahedra is that of the manifold up to sign.

## Main results

* `KashaevVolumeConjecture.CornerCount.dvd_sum_of_cocycle`
* `KashaevVolumeConjecture.CornerCount.exists_isUnit_ae_sum_signedCount_eq`
-/

noncomputable section

open Finset Hyperbolic Hyperbolic.CompleteStructure MeasureTheory FurtherNotions.IdealDegree
  FiniteTypeFoundations
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.CornerCount

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The count of glued ideal tetrahedra divides the sum of every integral cocycle.** -/
theorem dvd_sum_of_cocycle (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (V : (Fin 4 → OnePoint ℂ) → ℤ) {ι : Type} [Fintype ι] {ε : ι → ℤ}
    {pair : ι × Fin 4 → ι × Fin 4} (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → UpperHalfSpace} {c : ℤ}
    (hc : ∀ᵐ p : UpperHalfSpace, ∑ t, ε t * signedCount S (infinityVector ∘ x t) p = c) :
    letI := infinityAction hΓ
    (∀ (γ : S.Γ) (x : Fin 4 → OnePoint ℂ), V (fun i => γ • x i) = V x) →
    (∀ x : OnePoint ℂ, V (fun _ => x) = 0) →
    (∀ x : Fin 5 → OnePoint ℂ, ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • V (x ∘ i.succAbove) = 0) →
    (∀ f, ∃ γ : S.Γ, GluesFace γ x y f (pair f)) →
    c ∣ ∑ t, ε t * V (x t) := by
  let _ := infinityAction hΓ
  let _ := cuspAction hΓ
  intro hV hV0 hVs hglue
  obtain ⟨W, hWe, hWb, hW⟩ := h.exists_tupleValue hΓ
    (fun x => (countGerm S (infinityVector ∘ x), V x))
    (fun γ x => Prod.ext (congrArg Filter.Germ.ofFun (signedCount_infinityVector_smul hΓ γ x))
      (hV γ x))
    (fun x => by
      refine Prod.ext (congrArg Filter.Germ.ofFun (funext fun p => ?_)) (hV0 x)
      rw [signedCount, AlternatingMap.map_eq_zero_of_eq _ (infinityVector ∘ fun _ : Fin 4 => x)
        (i := 0) (j := 1) rfl (by decide), sign_zero]
      exact zero_mul _)
    (fun x => by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        exact sum_countGerm_eq_zero (x := infinityVector ∘ x) fun i =>
          infinityVector_mem_causal (x i)
      · rw [Prod.snd_sum]
        exact hVs x)
  obtain ⟨n, ε', pair', x', y', hpair', hsign', hglue', h1⟩ := exists_glued_signedCount_eq_one hΓ h
  obtain ⟨z, hz, hzW⟩ := hW ε pair hpair hsign x y hglue
  obtain ⟨z', hz', hzW'⟩ := hW ε' pair' hpair' hsign' x' y' hglue'
  obtain ⟨n, n', key⟩ := h.exists_zsmul_value_eq hΓ W hWe hWb z z' hz hz'
  have key' : ∀ e e' : ℤ, e * n = e' * n' → e * c = e' ∧
      e * ∑ t, ε t * V (x t) = e' * ∑ t, ε' t * V (x' t) := fun e e' he => by
    have h2 := key e e' he
    rw [hzW, hzW'] at h2
    refine ⟨?_, ?_⟩
    · let Q := Filter.Germ.coeAddHom (M := ℤ) (ae (volume : Measure UpperHalfSpace))
      have hQ (d : ℤ) (f : UpperHalfSpace → ℤ) : d • Q f = Q fun p => d * f p :=
        (map_zsmul Q d f).symm
      have h3 := congrArg Prod.fst h2
      rw [Prod.smul_fst, Prod.smul_fst, Prod.fst_sum, Prod.fst_sum] at h3
      have h4 := Filter.Germ.coe_eq.1 ((((hQ e _).symm.trans (congrArg (e • ·)
        (sum_smul_countGerm ε fun t => infinityVector ∘ x t).symm)).trans h3).trans
          ((congrArg (e' • ·) (sum_smul_countGerm ε' fun t => infinityVector ∘ x' t)).trans
            (hQ e' _)))
      obtain ⟨p, hp, hp', hp1⟩ := (h4.and (hc.and h1)).exists
      simpa only [hp', hp1, mul_one] using hp
    · have h3 := congrArg Prod.snd h2
      rw [Prod.smul_snd, Prod.smul_snd, Prod.snd_sum, Prod.snd_sum] at h3
      simpa only [Prod.smul_snd, smul_eq_mul] using h3
  have hn : n' ≠ 0 := by
    rintro rfl
    simpa using (key' 0 1 (by simp)).1
  obtain ⟨h2, h3⟩ := key' n' n (mul_comm _ _)
  exact ⟨_, mul_left_cancel₀ hn (h3.trans (by rw [← h2, mul_assoc]))⟩

/-- **Glued ideal tetrahedra whose corners in a cusp have a unit as sum cover almost every point
once**, up to sign, and their volume is that of the manifold up to sign. -/
theorem exists_isUnit_ae_sum_signedCount_eq (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) {F : OnePoint ℂ} (hF : IsParabolicFixedPoint S.Γ F)
    {β κ : S.Γ} {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → UpperHalfSpace} :
    letI := infinityAction hΓ
    MulAction.stabilizer S.Γ F = Subgroup.closure {β, κ} →
    (∀ q : OnePoint ℂ → ℤ × ℤ, IsTranslated S.Γ F q →
      (∀ y, y ≠ F → q (β • y) = q y + (1, 0) ∧ q (κ • y) = q y + (0, 1)) →
      IsUnit (∑ t, ε t * cornerSum S.Γ F q (x t))) →
    (∀ f, ∃ γ : S.Γ, GluesFace γ x y f (pair f)) →
    ∃ c : ℤ, IsUnit c ∧
      (∀ᵐ p : UpperHalfSpace, ∑ t, ε t * signedCount S (infinityVector ∘ x t) p = c) ∧
      blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) = c * S.volume.toReal := by
  let _ := infinityAction hΓ
  intro hst hunit hglue
  obtain ⟨q, hq⟩ := exists_latticeCoordinate hΓ h hF hst
  have hq' := isTranslated_of_closure hst hq
  obtain ⟨c, hc, hD⟩ := exists_ae_sum_signedCount_eq hΓ h hpair hsign hglue
  exact ⟨c, isUnit_of_dvd_unit (dvd_sum_of_cocycle hΓ h (cornerSum S.Γ F q) hpair hsign hc
    (cornerSum_smul hq') cornerSum_const sum_cornerSum_eq_zero hglue) (hunit q hq' hq), hc, hD⟩

end KashaevVolumeConjecture.CornerCount

end
