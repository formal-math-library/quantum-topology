/-
The closed curves of a marked surface over the walls of a necklace of the base.
-/
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Surface.ConjugacyProblem.Proofs.Lengths.Cover
import Canon.Surface.ConjugacyProblem.Proofs.Tiling.Lengths
import Canon.Surface.ConjugacyProblem.Proofs.Transfer.Translations

/-!
# Periods of walls

Let a marked surface of genus `m + 1` cover a surface with a necklace, adapted to a marking of it.
For each wall there are a least number of turns, at most `m`, after which the line of the wall is
over the same point of the marked surface, and an element which makes this shift and generates
the elements keeping the wall.  The line then runs along a simple closed curve which carries the
class of the element, and this class is short, the bound depending only on the genus.

## Main definitions

* `NormalSurfaces.Conjugacy.Period`: the line, the turns, the element and the curve of a wall.

## Main results

* `NormalSurfaces.Conjugacy.exists_period`: every wall has a short period.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff
open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)

namespace NormalSurfaces.Conjugacy

variable {X E : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → X} {ψ : SurfaceGroup 2 ≃* Canon.deckTransformations p}
  {n : ℕ} {N : Necklace X n} {hp : IsCoveringMap p} {m : ℕ} {M : MarkedSurface (m + 1)}

/-- The line of a wall, the turns after which it is over the same point of the marked surface, the
element of this shift and the curve below. -/
structure Period (A : AdaptedCover p ψ M) (V : (N.family hp).Wall) where
  /-- The line. -/
  line : ℝ → E
  /-- It is continuous. -/
  continuous : Continuous line
  /-- It is over the circle of the wall. -/
  proj_line : ∀ s, p (line s) = N.band V.1.1 (s, 0)
  /-- It fills the wall. -/
  range_line : range line = V.1.2
  /-- The turns. -/
  turns : ℕ
  /-- They are not none. -/
  turns_pos : 0 < turns
  /-- The element. -/
  elt : SurfaceGroup (m + 1)
  /-- It is not trivial. -/
  elt_ne_one : elt ≠ 1
  /-- It shifts the line by the turns. -/
  smul_line : ∀ s, A.deck elt • line s = line (s + turns)
  /-- It generates the elements keeping the wall. -/
  exists_eq_zpow : ∀ x, moveWall (ψ (toGenusTwo m x)) V = V → ∃ l : ℤ, x = elt ^ l
  /-- The curve. -/
  curve : SimpleClosedCurve (𝓡 2) M.carrier
  /-- The line runs along the curve. -/
  curve_apply : ∀ t, curve t = A.cover (line (turns * t))
  /-- The curve carries the class of the element. -/
  carries : M.Carries curve (elementClass elt)

omit [IsManifold (𝓡 2) ∞ X] [T2Space X] in
/-- Some power of an element of genus 2 below `m + 1` is named in genus `m + 1`. -/
theorem exists_pow_eq_toGenusTwo (hm : 0 < m) (z : SurfaceGroup 2) :
    ∃ k, 0 < k ∧ k ≤ m ∧ ∃ u : SurfaceGroup (m + 1), toGenusTwo m u = z ^ k := by
  choose u i hi hu using fun k : ℕ => exists_eq_toGenusTwo_mul_pow hm (z ^ k)
  obtain ⟨a, ha, b, hb, hne, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (m + 1)) (t := Finset.range m) (f := i) (by simp)
    fun k _ => Finset.mem_range.2 (hi k)
  have hdiff : ∀ {a b : ℕ}, a < b → i a = i b →
      toGenusTwo m (u b * (u a)⁻¹) = z ^ (b - a) := fun {a b} hlt he => by
    have hb' : z ^ b = z ^ (b - a) * z ^ a := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    rw [hu b, hu a, he, ← mul_assoc] at hb'
    rw [map_mul, map_inv, mul_right_cancel hb', mul_inv_cancel_right]
  simp only [Finset.mem_range] at ha hb
  rcases hne.lt_or_gt with h | h
  · exact ⟨b - a, by omega, by omega, _, hdiff h he⟩
  · exact ⟨a - b, by omega, by omega, _, hdiff h he.symm⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- The line of a wall runs along a simple closed curve, if an element shifting it by whole turns
generates the elements which keep the wall. -/
theorem exists_periodCurve (A : AdaptedCover p ψ M) {V : (N.family hp).Wall} {L : ℝ → E}
    (hL : Continuous L) (hLp : ∀ s, p (L s) = N.band V.1.1 (s, 0)) (hr : range L = V.1.2)
    {k : ℕ} (hk0 : 0 < k) {h : SurfaceGroup (m + 1)}
    (hsh : ∀ s, A.deck h • L s = L (s + k))
    (hstab : ∀ x, moveWall (ψ (toGenusTwo m x)) V = V → ∃ l : ℤ, x = h ^ l) :
    ∃ c : SimpleClosedCurve (𝓡 2) M.carrier, ∀ t, c t = A.cover (L (k * t)) := by
  have hcont : Continuous fun t : ℝ => A.cover (L (k * t)) :=
    A.isCoveringMap.continuous.comp (hL.comp (by fun_prop))
  have hcomp : A.proj ∘ (fun t : ℝ => A.cover (L (k * t))) =
      fun t : ℝ => N.band V.1.1 (k * t, 0) :=
    funext fun t => (A.proj_cover _).trans (hLp _)
  have hsmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => A.cover (L (k * t)) := fun t =>
    (A.isLocalDiffeomorph _).contMDiffAt_of_comp_o hcont.continuousAt (by
      rw [hcomp]
      exact ((N.isAnnularBand _).contMDiff.comp ((contDiff_const.mul contDiff_id).prodMk
        contDiff_const).contMDiff).contMDiffAt)
  let c : SimpleClosedCurve (𝓡 2) M.carrier :=
    { toFun := fun t => A.cover (L (k * t))
      contMDiff_toFun := hsmooth
      periodic := fun t => by
        show A.cover (L (k * (t + 1))) = A.cover (L (k * t))
        rw [mul_add, mul_one, ← hsh]
        exact (A.deck h).2 _
      injective_mod := fun s t e => by
        obtain ⟨d, hd⟩ := exists_deckTransformation_apply_eq A.isCoveringMap e.symm
        obtain ⟨x, rfl⟩ := A.deck.surjective d
        have hd' : ψ (toGenusTwo m x) • L (k * s) = L (k * t) := (A.deck_smul x _).symm.trans hd
        obtain ⟨l, rfl⟩ := hstab x (TwoSidedFamily.Wall.eq_of_mem rfl
          (smul_mem_moveWall _ (show L (k * s) ∈ V.1.2 from hr ▸ mem_range_self _))
          (hd'.symm ▸ hr ▸ mem_range_self _))
        have hl : L (k * s + k * l) = L (k * t) := by
          rw [← hd', ← A.deck_smul, map_zpow]
          exact_mod_cast (zpow_smul_line (k := (k : ℤ)) (fun u => by exact_mod_cast hsh u) l
            (k * s)).symm
        refine ⟨l, ?_⟩
        have := Necklace.injective_line hp hLp hL hl
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
        apply mul_left_cancel₀ hk'
        rw [← this]
        ring
      immersion := fun t e => by
        have hd : HasFDerivAt (fun u : ℝ => ((k : ℝ) * u, (0 : ℝ)))
            (((k : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
          ((hasFDerivAt_id t).const_mul (k : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) t)
        have hband := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2) t
          (g := N.band V.1.1) (f := fun u : ℝ => ((k : ℝ) * u, (0 : ℝ)))
          ((N.isAnnularBand _).contMDiff.mdifferentiableAt (by simp))
          hd.differentiableAt.mdifferentiableAt
        rw [mfderiv_eq_fderiv, hd.fderiv] at hband
        have hchain := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓡 2) t (g := A.proj)
          (f := fun u : ℝ => A.cover (L (k * u)))
          (A.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
          ((hsmooth t).mdifferentiableAt (by simp))
        rw [hcomp] at hchain
        have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
            (N.band V.1.1 ∘ fun u : ℝ => ((k : ℝ) * u, (0 : ℝ))) t (1 : ℝ) = 0 := by
          show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => N.band V.1.1 ((k : ℝ) * u, 0)) t (1 : ℝ) = 0
          rw [hchain]
          refine (congrArg (mfderiv (𝓡 2) (𝓡 2) A.proj (A.cover (L (k * t)))) e).trans ?_
          exact map_zero (mfderiv (𝓡 2) (𝓡 2) A.proj (A.cover (L (k * t))))
        rw [hband] at hz
        have h0 := ((N.isAnnularBand V.1.1).bijective_mfderiv _).1
          (a₁ := ((((k : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod 0) (1 : ℝ) : ℝ × ℝ)) (a₂ := 0)
          (by rw [map_zero]; exact hz)
        have hk' : ((((k : ℝ) • ContinuousLinearMap.id ℝ ℝ).prod 0) (1 : ℝ) : ℝ × ℝ).1 =
            (0 : ℝ × ℝ).1 := congrArg Prod.fst h0
        simp at hk'
        exact hk0.ne' (by exact_mod_cast hk') }
  exact ⟨c, fun t => rfl⟩

omit [IsManifold (𝓡 2) ∞ X] in
/-- **Periods.**  Every wall has a period with a short element, uniformly in the covering. -/
theorem exists_period [NeZero n] (hps : Surjective p) :
    ∃ ℓ : ℕ, ∀ {m : ℕ} {M : MarkedSurface (m + 1)} (A : AdaptedCover p ψ M)
      (V : (N.family hp).Wall),
        ∃ P : Period A V, IsSmallClass ((4 * m + 1) * (m * ℓ + 2 * m)) P.elt := by
  classical
  have hbase : ∀ j, ∃ (L₀ : ℝ → E) (γ : Canon.deckTransformations p), Continuous L₀ ∧
      (∀ s, p (L₀ s) = N.band j (s, 0)) ∧ ∀ s, L₀ (s + 1) = γ • L₀ s := fun j => by
    obtain ⟨u, hu⟩ := hps (N.band j (0, 0))
    obtain ⟨W, rfl, -⟩ := TwoSidedFamily.exists_wall (F := N.family hp) (y := u) (i := j)
      (show p u ∈ N.core j from ⟨0, hu.symm⟩)
    obtain ⟨L, hL, hLp, -⟩ := exists_line W
    obtain ⟨γ, hγ⟩ := exists_translation hL hLp
    exact ⟨L, γ, hL, hLp, hγ⟩
  choose L₀ γ₀ hL₀ hL₀p hγ₀ using hbase
  choose len hlen using fun j => exists_hasLengthLE (ψ.symm (γ₀ j))
  refine ⟨Finset.univ.sup len, fun {m M} A V => ?_⟩
  have hm : 0 < m := by have := M.two_le; omega
  obtain ⟨L, hL, hLp, hr⟩ := exists_line V
  obtain ⟨γ, hγ⟩ := exists_translation hL hLp
  obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp
    (show p (L 0) = p (L₀ V.1.1 0) by rw [hLp, hL₀p])
  have hline : ∀ s, L s = g • L₀ V.1.1 s := congrFun (hp.eq_of_comp_eq hL
    (g.1.continuous.comp (hL₀ _)) (funext fun s => by
      show p (L s) = p (g.1 (L₀ V.1.1 s))
      rw [g.2, hLp, hL₀p]) 0 hg.symm)
  have hconj : γ = g * γ₀ V.1.1 * g⁻¹ := eq_of_smul_eq_smul hp (e := L 0) (by
    rw [← hγ, hline 0, mul_smul, mul_smul, inv_smul_smul, ← hγ₀, ← hline])
  have hpow : ∀ (j : ℤ) s, γ ^ j • L s = L (s + j) := fun j s =>
    (deckTransformations_apply_add_int γ hγ s j).symm
  -- the least number of turns
  let Q : ℕ → Prop := fun k => 0 < k ∧ ∃ u : SurfaceGroup (m + 1), toGenusTwo m u = ψ.symm γ ^ k
  obtain ⟨k₁, hk₁, hk₁m, hu₁⟩ := exists_pow_eq_toGenusTwo hm (ψ.symm γ)
  have hQ : ∃ k, Q k := ⟨k₁, hk₁, hu₁⟩
  set k := Nat.find hQ with hkdef
  obtain ⟨hk0, h, hh⟩ : Q k := Nat.find_spec hQ
  have hkm : k ≤ m := (Nat.find_min' hQ ⟨hk₁, hu₁⟩).trans hk₁m
  have hsh : ∀ s, A.deck h • L s = L (s + k) := fun s => by
    rw [A.deck_smul, hh, map_pow, ψ.apply_symm_apply, ← zpow_natCast, hpow]
    norm_num
  have hne1 : h ≠ 1 := fun e => by
    have h1 := hsh 0
    rw [e, map_one, one_smul] at h1
    have := Necklace.injective_line hp hLp hL h1
    exact hk0.ne' (by exact_mod_cast (show (k : ℝ) = 0 by linarith))
  have hstab : ∀ x, moveWall (ψ (toGenusTwo m x)) V = V → ∃ l : ℤ, x = h ^ l := fun x hx => by
    obtain ⟨j, hj⟩ := exists_shift hp hx hL hLp hr
    have hgen : toGenusTwo m x = ψ.symm γ ^ j := ψ.injective (by
      rw [map_zpow, ψ.apply_symm_apply]
      exact eq_of_smul_eq_smul hp (e := L 0) ((hj 0).trans (hpow j 0).symm))
    refine ⟨j / k, toGenusTwo_injective hm ?_⟩
    have hkey : toGenusTwo m (x * (h ^ (j / k))⁻¹) = ψ.symm γ ^ (j % k) := by
      rw [map_mul, map_inv, map_zpow, hgen, hh, ← zpow_natCast, ← zpow_mul, ← zpow_sub,
        Int.emod_def]
    have hr0 : (j % k).toNat = 0 := by
      by_contra hne
      have hlt := Int.emod_lt_of_pos j (show (0 : ℤ) < k by omega)
      exact Nat.find_min hQ (m := (j % k).toNat) (by omega)
        ⟨by omega, _, by rw [hkey, ← zpow_natCast, Int.toNat_of_nonneg
          (Int.emod_nonneg _ (by omega))]⟩
    have hj0 : j % k = 0 := by
      have := Int.emod_nonneg j (show (k : ℤ) ≠ 0 by omega)
      omega
    rwa [hj0, zpow_zero, map_mul, map_inv, mul_inv_eq_one] at hkey
  obtain ⟨c, hc⟩ := exists_periodCurve A hL hLp hr hk0 hsh hstab
  refine ⟨⟨L, hL, hLp, hr, k, hk0, h, hne1, hsh, hstab, c, hc, ?_⟩, ?_⟩
  · refine ⟨h, hne1, rfl, ?_⟩
    rw [show c.toFun = fun t => A.cover (L (k * t)) from funext hc]
    refine (A.loopRepresents ⟨fun t => L (k * t), hL.comp (by fun_prop)⟩ h
      fun t => ?_)
    show L (k * (t + 1)) = A.deck h • L (k * t)
    rw [hsh, mul_add, mul_one]
  · refine exists_conj_hasLengthLE hm (z := (ψ.symm g)⁻¹) ?_
    have he : (ψ.symm g)⁻¹ * toGenusTwo m h * ((ψ.symm g)⁻¹)⁻¹ = ψ.symm (γ₀ V.1.1) ^ k := by
      rw [hh, hconj, map_mul, map_mul, map_inv, conj_pow]
      group
    rw [he, ← zpow_natCast]
    exact ((hlen _).zpow _).mono (by
      rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul hkm (Finset.le_sup (Finset.mem_univ _)))

end NormalSurfaces.Conjugacy

end
