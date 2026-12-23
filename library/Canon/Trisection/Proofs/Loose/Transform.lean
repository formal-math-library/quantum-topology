/-
Loose systems under diffeomorphisms and changes of parameters.
-/
import Canon.Trisection.Proofs.Loose.Basic
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.Naturality
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Reparam

/-!
# Changes of a loose system that keep its markings

An orientation preserving map that is injective on the curves carries a marking to a marking of
the image.  Curves with the same points, in any parameters and directions, have related markings.

## Main results

* `HandleCalculus.IsMarkingOf.mapDiffeomorph`.
* `HandleCalculus.IsMarkingOf.related_of_range_eq`.
-/

open Set Function Module Canon Canon.CodeValue
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {I : Type*} {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {col : I → Fin 3} {γ γ' : I → SimpleClosedCurve (𝓡 2) F}

/-- A diffeomorphism carries a loose system to a loose system. -/
theorem IsLooseSystem.mapDiffeomorph {G : Type*} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] (hl : IsLooseSystem col γ)
    (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ G) : IsLooseSystem col fun i => (γ i).mapDiffeomorph φ where
  disjoint i j hc hne := by
    simp only [SimpleClosedCurve.range_mapDiffeomorph]
    exact (disjoint_image_iff φ.injective).2 (hl.disjoint i j hc hne)
  transverse i j hc := (hl.transverse i j hc).mapDiffeomorph φ
  noTriple i j l h₁ h₂ h₃ z := by
    simp only [SimpleClosedCurve.range_mapDiffeomorph]
    rintro ⟨a, ha, rfl⟩ hj hk
    exact hl.noTriple i j l h₁ h₂ h₃ a ha (φ.injective.mem_set_image.1 hj)
      (φ.injective.mem_set_image.1 hk)

variable [IsManifold (𝓡 2) ∞ F]

/-- A system whose curves have the points of those of a loose system is loose. -/
theorem IsLooseSystem.of_range_eq [T2Space F] (hl : IsLooseSystem col γ)
    (hr : ∀ i, (γ' i).range = (γ i).range) : IsLooseSystem col γ' where
  disjoint i j hc hne := by rw [hr, hr]; exact hl.disjoint i j hc hne
  transverse i j hc :=
    SimpleClosedCurve.IsTransverse.of_range_eq (hl.transverse i j hc) (hr i) (hr j)
  noTriple i j l h₁ h₂ h₃ z := by simp only [hr]; exact hl.noTriple i j l h₁ h₂ h₃ z

variable {o : ManifoldOrientation (𝓡 2) F} {X Y : Type}
  {M : Marking col X} {N : Marking col Y} {pt : X → F} {pt' : Y → F}

/-- An orientation preserving diffeomorphism carries a marking to one of the image. -/
theorem IsMarkingOf.mapDiffeomorph {G : Type*} [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ G]
    {o' : ManifoldOrientation (𝓡 2) G} (h : IsMarkingOf o γ M pt) (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ G)
    (hφ : IsOrientationPreserving o o' φ) :
    IsMarkingOf o' (fun i => (γ i).mapDiffeomorph φ) M (φ ∘ pt) where
  injective := φ.injective.comp h.injective
  apply_pos x i hx := congrArg φ (h.apply_pos x i hx)
  on_of_mem x i hx := by
    rw [SimpleClosedCurve.range_mapDiffeomorph] at hx
    exact h.on_of_mem x i (φ.injective.mem_set_image.1 hx)
  exists_crossing i j z hc hi hj := by
    rw [SimpleClosedCurve.range_mapDiffeomorph] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨x, hx⟩ := h.exists_crossing i j a hc ha (φ.injective.mem_set_image.1 hj)
    exact ⟨x, congrArg φ hx⟩
  windowed := h.windowed
  sign_iff x := by
    obtain ⟨ne1, ne2, -⟩ := add_one_ne (M.miss x)
    have hv : ∀ i t, ((γ i).mapDiffeomorph φ).velocity t =
        differential (𝓡 2) (𝓡 2) φ (γ i t) ((γ i).velocity t) := fun i t =>
      velocity_of_map (fun _ => rfl) (φ.mdifferentiable (by simp) _)
    rw [h.sign_iff, IsPositivePair, IsPositivePair, hv, hv, h.apply_time ne1, h.apply_time ne2]
    obtain ⟨e, he⟩ := hφ (pt x)
    rw [he]
    refine iff_of_eq (congrArg _ (funext fun r => ?_))
    simp only [frameMap, comp_apply]
    rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast e r) =
      Fin.cast finrank_euclideanSpace_fin r from Fin.ext rfl]
    generalize Fin.cast finrank_euclideanSpace_fin r = u
    fin_cases u <;> rfl

/-- Curves with the same points, in any parameters and directions, have related markings. -/
theorem IsMarkingOf.related_of_range_eq [T2Space F] (hl : IsLooseSystem col γ)
    (hr : ∀ i, (γ' i).range = (γ i).range) (h : IsMarkingOf o γ M pt)
    (h' : IsMarkingOf o γ' N pt') : M.Related N := by
  choose u R hu hud hub husgn hult huspan _ using fun i => exists_reparam (hr i).le
  choose t ht using fun x c => (hub (M.curve x c)).2 (M.time x c)
  have happ : ∀ x c, c ≠ M.miss x → γ' (M.curve x c) (t x c) = pt x := fun x c hc => by
    rw [← hu, ht, h.apply_time hc]
  let sgn : X → ℤˣ := fun x => M.reversalSign R x * M.sign x
  let M' : Marking col X := ⟨M.miss, M.curve, t, sgn, M.col_curve, fun x y c hx hy hxy he =>
    M.time_inj x y c hx hy hxy (by rw [← ht x c, ← ht y c, hxy, he])⟩
  have hpos : ∀ x i, M.On x i → u i (M'.pos x i) = M.pos x i := fun x i hx => by
    have := ht x (col i)
    rw [show M.curve x (col i) = i from hx.2] at this
    exact this
  have hrev : M.IsReversal M' R := by
    refine ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, fun i x y hx hy hlt => ?_⟩
    rw [← hpos x i hx, ← hpos y i hy, hult] at hlt
    cases hR : R i <;> simpa [hR] using hlt
  have hM' : IsMarkingOf o γ' M' pt := by
    refine ⟨h.injective, fun x i hx => ?_, fun x i hx => h.on_of_mem x i (hr i ▸ hx),
      fun i j z hc hi hj => h.exists_crossing i j z hc (hr i ▸ hi) (hr j ▸ hj),
      fun i x y hx hy => huspan i _ _ ?_, fun x => ?_⟩
    · have := happ x (col i) hx.1
      rwa [show M.curve x (col i) = i from hx.2] at this
    · rw [hpos x i hx, hpos y i hy]
      exact h.windowed i x y hx hy
    · obtain ⟨ne1, ne2, ne12⟩ := add_one_ne (M.miss x)
      show M.reversalSign R x * M.sign x = 1 ↔ IsPositivePair o (pt x)
        ((γ' (M.curve x (M.miss x + 1))).velocity (t x (M.miss x + 1)))
        ((γ' (M.curve x (M.miss x + 2))).velocity (t x (M.miss x + 2)))
      rw [IsPositivePair, velocity_of_comp (hud _) (hu _), velocity_of_comp (hud _) (hu _), ht, ht]
      obtain ⟨hα, hα'⟩ := husgn (M.curve x (M.miss x + 1)) (t x (M.miss x + 1))
      obtain ⟨hβ, hβ'⟩ := husgn (M.curve x (M.miss x + 2)) (t x (M.miss x + 2))
      have htr := hl.transverse (M.curve x (M.miss x + 1)) (M.curve x (M.miss x + 2))
        (by rwa [M.col_curve x _ ne1, M.col_curve x _ ne2]) _ _
        ((h.apply_time ne1).trans (h.apply_time ne2).symm)
      have hprod : 0 < deriv (u (M.curve x (M.miss x + 1))) (t x (M.miss x + 1)) *
          deriv (u (M.curve x (M.miss x + 2))) (t x (M.miss x + 2)) ↔
          R (M.curve x (M.miss x + 1)) = R (M.curve x (M.miss x + 2)) := by
        rcases lt_or_gt_of_ne hα with h₁ | h₁ <;> rcases lt_or_gt_of_ne hβ with h₂ | h₂ <;>
          simp [mul_pos_iff, h₁, h₂, h₁.not_gt, h₂.not_gt, Bool.eq_iff_iff, hα', hβ']
      rw [isPositiveFrame_pair_smul_iff htr hα hβ, hprod]
      have hs := h.sign_iff x
      rw [IsPositivePair] at hs
      rw [← hs, Marking.reversalSign]
      generalize R (M.curve x (M.miss x + 1)) = r₁, R (M.curve x (M.miss x + 2)) = r₂
      rcases Int.units_eq_one_or (M.sign x) with hx | hx <;> rw [hx] <;>
        cases r₁ <;> cases r₂ <;> decide
  exact (Marking.Related.reversal R hrev).trans (hM'.related (hl.of_range_eq hr) h')

end HandleCalculus

end
