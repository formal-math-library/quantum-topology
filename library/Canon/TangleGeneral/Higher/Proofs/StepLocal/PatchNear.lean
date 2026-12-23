import Canon.CobordismGeneral.Generation.Proofs.Forms.CoordinatesNear
import Canon.CobordismGeneral.Generation.Proofs.Forms.Extension
import Canon.TangleGeneral.Higher.Proofs.Morse.Chart

/-!
# Morse patches persist around compact sets

In a continuous family of submanifolds let the member at one parameter have an aligned Morse patch
around a compact set of its points.  The parametrisation extends to the members nearby, there the
horizontal times of the rows and the other coordinates are again coordinates, and in them the last
time extends with the same signs.  So an open set around the compact set cuts every member in a
part with such a patch.

## Main results

* `TangleGeneral.Higher.HasMorsePatchOn.exists_isMorseChart_near`: the persistence.
-/

open Set Filter Function Canon Canon.Bordism
open CobordismGeneral.Generation (morseForms isOpen_morseForms convex_morseForms
  exists_coordinates_near exists_extension_of_forms)
open CobordismLow.Sites (exists_compact_preimage exists_immersion_extension
  eventually_exists_of_immersion)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ} {P : Type} [MetricSpace P]
  {S : Set ((Fin (k + (n + 1)) → ℝ) × P)}

/-- **Patches persist.** A compact part of a member with an aligned Morse patch on it lies in an
open set in which the family has an aligned Morse chart. -/
theorem HasMorsePatchOn.exists_isMorseChart_near (hS : IsFibrewiseSubmanifold (n + 1) S) {x : P}
    {D : Set (Fin (k + (n + 1)) → ℝ)} (h : HasMorsePatchOn j {y | (y, x) ∈ S} D)
    {C : Set (Fin (k + (n + 1)) → ℝ)} (hC : IsCompact C) (hCS : ∀ y ∈ C, (y, x) ∈ S)
    (hCD : C ⊆ D) :
    ∃ A : Set ((Fin (k + (n + 1)) → ℝ) × P), IsOpen A ∧ (∀ y ∈ C, (y, x) ∈ A) ∧
      ∃ dom φ F, IsMorseChart j (S ∩ A) univ dom φ F := by
  obtain ⟨W, domU, φU, FU, -, hDW, h⟩ := h
  let dom₀ : Set (Fin (n + 1) → ℝ) := {p | (p, ()) ∈ domU}
  let φ₀ : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun p ↦ φU (p, ())
  have hdom₀ : IsOpen dom₀ := h.isOpen.preimage (Continuous.prodMk_left ())
  have hφ₀ : ContDiffOn ℝ ∞ φ₀ dom₀ := fun p hp ↦ (h.smooth.1 (p, ()) hp).contDiffWithinAt
  have himm₀ : ∀ p ∈ dom₀, Injective (fderiv ℝ φ₀ p) := fun p hp ↦
    h.injective_fibreDeriv (p, ()) hp
  have hinj₀ : InjOn φ₀ dom₀ := fun p hp p' hp' he ↦
    congrArg Prod.fst (h.injOn hp hp' (Prod.ext he rfl))
  have hmem₀ : ∀ p ∈ dom₀, (φ₀ p, x) ∈ S := fun p hp ↦
    ((h.mem_iff (φ₀ p) () trivial).2 ⟨p, hp, rfl⟩).1
  obtain ⟨C₀, hC₀, hC₀d, hCC₀⟩ := exists_compact_preimage hS (Module.finrank_fin_fun ℝ) hdom₀
    hφ₀ hmem₀ himm₀ hC hCS fun y hy ↦ by
      obtain ⟨p, hp, he⟩ := (h.mem_iff y () trivial).1 ⟨hCS y hy, hDW ⟨hCS y hy, hCD hy⟩⟩
      exact ⟨p, hp, he⟩
  -- the parametrisation at the parameters nearby
  obtain ⟨U, ψ, hU, hCU, hψ, hψinj, hψimm, hψS, hψx⟩ :=
    exists_immersion_extension hS hdom₀ hφ₀ hmem₀ hinj₀ himm₀ hC₀ hC₀d
  -- the rows and the other coordinates
  let L : (Fin (n + 1) → ℝ) × (Fin (k + (n + 1)) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
    ContinuousLinearMap.pi fun i ↦ if hi : i.1 < j ∧ j ≤ n then
      (ContinuousLinearMap.proj (⟨k + n - j + i, by omega⟩ : Fin (k + (n + 1)))).comp
        (ContinuousLinearMap.snd ℝ _ _)
    else (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
  let g : (Fin (n + 1) → ℝ) × P → Fin (n + 1) → ℝ := fun q ↦ L (q.1, ψ q)
  have hg : IsSmoothAlongFibres g U :=
    ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk hψ).comp_left L
  have hgx : ∀ p, (p, x) ∈ U → g (p, x) = p := fun p hp ↦ funext fun i ↦ by
    by_cases hi : i.1 < j ∧ j ≤ n
    · simp only [g, L, ContinuousLinearMap.pi_apply, dif_pos hi, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, (hψx p hp).2]
      exact h.row_eq (p, ()) (hψx p hp).1 hi.2 ⟨i, hi.1⟩
    · simp [g, L, dif_neg hi]
  obtain ⟨ξ, T, R, hT, -, hRU, hC₀T, hξ, hξbij, hgξ, hξx⟩ :=
    exists_coordinates_near hU hg hgx hC₀ fun p hp ↦ hCU ⟨hp, rfl⟩
  -- the last time in these coordinates
  let φ : (Fin (n + 1) → ℝ) × P → Fin (k + (n + 1)) → ℝ := fun q ↦ ψ (ξ q, q.2)
  have hφ : IsSmoothAlongFibres φ T := hψ.comp hξ hT hU fun q hq ↦ hRU (hξbij.mapsTo hq)
  have hφx : ∀ p, (p, x) ∈ T → p ∈ dom₀ ∧ φ (p, x) = φ₀ p := fun p hp ↦ by
    have hm : (p, x) ∈ U := by simpa [hξx p hp] using hRU (hξbij.mapsTo hp)
    refine ⟨(hψx p hm).1, ?_⟩
    simp only [φ, hξx p hp, (hψx p hm).2]
  obtain ⟨F, B, hF, hFB, hB, hBT, hC₀B, hFeq, -⟩ := exists_extension_of_forms isOpen_morseForms
    convex_morseForms (F₀ := fun p ↦ FU (p, ()))
    (contDiff_iff_contDiffAt.2 fun p ↦ h.smooth_height.1 (p, ()) trivial)
    (fun p ↦ h.mem_morseForms (p, ())) hT (G := fun q ↦ φ q (Fin.last (k + n)))
    (hφ.comp_left (ContinuousLinearMap.proj (Fin.last (k + n)))) (x := x) (fun p hp ↦ by
      obtain ⟨hd, he⟩ := hφx p hp
      rw [he]
      exact h.last_eq (p, ()) hd) hC₀ hC₀T
  have himm : ∀ q ∈ T, Injective (fibreDeriv φ q) := fun q hq ↦ by
    have hd₁ := HasFDerivAt.comp (g := fun e ↦ g (e, q.2)) q.1
      (hg.hasFDerivAt (q := (ξ q, q.2)) (hRU (hξbij.mapsTo hq))) (hξ.hasFDerivAt hq)
    have hev : (fun e ↦ g (ξ (e, q.2), q.2)) =ᶠ[𝓝 q.1] id :=
      eventually_of_mem ((hT.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
        fun e he ↦ hgξ (e, q.2) he
    have hd := hd₁.unique ((hasFDerivAt_id q.1).congr_of_eventuallyEq hev)
    have hξi : Injective (fibreDeriv ξ q) := fun u v huv ↦
      (DFunLike.congr_fun hd u).symm.trans
        ((congrArg (fibreDeriv g (ξ q, q.2)) huv).trans (DFunLike.congr_fun hd v))
    have hφd := HasFDerivAt.comp (g := fun e ↦ ψ (e, q.2)) q.1
      (hψ.hasFDerivAt (q := (ξ q, q.2)) (hRU (hξbij.mapsTo hq))) (hξ.hasFDerivAt hq)
    rw [(hφ.hasFDerivAt hq).unique hφd]
    exact (hψimm _ (hRU (hξbij.mapsTo hq))).comp hξi
  have hinj : InjOn (fun q ↦ (φ q, q.2)) T := fun q hq q' hq' he ↦ by
    obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
    exact hξbij.injOn hq hq'
      (hψinj (hRU (hξbij.mapsTo hq)) (hRU (hξbij.mapsTo hq')) (Prod.ext he₁ he₂))
  have hφS : ∀ q ∈ B, (φ q, q.2) ∈ S := fun q hq ↦ hψS _ (hRU (hξbij.mapsTo (hBT hq)))
  have hnhds : ∀ q ∈ B, (φ q, q.2) ∈
      interior {z | z ∈ S → ∃ p, (p, z.2) ∈ B ∧ φ (p, z.2) = z.1} := fun q hq ↦
    mem_interior_iff_mem_nhds.2 (eventually_exists_of_immersion hS (Module.finrank_fin_fun ℝ) hB
      (hφ.mono hBT) hφS hq (himm q (hBT hq)) (hB.mem_nhds hq))
  refine ⟨interior {z | z ∈ S → ∃ p, (p, z.2) ∈ B ∧ φ (p, z.2) = z.1}, isOpen_interior,
    fun y hy ↦ ?_, B, φ, F,
    { isOpen_params := isOpen_univ
      isOpen := hB
      snd_mem := fun _ _ ↦ trivial
      smooth := hφ.mono hBT
      injective_fibreDeriv := fun q hq ↦ himm q (hBT hq)
      injOn := hinj.mono hBT
      mem_iff := fun y s _ ↦ ⟨fun hy ↦ interior_subset hy.2 hy.1, ?_⟩
      smooth_height := hF
      mem_morseForms := hFB
      last_eq := fun q hq ↦ (hFeq hq).symm
      row_eq := fun q hq hj i ↦ ?_ }⟩
  · obtain ⟨p, hp, rfl⟩ := hCC₀ hy
    rw [← (hφx p (hC₀T p hp)).2]
    exact hnhds (p, x) (hC₀B p hp)
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hφS (p, s) hp, hnhds (p, s) hp⟩
  · have hg' := congrFun (hgξ q (hBT hq)) ⟨i, by omega⟩
    simp only [g, L, ContinuousLinearMap.pi_apply] at hg'
    rw [dif_pos (show ((⟨i, by omega⟩ : Fin (n + 1)) : ℕ) < j ∧ j ≤ n from ⟨i.2, hj⟩)] at hg'
    exact hg'

end TangleGeneral.Higher
