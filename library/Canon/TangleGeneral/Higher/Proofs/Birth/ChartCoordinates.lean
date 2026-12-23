import Canon.TangleGeneral.Higher.Proofs.Birth.Canonical
import Canon.TangleGeneral.Higher.Proofs.Charts.MemberParametrisation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The coordinates of a birth chart are continuous

A birth chart of a part of a family is, near each of its points, a homeomorphism onto the family:
the nearby points of the family, at the nearby parameters, lie in the part and their coordinates
are near the coordinates of the point.

## Main results

* `TangleGeneral.Higher.IsBirthChart.eventually_exists_coord`: the part is a neighbourhood.
* `TangleGeneral.Higher.IsBirthChart.eventually_coord_mem`: the coordinates are continuous.
-/

open Set Filter Function HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- **A chart covers the nearby points of the family**: they are in the part, with coordinates
near those of the point. -/
theorem IsBirthChart.eventually_exists_coord (h : IsBirthChart p M dom φ F sh) (hM : M ⊆ σ.M)
    {x : Fin (n + 1) → ℝ} {s : ExtSimplex l} (hx : (x, s.1) ∈ dom)
    {N : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))} (hN : N ∈ 𝓝 (x, s.1)) :
    ∀ᶠ z in 𝓝 (φ (x, s.1), s), ((0 : Fin 0 → ℝ), z) ∈ σ.M →
      ∃ τ, (τ, z.2.1) ∈ N ∧ (τ, z.2.1) ∈ dom ∧ φ (τ, z.2.1) = z.1 := by
  let D : Set (Fin (n + 1) → ℝ) := (fun y ↦ (y, s.1)) ⁻¹' dom
  have hD : IsOpen D := h.isOpen.preimage (Continuous.prodMk_left s.1)
  have hφD : ContDiffOn ℝ ∞ (fun y ↦ φ (y, s.1)) D :=
    h.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hy ↦ hy
  obtain ⟨W, P, g, hW, hxW, hWD, hP, hg, hWP, -⟩ :=
    exists_leftInverse_nhds hD hφD (e := x) hx (h.injective_fderiv _ hx)
  have hgx : g (φ (x, s.1)) = x := (hWP x hxW).2
  have hgd : DifferentiableAt ℝ g (φ (x, s.1)) :=
    (hg.contDiffAt (hP.mem_nhds (hWP x hxW).1)).differentiableAt (by simp)
  have hmem : ∀ τ (t : ExtSimplex l), (τ, t.1) ∈ dom →
      ((0 : Fin 0 → ℝ), φ (τ, t.1), t) ∈ σ.M := fun τ t hτ ↦ hM ((h.mem_iff _ t).2 ⟨τ, hτ, rfl⟩)
  obtain ⟨-, Y, -, -, -, hY, hxY, -, -, -, hinj⟩ := exists_memberCoordinates_point σ
    (x := ((0 : Fin 0 → ℝ), φ (x, s.1), s)) (hmem x s hx) hP (hWP x hxW).1 hg
    (bijective_domRestrict_verticalSpace σ hW (hφD.mono hWD) (fun u hu ↦ hmem u s (hWD hu)) hxW
      hgd fun u hu ↦ (hWP u hu).2)
  let Φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) :=
    fun q ↦ (g (φ q), q.2)
  have hφ : ContDiffAt ℝ ∞ φ (x, s.1) := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)
  have hΦ : ContDiffAt ℝ ∞ Φ (x, s.1) :=
    ((hg.contDiffAt (hP.mem_nhds (hWP x hxW).1)).comp (x, s.1) hφ).prodMk contDiffAt_snd
  -- the differential is bijective
  have hΦd : HasFDerivAt Φ (((fderiv ℝ g (φ (x, s.1))).comp (fderiv ℝ φ (x, s.1))).prod
      (ContinuousLinearMap.snd ℝ _ _)) (x, s.1) :=
    (hgd.hasFDerivAt.comp (x, s.1) (hφ.differentiableAt (by simp)).hasFDerivAt).prodMk
      hasFDerivAt_snd
  have hid : ∀ u, fderiv ℝ g (φ (x, s.1)) (fderiv ℝ φ (x, s.1) (u, 0)) = u := fun u ↦
    DFunLike.congr_fun (((hgd.hasFDerivAt.comp x ((hφ.differentiableAt (by simp)).hasFDerivAt.comp
      x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s.1))).congr_of_eventuallyEq
        (eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦ (hWP y hy).2.symm)).unique
          (hasFDerivAt_id x)) u
  have hsurj : LinearMap.range (fderiv ℝ Φ (x, s.1)).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective).1 ?_)
    refine (injective_iff_map_eq_zero _).2 fun ⟨u, v⟩ hw ↦ ?_
    rw [hΦd.fderiv] at hw
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 hw
    obtain rfl : v = 0 := h₂
    exact Prod.ext ((hid u).symm.trans h₁) rfl
  have hopen := (hΦ.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj
  rw [show Φ (x, s.1) = (x, s.1) from Prod.ext hgx rfl] at hopen
  -- coordinates near `x` with values near the point
  have hN' : ∀ᶠ q in 𝓝 (x, s.1), q ∈ N ∧ q ∈ dom ∧
      ((0 : Fin 0 → ℝ), φ q, toSimplex q.2) ∈ Y := by
    have hc : ContinuousAt (fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦
        (((0 : Fin 0 → ℝ), φ q, toSimplex q.2) : Total 0 (k + (n + 1)) l)) (x, s.1) :=
      continuousAt_const.prodMk (hφ.continuousAt.prodMk
        (continuous_toSimplex.comp continuous_snd).continuousAt)
    filter_upwards [hN, h.isOpen.mem_nhds hx,
      hc.preimage_mem_nhds (hY.mem_nhds (by rwa [toSimplex_val]))] with q h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  have himage := hopen ▸ image_mem_map hN'
  have hz : Tendsto (fun z : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ (g z.1, z.2.1))
      (𝓝 (φ (x, s.1), s)) (𝓝 (x, s.1)) := by
    have hga : ContinuousAt (fun z : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ g z.1)
        (φ (x, s.1), s) :=
      hgd.continuousAt.comp (f := Prod.fst) (x := (φ (x, s.1), s)) continuousAt_fst
    have := hga.tendsto.prodMk_nhds
      ((continuous_subtype_val.comp continuous_snd).tendsto (φ (x, s.1), s))
    simpa [hgx] using this
  filter_upwards [hz.eventually himage,
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hY.mem_nhds hxY)]
    with z hzi hzY hz
  obtain ⟨⟨τ', w⟩, ⟨hτN, hτ'd, hτY⟩, heq⟩ := hzi
  obtain ⟨hg', rfl : w = z.2.1⟩ := Prod.mk.inj heq
  rw [toSimplex_val] at hτY
  have := hinj ⟨hmem τ' z.2 hτ'd, hτY⟩
    (x₂ := (((0 : Fin 0 → ℝ), z.1, z.2) : Total 0 (k + (n + 1)) l))
    ⟨hz, hzY⟩ (Prod.ext hg' rfl)
  have hφe : φ (τ', z.2.1) = z.1 := congrArg (fun y : Total 0 (k + (n + 1)) l ↦ y.2.1) this
  exact ⟨τ', hτN, hτ'd, hφe⟩

/-- **The coordinates are continuous**: a point near that of `x`, at a nearby parameter, has its
coordinates near `x`. -/
theorem IsBirthChart.eventually_coord_mem (h : IsBirthChart p M dom φ F sh) (hM : M ⊆ σ.M)
    {x : Fin (n + 1) → ℝ} {s : ExtSimplex l} (hx : (x, s.1) ∈ dom)
    {N : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))} (hN : N ∈ 𝓝 (x, s.1)) :
    ∀ᶠ z in 𝓝 (φ (x, s.1), s),
      ∀ τ, (τ, z.2.1) ∈ dom → φ (τ, z.2.1) = z.1 → (τ, z.2.1) ∈ N := by
  filter_upwards [h.eventually_exists_coord hM hx hN] with z hz τ hτ he
  obtain ⟨τ', hτN, hτ', he'⟩ := hz (hM ((h.mem_iff _ z.2).2 ⟨τ, hτ, he⟩))
  rwa [(Prod.mk.inj (h.injOn hτ hτ' (Prod.ext (he.trans he'.symm) rfl))).1]

end TangleGeneral.Higher
