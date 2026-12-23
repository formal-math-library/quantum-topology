import Canon.TangleGeneral.Higher.Proofs.Birth.FoldSet
import Canon.TangleGeneral.Higher.Proofs.Birth.LargeFlattening

/-!
# Conditions on the charts of members around a core

A member has a condition around a closed core when a birth chart of an open part of it containing
its points in the core has a height with this condition.  If the condition is open in jointly
smooth families of heights and the core meets the family compactly near each parameter, members
with it form an open set of parameters, as charts extend to the parameters nearby with the same
height at the parameter.  The condition only reads the member, so it pulls back.  Steepness of
rows and sides are such conditions.

## Main definitions

* `TangleGeneral.Higher.HasCoreChart p σ Z s C`: a chart around the core with the condition.
* `TangleGeneral.Higher.IsRowSteep`, `IsSideSteep`: steepness of one height.

## Main results

* `TangleGeneral.Higher.isOpen_setOf_hasCoreChart`: the parameters and values with it are open.
* `TangleGeneral.Higher.isOpen_setOf_isRowSteep`, `isOpen_setOf_isSideSteep`: they are open.
-/

open Set Filter HigherBord
open Canon.Bordism (IsSmoothAlongFibres)
open CobordismGeneral (IsAxisFunction)
open CobordismGeneral.Generation (axisZoom axisZoom_eq_integral)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}

/-- **A birth chart around the core with a condition on its height**: a chart of an open part of
the member which contains its points in the core. -/
def HasCoreChart (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)) (s : ExtSimplex l)
    (C : ((Fin (n + 1) → ℝ) → ℝ) → Prop) : Prop :=
  ∃ W₀ dom φ F sh, IsOpen W₀ ∧
    IsBirthChart p (memberOverPoint σ.M s ∩ {y | y.2.1 ∈ W₀}) dom φ F sh ∧
    (∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M → (y, s) ∈ Z → y ∈ W₀) ∧
    C fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)} {s : ExtSimplex l}
  {C C' : ((Fin (n + 1) → ℝ) → ℝ) → Prop}

/-- A condition which follows for smooth axis functions follows around the core. -/
theorem HasCoreChart.mono (h : HasCoreChart p σ Z s C)
    (hCC' : ∀ f, ContDiff ℝ ∞ f → IsAxisFunction f p → C f → C' f) : HasCoreChart p σ Z s C' :=
  let ⟨W₀, dom, φ, F, sh, hW, hc, hZ, hC⟩ := h
  ⟨W₀, dom, φ, F, sh, hW, hc, hZ, hCC' _
    (hc.contDiff_height.comp (contDiff_id.prodMk contDiff_const)) (hc.isAxisFunction _) hC⟩

/-- Conditions around the core pull back. -/
theorem hasCoreChart_preimage_iff {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
    (f : Fin (m + 1) → Fin (l + 1)) (hτ : τ.M = Total.map f ⁻¹' σ.M) (t : ExtSimplex m) :
    HasCoreChart p τ ((fun q ↦ (q.1, ExtSimplex.map f q.2)) ⁻¹' Z) t C ↔
      HasCoreChart p σ Z (ExtSimplex.map f t) C := by
  simp only [HasCoreChart, memberOverPoint, hτ]
  exact Iff.rfl

/-- **Around a core which meets the family compactly near each parameter, an open condition holds
on an open set** of parameters and values. -/
theorem isOpen_setOf_hasCoreChart {V : Type*} [TopologicalSpace V]
    {C : ExtSimplex l → V → ((Fin (n + 1) → ℝ) → ℝ) → Prop}
    (hZ : ∀ s, ∃ O ∈ 𝓝 s, IsCompact (σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O)))
    (hC : ∀ F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ F →
      (∀ w, IsAxisFunction (fun u ↦ F (u, w)) p) →
        IsOpen {q : ExtSimplex l × V | C q.1 q.2 fun u ↦ F (u, q.1.1)}) :
    IsOpen {q : ExtSimplex l × V | HasCoreChart p σ Z q.1 (C q.1 q.2)} := by
  refine isOpen_iff_mem_nhds.2 fun ⟨s₀, v₀⟩ ⟨W₀, dom, φ, F₀, sh, hW₀, hc, hZW, hC₀⟩ ↦ ?_
  obtain ⟨O₁, hO₁, hcomp⟩ := hZ s₀
  let T := σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O₁)
  have hcore : ∀ y ∈ (fun z : Total 0 (k + (n + 1)) l ↦ z.2.1) '' (T ∩ {z | z.2.2 = s₀}),
      ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.M ∧ (y, s₀) ∈ Z := by
    rintro _ ⟨⟨e, y, s⟩, ⟨⟨hy, hyZ, -⟩, rfl : s = s₀⟩, rfl⟩
    obtain rfl : e = 0 := Subsingleton.elim _ _
    exact ⟨hy, hyZ⟩
  obtain ⟨V', dom', φ', F, sh', hV, hCV, -, hc', -, hF, -, -⟩ := exists_isBirthChart_near σ hW₀ hc
    ((hcomp.inter_right (isClosed_eq continuous_snd.snd continuous_const)).image continuous_snd.fst)
    (fun y hy ↦ hZW y (hcore y hy).1 (hcore y hy).2) fun y hy ↦ (hcore y hy).1
  obtain ⟨O, hO, hs₀, hcov⟩ := exists_isOpen_covering σ hO₁ hcomp hV fun y hy hyZ ↦
    hCV y ⟨_, ⟨⟨hy, hyZ, trivial, mem_of_mem_nhds hO₁⟩, rfl⟩, rfl⟩
  have hmem : (s₀, v₀) ∈ {q : ExtSimplex l × V | C q.1 q.2 fun u ↦ F (u, q.1.1)} := by
    show C s₀ v₀ fun u ↦ F (u, s₀.1)
    rwa [funext hF]
  filter_upwards [(hC F hc'.contDiff_height hc'.isAxisFunction).mem_nhds hmem,
    ((hO.preimage continuous_subtype_val).preimage continuous_fst).mem_nhds hs₀] with q hq hqO
  exact ⟨{y | (y, q.1.1) ∈ V'}, _, _, _, _, hV.preimage (Continuous.prodMk_left q.1.1),
    hc'.member q.1, fun y hy hyZ ↦ hcov _ hy hqO hyZ, hq⟩

/-- A height is steep on the rows over a part of the axis. -/
def IsRowSteep (p : Fin (n + 1)) (lo hi W δ Λ : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  IsSteepRows p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1) (fun _ ↦ lo) (fun _ ↦ hi) (fun _ ↦ W)
    (fun _ ↦ δ) () Λ

/-- A height is steep on the sides over a part of the axis. -/
def IsSideSteep (p : Fin (n + 1)) (lo hi W δ ρ Λ : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  IsSteepSides p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1) (fun _ ↦ lo) (fun _ ↦ hi)
    (fun _ ↦ W) (fun _ ↦ δ) () ρ Λ

/-- A smooth function is smooth along the fibres over a point. -/
theorem isSmoothAlongFibres_const_slice {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsSmoothAlongFibres (fun q : (Fin (n + 1) → ℝ) × Unit ↦ f q.1) univ :=
  IsSmoothAlongFibres.of_contDiff_param (g := fun z : (Fin (n + 1) → ℝ) × ℝ ↦ f z.1)
    (hf.comp contDiff_fst) (φ := fun _ ↦ (0 : ℝ)) continuous_const univ

section Open

variable {P : Type} [TopologicalSpace P] {F : (Fin (n + 1) → ℝ) × P → ℝ}
  (hF : IsSmoothAlongFibres F univ) {lo hi W δ : P → ℝ}
  (hlo : Continuous lo) (hhi : Continuous hi) (hW : Continuous W) (hδ : Continuous δ)
  (hslice : ∀ s, ContDiff ℝ ∞ fun u ↦ F (u, s))
include hF hslice

omit hlo hhi hW hδ in
/-- The rescaled height only reads the member. -/
theorem axisZoom_slice (u : Fin (n + 1) → ℝ) (s : P) (t : ℝ) :
    axisZoom p (fun q : (Fin (n + 1) → ℝ) × Unit ↦ F (q.1, s)) (u, (), t) =
      axisZoom p F (u, s, t) := by
  rw [axisZoom_eq_integral p (isSmoothAlongFibres_const_slice (hslice s)),
    axisZoom_eq_integral p hF]
  rfl

include hlo hhi hW hδ

/-- Steepness of the rows is open in families. -/
theorem isOpen_setOf_isRowSteep :
    IsOpen {q : P × ℝ | IsRowSteep p (lo q.1) (hi q.1) (W q.1) (δ q.1) q.2 fun u ↦ F (u, q.1)} := by
  convert isOpen_setOf_isSteepRows (p := p) hF hlo hhi hW hδ using 1
  ext q
  simp only [IsRowSteep, IsSteepRows, mem_ofPred_eq, axisZoom_slice hF hslice]

/-- Steepness of the sides is open in families. -/
theorem isOpen_setOf_isSideSteep :
    IsOpen {q : P × ℝ × ℝ |
      IsSideSteep p (lo q.1) (hi q.1) (W q.1) (δ q.1) q.2.1 q.2.2 fun u ↦ F (u, q.1)} := by
  convert isOpen_setOf_isSteepSides (p := p) hF hlo hhi hW hδ using 1
  ext q
  simp only [IsSideSteep, IsSteepSides, mem_ofPred_eq, axisZoom_slice hF hslice]

end Open

end TangleGeneral.Higher
