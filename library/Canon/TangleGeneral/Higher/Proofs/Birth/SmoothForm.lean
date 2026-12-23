import Canon.TangleGeneral.Higher.Proofs.Birth.AxisWindow
import Canon.TangleGeneral.Higher.Proofs.Birth.Chart
import Canon.TangleGeneral.Higher.Proofs.Charts.MemberParametrisation

/-!
# The smooth side of the birth form

An aligned birth chart of the member of a smooth family at one parameter gives, around a compact
set of its points, one of the members at all parameters nearby, smooth in coordinates and
parameters together, which is the given one at the parameter.  Conversely a chart of a family
gives charts of its open parts and of its members.  So the birth form of the members is, locally
in the parameters, an aligned birth chart of the family.

## Main definitions

* `TangleGeneral.Higher.memberOverPoint M s`: the member at a parameter as a family over the point.

## Main results

* `TangleGeneral.Higher.IsBirthChart.inter_open`, `IsBirthChart.member`: open parts, members.
* `TangleGeneral.Higher.IsBirthChart.mem_dom_of_slice`: the coordinates of the member.
* `TangleGeneral.Higher.IsBirthChart.exists_rowInverse`: a smooth inverse reading the rows.
* `TangleGeneral.Higher.exists_isBirthChart_near`: the chart at the parameters nearby.
* `TangleGeneral.Higher.exists_isOpen_covering`: the points over a neighbourhood of the parameter.
-/

open Set Filter Metric Function HigherBord
open CobordismGeneral (IsAxisFunction)
open scoped ContDiff Topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)}

/-- The member at a parameter, as a family over the point. -/
def memberOverPoint {d : ℕ} (M : Set (Total 0 d l)) (s : ExtSimplex l) : Set (Total 0 d 0) :=
  {y | ((0 : Fin 0 → ℝ), y.2.1, s) ∈ M}

namespace IsBirthChart

variable {M : Set (Total 0 (k + (n + 1)) l)} {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
include h

/-- Charts restrict to open parts. -/
theorem inter_open {V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ))} (hV : IsOpen V) :
    IsBirthChart p (M ∩ {y | (y.2.1, y.2.2.1) ∈ V}) (dom ∩ (fun q ↦ (φ q, q.2)) ⁻¹' V) φ F sh where
  isOpen := (h.contDiffOn.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage h.isOpen hV
  contDiffOn := h.contDiffOn.mono inter_subset_left
  injective_fderiv q hq := h.injective_fderiv q hq.1
  injOn := h.injOn.mono inter_subset_left
  mem_iff y s := by
    refine ⟨fun ⟨hy, hyV⟩ ↦ ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := (h.mem_iff y s).1 hy
      exact ⟨x, ⟨hx, hyV⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(h.mem_iff _ s).2 ⟨x, hx.1, rfl⟩, hx.2⟩
  contDiff_height := h.contDiff_height
  isAxisFunction := h.isAxisFunction
  contDiff_shift := h.contDiff_shift
  shift_axis := h.shift_axis
  last_eq q hq := h.last_eq q hq.1
  row_eq q hq := h.row_eq q hq.1

/-- A chart of a family is one of each member. -/
theorem member (s : ExtSimplex l) :
    IsBirthChart (l := 0) p (memberOverPoint M s) {q | (q.1, s.1) ∈ dom} (fun q ↦ φ (q.1, s.1))
      (fun q ↦ F (q.1, s.1)) (fun z ↦ sh (z.1, s.1)) where
  isOpen := h.isOpen.preimage (continuous_fst.prodMk continuous_const)
  contDiffOn := h.contDiffOn.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun _ hq ↦ hq
  injective_fderiv q hq := h.injective_fderiv (q.1, s.1) hq
  injOn q hq q' hq' he := by
    obtain ⟨hφ, hs⟩ := Prod.mk.inj he
    exact Prod.ext (Prod.mk.inj (h.injOn hq hq' (Prod.ext hφ rfl))).1 hs
  mem_iff y _ := h.mem_iff y s
  contDiff_height := h.contDiff_height.comp (contDiff_fst.prodMk contDiff_const)
  isAxisFunction _ := h.isAxisFunction s.1
  contDiff_shift := h.contDiff_shift.comp (contDiff_fst.prodMk contDiff_const)
  shift_axis _ := h.shift_axis _
  last_eq q hq := h.last_eq (q.1, s.1) hq
  row_eq q hq := h.row_eq (q.1, s.1) hq

/-- **Coordinates of the member are coordinates nearby**: a chart of a family which at a
parameter is a chart of the member has the coordinates of every point of the member in it. -/
theorem mem_dom_of_slice {M₀ : Set (Total 0 (k + (n + 1)) 0)}
    {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart p M₀ D ψ G sg) {s : ExtSimplex l}
    (hslice : ∀ q ∈ dom, q.2 = s.1 → (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ D ∧
      φ q = ψ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
    {e : Fin (n + 1) → ℝ} (he : (e, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ D)
    (hy : ((0 : Fin 0 → ℝ), ψ (e, (ExtSimplex.vertex 0 : ExtSimplex 0).1), s) ∈ M) :
    (e, s.1) ∈ dom ∧ φ (e, s.1) = ψ (e, (ExtSimplex.vertex 0 : ExtSimplex 0).1) := by
  obtain ⟨x, hx, hxe⟩ := (h.mem_iff _ s).1 hy
  obtain ⟨hx', hxe'⟩ := hslice _ hx rfl
  obtain rfl : x = e :=
    (Prod.mk.inj (g.injOn hx' he (Prod.ext (hxe'.symm.trans hxe) rfl))).1
  exact ⟨hx, hxe⟩

end IsBirthChart

variable {K : Fin (k + (n + 1)) → ℕ}

/-- **A smooth inverse reading the rows**: over a compact set of coordinates of a chart over a
point a map of all positions inverts the parametrisation and reads the rows moved back along the
axis. -/
theorem IsBirthChart.exists_rowInverse {M : Set (Total 0 (k + (n + 1)) 0)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh₀ : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart p M dom φ F₀ sh₀) {C₁ : Set (Fin (n + 1) → ℝ)} (hC₁ : IsCompact C₁)
    (hC₁D : C₁ ⊆ {e | (e, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom}) :
    ∃ g : (Fin (k + (n + 1)) → ℝ) → Fin (n + 1) → ℝ, ContDiff ℝ ∞ g ∧
      (∀ e ∈ C₁, g (φ (e, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) = e) ∧
      ∀ y (i : Fin (n + 1)) (hi : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
        y ⟨k + n + i - ((p : ℕ) + 1), by have : (i : ℕ) ≤ p := hi; omega⟩ =
          g y i + sh₀ (g y p, (ExtSimplex.vertex 0 : ExtSimplex 0).1) i := by
  classical
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  set D₀ : Set (Fin (n + 1) → ℝ) := {e | (e, o.1) ∈ dom}
  set φ₀ : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun e ↦ φ (e, o.1)
  have hD₀ : IsOpen D₀ := h.isOpen.preimage (Continuous.prodMk_left o.1)
  have hφ₀ : ContDiffOn ℝ ∞ φ₀ D₀ :=
    h.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ he ↦ he
  have hinj : InjOn φ₀ D₀ := fun e he e' he' hee ↦
    (Prod.mk.inj (h.injOn he he' (Prod.ext hee rfl))).1
  have himm : ∀ e ∈ D₀, Injective (fderiv ℝ φ₀ e) := fun e he ↦ h.injective_fderiv (e, o.1) he
  obtain ⟨r, hr, hrφ⟩ := exists_leftInverse_of_compact hD₀ hφ₀ hinj himm hC₁ hC₁D
  -- the rows moved back, completed by the left inverse
  let S : Fin (n + 1) → Prop := fun i ↦ i ≤ p ∧ (p : ℕ) + 1 ≤ n + i
  let ρ : (Fin (k + (n + 1)) → ℝ) → Fin (n + 1) → ℝ := fun y i ↦
    if hi : S i then y ⟨k + n + i - ((p : ℕ) + 1), by have : (i : ℕ) ≤ p := hi.1; omega⟩
    else r y i
  let g : (Fin (k + (n + 1)) → ℝ) → Fin (n + 1) → ℝ := fun y i ↦
    if S i then ρ y i - sh₀ (ρ y p, o.1) i else ρ y i
  have hρ : ContDiff ℝ ∞ ρ := contDiff_pi.2 fun i ↦ by
    by_cases hi : S i
    · simp only [ρ, dif_pos hi]
      exact contDiff_apply ℝ ℝ _
    · simp only [ρ, dif_neg hi]
      exact (contDiff_apply ℝ ℝ i).comp hr
  have hg : ContDiff ℝ ∞ g := contDiff_pi.2 fun i ↦ by
    by_cases hi : S i
    · simp only [g, if_pos hi]
      exact ((contDiff_apply ℝ ℝ i).comp hρ).sub ((contDiff_apply ℝ ℝ i).comp
        (h.contDiff_shift.comp (((contDiff_apply ℝ ℝ p).comp hρ).prodMk contDiff_const)))
    · simp only [g, if_neg hi]
      exact (contDiff_apply ℝ ℝ i).comp hρ
  have hρφ : ∀ e ∈ C₁, ∀ i, ρ (φ₀ e) i = if S i then e i + sh₀ (e p, o.1) i else e i :=
    fun e he i ↦ by
      by_cases hi : S i
      · simp only [ρ, dif_pos hi, if_pos hi]
        exact h.row_eq (e, o.1) (hC₁D he) i hi.1 hi.2
      · simp only [ρ, dif_neg hi, if_neg hi, hrφ e he]
  have hgφ : ∀ e ∈ C₁, g (φ₀ e) = e := fun e he ↦ funext fun i ↦ by
    have hp : ρ (φ₀ e) p = e p := by
      rw [hρφ e he p]
      split <;> simp [h.shift_axis]
    by_cases hi : S i
    · simp [g, if_pos hi, hp, hρφ e he i]
    · simp [g, if_neg hi, hρφ e he i]
  have hgp : ∀ y, g y p = ρ y p := fun y ↦ by
    by_cases hi : S p
    · simp [g, if_pos hi, h.shift_axis]
    · simp [g, if_neg hi]
  have hgrow : ∀ y (i : Fin (n + 1)) (hi : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
      y ⟨k + n + i - ((p : ℕ) + 1), by have : (i : ℕ) ≤ p := hi; omega⟩ =
        g y i + sh₀ (g y p, o.1) i := fun y i hi hi' ↦ by
    rw [hgp]
    simp [g, ρ, if_pos (show S i from ⟨hi, hi'⟩), dif_pos (show S i from ⟨hi, hi'⟩)]
  exact ⟨g, hg, hgφ, hgrow⟩

/-- **An aligned birth chart at the parameters nearby**: around a compact set of points of the
member at `s₀` in a chart of it, the members have a chart, equal to the given one at `s₀`, with
coordinates continuous on all positions and parameters. -/
theorem exists_isBirthChart_near (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    {s₀ : ExtSimplex l} {W₀ : Set (Fin (k + (n + 1)) → ℝ)} (hW₀ : IsOpen W₀)
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh₀ : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart p (memberOverPoint σ.M s₀ ∩ {y | y.2.1 ∈ W₀}) dom φ F₀ sh₀)
    {C : Set (Fin (k + (n + 1)) → ℝ)} (hC : IsCompact C) (hCW : C ⊆ W₀)
    (hCM : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.M) :
    ∃ (V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ)))
      (dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
      (φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
      (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
      (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
      IsOpen V ∧ (∀ y ∈ C, (y, s₀.1) ∈ V) ∧ (∀ z ∈ V, z.1 ∈ W₀) ∧
      IsBirthChart p (σ.M ∩ {y | (y.2.1, y.2.2.1) ∈ V}) dom' φ' F sh ∧
      (∃ θ : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ,
        Continuous θ ∧ ∀ q ∈ dom', θ (φ' q, q.2) = q.1) ∧
      (∀ u, F (u, s₀.1) = F₀ (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) ∧
      (∀ X, sh (X, s₀.1) = sh₀ (X, (ExtSimplex.vertex 0 : ExtSimplex 0).1)) ∧
      ∀ q ∈ dom', q.2 = s₀.1 → (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom ∧
        φ' q = φ (q.1, (ExtSimplex.vertex 0 : ExtSimplex 0).1) := by
  classical
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  set D₀ : Set (Fin (n + 1) → ℝ) := {e | (e, o.1) ∈ dom}
  set φ₀ : (Fin (n + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun e ↦ φ (e, o.1)
  have hD₀ : IsOpen D₀ := h.isOpen.preimage (Continuous.prodMk_left o.1)
  have hφ₀ : ContDiffOn ℝ ∞ φ₀ D₀ :=
    h.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ he ↦ he
  have hmem : ∀ e ∈ D₀, ((0 : Fin 0 → ℝ), φ₀ e, s₀) ∈ σ.M ∧ φ₀ e ∈ W₀ := fun e he ↦
    (h.mem_iff (φ₀ e) o).2 ⟨e, he, rfl⟩
  have himm : ∀ e ∈ D₀, Injective (fderiv ℝ φ₀ e) := fun e he ↦ h.injective_fderiv (e, o.1) he
  obtain ⟨C₀, hC₀, hC₀D, hCC₀⟩ := exists_compact_preimage_member σ hD₀ hφ₀
    (fun e he ↦ (hmem e he).1) himm hC hCM fun y hy ↦ (h.mem_iff y o).1 ⟨hCM y hy, hCW hy⟩
  obtain ⟨C₁, hC₁, hC₀C₁, hC₁D⟩ := exists_compact_between hC₀ hD₀ hC₀D
  obtain ⟨g, hg, hgφ, hgrow⟩ : ∃ g : (Fin (k + (n + 1)) → ℝ) → Fin (n + 1) → ℝ,
      ContDiff ℝ ∞ g ∧ (∀ e ∈ C₁, g (φ₀ e) = e) ∧
      ∀ y (i : Fin (n + 1)) (hi : i ≤ p) (_ : (p : ℕ) + 1 ≤ n + i),
        y ⟨k + n + i - ((p : ℕ) + 1), by have : (i : ℕ) ≤ p := hi; omega⟩ =
          g y i + sh₀ (g y p, o.1) i :=
    h.exists_rowInverse hC₁ hC₁D
  -- the coordinates of the members nearby, and the axis functions
  obtain ⟨B, V, ψ, hB, hV, hVW, hψ, hCB, hgψ, hψM, hψx⟩ := exists_memberCoordinates σ
    isOpen_interior (hφ₀.mono (interior_subset.trans hC₁D))
    (fun e he ↦ (hmem e (hC₁D (interior_subset he))).1) hW₀ hg.contDiffOn
    (fun e he ↦ ⟨(hmem e (hC₁D (interior_subset he))).2, hgφ e (interior_subset he)⟩)
    hC₀ hC₀C₁
  obtain ⟨F, c, B', hF, hc, hcp, hcx, hFx, hfold, hB', hCB', hBG⟩ :=
    exists_axisWindow (p := p) (f₀ := fun u ↦ F₀ (u, o.1))
      (h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)) (h.isAxisFunction o.1) hB
      (G := fun q ↦ ψ q (Fin.last (k + n))) ((contDiff_apply ℝ ℝ _).comp_contDiffOn hψ)
      (s₀ := s₀.1) (fun u hu ↦ by
        obtain ⟨hu₁, hu₂⟩ := hψx (u, s₀.1) hu rfl
        show ψ (u, s₀.1) (Fin.last (k + n)) = _
        rw [hu₂]
        exact h.last_eq (u, o.1) (hC₁D (interior_subset hu₁))) hC₀ fun e he ↦ (hCB e he).1
  let η : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ := fun q ↦
    q.1 + c (q.1 p, q.2)
  let θ : (Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ := fun z ↦
    g z.1 - c (g z.1 p, z.2)
  have hη : ContDiff ℝ ∞ η := contDiff_fst.add
    (hc.comp (((contDiff_apply ℝ ℝ p).comp contDiff_fst).prodMk contDiff_snd))
  have hθ : ContDiff ℝ ∞ θ := (hg.comp contDiff_fst).sub
    (hc.comp (((contDiff_apply ℝ ℝ p).comp (hg.comp contDiff_fst)).prodMk contDiff_snd))
  have hθψ : ∀ q ∈ B', θ (ψ (η q, q.2), q.2) = q.1 := fun q hq ↦ by
    show g (ψ (η q, q.2)) - c (g (ψ (η q, q.2)) p, q.2) = q.1
    rw [(hgψ _ (hBG q hq).1).2]
    simp [hcp]
  have hηθ : ∀ z, (η (θ z, z.2), z.2) = (g z.1, z.2) := fun z ↦ by simp [η, θ, hcp]
  set V' := V ∩ (fun z ↦ (θ z, z.2)) ⁻¹' B'
  have hV' : IsOpen V' := hV.inter (hB'.preimage (hθ.continuous.prodMk continuous_snd))
  have hφ' : ContDiffOn ℝ ∞ (fun q ↦ ψ (η q, q.2)) B' :=
    hψ.comp (hη.prodMk contDiff_snd).contDiffOn fun q hq ↦ (hBG q hq).1
  refine ⟨V', B', fun q ↦ ψ (η q, q.2), F, fun z ↦ c z + sh₀ (z.1, o.1), hV', fun y hy ↦ ?_,
    fun z hz ↦ hVW z hz.1, ⟨hB', hφ', fun q hq ↦ ?_, fun q hq q' hq' he ↦ ?_, fun y s ↦ ⟨?_, ?_⟩,
      hF, hfold, hc.add (h.contDiff_shift.comp (contDiff_fst.prodMk contDiff_const)),
      fun z ↦ by simp [hcp, h.shift_axis], fun q hq ↦ (hBG q hq).2.symm, fun q hq i hi hi' ↦ ?_⟩,
    ⟨θ, hθ.continuous, hθψ⟩, hFx, fun X ↦ by simp [hcx], fun q hq hqs ↦ ?_⟩
  · obtain ⟨e, he, rfl⟩ := hCC₀ hy
    refine ⟨(hCB e he).2, ?_⟩
    show (θ (φ₀ e, s₀.1), s₀.1) ∈ B'
    rw [show θ (φ₀ e, s₀.1) = e by simp [θ, hgφ e (interior_subset (hC₀C₁ he)), hcx]]
    exact hCB' e he
  · have hd := HasFDerivAt.comp (g := fun y ↦ θ (y, q.2)) q.1
      ((hθ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _).hasFDerivAt
      (DifferentiableAt.comp (g := fun q ↦ ψ (η q, q.2)) q.1
        ((hφ'.contDiffAt (hB'.mem_nhds hq)).differentiableAt (by simp))
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2).differentiableAt).hasFDerivAt
    have hev : (fun u ↦ θ (ψ (η (u, q.2), q.2), q.2)) =ᶠ[𝓝 q.1] id :=
      eventually_of_mem ((hB'.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
        fun u hu ↦ hθψ (u, q.2) hu
    have hid := hd.unique ((hasFDerivAt_id q.1).congr_of_eventuallyEq hev)
    intro u v huv
    exact (DFunLike.congr_fun hid u).symm.trans
      ((congrArg _ huv).trans (DFunLike.congr_fun hid v))
  · obtain ⟨hψe, hs⟩ := Prod.mk.inj he
    refine Prod.ext ?_ hs
    rw [← hθψ q hq, ← hθψ q' hq']
    exact congrArg θ (Prod.ext hψe hs)
  · rintro ⟨hy, hyV, hyB⟩
    obtain ⟨e, he, rfl⟩ := (hψM y s).1 ⟨hy, hyV⟩
    refine ⟨θ (ψ (e, s.1), s.1), hyB, ?_⟩
    show ψ (η (θ (ψ (e, s.1), s.1), s.1), s.1) = _
    rw [show (η (θ (ψ (e, s.1), s.1), s.1), s.1) = (g (ψ (e, s.1)), s.1) from
      hηθ (ψ (e, s.1), s.1), (hgψ _ he).2]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hy, hyV⟩ := (hψM _ s).2 ⟨η (x, s.1), (hBG _ hx).1, rfl⟩
    refine ⟨hy, hyV, ?_⟩
    show (θ (ψ (η (x, s.1), s.1), s.1), s.1) ∈ B'
    rwa [hθψ _ hx]
  · show ψ (η q, q.2) _ = _
    rw [hgrow (ψ (η q, q.2)) i hi hi', (hgψ _ (hBG q hq).1).2]
    simp [hcp, add_assoc]
  · have hηq : η q = q.1 := by simp [η, hqs, hcx]
    obtain ⟨h₁, h₂⟩ := hψx (η q, q.2) (hBG q hq).1 hqs
    rw [hηq] at h₁
    refine ⟨hC₁D (interior_subset h₁), h₂.trans ?_⟩
    show φ₀ (η q) = _
    rw [hηq]

/-- **Covering over nearby parameters**: an open set of positions and parameters holding the
points of the member in a closed set of positions and parameters, compact in the positions near
the parameter, holds those of the members nearby. -/
theorem exists_isOpen_covering (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    {s₀ : ExtSimplex l} {Z : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)}
    {O₁ : Set (ExtSimplex l)} (hO₁ : O₁ ∈ 𝓝 s₀)
    (hZ : IsCompact (σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O₁)))
    {V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ))} (hV : IsOpen V)
    (hZV : ∀ y, ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.M → (y, s₀) ∈ Z → (y, s₀.1) ∈ V) :
    ∃ O : Set (Fin (l + 1) → ℝ), IsOpen O ∧ s₀.1 ∈ O ∧
      ∀ y ∈ σ.M, y.2.2.1 ∈ O → y.2 ∈ Z → (y.2.1, y.2.2.1) ∈ V := by
  set T := σ.M ∩ Prod.snd ⁻¹' (Z ∩ univ ×ˢ O₁)
  -- the points outside the open set keep away from the parameter
  let T' := T \ {y | (y.2.1, y.2.2.1) ∈ V}
  have hT' : IsCompact ((fun y ↦ y.2.2.1) '' T') :=
    (hZ.diff (hV.preimage (continuous_snd.fst.prodMk
      (continuous_subtype_val.comp continuous_snd.snd)))).image
        (continuous_subtype_val.comp continuous_snd.snd)
  have hs₀ : s₀.1 ∉ (fun y : Total 0 (k + (n + 1)) l ↦ y.2.2.1) '' T' := by
    rintro ⟨⟨e, y, s⟩, ⟨⟨hy, hyZ, -⟩, hyV⟩, hs⟩
    obtain rfl : s = s₀ := Subtype.ext hs
    obtain rfl : e = 0 := Subsingleton.elim _ _
    exact hyV (hZV y hy hyZ)
  rw [nhds_subtype_eq_comap] at hO₁
  obtain ⟨O₂, hO₂, hO₂₁⟩ := hO₁
  obtain ⟨O, hOsub, hO, hs₀O⟩ :=
    _root_.mem_nhds_iff.1 (inter_mem hO₂ (hT'.isClosed.isOpen_compl.mem_nhds hs₀))
  refine ⟨O, hO, hs₀O, fun y hy hyO hyZ ↦ ?_⟩
  by_contra hyV
  exact (hOsub hyO).2 ⟨y, ⟨⟨hy, hyZ, trivial, hO₂₁ (hOsub hyO).1⟩, hyV⟩, rfl⟩

end TangleGeneral.Higher
