import Canon.TangleGeneral.Higher.Proofs.Birth.AlongChart

/-!
# Contracted points in charts of families and of whole members

The point contracted along the axis depends on one slice of a chart alone.  So where a chart of a
family holds the points of the axis to contract, the contracted points of the charts of a whole
member are those of the chart of the family, which is the local form of the family of contracted
members.

## Main results

* `TangleGeneral.Higher.IsBirthChart.alongPoint_congr`: one slice decides.
* `TangleGeneral.Higher.IsBirthChart.exists_chart_of_holdsAxis`: a family chart over the axis.
* `TangleGeneral.Higher.IsBirthChart.exists_alongPoint_member`,
  `exists_alongPoint_of_member`: charts of families against charts of whole members.
-/

open Set Filter HigherBord
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsBirthChart

variable {k n l : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ}

/-- **The contracted points depend on one slice alone.** -/
theorem alongPoint_congr {m : ℕ}
    {ψ : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} {w : Fin (l + 1) → ℝ} {w' : Fin (m + 1) → ℝ}
    {c t : ℝ} {x : Fin (n + 1) → ℝ}
    (hev : (fun y ↦ φ (y, w)) =ᶠ[𝓝 (Pi.single p (c + t • (x p - c)))] fun y ↦ ψ (y, w'))
    (hc : (fun y ↦ φ (y, w)) =ᶠ[𝓝 (Pi.single p c)] fun y ↦ ψ (y, w'))
    (hF : ∀ u, F (u, w) = G (u, w')) :
    alongPoint p φ F c t (x, w) = alongPoint p ψ G c t (x, w') := by
  have e : fderiv ℝ (fun y ↦ horizontal k n (φ (y, w))) (Pi.single p (c + t • (x p - c))) =
      fderiv ℝ (fun y ↦ horizontal k n (ψ (y, w'))) (Pi.single p (c + t • (x p - c))) :=
    (hev.fun_comp (horizontal k n)).fderiv_eq
  have ha : axisChord (axisCurve p φ w) c t (x p) = axisChord (axisCurve p ψ w') c t (x p) :=
    axisChord_congr
      (((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).tendsto c).eventually
        (hc.fun_comp (horizontal k n)))
      (congrArg (horizontal k n) hev.eq_of_nhds)
  simp only [alongPoint, ha, hF, axisForm, e]

variable {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
include g

/-- **Over a compact part of a chart of the whole member with the points of the axis to contract
is a chart of an open part of the family**, with the same slice. -/
theorem exists_chart_of_holdsAxis {A : Set (Fin (n + 1) → ℝ)} (hA : IsCompact A)
    (hD : ∀ e ∈ A, (e, pointParam) ∈ D) {c t X : ℝ} (hax : HoldsAxis p D pointParam c t X) :
    ∃ (V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ)))
      (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
      (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
      (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
      (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
      IsOpen V ∧ IsBirthChart p (σ.M ∩ {y | (y.2.1, y.2.2.1) ∈ V}) dom φ F sh ∧
      (∀ u, F (u, s.1) = G (u, pointParam)) ∧
      (∀ e ∈ A, (e, s.1) ∈ dom) ∧ HoldsAxis p dom s.1 c t X ∧
      ∀ e, (e, s.1) ∈ dom → (e, pointParam) ∈ D ∧ φ (e, s.1) = ψ (e, pointParam) := by
  let seg : ℝ → Fin (n + 1) → ℝ := fun a ↦ Pi.single p (c + a • (c + t • (X - c) - c))
  let B := A ∪ insert (Pi.single p X) (seg '' Icc 0 1)
  have hBc : IsCompact B := hA.union ((isCompact_Icc.image
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp (by fun_prop))).insert _)
  have hBD : ∀ e ∈ B, (e, pointParam) ∈ D := by
    rintro _ (he | rfl | ⟨a, ha, rfl⟩)
    exacts [hD _ he, hax.1, hax.2 a ha]
  let C : Set (Fin (k + (n + 1)) → ℝ) := (fun e ↦ ψ (e, pointParam)) '' B
  have hCc : IsCompact C := hBc.image_of_continuousOn (g.contDiffOn.continuousOn.comp
    (continuous_id.prodMk (continuous_const (y := pointParam))).continuousOn hBD)
  have hC : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := by
    rintro _ ⟨e, he, rfl⟩
    exact (g.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨_, hBD e he, rfl⟩
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, hV, hCV, -, h₁, -, hF₁, -, hφ₁⟩ :=
    exists_isBirthChart_near σ isOpen_univ (W₀ := univ) (by simpa using g) hCc (subset_univ _) hC
  have hdom : ∀ e ∈ B, (e, s.1) ∈ dom₁ := fun e he ↦ (h₁.mem_dom_of_slice g hφ₁ (hBD e he)
    ⟨hC _ (mem_image_of_mem _ he), hCV _ (mem_image_of_mem _ he)⟩).1
  exact ⟨V, dom₁, φ₁, F₁, sh₁, hV, h₁, hF₁, fun e he ↦ hdom e (Or.inl he),
    ⟨hdom _ (Or.inr (mem_insert _ _)),
      fun a ha ↦ hdom _ (Or.inr (mem_insert_of_mem _ (mem_image_of_mem seg ha)))⟩,
    fun e he ↦ hφ₁ _ he rfl⟩

variable (h : IsBirthChart p M dom φ F sh) (hn : 1 ≤ n) (hM : M ⊆ σ.M) {x : Fin (n + 1) → ℝ}
  {c t : ℝ}
include h hn hM

/-- The points of the axis are those of every chart of the whole member. -/
theorem axis_eq_member {X : ℝ} (hx : (Pi.single p X, s.1) ∈ dom) :
    (Pi.single p X, pointParam) ∈ D ∧
      ψ (Pi.single p X, pointParam) = φ (Pi.single p X, s.1) := by
  let C : Set (Fin (k + (n + 1)) → ℝ) := {φ (Pi.single p X, s.1)}
  have hC : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s) ∈ σ.M := by
    rintro _ rfl
    exact hM ((h.mem_iff _ s).2 ⟨_, hx, rfl⟩)
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, hV, hCV, -, h₁, -, -, -, hφ₁⟩ :=
    exists_isBirthChart_near σ isOpen_univ
      (W₀ := univ) (by simpa using g) ((finite_singleton _).isCompact : IsCompact C)
      (subset_univ _) hC
  obtain ⟨hy, he, -⟩ := h.axisRestriction_eq hn h₁ hM inter_subset_left hx
    ⟨hC _ rfl, hCV _ rfl⟩
  obtain ⟨ha, hae⟩ := hφ₁ _ hy rfl
  exact ⟨ha, hae.symm.trans he⟩

/-- A contracted point of a family chart is one of a chart of the whole member. -/
theorem exists_alongPoint_member (hax : HoldsAxis p dom s.1 c t (x p)) :
    ∃ y, y p = x p ∧ HoldsAxis p D pointParam c t (x p) ∧
      alongPoint p ψ G c t (y, pointParam) = alongPoint p φ F c t (x, s.1) := by
  have hd := fun {X : ℝ} (hX : (Pi.single p X, s.1) ∈ dom) ↦ g.axis_eq_member h hn hM hX
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, hV, h₁, hF₁, -, hax₁, hφ₁⟩ :=
    g.exists_chart_of_holdsAxis isCompact_empty (by simp) (X := x p)
      ⟨(hd hax.1).1, fun a ha ↦ (hd (hax.2 a ha)).1⟩
  have hmem : ∀ X, (Pi.single p X, s.1) ∈ dom₁ → (Pi.single p X, s.1) ∈ dom →
      ((0 : Fin 0 → ℝ), φ (Pi.single p X, s.1), s) ∈ σ.M ∩ {y | (y.2.1, y.2.2.1) ∈ V} :=
    fun X hX hX' ↦ by
      rw [← (hd hX').2, ← (hφ₁ _ hX).2]
      exact (h₁.mem_iff _ s).2 ⟨_, hX, rfl⟩
  obtain ⟨y, hyp, hy, he⟩ := h.exists_alongPoint_eq hn hM h₁ inter_subset_left hax
    (hmem _ hax₁.1 hax.1) (fun a ha ↦ hmem _ (hax₁.2 a ha) (hax.2 a ha))
    (((h₁.isOpen.inter h.isOpen).preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ)
      p).prodMk (continuous_const (y := s.1)))).eventually_mem ⟨hax₁.centre, hax.centre⟩
        |>.mono fun Y hY ↦ hmem Y hY.1 hY.2)
  refine ⟨y, hyp, ⟨(hφ₁ _ hax₁.1).1, fun a ha ↦ (hφ₁ _ (hax₁.2 a ha)).1⟩, ?_⟩
  rw [← he]
  refine (alongPoint_congr ?_ ((h₁.eventually_mem hax₁.centre).mono fun z hz ↦ (hφ₁ _ hz).2)
    hF₁).symm
  rw [hyp]
  exact (h₁.eventually_mem hax₁.shrunk).mono fun z hz ↦ (hφ₁ _ hz).2

/-- A contracted point of a chart of the whole member is one of a family chart with the points of
the axis. -/
theorem exists_alongPoint_of_member (hax : HoldsAxis p D pointParam c t (x p))
    (hdom : HoldsAxis p dom s.1 c t (x p)) :
    ∃ y, y p = x p ∧
      alongPoint p φ F c t (y, s.1) = alongPoint p ψ G c t (x, pointParam) := by
  have hd := fun {X : ℝ} (hX : (Pi.single p X, s.1) ∈ dom) ↦ g.axis_eq_member h hn hM hX
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, hV, h₁, hF₁, -, hax₁, hφ₁⟩ :=
    g.exists_chart_of_holdsAxis isCompact_empty (by simp) hax
  have hmem : ∀ X, (Pi.single p X, s.1) ∈ dom₁ → (Pi.single p X, s.1) ∈ dom →
      ((0 : Fin 0 → ℝ), φ₁ (Pi.single p X, s.1), s) ∈ M := fun X hX hX' ↦ by
    rw [(hφ₁ _ hX).2, (hd hX').2]
    exact (h.mem_iff _ s).2 ⟨_, hX', rfl⟩
  obtain ⟨y, hyp, -, he⟩ := h₁.exists_alongPoint_eq hn inter_subset_left h hM (x := x) hax₁
    (hmem _ hax₁.1 hdom.1) (fun a ha ↦ hmem _ (hax₁.2 a ha) (hdom.2 a ha))
    (((h₁.isOpen.inter h.isOpen).preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ)
      p).prodMk (continuous_const (y := s.1)))).eventually_mem ⟨hax₁.centre, hdom.centre⟩
        |>.mono fun Y hY ↦ hmem Y hY.1 hY.2)
  exact ⟨y, hyp, he.trans (alongPoint_congr
    ((h₁.eventually_mem hax₁.shrunk).mono fun z hz ↦ (hφ₁ _ hz).2)
    ((h₁.eventually_mem hax₁.centre).mono fun z hz ↦ (hφ₁ _ hz).2) hF₁)⟩

end TangleGeneral.Higher.IsBirthChart
