import Canon.Lemmas.Tangle.Higher.LinearSlice
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongSource

/-!
# Charts of members contracted along their axis

A member contracted along its axis has, from each chart of the member, the contracted chart cut
to the new boxes.  At a point of its axis it lies on the chord of the axis with the value of the
profile, has the horizontal velocities of the member at the shrunk point, and the source is that
point of the member.

## Main results

* `TangleGeneral.Higher.IsBirthChart.alongMember`: **the chart of a contracted member.**
* `TangleGeneral.Higher.IsBirthChart.alongPoint_single`: its points of the axis.
* `TangleGeneral.Higher.IsBirthChart.horizontal_fderiv_alongPoint_single`: the velocities there.
* `TangleGeneral.Higher.IsBirthChart.alongSource_single`: the source of a point of the axis.
-/

open Set Filter HigherBord HigherTangle
open Canon.Bordism (fibreDeriv)
open CobordismGeneral.Generation
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The chord moves as the path at the shrunk parameter.** -/
theorem hasDerivAt_axisChord {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ → E}
    {c t X : ℝ} (h : DifferentiableAt ℝ a (c + t • (X - c))) :
    HasDerivAt (axisChord a c t) (deriv a (c + t • (X - c))) X := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [show axisChord a c 0 = fun Y ↦ a c + (Y - c) • deriv a c from funext fun Y ↦ if_pos rfl]
    simpa using (((hasDerivAt_id X).sub_const c).smul_const (deriv a c)).const_add (a c)
  · rw [show axisChord a c t = fun Y ↦ a c + t⁻¹ • (a (c + t • (Y - c)) - a c) from
      funext fun Y ↦ if_neg ht]
    have hl : HasDerivAt (fun Y ↦ c + t • (Y - c)) t X := by
      simpa using ((((hasDerivAt_id X).sub_const c).const_mul t).const_add c)
    simpa [smul_smul, inv_mul_cancel₀ ht] using
      (((h.hasDerivAt.scomp X hl).sub_const (a c)).const_smul t⁻¹).const_add (a c)

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

namespace IsBirthChart

variable {D : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))} {M : Set (Total 0 (k + (n + 1)) l)}
  {ψ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sg : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (g : IsBirthChart p M D ψ G sg)
  {c t X : ℝ} {w : Fin (l + 1) → ℝ}

omit g in
/-- **A contracted point of the axis** is on the chord, at the value of the profile. -/
theorem alongPoint_single :
    alongPoint p ψ G c t (Pi.single p X, w) =
      Fin.snoc (axisChord (axisCurve p ψ w) c t X) (G (Pi.single p X, w)) := by
  simp [alongPoint, axisForm, axisCross_single]

variable (hX : HoldsAxis p D w c t X) (hn : 1 ≤ n)
include g hX

/-- **The horizontal velocities of a contracted point of the axis** are those of the member at
the shrunk point. -/
theorem horizontal_fderiv_alongPoint_single (v : Fin (n + 1) → ℝ) :
    horizontal k n (fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) v) =
      horizontal k n (fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c))) v) := by
  have hx : ((Pi.single p X : Fin (n + 1) → ℝ), w) ∈ alongDom p D (fun _ ↦ c) (fun _ ↦ t) := by
    simpa [alongDom] using hX
  have hd₀ : ContDiffAt ℝ ∞ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) :=
    ContDiffAt.comp (g := fun q ↦ alongPoint p ψ G c t q) (f := fun y ↦ (y, w)) _
      ((g.contDiffOn_alongPoint (ζ := fun _ ↦ c) (T := fun _ ↦ t) contDiff_const
        contDiff_const).contDiffAt
          ((g.isOpen_alongDom contDiff_const contDiff_const).mem_nhds hx))
      (contDiffAt_id.prodMk contDiffAt_const)
  have hd := hd₀.differentiableAt (by simp)
  have hd' := (g.contDiffAt_slice hX.shrunk).differentiableAt (by simp)
  have hcross : ∀ u : Fin (n + 1) → ℝ, u p = 0 →
      horizontal k n (fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) u) =
        horizontal k n (fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c))) u) :=
    fun u hu ↦ by
      rw [horizontal_fderiv_of_eventuallyEq_alongPoint hd (EventuallyEq.refl _ _) hu,
        Pi.single_eq_same]
      exact DFunLike.congr_fun ((horizontal k n).hasFDerivAt.comp _ hd'.hasFDerivAt).fderiv u
  have hl : ∀ Y : ℝ, HasDerivAt (fun Z : ℝ ↦ (Pi.single p Z : Fin (n + 1) → ℝ))
      (Pi.single p 1) Y := fun Y ↦ by
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt
      (x := Y) |>.hasDerivAt
  have hline : horizontal k n
      (fderiv ℝ (fun y ↦ alongPoint p ψ G c t (y, w)) (Pi.single p X) (Pi.single p 1)) =
        horizontal k n (fderiv ℝ (fun y ↦ ψ (y, w)) (Pi.single p (c + t • (X - c)))
          (Pi.single p 1)) := by
    refine ((horizontal k n).hasFDerivAt.comp_hasDerivAt X
      (hd.hasFDerivAt.comp_hasDerivAt X (hl X))).unique ?_
    rw [← ((horizontal k n).hasFDerivAt.comp_hasDerivAt (c + t • (X - c))
      (hd'.hasFDerivAt.comp_hasDerivAt _ (hl _))).deriv]
    refine (hasDerivAt_axisChord (a := axisCurve p ψ w)
      (g.differentiableAt_axisCurve hX.shrunk)).congr_of_eventuallyEq (.of_forall fun Y ↦ ?_)
    funext i
    simp [alongPoint_single, horizontal]
  rw [← single_add_axisCross p v,
    show (Pi.single p (v p) : Fin (n + 1) → ℝ) = v p • Pi.single p 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]]
  simp only [map_add, map_smul, hcross _ (axisCross_self p v), hline]

end IsBirthChart

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {ζ T C : (Fin (l + 1) → ℝ) → ℝ} {s : ExtSimplex l}
  {D D' : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ ψ' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G G' : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ}
  {sg sg' : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) (hn : 1 ≤ n)
include g hn

/-- **A contracted point of one chart of a member is one of every other.** -/
theorem IsBirthChart.exists_alongPoint_chart
    (g' : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D' ψ' G' sg') {c t : ℝ}
    {x : Fin (n + 1) → ℝ} (hx : HoldsAxis p D' pointParam c t (x p)) :
    ∃ y, y p = x p ∧ HoldsAxis p D pointParam c t (x p) ∧
      alongPoint p ψ G c t (y, pointParam) = alongPoint p ψ' G' c t (x, pointParam) := by
  obtain ⟨V, dom₁, φ₁, F₁, sh₁, -, h₁, hF₁, -, hax₁, hφ₁⟩ :=
    g'.exists_chart_of_holdsAxis isCompact_empty (by simp) hx
  obtain ⟨y, hyp, hy, hye⟩ := g.exists_alongPoint_member h₁ hn inter_subset_left hax₁
  exact ⟨y, hyp, hy, hye.trans (IsBirthChart.alongPoint_congr
    ((h₁.eventually_mem hax₁.shrunk).mono fun u hu ↦ (hφ₁ _ hu).2)
    ((h₁.eventually_mem hax₁.centre).mono fun u hu ↦ (hφ₁ _ hu).2) hF₁)⟩

/-- **The chart of a contracted member.** -/
theorem IsBirthChart.alongMember :
    IsBirthChart (l := 0) p (memberOverPoint (alongSet p σ.M ζ T J) s)
      (alongDom p D (fun _ ↦ ζ s.1) (fun _ ↦ T s.1) ∩
        {q | (alongPoint p ψ G (ζ s.1) (T s.1) q, s) ∈ boxFamily J})
      (fun q ↦ alongPoint p ψ G (ζ s.1) (T s.1) q)
      (fun q ↦ contractHeight p G (fun _ ↦ ζ s.1) (T s.1) q)
      (contractShift sg (fun _ ↦ ζ s.1) fun _ ↦ T s.1) := by
  let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
    (fun z ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), z.1)) ⁻¹'
      {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily J}
  have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 J s).preimage
    ((euclid 0 (k + (n + 1))).continuous.comp (continuous_const.prodMk continuous_fst))
  let M₀ : Set (Total 0 (k + (n + 1)) 0) :=
    {y | ∃ u, (u, y.2.2.1) ∈ alongDom p D (fun _ ↦ ζ s.1) (fun _ ↦ T s.1) ∧
      alongPoint p ψ G (ζ s.1) (T s.1) (u, y.2.2.1) = y.2.1}
  have h₀ := (g.along (M' := M₀) hn (contDiff_const (c := ζ s.1)) (contDiff_const (c := T s.1))
    fun y o ↦ Iff.rfl).inter_open hV
  refine { h₀ with mem_iff := fun y o ↦ Iff.trans ?_ (h₀.mem_iff y o) }
  obtain rfl : o = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  constructor
  · rintro ⟨hbox, D', ψ', G', sg', g', x, hx, he⟩
    obtain ⟨x', hxp, hx', he'⟩ := g.exists_alongPoint_chart hn g' hx
    exact ⟨⟨x', by simpa [alongDom, hxp] using hx', he'.trans he⟩, hbox⟩
  · rintro ⟨⟨x, hx, he⟩, hy⟩
    exact ⟨hy, D, ψ, G, sg, g, x, hx, he⟩

/-- **The source of a contracted point of the axis** is the shrunk point of the member. -/
theorem IsBirthChart.alongSource_single (hTC : T s.1 = 1 ∨ C s.1 = 0) {X : ℝ}
    (hX : HoldsAxis p D pointParam (ζ s.1) (T s.1) X) :
    alongSource σ ζ T C
        ((0 : Fin 0 → ℝ), alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p X, pointParam), s) =
      ψ (Pi.single p (ζ s.1 + T s.1 • (X - ζ s.1)), pointParam) := by
  have hax := g.alongPoint_axisDir hn (q := (Pi.single p X, pointParam)) (c := ζ s.1) (t := T s.1)
    (by simpa using hX)
  simp only [Pi.single_eq_same] at hax
  obtain ⟨e, -⟩ := foldPoint_axisDir (σ := σ) hn g hX.1
  obtain ⟨e', -⟩ := foldPoint_axisDir (σ := σ) hn g hX.shrunk
  simp only [alongSource, shrunkAxis, hax, shrinkPoint]
  rw [e, e']
  funext i
  induction i using Fin.lastCases with
  | last => simp [alongPoint_single, g.last_eq _ hX.1]
  | cast i =>
    rcases hTC with h | h
    · simp [alongPoint_single, horizontal, h, axisChord_one, axisCurve]
    · simp [horizontal, h]

end TangleGeneral.Higher
