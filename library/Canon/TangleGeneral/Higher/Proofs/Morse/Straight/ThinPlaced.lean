import Canon.TangleGeneral.Higher.Proofs.Box.Framed
import Canon.TangleGeneral.Higher.Proofs.Morse.Squeeze.Cut
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.GraphFamily

/-!
# Thin saddles are placed and centred

The graphs of a saddle are closed in all boxes.  In boxes in which the saddle is thin they meet
intervals only in the last coordinate, away from the centre where the height is not critical, and
at rows where the height has a slope along a vector with vanishing rows: this vector and the axes
of the rows cover the coordinates from the cut on.  So the saddle gives a family of bordisms, and
the centre is the only horizontal point of each member.

## Main results

* `TangleGeneral.Higher.Graph.mem_verticalSpace_bordism_iff`: the vertical vectors of a graph.
* `TangleGeneral.Higher.SaddleGraph.IsThin.isPlacedIn`: thin saddles are placed.
* `TangleGeneral.Higher.SaddleGraph.IsThin.isCentredFamily`: their families are centred.
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

namespace Graph

variable {k n l : ℕ} (g : Graph k n l) {q : Fin (k + n) → ℕ} {I : ∀ i, IntSimplex (q i) l}

/-- **The vertical vectors of the family of a graph** are the values of the differential along
the plane. -/
theorem mem_verticalSpace_bordism_iff (hI : g.IsPlacedIn I) {x : Total 0 (k + n) l}
    (hx : x ∈ g.carrierIn I) (v : (Fin 0 → ℝ) × (Fin (k + n) → ℝ)) :
    v ∈ verticalSpace (g.bordism hI).M x ↔
      ∃ a, v.2 = g.tangentMap (g.param (position x)) a := by
  obtain ⟨x₀, w, s⟩ := x
  obtain ⟨hd, hw⟩ : g.param (w, s.1) ∈ g.dom ∧ w = g.sheet (g.param (w, s.1)) := hx.2
  set T : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ) × (Fin (k + n) → ℝ) :=
    (0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod (g.tangentMap (g.param (w, s.1))) with hT
  have hle : T.toLinearMap.range ≤ verticalSpace (g.bordism hI).M (x₀, w, s) := by
    rintro _ ⟨a, rfl⟩
    let c : ℝ → (Fin n → ℝ) × (Fin (l + 1) → ℝ) := fun t ↦ (g.u s.1 w + t • a, s.1)
    have hc0 : c 0 = g.param (w, s.1) := by simp [c, param]
    have hc : HasDerivAt c (a, 0) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (g.u s.1 w)
      rw [one_smul] at h
      exact h.prodMk (hasDerivAt_const _ _)
    have hs : HasDerivAt (g.sheet ∘ c) (g.tangentMap (g.param (w, s.1)) a) 0 :=
      HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
        (hc0.symm ▸ (g.differentiableAt_sheet hd).hasFDerivAt :
          HasFDerivAt g.sheet (fderiv ℝ g.sheet (g.param (w, s.1))) (c 0)) hc
    obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 I
    have h0 : g.sheet (c 0) = w := by rw [hc0, ← hw]
    refine mem_tangentSpace_of_hasDerivAt ((hasDerivAt_const (0 : ℝ) x₀).prodMk
      (hs.prodMk (hasDerivAt_const (0 : ℝ) s.1))) (by rw [Function.comp_apply, h0]; rfl) ?_
    have hγ : ContinuousAt (fun t ↦ (x₀, g.sheet (c t), s.1)) (0 : ℝ) :=
      continuousAt_const.prodMk (hs.continuousAt.prodMk continuousAt_const)
    filter_upwards [hγ.preimage_mem_nhds (hW.mem_nhds (show (x₀, g.sheet (c 0), s.1) ∈ W by
        rw [h0]; exact (hWI (x₀, w, s)).2 hx.1)),
      hc.continuousAt.preimage_mem_nhds (g.isOpen_dom.mem_nhds (hc0 ▸ hd))] with t htW htd
    exact ⟨(x₀, g.sheet (c t), s), ⟨(hWI (x₀, g.sheet (c t), s)).1 htW,
      g.sheet_mem_carrier htd⟩, rfl⟩
  have hinj : Injective T := fun a b h ↦ g.injective_tangentMap hd (congrArg Prod.snd h)
  have heq : T.toLinearMap.range = verticalSpace (g.bordism hI).M (x₀, w, s) :=
    Submodule.eq_of_le_of_finrank_eq hle <| by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun,
        (g.bordism hI).finrank_verticalSpace (x := (x₀, w, s)) hx]
  rw [← heq]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ rfl⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, Prod.ext (Subsingleton.elim _ _) ha.symm⟩⟩

end Graph

namespace SaddleGraph

variable {k n j l : ℕ} {Γ : SaddleGraph k n j l}

/-- Below the top index the differential of the displacements has no rows. -/
theorem restSlope_eq_zero_of_neg (hj : j ≤ n) (v a : Fin (n + 1) → ℝ) (s : ExtSimplex l)
    {r : Fin (k + n)} (hr : k + n ≤ (r : ℕ) + j) : Γ.restSlope v s a r.castSucc = 0 := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ)
    r.castSucc).hasFDerivAt.comp v (Γ.hasFDerivAt_rest v s)
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const (0 : ℝ) v).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ Γ.rest_eq_zero_of_neg w s hj hr))) a

/-- The coordinates of a centre vanish. -/
theorem coord_centre (s : ExtSimplex l) : Γ.coord (Γ.centre s) s = 0 := by
  simp [coord]

/-- The graph of a saddle is placed when at the cuts the differential covers the coordinates. -/
theorem isPlacedIn_of_surjective {K : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l}
    (h : ∀ s v, (Γ.point v s, s) ∈ boxFamily I → ∀ i a, (I i).a a s ≤ Γ.point v s i →
      Γ.point v s i ≤ (I i).b a s →
        Surjective fun τ ↦ fun r : {r // i ≤ r} ↦ (Γ.frame s + Γ.restSlope v s) τ r.1) :
    Γ.toGraph.IsPlacedIn I where
  isClosed x hx _ := by
    have hc : IsClosed Γ.toGraph.carrier := by
      have he : Γ.toGraph.carrier = {p | p.1 = Γ.toGraph.sheet (Γ.toGraph.param p)} :=
        Set.ext fun p ↦ ⟨And.right, fun h ↦ ⟨mem_univ _, h⟩⟩
      rw [he]
      exact isClosed_eq continuous_fst
        (((contDiffOn_univ.1 Γ.toGraph.smooth_sheet).continuous).comp
          Γ.toGraph.contDiff_param.continuous)
    exact hc.closure_subset (map_mem_closure continuous_position hx fun _ hy ↦ hy.2)
  transverse := by
    rintro ⟨x₀, w, s⟩ ⟨hbox, hw⟩ i a h₁ h₂
    have he : w = Γ.point (Γ.coord w s) s := (Γ.mem_carrier_iff w s).1 hw
    show Surjective fun τ ↦ fun r : {r // i ≤ r} ↦
      Γ.toGraph.tangentMap (Γ.toGraph.param (w, s.1)) τ r.1
    rw [Γ.tangentMap_toGraph w s]
    rw [he] at h₁ h₂
    exact h s (Γ.coord w s) (show (Γ.point (Γ.coord w s) s, s) ∈ boxFamily I from he ▸ hbox) i a
      h₁ h₂

namespace IsThin

variable {K : Fin (k + (n + 1)) → ℕ} {I : ∀ i, IntSimplex (K i) l} (hI : Γ.IsThin I)
include hI

/-- At a cut of a row some vector with vanishing rows has a slope. -/
theorem exists_slope {s : ExtSimplex l} {v : Fin (n + 1) → ℝ}
    (hbox : (Γ.point v s, s) ∈ boxFamily I) {r : Fin (k + n)} (hr : k + n ≤ (r : ℕ) + j)
    {a : Fin (K r.castSucc + 1)} (h₁ : (I r.castSucc).a a s ≤ Γ.point v s r.castSucc)
    (h₂ : Γ.point v s r.castSucc ≤ (I r.castSucc).b a s) :
    ∃ z ∈ Γ.others s, fderiv ℝ (Γ.height s) v z ≠ 0 := by
  by_contra! h
  exact hI.fold_notMem s v hbox h r hr a ⟨h₁, h₂⟩

/-- At a cut of the last coordinate the differential along the plane covers it. -/
theorem surjective_tangent_last {s : ExtSimplex l} {v : Fin (n + 1) → ℝ}
    {a : Fin (K (Fin.last (k + n)) + 1)}
    (h₁ : (I (Fin.last (k + n))).a a s ≤ Γ.point v s (Fin.last (k + n)))
    (h₂ : Γ.point v s (Fin.last (k + n)) ≤ (I (Fin.last (k + n))).b a s) :
    Surjective fun τ ↦ fun r : {r : Fin (k + (n + 1)) // Fin.last (k + n) ≤ r} ↦
      (Γ.frame s + Γ.restSlope v s) τ r.1 := by
  have hv : v ≠ 0 := by
    rintro rfl
    rw [Γ.point_zero] at h₁ h₂
    exact hI.centre_notMem_last s a ⟨h₁, h₂⟩
  obtain ⟨z, hz⟩ : ∃ z, fderiv ℝ (Γ.height s) v z ≠ 0 := by
    by_contra! h
    exact hv ((Γ.fderiv_height_eq_zero_iff s v).1 (ContinuousLinearMap.ext h))
  intro w
  refine ⟨(w ⟨_, le_rfl⟩ / fderiv ℝ (Γ.height s) v z) • z, funext fun ⟨r, hr⟩ ↦ ?_⟩
  obtain rfl : r = Fin.last (k + n) := Fin.last_le_iff.1 hr
  simp [Γ.frame_last, Γ.restSlope_last, hz]

/-- At a cut the differential along the plane covers the coordinates from it on. -/
theorem surjective_tangent (hj : j ≤ n) {s : ExtSimplex l} {v : Fin (n + 1) → ℝ}
    (hbox : (Γ.point v s, s) ∈ boxFamily I) {i : Fin (k + (n + 1))} {a : Fin (K i + 1)}
    (h₁ : (I i).a a s ≤ Γ.point v s i) (h₂ : Γ.point v s i ≤ (I i).b a s) :
    Surjective fun τ ↦ fun r : {r // i ≤ r} ↦ (Γ.frame s + Γ.restSlope v s) τ r.1 := by
  induction i using Fin.lastCases with
  | last => exact hI.surjective_tangent_last h₁ h₂
  | cast r₀ =>
    have hr₀ : k + n ≤ (r₀ : ℕ) + j := by
      by_contra h
      exact hI.other_notMem s v hbox r₀ h a ⟨h₁, h₂⟩
    obtain ⟨z, hz, hz'⟩ := hI.exists_slope hbox hr₀ h₁ h₂
    choose! axis haxis using Γ.exists_row_axis s hj
    intro w
    let W : Fin (k + (n + 1)) → ℝ := fun r ↦ if h : r₀.castSucc ≤ r then w ⟨r, h⟩ else 0
    let c : Fin (k + n) → ℝ := fun r ↦ if k + n ≤ (r : ℕ) + j then W r.castSucc else 0
    let τ₀ := ∑ r, c r • axis r
    have hτ₀ : Γ.frame s τ₀ = ∑ r, c r • Pi.single r.castSucc 1 := by
      simp only [τ₀, map_sum, map_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : k + n ≤ (r : ℕ) + j
      · rw [haxis r hr]
      · simp [c, hr]
    refine ⟨τ₀ + ((W (Fin.last (k + n)) - fderiv ℝ (Γ.height s) v τ₀) /
      fderiv ℝ (Γ.height s) v z) • z, funext fun ⟨r, hr⟩ ↦ ?_⟩
    have hW : w ⟨r, hr⟩ = W r := by simp [W, hr]
    rw [hW]
    clear_value τ₀
    induction r using Fin.lastCases with
    | last => simp [Γ.frame_last, Γ.restSlope_last, hz']
    | cast r =>
      have hrow : k + n ≤ (r : ℕ) + j := hr₀.trans (Nat.add_le_add_right
        (Fin.castSucc_le_castSucc_iff.1 hr) j)
      have hneg : morseWeight k n j r < 0 := by
        rw [morseWeight_row hj hrow]
        norm_num
      have hsum : (∑ r', c r' • (Pi.single r'.castSucc 1 : Fin (k + (n + 1)) → ℝ)) r.castSucc =
          W r.castSucc := by
        rw [Finset.sum_apply]
        refine (Fintype.sum_eq_single (r : Fin (k + n)) fun r' h ↦ ?_).trans (by simp [c, hrow])
        rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
        exact fun e ↦ h (Fin.castSucc_injective _ e).symm
      simp [Γ.restSlope_eq_zero_of_neg hj _ _ s hrow, hz r hneg, hτ₀, hsum]

/-- **Thin saddles are placed**: closed in the boxes and transverse to the cuts. -/
theorem isPlacedIn (hj : j ≤ n) : Γ.toGraph.IsPlacedIn I :=
  isPlacedIn_of_surjective fun _ _ hbox _ _ h₁ h₂ ↦ hI.surjective_tangent hj hbox h₁ h₂

/-- **The centres are the only horizontal points** of the members of placed thin saddles. -/
theorem isCentredFamily_of_isPlacedIn (hp : Γ.toGraph.IsPlacedIn I) :
    IsCentredFamily (d := k + n) (Γ.toGraph.bordism hp) Γ.centre where
  smooth := Γ.smooth_centre
  mem s := ⟨hI.centre_mem s, (Γ.mem_carrier_iff _ s).2 (by rw [coord_centre, Γ.point_zero])⟩
  horizontal s v hv := by
    have hmem : ((0 : Fin 0 → ℝ), Γ.centre s, s) ∈ Γ.toGraph.carrierIn I :=
      ⟨hI.centre_mem s, (Γ.mem_carrier_iff _ s).2 (by rw [coord_centre, Γ.point_zero])⟩
    obtain ⟨a, ha⟩ := (Graph.mem_verticalSpace_bordism_iff _ hp hmem v).1 hv
    rw [ha, show position ((0 : Fin 0 → ℝ), Γ.centre s, s) = (Γ.centre s, s.1) from rfl,
      Γ.tangentMap_toGraph]
    simp [Γ.frame_last, Γ.restSlope_last, coord_centre, Γ.fderiv_height_zero]
  eq_of_horizontal := by
    rintro ⟨x₀, w, s⟩ hx hh
    have he : w = Γ.point (Γ.coord w s) s := (Γ.mem_carrier_iff w s).1 hx.2
    have h0 : Γ.coord w s = 0 := by
      refine (Γ.fderiv_height_eq_zero_iff s _).1 (ContinuousLinearMap.ext fun a ↦ ?_)
      have h := hh ((0 : Fin 0 → ℝ), (Γ.frame s + Γ.restSlope (Γ.coord w s) s) a)
        ((Graph.mem_verticalSpace_bordism_iff _ hp hx _).2 ⟨a, by
          rw [show position (x₀, w, s) = (w, s.1) from rfl, Γ.tangentMap_toGraph]⟩)
      simpa [Γ.frame_last, Γ.restSlope_last] using h
    show w = Γ.centre s
    rw [he, h0, Γ.point_zero]

/-- **The centres are the only horizontal points** of the members. -/
theorem isCentredFamily (hj : j ≤ n) :
    IsCentredFamily (d := k + n) (Γ.toGraph.bordism (hI.isPlacedIn hj)) Γ.centre :=
  hI.isCentredFamily_of_isPlacedIn (hI.isPlacedIn hj)

end IsThin

end SaddleGraph

end TangleGeneral.Higher
