/-
A coupon between two ribbons with an extremum, as a diagram of a slab.
-/
import Canon.Lemmas.RibbonGraph.Centred
import Canon.RibbonGraph.Monoidal
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.PlanarArc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Slabs

/-!
# An arc through a coupon

A coupon with one ribbon on each base, both going on to the same face `top` of the slab, in
particular an arc with one extremum and a coupon on one side: from global smooth curves and a
smooth square with the expected behaviour on their parameter domains a diagram between a row of
two points and the empty row.

## Main definitions

* `BordismPresentation.ModularFunctor.arcGraph top lo`: the graph, `lo` on the bottom base.
* `BordismPresentation.ModularFunctor.IsArcData`: the conditions on curves and square.
* `BordismPresentation.ModularFunctor.IsSlabArc`: the same for curves and a square smooth near
  their domains, over a height interval.
* `BordismPresentation.ModularFunctor.arcDiagram`: the diagram.

## Main results

* `BordismPresentation.ModularFunctor.figure_arcDiagram`: its figure.
* `BordismPresentation.ModularFunctor.IsSlabArc.exists_isArcData`: curves and a square given on
  their domains in a slab are brought into this form, with the same figure.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Two ribbons directed along their parameters from the face `top` to the face, one on the bottom
base of the only coupon and one on its top base; the ribbon `lo` is on the bottom base. -/
abbrev arcGraph (top : Bool) (lo : Fin 2) : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ t := [(if t then lo.rev else lo, !top)]
  legs_nodup _ _ := List.nodup_singleton _
  legs_disjoint c t c' t' h := by
    have ht : t ≠ t' := fun e => h (Prod.ext (Subsingleton.elim c c') e)
    revert ht
    cases t <;> cases t' <;> fin_cases lo <;> simp
  annular_not_leg _ _ _ _ h := by simp at h

/-- The base of the coupon on which the ribbon `i` sits. -/
def arcBase (lo i : Fin 2) : Bool :=
  decide (i ≠ lo)

theorem legs_arcGraph (top : Bool) (lo i : Fin 2) (c : Fin 1) :
    (i, !top) ∈ (arcGraph top lo).legs c (arcBase lo i) := by
  fin_cases i <;> fin_cases lo <;> simp [arcBase]

theorem isFree_arcGraph {top : Bool} {lo : Fin 2} {b : Fin 2 × Bool} :
    (arcGraph top lo).IsFree b ↔ b.2 = top := by
  obtain ⟨i, e⟩ := b
  constructor
  · rintro ⟨-, h⟩
    by_contra he
    obtain rfl : e = !top := by revert he; cases e <;> cases top <;> simp
    exact h 0 _ (legs_arcGraph top lo i 0)
  · rintro rfl
    exact ⟨rfl, fun c t h => by simp [Prod.ext_iff] at h⟩

variable {C : Type u}

/-- The row of two points at the places `y`. -/
def arcBoundary (col : Fin 2 → C) (y : Fin 2 → ℝ) (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (hy' : Function.Injective y) : Boundary C where
  pts := range fun i => ((((1 : ℝ) / 2), y i), ((1 : ℝ), (0 : ℝ)), col i, true)
  finite := finite_range _
  mem_openSquare := by rintro _ ⟨i, rfl⟩; exact ⟨by norm_num, hy i⟩
  framing_ne_zero := by rintro _ ⟨i, rfl⟩; simp
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [hy' (congrArg Prod.snd h)]

/-- Curves and a square for an arc through a coupon: in the plane of the centres, framed to the
viewer, embedded, the ribbons reaching vertically the face `top` at the places `y` and attached
to the bases of the square at their other ends. -/
structure IsArcData (top : Bool) (lo : Fin 2) (y : Fin 2 → ℝ) (σ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ)
    (κ : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  strand_contDiff : ∀ i, ContDiff ℝ ∞ (σ i)
  framing_contDiff : ∀ i, ContDiff ℝ ∞ (ν i)
  plaque_contDiff : ContDiff ℝ ∞ κ
  strand_centred : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (σ i s).1 = 1 / 2
  moving : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, deriv (σ i) s ≠ 0
  framed : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (ν i s).1
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, σ i s = σ j s' → i = j ∧ s = s'
  meets : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, σ i s = κ q →
    s = level (!top) ∧ q.2 = level (arcBase lo i)
  plaque_injective : InjOn κ unitSquare
  plaque_immersion : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ κ q)
  plaque_upward : ∀ q ∈ unitSquare, 0 < (fderiv ℝ κ q (0, 1)).2.2
  plaque_mem : ∀ q ∈ unitSquare, κ q ∈ openCube
  strand_mem : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, s ≠ level top → σ i s ∈ openCube
  attached : ∀ i, ∃ x ∈ Ioo (0 : ℝ) 1, IsLegAt (σ i) (ν i) κ (!top) (arcBase lo i) x
  vertical : ∀ i, IsVerticalEnd (σ i) (ν i) top top (1 / 2, y i) (1, 0)
  place : ∀ i, y i ∈ Ioo (0 : ℝ) 1

variable {top : Bool} {lo : Fin 2} {y : Fin 2 → ℝ} {σ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ}
  {κ : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The ends on the face are apart. -/
theorem IsArcData.place_injective (h : IsArcData top lo y σ ν κ) : Function.Injective y :=
  fun i j hij => (h.injective i j _ (level_mem_Icc top) _ (level_mem_Icc top)
    ((h.vertical i).1.trans ((h.vertical j).1.trans (by rw [hij])).symm)).1

variable [Category.{v} C]

section Diagram

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The diagram of an arc through a coupon**, coloured by `col` and `g`. -/
def arcDiagram (h : IsArcData top lo y σ ν κ) (col : Fin 2 → C)
    (g : (arcGraph top lo).baseColour col 0 false ⟶ (arcGraph top lo).baseColour col 0 true) :
    Diagram (if top then Boundary.empty else arcBoundary col y h.place h.place_injective)
      (if top then arcBoundary col y h.place h.place_injective else Boundary.empty) where
  graph := arcGraph top lo
  colouring := ⟨col, fun c => by rw [Subsingleton.elim c 0]; exact g⟩
  strand := σ
  framing := ν
  plaque _ := κ
  boundary_covered t a ha := by
    have key : t = top ∧
        a ∈ range fun i => ((((1 : ℝ) / 2), y i), ((1 : ℝ), (0 : ℝ)), col i, true) := by
      cases t <;> cases top <;> simp [arcBoundary, Boundary.empty] at ha ⊢ <;> exact ha
    obtain ⟨rfl, i, rfl⟩ := key
    exact ⟨(i, t), isFree_arcGraph.2 rfl, (h.vertical i).1⟩
  plaque_upward _ := h.plaque_upward
  strand_contDiff := h.strand_contDiff
  framing_contDiff := h.framing_contDiff
  plaque_contDiff _ := h.plaque_contDiff
  framing_independent i s hs := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrArg Prod.fst hab
    have hd : (deriv (σ i) s).1 = 0 := deriv_fst_eq_zero_of_eqOn
      ((h.strand_contDiff i).differentiable (by simp)) (h.strand_centred i) hs
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hd, mul_zero, zero_add,
      Prod.fst_zero] at h1
    obtain rfl : b = 0 := (mul_eq_zero.1 h1).resolve_right (h.framed i s hs).ne'
    rw [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right (h.moving i s hs), rfl⟩
  plaque_immersion _ := h.plaque_immersion
  annular_periodic _ hr := by simp at hr
  strand_injective i j s s' hs hs' e := (h.injective i j s hs s' hs' e).imp_right Or.inl
  plaque_injective c c' q q' hq hq' e := ⟨Subsingleton.elim c c', h.plaque_injective hq hq' e⟩
  strand_plaque i c s q hs hq e :=
    ⟨!top, arcBase lo i, legs_arcGraph top lo i c, h.meets i s hs q hq e⟩
  legs_attached c t := by
    obtain ⟨x, hx, hleg⟩ := h.attached (if t then lo.rev else lo)
    have ht : arcBase lo (if t then lo.rev else lo) = t := by
      cases t <;> fin_cases lo <;> simp [arcBase]
    rw [ht] at hleg
    exact ⟨[x], List.pairwise_singleton _ _ |> List.sortedLT_iff_pairwise.2,
      by simpa using hx, List.Forall₂.cons hleg List.Forall₂.nil⟩
  strand_mem_openCube i s hs hf := h.strand_mem i s hs (hf top (isFree_arcGraph.2 rfl))
  plaque_mem_openCube _ := h.plaque_mem
  free_end b hb := by
    obtain ⟨i, e⟩ := b
    obtain rfl : e = top := isFree_arcGraph.1 hb
    refine ⟨e, ((((1 : ℝ) / 2), y i), ((1 : ℝ), (0 : ℝ)), col i, true), ?_, rfl, ?_, h.vertical i⟩
    · cases e <;> exact ⟨i, rfl⟩
    · cases e <;> rfl

/-- **The figure of an arc through a coupon.** -/
theorem figure_arcDiagram (h : IsArcData top lo y σ ν κ) (col : Fin 2 → C)
    (g : (arcGraph top lo).baseColour col 0 false ⟶ (arcGraph top lo).baseColour col 0 true) :
    (arcDiagram h col g).figure = ((⋃ i, (curveFigure (σ i) (ν i) 1 (col i)).1),
      {(unitSquare.domRestrict κ, Arrow.mk g)}) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · simp only [Diagram.figure, Diagram.strandFigure, mem_ofPred_eq, mem_iUnion, arcDiagram,
      outward, if_true]
    exact Iff.rfl
  · constructor
    · rintro ⟨c, rfl⟩
      obtain rfl : c = ((0 : Fin 1) : Fin 1) := @Subsingleton.elim (Fin 1) _ c 0
      rfl
    · rintro rfl
      exact ⟨(0 : Fin 1), rfl⟩

end Diagram

section Normalisation

/-- A map smooth near a compact set agrees there with a smooth map. -/
theorem exists_contDiff_extension {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, h1, h0⟩ :=
    RibbonGraphB.exists_contDiff_cutoff hK hU.isClosed_compl (disjoint_compl_right.mono_left hKU)
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [h0 x hx] with z hz
      simp [hz]
  · filter_upwards [h1 x hx] with z hz
    simp [hz]

/-- A framing of positive depth of a plane curve as one of depth one which is `(1, 0, 0)` near a
parameter where the curve stands upright: up to positive factors and velocities the same. -/
theorem exists_upright_framing {σ ν : ℝ → ℝ × ℝ × ℝ} (hσ : ContDiff ℝ ∞ σ) (hν : ContDiff ℝ ∞ ν)
    (hx : ∀ s ∈ Icc (0 : ℝ) 1, (σ s).1 = 1 / 2) (hν₀ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (ν s).1) {e : ℝ}
    (he : e ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : ∀ᶠ s in 𝓝 e, (σ s).2.1 = y ∧ (ν s).2.1 = 0)
    (hz : (deriv σ e).2.2 ≠ 0) :
    ∃ ν' : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ ν' ∧ (∀ s ∈ Icc (0 : ℝ) 1, (ν' s).1 = 1) ∧
      ν' e = (1, 0, 0) ∧ (∀ᶠ s in 𝓝[Icc 0 1] e, ν' s = (1, 0, 0)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ k > (0 : ℝ), ∃ c : ℝ, ν' s = k • ν s + c • deriv σ s := by
  have hd : ContDiff ℝ ∞ (deriv σ) := (contDiff_infty_iff_deriv.1 hσ).2
  let U₁ : Set ℝ := {s | 0 < (ν s).1}
  let U₂ : Set ℝ := {s | 0 < (ν s).1 ∧ (deriv σ s).2.2 ≠ 0}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const hν.continuous.fst
  have hU₂ : IsOpen U₂ :=
    hU₁.inter (isOpen_ne_fun hd.continuous.snd.snd continuous_const)
  obtain ⟨k, hk, hk'⟩ := exists_contDiff_extension isCompact_Icc hU₁ hν₀
    (f := fun s => ((ν s).1)⁻¹) (hν.fst.contDiffOn.inv fun s hs => hs.ne')
  obtain ⟨m, hm, hm'⟩ := exists_contDiff_extension isCompact_singleton hU₂
    (singleton_subset_iff.2 (show e ∈ U₂ from ⟨hν₀ e he, hz⟩))
    (f := fun s => (ν s).2.2 / ((ν s).1 * (deriv σ s).2.2))
    (hν.snd.snd.contDiffOn.div (hν.fst.mul hd.snd.snd).contDiffOn
      fun s hs => mul_ne_zero hs.1.ne' hs.2)
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, (deriv σ s).1 = 0 := fun s hs =>
    deriv_fst_eq_zero_of_eqOn (hσ.differentiable (by simp)) hx hs
  have hfst : ∀ s ∈ Icc (0 : ℝ) 1, ((k s • ν s + (-m s) • deriv σ s)).1 = 1 := fun s hs => by
    simp [h0 s hs, (hk' s hs).eq_of_nhds, (hν₀ s hs).ne']
  have hvy : ∀ᶠ s in 𝓝 e, (deriv σ s).2.1 = 0 := by
    filter_upwards [eventually_eventually_nhds.2 hy] with s hs
    have h := (((hσ.differentiable (by simp) s).hasDerivAt).hasFDerivAt.snd.fst)
    have h' : (fun u => (σ u).2.1) =ᶠ[𝓝 s] fun _ => y := hs.mono fun u hu => hu.1
    exact (hasFDerivAt_fst.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
      (hσ.differentiable (by simp) s).hasDerivAt)).unique
        ((hasDerivAt_const s y).congr_of_eventuallyEq h')
  have hev : ∀ᶠ s in 𝓝[Icc 0 1] e, k s • ν s + (-m s) • deriv σ s = (1, 0, 0) := by
    filter_upwards [hy.filter_mono nhdsWithin_le_nhds, hvy.filter_mono nhdsWithin_le_nhds,
      (hm' e rfl).filter_mono nhdsWithin_le_nhds,
      (hU₂.eventually_mem (show e ∈ U₂ from ⟨hν₀ e he, hz⟩)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs hs' hms hsU hs01
    refine Prod.ext (hfst s hs01) (Prod.ext ?_ ?_)
    · simp [hs.2, hs']
    · have := hsU.1.ne'
      have := hsU.2
      simp [hms, (hk' s hs01).eq_of_nhds]
      field_simp
      ring
  refine ⟨fun s => k s • ν s + (-m s) • deriv σ s, (hk.smul hν).add (hm.neg.smul hd), hfst,
    hev.self_of_nhdsWithin he, hev, fun s hs => ⟨k s, ?_, -m s, rfl⟩⟩
  rw [(hk' s hs).eq_of_nhds]
  exact inv_pos.2 (hν₀ s hs)

variable {l₀ l₁ : ℝ} {a b : Fin 2 → ℝ} {γ μ : Fin 2 → ℝ → ℝ × ℝ × ℝ} {Q : ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The parameter of the end of a ribbon of an arc which is on the base `top`. -/
def arcParam (a b : ℝ) (top : Bool) : ℝ :=
  if top then b else a

/-- Curves over parameter intervals, all directed along their parameters, and a square, smooth
near their domains, for an arc through a coupon between the heights `l₀` and `l₁` reaching the
face `top` vertically. -/
structure IsSlabArc (top : Bool) (lo : Fin 2) (l₀ l₁ : ℝ) (a b : Fin 2 → ℝ)
    (γ μ : Fin 2 → ℝ → ℝ × ℝ × ℝ) (Q : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  height : l₀ < l₁
  interval : ∀ i, a i < b i
  smooth_ribbon : ∀ i, ∃ U, IsOpen U ∧ Icc (a i) (b i) ⊆ U ∧
    ContDiffOn ℝ ∞ (γ i) U ∧ ContDiffOn ℝ ∞ (μ i) U
  smooth_square : ∃ V, IsOpen V ∧ unitSquare ⊆ V ∧ ContDiffOn ℝ ∞ Q V
  centred : ∀ i, ∀ t ∈ Icc (a i) (b i), (γ i t).1 = 1 / 2
  moving : ∀ i, ∀ t ∈ Icc (a i) (b i), deriv (γ i) t ≠ 0
  framed : ∀ i, ∀ t ∈ Icc (a i) (b i), 0 < (μ i t).1
  injective : ∀ i j, ∀ t ∈ Icc (a i) (b i), ∀ t' ∈ Icc (a j) (b j),
    γ i t = γ j t' → i = j ∧ t = t'
  meets : ∀ i, ∀ t ∈ Icc (a i) (b i), ∀ q ∈ unitSquare, γ i t = Q q →
    t = arcParam (a i) (b i) (!top) ∧ q.2 = level (arcBase lo i)
  square_injective : InjOn Q unitSquare
  square_immersion : ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ Q q)
  square_upward : ∀ q ∈ unitSquare, 0 < (fderiv ℝ Q q (0, 1)).2.2
  square_mem : ∀ q ∈ unitSquare,
    ((Q q).1, (Q q).2.1) ∈ openSquare ∧ (Q q).2.2 ∈ Ioo l₀ l₁
  place : ∀ i, ∀ t ∈ Icc (a i) (b i), (γ i t).2.1 ∈ Ioo (0 : ℝ) 1
  mem : ∀ i, ∀ t ∈ Icc (a i) (b i), t ≠ arcParam (a i) (b i) top → (γ i t).2.2 ∈ Ioo l₀ l₁
  face : ∀ i, (γ i (arcParam (a i) (b i) top)).2.2 = arcParam l₀ l₁ top
  upright : ∀ i, (deriv (γ i) (arcParam (a i) (b i) top)).2.2 ≠ 0 ∧
    ∀ᶠ t in 𝓝 (arcParam (a i) (b i) top),
      (γ i t).2.1 = (γ i (arcParam (a i) (b i) top)).2.1 ∧ (μ i t).2.1 = 0
  attached : ∀ i, ∃ x ∈ Ioo (0 : ℝ) 1,
    Q (x, level (arcBase lo i)) = γ i (arcParam (a i) (b i) (!top)) ∧
      (∃ α : ℝ, ∃ β > 0, -outward (!top) • deriv (γ i) (arcParam (a i) (b i) (!top)) =
        α • fderiv ℝ Q (x, level (arcBase lo i)) (1, 0) +
          (β * outward (arcBase lo i)) • fderiv ℝ Q (x, level (arcBase lo i)) (0, 1)) ∧
      0 < det3 (fderiv ℝ Q (x, level (arcBase lo i)) (1, 0))
        (fderiv ℝ Q (x, level (arcBase lo i)) (0, 1)) (μ i (arcParam (a i) (b i) (!top)))

/-- **An arc given on its domains in a slab** is, moved to the unit slab, continued and framed
upright near the face, an arc diagram with the same figure. -/
theorem IsSlabArc.exists_isArcData (h : IsSlabArc top lo l₀ l₁ a b γ μ Q) :
    ∃ (σ ν : Fin 2 → ℝ → ℝ × ℝ × ℝ) (κ : ℝ × ℝ → ℝ × ℝ × ℝ),
      IsArcData top lo (fun i => (γ i (arcParam (a i) (b i) top)).2.1) σ ν κ ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i =ᶠ[𝓝 s] fun s =>
        heightMap (fun T => (T - l₀) / (l₁ - l₀)) (γ i (a i + (b i - a i) * s))) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (ν i s).1 = 1) ∧
      (∀ q ∈ unitSquare, κ =ᶠ[𝓝 q] heightMap (fun T => (T - l₀) / (l₁ - l₀)) ∘ Q) ∧
      (∀ (col : Fin 2 → C) (i : Fin 2),
        (curveFigure (σ i) (ν i) 1 (col i)).map (heightMap fun T => l₀ + (l₁ - l₀) * T) =
          curveFigureOn (Icc (a i) (b i)) (γ i) (μ i) 1 (col i)) ∧
      ∀ q ∈ unitSquare, heightMap (fun T => l₀ + (l₁ - l₀) * T) (κ q) = Q q := by
  have hw : 0 < l₁ - l₀ := sub_pos.2 h.height
  set H := heightMap (fun T => (T - l₀) / (l₁ - l₀)) with hH
  set L := heightLin (l₁ - l₀)⁻¹ with hL
  have hHc : ContDiff ℝ ∞ H := contDiff_heightMap ((contDiff_id.sub contDiff_const).div_const _)
  have hHd : ∀ p v, fderiv ℝ H p v = L v := fun p v => by
    rw [hH, hL, fderiv_heightMap
      (show DifferentiableAt ℝ (fun T => (T - l₀) / (l₁ - l₀)) _ by fun_prop)]
    congr 2
    rw [deriv_div_const, deriv_sub_const, deriv_id'', one_div]
  have hinv : ∀ p, heightMap (fun T => l₀ + (l₁ - l₀) * T) (H p) = p := fun p => by
    simp only [hH, heightMap]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    field_simp
    ring
  have hHinj : Function.Injective H := Function.LeftInverse.injective hinv
  have hLinj : Function.Injective L := fun u v e => by
    simp only [hL, heightLin_apply, Prod.mk.injEq, mul_eq_mul_left_iff, inv_eq_zero, hw.ne',
      or_false] at e
    exact Prod.ext e.1 (Prod.ext e.2.1 e.2.2)
  have hin : ∀ {p : ℝ × ℝ × ℝ}, (p.1, p.2.1) ∈ openSquare → p.2.2 ∈ Ioo l₀ l₁ → H p ∈ openCube :=
    fun hp hT => ⟨hp, div_pos (by linarith [hT.1]) hw,
      (div_lt_one hw).2 (by linarith [hT.2])⟩
  set φ : Fin 2 → ℝ → ℝ := fun i s => a i + (b i - a i) * s with hφ
  have hba : ∀ i, 0 < b i - a i := fun i => sub_pos.2 (h.interval i)
  have hφm : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, φ i s ∈ Icc (a i) (b i) := fun i s hs =>
    ⟨by nlinarith [hba i, hs.1], by nlinarith [hba i, hs.2]⟩
  have hφl : ∀ i t, φ i (level t) = arcParam (a i) (b i) t := fun i t => by
    cases t <;> simp [hφ, level, arcParam]
  have hφi : ∀ i s s', φ i s = φ i s' → s = s' := fun i s s' e => by
    simp only [hφ, add_right_inj, mul_eq_mul_left_iff, (hba i).ne', or_false] at e
    exact e
  -- global curves
  have hext : ∀ i, ∃ g n : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ n ∧
      (∀ s ∈ Icc (0 : ℝ) 1, g =ᶠ[𝓝 s] H ∘ γ i ∘ φ i) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, n =ᶠ[𝓝 s] L ∘ μ i ∘ φ i) := fun i => by
    obtain ⟨U, hU, hUs, hg, hn⟩ := h.smooth_ribbon i
    have hφc : ContDiff ℝ ∞ (φ i) := contDiff_const.add (contDiff_const.mul contDiff_id)
    obtain ⟨g, hg1, hg2⟩ := exists_contDiff_extension isCompact_Icc
      (hU.preimage hφc.continuous) (fun s hs => hUs (hφm i s hs))
      (f := H ∘ γ i ∘ φ i) (hHc.comp_contDiffOn (hg.comp hφc.contDiffOn (mapsTo_preimage _ _)))
    obtain ⟨n, hn1, hn2⟩ := exists_contDiff_extension isCompact_Icc
      (hU.preimage hφc.continuous) (fun s hs => hUs (hφm i s hs))
      (f := L ∘ μ i ∘ φ i) ((LinearMap.toContinuousLinearMap L).contDiff.comp_contDiffOn
        (hn.comp hφc.contDiffOn (mapsTo_preimage _ _)))
    exact ⟨g, n, hg1, hn1, hg2, hn2⟩
  choose σ n hσc hnc hσe hne using hext
  obtain ⟨V, hV, hVs, hQ⟩ := h.smooth_square
  obtain ⟨κ, hκc, hκe⟩ := exists_contDiff_extension (isCompact_Icc.prod isCompact_Icc) hV hVs
    (f := H ∘ Q) (hHc.comp_contDiffOn hQ)
  have hσv : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, σ i s = H (γ i (φ i s)) := fun i s hs =>
    (hσe i s hs).eq_of_nhds
  have hγd : ∀ i, ∀ t ∈ Icc (a i) (b i), HasDerivAt (γ i) (deriv (γ i) t) t := fun i t ht => by
    obtain ⟨U, hU, hUs, hg, -⟩ := h.smooth_ribbon i
    exact ((hg.contDiffAt (hU.mem_nhds (hUs ht))).differentiableAt (by simp)).hasDerivAt
  have hσd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      deriv (σ i) s = (b i - a i) • L (deriv (γ i) (φ i s)) := fun i s hs => by
    have h1 : HasDerivAt (φ i) (b i - a i) s := by
      simpa [hφ] using ((hasDerivAt_id s).const_mul (b i - a i)).const_add (a i)
    have h2 := ((hHc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((hγd i _ (hφm i s hs)).scomp s h1)).congr_of_eventuallyEq (hσe i s hs)
    rw [h2.deriv]
    simp [hHd]
  have hQd : ∀ q ∈ unitSquare, ∀ v, fderiv ℝ κ q v = L (fderiv ℝ Q q v) := fun q hq v => by
    rw [(hκe q hq).fderiv_eq, fderiv_comp q (hHc.differentiable (by simp) _)
      ((hQ.contDiffAt (hV.mem_nhds (hVs hq))).differentiableAt (by simp))]
    exact hHd _ _
  have hfr : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, n i s = L (μ i (φ i s)) := fun i s hs =>
    (hne i s hs).eq_of_nhds
  have hup : ∀ i, ∀ᶠ s in 𝓝 (level top), (σ i s).2.1 =
      (γ i (arcParam (a i) (b i) top)).2.1 ∧ (n i s).2.1 = 0 := fun i => by
    have ht : Tendsto (φ i) (𝓝 (level top)) (𝓝 (arcParam (a i) (b i) top)) :=
      hφl i top ▸ ((continuous_const.add (continuous_const.mul continuous_id)).tendsto _)
    filter_upwards [ht.eventually (h.upright i).2, hσe i _ (level_mem_Icc top),
      hne i _ (level_mem_Icc top)] with s hs h1 h2
    rw [h1, h2]
    exact hs
  have hz : ∀ i, (deriv (σ i) (level top)).2.2 ≠ 0 := fun i => by
    rw [hσd i _ (level_mem_Icc top), hφl]
    simp [hL, heightLin_apply, (hba i).ne', hw.ne', (h.upright i).1]
  have hx : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (σ i s).1 = 1 / 2 := fun i s hs => by
    rw [hσv i s hs]
    exact h.centred i _ (hφm i s hs)
  have hμ : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, 0 < (n i s).1 := fun i s hs => by
    rw [hfr i s hs]
    exact h.framed i _ (hφm i s hs)
  choose ν hνc hν1 hνe hνev hνk using fun i => exists_upright_framing (hσc i) (hnc i) (hx i)
    (hμ i) (level_mem_Icc top) (hup i) (hz i)
  refine ⟨σ, ν, κ, ⟨hσc, hνc, hκc, hx, fun i s hs => ?_, fun i s hs => (hν1 i s hs).symm ▸ one_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩, hσe, hν1, hκe, ?_, ?_⟩
  · rw [hσd i s hs]
    exact smul_ne_zero (hba i).ne' fun h0 =>
      h.moving i _ (hφm i s hs) (hLinj (h0.trans (map_zero L).symm))
  · intro i j s hs s' hs' e
    rw [hσv i s hs, hσv j s' hs'] at e
    obtain ⟨rfl, e'⟩ := h.injective i j _ (hφm i s hs) _ (hφm j s' hs') (hHinj e)
    exact ⟨rfl, hφi i s s' e'⟩
  · intro i s hs q hq e
    rw [hσv i s hs, (hκe q hq).eq_of_nhds] at e
    obtain ⟨e1, e2⟩ := h.meets i _ (hφm i s hs) q hq (hHinj e)
    exact ⟨hφi i _ _ (e1.trans (hφl i _).symm), e2⟩
  · intro q hq q' hq' e
    rw [(hκe q hq).eq_of_nhds, (hκe q' hq').eq_of_nhds] at e
    exact h.square_injective hq hq' (hHinj e)
  · intro q hq u v e
    rw [hQd q hq, hQd q hq] at e
    exact h.square_immersion q hq (hLinj e)
  · intro q hq
    rw [hQd q hq]
    simp only [hL, heightLin_apply]
    exact mul_pos (inv_pos.2 hw) (h.square_upward q hq)
  · intro q hq
    rw [(hκe q hq).eq_of_nhds]
    exact hin (h.square_mem q hq).1 (h.square_mem q hq).2
  · intro i s hs hne'
    rw [hσv i s hs]
    refine hin ⟨?_, h.place i _ (hφm i s hs)⟩ (h.mem i _ (hφm i s hs) fun e => hne' ?_)
    · rw [h.centred i _ (hφm i s hs)]
      norm_num
    · exact hφi i _ _ (e.trans (hφl i top).symm)
  · intro i
    have he := level_mem_Icc (!top)
    obtain ⟨x, hx', hQx, ⟨α, β, hβ, hvel⟩, hdet⟩ := h.attached i
    have hq : (x, level (arcBase lo i)) ∈ unitSquare := ⟨Ioo_subset_Icc_self hx', level_mem_Icc _⟩
    refine ⟨x, hx', ?_, ⟨(b i - a i) * α, (b i - a i) * β, mul_pos (hba i) hβ, ?_⟩, ?_⟩
    · rw [hσv i _ he, (hκe _ hq).eq_of_nhds, hφl, ← hQx]
      rfl
    · rw [hσd i _ he, hφl, hQd _ hq, hQd _ hq, smul_comm, ← map_smul, hvel, map_add, map_smul,
        map_smul, smul_add, smul_smul, smul_smul, mul_assoc]
    · obtain ⟨k, hk, c, hkc⟩ := hνk i _ he
      have hv : deriv (γ i) (arcParam (a i) (b i) (!top)) =
          (-outward (!top)) • (α • fderiv ℝ Q (x, level (arcBase lo i)) (1, 0) +
            (β * outward (arcBase lo i)) • fderiv ℝ Q (x, level (arcBase lo i)) (0, 1)) := by
        rw [← hvel, smul_smul]
        cases top <;> simp [outward]
      rw [hkc, hfr i _ he, hσd i _ he, hφl, hv, hQd _ hq, hQd _ hq]
      simp only [smul_smul, map_smul, map_add, smul_add]
      rw [det3_smul_add_smul_add_smul, det3_heightLin]
      exact mul_pos hk (mul_pos (inv_pos.2 hw) hdet)
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hσv i _ (level_mem_Icc top), hφl]
      refine Prod.ext (h.centred i _ (hφl i top ▸ hφm i _ (level_mem_Icc top))) (Prod.ext rfl ?_)
      show ((γ i _).2.2 - l₀) / (l₁ - l₀) = level top
      rw [h.face]
      cases top <;> simp [arcParam, level, hw.ne']
    · exact hνe i
    · filter_upwards [(hup i).filter_mono nhdsWithin_le_nhds, hνev i, self_mem_nhdsWithin]
        with s h1 h2 h3
      exact ⟨hx i s h3, h1.1, h2.trans (hνe i).symm⟩
  · exact h.place i _ (hφl i top ▸ hφm i _ (level_mem_Icc top))
  · intro col i
    rw [curveFigure, curveFigureOn_map (Θ := heightMap fun T => l₀ + (l₁ - l₀) * T)
      ((contDiff_heightMap (contDiff_const.add (contDiff_const.mul contDiff_id))).differentiable
        (by simp)) ((hσc i).differentiable (by simp))]
    refine (curveFigureOn_eq_of_forwards (g := γ i) (ν' := μ i) (φ := φ i) zero_le_one
      (by fun_prop) (fun t ht => ?_) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) _ _).trans
        (by simp [hφ])
    · refine (hγd i t ?_).differentiableAt
      simpa [hφ] using ht
    · have h1 : HasDerivAt (φ i) (b i - a i) s := by
        simpa [hφ] using ((hasDerivAt_id s).const_mul (b i - a i)).const_add (a i)
      exact ⟨h1.differentiableAt, by rw [h1.deriv]; exact hba i⟩
    · filter_upwards [hσe i s hs] with u hu
      simp only [Function.comp_apply, hu, hinv]
    · obtain ⟨k, hk, c, hkc⟩ := hνk i s hs
      refine ⟨k, hk, c * (b i - a i), ?_⟩
      have hLinv : ∀ v, heightLin (l₁ - l₀) (L v) = v := fun v => by
        simp [hL, heightLin_apply, hw.ne']
      have hd : ∀ T, deriv (fun T => l₀ + (l₁ - l₀) * T) T = l₁ - l₀ := fun T =>
        (((hasDerivAt_id' T).const_mul (l₁ - l₀)).const_add l₀).deriv.trans (mul_one _)
      rw [fderiv_heightMap (by fun_prop), hd, hkc, hfr i s hs, hσd i s hs]
      simp only [map_add, map_smul, hLinv, smul_smul]
  · intro q hq
    rw [(hκe q hq).eq_of_nhds]
    exact hinv _

end Normalisation

end BordismPresentation.ModularFunctor

end
