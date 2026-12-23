import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A piece of a collared set separates the pieces of its complement

In the universal cover a map to the circle turns once across the collar of one chosen piece and
is constant off it. Its lift to the line tells the two sides of this piece apart and is constant
across every other piece, so each edge is a bridge.

## Main results

* `Canon.TwoSidedCut.exists_sideFunction`
-/

noncomputable section

open Set Topology Filter
open scoped unitInterval Real
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon.TwoSidedCut

variable {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] (C : TwoSidedCut M) {x₀ : M}

/-- The angle across the collar. -/
def angle (t : ℝ) : ℝ := π * (1 + max (-1) (min 1 t))

theorem exp_angle_eq_exp_pi_iff {t : ℝ} : Circle.exp (angle t) = Circle.exp π ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, angle]⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have h1 : max (-1) (min 1 t) = 2 * k := by
    have : π * max (-1) (min 1 t) = π * (2 * k) := by unfold angle at hk; linarith
    exact mul_left_cancel₀ Real.pi_ne_zero this
  have h2 : (-1 : ℝ) ≤ 2 * k ∧ (2 * k : ℝ) ≤ 1 := h1 ▸ ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩
  have hk0 : k = 0 := by
    have a : (-1 : ℤ) ≤ 2 * k := by exact_mod_cast h2.1
    have b : 2 * k ≤ (1 : ℤ) := by exact_mod_cast h2.2
    omega
  rw [hk0] at h1
  push_cast at h1
  rcases le_total t (-1) with h3 | h3
  · rw [min_eq_right (h3.trans (by norm_num)), max_eq_left h3] at h1; norm_num at h1
  rcases le_total 1 t with h4 | h4
  · rw [min_eq_left h4, max_eq_right (by norm_num)] at h1; norm_num at h1
  rw [min_eq_right h4, max_eq_right h3] at h1
  linarith

theorem exp_angle_eq_one {t : ℝ} (ht : 1 ≤ |t|) : Circle.exp (angle t) = 1 := by
  rcases le_abs.1 ht with h | h
  · simp [angle, h, show π * (1 + 1) = 2 * π by ring]
  · simp [angle, min_eq_right (show t ≤ 1 by linarith), max_eq_left (show t ≤ -1 by linarith)]

/-- A path whose values under a map to the circle are given angles changes the lift by the change
of angle. -/
theorem lift_sub_eq {E : Type*} [TopologicalSpace E] {L : E → ℝ} (hL : Continuous L)
    {θ : E → Circle} (hLθ : ∀ w, Circle.exp (L w) = θ w) {a b : E} (Γ : Path a b) {G : I → ℝ}
    (hG : Continuous G) (h : ∀ u, θ (Γ u) = Circle.exp (G u)) : L b - L a = G 1 - G 0 := by
  have hc : ∀ u, Circle.exp (L (Γ u) - G u) = 1 := fun u => by
    rw [Circle.exp_sub, hLθ, h, div_self']
  have := Circle.isCoveringMap_exp.const_of_comp (g := fun u => L (Γ u) - G u)
    (by fun_prop) (fun u v => by rw [hc, hc]) 1 0
  simp only [Γ.source, Γ.target] at this
  linarith

/-- Some property of vertices holds on one side of a piece of the set and not on the other, and
holds on both sides or on neither of every other piece. -/
theorem exists_sideFunction
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    (e₁ : Piece x₀ C.surface) :
    ∃ f : Piece x₀ C.surfaceᶜ → Prop,
      ¬ f (C.side (neg_ne_zero.2 one_ne_zero) e₁) ∧ f (C.side one_ne_zero e₁) ∧
      ∀ e ≠ e₁, f (C.side (neg_ne_zero.2 one_ne_zero) e) ↔ f (C.side one_ne_zero e) := by
  classical
  obtain ⟨E, _, pr, hpr, hsur, hsc, hlpc⟩ := exists_simplyConnected_covering hloc
  obtain ⟨w₀, hw₀⟩ := hsur x₀
  -- the point of the cover of a class, and the class of a point
  let pt : ∀ {x : M}, Quotient x₀ x → E := fun {x} p => (hpr.monodromy p ⟨w₀, hw₀⟩ : pr ⁻¹' {x})
  have hpt : ∀ {x : M} (p : Quotient x₀ x), pr (pt p) = x := fun p =>
    (hpr.monodromy p ⟨w₀, hw₀⟩).2
  let cls : ∀ w : E, Quotient x₀ (pr w) := fun w =>
    ((qmk (PathConnectedSpace.somePath w₀ w)).map ⟨pr, hpr.continuous⟩).cast hw₀.symm rfl
  have hcls : ∀ {x : M} (p : Quotient x₀ x), cls (pt p) = p.cast rfl (hpt p) := fun {x} p => by
    show ((qmk (PathConnectedSpace.somePath w₀ (pt p))).map ⟨pr, hpr.continuous⟩).cast _ _ = _
    rw [show qmk (PathConnectedSpace.somePath w₀ (pt p)) =
      hpr.liftPathQuotient p ⟨w₀, hw₀⟩ from Subsingleton.elim _ _, hpr.map_liftPathQuotient]
    exact Path.Homotopic.Quotient.cast_cast _ _ _ _ _
  have hlabel : ∀ {W : Set M} {V : Type _} {act : FundamentalGroup M x₀ → V → V}
      (L : Labelling act W) {x : M} (hx : x ∈ W) (p : Quotient x₀ x),
      L.toFun (pr (pt p)) (by rw [hpt]; exact hx) (cls (pt p)) = L.toFun x hx p := by
    intro W V act L x hx p
    rw [hcls]
    generalize hpt p = h
    generalize pr (pt p) = y at h ⊢
    subst h
    simp
  have hmove : ∀ {a b : E} (Γ : Path a b),
      cls b = (cls a).trans (qmk (Γ.map hpr.continuous)) := fun {a b} Γ => by
    show ((qmk (PathConnectedSpace.somePath w₀ b)).map _).cast _ _ = _
    rw [show qmk (PathConnectedSpace.somePath w₀ b) =
      (qmk (PathConnectedSpace.somePath w₀ a)).trans (qmk Γ) from Subsingleton.elim _ _]
    simp only [cls, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun u => by simp [Path.trans_apply]))
  -- the collar over the piece, as a map to the circle
  set Y := pr ⁻¹' range C.collar with hY
  have hYo : IsOpen Y := C.isOpenEmbedding.isOpen_range.preimage hpr.continuous
  let On : E → Prop := fun w =>
    ∃ h : pr w ∈ range C.collar, C.collarLabelling.toFun _ h (cls w) = e₁
  let θ : E → Circle := fun w =>
    if h : On w then Circle.exp (angle (C.coord ⟨pr w, h.1⟩).2) else 1
  set K := C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1) with hK
  have hKc : IsClosed K := by
    have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
    exact ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  have hoff : ∀ w ∈ (pr ⁻¹' K)ᶜ, θ w = 1 := fun w hw => by
    by_cases h : On w
    · simp only [θ, dif_pos h]
      refine exp_angle_eq_one (not_lt.1 fun hlt => hw ⟨C.coord ⟨pr w, h.1⟩,
        ⟨mem_univ _, abs_le.1 hlt.le⟩, C.collar_coord _⟩)
    · simp only [θ, dif_neg h]
  have hθc : Continuous θ := continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w ∈ Y
    · have := hlpc
      obtain ⟨U, ⟨hU, hwU, hUc⟩, hUY⟩ :=
        (isOpen_isPathConnected_basis w).mem_iff.1 (hYo.mem_nhds hw)
      have hon : ∀ v ∈ U, (On v ↔ On w) := fun v hv => by
        have hj := hUc.joinedIn w hwU v hv
        have h := C.collarLabelling (x₀ := x₀).map_path (pr w) (pr v) (hUY hwU) (hUY hv) (cls w)
          (hj.somePath.map hpr.continuous) fun u => hUY (hj.somePath_mem u)
        rw [← hmove] at h
        exact ⟨fun ⟨_, h'⟩ => ⟨hUY hwU, h ▸ h'⟩, fun ⟨_, h'⟩ => ⟨hUY hv, h.trans h'⟩⟩
      refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hwU)
      by_cases h : On w
      · rw [continuousOn_iff_continuous_domRestrict]
        refine (show Continuous fun v : U =>
          Circle.exp (angle (C.coord ⟨pr v, hUY v.2⟩).2) from ?_).congr fun v => ?_
        · have := C.continuous_coord.comp
            (Continuous.subtype_mk (hpr.continuous.comp continuous_subtype_val)
              fun v : U => hUY v.2)
          unfold angle
          fun_prop
        · simp only [Set.domRestrict, θ, dif_pos ((hon v v.2).2 h)]
      · exact continuousOn_const.congr fun v hv => dif_neg fun h' => h ((hon v hv).1 h')
    · exact continuousAt_const.congr (eventuallyEq_of_mem
        ((hKc.preimage hpr.continuous).isOpen_compl.mem_nhds fun h =>
          hw (image_subset_range _ _ h)) hoff).symm
  obtain ⟨ℓ₀, hℓ₀⟩ := Circle.exp_surjective (θ w₀)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨θ, hθc⟩ w₀ ℓ₀ hℓ₀
  have hLθ : ∀ w, Circle.exp (L w) = θ w := congrFun hL
  -- a base point of the piece
  obtain ⟨s₁, hs₁, p₁, rfl⟩ := e₁.exists_of
  set a := L (pt p₁) with ha
  have hne : ∀ w, pr w ∉ C.surface → θ w ≠ Circle.exp π := fun w hw h => by
    by_cases hon : On w
    · simp only [θ, dif_pos hon] at h
      rw [exp_angle_eq_exp_pi_iff] at h
      have hmem := (C.collar_mem_surface_iff (s := (C.coord ⟨pr w, hon.1⟩).1)).2 h
      rw [Prod.mk.eta, C.collar_coord] at hmem
      exact hw hmem
    · simp only [θ, dif_neg hon] at h
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h.symm
      have : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; nlinarith [Real.pi_pos]
      exact absurd (show 2 * k = 1 by exact_mod_cast this) (by omega)
  have hθa : Circle.exp a = Circle.exp π := by
    rw [ha, hLθ]
    have h : On (pt p₁) := ⟨by rw [hpt]; exact C.surface_subset_range hs₁, by
      rw [hlabel C.collarLabelling (C.surface_subset_range hs₁)]
      show C.edgeAt _ = _
      have e : C.coord ⟨s₁, C.surface_subset_range hs₁⟩ = (⟨s₁, hs₁⟩, 0) :=
        C.isOpenEmbedding.injective ((C.collar_coord _).trans (C.collar_zero ⟨s₁, hs₁⟩).symm)
      exact C.edgeAt_of_mem e _ p₁⟩
    simp only [θ, dif_pos h]
    rw [exp_angle_eq_exp_pi_iff, ← C.collar_mem_surface_iff (s := (C.coord ⟨_, h.1⟩).1)]
    show C.collar (C.coord _) ∈ _
    rw [C.collar_coord]
    show pr (pt p₁) ∈ C.surface
    rw [hpt]
    exact hs₁
  -- the function
  have hstep : ∀ {x y : M} (p : Quotient x₀ x) (η : Path x y) (hη : ∀ u, η u ∈ C.surfaceᶜ),
      a < L (pt p) → a < L (pt (p.trans (qmk η))) := fun {x y} p η hη h => by
    have hη0 : η 0 = pr (pt p) := η.source.trans (hpt p).symm
    let Γ := hpr.liftPath η (pt p) hη0
    have hΓ : ∀ u, pr (Γ u) = η u := congrFun (hpr.liftPath_lifts _ _ _)
    have h1 : Γ 1 = pt (p.trans (qmk η)) := by
      show _ = ((hpr.monodromy (p.trans (qmk η)) ⟨w₀, hw₀⟩ : pr ⁻¹' {y}) : E)
      rw [hpr.monodromy_trans_apply]
      rfl
    have h0 : Γ 0 = pt p := hpr.liftPath_zero _ _ _
    by_contra hle
    have hr : a ∈ range fun u => L (Γ u) :=
      (isPreconnected_range (L.continuous.comp Γ.continuous)).ordConnected.out
        (mem_range_self 1) (mem_range_self 0)
        ⟨by rw [Function.comp_apply, h1]; exact not_lt.1 hle,
          by rw [Function.comp_apply, h0]; exact h.le⟩
    obtain ⟨u, hu : L (Γ u) = a⟩ := hr
    exact hne (Γ u) (hΓ u ▸ hη u) (by rw [← hLθ, hu, hθa])
  let f : Piece x₀ C.surfaceᶜ → Prop := _root_.Quotient.lift
    (fun q => a < L (pt q.2)) fun q r ⟨η, hη⟩ => propext ⟨fun h => by
      rw [hη]; exact hstep q.2 _ (fun u => (η u).2) h, fun h => by
      have hr : q.2 = r.2.trans (qmk (η.symm.map continuous_subtype_val)) := by
        rw [hη, show η.symm.map continuous_subtype_val =
            (η.map continuous_subtype_val).symm from Path.ext rfl,
          Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl]
      rw [hr]; exact hstep r.2 _ (fun u => (η.symm u).2) h⟩
  -- along a fibre of a piece
  have hfib : ∀ {x : M} (hx : x ∈ C.surface) (p : Quotient x₀ x) (b : ℝ),
      L (pt (p.trans (C.out ⟨x, hx⟩ b))) - L (pt p) =
        if Piece.of hx p = Piece.of hs₁ p₁ then angle b - angle 0 else 0 := fun {x} hx p b => by
    let η : Path x (C.collar (⟨x, hx⟩, b)) :=
      (C.fibrePath ⟨x, hx⟩ 0 b).cast (C.collar_zero ⟨x, hx⟩).symm rfl
    let Γ := hpr.liftPath η (pt p) (η.source.trans (hpt p).symm)
    have hΓ : ∀ u, pr (Γ u) = η u := congrFun (hpr.liftPath_lifts _ _ _)
    let Γ' : Path (pt p) (pt (p.trans (C.out ⟨x, hx⟩ b))) := ⟨Γ, hpr.liftPath_zero _ _ _, by
      show _ = ((hpr.monodromy (p.trans _) ⟨w₀, hw₀⟩ : pr ⁻¹' {_}) : E)
      rw [hpr.monodromy_trans_apply, C.out_eq]
      rfl⟩
    have hlab : ∀ u (hu : pr (Γ' u) ∈ range C.collar),
        C.collarLabelling.toFun _ hu (cls (Γ' u)) = Piece.of hx p := fun u hu => by
      have h0 : C.collarLabelling.toFun (pr (pt p)) ((hpt p).symm ▸ C.surface_subset_range hx)
          (cls (pt p)) = Piece.of hx p := by
        rw [hlabel C.collarLabelling (C.surface_subset_range hx)]
        exact C.edgeAt_of_mem (C.isOpenEmbedding.injective
          ((C.collar_coord _).trans (C.collar_zero ⟨x, hx⟩).symm)) _ p
      let Δ : Path (pt p) (Γ' u) := initialSegment Γ' u
      have hm := C.collarLabelling (x₀ := x₀).map_path (pr (pt p)) (pr (Γ' u))
        ((hpt p).symm ▸ C.surface_subset_range hx) hu (cls (pt p)) (Δ.map hpr.continuous)
        fun v => by
          obtain ⟨w, hw⟩ : ∃ w, Δ v = Γ' w := ⟨_, rfl⟩
          show pr (Δ v) ∈ range C.collar
          rw [hw, show pr (Γ' w) = η w from hΓ w]
          exact mem_range_self _
      rw [← hmove] at hm
      exact hm.trans h0
    let G : I → ℝ := fun u => if Piece.of hx p = Piece.of hs₁ p₁
      then angle (AffineMap.lineMap (0 : ℝ) b (u : ℝ)) else 0
    have hG : Continuous G := by
      simp only [G, angle, AffineMap.lineMap_apply_ring']
      split_ifs <;> fun_prop
    rw [lift_sub_eq L.continuous hLθ Γ' hG fun u => ?_]
    · simp only [G]
      split_ifs <;> simp
    have hco : pr (Γ' u) = C.collar (⟨x, hx⟩, AffineMap.lineMap (0 : ℝ) b (u : ℝ)) := hΓ u
    have hu : pr (Γ' u) ∈ range C.collar := hco ▸ mem_range_self _
    by_cases he : Piece.of hx p = Piece.of hs₁ p₁
    · have hon : On (Γ' u) := ⟨hu, (hlab u hu).trans he⟩
      simp only [θ, G, dif_pos hon, if_pos he]
      rw [C.isOpenEmbedding.injective ((C.collar_coord ⟨_, hon.1⟩).trans hco)]
    · have hon : ¬ On (Γ' u) := fun ⟨h1, h2⟩ => he ((hlab u h1).symm.trans h2)
      simp only [θ, G, dif_neg hon, if_neg he, Circle.exp_zero]
  refine ⟨f, ?_, ?_, fun e he => ?_⟩
  · show ¬ a < L (pt (p₁.trans (C.out ⟨s₁, hs₁⟩ (-1))))
    have := hfib hs₁ p₁ (-1)
    rw [if_pos rfl] at this
    have h1 : angle (-1) - angle 0 = -π := by simp [angle]
    rw [h1] at this
    linarith [Real.pi_pos]
  · show a < L (pt (p₁.trans (C.out ⟨s₁, hs₁⟩ 1)))
    have := hfib hs₁ p₁ 1
    rw [if_pos rfl] at this
    have h1 : angle 1 - angle 0 = π := by simp [angle]; ring
    rw [h1] at this
    linarith [Real.pi_pos]
  · obtain ⟨x, hx, p, rfl⟩ := e.exists_of
    show a < L (pt (p.trans (C.out ⟨x, hx⟩ (-1)))) ↔ a < L (pt (p.trans (C.out ⟨x, hx⟩ 1)))
    have h1 := hfib hx p (-1)
    have h2 := hfib hx p 1
    rw [if_neg he] at h1 h2
    rw [show L (pt (p.trans (C.out ⟨x, hx⟩ (-1)))) = L (pt p) by linarith,
      show L (pt (p.trans (C.out ⟨x, hx⟩ 1))) = L (pt p) by linarith]

end Canon.TwoSidedCut

end
