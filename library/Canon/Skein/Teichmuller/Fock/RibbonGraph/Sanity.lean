import Canon.Skein.Teichmuller.Fock.RibbonGraph
import Canon.Models.ThetaDrawing
import Canon.CombinatorialMap.Basic
import Canon.CombinatorialMap.Branching

noncomputable section

open Set unitInterval Filter Topology CombinatorialMap

namespace FockRibbonGraphSanity

/-- The empty fat graph. -/
abbrev emptyGraph : CombinatorialMap where
  H := Empty
  rot := 1
  opp := 1
  opp_opp h := h.elim
  opp_ne h := h.elim

/-- One edge `{0, 1}` between two univalent vertices. -/
abbrev segment : CombinatorialMap where
  H := Fin 2
  rot := 1
  opp := Equiv.swap 0 1
  opp_opp := by decide
  opp_ne := by decide

/-- The planar theta graph: vertices `0 → 1 → 2` and `3 → 5 → 4` (counterclockwise), edges
`{k, k + 3}`; three bigon faces (`facePerm_val`). An example of the kind considered in
Fock–Goncharov, p. 45. -/
abbrev thetaPlanar : CombinatorialMap where
  H := Fin 6
  rot := Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 4 * Equiv.swap 3 5
  opp := Equiv.addRight 3
  opp_opp := by decide
  opp_ne := by decide

/-- The surface of the empty fat graph is empty. -/
theorem surface_emptyGraph : IsEmpty emptyGraph.surface :=
  ⟨fun x => Quot.inductionOn x fun p => p.1.elim⟩

/-- The two halves of an edge are glued along the graph with reversed parameters. -/
theorem stripPoint_opp (Γ : CombinatorialMap) (h : Γ.H) (x : I) :
    Γ.stripPoint h x 0 = Γ.stripPoint (Γ.opp h) (σ x) 0 :=
  Quot.sound (.edge h x)

/-- Consecutive strips of a face are glued along their sides (the annulus of the face). -/
theorem stripPoint_facePerm (Γ : CombinatorialMap) (h : Γ.H) (y : Ico (0 : ℝ) 1) :
    Γ.stripPoint h 1 y = Γ.stripPoint (Γ.facePerm h) 0 y :=
  Quot.sound (.face h y)

/-- Points inside a strip (off the graph and off the sides) are glued to nothing else. -/
theorem stripPoint_eq_of_interior {Γ : CombinatorialMap} {h h' : Γ.H} {x x' : I}
    {y y' : Ico (0 : ℝ) 1} (hx : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) (hy : 0 < (y : ℝ))
    (he : Γ.stripPoint h x y = Γ.stripPoint h' x' y') : h = h' ∧ x = x' ∧ y = y' := by
  classical
  let f : (Σ _ : Γ.H, I × Ico (0 : ℝ) 1) → Option (Γ.H × I × Ico (0 : ℝ) 1) := fun p =>
    if 0 < (p.2.1 : ℝ) ∧ (p.2.1 : ℝ) < 1 ∧ 0 < (p.2.2 : ℝ) then some (p.1, p.2) else none
  have hf : ∀ a b, Γ.StripRel a b → f a = f b := by
    rintro _ _ (⟨h, x⟩ | ⟨h, y⟩) <;> simp [f]
  have := congrArg (Quot.lift f hf) he
  simp only [stripPoint, f, hx, hx1, hy, and_self, if_true] at this
  split_ifs at this with h2
  simpa using this

/-- A fat graph of the empty surface has no half-edges. -/
theorem isEmpty_H_of_empty (Γ : CombinatorialMap) (e : Γ.surface ≃ₜ PEmpty.{1}) : IsEmpty Γ.H :=
  ⟨fun h => (e (Γ.stripPoint h 0 0)).elim⟩

/-- The double dual is `Γ` conjugated by `opp`: `rot** = opp ∘ rot ∘ opp`. -/
theorem dual_dual_rot (Γ : CombinatorialMap) (h : Γ.H) :
    Γ.dual.dual.rot h = Γ.opp (Γ.rot (Γ.opp h)) :=
  Γ.opp.symm_apply_eq.2 (Γ.opp_opp _).symm

/-- The single face of the segment becomes a vertex carrying a loop in the dual. -/
theorem segment_dual_rot : segment.dual.rot 0 = 1 := by decide

/-- There are `n!` markings of a fat graph with `n` edges. -/
theorem card_marking (Γ : CombinatorialMap) : Nat.card Γ.Marking = (Nat.card Γ.Edge).factorial := by
  classical
  have : Finite Γ.Edge := Quotient.finite _
  have := Fintype.ofFinite Γ.Edge
  rw [Nat.card_eq_fintype_card, Fintype.card_equiv (Finite.equivFin _), Nat.card_eq_fintype_card]

/-- The segment has exactly one marking (one edge, two half-edges). -/
theorem card_marking_segment : Nat.card segment.Marking = 1 := by
  have : Nat.card segment.Edge = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Quotient.inductionOn₂ a b fun x y => ?_⟩,
      ⟨segment.edge 0⟩⟩
    refine Quotient.sound ?_
    fin_cases x <;> fin_cases y
    exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, by decide⟩, ⟨1, by decide⟩,
      Equiv.Perm.SameCycle.refl _ _]
  rw [card_marking, this]
  rfl

/-- The edge `{k, k + 3}` of the theta graph, as `k mod 3`. -/
def thetaEdgeIndex : thetaPlanar.Edge → Fin 3 :=
  Quotient.lift (fun h : Fin 6 => (⟨h % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3)) (by
    have : ∀ h h' : Fin 6, thetaPlanar.opp.SameCycle h h' →
        (⟨h % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = ⟨h' % 3, Nat.mod_lt _ (by norm_num)⟩ := by
      decide
    exact this)

theorem thetaEdgeIndex_injective : Function.Injective thetaEdgeIndex := by
  have key : ∀ h h' : Fin 6, (⟨h % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) =
      ⟨h' % 3, Nat.mod_lt _ (by norm_num)⟩ → thetaPlanar.opp.SameCycle h h' := by decide
  intro e e'
  induction e using Quotient.inductionOn
  induction e' using Quotient.inductionOn
  exact fun h => Quotient.sound (key _ _ h)

/-- The inserted triangle bounds a face of `Γ̃`, traversed in the rotation order of the old
vertex. -/
theorem triangleRefine_facePerm_inner (Γ : CombinatorialMap) (h : Γ.H) :
    Γ.triangleRefine.facePerm (h, 1) = (Γ.rot h, 1) := by
  show (Equiv.prodCongrRight fun _ => Equiv.addRight (1 : Fin 3)).symm (Γ.rot h, 2) = (Γ.rot h, 1)
  simp only [Equiv.prodCongrRight_symm, Equiv.prodCongrRight_apply, Function.comp_apply,
    Equiv.addRight_symm, Equiv.coe_addRight, Prod.mk.injEq, true_and]
  decide

/-- Every face of `Γ` survives in `Γ̃`, each old corner replaced by a triangle side. -/
theorem triangleRefine_facePerm_outer (Γ : CombinatorialMap) (h : Γ.H) :
    Γ.triangleRefine.facePerm (Γ.triangleRefine.facePerm (h, 0)) = (Γ.facePerm h, 0) := by
  show (Equiv.prodCongrRight fun _ => Equiv.addRight (1 : Fin 3)).symm (Γ.rot.symm (Γ.opp h), 1) =
    (Γ.rot.symm (Γ.opp h), 0)
  simp

/-- The clockwise arrow from the new vertex on `rot h` ends at the new vertex on `h`. -/
theorem triangleArrow_head (Γ : CombinatorialMap) (h : Γ.H) :
    Γ.triangleRefine.opp (Γ.triangleArrow h) = (h, 1) := by
  show (Γ.rot.symm (Γ.rot h), (1 : Fin 3)) = (h, 1)
  simp

/-- Near `‖z‖ = r`, `0 ≤ r < 1`, there are points of the model: the hole is approached. -/
theorem neBot_comap_holeModel {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (comap (fun z : RiemannSurface.holeModel r => ‖(z : ℂ)‖) (𝓝 r)).NeBot := by
  rw [comap_neBot_iff]
  intro t ht
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ht
  have hδ : 0 < min (ε / 2) ((1 - r) / 2) := lt_min (by linarith) (by linarith)
  have hn : ‖((r + min (ε / 2) ((1 - r) / 2) : ℝ) : ℂ)‖ = r + min (ε / 2) ((1 - r) / 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine ⟨⟨((r + min (ε / 2) ((1 - r) / 2) : ℝ) : ℂ), ?_⟩, hball ?_⟩
  · simp only [RiemannSurface.holeModel]
    constructor
    · linarith
    · linarith [min_le_right (ε / 2) ((1 - r) / 2)]
  · rw [Metric.mem_ball, Real.dist_eq, hn]
    rw [abs_of_pos (by linarith)]
    linarith [min_le_left (ε / 2) ((1 - r) / 2)]

/-- A compact space has no holes: no open set is the vicinity of a hole of any type. -/
theorem not_isHoleNbhd_of_compact {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X]
    [CompactSpace X] (r : Ico (0 : ℝ) 1) (U : TopologicalSpace.Opens X) :
    ¬ RiemannSurface.IsHoleNbhd r U := fun ⟨_, hφ⟩ => by
  have := neBot_comap_holeModel r.2.1 r.2.2
  exact (hφ.neBot).ne Filter.cocompact_eq_bot

/-- The punctured unit disc in `ℂ` is not the vicinity of a puncture of `ℂ` (`0 ∈ ℂ` fills it). -/
theorem not_isPunctureNbhd_puncturedDisc :
    ¬ RiemannSurface.IsPunctureNbhd (X := ℂ) (RiemannSurface.holeModel 0) := fun ⟨φ, hφ⟩ => by
  have := neBot_comap_holeModel (r := ((0 : Ico (0 : ℝ) 1) : ℝ)) (le_refl 0) zero_lt_one
  obtain ⟨z, hz⟩ := (hφ.eventually_mem (isCompact_closedBall (0 : ℂ) 1).compl_mem_cocompact).exists
  obtain ⟨-, hlt⟩ : 0 < ‖((φ.toEquiv.symm z : _) : ℂ)‖ ∧ ‖((φ.toEquiv.symm z : _) : ℂ)‖ < 1 :=
    (φ.toEquiv.symm z).2
  exact hz (mem_closedBall_zero_iff.2 hlt.le)

/-- In the model `X = {r < |z| < 1}` itself, the whole space is the vicinity of a hole of type
`r`: `|z| → r` leaves every compact subset of `X`. -/
theorem isHoleNbhd_top_holeModel (r : Ico (0 : ℝ) 1) :
    RiemannSurface.IsHoleNbhd (X := RiemannSurface.holeModel r) r ⊤ := by
  let φ : RiemannSurface.Biholomorph (⊤ : TopologicalSpace.Opens (RiemannSurface.holeModel r))
      (RiemannSurface.holeModel r) :=
    { toFun := Subtype.val
      invFun := fun z => ⟨z, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      mdifferentiable_toFun := (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
      mdifferentiable_invFun := fun z =>
        ((ContMDiffAt.subtypeVal_comp_iff ⊤ (fun z => ⟨z, trivial⟩) z).1
          contMDiffAt_id).mdifferentiableAt (by simp) }
  refine ⟨φ, Filter.hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Filter.Eventually.of_forall fun _ => Set.notMem_empty _
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne
    (continuous_norm.comp continuous_subtype_val).continuousOn
  filter_upwards [preimage_mem_comap (Iio_mem_nhds z₀.2.1)] with z hz hzK
  have h1 : ‖(z₀ : ℂ)‖ ≤ ‖(z : ℂ)‖ := hmin hzK
  exact not_le.2 hz h1

/-- The punctured unit disc is the vicinity of a puncture of itself (a puncture that is not
filled in, unlike in `ℂ`). -/
theorem isPunctureNbhd_puncturedDisc :
    RiemannSurface.IsPunctureNbhd (X := RiemannSurface.holeModel 0) ⊤ :=
  isHoleNbhd_top_holeModel 0

/-- The annulus `{1/2 < |z| < 1}` is the vicinity of an annular hole of type `1/2` of itself. -/
theorem isHoleNbhd_annulus :
    RiemannSurface.IsHoleNbhd (X := RiemannSurface.holeModel (1 / 2))
      ⟨1 / 2, by norm_num, by norm_num⟩ ⊤ :=
  isHoleNbhd_top_holeModel _

/-- The empty graph has no edges. -/
instance isEmpty_emptyGraph_edge : IsEmpty emptyGraph.Edge :=
  ⟨fun e => Quotient.inductionOn e fun h => h.elim⟩

section ThetaModel

open Real ThetaDrawing

/-- The other half of each half-edge of the theta graph, as a table. -/
theorem opp_val : ∀ h : Fin 6, thetaPlanar.opp h = ![3, 4, 5, 0, 1, 2] h := by decide

/-- The source's first assertion about `thetaPlanar`, its faces: the face permutation, given as a
table (three bigons, `face_pair`). Chekhov–Fock, §2, p. 2. -/
theorem facePerm_val : ∀ h : Fin 6, thetaPlanar.facePerm h = ![4, 5, 3, 2, 0, 1] h := by
  decide

/-- The two halves of an edge are drawn along the same curve, in opposite directions. -/
theorem bnd_opp (h : Fin 6) (x : ℝ) : bnd (thetaPlanar.opp h) (1 - x) = bnd h x := by
  rw [opp_val]
  fin_cases h <;> simp [bnd, rev, edgeOf]

/-- Consecutive strips of a face are drawn meeting along their common side. -/
theorem gmap_face (h : Fin 6) (y : ℝ) : gmap h 1 y = gmap (thetaPlanar.facePerm h) 0 y := by
  rw [facePerm_val]
  fin_cases h <;>
    simp [gmap, bnd, rev, edgeOf, face, beta, bRe_zero, bRe_one, bIm_zero, bIm_one] <;> norm_num

/-- The strip maps glue to a map on the surface. -/
def gfun (p : Σ _ : thetaPlanar.H, I × Ico (0 : ℝ) 1) : ℂ := gmap p.1 p.2.1 p.2.2

/-- The strip maps agree on the points that the gluing of the surface identifies. -/
theorem gfun_compat : ∀ a b, thetaPlanar.StripRel a b → gfun a = gfun b := by
  rintro _ _ (⟨h, x⟩ | ⟨h, y⟩)
  · simp only [gfun, gmap, Set.Ico.coe_zero, pt_zero, coe_symm_eq]
    exact (bnd_opp h x).symm
  · exact gmap_face h y

/-- The surface of the theta graph drawn in `ℂ`. -/
def fsurf : thetaPlanar.surface → ℂ := Quot.lift gfun gfun_compat

/-- The real part of the outer edges is continuous. -/
theorem continuous_bRe : Continuous bRe := by unfold bRe; fun_prop

/-- The height of the upper edge is continuous. -/
theorem continuous_bIm : Continuous bIm := by unfold bIm; fun_prop

/-- Each drawn edge is a continuous curve. -/
theorem continuous_beta (k : Fin 3) : Continuous (beta k) := by
  have := continuous_bRe
  have := continuous_bIm
  have h0 : Continuous fun x => (bRe x : ℂ) + bIm x * Complex.I := by fun_prop
  have h1 : Continuous fun x => (bRe x : ℂ) - bIm x * Complex.I := by fun_prop
  have h2 : Continuous fun x : ℝ => ((2 * x - 1 : ℝ) : ℂ) := by fun_prop
  fin_cases k
  exacts [h0, h1, h2]

/-- The graph side of each strip is drawn continuously. -/
theorem continuous_bnd (h : Fin 6) : Continuous (bnd h) := by
  unfold bnd rev
  by_cases hh : (h : ℕ) < 3
  · simp only [hh, if_true]; exact continuous_beta _
  · simp only [hh, if_false]; exact (continuous_beta _).comp (by fun_prop)

/-- The scaling of each face is continuous in the depth. -/
theorem continuous_scale (F : Fin 3) : Continuous (scale F) := by
  have h0 : Continuous fun y : ℝ => 1 + y := by fun_prop
  have h1 : Continuous fun y : ℝ => 1 - y := by fun_prop
  fin_cases F
  exacts [h0, h1, h1]

/-- The drawing of the surface in `ℂ` is continuous. -/
theorem continuous_fsurf : Continuous fsurf := by
  refine continuous_quot_lift gfun_compat (continuous_sigma fun h => ?_)
  have hb := continuous_bnd h
  have hs := continuous_scale (face h)
  show Continuous fun p : I × Ico (0 : ℝ) 1 => pt (face h) p.2 (bnd h p.1)
  unfold pt
  fun_prop

/-- The point `x` of `[0, 1]` read along the half-edge `h`. -/
def revI (h : Fin 6) (x : I) : I := if (h : ℕ) < 3 then x else σ x

/-- Reading along a half-edge in `[0, 1]` agrees with reading it in `ℝ`. -/
theorem coe_revI (h : Fin 6) (x : I) : (revI h x : ℝ) = rev h x := by
  unfold revI rev; split_ifs <;> simp

/-- The representative `0, 1, 2` of each edge. -/
def nrm : Fin 6 → Fin 6 := ![0, 1, 2, 0, 1, 2]

/-- Half-edges of the same drawn edge have the same representative. -/
theorem nrm_eq : ∀ h h' : Fin 6, edgeOf h = edgeOf h' → nrm h = nrm h' := by decide

/-- A half-edge is determined by its face and its edge. -/
theorem eq_of_face_edge : ∀ h h' : Fin 6, face h = face h' → edgeOf h = edgeOf h' → h = h' := by
  decide

/-- Each face is a bigon: its two half-edges follow each other, one on each side. -/
theorem face_pair : ∀ h h' : Fin 6, face h = face h' → h ≠ h' → thetaPlanar.facePerm h = h' ∧
    thetaPlanar.facePerm h' = h ∧ ((h : ℕ) < 3 ↔ ¬(h' : ℕ) < 3) := by decide

/-- The half-edges `0, 1, 2` are their own representatives. -/
theorem nrm_self : ∀ h : Fin 6, (h : ℕ) < 3 → nrm h = h := by decide

/-- The half-edges `3, 4, 5` are the other halves of their representatives. -/
theorem opp_nrm : ∀ h : Fin 6, ¬(h : ℕ) < 3 → thetaPlanar.opp h = nrm h := by decide

/-- The representatives are among `0, 1, 2`. -/
theorem nrm_lt : ∀ h : Fin 6, (nrm h : ℕ) < 3 := by decide

/-- A half-edge below `3` is `0`, `1` or `2`. -/
theorem lt_three : ∀ k : Fin 6, (k : ℕ) < 3 → k = 0 ∨ k = 1 ∨ k = 2 := by decide

/-- A point of the graph is a point of the representative half-edge of its edge. -/
theorem stripPoint_nrm (h : Fin 6) (x : I) :
    thetaPlanar.stripPoint h x 0 = thetaPlanar.stripPoint (nrm h) (revI h x) 0 := by
  by_cases hh : (h : ℕ) < 3
  · rw [nrm_self h hh, revI, if_pos hh]
  · rw [revI, if_neg hh, ← opp_nrm h hh]
    exact stripPoint_opp thetaPlanar h x

/-- The gluing of the two halves of an edge, with named ends. -/
theorem sp_opp {h h₂ : Fin 6} {x x₂ : I} (hh : thetaPlanar.opp h = h₂) (hx : σ x = x₂) :
    thetaPlanar.stripPoint h x 0 = thetaPlanar.stripPoint h₂ x₂ 0 :=
  hh ▸ hx ▸ stripPoint_opp thetaPlanar h x

/-- The gluing of consecutive strips of a face, with named ends. -/
theorem sp_face {h h₂ : Fin 6} (hh : thetaPlanar.facePerm h = h₂) (y : Ico (0 : ℝ) 1) :
    thetaPlanar.stripPoint h 1 y = thetaPlanar.stripPoint h₂ 0 y :=
  hh ▸ stripPoint_facePerm thetaPlanar h y

/-- The vertex `-1`. -/
theorem vertexA (k : Fin 6) (hk : (k : ℕ) < 3) :
    thetaPlanar.stripPoint k 0 0 = thetaPlanar.stripPoint 0 0 0 := by
  have e1 : thetaPlanar.stripPoint 0 0 0 = thetaPlanar.stripPoint 3 1 0 :=
    sp_opp (by decide) symm_zero
  have e2 : thetaPlanar.stripPoint 3 1 0 = thetaPlanar.stripPoint 2 0 0 := sp_face (by decide) 0
  have e3 : thetaPlanar.stripPoint 2 0 0 = thetaPlanar.stripPoint 5 1 0 :=
    sp_opp (by decide) symm_zero
  have e4 : thetaPlanar.stripPoint 5 1 0 = thetaPlanar.stripPoint 1 0 0 := sp_face (by decide) 0
  rcases lt_three k hk with rfl | rfl | rfl
  · rfl
  · rw [← e4, ← e3, ← e2, ← e1]
  · rw [← e2, ← e1]

/-- The vertex `1`. -/
theorem vertexB (k : Fin 6) (hk : (k : ℕ) < 3) :
    thetaPlanar.stripPoint k 1 0 = thetaPlanar.stripPoint 0 1 0 := by
  have e1 : thetaPlanar.stripPoint 0 1 0 = thetaPlanar.stripPoint 4 0 0 := sp_face (by decide) 0
  have e2 : thetaPlanar.stripPoint 4 0 0 = thetaPlanar.stripPoint 1 1 0 :=
    sp_opp (by decide) symm_zero
  have e3 : thetaPlanar.stripPoint 1 1 0 = thetaPlanar.stripPoint 5 0 0 := sp_face (by decide) 0
  have e4 : thetaPlanar.stripPoint 5 0 0 = thetaPlanar.stripPoint 2 1 0 :=
    sp_opp (by decide) symm_zero
  rcases lt_three k hk with rfl | rfl | rfl
  · rfl
  · rw [e1, e2]
  · rw [e1, e2, e3, e4]

/-- Two strip points drawn at the same place of `ℂ` are glued in the surface. -/
theorem strip_eq (h h' : Fin 6) (x x' : I) (y : Ico (0 : ℝ) 1) (hr : rev h x = rev h' x')
    (he : edgeOf h = edgeOf h' ∨ rev h x = 0 ∨ rev h x = 1) (hf : face h = face h' ∨ (y : ℝ) = 0) :
    thetaPlanar.stripPoint h x y = thetaPlanar.stripPoint h' x' y := by
  by_cases hy : (y : ℝ) = 0
  · obtain rfl : y = 0 := Subtype.ext hy
    rw [stripPoint_nrm h, stripPoint_nrm h']
    have hrr : revI h x = revI h' x' := Subtype.ext (by rw [coe_revI, coe_revI, hr])
    have hn := nrm_lt
    rcases he with he | he | he
    · rw [nrm_eq h h' he, hrr]
    · have h0 : revI h x = 0 := Subtype.ext (by rw [coe_revI, he]; rfl)
      rw [← hrr, h0, vertexA _ (hn h), vertexA _ (hn h')]
    · have h1 : revI h x = 1 := Subtype.ext (by rw [coe_revI, he]; rfl)
      rw [← hrr, h1, vertexB _ (hn h), vertexB _ (hn h')]
  · have hf : face h = face h' := hf.resolve_right hy
    by_cases hE : edgeOf h = edgeOf h'
    · obtain rfl := eq_of_face_edge h h' hf hE
      have : x = x' := Subtype.ext (by unfold rev at hr; split_ifs at hr <;> linarith)
      rw [this]
    · have hne : h ≠ h' := fun e => hE (e ▸ rfl)
      obtain ⟨k1, k2, k3⟩ := face_pair h h' hf hne
      have he' := he.resolve_left hE
      have hx : ((x : ℝ) = 0 ∧ (x' : ℝ) = 1) ∨ ((x : ℝ) = 1 ∧ (x' : ℝ) = 0) := by
        unfold rev at hr he'
        by_cases hh : (h : ℕ) < 3
        · have hh' := k3.1 hh
          rw [if_pos hh, if_neg hh'] at hr
          rw [if_pos hh] at he'
          rcases he' with e | e
          · left; constructor <;> linarith
          · right; constructor <;> linarith
        · have hh' : (h' : ℕ) < 3 := by_contra fun c => hh (k3.2 c)
          rw [if_neg hh, if_pos hh'] at hr
          rw [if_neg hh] at he'
          rcases he' with e | e
          · right; constructor <;> linarith
          · left; constructor <;> linarith
      rcases hx with ⟨e, e'⟩ | ⟨e, e'⟩
      · obtain rfl : x = 0 := Subtype.ext e
        obtain rfl : x' = 1 := Subtype.ext e'
        exact (sp_face k2 y).symm
      · obtain rfl : x = 1 := Subtype.ext e
        obtain rfl : x' = 0 := Subtype.ext e'
        exact sp_face k1 y

/-- The drawing of the surface in `ℂ` is injective. -/
theorem fsurf_injective : Function.Injective fsurf := by
  rintro ⟨⟨h, x, y⟩⟩ ⟨⟨h', x', y'⟩⟩ hxy
  change pt (face h) y (bnd h x) = pt (face h') y' (bnd h' x') at hxy
  obtain ⟨ey, eb, ef⟩ := pt_eq y.2.1 y.2.2 y'.2.1 y'.2.2 (onBox_bnd h x.2.1 x.2.2)
    (onBox_bnd h' x'.2.1 x'.2.2) hxy
  obtain rfl : y = y' := Subtype.ext ey
  obtain ⟨r0, r1⟩ := rev_mem (h := h) x.2.1 x.2.2
  obtain ⟨r0', r1'⟩ := rev_mem (h := h') x'.2.1 x'.2.2
  obtain ⟨er, ee⟩ := beta_eq r0 r1 r0' r1' eb
  exact strip_eq h h' x x' y er ee ef

/-- The strip maps in the middle third of each strip, in coordinates. -/
theorem gmap_mid (h : Fin 6) {x : ℝ} (y : ℝ) (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) :
    (gmap h x y).re = ![(1 + y) * (6 * x - 3), (1 - y) * (6 * x - 3), (1 - y) * (2 * x - 1),
      (1 - y) * (3 - 6 * x), (1 + y) * (3 - 6 * x), (1 - y) * (1 - 2 * x)] h ∧
    (gmap h x y).im = ![1 + y, -1 / 2 - (1 - y) / 2, 1 / 2 - (1 - y) / 2, 1 / 2 + (1 - y) / 2,
      -(1 + y), -1 / 2 + (1 - y) / 2] h := by
  have r1 := bRe_mid h1 h2
  have i1 := bIm_mid h1 h2
  have r2 := bRe_mid (x := 1 - x) (by linarith) (by linarith)
  have i2 := bIm_mid (x := 1 - x) (by linarith) (by linarith)
  fin_cases h <;> refine ⟨?_, ?_⟩ <;>
    simp [gmap, pt_re, pt_im, bnd, rev, edgeOf, face, scale, cIm, beta, r1, i1, r2, i2,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

/-- The strip chart of `h`, drawn in `ℂ`. -/
def chartC (h : Fin 6) (p : I × I) : ℂ := gmap h ((1 + p.1) / 3) ((1 + p.2) / 3)

/-- Each drawn strip chart is monotone in both coordinates, up to one common sign. -/
theorem chartC_mono (h : Fin 6) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    (∀ s s' t : I, (s : ℝ) < s' → ε * (chartC h (s, t)).re < ε * (chartC h (s', t)).re) ∧
    (∀ s s' t t' : I, (t : ℝ) < t' → ε * (chartC h (s, t)).im < ε * (chartC h (s', t')).im) := by
  have hm : ∀ s : I, 1 / 3 ≤ (1 + (s : ℝ)) / 3 ∧ (1 + (s : ℝ)) / 3 ≤ 2 / 3 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hre : ∀ s t : I, (chartC h (s, t)).re = _ := fun s t =>
    (gmap_mid h ((1 + (t : ℝ)) / 3) (hm s).1 (hm s).2).1
  have him : ∀ s t : I, (chartC h (s, t)).im = _ := fun s t =>
    (gmap_mid h ((1 + (t : ℝ)) / 3) (hm s).1 (hm s).2).2
  simp only [hre, him]
  have ht : ∀ t : I, 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := fun t => ⟨t.2.1, t.2.2⟩
  fin_cases h
  all_goals
    first
    | exact ⟨1, Or.inl rfl, fun s s' t hs => by simp; nlinarith [ht t, ht s, ht s'],
        fun s s' t t' hts => by simp; nlinarith [ht t, ht t']⟩
    | exact ⟨-1, Or.inr rfl, fun s s' t hs => by simp; nlinarith [ht t, ht s, ht s'],
        fun s s' t t' hts => by simp; nlinarith [ht t, ht t']⟩

/-- Each drawn strip chart is continuous. -/
theorem continuous_chartC (h : Fin 6) : Continuous (chartC h) := by
  have := continuous_bnd h
  have := continuous_scale (face h)
  unfold chartC gmap pt
  fun_prop

/-- Each drawn strip chart is injective and winds positively. -/
theorem chartC_ok (h : Fin 6) : Function.Injective (chartC h) ∧ WindsPos (chartC h) := by
  obtain ⟨ε, hε, hre, him⟩ := chartC_mono h
  exact ⟨mono_injective _ ε hre him, windsPos_of_mono _ (continuous_chartC h) ε hε hre him⟩

/-- The positive discs: embeddings whose image in `ℂ` winds positively. -/
def thetaDiscs : Set C(I × I, thetaPlanar.surface) := {φ | IsEmbedding φ ∧ WindsPos (fsurf ∘ φ)}

/-- The strip chart `(s, t) ↦ ((1 + s) / 3, (1 + t) / 3)` of `h`. -/
def chartMap (h : Fin 6) : C(I × I, thetaPlanar.surface) :=
  ⟨fun p => thetaPlanar.stripPoint h ⟨(1 + p.1) / 3, by linarith [p.1.2.1], by linarith [p.1.2.2]⟩
    ⟨(1 + p.2) / 3, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp (by fun_prop))⟩

/-- Each strip chart is a positive disc. -/
theorem chartMap_mem (h : Fin 6) : chartMap h ∈ thetaDiscs := by
  obtain ⟨hinj, hw⟩ := chartC_ok h
  refine ⟨IsEmbedding.of_comp (chartMap h).continuous continuous_fsurf ?_, hw⟩
  exact ((continuous_chartC h).isClosedEmbedding hinj).isEmbedding

/-- The unit interval is path connected. -/
local instance instPathConnectedIccTheta : PathConnectedSpace (Icc (0 : ℝ) 1) :=
  isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc 0 1).isPathConnected
    (nonempty_Icc.2 zero_le_one))

/-- The half-open interval `[0, 1)` is path connected. -/
local instance instPathConnectedIcoTheta : PathConnectedSpace (Ico (0 : ℝ) 1) :=
  isPathConnected_iff_pathConnectedSpace.1 ((convex_Ico 0 1).isPathConnected
    (nonempty_Ico.2 zero_lt_one))

/-- The orientation of the surface of the theta graph: the discs winding positively in `ℂ`. -/
def thetaOrientation : DiscOrientation thetaPlanar.surface where
  discs := thetaDiscs
  isEmbedding _ h := h.1
  isotopy_mem H hH h0 :=
    ⟨hH 1, windsPos_isotopy ((⟨fsurf, continuous_fsurf⟩ : C(_, ℂ)).comp H)
      (fun t => fsurf_injective.comp (hH t).injective) h0.2⟩
  covers x := by
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨h, a, b⟩ := p
      refine ⟨chartMap h, chartMap_mem h, ?_⟩
      have hc : Continuous fun q : I × Ico (0 : ℝ) 1 => thetaPlanar.stripPoint h q.1 q.2 :=
        continuous_quot_mk.comp (continuous_sigmaMk.comp continuous_id)
      exact (PathConnectedSpace.joined (a, b)
        (⟨(1 + ((0, 0) : I × I).1) / 3, by norm_num, by norm_num⟩,
          ⟨(1 + ((0, 0) : I × I).2) / 3, by norm_num, by norm_num⟩)).map hc
  swap_notMem φ h h' := not_windsPos_swap (fsurf_injective.comp h.1.injective) h.2 h'.2

/-- The planar theta graph is embedded in its own surface compatibly with the orientation drawn
in `ℂ`: the middle of each strip is a positive disc. -/
theorem thetaPlanar_isOrientedEmbedding :
    thetaPlanar.IsOrientedEmbedding thetaOrientation (Homeomorph.refl _) :=
  chartMap_mem

/-- The half-edges of the edge of `a` are `a` and `opp a`. -/
theorem edge_eq_iff (Γ : CombinatorialMap) (h a : Γ.H) :
    Γ.edge h = Γ.edge a ↔ h = a ∨ h = Γ.opp a := by
  constructor
  · intro he
    obtain ⟨n, -, hn⟩ := (Quotient.exact he : Γ.opp.SameCycle h a).exists_pow_eq'
    have : ∀ n : ℕ, (Γ.opp ^ n) h = h ∨ (Γ.opp ^ n) h = Γ.opp h := fun n => by
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        rcases ih with ih | ih <;> rw [ih]
        · exact Or.inr rfl
        · exact Or.inl (Γ.opp_opp h)
    rcases this n with h1 | h1 <;> rw [hn] at h1
    · exact Or.inl h1.symm
    · exact Or.inr (by rw [h1, Γ.opp_opp])
  · rintro (rfl | rfl)
    · rfl
    · exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _))

/-- The planar theta graph has three edges. -/
theorem card_thetaPlanar_edge : Nat.card thetaPlanar.Edge = 3 := by
  have hs : Function.Surjective thetaEdgeIndex := fun k => by
    refine ⟨thetaPlanar.edge (k.castLE (by norm_num)), ?_⟩
    fin_cases k <;> rfl
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨thetaEdgeIndex_injective, hs⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The theta graph with the cyclic order at the second vertex reversed: vertices `0 → 1 → 2` and
`3 → 4 → 5`, edges `{k, k + 3}`; one face. That its surface is the punctured torus is argued
informally (χ = −1) and not formalised here. Fock–Goncharov, p. 46. -/
abbrev thetaTorus : CombinatorialMap where
  H := Fin 6
  rot := Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 3 5 * Equiv.swap 3 4
  opp := Equiv.addRight 3
  opp_opp := by decide
  opp_ne := by decide

/-- The faces at the two cyclic orders: the theta graph `thetaTorus` has one face, a
single cycle through all six half-edges; the planar theta graph has three bigon faces. -/
theorem thetaTorus_one_face : (∀ h h' : Fin 6, thetaTorus.facePerm.SameCycle h h') ∧
    ∀ h : Fin 6, thetaPlanar.facePerm h ≠ h ∧
      thetaPlanar.facePerm (thetaPlanar.facePerm h) = h := by
  decide

/-- The mirror `1 ↔ 2, 4 ↔ 5` of the planar theta graph keeps the edges: it commutes
with `opp` and not with `rot`, so it is no isomorphism. -/
theorem thetaMirror_not_rot_comm :
    (∀ h : Fin 6, (![0, 2, 1, 3, 5, 4] : Fin 6 → Fin 6) (thetaPlanar.opp h) =
      thetaPlanar.opp (![0, 2, 1, 3, 5, 4] h)) ∧
    ∃ h : Fin 6, (![0, 2, 1, 3, 5, 4] : Fin 6 → Fin 6) (thetaPlanar.rot h) ≠
      thetaPlanar.rot (![0, 2, 1, 3, 5, 4] h) := by
  decide

end ThetaModel

/-- Every face of a fat graph is a closed path: the walk along the face of the half-edge `h`,
turning left at every vertex, is back at `h` after a positive number of steps. -/
theorem facePerm_closed (Γ : CombinatorialMap) (h : Γ.H) :
    ∃ n, 0 < n ∧ (Γ.facePerm ^ n) h = h :=
  ⟨orderOf Γ.facePerm, orderOf_pos _, by rw [pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩

open scoped Classical in
/-- The half-edges of a fat graph are the ends of its edges, two for each edge. -/
theorem card_H_eq_two_mul_card_edge (Γ : CombinatorialMap) :
    Fintype.card Γ.H = 2 * Nat.card Γ.Edge := by
  have hfib : ∀ e : Γ.Edge, Fintype.card {h : Γ.H // Γ.edge h = e} = 2 := fun e => by
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective e
    rw [Fintype.card_subtype]
    have hs : (Finset.univ.filter fun h : Γ.H => Γ.edge h = Γ.edge a) = {a, Γ.opp a} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact edge_eq_iff Γ h a
    exact hs ▸ Finset.card_pair (Γ.opp_ne a).symm
  have : Fintype Γ.Edge := Fintype.ofSurjective Γ.edge Quotient.mk_surjective
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv Γ.edge).symm, Fintype.card_sigma,
    Finset.sum_congr rfl fun e _ => hfib e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card, mul_comm]

/-- The fat graph `Γ` in the other form that the library has, a `CombinatorialMapB` on the same
darts: the rotation is `rot`, the two ends of an edge are exchanged by `opp`, and the vertices,
edges and faces are the cycles of `rot`, of `opp` and of `facePerm`. -/
def toMapB (Γ : CombinatorialMap) : CombinatorialMapB Γ.H
    (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) Γ.Edge
    (Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm)) where
  rot := Γ.rot
  flip := Γ.opp
  vert := Quotient.mk _
  edge := Γ.edge
  face := Quotient.mk _
  flip_flip := Γ.opp_opp
  flip_ne := Γ.opp_ne
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff d d' := eq_comm.trans (edge_eq_iff Γ d' d)
  face_eq_iff _ _ := Quotient.eq

/-- A `CombinatorialMapB` on a finite type of darts, read as a fat graph on the same darts. -/
def ofMapB {D V E F : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMapB D V E F) :
    CombinatorialMap where
  H := D
  rot := M.rot
  opp := M.flip
  opp_opp := M.flip_flip
  opp_ne := M.flip_ne

/-- The two forms of a fat graph are the same notion, first half: a fat graph is recovered from
its `CombinatorialMapB`. -/
theorem ofMapB_toMapB (Γ : CombinatorialMap) : ofMapB (toMapB Γ) = Γ := rfl

/-- The two forms of a fat graph are the same notion, second half: the vertices, edges and faces
that a `CombinatorialMapB` names are those of its fat graph. Two darts are at the same vertex when
they are in one cycle of `rot`, on the same edge when `edge` agrees, and on the same face when
they are in one cycle of `facePerm`. -/
theorem ofMapB_cells {D V E F : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMapB D V E F)
    (d d' : D) : (M.vert d = M.vert d' ↔ (ofMapB M).rot.SameCycle d d') ∧
      (M.edge d = M.edge d' ↔ (ofMapB M).edge d = (ofMapB M).edge d') ∧
      (M.face d = M.face d' ↔ (ofMapB M).facePerm.SameCycle d d') :=
  ⟨M.vert_eq_iff d d', (M.edge_eq_iff d d').trans
    (eq_comm.trans (edge_eq_iff (ofMapB M) d' d)).symm, M.face_eq_iff d d'⟩

/-- The dual fat graph is the dual of the other form: the same rotation and the same `opp`. -/
theorem toMapB_dual (Γ : CombinatorialMap) (h : Γ.H) :
    (toMapB Γ).dual.rot h = Γ.dual.rot h ∧ (toMapB Γ).dual.flip h = Γ.dual.opp h :=
  ⟨rfl, rfl⟩

/-- Counting cycles: a map onto `Fin k` that takes the same value exactly on the points of one
cycle of `p` shows that `p` has `k` cycles. -/
theorem card_cycles {α : Type} (p : Equiv.Perm α) {k : ℕ} (f : α → Fin k)
    (hf : Function.Surjective f) (h : ∀ a b, f a = f b ↔ p.SameCycle a b) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p)) = k := by
  have e : Quotient (Equiv.Perm.SameCycle.setoid p) ≃ Fin k :=
    Equiv.ofBijective (Quotient.lift f fun a b hab => (h a b).2 hab)
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b hab => Quotient.sound ((h a b).1 hab),
        fun i => (hf i).elim fun a ha => ⟨Quotient.mk _ a, ha⟩⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A dart reached by turning around a vertex, after crossing an edge or not, is reached by the
group that the rotation and the edge involution generate. -/
theorem exists_mem_closure {α : Type} (r o : Equiv.Perm α) (d d' : α)
    (h : ∃ i < 3, (r ^ i) d = d' ∨ (r ^ i) (o d) = d') :
    ∃ s ∈ Subgroup.closure {r, o}, s d = d' := by
  obtain ⟨i, -, h | h⟩ := h
  · exact ⟨r ^ i, Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) i, h⟩
  · exact ⟨r ^ i * o, Subgroup.mul_mem _
      (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) i)
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)), h⟩

/-- The planar theta graph lies on the sphere: in the other form it is a connected map of genus
`0`, with two vertices, three edges and three faces. -/
theorem toMapB_thetaPlanar_hasGenus : (toMapB thetaPlanar).HasGenus 0 := by
  have hV : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid thetaPlanar.rot)) = 2 :=
    card_cycles _ ![0, 0, 0, 1, 1, 1] (by decide) (by decide)
  have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid thetaPlanar.facePerm)) = 3 :=
    card_cycles _ ![0, 1, 2, 2, 0, 1] (by decide) (by decide)
  refine ⟨⟨(0 : Fin 6)⟩, fun d d' => exists_mem_closure _ _ d d' ?_, ?_⟩
  · revert d d'
    decide
  · rw [hV, card_thetaPlanar_edge, hF]
    norm_num

/-- The theta graph with the other cyclic order at one vertex lies on the torus: in the other
form it is a connected map of genus `1`, with two vertices, three edges and one face. -/
theorem toMapB_thetaTorus_hasGenus : (toMapB thetaTorus).HasGenus 1 := by
  have hV : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid thetaTorus.rot)) = 2 :=
    card_cycles _ ![0, 0, 0, 1, 1, 1] (by decide) (by decide)
  have hE : Nat.card thetaTorus.Edge = 3 :=
    card_cycles _ ![0, 1, 2, 0, 1, 2] (by decide) (by decide)
  have hF : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid thetaTorus.facePerm)) = 1 :=
    card_cycles _ ![0, 0, 0, 0, 0, 0] (by decide) (by decide)
  refine ⟨⟨(0 : Fin 6)⟩, fun d d' => exists_mem_closure _ _ d d' ?_, ?_⟩
  · revert d d'
    decide
  · rw [hV, hE, hF]
    norm_num

/-- The figure eight: one vertex of valence four carrying two loops `{0, 2}` and `{1, 3}`. -/
abbrev figureEight : CombinatorialMap where
  H := Fin 4
  rot := Equiv.addRight 1
  opp := Equiv.addRight 2
  opp_opp := by decide
  opp_ne := by decide

/-- Property. Going once round a face of the dual is going round a vertex of `Γ`, seen from the
other ends of its edges: the vertices of `Γ` are the faces of the dual. -/
theorem dual_facePerm (Γ : CombinatorialMap) (h : Γ.H) :
    Γ.dual.facePerm h = Γ.opp (Γ.rot (Γ.opp h)) :=
  dual_dual_rot Γ h

/-- Property. The dual of the dual is `Γ` again, by the map that exchanges the two ends of every
edge. -/
theorem exists_dual_dual_equiv (Γ : CombinatorialMap) :
    ∃ e : Γ.dual.dual.H ≃ Γ.H, (∀ h, e (Γ.dual.dual.rot h) = Γ.rot (e h)) ∧
      ∀ h, e (Γ.dual.dual.opp h) = Γ.opp (e h) :=
  ⟨Γ.opp, fun h => by rw [dual_dual_rot, Γ.opp_opp], fun _ => rfl⟩

/-- Property. A vertex of `Γ` with three half-edges becomes a triangle of the dual: three steps
round that face lead back. -/
theorem dual_facePerm_of_trivalent (Γ : CombinatorialMap) (h : Γ.H)
    (h3 : Γ.rot (Γ.rot (Γ.rot (Γ.opp h))) = Γ.opp h) :
    Γ.dual.facePerm (Γ.dual.facePerm (Γ.dual.facePerm h)) = h := by
  rw [dual_facePerm, dual_facePerm, dual_facePerm, Γ.opp_opp, Γ.opp_opp, h3, Γ.opp_opp]

/-- Property. The dual has as many faces as `Γ` has vertices. -/
theorem card_dual_faces (Γ : CombinatorialMap) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.dual.facePerm)) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.rot)) := by
  have h : Γ.dual.facePerm = Γ.opp * Γ.rot * Γ.opp⁻¹ := Equiv.ext fun h =>
    (dual_facePerm Γ h).trans (congrArg (fun x => Γ.opp (Γ.rot x))
      (Γ.opp.symm_apply_eq.2 (Γ.opp_opp h).symm).symm)
  refine Nat.card_congr (Quotient.congr Γ.opp.symm fun a b => ?_)
  rw [h]
  exact Equiv.Perm.sameCycle_conj

/-- Property. The dual graph lies on a surface of the same genus. -/
theorem toMapB_dual_hasGenus (Γ : CombinatorialMap) {g : ℕ} (h : (toMapB Γ).HasGenus g) :
    (toMapB Γ.dual).HasGenus g := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, fun d d' => ?_, ?_⟩
  · obtain ⟨s, hs, hd⟩ := h1 d d'
    refine ⟨s, (Subgroup.closure_le _).2 ?_ hs, hd⟩
    have ho : Γ.opp ∈ Subgroup.closure {Γ.dual.rot, Γ.opp} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    rintro s (rfl | rfl)
    · have hr : Γ.rot = Γ.opp * Γ.dual.rot⁻¹ := Equiv.ext fun x =>
        (Γ.opp.apply_symm_apply (Γ.rot x)).symm
      change Γ.rot ∈ Subgroup.closure {Γ.dual.rot, Γ.opp}
      rw [hr]
      exact Subgroup.mul_mem _ ho
        (Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)))
    · exact ho
  · rw [card_dual_faces]
    have : (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.dual.rot)) : ℤ) =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid Γ.facePerm)) := rfl
    rw [this]
    change _ - (Nat.card Γ.Edge : ℤ) + _ = _
    linarith

/-- Value. The dual of the planar theta graph is a triangle on the sphere: three vertices with two
half-edges each, three edges, and two faces with three sides each. -/
theorem thetaPlanar_dual :
    (∀ h : Fin 6, thetaPlanar.dual.rot h ≠ h ∧ thetaPlanar.dual.rot (thetaPlanar.dual.rot h) = h) ∧
      (∀ h : Fin 6, thetaPlanar.dual.facePerm h ≠ h ∧ thetaPlanar.dual.facePerm
        (thetaPlanar.dual.facePerm (thetaPlanar.dual.facePerm h)) = h) ∧
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid thetaPlanar.dual.rot)) = 3 ∧
      Nat.card thetaPlanar.dual.Edge = 3 ∧
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid thetaPlanar.dual.facePerm)) = 2 := by
  refine ⟨by decide, by decide, card_cycles _ ![0, 1, 2, 2, 0, 1] (by decide) (by decide),
    card_thetaPlanar_edge, ?_⟩
  rw [card_dual_faces]
  exact card_cycles _ ![0, 0, 0, 1, 1, 1] (by decide) (by decide)

end FockRibbonGraphSanity
