/-
A field fitted to the barriers and the face of a diagram.
-/
import Canon.Trisection.Proofs.Node.FaceRate

/-!
# A field fitted to a diagram

The conditions on the field of a diagram are convex, and near every point other than the critical
points of the barriers and the zeros of the field of the face a local field meets them, so one
field meets them all.

## Main results

* `HandleCalculus.exists_fittedField`: the field.
-/

open Set Filter Metric Topology Function
open Canon (IsLinearZero IsLinearChart linField differential morseSign)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {T : Trisection.Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}
  {Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier} {piece : Fin 3 → Set X.carrier}

/-- The vectors meeting the conditions of a fitted field at a point. -/
def fittedVectors (T : Trisection.Diagram) {X : Manifold.OrientedManifold.{0} (𝓡 4)}
    (Φ : T.surface.carrier × EuclideanSpace ℝ (Fin 2) → X.carrier)
    (piece : Fin 3 → Set X.carrier) (τ : X.carrier → ℝ) (δ : ℝ) (u B : Fin 3 → X.carrier → ℝ)
    (ε : Fin 3 → ℝ) (S : Fin 3 → Finset X.carrier)
    (A : Set (PieceSplitting.boundary (T.k 1)).carrier)
    (J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier)
    (V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)) (y : X.carrier) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {v | (0 ≤ τ y → τ y ≤ δ → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y v) ∧
    (y ∈ interior (openedPart Φ piece 0) →
      (u 0 y ≤ ε 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) (u 0) y v < 0) ∧
      (ε 0 / 2 ≤ u 0 y → y ∉ S 0 → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B 0) y v)) ∧
    (∀ d, d ≠ 0 → y ∈ interior (openedPart Φ piece d) →
      (u d y ≤ ε d → δ ≤ τ y → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y v) ∧
      (ε d / 2 ≤ u d y → y ∉ S d → differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) y v < 0)) ∧
    ∀ y' ∈ A, J y' = y → v = mfderiv (𝓡 3) (𝓡 4) J y' (V y')}

variable {τ : X.carrier → ℝ} {δ : ℝ} {u B : Fin 3 → X.carrier → ℝ} {ε : Fin 3 → ℝ}
  {S : Fin 3 → Finset X.carrier}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → (PieceSplitting.boundary (T.k 1)).carrier}
  {A U : Set (PieceSplitting.boundary (T.k 1)).carrier}
  {J : (PieceSplitting.boundary (T.k 1)).carrier → X.carrier}
  {ψ : (PieceSplitting.boundary (T.k 1)).carrier → ℝ}
  {V : (PieceSplitting.boundary (T.k 1)).carrier → EuclideanSpace ℝ (Fin 3)}
  {φ : ℝ → (PieceSplitting.boundary (T.k 1)).carrier → (PieceSplitting.boundary (T.k 1)).carrier}
  {p : Fin T.genus → (PieceSplitting.boundary (T.k 1)).carrier}

/-- Every point has a chart centred at it. -/
theorem exists_centred_chart {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (y : M) :
    ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)),
      χ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧ y ∈ χ.source ∧ χ y = 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) y
  have he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas y
  set χ := e.transHomeomorph (Homeomorph.addRight (-e y))
  have hx : ∀ z, χ z = e z - e y := fun z => by simp [χ, sub_eq_add_neg]
  have hsymm : ∀ v, (Homeomorph.addRight (-e y)).symm v = v + e y := fun v => by
    show v + - -e y = v + e y
    rw [neg_neg]
  have hs : ∀ v, χ.symm v = e.symm (v + e y) := fun v => by simp [χ, hsymm]
  refine ⟨χ, χ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, mem_chart_source _ y, by simp [hx]⟩
  · exact ((contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas he)).congr fun z _ => hx z
  · refine ((contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun v hv => ?_).congr fun v _ => hs v
    simpa [χ, hsymm] using hv

/-- The conditions are convex. -/
theorem convex_fittedVectors (y : X.carrier) :
    Convex ℝ (fittedVectors T Φ piece τ δ u B ε S A J V y) := by
  have key : ∀ (L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (a b : ℝ)
      (v w : EuclideanSpace ℝ (Fin 4)), L (a • v + b • w) = a • L v + b • L w :=
    fun L a b v w => by simp
  intro v hv w hw a b ha hb hab
  have hpos : ∀ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ, 0 < L v → 0 < L w →
      0 < L (a • v + b • w) := fun L h1 h2 =>
    lt_of_lt_of_eq (convex_Ioi (0 : ℝ) h1 h2 ha hb hab) (key L a b v w).symm
  have hneg : ∀ L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ, L v < 0 → L w < 0 →
      L (a • v + b • w) < 0 := fun L h1 h2 =>
    lt_of_eq_of_lt (key L a b v w) (convex_Iio (0 : ℝ) h1 h2 ha hb hab)
  exact ⟨fun h1 h2 => hpos _ (hv.1 h1 h2) (hw.1 h1 h2),
    fun h1 => ⟨fun h2 => hneg _ ((hv.2.1 h1).1 h2) ((hw.2.1 h1).1 h2),
      fun h2 h3 => hpos _ ((hv.2.1 h1).2 h2 h3) ((hw.2.1 h1).2 h2 h3)⟩,
    fun d h0 h1 => ⟨fun h2 h3 => hpos _ ((hv.2.2.1 d h0 h1).1 h2 h3) ((hw.2.2.1 d h0 h1).1 h2 h3),
      fun h2 h3 => hneg _ ((hv.2.2.1 d h0 h1).2 h2 h3) ((hw.2.2.1 d h0 h1).2 h2 h3)⟩,
    fun y' hy' e => (congrArg₂ (fun s t : EuclideanSpace ℝ (Fin 4) => a • s + b • t)
      (hv.2.2.2 y' hy' e) (hw.2.2.2 y' hy' e)).trans (Convex.combo_self hab _)⟩

/-- The interior of a piece misses the face. -/
theorem IsFaceMap.not_mem_face (hJ : IsFaceMap T Φ piece c A U J) (h : IsDiagramTube T X Φ piece)
    {d : Fin 3} {y : X.carrier} (hy : y ∈ interior (openedPart Φ piece d)) : y ∉ J '' A := by
  rw [hJ.image_eq]
  rintro ⟨h1, h2⟩
  fin_cases d
  · exact disjoint_left.1 (h.disjoint_interior_openedPart (show (0 : Fin 3) ≠ 1 by decide)) hy h1
  · exact disjoint_left.1 (h.disjoint_interior_openedPart (show (1 : Fin 3) ≠ 2 by decide)) hy h2
  · exact disjoint_left.1 (h.disjoint_interior_openedPart (show (2 : Fin 3) ≠ 1 by decide)) hy h1

/-- Near a point of the level a field which rises the cut there meets the conditions of the
pieces. -/
theorem IsBarrierSystem.eventually_level (hB : IsBarrierSystem T Φ piece τ δ u B ε S)
    (h : IsDiagramTube T X Φ piece)
    (hdepth : ∀ d, ∃ f e, IsPieceData T Φ piece d f e ∧
      ∀ q ∈ interior (Trisection.model (T.k d)),
        u d (openedMap Φ f q) = -Model.height (T.k d) q)
    (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ) (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hlt : ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0)) {x : X.carrier} (hx : τ x = 0)
    {W : Set X.carrier} (hW : W ∈ 𝓝 x) {L : X.carrier → EuclideanSpace ℝ (Fin 4)}
    (hL : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, L y⟩ : TangentBundle (𝓡 4) X.carrier)) W)
    (hpos : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ x (L x)) :
    ∀ᶠ y in 𝓝 x, (0 ≤ τ y → τ y ≤ δ → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y (L y)) ∧
      (y ∈ interior (openedPart Φ piece 0) →
        (u 0 y ≤ ε 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) (u 0) y (L y) < 0) ∧
        (ε 0 / 2 ≤ u 0 y → y ∉ S 0 → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B 0) y (L y))) ∧
      ∀ d, d ≠ 0 → y ∈ interior (openedPart Φ piece d) →
        (u d y ≤ ε d → δ ≤ τ y → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y (L y)) ∧
        (ε d / 2 ≤ u d y → y ∉ S d → differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) y (L y) < 0) := by
  obtain ⟨f, e, hd, hval⟩ := hdepth 0
  obtain ⟨O, σ, hO, hxO, hσ, hmem, hint, hne, heq⟩ :=
    hd.exists_depth_extension h hval ((hle x).1 hx.le) (Or.inl rfl)
  have hσ0 : σ x = 0 := le_antisymm ((hmem x hxO).1 ((hle x).1 hx.le))
    (not_lt.1 fun h0 => ((hlt x).2 ((hint x hxO).2 h0)).ne hx)
  have hσx : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) σ x (L x) :=
    differential_pos_of_sign (hτ.mdifferentiableAt (by simp))
      ((hσ.contMDiffAt (hO.mem_nhds hxO)).mdifferentiableAt (by simp)) hx hσ0
      ((hO.eventually_mem hxO).mono fun z hz hz' => (not_le.1 fun hle' =>
        hz'.not_ge ((hle z).2 ((hmem z hz).2 hle'))).le) (hne x hxO hσ0) hpos
  have hdeep : ∀ᶠ y in 𝓝 x, ¬(y ∈ interior (openedPart Φ piece 0) ∧ ε 0 / 2 ≤ u 0 y) :=
    (hB.isClosed_deep 0 _ (half_pos (hB.pos_width 0))).isOpen_compl.eventually_mem fun hx' =>
      ((hlt x).2 hx'.1).ne hx
  filter_upwards [eventually_pos_rate isOpen_univ hτ.contMDiffOn hL (mem_univ x) hW hpos,
    eventually_pos_rate hO hσ hL hxO hW hσx, hO.eventually_mem hxO, hdeep,
    hτ.continuous.continuousAt.eventually_lt continuousAt_const
      (show τ x < δ by rw [hx]; exact hB.pos)] with y h1 h2 hyO hyd hyδ
  refine ⟨fun _ _ => h1, fun hy0 => ⟨fun _ => ?_, fun h' => absurd ⟨hy0, h'⟩ hyd⟩,
    fun d hd0 hy => ⟨fun _ h' => absurd h' hyδ.not_ge,
      fun h' => absurd (hB.lt_cut d hd0 y hy h') hyδ.not_gt⟩⟩
  have hE : differential (𝓡 4) 𝓘(ℝ, ℝ) σ y = -differential (𝓡 4) 𝓘(ℝ, ℝ) (u 0) y :=
    (heq y hyO hy0).mfderiv_eq.trans mfderiv_neg
  rw [hE] at h2
  exact neg_pos.1 h2

/-- Where the band is the only other condition, a vector rising or falling the depth and the
barrier as asked gives a local field inside a piece. -/
theorem IsBarrierSystem.eventually_inside (hB : IsBarrierSystem T Φ piece τ δ u B ε S)
    {d : Fin 3} {x : X.carrier} (hx : x ∈ interior (openedPart Φ piece d)) {W : Set X.carrier}
    (hW : W ∈ 𝓝 x) {L : X.carrier → EuclideanSpace ℝ (Fin 4)}
    (hL : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, L y⟩ : TangentBundle (𝓡 4) X.carrier)) W) {r : ℝ}
    (h1 : u d x ≤ ε d → differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) x (r • L x) < 0)
    (h2 : ε d / 2 ≤ u d x → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) x (r • L x)) :
    ∀ᶠ y in 𝓝 x, y ∈ interior (openedPart Φ piece d) ∧
      (u d y ≤ ε d → differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y (r • L y) < 0) ∧
      (ε d / 2 ≤ u d y → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) y (r • L y)) := by
  have hO : IsOpen (interior (openedPart Φ piece d)) := isOpen_interior
  have hL' : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, r • L y⟩ : TangentBundle (𝓡 4) X.carrier)) W :=
    hL.const_smul_section
  have hu := (hB.contMDiffOn_depth d).contMDiffAt (hO.mem_nhds hx)
  have e1 : ∀ᶠ y in 𝓝 x, u d y ≤ ε d → differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y (r • L y) < 0 := by
    rcases le_or_gt (u d x) (ε d) with hc | hc
    · have hg : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -u d z) x (r • L x) := by
        rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -u d z) x =
          -differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) x from mfderiv_neg]
        exact neg_pos.2 (h1 hc)
      filter_upwards [eventually_pos_rate hO (hB.contMDiffOn_depth d).neg hL' hx hW hg] with y hy _
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -u d z) y =
        -differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y from mfderiv_neg] at hy
      exact neg_pos.1 hy
    · exact (hu.continuousAt.eventually_const_lt hc).mono fun y hy hy' => absurd hy' hy.not_ge
  have e2 : ∀ᶠ y in 𝓝 x, ε d / 2 ≤ u d y →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) y (r • L y) := by
    rcases le_or_gt (ε d / 2) (u d x) with hc | hc
    · exact (eventually_pos_rate hO (hB.contMDiffOn_barrier d) hL' hx hW (h2 hc)).mono
        fun y hy _ => hy
    · exact (hu.continuousAt.eventually_lt_const hc).mono fun y hy hy' => absurd hy' hy.not_ge
  exact (hO.eventually_mem hx).and (e1.and e2)

/-- **A fitted field.** -/
theorem exists_fittedField (hJ : IsFaceMap T Φ piece c A U J) (h : IsDiagramTube T X Φ piece)
    (hV : IsFaceField T c A ψ V φ p) (hB : IsBarrierSystem T Φ piece τ δ u B ε S)
    (hdepth : ∀ d, ∃ f e, IsPieceData T Φ piece d f e ∧
      ∀ q ∈ interior (Trisection.model (T.k d)),
        u d (openedMap Φ f q) = -Model.height (T.k d) q)
    (hτ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ τ) (hle : ∀ y, τ y ≤ 0 ↔ y ∈ openedPart Φ piece 0)
    (hlt : ∀ y, τ y < 0 ↔ y ∈ interior (openedPart Φ piece 0))
    (hreg : ∀ y, τ y = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0)
    (hband : ∀ y, 0 ≤ τ y → τ y ≤ δ → ∀ d, d ≠ 0 → y ∈ interior (openedPart Φ piece d) →
      ∃ v, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y v ∧ 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) y v)
    (hface : ∀ y' ∈ A, 0 ≤ τ (J y') → τ (J y') ≤ δ →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ (J y') (mfderiv (𝓡 3) (𝓡 4) J y' (V y'))) :
    ∃ Z, IsFittedField T Φ piece τ δ u B ε S A J V Z := by
  have := h.compactSpace
  have hnn : ∀ y' ∈ A, 0 ≤ τ (J y') := fun y' hy' => not_lt.1 fun h0 =>
    hJ.not_mem_face h ((hlt _).1 h0) (mem_image_of_mem J hy')
  have hfront : ∀ y' ∈ A, y' ∉ interior A → ∃ x₀, c (x₀, 0) = y' ∧ τ (J y') = 0 := by
    intro y' hy' hi
    have hf : y' ∈ frontier A := ⟨subset_closure hy', hi⟩
    rw [hJ.frontier_eq] at hf
    obtain ⟨x₀, rfl⟩ := hf
    refine ⟨x₀, rfl, ?_⟩
    rw [hJ.apply_surface]
    exact cut_apply_horizontal h hτ.continuous hle x₀ (by simp [shrink]) (by simp [shrink])
  have hsaddle : ∀ y' ∈ A, V y' = 0 → δ < τ (J y') ∧ y' ∈ interior A := fun y' hy' hV0 =>
    ⟨not_le.1 fun hle' => by
      have := hface y' hy' (hnn y' hy') hle'
      rw [hV0] at this
      exact lt_irrefl (0 : ℝ) (lt_of_lt_of_eq this
        ((congrArg (differential (𝓡 4) 𝓘(ℝ, ℝ) τ (J y')) (map_zero _)).trans (map_zero _))), (hV.zero y' hy' hV0).1⟩
  have hFcl : IsClosed (J '' A) := by
    rw [hJ.image_eq]
    exact (h.isClosed_openedPart 1).inter (h.isClosed_openedPart 2)
  have hPP : ∀ (y : X.carrier) (d e : Fin 3), y ∈ interior (openedPart Φ piece d) →
      y ∈ interior (openedPart Φ piece e) → d = e := fun y d e hd he => by_contra fun hne =>
    disjoint_left.1 (h.disjoint_interior_openedPart hne) hd (interior_subset he)
  -- prescribed fields at the singular points
  set Sg : Set X.carrier := (⋃ d, (S d : Set X.carrier)) ∪ J '' {y' ∈ A | V y' = 0}
  have hSg : Sg.Finite :=
    (finite_iUnion fun d => (S d).finite_toSet).union (hV.finite_zeros.image J)
  have hsing : ∀ z ∈ Sg, ∃ (W : Set X.carrier) (L : X.carrier → EuclideanSpace ℝ (Fin 4)),
      IsOpen W ∧ z ∈ W ∧
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y, L y⟩ : TangentBundle (𝓡 4) X.carrier)) W ∧
      (∀ y ∈ W, L y ∈ fittedVectors T Φ piece τ δ u B ε S A J V y) ∧
      (z ∈ S 0 → ∃ i, i ≤ 1 ∧ IsLinearZero L z i) ∧
      (∀ d, d ≠ 0 → z ∈ S d → ∃ i, 3 ≤ i ∧ IsLinearZero L z i) ∧
      ∀ y' ∈ A, V y' = 0 → J y' = z → ∃ i χ, (i = 2 ∨ i = 3) ∧ IsLinearChart V y' i χ ∧
        ∃ θ : EuclideanSpace ℝ (Fin 3) × ℝ → X.carrier,
          IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ θ 0 ∧ θ 0 = z ∧
            (∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 3)), θ (v, 0) = J (χ.symm v)) ∧
            (∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ),
              θ q ∈ J '' A ↔ q.2 = 0 ∧ χ.symm q.1 ∈ A) ∧
            ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ),
              L (θ q) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) θ q
                (linField i q.1, q.2) := by
    rintro z (hz | ⟨y', ⟨hy', hV0⟩, rfl⟩)
    · obtain ⟨d, hzd⟩ := mem_iUnion.1 hz
      obtain ⟨hzP, hzε, -, i, hi, W, L, hW, hzW, hWP, hL, hlin, hrise⟩ := hB.saddle d z hzd
      set W' : Set X.carrier := W ∩ (interior (openedPart Φ piece d) ∩ u d ⁻¹' Ioi (ε d))
      have hW' : IsOpen W' :=
        hW.inter ((hB.contMDiffOn_depth d).continuousOn.isOpen_inter_preimage isOpen_interior
          isOpen_Ioi)
      have hzW' : z ∈ W' := ⟨hzW, hzP, hzε⟩
      have hF : ∀ y ∈ W', ∀ y' ∈ A, J y' ≠ y := fun y hy y' hy' e =>
        hJ.not_mem_face h hy.2.1 ⟨y', hy', e⟩
      have hother : ∀ y ∈ W', ∀ d', y ∈ interior (openedPart Φ piece d') → d' = d :=
        fun y hy d' hd' => hPP y d' d hd' hy.2.1
      have hzero : ∀ y' ∈ A, V y' = 0 → J y' ≠ z := fun y' hy' _ => hF z hzW' y' hy'
      rcases eq_or_ne d 0 with rfl | hd0
      · refine ⟨W', L, hW', hzW', hL.mono inter_subset_left, fun y hy => ?_,
          fun _ => ⟨i, hi, hlin⟩, fun d' hd' hzd' => absurd (hother z hzW' d'
            (hB.saddle d' z hzd').1) hd', fun y' hy' h0 e => absurd e (hzero y' hy' h0)⟩
        refine ⟨fun h0 => absurd ((hlt y).2 hy.2.1) h0.not_gt, fun _ => ⟨fun h' =>
          absurd h' (show ε 0 < u 0 y from hy.2.2).not_ge, fun _ hyS => hrise y hy.1 fun e =>
            hyS (e ▸ hzd)⟩, fun d' hd' hyd => absurd (hother y hy d' hyd) hd',
          fun y' hy' e => absurd e (hF y hy y' hy')⟩
      · refine ⟨W', fun y => -L y, hW', hzW', (hL.mono inter_subset_left).neg_section,
          fun y hy => ?_, fun hz0 => absurd (hother z hzW' 0 (hB.saddle 0 z hz0).1).symm hd0,
          fun _ _ _ => ⟨4 - i, by omega, hlin.neg⟩, fun y' hy' h0 e => absurd e (hzero y' hy' h0)⟩
        have hdeep : ε d / 2 ≤ u d y := by
          linarith [show ε d < u d y from hy.2.2, hB.pos_width d]
        refine ⟨fun _ h' => absurd h' (hB.lt_cut d hd0 y hy.2.1 hdeep).not_ge,
          fun hy0 => absurd (hother y hy 0 hy0).symm hd0, fun d' _ hyd => ?_,
          fun y' hy' e => absurd e (hF y hy y' hy')⟩
        obtain rfl := hother y hy d' hyd
        refine ⟨fun h' => absurd h' (show ε d' < u d' y from hy.2.2).not_ge, fun _ hyS => ?_⟩
        rw [map_neg]
        exact neg_neg_iff_pos.2 (hrise y hy.1 fun e => hyS (e ▸ hzd))
    · obtain ⟨hτz, hint'⟩ := hsaddle y' hy' hV0
      obtain ⟨-, i, hi, hlin, -⟩ := hV.zero y' hy' hV0
      obtain ⟨χ, hχ⟩ := hlin.exists_chart
      obtain ⟨θ, W, L, hθ, hθ0, hθJ, hslice, hW, hzW, hL, hLF, hLu, hLθ⟩ :=
        hJ.exists_faceChartField h hdepth hy' hχ.mem_atlas hχ.mem_source hχ.map_center
          hV.contMDiff_field
      have hout : ∀ᶠ y in 𝓝 (J y'), δ < τ y ∧ ∀ d,
          ¬(y ∈ interior (openedPart Φ piece d) ∧ ε d / 2 ≤ u d y) :=
        (hτ.continuous.continuousAt.eventually_const_lt hτz).and (eventually_all.2 fun d =>
          (hB.isClosed_deep d _ (half_pos (hB.pos_width d))).isOpen_compl.eventually_mem fun h' =>
            hJ.not_mem_face h h'.1 (mem_image_of_mem J hy'))
      obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.1 hout
      refine ⟨W ∩ O, L, hW.inter hOo, ⟨hzW, hzO⟩, hL.mono inter_subset_left, fun y hy => ?_,
        fun h0 => absurd (mem_image_of_mem J hy') (hJ.not_mem_face h (hB.saddle 0 _ h0).1),
        fun d _ hd' => absurd (mem_image_of_mem J hy') (hJ.not_mem_face h (hB.saddle d _ hd').1),
        fun y'' hy'' _ e => ?_⟩
      · obtain ⟨hyτ, hyd⟩ := hO y hy.2
        refine ⟨fun _ h' => absurd h' hyτ.not_ge,
          fun h' => absurd ((hlt y).2 h') (hB.pos.trans hyτ).not_gt,
          fun d hd0 hyP => ⟨fun _ _ => hLu hint' y hy.1 d hd0 hyP,
            fun h' => absurd ⟨hyP, h'⟩ (hyd d)⟩,
          fun y'' hy'' e => ?_⟩
        subst e
        exact hLF y'' hy'' hy.1
      · obtain rfl := hJ.injOn (hJ.subset hy'') (hJ.subset hy') e
        refine ⟨i, χ, hi, hχ, θ, hθ, hθ0, hθJ, hslice, ?_⟩
        have htgt : ∀ᶠ q in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ), q.1 ∈ χ.target :=
          (continuous_fst.tendsto' (0 : EuclideanSpace ℝ (Fin 3) × ℝ) 0 rfl).eventually
            (χ.open_target.eventually_mem (hχ.map_center ▸ χ.map_source hχ.mem_source))
        filter_upwards [hLθ hV0, htgt] with q hq hqt
        rw [hq]
        refine congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) θ q (v, q.2)) ?_
        ext l
        have := hχ.differential_apply _ (χ.map_target hqt) l
        rw [χ.right_inv hqt] at this
        exact this.trans (Canon.linField_apply i q.1 l).symm
  choose! Wz Lz hWo hzW hLs hLt hlow hhigh hsadd using hsing
  -- local fields elsewhere
  have hloc : ∀ x ∉ Sg, ∃ O ∈ 𝓝 x, ∃ L : X.carrier → EuclideanSpace ℝ (Fin 4),
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y, L y⟩ : TangentBundle (𝓡 4) X.carrier)) O ∧
      ∀ y ∈ O, L y ∈ fittedVectors T Φ piece τ δ u B ε S A J V y := by
    intro x hx
    have hxS : ∀ d, x ∉ S d := fun d hd => hx (Or.inl (mem_iUnion.2 ⟨d, hd⟩))
    -- a field through a vector meeting the conditions at the point
    have hvec : ∀ d, x ∈ interior (openedPart Φ piece d) → ∃ W ∈ 𝓝 x,
        ∃ L : X.carrier → EuclideanSpace ℝ (Fin 4), ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
          (fun y => (⟨y, L y⟩ : TangentBundle (𝓡 4) X.carrier)) W ∧
        (u d x ≤ ε d → differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) x (L x) < 0) ∧
        (ε d / 2 ≤ u d x → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) x (L x)) := by
      intro d hxd
      obtain ⟨v, hv1, hv2⟩ : ∃ v, (u d x ≤ ε d → differential (𝓡 4) 𝓘(ℝ, ℝ) (u d) x v < 0) ∧
          0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) x v := by
        rcases le_or_gt (u d x) (ε d) with hc | hc
        · obtain ⟨v, h1, h2⟩ := hB.band d x hxd hc
          exact ⟨v, fun _ => h1, h2⟩
        · obtain ⟨v, hv⟩ : ∃ v, differential (𝓡 4) 𝓘(ℝ, ℝ) (B d) x v ≠ 0 := by
            by_contra! hall
            exact hxS d (hB.critical d x hxd (ContinuousLinearMap.ext hall))
          rcases hv.lt_or_gt with h1 | h1
          · exact ⟨-v, fun h' => absurd h' hc.not_ge, by rw [map_neg]; linarith⟩
          · exact ⟨v, fun h' => absurd h' hc.not_ge, h1⟩
      obtain ⟨W, hW, L, hL, rfl⟩ := exists_field_through x v
      exact ⟨W, hW, L, hL, hv1, fun _ => hv2⟩
    rcases lt_trichotomy (τ x) 0 with hneg | hzero | hpos
    · -- inside the first piece
      have hx0 := (hlt x).1 hneg
      obtain ⟨W, hW, L, hL, h1, h2⟩ := hvec 0 hx0
      have hev := hB.eventually_inside hx0 hW hL (r := 1) (by simpa using h1) (by simpa using h2)
      refine ⟨_, inter_mem hW ((hτ.continuous.continuousAt.eventually_lt_const hneg).and hev), L,
        hL.mono inter_subset_left, ?_⟩
      rintro y ⟨-, hyτ, hy0, e1, e2⟩
      simp only [one_smul] at e1 e2
      refine ⟨fun h' => absurd hyτ h'.not_gt, fun _ => ⟨e1, fun h' _ => e2 h'⟩,
        fun d hd0 hyd => absurd (hPP y d 0 hyd hy0) hd0,
        fun y' hy' e => absurd ⟨y', hy', e⟩ (hJ.not_mem_face h hy0)⟩
    · -- on the level
      by_cases hxF : x ∈ J '' A
      · obtain ⟨y', hy', rfl⟩ := hxF
        have hi : y' ∉ interior A := fun hi => by
          obtain ⟨θ, -, hθJ, hside⟩ := hJ.exists_chart y' hi
          have := hside.self_of_nhds.2.2
          rw [show θ (y', 0) = J y' from hθJ.self_of_nhds] at this
          exact this ((hle _).1 hzero.le)
        obtain ⟨x₀, hx₀, -⟩ := hfront y' hy' hi
        obtain ⟨χ, hχm, hyχ, hχ0⟩ : ∃ χ : OpenPartialHomeomorph
            (PieceSplitting.boundary (T.k 1)).carrier (EuclideanSpace ℝ (Fin 3)),
            χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (PieceSplitting.boundary (T.k 1)).carrier ∧
              y' ∈ χ.source ∧ χ y' = 0 := exists_centred_chart y'
        obtain ⟨θ, W, L, -, -, -, -, hW, hzW', hL, hLF, -, -⟩ :=
          hJ.exists_faceChartField h hdepth hy' hχm hyχ hχ0 hV.contMDiff_field
        have hpos' : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ (J y') (L (J y')) := by
          rw [hLF y' hy' hzW', ← hx₀]
          exact hJ.rate_surface_pos h hV hτ hle hreg x₀
        refine ⟨_, inter_mem (hW.mem_nhds hzW') (hB.eventually_level h hdepth hτ hle hlt hzero
          (hW.mem_nhds hzW') hL hpos'), L, hL.mono inter_subset_left, ?_⟩
        rintro y ⟨hyW, e1, e2, e3⟩
        refine ⟨e1, e2, e3, fun y'' hy'' e => ?_⟩
        subst e
        exact hLF y'' hy'' hyW
      · obtain ⟨v, hv⟩ : ∃ v, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ x v := by
          obtain ⟨v, hv⟩ : ∃ v, differential (𝓡 4) 𝓘(ℝ, ℝ) τ x v ≠ 0 := by
            by_contra! hall
            exact hreg x hzero (ContinuousLinearMap.ext hall)
          rcases hv.lt_or_gt with h1 | h1
          · exact ⟨-v, by rw [map_neg]; linarith⟩
          · exact ⟨v, h1⟩
        obtain ⟨W, hW, L, hL, rfl⟩ := exists_field_through x v
        refine ⟨_, inter_mem hW ((hFcl.isOpen_compl.eventually_mem hxF).and
          (hB.eventually_level h hdepth hτ hle hlt hzero hW hL hv)), L,
          hL.mono inter_subset_left, ?_⟩
        rintro y ⟨-, hyF, e1, e2, e3⟩
        exact ⟨e1, e2, e3, fun y' hy' e => absurd ⟨y', hy', e⟩ hyF⟩
    · have hP0 : ∀ᶠ y in 𝓝 x, 0 < τ y := hτ.continuous.continuousAt.eventually_const_lt hpos
      rcases hJ.cases_of_cut_pos h hle hpos with ⟨d, hd0, hxd⟩ | ⟨y', hy', rfl⟩
      · -- inside the second or third piece
        by_cases hδ : τ x ≤ δ
        · obtain ⟨v, hv1, hv2⟩ := hband x hpos.le hδ d hd0 hxd
          have hshallow : u d x < ε d / 2 :=
            not_le.1 fun h' => (hB.lt_cut d hd0 x hxd h').not_ge hδ
          obtain ⟨W, hW, L, hL, rfl⟩ := exists_field_through x v
          refine ⟨_, inter_mem hW (hP0.and ((eventually_pos_rate isOpen_univ hτ.contMDiffOn hL
            (mem_univ x) hW hv1).and ((eventually_pos_rate isOpen_interior
              (hB.contMDiffOn_depth d) hL hxd hW hv2).and ((isOpen_interior.eventually_mem
                hxd).and (((hB.contMDiffOn_depth d).contMDiffAt (isOpen_interior.mem_nhds
                  hxd)).continuousAt.eventually_lt_const hshallow))))), L,
            hL.mono inter_subset_left, ?_⟩
          rintro y ⟨-, hyτ, e1, e2, hyd, e3⟩
          refine ⟨fun _ _ => e1, fun h' => absurd ((hlt y).2 h') hyτ.not_gt, fun d' _ hyd' => ?_,
            fun y' hy' e => absurd ⟨y', hy', e⟩ (hJ.not_mem_face h hyd)⟩
          obtain rfl := hPP y d' d hyd' hyd
          exact ⟨fun _ _ => e2, fun h' => absurd h' (show u d' y < ε d' / 2 from e3).not_ge⟩
        · obtain ⟨W, hW, L, hL, h1, h2⟩ := hvec d hxd
          have hev := hB.eventually_inside hxd hW hL (r := 1) (by simpa using h1)
            (by simpa using h2)
          refine ⟨_, inter_mem hW (hP0.and ((hτ.continuous.continuousAt.eventually_const_lt
            (not_le.1 hδ)).and hev)), fun y => -L y, (hL.mono inter_subset_left).neg_section, ?_⟩
          rintro y ⟨-, hyτ, hyδ, hyd, e1, e2⟩
          simp only [one_smul] at e1 e2
          refine ⟨fun _ h' => absurd h' (show δ < τ y from hyδ).not_ge,
            fun h' => absurd ((hlt y).2 h') hyτ.not_gt, fun d' _ hyd' => ?_,
            fun y' hy' e => absurd ⟨y', hy', e⟩ (hJ.not_mem_face h hyd)⟩
          obtain rfl := hPP y d' d hyd' hyd
          refine ⟨fun h' _ => ?_, fun h' _ => ?_⟩
          · rw [map_neg]
            exact neg_pos.2 (e1 h')
          · rw [map_neg]
            exact neg_neg_iff_pos.2 (e2 h')
      · -- on the face
        have hV0 : V y' ≠ 0 := fun h0 => hx (Or.inr ⟨y', ⟨hy', h0⟩, rfl⟩)
        have hi : y' ∈ interior A := by_contra fun hi =>
          hpos.ne' (hfront y' hy' hi).choose_spec.2
        obtain ⟨χ, hχm, hyχ, hχ0⟩ : ∃ χ : OpenPartialHomeomorph
            (PieceSplitting.boundary (T.k 1)).carrier (EuclideanSpace ℝ (Fin 3)),
            χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (PieceSplitting.boundary (T.k 1)).carrier ∧
              y' ∈ χ.source ∧ χ y' = 0 := exists_centred_chart y'
        obtain ⟨θ, W, L, -, -, -, -, hW, hzW', hL, hLF, hLu, -⟩ :=
          hJ.exists_faceChartField h hdepth hy' hχm hyχ hχ0 hV.contMDiff_field
        have hrate : ∀ᶠ y in 𝓝 (J y'), τ y ≤ δ → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) τ y (L y) := by
          by_cases hδ : τ (J y') ≤ δ
          · refine (eventually_pos_rate isOpen_univ hτ.contMDiffOn hL (mem_univ _)
              (hW.mem_nhds hzW') ?_).mono fun y hy _ => hy
            rw [hLF y' hy' hzW']
            exact hface y' hy' hpos.le hδ
          · exact (hτ.continuous.continuousAt.eventually_const_lt (not_le.1 hδ)).mono
              fun y hy hy' => absurd hy' hy.not_ge
        have hdeep : ∀ᶠ y in 𝓝 (J y'), ∀ d,
            ¬(y ∈ interior (openedPart Φ piece d) ∧ ε d / 2 ≤ u d y) :=
          eventually_all.2 fun d =>
            (hB.isClosed_deep d _ (half_pos (hB.pos_width d))).isOpen_compl.eventually_mem
              fun h' => hJ.not_mem_face h h'.1 (mem_image_of_mem J hy')
        refine ⟨_, inter_mem (hW.mem_nhds hzW') (hP0.and (hrate.and hdeep)), L,
          hL.mono inter_subset_left, ?_⟩
        rintro y ⟨hyW, hyτ, e1, e2⟩
        refine ⟨fun _ h' => e1 h', fun h' => absurd ((hlt y).2 h') hyτ.not_gt,
          fun d hd0 hyd => ⟨fun _ _ => hLu hi y hyW d hd0 hyd,
            fun h' => absurd ⟨hyd, h'⟩ (e2 d)⟩,
          fun y'' hy'' e => ?_⟩
        subst e
        exact hLF y'' hy'' hyW
  obtain ⟨Z, hZ, hZt, hZeq⟩ := exists_field_of_local _ convex_fittedVectors hSg Wz Lz
    (fun z hz => ⟨hWo z hz, hzW z hz, hLs z hz, hLt z hz⟩) hloc
  have hcongr : ∀ z ∈ Sg, ∀ i, IsLinearZero (Lz z) z i → IsLinearZero Z z i := fun z hz i hi =>
    hi.congr (hZeq z hz)
  refine ⟨Z, hZ, fun y => (hZt y).1, fun y hy => ((hZt y).2.1 hy).1,
    fun y hy => ((hZt y).2.1 hy).2, fun d hd0 y hy => ((hZt y).2.2.1 d hd0 hy).1,
    fun d hd0 y hy => ((hZt y).2.2.1 d hd0 hy).2, fun z hz => ?_, fun d hd0 z hz => ?_,
    fun y' hy' => (hZt _).2.2.2 y' hy' rfl, fun y' hy' hV0 => ?_⟩
  · have hzS : z ∈ Sg := Or.inl (mem_iUnion.2 ⟨0, hz⟩)
    obtain ⟨i, hi, hl⟩ := hlow z hzS hz
    exact ⟨i, hi, hcongr z hzS i hl⟩
  · have hzS : z ∈ Sg := Or.inl (mem_iUnion.2 ⟨d, hz⟩)
    obtain ⟨i, hi, hl⟩ := hhigh z hzS d hd0 hz
    exact ⟨i, hi, hcongr z hzS i hl⟩
  · have hzS : J y' ∈ Sg := Or.inr ⟨y', ⟨hy', hV0⟩, rfl⟩
    obtain ⟨i, χ, hi, hχ, θ, hθ, hθ0, hθJ, hslice, hfield⟩ := hsadd _ hzS y' hy' hV0 rfl
    refine ⟨(hsaddle y' hy' hV0).1, i, χ, hi, hχ, θ, hθ, hθ0, hθJ, hslice, ?_⟩
    have htend : Tendsto θ (𝓝 0) (𝓝 (J y')) := hθ0 ▸ hθ.contMDiffAt.continuousAt
    filter_upwards [hfield, htend.eventually (hZeq _ hzS)] with q h1 h2
    rw [h2, h1]

end HandleCalculus

end
