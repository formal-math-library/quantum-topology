/-
The last triangle of a region.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.ChartSigns
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.CutSurfacePair
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.EdgeMoves
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.JunctionTop
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.PositiveChart
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.PuncturedRegion
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.RadialTwist
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Middle.TriangleChart
import Canon.Topology.PiecewiseLinear.Shadow.Gleam.Proofs.Reconstruction.Assembly

/-!
# The last triangle of a region

If a low extension extends over the blocks of all triangles of a region but one, a move at an edge
of that triangle makes it extend there too, keeping the orientations.  Taken back along the radii
of the sheet, the move gives line fields of the two regions with one singular point each whose
gleams differ by a multiple of the turning of the move.  So, if all gleams agree, the move does
not turn and there was nothing to repair.

## Main results

* `HandleCalculus.exists_torusConjugates`: a move in the coordinates of the torus of the rim.
* `HandleCalculus.exists_gleam_sub_eq_twist`: the gleams and the twist of the move.
* `HandleCalculus.exists_gleam_sub_eq_moveTurning`: the gleams and the turning of the move.
* `HandleCalculus.exists_last_blockExtends`: **the last triangle extends.**
-/

noncomputable section

open Set Function Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.MarkedSphere
open Canon.GluingSpines (chainSet restrict fullSet space_restrict IsVertexIso)
open scoped Real

namespace HandleCalculus

/-- The points of the circle are those of norm one. -/
theorem mem_plSphere_iff_norm {p : Fin 2 → ℝ} : p ∈ plSphere 1 ↔ ‖p‖ = 1 := by
  refine ⟨fun hp ↦ le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hp.1) ?_,
    fun hn ↦ ⟨fun i ↦ (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm p i).trans hn.le), ?_⟩⟩
  · obtain ⟨i, hi⟩ := hp.2
    exact hi ▸ norm_le_pi_norm p i
  · by_contra! hne
    exact ((pi_norm_lt_iff zero_lt_one).2 fun i ↦
      ((norm_le_pi_norm p i).trans_eq hn).lt_of_ne (hne i)).ne hn

/-- The point of the cube with the two given points of the square as coordinates. -/
def torusPoint (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : Fin 4 → ℝ :=
  ![x.1 0, x.1 1, x.2 0, x.2 1]

theorem continuous_torusPoint : Continuous torusPoint := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> simp only [torusPoint, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
  exacts [(continuous_apply (0 : Fin 2)).comp continuous_fst,
    (continuous_apply (1 : Fin 2)).comp continuous_fst,
    (continuous_apply (0 : Fin 2)).comp continuous_snd,
    (continuous_apply (1 : Fin 2)).comp continuous_snd]

/-- The plane coordinates of such a point. -/
theorem symm_planeCoord_torusPoint (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    toComplex.symm (LineField.planeCoord (torusPoint x)) = x.1 := by
  funext i
  fin_cases i <;> simp [torusPoint, LineField.planeCoord, toComplex]

/-- The normal coordinates of such a point. -/
theorem symm_normalCoord_torusPoint (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    toComplex.symm (normalCoord (torusPoint x)) = x.2 := by
  funext i
  fin_cases i <;> simp [torusPoint, normalCoord, toComplex]

theorem torusPoint_mem {x : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hx : x ∈ plSphere 1 ×ˢ plBall 2) :
    torusPoint x ∈ Icc (-1 : Fin 4 → ℝ) 1 := by
  have h₁ := fun i ↦ abs_le.1 (hx.1.1 i)
  have h₂ := fun i ↦ abs_le.1 (hx.2 i)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
  exacts [(h₁ 0).1, (h₁ 1).1, (h₂ 0).1, (h₂ 1).1, (h₁ 0).2, (h₁ 1).2, (h₂ 0).2, (h₂ 1).2]

/-- Every point of the cube is given by its coordinates. -/
theorem torusPoint_coord (q : Fin 4 → ℝ) :
    torusPoint (toComplex.symm (LineField.planeCoord q), toComplex.symm (normalCoord q)) = q := by
  funext i
  fin_cases i <;> simp [torusPoint, LineField.planeCoord, normalCoord, toComplex]

/-- The normal coordinates of a point of the cube lie in the square. -/
theorem symm_normalCoord_mem {q : Fin 4 → ℝ} (hq : q ∈ Icc (-1 : Fin 4 → ℝ) 1) :
    toComplex.symm (normalCoord q) ∈ plBall 2 := fun i ↦ by
  fin_cases i
  · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 2, hq.2 2⟩
  · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 3, hq.2 3⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {W K : SimplicialComplex ℝ E} {W' K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E}
  {X' : Set F} {f : E → F} {σ : Finset E}

/-- The centre of a triangle is a disc point. -/
theorem centre_mem_discPoints (hK : K.faces.Finite) (hfull : fullSet K X = X)
    (hX : IsClosedPLSimplePolyhedron X) (hc : IsCentreMap K c) (hσ : σ ∈ (restrict K X).faces)
    (hσ3 : σ.card = 3) : c σ ∈ discPoints X := by
  have hL : (restrict K X).faces.Finite := hK.subset fun s hs ↦ hs.1
  have hLs : (restrict K X).space = X := space_restrict.trans hfull
  have hd := LineField.discPoints_eq hL (L := restrict K X) (hLs.symm ▸ hX)
  rw [← hLs, hd]
  exact ⟨(restrict K X).convexHull_subset_space hσ (openFace_subset_convexHull σ (hc σ hσ.1)),
    LineField.notMem_singularSet_of_mem_triangle (LineField.isSpineComplex hL (hLs.symm ▸ hX)) hσ
      hσ3 (hc σ hσ.1)⟩

/-- **A move on the torus of the rim.**  In a chart of the block of a triangle a low move at an
edge that keeps the fibres there and its inverse are maps of the torus that keep the meridian
discs and their middles and fix the disc over a point beside the edge. -/
theorem exists_torusConjugates (hc₁ : IsCentreMap (derived K c hc) c₁) {ω : K.Orientation 4}
    (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3) {e : Finset E} (he : e ∈ K.faces)
    (hec : e.card = 2) (heσ : e ⊂ σ) {g : (Fin 4 → ℝ) → E} {α β : (Fin 2 → ℝ) → E}
    (hg : IsPiecewiseAffineBijOn g (Icc (-1) 1) (dualCell (derived K c hc) c₁ {c σ}))
    (hα : IsPiecewiseAffineBijOn α (plBall 2) (chainSet (derived K c hc) c₁ (lowChains K c σ)))
    (hβ : IsPiecewiseAffineBijOn β (plBall 2) (chainSet (derived K c hc) c₁ (upChains K c σ)))
    (hsplit : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, splitMap σ hc₁ (g q) =
      (α (toComplex.symm (LineField.planeCoord q)), β (toComplex.symm (normalCoord q))))
    (hgX : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0)
    (hgT : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
      g q ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ↔
        ‖toComplex.symm (LineField.planeCoord q)‖ = 1)
    {q₀ : Fin 2 → ℝ} (hq₀ : q₀ ∈ plSphere 1)
    (hq₀a : ∃ a ∈ e, α q₀ ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c {a} ∈ r})
    {R : E → E} (hR : IsLowMove hc c₁ ω X e R)
    (hfib : ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c e},
      (splitMap σ hc₁ (R x)).1 = (splitMap σ hc₁ x).1) :
    ∃ w v : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      ContinuousOn w (plSphere 1 ×ˢ plBall 2) ∧ ContinuousOn v (plSphere 1 ×ˢ plBall 2) ∧
      (∀ x ∈ plSphere 1 ×ˢ plBall 2,
        (w x ∈ plSphere 1 ×ˢ plBall 2 ∧ (w x).1 = x.1 ∧ ((w x).2 = 0 ↔ x.2 = 0) ∧
          g (torusPoint (w x)) = R (g (torusPoint x))) ∧
        (v x ∈ plSphere 1 ×ˢ plBall 2 ∧ (v x).1 = x.1 ∧ ((v x).2 = 0 ↔ x.2 = 0) ∧
          R (g (torusPoint (v x))) = g (torusPoint x)) ∧ w (v x) = x ∧ v (w x) = x) ∧
      ∀ z ∈ plBall 2, w (q₀, z) = (q₀, z) ∧ v (q₀, z) = (q₀, z) := by
  classical
  set B := dualCell (derived K c hc) c₁ {c σ}
  set T₀ := ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ}
  set U := lowUnion hc c₁ X
  have hT₀U : T₀ ⊆ U := iUnion₂_subset fun τ hτ ↦ junction_subset_lowUnion hσ hσ3 hτ.1 hτ.2
  have hT₀B : T₀ ⊆ B := iUnion₂_subset fun τ _ ↦ dualCell_anti (by simp)
  have hτr : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, τ ∈ (restrict K X).faces ∧ τ.card ≤ 2 := fun τ hτ ↦
    ⟨⟨hτ.1, (Finset.coe_subset.2 hτ.2.subset).trans hσ.2⟩,
      by have := Finset.card_lt_card hτ.2; omega⟩
  -- the move on the torus
  have hRJ : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, R '' dualCell (derived K c hc) c₁ {c σ, c τ} =
      dualCell (derived K c hc) c₁ {c σ, c τ} := fun τ hτ ↦ by
    rw [Finset.pair_comm]
    exact hR.image τ (hτr τ hτ).1 σ hσ (hτr τ hτ).2 hσ3 hτ.2.subset
  have hRT : BijOn R T₀ T₀ := by
    have h : R '' T₀ = T₀ := by
      simp only [T₀, image_iUnion₂]
      exact iUnion₂_congr hRJ
    have h' := (hR.bijOn.bijOn.injOn.mono hT₀U).bijOn_image
    rwa [h] at h'
  have hRfib : ∀ y ∈ T₀, (splitMap σ hc₁ (R y)).1 = (splitMap σ hc₁ y).1 := fun y hy ↦ by
    obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hy
    by_cases hτe : τ = e
    · exact hfib y (hτe ▸ hyτ)
    · rw [hR.fix_junction hσ hσ3 hτ.1 hτ.2 hτe hyτ]
      rfl
  have hRX : ∀ y ∈ T₀, R y ∈ X ↔ y ∈ X := fun y hy ↦ by
    have hyU := hT₀U hy
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [hR.eqOn ⟨h, hyU⟩]; exact h⟩
    have h' := hR.bijOn.bijOn.mapsTo hyU
    rwa [← hR.bijOn.bijOn.injOn h' hyU (hR.eqOn ⟨h, h'⟩)]
  -- the torus in coordinates
  set Tor := plSphere 1 ×ˢ plBall 2
  set gj := g ∘ torusPoint
  have hgj : BijOn gj Tor T₀ := by
    refine ⟨fun x hx ↦ (hgT _ (torusPoint_mem hx)).2 (by
        rw [symm_planeCoord_torusPoint]
        exact mem_plSphere_iff_norm.1 hx.1),
      fun x hx y hy h ↦ ?_, fun y hy ↦ ?_⟩
    · have h' := hg.bijOn.injOn (torusPoint_mem hx) (torusPoint_mem hy) h
      exact Prod.ext (by rw [← symm_planeCoord_torusPoint x, h', symm_planeCoord_torusPoint])
        (by rw [← symm_normalCoord_torusPoint x, h', symm_normalCoord_torusPoint])
    · obtain ⟨q, hq, rfl⟩ := hg.bijOn.surjOn (hT₀B hy)
      exact ⟨_, ⟨mem_plSphere_iff_norm.2 ((hgT q hq).1 hy), symm_normalCoord_mem hq⟩,
        congrArg g (torusPoint_coord q)⟩
  have hgjs : ∀ x ∈ Tor, splitMap σ hc₁ (gj x) = (α x.1, β x.2) := fun x hx ↦ by
    rw [show gj x = g (torusPoint x) from rfl, hsplit _ (torusPoint_mem hx),
      symm_planeCoord_torusPoint, symm_normalCoord_torusPoint]
  have hgjX : ∀ x ∈ Tor, gj x ∈ X ↔ x.2 = 0 := fun x hx ↦ by
    rw [show gj x = g (torusPoint x) from rfl, hgX _ (torusPoint_mem hx)]
    refine ⟨fun h ↦ by rw [← symm_normalCoord_torusPoint x, h, map_zero],
      fun h ↦ toComplex.symm.injective ?_⟩
    rw [symm_normalCoord_torusPoint, h, map_zero]
  have hgjc : ContinuousOn gj Tor :=
    hg.isPiecewiseAffineOn.1.comp continuous_torusPoint.continuousOn fun x hx ↦ torusPoint_mem hx
  have hTorc : IsCompact Tor :=
    (isCompact_plSphere 1).prod (isCompact_plBall 2)
  have hT₀c : IsCompact T₀ := hgj.image_eq ▸ hTorc.image_of_continuousOn hgjc
  have hgjinv : ContinuousOn (invFunOn gj Tor) T₀ :=
    hgj.image_eq ▸ Jordan.continuousOn_invFunOn hTorc hgjc hgj.injOn
  have hRc : ContinuousOn R T₀ := hR.bijOn.isPiecewiseAffineOn.1.mono hT₀U
  have hRinv : ContinuousOn (invFunOn R T₀) T₀ := by
    have := Jordan.continuousOn_invFunOn hT₀c hRc hRT.injOn
    rwa [hRT.image_eq] at this
  have hRi : MapsTo (invFunOn R T₀) T₀ T₀ := fun y hy ↦ invFunOn_mem (hRT.surjOn hy)
  have hRr : ∀ y ∈ T₀, R (invFunOn R T₀ y) = y := fun y hy ↦ invFunOn_eq (hRT.surjOn hy)
  -- the conjugates of the move and of its inverse
  set w := invFunOn gj Tor ∘ R ∘ gj
  set v := invFunOn gj Tor ∘ invFunOn R T₀ ∘ gj
  have hwg : ∀ x ∈ Tor, w x ∈ Tor ∧ gj (w x) = R (gj x) := fun x hx ↦
    ⟨invFunOn_mem (hgj.surjOn (hRT.mapsTo (hgj.mapsTo hx))),
      invFunOn_eq (hgj.surjOn (hRT.mapsTo (hgj.mapsTo hx)))⟩
  have hvg : ∀ x ∈ Tor, v x ∈ Tor ∧ gj (v x) = invFunOn R T₀ (gj x) := fun x hx ↦
    ⟨invFunOn_mem (hgj.surjOn (hRi (hgj.mapsTo hx))),
      invFunOn_eq (hgj.surjOn (hRi (hgj.mapsTo hx)))⟩
  have hαi : InjOn α (plSphere 1) := hα.bijOn.injOn.mono (plSphere_subset_plBall 1)
  have hwfst : ∀ x ∈ Tor, (w x).1 = x.1 := fun x hx ↦ by
    obtain ⟨hwm, hwe⟩ := hwg x hx
    have := hRfib _ (hgj.mapsTo hx)
    rw [← hwe, hgjs _ hwm, hgjs _ hx] at this
    exact hαi hwm.1 hx.1 this
  have hvfst : ∀ x ∈ Tor, (v x).1 = x.1 := fun x hx ↦ by
    obtain ⟨hvm, hve⟩ := hvg x hx
    have := hRfib _ (hgj.mapsTo hvm)
    rw [hve, hRr _ (hgj.mapsTo hx), ← hve, hgjs _ hvm, hgjs _ hx] at this
    exact (hαi hx.1 hvm.1 this).symm
  have hwv : ∀ x ∈ Tor, w (v x) = x := fun x hx ↦ by
    obtain ⟨hvm, hve⟩ := hvg x hx
    refine hgj.injOn (hwg _ hvm).1 hx ?_
    rw [(hwg _ hvm).2, hve, hRr _ (hgj.mapsTo hx)]
  have hvw : ∀ x ∈ Tor, v (w x) = x := fun x hx ↦ by
    obtain ⟨hwm, hwe⟩ := hwg x hx
    refine hgj.injOn (hvg _ hwm).1 hx ?_
    rw [(hvg _ hwm).2, hwe]
    exact hRT.injOn.leftInvOn_invFunOn (hgj.mapsTo hx)
  have hwc : ContinuousOn w Tor :=
    hgjinv.comp (hRc.comp hgjc hgj.mapsTo) (hRT.mapsTo.comp hgj.mapsTo)
  have hvc : ContinuousOn v Tor :=
    hgjinv.comp (hRinv.comp hgjc hgj.mapsTo) (hRi.comp hgj.mapsTo)
  have hw0 : ∀ x ∈ Tor, (w x).2 = 0 ↔ x.2 = 0 := fun x hx ↦ by
    rw [← hgjX _ (hwg x hx).1, (hwg x hx).2, hRX _ (hgj.mapsTo hx), hgjX _ hx]
  have hv0 : ∀ x ∈ Tor, (v x).2 = 0 ↔ x.2 = 0 := fun x hx ↦ by
    rw [← hw0 _ (hvg x hx).1, hwv x hx]
  -- the meridian over the point beside the edge
  obtain ⟨a, ha, hγa⟩ := hq₀a
  have haK : ({a} : Finset E) ∈ K.faces :=
    K.down_closed he (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)
  have haσ : ({a} : Finset E) ⊂ σ :=
    (Finset.singleton_subset_iff.2 (heσ.subset ha)).ssubset_of_ne fun h ↦ by simp [← h] at hσ3
  have hae : ({a} : Finset E) ≠ e := fun h ↦ by simp [← h] at hec
  have hmer : ∀ z ∈ plBall 2, R (gj (q₀, z)) = gj (q₀, z) := fun z hz ↦ by
    have hx : ((q₀, z) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈ Tor := ⟨hq₀, hz⟩
    have h₂ := (invFunOn_mem_junction hc₁ hσ.1 haK haσ.subset hγa (hβ.bijOn.mapsTo hz)).1
    rw [← hgjs _ hx, invFunOn_splitMap hc₁ hσ.1 (hT₀B (hgj.mapsTo hx))] at h₂
    exact hR.fix_junction hσ hσ3 haK haσ hae h₂
  have hwq : ∀ z ∈ plBall 2, w (q₀, z) = (q₀, z) := fun z hz ↦
    hgj.injOn (hwg _ ⟨hq₀, hz⟩).1 ⟨hq₀, hz⟩ (by rw [(hwg _ ⟨hq₀, hz⟩).2, hmer z hz])
  have hvq : ∀ z ∈ plBall 2, v (q₀, z) = (q₀, z) := fun z hz ↦ by
    have h := hvw _ (show ((q₀, z) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈ Tor from ⟨hq₀, hz⟩)
    rwa [hwq z hz] at h
  refine ⟨w, v, hwc, hvc, fun x hx ↦ ⟨⟨(hwg x hx).1, hwfst x hx, hw0 x hx, (hwg x hx).2⟩,
    ⟨(hvg x hx).1, hvfst x hx, hv0 x hx, ?_⟩, hwv x hx, hvw x hx⟩, fun z hz ↦ ⟨hwq z hz, hvq z hz⟩⟩
  show R (gj (v x)) = gj x
  rw [(hvg x hx).2, hRr _ (hgj.mapsTo hx)]

variable (hW : W.IsCombinatorialManifoldWithBoundary 4) (ω : W.Orientation 4)
  (hW' : W'.IsCombinatorialManifoldWithBoundary 4) (ω' : W'.Orientation 4)
  (hWc : ∀ s ∈ W.faces, s.card ≤ 5) (hW'c : ∀ s ∈ W'.faces, s.card ≤ 5)
  (hK : K.IsCombinatorialManifoldWithBoundary 4) (hK' : K'.IsCombinatorialManifoldWithBoundary 4)
  (hKW : IsSubdivision K W) (hKW' : IsSubdivision K' W')
  (hX : IsFlatSimpleSubpolyhedron X W.space) (hX' : IsFlatSimpleSubpolyhedron X' W'.space)
  (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
  (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hf : IsPiecewiseAffineBijOn f X X')
  (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
  (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
  (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
  (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
  {H : E → F}
  (hH : IsLowExtension hc hc' c₁ c₁' (inducedOrientation ω hWc hKW.exists_face)
    (inducedOrientation ω' hW'c hKW'.exists_face) X f H)
  (hσ : σ ∈ (restrict K X).faces) (hσ3 : σ.card = 3)
  (hext : ∀ τ ∈ (restrict K X).faces, τ.card = 3 → τ ≠ σ → c τ ∈ regionAt X (c σ) →
    BlockExtends hc hc' c₁ c₁' X f τ H)
include hW hW' hK hK' hKW hKW' hX hX' hfull hfull' hiso hf haff hcc hc₁ hc₁' hcent hH hσ hσ3 hext

/-- **Gleams and the twist of a move.**  If a low move at a face of the last triangle makes the low
extension extend over its block and its inverse is the twist `v` on the torus of the rim, then the
extension over the block keeps the orientations and, on that torus, the low extension is this
extension after the twist; two line fields of the corresponding regions have gleams differing by
the turning of the twist. -/
theorem exists_gleam_sub_eq_twist {a : E} {e : Finset E} {g : (Fin 4 → ℝ) → E}
    (haK : ({a} : Finset E) ∈ K.faces) (haσ : ({a} : Finset E) ⊂ σ)
    (hgpos : ω.IsPositiveCube g)
    (hg : IsPiecewiseAffineBijOn g (Icc (-1) 1) (dualCell (derived K c hc) c₁ {c σ}))
    (hgX : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0)
    (hgT : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
      g q ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ↔
        ‖toComplex.symm (LineField.planeCoord q)‖ = 1)
    (hopen : X ∩ dualCell (derived K c hc) c₁ {c σ} ⊆ openFace σ)
    {R : E → E} (hR : IsLowMove hc c₁ (inducedOrientation ω hWc hKW.exists_face) X e R)
    (hRext : BlockExtends hc hc' c₁ c₁' X f σ (H ∘ R))
    {q₀ : Fin 2 → ℝ} (hq₀ : q₀ ∈ plSphere 1)
    {v : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hvc : ContinuousOn v (plSphere 1 ×ˢ plBall 2))
    (hv : ∀ x ∈ plSphere 1 ×ˢ plBall 2, v x ∈ plSphere 1 ×ˢ plBall 2 ∧ (v x).1 = x.1 ∧
      ((v x).2 = 0 ↔ x.2 = 0) ∧ R (g (torusPoint (v x))) = g (torusPoint x))
    (hvi : ∀ p ∈ plSphere 1, InjOn (fun z ↦ (v (p, z)).2) (plBall 2))
    (hvq : ∀ z ∈ plBall 2, v (q₀, z) = (q₀, z)) :
    ∃ (H₂ : E → F) (L : RegionLineField ω X (regionAt X (c σ)))
      (L' : RegionLineField ω' X' (regionAt X' (f (c σ)))),
      IsPiecewiseAffineBijOn H₂ (dualCell (derived K c hc) c₁ {c σ})
          (dualCell (derived K' c' hc') c₁' {f (c σ)}) ∧
      EqOn H₂ f (X ∩ dualCell (derived K c hc) c₁ {c σ}) ∧
      HasSign (inducedOrientation ω hWc hKW.exists_face)
        (inducedOrientation ω' hW'c hKW'.exists_face) H₂ (dualCell (derived K c hc) c₁ {c σ}) 1 ∧
      (∀ x ∈ plSphere 1 ×ˢ plBall 2, H (g (torusPoint x)) = H₂ (g (torusPoint (v x)))) ∧
      ∀ γ : ℝ → Fin 2 → ℝ, ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) (plSphere 1) →
        γ 1 = γ 0 → ∀ z ∈ plBall 2, z ≠ 0 → axisTurn v γ z =
          ((L'.gleam - L.gleam : ℝ) : ℂ) *
            Complex.logChange (fun t : unitInterval ↦ toComplex (γ t)) := by
  classical
  have hKs : K.space = W.space := hKW.space_eq
  have hKs' : K'.space = W'.space := hKW'.space_eq
  have hXK : IsFlatSimpleSubpolyhedron X K.space := hKs.symm ▸ hX
  have hKc : ∀ s ∈ K.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs
  have hK'c : ∀ s ∈ K'.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK' hs
  set B := dualCell (derived K c hc) c₁ {c σ}
  set B' := dualCell (derived K' c' hc') c₁' {f (c σ)}
  set T₀ := ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ}
  set U := lowUnion hc c₁ X
  have hT₀U : T₀ ⊆ U := iUnion₂_subset fun τ hτ ↦ junction_subset_lowUnion hσ hσ3 hτ.1 hτ.2
  have hT₀B : T₀ ⊆ B := iUnion₂_subset fun τ _ ↦ dualCell_anti (by simp)
  have hBK : B ⊆ K.space :=
    (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset
  have hB'K : B' ⊆ K'.space :=
    (dualCell_subset_space hc₁').trans (isSubdivision_derived hc').space_eq.subset
  have hτr : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, τ ∈ (restrict K X).faces ∧ τ.card ≤ 2 := fun τ hτ ↦
    ⟨⟨hτ.1, (Finset.coe_subset.2 hτ.2.subset).trans hσ.2⟩,
      by have := Finset.card_lt_card hτ.2; omega⟩
  -- the move on the torus
  have hRJ : ∀ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, R '' dualCell (derived K c hc) c₁ {c σ, c τ} =
      dualCell (derived K c hc) c₁ {c σ, c τ} := fun τ hτ ↦ by
    rw [Finset.pair_comm]
    exact hR.image τ (hτr τ hτ).1 σ hσ (hτr τ hτ).2 hσ3 hτ.2.subset
  have hRT : BijOn R T₀ T₀ := by
    have h : R '' T₀ = T₀ := by
      simp only [T₀, image_iUnion₂]
      exact iUnion₂_congr hRJ
    have h' := (hR.bijOn.bijOn.injOn.mono hT₀U).bijOn_image
    rwa [h] at h'
  set Tor := plSphere 1 ×ˢ plBall 2
  have hgjT : ∀ x ∈ Tor, g (torusPoint x) ∈ T₀ := fun x hx ↦
    (hgT _ (torusPoint_mem hx)).2
      (by rw [symm_planeCoord_torusPoint]; exact mem_plSphere_iff_norm.1 hx.1)
  obtain ⟨H₂, hH₂, hH₂f, hH₂H⟩ := hRext
  have hH₂T : EqOn H₂ (H ∘ R) T₀ := fun y hy ↦ by
    obtain ⟨τ, hτ, hyτ⟩ := mem_iUnion₂.1 hy
    rw [Finset.pair_comm] at hyτ
    exact hH₂H τ (hτr τ hτ).1 (hτr τ hτ).2 hτ.2.subset hyτ
  have hHv' : ∀ x ∈ Tor, H (g (torusPoint x)) = H₂ (g (torusPoint (v x))) := fun x hx ↦ by
    rw [hH₂T (hgjT _ (hv x hx).1), comp_apply, (hv x hx).2.2.2]
  obtain ⟨M, M', G, hM, hMK, hM'K, hG, hGX, hGf, hUM, hGH, hMB, hM'B, hcov⟩ :=
    hH.exists_puncturedMap hK hK' hXK hfull hfull' hiso hf haff hcc hc₁ hc₁' hcent hσ hσ3 hext
  have hHT : H '' T₀ = M' ∩ B' := by
    rw [hM'B]
    simp only [T₀, image_iUnion₂]
    refine iUnion₂_congr fun τ hτ ↦ ?_
    rw [Finset.pair_comm, hH.image τ (hτr τ hτ).1 σ hσ (hτr τ hτ).2 hσ3 hτ.2.subset,
      Finset.pair_comm]
  -- it keeps the orientations
  set ωK := inducedOrientation ω hWc hKW.exists_face
  set ωK' := inducedOrientation ω' hW'c hKW'.exists_face
  have hH' := hH.comp_move hR hK.1 hKc hc₁
  have hsign : HasSign ωK ωK' H₂ B 1 := by
    have haX : a ∈ X := hσ.2 (haσ.subset (Finset.mem_singleton_self a))
    obtain ⟨P, hP, hPs⟩ := exists_vertexManifold hK.1 hXK hfull hc₁ haK haX
    obtain ⟨C, hC, hCs, hCc, hCtop⟩ := exists_junctionComplex hK hc₁ hσ.1 haK haσ
    obtain ⟨Cube, hCube, hCubes⟩ := exists_manifold_cube
    obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_dualCell (T := derived K c hc) (c := c₁)
      (s := {c σ}) (finite_derived hK.1)
    obtain ⟨Q', hQ', hQ's⟩ := isCompactPolyhedron_dualCell (T := derived K' c' hc') (c := c₁')
      (s := {f (c σ)}) (finite_derived hK'.1)
    obtain ⟨gi, hgi, -⟩ := exists_symm_space hCube.1 (hCubes.symm ▸ hg)
    have hQm : Q.IsCombinatorialManifoldWithBoundary 4 :=
      isCombinatorialManifoldWithBoundary_of_bijOn hCube hQ (f := gi) (hQs.symm ▸ hgi)
    have hQconn : IsConnected Q.space := by
      rw [hQs, show dualCell (derived K c hc) c₁ {c σ} = g '' Icc (-1) 1 from
        hg.bijOn.image_eq.symm]
      exact ((convex_Icc _ _).isConnected ⟨0, by simp, by simp⟩).image g hg.isPiecewiseAffineOn.1
    obtain ⟨ε, hε, hs, -⟩ := exists_hasSign (m := 3) hK.1 hK'.1 hKc hK'c ωK ωK' hQm hQconn
      (hQs.trans_subset hBK) hQ' (hQ's.trans_subset hB'K) (g := H₂) (by rw [hQs, hQ's]; exact hH₂)
    have hca : c {a} = a := hc.apply_singleton haK
    have hPU : P.space ⊆ U := by
      rw [hPs, ← hca]
      exact subset_biUnion_of_mem (u := fun τ ↦ dualCell (derived K c hc) c₁ {c τ})
        (show ({a} : Finset E) ∈ {τ ∈ (restrict K X).faces | τ.card ≤ 2} from
          ⟨⟨haK, by simpa using haX⟩, by simp⟩)
    have hPQ : P.space ∩ Q.space = C.space := by
      rw [hPs, hQs, hCs, hca, dualCell_inter hc₁, Finset.singleton_union, Finset.pair_comm]
    have hε1 : ε = 1 := by
      refine HasSign.eq_of_adjacent (m := 3) hK.1 hK'.1 hKc hK'c hP hQm hC hCc hCtop hPQ
        (hPs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.subset)
        (hQs.trans_subset hBK) (g := H ∘ R) (g' := H₂) (B := (H ∘ R) '' P.space) (B' := B') ?_
        hB'K ⟨hH'.bijOn.isPiecewiseAffineOn.mono hPU,
          (hH'.bijOn.bijOn.injOn.mono hPU).bijOn_image⟩
        (by rw [hQs]; exact hH₂) (fun y hy ↦ ?_) ?_ (.inl rfl) hε (hH'.sign.mono hPU) hs
      · rintro _ ⟨y, hy, rfl⟩
        have hRy := hR.bijOn.bijOn.mapsTo (hPU hy)
        rw [comp_apply, ← hGH hRy]
        exact hM'K (hG.bijOn.mapsTo (hUM hRy))
      · rw [hCs] at hy
        exact (hH₂T (mem_iUnion₂.2 ⟨_, ⟨haK, haσ⟩, hy⟩)).symm
      · rintro z ⟨⟨y, hy, rfl⟩, hzB⟩
        have hRy := hR.bijOn.bijOn.mapsTo (hPU hy)
        have hzM : H (R y) ∈ M' := hGH hRy ▸ hG.bijOn.mapsTo (hUM hRy)
        obtain ⟨y', hy', he'⟩ := hHT.superset ⟨hzM, hzB⟩
        rw [hH.bijOn.bijOn.injOn (hT₀U hy') hRy he'] at hy'
        obtain ⟨y'', hy'', he''⟩ := hRT.surjOn hy'
        rw [hR.bijOn.bijOn.injOn (hT₀U hy'') (hPU hy) he''] at hy''
        exact ⟨y, hPQ.subset ⟨hy, hQs.symm ▸ hT₀B hy''⟩, rfl⟩
    rw [← hε1, show B = Q.space from hQs.symm]
    exact hs
  have hsignW : HasSign ω ω' H₂ B 1 := by
    obtain ⟨Q, hQ, hQs⟩ := isCompactPolyhedron_dualCell (T := derived K c hc) (c := c₁)
      (s := {c σ}) (finite_derived hK.1)
    obtain ⟨Q', hQ', hQ's⟩ := isCompactPolyhedron_dualCell (T := derived K' c' hc') (c := c₁')
      (s := {f (c σ)}) (finite_derived hK'.1)
    have := HasSign.of_induced (m := 3) hW.1 hWc hW'c hK.1 hK'.1 hKW hKW' hQ
      (hQs.trans_subset hBK) hQ' (hQ's.trans_subset hB'K) (by rw [hQs, hQ's]; exact hH₂)
      (show HasSign ωK ωK' H₂ Q.space 1 by rw [hQs]; exact hsign)
    rwa [hQs] at this
  obtain ⟨hH₂g, hg'⟩ := isPositiveCube_comp hW hW' hgpos
    (hg.bijOn.image_eq.trans_subset (hBK.trans hKs.subset)) (hB'K.trans hKs'.subset)
    (hg.bijOn.image_eq.symm ▸ hH₂) (hg.bijOn.image_eq.symm ▸ hsignW)
  -- the regions
  have hdisc := centre_mem_discPoints hK.1 hfull hX.1 hc hσ hσ3
  obtain ⟨k, Cs, fC, hCs, hCX, hCs', hreg, hdisc'⟩ :=
    LineField.exists_cutSurface_pair hX hX' hf hdisc
  have hH₂X : ∀ y ∈ B, H₂ y ∈ X' ↔ y ∈ X := fun y hy ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [hH₂f ⟨h, hy⟩]; exact hf.bijOn.mapsTo h⟩
    obtain ⟨x, hx, hxe⟩ := (image_inter_dualCell hK.1 hfull hfull' hc₁ hc₁' hf.bijOn.injOn
      hf.bijOn.mapsTo (derived_isVertexIso hc hc' hfull hfull' hiso haff hcc).1
      (derived_isVertexIso hc hc' hfull hfull' hiso haff hcc).2 hcent
      hdisc.1).superset ⟨h, hH₂.bijOn.mapsTo hy⟩
    rw [← hH₂.bijOn.injOn hx.2 hy ((hH₂f hx).trans hxe)]
    exact hx.1
  have himg : (H₂ ∘ g) '' Icc (-1) 1 = B' := by
    rw [image_comp, hg.bijOn.image_eq, hH₂.bijOn.image_eq]
  have hclo : ∀ y ∈ Cs.space, fC y ∈ closure (regionAt X (c σ)) := fun y hy ↦
    closure_mono (by rw [hCs.interior.image_eq]) (((hCs.continuousOn y hy).mono
      sdiff_subset).mem_closure_image (hCs.subset_closure_interior hy))
  have hHv : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ M → G (g q) = H₂ (g (LineField.movedPoint q
      (LineField.radialTurn v (LineField.planeCoord q, normalCoord q)))) := fun q hq hqM ↦ by
    -- on the torus the map is the extension after the inverse move
    have hqT : g q ∈ T₀ := hMB.subset ⟨hqM, hg.bijOn.mapsTo hq⟩
    set p := toComplex.symm (LineField.planeCoord q)
    set z := toComplex.symm (normalCoord q)
    have hp : p ∈ plSphere 1 := mem_plSphere_iff_norm.2 ((hgT q hq).1 hqT)
    have hx : ((p, z) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈ Tor := ⟨hp, symm_normalCoord_mem hq⟩
    have hρ : LineField.radialTurn v (LineField.planeCoord q, normalCoord q) =
        toComplex (v (p, z)).2 := by
      rw [LineField.radialTurn, mem_plSphere_iff_norm.1 hp, inv_one, one_smul]
    have hmv : LineField.movedPoint q (toComplex (v (p, z)).2) = torusPoint (v (p, z)) := by
      have h1 := (hv _ hx).2.1
      funext i
      fin_cases i <;> simp [LineField.movedPoint, torusPoint, h1] <;>
        simp [p, LineField.planeCoord, toComplex]
    rw [hρ, hmv, hGH (hT₀U hqT), ← hHv' _ hx, torusPoint_coord]
  obtain ⟨L, L', hL⟩ := LineField.exists_gleam_sub_eq_axisTurn (ω := ω) (ω' := ω') (v := v)
    (q₀ := q₀) (M := M) (M' := M') (H := G) (H₂ := H₂) hW hX hX'
    (isCompact_and_subset hX).2 (isCompact_and_subset hX').2 hCs LineField.regionAt_subset hCs'
    LineField.regionAt_subset hCX hf.bijOn.injOn hf.bijOn.mapsTo hgpos
    (hg.bijOn.image_eq.trans_subset (hBK.trans hKs.subset)) hgX
    (fun q hq hqX ↦ mem_regionAt_of_mem_closure hK.1 hfull hX.1 hσ hσ3
      (subset_closure (mem_connectedComponentIn hdisc)) (hc σ hσ.1)
      (hopen ⟨hqX, hg.bijOn.mapsTo hq⟩))
    hH₂g hg' (himg.trans_subset (hB'K.trans hKs'.subset))
    (fun q hq ↦ hH₂X _ (hg.bijOn.mapsTo hq))
    (fun q hq hqX ↦ hH₂f ⟨hqX, hg.bijOn.mapsTo hq⟩) hM (hMK.trans hKs.subset)
    (hM'K.trans hKs'.subset) hG hGX hGf
    (fun y hy ↦ by rw [hg.bijOn.image_eq, ← hKs]; exact (hcov _ (hclo y hy)).1)
    (fun y hy ↦ by rw [himg, ← hKs']; exact (hcov _ (hclo y hy)).2)
    (fun q hq ↦ Iff.trans
      ⟨fun h ↦ hMB.subset ⟨h, hg.bijOn.mapsTo hq⟩, fun h ↦ (hMB.superset h).1⟩ (hgT q hq))
    (by
      rw [himg, hg.bijOn.image_eq, hMB, ← hHT]
      exact (image_congr fun y hy ↦ (hGH (hT₀U hy)).symm).subset)
    hHv hvc (fun p hp z hz ↦ (hv (p, z) ⟨hp, hz⟩).1.2)
    (fun p hp z hz ↦ (hv (p, z) ⟨hp, hz⟩).2.2.1)
    hvi hq₀ (fun z hz ↦ by rw [hvq z hz])
  exact ⟨H₂, L, L', hH₂, hH₂f, hsign, hHv', hL⟩

/-- **Gleams and the turning of a move.**  If a low move at an edge of the last triangle, keeping
the fibres there, makes the low extension extend over its block, then in a chart of that block
the turning of the move is an integral multiple of the difference of the gleams of two line
fields of the corresponding regions. -/
theorem exists_gleam_sub_eq_moveTurning {e : Finset E} (he : e ∈ K.faces) (hec : e.card = 2)
    (heσ : e ⊂ σ) {g : (Fin 4 → ℝ) → E} {α β : (Fin 2 → ℝ) → E} (hgpos : ω.IsPositiveCube g)
    (hg : IsPiecewiseAffineBijOn g (Icc (-1) 1) (dualCell (derived K c hc) c₁ {c σ}))
    (hα : IsPiecewiseAffineBijOn α (plBall 2) (chainSet (derived K c hc) c₁ (lowChains K c σ)))
    (hβ : IsPiecewiseAffineBijOn β (plBall 2) (chainSet (derived K c hc) c₁ (upChains K c σ)))
    (hsplit : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, splitMap σ hc₁ (g q) =
      (α (toComplex.symm (LineField.planeCoord q)), β (toComplex.symm (normalCoord q))))
    (hgX : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1, g q ∈ X ↔ normalCoord q = 0)
    (hgT : ∀ q ∈ Icc (-1 : Fin 4 → ℝ) 1,
      g q ∈ ⋃ τ ∈ {τ ∈ K.faces | τ ⊂ σ}, dualCell (derived K c hc) c₁ {c σ, c τ} ↔
        ‖toComplex.symm (LineField.planeCoord q)‖ = 1)
    (hopen : X ∩ dualCell (derived K c hc) c₁ {c σ} ⊆ openFace σ)
    {γ : ℝ → Fin 2 → ℝ} (hγ : IsLoopParam γ (plSphere 1))
    (hγ0 : ∃ a ∈ e, α (γ 0) ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c {a} ∈ r})
    {z₀ : Fin 2 → ℝ} (hz₀ : z₀ ∈ plSphere 1)
    {R : E → E} (hR : IsLowMove hc c₁ (inducedOrientation ω hWc hKW.exists_face) X e R)
    (hfib : ∀ x ∈ dualCell (derived K c hc) c₁ {c σ, c e},
      (splitMap σ hc₁ (R x)).1 = (splitMap σ hc₁ x).1)
    (hRext : BlockExtends hc hc' c₁ c₁' X f σ (H ∘ R)) :
    ∃ (L : RegionLineField ω X (regionAt X (c σ)))
      (L' : RegionLineField ω' X' (regionAt X' (f (c σ)))) (n : ℤ),
      (rimTurning hc₁ hc₁ σ σ (fun z ↦ toComplex (invFunOn β (plBall 2) z)) R (α ∘ γ) (β z₀) : ℝ) =
        n * (L'.gleam - L.gleam) := by
  classical
  obtain ⟨w, v, hwc, hvc, hwv, hq⟩ := exists_torusConjugates hc₁ hσ hσ3 he hec heσ hg hα hβ
    hsplit hgX hgT (hγ.image ▸ mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)) hγ0 hR hfib
  obtain ⟨a, ha, -⟩ := hγ0
  have hvi : ∀ p ∈ plSphere 1, InjOn (fun z ↦ (v (p, z)).2) (plBall 2) :=
      fun p hp z hz z' hz' h ↦ by
    have hx := hwv (p, z) ⟨hp, hz⟩
    have hx' := hwv (p, z') ⟨hp, hz'⟩
    have hvv : v (p, z) = v (p, z') := Prod.ext (hx.2.1.2.1.trans hx'.2.1.2.1.symm) h
    exact congrArg Prod.snd (hx.2.2.1.symm.trans ((congrArg w hvv).trans hx'.2.2.1))
  obtain ⟨H₂, L, L', -, -, -, -, hL⟩ := exists_gleam_sub_eq_twist hW ω hW' ω' hWc hW'c hK hK' hKW
    hKW' hX hX' hfull hfull' hiso hf haff hcc hc₁ hc₁' hcent hH hσ hσ3 hext (a := a)
    (K.down_closed he (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a))
    ((Finset.singleton_subset_iff.2 (heσ.subset ha)).ssubset_of_ne fun h ↦ by simp [← h] at hσ3)
    hgpos hg hgX hgT hopen hR hRext
    (hγ.image ▸ mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)) hvc
    (fun x hx ↦ (hwv x hx).2.1) hvi fun z hz ↦ (hq z hz).2
  -- the turnings
  have hγm : MapsTo γ (Icc 0 1) (plSphere 1) := fun t ht ↦ hγ.image ▸ mem_image_of_mem γ ht
  have hzb : z₀ ∈ plBall 2 := plSphere_subset_plBall 1 hz₀
  have hz0 : z₀ ≠ 0 := fun h ↦ by simpa [h] using mem_plSphere_iff_norm.1 hz₀
  have hvax := hL γ hγ.pl.1 hγm hγ.closed.symm z₀ hzb hz0
  have hwI : IsAxisMap (γ 0) w := ⟨hwc, fun p hp z hz ↦ (hwv (p, z) ⟨hp, hz⟩).1.2.2.1,
    fun z hz z' hz' h ↦ by simpa [(hq z hz).1, (hq z' hz').1] using h⟩
  have hvI : IsAxisMap (γ 0) v := ⟨hvc, fun p hp z hz ↦ (hwv (p, z) ⟨hp, hz⟩).2.1.2.2.1,
    fun z hz z' hz' h ↦ by simpa [(hq z hz).2, (hq z' hz').2] using h⟩
  obtain ⟨m, -, hm, hcomp⟩ :=
    hwI.exists_axisTurn_comp hγ.pl.1 hγm rfl hγ.closed.symm
  have hwax : axisTurn w γ z₀ = -axisTurn v γ z₀ := by
    have h := hcomp v hvI (fun x hx ↦ (hwv x hx).2.1.1)
      (fun p hp z hz ↦ (hwv (p, z) ⟨hp, hz⟩).2.1.2.1) (fun z hz ↦ (hq z hz).2)
      z₀ hzb hz0
    have h0 : axisTurn (w ∘ v) γ z₀ = 0 := by
      have he : (fun t : unitInterval ↦ toComplex ((w ∘ v) (γ t, z₀)).2) =
          fun _ ↦ toComplex z₀ := funext fun t ↦ by
        rw [comp_apply, (hwv (γ t, z₀) ⟨hγm t.2, hzb⟩).2.2.1]
      rw [axisTurn, he]
      exact Complex.logChange_const fun e ↦
        hz0 (toComplex.injective (e.trans (map_zero _).symm))
    rw [hm (fun z hz ↦ by rw [(hq z hz).1]), h0, Int.cast_one, one_mul] at h
    linear_combination -h
  -- the number of turns
  have hrim : (fun t : unitInterval ↦ rimValue hc₁ hc₁ σ σ
      (fun z ↦ toComplex (invFunOn β (plBall 2) z)) R ((α ∘ γ) t, β z₀)) =
      fun t : unitInterval ↦ toComplex (w (γ t, z₀)).2 := funext fun t ↦ by
    have hx : ((γ t, z₀) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∈ plSphere 1 ×ˢ plBall 2 := ⟨hγm t.2, hzb⟩
    obtain ⟨hwm, -, -, hwe⟩ := (hwv _ hx).1
    have hs : ∀ x ∈ plSphere 1 ×ˢ plBall 2,
        splitMap σ hc₁ (g (torusPoint x)) = (α x.1, β x.2) := fun x hx ↦ by
      rw [hsplit _ (torusPoint_mem hx), symm_planeCoord_torusPoint, symm_normalCoord_torusPoint]
    simp only [rimValue, comp_apply]
    rw [show (α (γ t), β z₀) = splitMap σ hc₁ (g (torusPoint (γ t, z₀))) from (hs _ hx).symm,
      invFunOn_splitMap hc₁ hσ.1 (hg.bijOn.mapsTo (torusPoint_mem hx)), ← hwe, hs _ hwm]
    exact congrArg toComplex (hβ.bijOn.injOn.leftInvOn_invFunOn hwm.2)
  have hne : ∀ t : unitInterval, toComplex (γ t) ≠ 0 := fun t h ↦ by
    simpa [toComplex.injective (h.trans (map_zero _).symm)] using
      mem_plSphere_iff_norm.1 (hγm t.2)
  obtain ⟨N, hN⟩ := Complex.exists_int_logChange (γ := fun t : unitInterval ↦ toComplex (γ t))
    (toComplex.continuous.comp (hγ.pl.1.comp_continuous continuous_subtype_val fun t ↦ t.2))
    hne (by simp [hγ.closed])
  obtain ⟨n', hn'⟩ := Complex.exists_int_logChange
    (γ := fun t : unitInterval ↦ toComplex (w (γ t, z₀)).2)
    (toComplex.continuous.comp (continuous_snd.comp (hwc.comp_continuous
      ((hγ.pl.1.comp_continuous continuous_subtype_val fun t ↦ t.2).prodMk continuous_const)
      fun t ↦ ⟨hγm t.2, hzb⟩)))
    (fun t ↦ hwI.toComplex_ne_zero hγm hzb hz0 t.2) (by simp [hγ.closed])
  refine ⟨L, L', -N, ?_⟩
  have hval : rimTurning hc₁ hc₁ σ σ (fun z ↦ toComplex (invFunOn β (plBall 2) z)) R (α ∘ γ)
      (β z₀) = n' := by
    refine Complex.logTurns_eq ?_
    rw [hrim]
    exact hn'
  rw [hval]
  have hax : axisTurn w γ z₀ = n' * (2 * π * Complex.I) := hn'
  rw [hvax, hN, hax] at hwax
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hkey : ((n' : ℝ) : ℂ) = (((-N : ℤ) * (L'.gleam - L.gleam) : ℝ) : ℂ) := by
    refine mul_right_cancel₀ h2 ?_
    push_cast at hwax ⊢
    linear_combination hwax
  exact_mod_cast hkey

/-- **The last triangle.**  When all line fields of corresponding regions have equal gleams, a
low extension that extends over all triangles of a region but one on a disc edge extends over
that one too. -/
theorem exists_last_blockExtends
    (hgleam : ∀ x ∈ discPoints X, ∀ (L : RegionLineField ω X (regionAt X x))
      (L' : RegionLineField ω' X' (regionAt X' (f x))), L.gleam = L'.gleam)
    (hedge : ∃ e σ', e ∈ (restrict K X).faces ∧ e.card = 2 ∧ σ' ∈ (restrict K X).faces ∧
      σ'.card = 3 ∧ σ' ≠ σ ∧ e ⊆ σ ∧ e ⊆ σ' ∧
      ∀ τ ∈ (restrict K X).faces, τ.card = 3 → e ⊆ τ → τ = σ ∨ τ = σ') :
    BlockExtends hc hc' c₁ c₁' X f σ H := by
  obtain ⟨e, σ', he, hec, hσ', hσ'3, hne, heσ, heσ', honly⟩ := hedge
  have hXK : IsFlatSimpleSubpolyhedron X K.space := hKW.space_eq.symm ▸ hX
  have hXK' : IsFlatSimpleSubpolyhedron X' K'.space := hKW'.space_eq.symm ▸ hX'
  have heσ₀ : e ⊂ σ := heσ.ssubset_of_ne fun h ↦ by rw [h] at hec; omega
  obtain ⟨g, α, β, hgpos, hg, hα, -, hαs, hβ, hβ0, hβs, hsplit, hgX, hgT, hopen⟩ :=
    exists_positive_triangleChart hW ω hK hKW.space_eq hXK hfull hc₁ hσ.1 hσ3 hσ.2
  -- a loop starting over an end of the edge
  obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.1 hec
  have hend := (lowRim_inter_vertex (hc := hc) hσ.1 hσ3 hec heσ hab hc₁).symm.subset rfl
  have hsub : chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} ⊆
      chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}}) :=
    chainSet_mono fun r hr ↦ ⟨hr.1, fun h ↦ heσ₀.ne (hc.injOn he.1 hσ.1
      (Finset.mem_singleton.1 ((mem_singleton_iff.1 h) ▸ hr.2)))⟩
  obtain ⟨q₀, hq₀, hq₀e⟩ := hαs.superset (hsub hend.1)
  have hball : IsPLCell 1 (plBall 2) (plSphere 1) :=
    ⟨id, .of_affine (ContinuousAffineMap.id ℝ _) (bijOn_id _), image_id _⟩
  obtain ⟨γ₁, hγ₁⟩ := exists_loopParam_of_cell hball
  obtain ⟨s₀, hs₀, hs₀e⟩ := hγ₁.image.superset hq₀
  set γ : ℝ → Fin 2 → ℝ := fun t ↦ loopCover γ₁ (t + s₀)
  have hγ : IsLoopParam γ (plSphere 1) := hγ₁.rotate s₀
  have hγ0 : γ 0 = q₀ := by
    show loopCover γ₁ (0 + s₀) = q₀
    rw [zero_add, hγ₁.loopCover_eq hs₀, hs₀e]
  have hαb : IsPiecewiseAffineBijOn α (plSphere 1)
      (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})) :=
    ⟨hα.isPiecewiseAffineOn.mono (plSphere_subset_plBall 1),
      hαs ▸ (hα.bijOn.injOn.mono (plSphere_subset_plBall 1)).bijOn_image⟩
  have hγα : IsLoopParam (α ∘ γ) (chainSet (derived K c hc) c₁ (lowChains K c σ \ {{c σ}})) :=
    hγ.map hαb
  obtain ⟨z₀, hz₀⟩ : (plSphere 1).Nonempty := ⟨q₀, hq₀⟩
  have hp : β z₀ ∈ chainSet (derived K c hc) c₁ (upChains K c σ \ {{c σ}}) :=
    hβs ▸ mem_image_of_mem β hz₀
  obtain ⟨-, -, ν, -, -, hν, hνi, hν0⟩ :=
    exists_rimData hK hK' hXK hXK' hiso hc₁ hc₁' hσ hσ3
  have hβinv := hβ.bijOn.invOn_invFunOn
  obtain ⟨R, hR, hfib, hzero, hback⟩ := exists_lowMove_rimTurning_eq_zero hK hK' hXK hXK' hfull
    hfull' hiso hf haff hcc hc₁ hc₁' hcent hH he hec hσ hσ3 hσ' hσ'3 hne.symm heσ heσ' honly hγα
    hp hν hνi hν0 (ν₀ := fun z ↦ toComplex (invFunOn β (plBall 2) z))
    (toComplex.continuous.comp_continuousOn (hβ.bijOn.image_eq ▸ Jordan.continuousOn_invFunOn
      hball.isCompact hβ.isPiecewiseAffineOn.1 hβ.bijOn.injOn))
    (fun x hx y hy h ↦ by rw [← hβinv.2 hx, ← hβinv.2 hy, toComplex.injective h])
    (by
      show toComplex (invFunOn β (plBall 2) (c σ)) = 0
      rw [← hβ0, hβinv.1 (show (0 : Fin 2 → ℝ) ∈ plBall 2 from fun i ↦ by simp), map_zero])
  have hH' := hH.comp_move hR hK.1
    (fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs) hc₁
  obtain ⟨L, L', n, hn⟩ := exists_gleam_sub_eq_moveTurning hW ω hW' ω' hWc hW'c hK hK' hKW hKW'
    hX hX' hfull hfull' hiso hf haff hcc hc₁ hc₁' hcent hH hσ hσ3 hext he.1 hec heσ₀ hgpos hg hα
    hβ hsplit hgX hgT hopen hγ
    ⟨a, by simp [hab], by rw [hγ0, hq₀e]; exact hend.2⟩ hz₀ hR hfib
    (blockExtends_of_rimTurning_eq_zero hH' hK hK' hXK hXK' hfull hfull' hiso hf haff hcc hc₁ hc₁'
      hcent hσ hσ3 hγα hp hν hνi hν0 hzero)
  rw [hgleam _ (centre_mem_discPoints hK.1 hfull hX.1 hc hσ hσ3) L L', sub_self, mul_zero,
    Int.cast_eq_zero] at hn
  exact blockExtends_of_rimTurning_eq_zero hH hK hK' hXK hXK' hfull hfull' hiso hf haff hcc hc₁
    hc₁' hcent hσ hσ3 hγα hp hν hνi hν0 (hback hn)

end HandleCalculus

end
