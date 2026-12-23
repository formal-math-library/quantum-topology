import Canon.Other.Proofs.Lemmas.Skein.HeightExchange.Reframe
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column
import Canon.Other.Proofs.Lemmas.Skein.Splitting.BandSides
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Configuration
import Canon.Other.Proofs.Lemmas.Skein.Splitting.SlotPair

/-!
# Windows at a cut

A window at the zero line of a band along a cut consists of the levels up to a width and an
interval of heights. It is a slot on each of the two sides. A tangle that is upright in it has as
inverse image, after scaling the vectors, a filling of the two slots, whose parts are the points
of the tangle in the coordinates of the sides.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet IsStripTangle)

/-- The signed ends of curves are their points on the edge with the sign given there. -/
lemma edgeEnds_eq {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}
    {ν μ : Fin m → ℤˣ} (h : IsStripTangle loop arc) {f : ℝ × ℝ × ℝ → ℤˣ}
    (hf : ∀ i b, (arc i).x (endTime b) = 0 → cond b (μ i) (ν i) = f ((arc i).coord (endTime b))) :
    edgeEnds arc ν μ = {e | e.1 ∈ coordSet loop arc ∧ e.1.1 = 0 ∧ e.2 = f e.1} := by
  ext e
  constructor
  · intro he
    obtain ⟨i, b, rfl, hx⟩ := exists_of_mem_edgeEnds he
    exact ⟨Configuration.coord_mem h (k := .inr i) (endTime_mem b), hx, hf i b hx⟩
  · rintro ⟨he, h0, h2⟩
    obtain ⟨k, t, ht, e1⟩ := (mem_coordSet_iff_curves h).1 he
    obtain ⟨i, b, rfl, rfl⟩ := Configuration.exists_end h (curvePeriod_subset k ht)
      (.inl ((congrArg Prod.fst e1).trans h0))
    change (arc i).coord (endTime b) = e.1 at e1
    have hx : (arc i).x (endTime b) = 0 := (congrArg Prod.fst e1).trans h0
    have he' : e = ((arc i).coord (endTime b), cond b (μ i) (ν i)) :=
      Prod.ext e1.symm (by rw [h2, hf i b hx, e1])
    exact he' ▸ mem_edgeEnds i b hx

variable {S : MarkedSurface} {G : SurfaceGluing S} {b : LevelBand S.punctured}

variable (G b) in
/-- A window at the zero line of a band with two sides. -/
structure CutWindow where
  /-- The sides of the band. -/
  sides : BandSides G b
  /-- The width in levels. -/
  width : ℝ
  /-- The middle place. -/
  place : ℝ
  /-- The unit of places. -/
  unit : ℝ
  /-- The middle height. -/
  center : ℝ
  /-- The length of the interval of heights. -/
  size : ℝ
  width_pos : 0 < width
  unit_pos : 0 < unit
  size_pos : 0 < size
  bottom : 0 ≤ center - size / 2
  top : center + size / 2 ≤ 1

/-- An upright framed point with given coordinates in a band. -/
lemma point_upright {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] (b : LevelBand F) (q : ℝ × ℂ) (a : ℝ) :
    b.point (q, ((0 : ℝ), (a : ℂ) * Complex.I)) = vertPoint (b.thick q).1 (b.thick q).2 a := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℂ) thickeningModel b.thick q ((0 : ℝ), (a : ℂ) * Complex.I) = _
  rw [show b.thick = fun x => ((b.toFun ∘ LevelBand.planePart) x, LevelBand.heightPart x) from rfl,
    mfderiv_prodMk ((b.contMDiff.comp LevelBand.planePart.contDiff.contMDiff).mdifferentiableAt
      (by simp)) LevelBand.heightPart.differentiableAt.mdifferentiableAt,
    mfderiv_comp q ((b.contMDiff _).mdifferentiableAt (by simp))
      LevelBand.planePart.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, mfderiv_eq_fderiv, LevelBand.planePart.fderiv, LevelBand.heightPart.fderiv]
  refine Prod.ext ?_ ?_
  · show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b.toFun _ (LevelBand.planePart _) = (0 : EuclideanSpace ℝ _)
    rw [show LevelBand.planePart ((0 : ℝ), (a : ℂ) * Complex.I) = 0 by
      simp [LevelBand.planePart]]
    exact map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) b.toFun _)
  · show LevelBand.heightPart ((0 : ℝ), (a : ℂ) * Complex.I) = a
    simp [LevelBand.heightPart]

namespace CutWindow

variable (W : CutWindow G b)

/-- The plane coordinates on a side of a point with coordinates in its slot. -/
def sideMap (s : Bool) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[W.width * v 0, sideSign s * W.sides.sign * W.place + W.unit * v 1]

/-- The change to the coordinates of the side is a positive chart of the half plane. -/
lemma isPositiveHalfPlaneChart_sideMap (s : Bool) :
    IsPositiveHalfPlaneChart (ManifoldOrientation.halfSpace 2)
      fun p => planeCoords (W.sideMap s p.1 0) (W.sideMap s p.1 1) := by
  have hd : ∀ v e, fderiv ℝ (W.sideMap s) v e = !₂[W.width * e 0, W.unit * e 1] := fun v e => by
    set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi
        ![W.width • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          W.unit • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)])
    have : W.sideMap s = fun v => L v + !₂[0, sideSign s * W.sides.sign * W.place] := by
      funext v
      ext i
      fin_cases i <;> simp [sideMap, L, add_comm]
    rw [this, fderiv_add_const, L.fderiv]
    ext i
    fin_cases i <;> simp [L]
  refine isPositiveHalfPlaneChart_planeCoords (contDiff_euclidean.2 fun i => ?_) (fun v w e => ?_)
    (fun v => ?_) fun v => ?_
  · fin_cases i <;> simp [sideMap] <;> fun_prop
  · refine PiLp.ext fun i => ?_
    fin_cases i
    · exact mul_left_cancel₀ W.width_pos.ne' (congrArg (· 0) e)
    · exact mul_left_cancel₀ W.unit_pos.ne' (add_left_cancel (congrArg (· 1) e))
  · simp [sideMap, mul_nonneg_iff_of_pos_left W.width_pos]
  · simp only [hd, SmoothDisc.cross]
    simp [mul_pos W.width_pos W.unit_pos]

/-- The slot on a side. -/
def slot (s : Bool) : Slot (G.piece (W.sides.piece s)).puncturedOrientation where
  chart := W.sides.chart s ∘ fun p => planeCoords (W.sideMap s p.1 0) (W.sideMap s p.1 1)
  center := W.center
  size := W.size
  positive := (W.sides.positive s).comp (W.isPositiveHalfPlaneChart_sideMap s)
  size_pos := W.size_pos
  bottom := W.bottom
  top := W.top

/-- The band coordinates of a point with coordinates in the slot of a side. -/
def bandPoint (s : Bool) (c : ℝ × ℝ × ℝ) : ℝ × ℂ :=
  (sideSign s * (W.width * c.1),
    ⟨W.place + sideSign s * W.sides.sign * (W.unit * c.2.1),
      W.center + W.size * (c.2.2 - 1 / 2)⟩)

/-- A point of a slot lies over the point with its band coordinates. -/
lemma thickProj_point (s : Bool) {c : ℝ × ℝ × ℝ} (hc : 0 ≤ c.1) :
    G.thickProj (W.sides.piece s) ((W.slot s).point c) = b.thick (W.bandPoint s c) := by
  refine Prod.ext ?_ rfl
  show G.proj _ (W.sides.chart s _) = b.toFun _
  rw [W.sides.proj_chart]
  simp only [sideCoord, sideMap, bandPoint, planeCoords_zero hc, planeCoords_one hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [planeCoords_zero (mul_nonneg W.width_pos.le hc), planeCoords_one
    (mul_nonneg W.width_pos.le hc)]
  refine congrArg _ (Prod.ext rfl ?_)
  show sideSign s * W.sides.sign * (sideSign s * W.sides.sign * W.place + W.unit * c.2.1) = _
  linear_combination (W.sides.sign * W.sides.sign * W.place) * sideSign_mul_self s +
    W.place * W.sides.sign_sq

/-- A point of a piece over a point of the band is a point of one of the slots. -/
lemma exists_point {k : Fin G.numPieces} {z : (G.piece k).punctured × ℝ} {q : ℝ × ℂ}
    (h : G.thickProj k z = b.thick q) :
    ∃ s c, 0 ≤ c.1 ∧ (⟨k, z⟩ : Σ k, (G.piece k).punctured × ℝ) =
      ⟨W.sides.piece s, (W.slot s).point c⟩ ∧ W.bandPoint s c = q := by
  obtain ⟨x, h'⟩ := z
  obtain ⟨s, p, e⟩ := W.sides.exists_chart ⟨k, x⟩ ⟨_, (congrArg Prod.fst h).symm⟩
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
  obtain rfl := eq_of_heq e'
  set c : ℝ × ℝ × ℝ := (p.1 0 / W.width,
    (p.1 1 - sideSign s * W.sides.sign * W.place) / W.unit,
    1 / 2 + (h' - W.center) / W.size)
  have hc : 0 ≤ c.1 := div_nonneg p.2 W.width_pos.le
  have e0 : W.width * c.1 = p.1 0 := mul_div_cancel₀ _ W.width_pos.ne'
  have e1 : sideSign s * W.sides.sign * W.place + W.unit * c.2.1 = p.1 1 := by
    rw [mul_div_cancel₀ _ W.unit_pos.ne']
    ring
  have hp : (W.slot s).point c = (W.sides.chart s p, h') := by
    refine Prod.ext (congrArg (W.sides.chart s) (Subtype.ext ?_)) ?_
    · simp only [sideMap, planeCoords_zero hc, planeCoords_one hc, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [e0, e1]
      exact val_planeCoords p.2
    · show W.center + W.size * (c.2.2 - 1 / 2) = h'
      simp [c, mul_div_cancel₀ _ W.size_pos.ne']
  refine ⟨s, c, hc, by rw [hp], ?_⟩
  rw [← hp, W.thickProj_point s hc] at h
  exact (b.thickInv_thick _).symm.trans ((congrArg b.thickInv h).trans (b.thickInv_thick q))

variable {W}

/-- A point in the inner part of a slot lies in the strip, at a height of the window. -/
lemma thickProj_mem_of_mem_inner {s : Bool} {x : (G.piece (W.sides.piece s)).punctured × ℝ}
    (h : x ∈ (W.slot s).inner) :
    (G.thickProj _ x).1 ∈ b.strip (-W.width) W.width ∧
      x.2 ∈ Ioo (W.center - W.size / 2) (W.center + W.size / 2) := by
  obtain ⟨c, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩ := h
  have hs := W.size_pos
  refine ⟨?_, show W.center + W.size * (c.2.2 - 1 / 2) ∈ Ioo _ _ from
    ⟨by nlinarith [mul_pos hs h2], by nlinarith [mul_pos hs (sub_pos.2 h3)]⟩⟩
  rw [W.thickProj_point s h0, LevelBand.strip]
  refine ⟨_, ⟨?_, trivial⟩, rfl⟩
  show sideSign s * (W.width * c.1) ∈ Icc (-W.width) W.width
  have := mul_nonneg W.width_pos.le h0
  have := mul_le_of_le_one_right W.width_pos.le h1.le
  cases s <;> simp [sideSign] <;> constructor <;> linarith [W.width_pos]

variable (W)

/-- What lies outside the window: framed points of the surface that avoid it. -/
def Avoids (K : Set (FramedPoint S.punctured)) : Prop :=
  ∀ q ∈ K, q.proj.1 ∈ b.strip (-W.width) W.width →
    q.height ∉ Ioo (W.center - W.size / 2) (W.center + W.size / 2)

/-- The two slots, with the inverse image of what lies outside and signs from the surface. -/
def pair {K : Set (FramedPoint S.punctured)} (hK : W.Avoids K) (sgn : S.punctured × ℝ → ℤˣ) :
    SlotPair fun k => (G.piece k).puncturedOrientation where
  place := W.sides.piece
  slot := W.slot
  rest k := scalePoint (W.size / 4) '' (G.framedProj k ⁻¹' K)
  restEnds k := {e | (∃ q ∈ G.framedProj k ⁻¹' K, q.proj = e.1) ∧
    (𝓡∂ 2).IsBoundaryPoint e.1.1 ∧ e.2 = sgn (G.thickProj k e.1)}
  avoids := by
    rintro s _ ⟨q, hq, rfl⟩ h
    obtain ⟨h1, h2⟩ := thickProj_mem_of_mem_inner h
    exact hK _ hq h1 h2
  avoids_ends := by
    rintro s e ⟨⟨q, hq, he⟩, -⟩ h
    rw [← he] at h
    obtain ⟨h1, h2⟩ := thickProj_mem_of_mem_inner h
    exact hK _ hq h1 h2
  gap := by
    rintro s _ ⟨q, hq, rfl⟩ hs ⟨h1, h2⟩
    have hsize := W.size_pos
    change W.center - W.size / 4 < q.proj.2 at h1
    change q.proj.2 < W.center + W.size / 4 at h2
    rw [proj_scalePoint] at hs
    obtain ⟨p, hp⟩ := W.sides.mem_range_of_sameBoundaryEdge hs
    have hb : (𝓡∂ 2).IsBoundaryPoint (W.sides.chart s p) := hp ▸ connectedComponentIn_subset
      ((𝓡∂ 2).boundary _) _ hs
    have hp0 := (isBoundaryPoint_halfPlane p).1 ((W.sides.positive s).isBoundaryPoint_iff.1 hb)
    refine hK _ hq ?_ (show q.proj.2 ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
    show G.proj _ q.proj.1 ∈ _
    rw [← hp, W.sides.proj_chart]
    exact ⟨_, ⟨by simp [sideCoord, hp0, W.width_pos.le], trivial⟩, rfl⟩
  apart s x y := W.sides.apart s _ _
  edge := by
    intro s z h
    obtain ⟨p, hp⟩ := W.sides.mem_range_of_sameBoundaryEdge h
    refine ⟨planeCoords (p.1 0 / W.width)
      ((p.1 1 - sideSign s * W.sides.sign * W.place) / W.unit), ?_⟩
    have hc : 0 ≤ p.1 0 / W.width := div_nonneg p.2 W.width_pos.le
    show W.sides.chart s _ = z
    rw [← hp]
    refine congrArg _ (Subtype.ext ?_)
    simp only [sideMap, planeCoords_zero hc, planeCoords_one hc, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_div_cancel₀ _ W.width_pos.ne', mul_div_cancel₀ _ W.unit_pos.ne']
    rw [add_sub_cancel]
    exact val_planeCoords p.2

/-- The coordinates on a side of the points at given band coordinates. -/
def sideSet (A : Set (ℝ × ℂ)) (s : Bool) : Set (ℝ × ℝ × ℝ) :=
  {c | 0 ≤ c.1 ∧ W.bandPoint s c ∈ A}

/-- The part on a side of upright points, with signs at the zero line. -/
def sideSigned (A : Set (ℝ × ℂ)) (sgn : S.punctured × ℝ → ℤˣ) (s : Bool) : Part :=
  ⟨W.sideSet A s,
    {e | e.1 ∈ W.sideSet A s ∧ e.1.1 = 0 ∧ e.2 = sgn (b.thick (W.bandPoint s e.1))}⟩

/-- Curves with these coordinates and signs are the part on the side. -/
lemma sideSigned_eq {A : Set (ℝ × ℂ)} {sgn : S.punctured × ℝ → ℤˣ} {s : Bool} {n m : ℕ}
    {loop : Fin n → StripCurve} {arc : Fin m → StripCurve} {ν μ : Fin m → ℤˣ}
    (h : IsStripTangle loop arc) (hA : coordSet loop arc = W.sideSet A s)
    (hs : ∀ i e, (arc i).x (endTime e) = 0 →
      cond e (μ i) (ν i) = sgn (b.thick (W.bandPoint s ((arc i).coord (endTime e))))) :
    W.sideSigned A sgn s = Part.of loop arc ν μ :=
  Part.ext hA.symm (by
    rw [sideSigned, Part.of, edgeEnds_eq h (f := fun c => sgn (b.thick (W.bandPoint s c))) hs, hA])

/-- The inverse image of upright points is made of the points of the two slots over them. -/
lemma preimage_upright (A : Set (ℝ × ℂ)) (k : Fin G.numPieces) :
    scalePoint (W.size / 4) ''
        (G.framedProj k ⁻¹' (b.point '' ((fun q => (q, ((0 : ℝ), Complex.I))) '' A))) =
      sigmaPart (A := fun k => FramedPoint (G.piece k).punctured) (W.sides.piece true)
          ((W.slot true).frame '' W.sideSet A true) k ∪
        sigmaPart (A := fun k => FramedPoint (G.piece k).punctured) (W.sides.piece false)
          ((W.slot false).frame '' W.sideSet A false) k := by
  have ha : W.size / 4 ≠ 0 := by linarith [W.size_pos]
  have up : ∀ s c, 0 ≤ c.1 → G.framedProj (W.sides.piece s)
      (scalePoint (W.size / 4)⁻¹ ((W.slot s).frame c)) =
        b.point (W.bandPoint s c, ((0 : ℝ), Complex.I)) := by
    intro s c hc
    have e : scalePoint (W.size / 4)⁻¹ ((W.slot s).frame c) =
        ⟨(W.slot s).point c, ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩ := by
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show (W.size / 4)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 2)), W.size / 4) = ((0, 1) : _ × ℝ)
      have : W.size ≠ 0 := W.size_pos.ne'
      simp [this]
    have h1 := point_upright b (W.bandPoint s c) 1
    rw [Complex.ofReal_one, one_mul] at h1
    rw [e, h1, ← W.thickProj_point s hc]
    exact G.framedProj_vertical _ _ _ _
  have back : ∀ s c, scalePoint (W.size / 4) (scalePoint (W.size / 4)⁻¹ ((W.slot s).frame c)) =
      (W.slot s).frame c := fun s c =>
    Bundle.TotalSpace.ext rfl (heq_of_eq (smul_inv_smul₀ ha _))
  have hsplit : ∀ (f : Bool → Set (FramedPoint (G.piece k).punctured)) q,
      q ∈ f true ∪ f false ↔ ∃ s, q ∈ f s := fun f q => by simp [or_comm]
  ext q
  rw [hsplit fun s => sigmaPart (A := fun k => FramedPoint (G.piece k).punctured) (W.sides.piece s)
    ((W.slot s).frame '' W.sideSet A s) k]
  constructor
  · rintro ⟨p, ⟨_, ⟨a, ha', rfl⟩, hp⟩, rfl⟩
    obtain ⟨s, c, hc, e, hca⟩ := W.exists_point (k := k) (z := p.proj) (q := a)
      (congrArg (fun w : FramedPoint S.punctured => w.proj) hp).symm
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
    refine ⟨s, ?_⟩
    rw [sigmaPart_self]
    refine ⟨c, ⟨hc, hca ▸ ha'⟩, ?_⟩
    rw [← back, G.framedProj_injective_at (q := p) (eq_of_heq e')
      (by rw [up s c hc, hca]; exact hp.symm)]
  · rintro ⟨s, h⟩
    obtain ⟨_, ⟨c, ⟨hc, hcA⟩, rfl⟩, e⟩ := h
    obtain ⟨rfl, e⟩ := Sigma.mk.inj e
    obtain rfl := eq_of_heq e
    exact ⟨_, ⟨_, ⟨_, hcA, rfl⟩, (up s c hc).symm⟩, back s c⟩

/-- Lifts of a tangle that is upright in the window fill the two slots. -/
theorem isFilled_pair {K : Set (FramedPoint S.punctured)} (hK : W.Avoids K)
    {A : Set (ℝ × ℂ)} {sgn : S.punctured × ℝ → ℤˣ}
    {T : ∀ k, StatedTangle (G.piece k).punctured}
    (hT : ∀ k, (T k).support = G.framedProj k ⁻¹'
      (K ∪ b.point '' ((fun q => (q, ((0 : ℝ), Complex.I))) '' A)))
    (hst : ∀ k p, (T k).state p = sgn (G.thickProj k ((T k).endPoint p).proj)) :
    (W.pair hK sgn).IsFilled (W.sideSigned A sgn)
      fun k => (T k).scale (div_pos W.size_pos four_pos) := by
  intro k
  refine ⟨?_, ?_⟩
  · rw [StatedTangle.support_scale, hT k, preimage_union, image_union, W.preimage_upright A k,
      union_assoc]
    rfl
  · ext e
    have hA := W.preimage_upright A k
    have hmem : ∀ x, (∃ q ∈ (T k).support, q.proj = x) ↔
        (∃ q ∈ G.framedProj k ⁻¹' K, q.proj = x) ∨ ∃ s, ∃ c ∈ W.sideSet A s,
          (⟨k, x⟩ : Σ k, (G.piece k).punctured × ℝ) = ⟨W.sides.piece s, (W.slot s).point c⟩ := by
      intro x
      constructor
      · rintro ⟨q, hq, rfl⟩
        rw [hT k] at hq
        rcases hq with hq | hq
        · exact .inl ⟨q, hq, rfl⟩
        have h := hA.subset (mem_image_of_mem _ hq)
        rcases h with h | h <;> obtain ⟨_, ⟨c, hc, rfl⟩, e⟩ := h <;>
          exact .inr ⟨_, c, hc, (congrArg (fun p : Σ k, FramedPoint (G.piece k).punctured =>
            (⟨p.1, p.2.proj⟩ : Σ k, (G.piece k).punctured × ℝ)) e).symm⟩
      · rintro (⟨q, hq, rfl⟩ | ⟨s, c, hc, e⟩)
        · exact ⟨q, (hT k).ge (.inl hq), rfl⟩
        obtain ⟨rfl, e⟩ := Sigma.mk.inj e
        obtain ⟨p, hp, hpc⟩ := hA.ge (show (W.slot s).frame c ∈ _ by
          cases s
          exacts [.inr (by rw [sigmaPart_self]; exact mem_image_of_mem _ hc),
            .inl (by rw [sigmaPart_self]; exact mem_image_of_mem _ hc)])
        exact ⟨p, (hT (W.sides.piece s)).ge (.inr hp),
          (congrArg (fun w : FramedPoint _ => w.proj) hpc).trans (eq_of_heq e).symm⟩
    constructor
    · rintro ⟨p, rfl⟩
      obtain h | ⟨s, c, hc, e⟩ := (hmem _).1 ⟨_, (T k).endPoint_mem_support p, rfl⟩
      · exact .inl (.inl ⟨h, (T k).isTangleBand.end_boundary p.1 p.2, hst k p⟩)
      obtain ⟨rfl, e⟩ := Sigma.mk.inj e
      have e' := eq_of_heq e
      have h0 : c.1 = 0 := by
        by_contra h0
        have hb := (T (W.sides.piece s)).isTangleBand.end_boundary p.1 p.2
        change (𝓡∂ 2).IsBoundaryPoint ((T _).endPoint p).proj.1 at hb
        rw [e'] at hb
        exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((W.slot s).isInteriorPoint_surf (lt_of_le_of_ne hc.1 (Ne.symm h0)) _) hb
      have hmem' : ((((T _).scale (div_pos W.size_pos four_pos)).endPoint p).proj,
          (T (W.sides.piece s)).state p) ∈
            (W.pair hK sgn).endsOf (W.sideSigned A sgn s) s (W.sides.piece s) := by
        rw [SlotPair.endsOf]
        refine (sigmaPart_self (A := fun k => ((G.piece k).punctured × ℝ) × ℤˣ)
          (W.sides.piece s) _).ge ⟨(c, sgn (b.thick (W.bandPoint s c))), ⟨hc, h0, rfl⟩, ?_⟩
        refine Prod.ext e'.symm ?_
        show sgn (b.thick (W.bandPoint s c)) = (T (W.sides.piece s)).state p
        refine Eq.trans ?_ (hst _ p).symm
        rw [← W.thickProj_point s hc.1, ← e']
      cases s
      exacts [.inr hmem', .inl (.inr hmem')]
    · intro he
      suffices h : (∃ q ∈ (T k).support, q.proj = e.1) ∧ (𝓡∂ 2).IsBoundaryPoint e.1.1 ∧
          e.2 = sgn (G.thickProj k e.1) by
        obtain ⟨⟨q, hq, hqe⟩, hb, hs⟩ := h
        obtain ⟨p, rfl⟩ := (T k).exists_endPoint_of_mem_support hq (hqe ▸ hb)
        exact ⟨p, Prod.ext hqe ((hst k p).trans (by rw [hs, ← hqe]))⟩
      have side : ∀ s, e ∈ (W.pair hK sgn).endsOf (W.sideSigned A sgn s) s k →
          (∃ q ∈ (T k).support, q.proj = e.1) ∧ (𝓡∂ 2).IsBoundaryPoint e.1.1 ∧
            e.2 = sgn (G.thickProj k e.1) := by
        rintro s ⟨_, ⟨⟨c, a⟩, ⟨hc, h0, ha⟩, rfl⟩, h⟩
        obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        obtain rfl := eq_of_heq h
        simp only at ha
        subst ha
        refine ⟨(hmem _).2 (.inr ⟨s, c, hc, rfl⟩), ?_, ?_⟩
        · show (𝓡∂ 2).IsBoundaryPoint ((W.slot s).surf c.1 c.2.1)
          rw [show c.1 = 0 from h0]
          exact (W.slot s).isBoundaryPoint_surf_zero _
        · exact congrArg sgn (W.thickProj_point s hc.1).symm
      rcases he with (⟨h, hb, hs⟩ | he) | he
      exacts [⟨(hmem _).2 (.inl h), hb, hs⟩, side true he, side false he]

end CutWindow

end Canon.Skein.Splitting

end
