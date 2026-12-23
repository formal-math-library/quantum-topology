import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.DisjointUnion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsFaces
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNet
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarClass
import Canon.Other.Proofs.TQFT.NonSemisimple.Pants

/-!
# The graph of pants read in the slice

Pants lie in space with their graph in the upper half of the plane `y = 0`. Read in the
coordinates of that plane the coupon and the arcs are a net in the slice: every free end leaves
its sphere normally, in the direction of the round pants, as it has the sign and vector of the
same marked point.

## Main definitions

* `Canon.RoundPants.slotPort`: the end of each round arc that lies on the coupon.

## Main results

* `Canon.DecoratedCobordism.IsPlanarIn.exists_sliceSquare`,
  `Canon.DecoratedCobordism.IsPlanarIn.exists_sliceArc`: a coupon and an arc read in the plane.
* `Canon.DecoratedCobordism.IsPants.exists_planeNet`
-/

noncomputable section

open Set Function Metric Module Complex
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The end of each of the six arcs that lies on the coupon, if any. -/
def slotPort : Fin 6 → Option (Fin 2) := ![none, none, none, some 1, some 0, some 0]

variable {k l : ℤ} {r : ℕ} [r.AtLeastTwo]

theorem slotPort_of_endpoint_inl {i : Fin (slots k l).length} {b : Fin 2}
    {c : Σ _ : Fin 1, (label k l r).Port} (h : endpoint k l r (i, b) = Sum.inl c) :
    slotPort (slot k l i) = some b := by
  rcases endpoint_eq_inl k l r h with ⟨hi, rfl⟩ | ⟨hi | hi, rfl⟩ <;> rw [hi] <;> rfl

theorem slotPort_of_endpoint_inr {i : Fin (slots k l).length} {b : Fin 2}
    {x : Fin ((source k l r).numPoints + (target k l r).numPoints)}
    (h : endpoint k l r (i, b) = Sum.inr x) : slotPort (slot k l i) ≠ some b := by
  have key : ∀ p, slotPort (sphereEnd p).1 ≠ some (sphereEnd p).2 := by decide
  rw [endpoint_eq_iff] at h
  change sphereEnd (pointSite k l r (endEquiv k l r x)) = (slot k l i, b) at h
  intro e
  exact key _ (by rw [h]; exact e)

theorem planeFraming_slicePoint (q : ℂ) :
    planeFraming (slicePoint q) = slicePoint (I * q) := by
  ext m
  fin_cases m <;> simp [planeFraming]

/-- The round arcs leave the spheres along the radii. -/
theorem exists_radial_speed (δ : ℝ) (i : Fin 6) (b : Fin 2) (h : slotPort i ≠ some b) :
    ∃ a : ℝ, a ≠ 0 ∧ sliceCoord (speed δ i (b : ℕ)) =
      a • (sliceCoord (core δ i (b : ℕ)) - sphereCentre (sliceCoord (core δ i (b : ℕ)))) := by
  have hk : (0 : ℝ) < 3 / 2 - squareHalf := hspeed
  have hc : ∀ q : ℂ, sphereCentre q =
      if q.re ^ 2 + q.im ^ 2 = 16 then 0 else if q.re < 0 then -2 else 2 := fun q ↦ by
    refine if_congr ?_ rfl rfl
    rw [← sq_eq_sq₀ (norm_nonneg q) (by norm_num : (0 : ℝ) ≤ 4), Complex.sq_norm,
      Complex.normSq_apply]
    norm_num [sq]
  refine ⟨![![-1 / 8, -1 / 2], ![3, -3], ![1 / 2, 1 / 8],
    ![-(3 / 2 - squareHalf) / 4, 1], ![1, -(3 / 2 - squareHalf)],
    ![1, -(3 / 2 - squareHalf)]] i b, ?_, Complex.ext ?_ ?_⟩ <;>
    fin_cases i <;> fin_cases b <;>
    first
    | exact absurd rfl h
    | (simp [hc, core, speed, coreX, coreZ, speedX, speedZ, bend] <;> ring_nf <;> norm_num <;>
         linarith)

/-- A framed point that is an end of an arc both of the round graph and of one that lies in space
parallel to the plane gives both the same velocity, up to a positive factor. -/
private theorem exists_pos_velocity {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {ι : M.Carrier → V} (hι : ContMDiff (collarModel 2) (𝓡 3) ∞ ι)
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    {F : X → M.Carrier} (hF : MDifferentiable (𝓡 2) (collarModel 2) F)
    {F₀ : X → domain.Space} (hF₀ : MDifferentiable (𝓡 2) (collarModel 2) F₀)
    (hFF : ι ∘ F = domain.val ∘ F₀) {p : TangentBundle (𝓡 2) X} {s : Bool}
    {c c₀ : UnrolledWeightModule r} {j : Fin M.graph.numEdges} {i : Fin (slots k l).length}
    {b : Fin 2} (hm : IsMarkedEnd M.graph F p s c j b)
    (hm₀ : IsMarkedEnd (graph k l r) F₀ p s c₀ i b) {w : ℂ} {a : ℝ} (ha : 0 < a)
    (hband : differential (collarModel 2) (𝓡 3) ι (M.graph.curve (Sum.inr j) ((b : ℕ) : ℝ))
      (M.graph.edge j ((b : ℕ) : ℝ)).2 = a • slicePoint (I * w)) :
    ∃ a : ℝ, 0 < a ∧ w = a • sliceCoord (speed (offset k l) (slot k l i) (b : ℕ)) := by
  obtain ⟨-, hp, -, a₁, ha₁, he⟩ := hm
  obtain ⟨-, hp₀, -, a₀, ha₀, he₀⟩ := hm₀
  have hd : ∀ v : EuclideanSpace ℝ (Fin 2), differential (collarModel 2) (𝓡 3) ι (F p.proj)
      (differential (𝓡 2) (collarModel 2) F p.proj v) =
        differential (collarModel 2) (𝓡 3) domain.val (F₀ p.proj)
          (differential (𝓡 2) (collarModel 2) F₀ p.proj v) := fun v ↦ by
    have h1 := mfderiv_comp p.proj ((hι (F p.proj)).mdifferentiableAt (by simp)) (hF p.proj)
    have h2 := mfderiv_comp p.proj
      ((domain.contMDiff_val (F₀ p.proj)).mdifferentiableAt (by simp)) (hF₀ p.proj)
    rw [hFF] at h1
    exact DFunLike.congr_fun (h1.symm.trans h2) v
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
  have hz : speed (offset k l) (slot k l i) (b : ℕ) =
      slicePoint (sliceCoord (speed (offset k l) (slot k l i) (b : ℕ))) :=
    (slicePoint_sliceCoord rfl).symm
  set Y := differential (collarModel 2) (𝓡 3) domain.val (F₀ p.proj)
    (differential (𝓡 2) (collarModel 2) F₀ p.proj ((if s then (1 : ℝ) else -1) • p.2))
  set c := bandScale (slot k l i) ((b : ℕ) : ℝ)
  have hc : 0 < c := bandScale_pos _ hb
  have e₀ : slicePoint (I * sliceCoord (speed (offset k l) (slot k l i) (b : ℕ))) =
      (a₀ / c) • Y := by
    rw [← planeFraming_slicePoint, ← hz, div_eq_inv_mul, mul_smul]
    refine eq_inv_smul_iff₀ hc.ne' |>.2 ?_
    refine ((differential_val_band (offset_mem k l) hb).symm).trans ?_
    refine (congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) domain.val z _) hp₀).trans ?_
    refine (congrArg _ he₀).trans ?_
    exact map_smul _ _ _
  have e₁ : a • slicePoint (I * w) = a₁ • Y := by
    rw [← hband]
    refine (congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) ι z _) hp).trans ?_
    refine (congrArg _ he).trans ((map_smul _ _ _).trans (congrArg _ (hd _)))
  refine ⟨a₁ / a / (a₀ / c), by positivity, mul_left_cancel₀ I_ne_zero (slicePoint_injective ?_)⟩
  rw [mul_smul_comm, map_smul, e₀, smul_smul, div_mul_cancel₀ _ (div_pos ha₀ hc).ne']
  rw [← inv_smul_smul₀ ha.ne' (slicePoint (I * w)), e₁, smul_smul, ← div_eq_inv_mul]

end Canon.RoundPants

namespace Canon.DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo]

/-- A point of the graph on the boundary is a free end of an arc. -/
theorem exists_free_end {S T : DecoratedSurface r} (M : DecoratedCobordism S T) {z : M.Carrier}
    (hz : z ∈ M.graph.image) (hz' : z ∈ (collarModel 2).boundary M.Carrier) :
    ∃ j b x, M.graph.endpoint (j, b) = Sum.inr x ∧
      (M.graph.edge j ((b : ℕ) : ℝ)).proj = z := by
  rcases M.image_inter_boundary.le ⟨hz, hz'⟩ with ⟨_, ⟨q, rfl⟩, rfl⟩ | ⟨_, ⟨q, rfl⟩, rfl⟩
  · obtain ⟨⟨j, b⟩, hjb⟩ := M.graph.endpoint.surjective (Sum.inr (M.endEquiv.symm (Sum.inl q)))
    have h := M.isMarkedEnd j b _ hjb
    rw [Equiv.apply_symm_apply] at h
    exact ⟨j, b, _, hjb, h.1.2.1⟩
  · obtain ⟨⟨j, b⟩, hjb⟩ := M.graph.endpoint.surjective (Sum.inr (M.endEquiv.symm (Sum.inr q)))
    have h := M.isMarkedEnd j b _ hjb
    rw [Equiv.apply_symm_apply] at h
    exact ⟨j, b, _, hjb, h.1.2.1⟩

namespace IsPlanarIn

variable {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
  {D : Set (EuclideanSpace ℝ (Fin 3))} {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)}

/-- A coupon of a planar cobordism read in the plane, with its derivative. -/
theorem exists_sliceSquare (hι : M.IsPlanarIn D ι) (c : Fin M.graph.numCoupons) :
    ∃ sq : ℝ × ℝ → ℂ, ContDiff ℝ ∞ sq ∧ ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      ι (M.graph.coupon c p) = slicePoint (sq p) ∧ ∀ v, slicePoint (fderiv ℝ sq p v) =
        differential (collarModel 2) (𝓡 3) ι (M.graph.coupon c p)
          (differential 𝓘(ℝ, ℝ × ℝ) (collarModel 2) (M.graph.coupon c) p v) := by
  obtain ⟨hιs, -, -, -, -, hgraph, -, -⟩ := hι
  set Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := ι ∘ M.graph.coupon c
  have hQ : ContDiff ℝ ∞ Q := (hιs.comp (M.graph.smooth_coupon c)).contDiff
  have hsq : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Q p = slicePoint (sliceCoord (Q p)) := fun p hp ↦
    (slicePoint_sliceCoord (hgraph _ (Or.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩))).1).symm
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ × ℝ) 1) := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, show (1 : ℝ × ℝ) = ((1 : ℝ), (1 : ℝ))
      from rfl, ← Icc_prod_Icc]
    exact (uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc one_pos)
  refine ⟨sliceCoord ∘ Q, sliceCoord.contDiff.comp hQ, fun p hp ↦ ⟨hsq p hp, fun v ↦ ?_⟩⟩
  have h1 := (hQ.differentiable (by simp) p).hasFDerivAt
  have h2 := (hU p hp).eq h1.hasFDerivWithinAt
    (((slicePoint.comp sliceCoord).hasFDerivAt.comp p h1).hasFDerivWithinAt.congr
      (fun q hq ↦ hsq q hq) (hsq p hp))
  have h3 := mfderiv_comp p ((hιs _).mdifferentiableAt (by simp))
    ((M.graph.smooth_coupon c p).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h3
  rw [(sliceCoord.hasFDerivAt.comp p h1).fderiv]
  exact (DFunLike.congr_fun h2 v).symm.trans (DFunLike.congr_fun h3 v)

/-- An arc of a planar cobordism read in the plane, with its velocity and its field to the left. -/
theorem exists_sliceArc (hι : M.IsPlanarIn D ι) (j : Fin M.graph.numEdges) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ι (M.graph.curve (Sum.inr j) t) = slicePoint (g t) ∧
      differential (collarModel 2) (𝓡 3) ι (M.graph.curve (Sum.inr j) t)
        (M.graph.velocity (Sum.inr j) t) = slicePoint (deriv g t) ∧
      ∃ a : ℝ, 0 < a ∧ differential (collarModel 2) (𝓡 3) ι (M.graph.curve (Sum.inr j) t)
        (M.graph.band (Sum.inr j) t).2 = a • slicePoint (I * deriv g t) := by
  obtain ⟨hιs, -, -, -, -, hgraph, hband, -⟩ := hι
  have hI : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcurve : ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (M.graph.curve (Sum.inr j)) (Icc 0 1) :=
    (Bundle.contMDiff_proj (IB := collarModel 2)
      (TangentSpace (collarModel 2) : M.Carrier → Type _)).comp_contMDiffOn (M.graph.smooth_edge j)
  obtain ⟨Γ, hΓ, hΓeq⟩ := exists_contDiff_eqOn_Icc zero_lt_one
    (hιs.comp_contMDiffOn hcurve).contDiffOn
  have hpl : ∀ t ∈ Icc (0 : ℝ) 1, Γ t = slicePoint (sliceCoord (Γ t)) := fun t ht ↦ by
    rw [hΓeq ht, comp_apply, slicePoint_sliceCoord
      (hgraph (M.graph.curve (Sum.inr j) t)
        (Or.inl (mem_iUnion.2 ⟨Sum.inr j, t, ht, rfl⟩))).1]
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, differential (collarModel 2) (𝓡 3) ι
      (M.graph.curve (Sum.inr j) t) (M.graph.velocity (Sum.inr j) t) =
        slicePoint (deriv (sliceCoord ∘ Γ) t) := fun t ht ↦ by
    have h1 := (hΓ.differentiable (by simp) t).hasDerivAt
    have h2 := (hI t ht).eq_deriv (s := Icc (0 : ℝ) 1) h1.hasDerivWithinAt
      ((((slicePoint.comp sliceCoord).hasFDerivAt.comp_hasDerivAt t h1).hasDerivWithinAt).congr
        hpl (hpl t ht))
    have hc := mfderiv_comp_mfderivWithin t
      ((hιs (M.graph.curve (Sum.inr j) t)).mdifferentiableAt (by simp))
      ((hcurve t ht).mdifferentiableWithinAt (by simp)) (hI t ht).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at hc
    rw [(sliceCoord.hasFDerivAt.comp_hasDerivAt t h1).deriv]
    refine Eq.trans ?_ h2
    rw [← h1.hasDerivWithinAt.derivWithin (hI t ht), derivWithin_congr hΓeq (hΓeq ht),
      ← fderivWithin_derivWithin]
    exact (DFunLike.congr_fun hc (1 : ℝ)).symm
  refine ⟨sliceCoord ∘ Γ, sliceCoord.contDiff.comp hΓ, fun t ht ↦
    ⟨(hΓeq ht).symm.trans (hpl t ht), hvel t ht, ?_⟩⟩
  obtain ⟨a, ha, h⟩ := hband (Sum.inr j) t ht
  exact ⟨a, ha, h.trans (by rw [hvel t ht, RoundPants.planeFraming_slicePoint])⟩

end IsPlanarIn

open RoundPants

variable {k l : ℤ} {M : DecoratedCobordism (source k l r) (target k l r)}

/-- The coupon and the arcs of pants, read in the plane, are a net in the slice with the framing
to the left, whose free ends are those of the round arcs with speeds in the same directions. -/
theorem IsPants.exists_planeNet (hM : M.IsPants k l) {ι : M.Carrier → EuclideanSpace ℝ (Fin 3)}
    (hι : M.IsPlanarIn region ι)
    (hl : ∀ x, ι (M.bordism.inFace (Sum.inl x)) = leftCentre + Subtype.val x)
    (hr : ∀ x, ι (M.bordism.inFace (Sum.inr x)) = rightCentre + Subtype.val x)
    (ho : ∀ y, ι (M.bordism.outFace y) = (4 : ℝ) • Subtype.val y)
    (e : Fin (slots k l).length ≃ Fin M.graph.numEdges)
    (hfree : ∀ i b x, endpoint k l r (i, b) = Sum.inr x →
      ∃ x', M.graph.endpoint (e i, b) = Sum.inr x' ∧
        ι (M.graph.edge (e i) (b : ℕ)).proj = core (offset k l) (slot k l i) (b : ℕ))
    (hport : ∀ i b c, endpoint k l r (i, b) = Sum.inl c →
      ∃ c', M.graph.endpoint (e i, b) = Sum.inl c') :
    ∃ (sq : ℝ × ℝ → ℂ) (arc : Fin (slots k l).length → ℝ → ℂ)
      (pos : Fin (slots k l).length → ℝ × ℝ),
      IsPlaneNet sq arc (slotPort ∘ slot k l) pos ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ι (M.graph.coupon c p) = slicePoint (sq p)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ι (M.graph.curve (Sum.inr (e i)) t) = slicePoint (arc i t) ∧
        differential (collarModel 2) (𝓡 3) ι (M.graph.curve (Sum.inr (e i)) t)
          (M.graph.velocity (Sum.inr (e i)) t) = slicePoint (deriv (arc i) t) ∧
        ∃ a : ℝ, 0 < a ∧ differential (collarModel 2) (𝓡 3) ι
          (M.graph.curve (Sum.inr (e i)) t) (M.graph.band (Sum.inr (e i)) t).2 =
            a • slicePoint (I * deriv (arc i) t)) ∧
      (∀ i (b : Fin 2), slotPort (slot k l i) ≠ some b →
        arc i (b : ℕ) = sliceCoord (core (offset k l) (slot k l i) (b : ℕ)) ∧
        ∃ a : ℝ, 0 < a ∧ deriv (arc i) (b : ℕ) =
          a • sliceCoord (speed (offset k l) (slot k l i) (b : ℕ))) ∧
      ∀ i b c p, M.graph.endpoint (e i, b) = Sum.inl ⟨c, p⟩ →
        slotPort (slot k l i) = some b ∧ pos i = (M.graph.label c).portPoint p := by
  obtain ⟨-, -, -, hC, -, ⟨hsum, hlabel⟩, -, -⟩ := hM
  have hι' : M.IsPlanarIn RoundRegion.pants.closed ι := by
    rw [RoundRegion.closed_pants]; exact hι
  obtain ⟨hιs, hιinj, hιd, -, hrange, hgraph, -, -⟩ := id hι
  have : Subsingleton (Fin M.graph.numCoupons) := by rw [hC]; infer_instance
  -- the faces are those of the round pants
  have hin : ∀ x : (source k l r).surface.carrier,
      ι (M.bordism.inFace x) = domain.val (RoundPants.bordism.inFace x) := fun x ↦ by
    rcases x with x | x
    · exact (hl x).trans (val_inFace_inl x).symm
    · exact (hr x).trans (val_inFace_inr x).symm
  have hout : ∀ y : (target k l r).surface.carrier,
      ι (M.bordism.outFace y) = domain.val (RoundPants.bordism.outFace y) := fun y ↦
    (ho y).trans (val_outFace y).symm
  have hsphere : ∀ z, z ∈ (collarModel 2).boundary M.Carrier →
      ∀ q, ι z = slicePoint q → q ∉ slice := fun z hz q hq hmem ↦ by
    obtain ⟨hz0, h0, h1, h2⟩ := mem_slice.1 hmem
    obtain ⟨y, hy, e'⟩ : ∃ y ∈ (collarModel 2).boundary domain.Space, domain.val y = ι z := by
      rw [M.bordism.boundary_eq] at hz
      rcases hz with ⟨⟨x, a⟩, ha, rfl⟩ | ⟨⟨x, a⟩, ha, rfl⟩ <;> obtain rfl : a = 0 := ha
      · exact ⟨_, RoundPants.bordism.inFace_mem_boundary x, (hin x).symm⟩
      · exact ⟨_, RoundPants.bordism.outFace_mem_boundary x, (hout x).symm⟩
    have := norm_val_of_mem_boundary hy
    rw [e', hq, norm_slicePoint, (norm_slicePoint_sub q).1, (norm_slicePoint_sub q).2] at this
    rcases this with h | h | h <;> linarith
  have hinner : ∀ z q, ι z = slicePoint q → 0 < q.im → ι z ∈ RoundRegion.pants.inner →
      q ∈ slice := fun z q hq hpos h ↦ by
    rw [← RoundRegion.pants.interior_closed, RoundRegion.closed_pants] at h
    rw [slice_eq]
    exact ⟨hq ▸ h, hpos⟩
  have hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, M.graph.coupon c p ∈ M.graph.image :=
    fun c p hp ↦ Or.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩)
  have hedge : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, M.graph.curve (Sum.inr j) t ∈ M.graph.image :=
    fun j t ht ↦ Or.inl (mem_iUnion.2 ⟨Sum.inr j, t, ht, rfl⟩)
  -- the square and the arcs
  set c₀ : Fin M.graph.numCoupons := ⟨0, by omega⟩
  obtain ⟨sq, hsqs, hsq⟩ := hι.exists_sliceSquare c₀
  choose arc harcs harc using fun i ↦ hι.exists_sliceArc (e i)
  have hfree_end : ∀ i (b : Fin 2), slotPort (slot k l i) ≠ some b →
      arc i (b : ℕ) = sliceCoord (core (offset k l) (slot k l i) (b : ℕ)) ∧
      (∃ a : ℝ, 0 < a ∧ deriv (arc i) (b : ℕ) =
        a • sliceCoord (speed (offset k l) (slot k l i) (b : ℕ))) ∧
      M.graph.curve (Sum.inr (e i)) (b : ℕ) ∈ (collarModel 2).boundary M.Carrier := fun i b hb ↦ by
    cases hx : endpoint k l r (i, b) with
    | inl c => exact absurd (slotPort_of_endpoint_inl hx) hb
    | inr x =>
      obtain ⟨x', hx', hpos⟩ := hfree i b x hx
      have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
      obtain ⟨a, ha, hb'⟩ := (harc i _ hbI).2.2
      have hcur : slicePoint (arc i (b : ℕ)) = core (offset k l) (slot k l i) (b : ℕ) :=
        (harc i _ hbI).1.symm.trans hpos
      refine ⟨by rw [← hcur, sliceCoord_slicePoint], ?_⟩
      have hm₀ := isMarkedEnd_endEquiv k l r i b x hx
      have hm := M.isMarkedEnd (e i) b x' hx'
      rcases hq₀ : RoundPants.endEquiv k l r x with q₀ | q₀ <;> rw [hq₀] at hm₀ <;>
        rcases hq : M.endEquiv x' with q | q <;> rw [hq] at hm
      · obtain rfl : q = q₀ := (source k l r).injective_point (M.bordism.injective_inFace (hιinj
          (by rw [← hm.1.2.1, hpos, hin]
              exact ((val_band (offset_mem k l) hbI).symm.trans (congrArg domain.val hm₀.1.2.1)))))
        refine ⟨exists_pos_velocity hιs (M.bordism.contMDiff_inFace.mdifferentiable (by simp))
          (RoundPants.bordism.contMDiff_inFace.mdifferentiable (by simp)) (funext hin) hm.1 hm₀.1
          ha hb', ?_⟩
        rw [show M.graph.curve (Sum.inr (e i)) (b : ℕ) = _ from hm.1.2.1]
        exact M.bordism.inFace_mem_boundary _
      · refine absurd (hιinj ?_).symm (M.bordism.inFace_ne_outFace ((source k l r).point q₀).proj
          ((target k l r).point q).proj)
        rw [← hm.1.2.1, hpos, hin]
        exact ((val_band (offset_mem k l) hbI).symm.trans (congrArg domain.val hm₀.1.2.1))
      · refine absurd (hιinj ?_) (M.bordism.inFace_ne_outFace ((source k l r).point q).proj
          ((target k l r).point q₀).proj)
        rw [← hm.1.2.1, hpos, hout]
        exact ((val_band (offset_mem k l) hbI).symm.trans (congrArg domain.val hm₀.1.2.1))
      · obtain rfl : q = q₀ := (target k l r).injective_point (M.bordism.injective_outFace (hιinj
          (by rw [← hm.1.2.1, hpos, hout]
              exact ((val_band (offset_mem k l) hbI).symm.trans (congrArg domain.val hm₀.1.2.1)))))
        refine ⟨exists_pos_velocity hιs (M.bordism.contMDiff_outFace.mdifferentiable (by simp))
          (RoundPants.bordism.contMDiff_outFace.mdifferentiable (by simp)) (funext hout) hm.1 hm₀.1
          ha hb', ?_⟩
        rw [show M.graph.curve (Sum.inr (e i)) (b : ℕ) = _ from hm.1.2.1]
        exact M.bordism.outFace_mem_boundary _
  have hinl : ∀ i b c, M.graph.endpoint (e i, b) = Sum.inl c → slotPort (slot k l i) = some b :=
    fun i b c hc ↦ by
      cases hx : endpoint k l r (i, b) with
      | inl c' => exact slotPort_of_endpoint_inl hx
      | inr x =>
        obtain ⟨x', hx', -⟩ := hfree i b x hx
        exact absurd (hc.symm.trans hx') Sum.inl_ne_inr
  set pos : Fin (slots k l).length → ℝ × ℝ := fun i ↦ Option.elim (slotPort (slot k l i)) 0
    fun b ↦ Sum.elim (fun c ↦ (M.graph.label c.1).portPoint c.2) (fun _ ↦ 0)
      (M.graph.endpoint (e i, b))
  have hposeq : ∀ i b c, M.graph.endpoint (e i, b) = Sum.inl c →
      pos i = (M.graph.label c.1).portPoint c.2 := fun i b c hc ↦ by
    simp only [pos, hinl i b c hc, Option.elim_some, hc, Sum.elim_inl]
  refine ⟨sq, arc, pos, ⟨hsqs, fun p hp q hq h ↦ ?_, fun p hp u v huv ↦ ?_, fun p hp ↦ ?_,
    harcs, fun i t ht h0 ↦ ?_, ?_, fun i t ht ↦ ?_, fun i b hb ↦ ?_, fun i b hb ↦ ?_⟩,
    fun c p hp ↦ ?_, harc,
    fun i b hb ↦ ⟨(hfree_end i b hb).1, (hfree_end i b hb).2.1⟩,
    fun i b c p hc ↦ ⟨hinl i b _ hc, hposeq i b _ hc⟩⟩
  · exact congrArg Prod.snd (M.graph.injOn_coupon (x₁ := (c₀, p)) hp (x₂ := (c₀, q)) hq
      (hιinj ((hsq p hp).1.trans ((congrArg slicePoint h).trans (hsq q hq).1.symm))))
  · have h := congrArg slicePoint huv
    rw [(hsq p hp).2, (hsq p hp).2] at h
    exact M.graph.immersed_coupon c₀ p hp (hιd _ h)
  · have h := (hgraph _ (hcoupon c₀ p hp)).2
    rw [(hsq p hp).1, slicePoint_two] at h
    exact hinner _ _ (hsq p hp).1 h (hι'.coupon_mem_inner c₀ hp)
  · refine (M.graph.independent_edge (e i) t ht).ne_zero 0
      (hιd (M.graph.curve (Sum.inr (e i)) t) ?_)
    exact ((harc i t ht).2.1.trans (by rw [h0, map_zero])).trans (map_zero _).symm
  · rintro ⟨i, s⟩ hs ⟨i', t⟩ ht h
    have := M.graph.injOn_edge (x₁ := (e i, s)) hs (x₂ := (e i', t)) ht
      (hιinj ((harc i s hs).1.trans ((congrArg slicePoint h).trans (harc i' t ht).1.symm)))
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    rw [this.1, this.2]
  · have htI := Ioo_subset_Icc_self ht
    have h := (hgraph _ (hedge (e i) t htI)).2
    rw [(harc i t htI).1, slicePoint_two] at h
    refine ⟨hinner _ _ (harc i t htI).1 h (hι'.mem_inner fun hb ↦ ?_), fun ⟨p, hp, hpq⟩ ↦
      M.graph.edge_notMem_coupon (e i) t ht c₀ ⟨p, hp,
        hιinj ((hsq p hp).1.trans ((congrArg slicePoint hpq).trans (harc i t htI).1.symm))⟩⟩
    obtain ⟨j, b, x, -, hz⟩ := M.exists_free_end (hedge (e i) t htI) hb
    have := congrArg Prod.snd (M.graph.injOn_edge (x₁ := (j, ((b : ℕ) : ℝ))) (arcEnd_mem_Icc b)
      (x₂ := (e i, t)) htI hz)
    fin_cases b <;> simp at this <;> linarith [ht.1, ht.2]
  · obtain ⟨harcb, ⟨a, ha, hda⟩, hbd⟩ := hfree_end i b hb
    have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
    have hg := hgraph _ (hedge (e i) _ hbI)
    rw [(harc i _ hbI).1, slicePoint_two] at hg
    obtain ⟨a₂, ha₂, hs⟩ := exists_radial_speed (offset k l) (slot k l i) b hb
    refine ⟨hg.2, hrange ▸ (harc i _ hbI).1 ▸ mem_range_self _,
      hsphere _ hbd _ (harc i _ hbI).1,
      a * a₂, mul_ne_zero ha.ne' ha₂, ?_⟩
    rw [hda, hs, harcb, smul_smul]
  · cases hx : endpoint k l r (i, b) with
    | inr x => exact absurd hb (slotPort_of_endpoint_inr hx)
    | inl c =>
      obtain ⟨⟨c', p⟩, hc⟩ := hport i b c hx
      obtain rfl : c' = c₀ := Subsingleton.elim _ _
      have key : ∀ L, L = label k l r → ∀ q : L.Port, (L.portEnd q).2 = true ∧
          (L.portPoint q).1 ∈ Ioo (0 : ℝ) 1 ∧ (L.portPoint q).2 ∈ ({0, 1} : Set ℝ) := by
        rintro _ rfl (q | q)
        · obtain ⟨-, h1, h2⟩ := label_lower k l r q
          exact ⟨congrArg Prod.snd h1, by rw [h2]; norm_num, by rw [h2]; simp⟩
        · obtain ⟨-, h1, h2, -, -⟩ := label_upper k l r q
          refine ⟨congrArg Prod.snd h1, ⟨?_, ?_⟩, by rw [h2]; simp⟩
          · exact div_pos (by positivity) (by positivity)
          · refine (div_lt_one (by positivity)).2 ?_
            have : ((q : ℕ) : ℝ) < (label k l r).top.length := by exact_mod_cast q.isLt
            linarith
      obtain ⟨hup, hx1, hx2⟩ := key _ (hlabel _) p
      obtain ⟨-, -, hproj, a, a', hsign, hneg, hv, hn⟩ :=
        M.graph.attached (e i) b c₀ p hc
      rw [hup, if_pos rfl] at hsign
      have hbI : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := arcEnd_mem_Icc b
      have hp : (M.graph.label c₀).portPoint p ∈ Icc (0 : ℝ × ℝ) 1 := by
        simp only [mem_insert_iff, mem_singleton_iff] at hx2
        rcases hx2 with h2 | h2 <;>
          exact ⟨⟨hx1.1.le, by simp [h2]⟩, hx1.2.le, by simp [h2]⟩
      rw [hposeq i b _ hc]
      set q := (M.graph.label c₀).portPoint p
      have hat : arc i (b : ℕ) = sq q := slicePoint_injective ((harc i _ hbI).1.symm.trans
        ((congrArg ι hproj).trans (hsq q hp).1))
      have hd : deriv (arc i) (b : ℕ) = a • fderiv ℝ sq q (0, 1) := slicePoint_injective <| by
        rw [map_smul, (hsq q hp).2, ← (harc i _ hbI).2.1]
        refine (congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) ι z _) hproj).trans ?_
        exact (congrArg _ hv).trans (map_smul _ _ _)
      obtain ⟨β, hβ, hβb⟩ := (harc i _ hbI).2.2
      have hu : β • (I * deriv (arc i) (b : ℕ)) = a' • fderiv ℝ sq q (1, 0) :=
        slicePoint_injective <| by
          rw [map_smul, map_smul, (hsq q hp).2, ← hβb]
          refine (congrArg (fun z ↦ differential (collarModel 2) (𝓡 3) ι z _) hproj).trans ?_
          exact (congrArg _ hn).trans (map_smul _ _ _)
      have ha' : a' < 0 := neg_of_mul_neg_right hneg hsign.le
      refine ⟨hx1, hx2, hat, ⟨a, hsign, hd⟩, -(β * a / a'),
        neg_pos.2 (div_neg_of_pos_of_neg (mul_pos hβ hsign) ha'), ?_⟩
      rw [hd] at hu
      have : fderiv ℝ sq q (1, 0) = (β * a / a') • (I * fderiv ℝ sq q (0, 1)) := by
        rw [← inv_smul_smul₀ ha'.ne (fderiv ℝ sq q (1, 0)), ← hu, mul_smul_comm, smul_smul,
          smul_smul, div_eq_inv_mul, mul_assoc]
      rw [this, mul_smul_comm, ← mul_assoc, I_mul_I, neg_one_mul, smul_neg, neg_smul]
  · obtain rfl : c = c₀ := Subsingleton.elim _ _
    exact (hsq p hp).1

end Canon.DecoratedCobordism

end
