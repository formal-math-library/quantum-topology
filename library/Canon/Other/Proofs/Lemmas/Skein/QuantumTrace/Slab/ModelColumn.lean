import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabBox
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelRelations
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.TrivialLoop
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Columns over the model triangle in the slab

The slab band of a tangle over the model triangle consists of the images of its framed points. A
column over a positive plane chart of the triangle, read in strip coordinates and carried to the
slab, is a chart of the open slab that keeps the orientation, since the two changes of coordinates
both reverse it. So tangles that agree in such a column have slab bands with the models in one
chart.

## Main results

* `Canon.QuantumTrace.slabFramedPoints_tangleSlab`
* `Canon.QuantumTrace.exists_isSlabChart_of_isColumn`
* `Canon.QuantumTrace.modelValue_kauffman`: the Kauffman relation from that of slab bands with
  models in one chart.
* `Canon.QuantumTrace.modelValue_trivialLoop`: the value of a trivial loop.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology

namespace Canon.QuantumTrace

open Skein StripModel
open Skein.Bigon (Spot dom stripPlane stripScale stripVelocity hasDerivAt_stripPlane
  stripScale_pos val_stripPoint)

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev P := EuclideanSpace ℝ (Fin 2)

/-- A framed point over the model triangle in the slab, with its vector. -/
def slabFramed (f : FramedPoint (surface false).punctured) : E × E :=
  (slabPoint (frameCoord false f).1, slabVector (frameCoord false f).1 (frameCoord false f).2)

/-- The points of the slab band of a tangle are the images of its framed points. -/
theorem slabFramedPoints_tangleSlab (T : Skein.Tangle (surface false).punctured) :
    slabFramedPoints (tangleSlab T).1 (tangleSlab T).2 = slabFramed '' T.support := by
  simp only [slabFramedPoints, tangleSlab, Skein.Tangle.support, image_union, image_iUnion,
    image_image, ← range_comp, iUnion_sum, slabTimes, Sum.elim_inl, Sum.elim_inr, image_univ]
  rw [union_comm]
  rfl

/-- A vertical vector in strip coordinates. -/
theorem frameCoord_vertical (q : (surface false).punctured × ℝ) (a : ℝ) :
    frameCoord false ⟨q, ((0 : P), a)⟩ = (coordAt false q, (0, 0, a)) := by
  refine Prod.ext rfl ?_
  have hm := coordAt_mem (b := false) q
  show coordDeriv false q ((0 : P), a) = (0, 0, a)
  rw [← pointDeriv_vertical hm a]
  have h := coordDeriv_pointDeriv hm (0, 0, a)
  rwa [pointAt_coordAt] at h

section Chart

open scoped ContDiff

variable {ψ : P → (surface false).punctured}
  (hψ : IsPositivePlaneChart (surface false).puncturedOrientation ψ)

/-- The strip coordinates of a chart of the model triangle. -/
def chartCoord (ψ : P → (surface false).punctured) (v : P) : Spot := coordAt false (ψ v, 0)

include hψ

lemma contDiff_chartCoord : ContDiff ℝ ∞ (chartCoord ψ) :=
  ((contMDiff_coordAt false).comp (hψ.2.1.prodMk contMDiff_const)).contDiff

omit hψ in
lemma val_chart (v : P) : SmoothDisc.val (ψ v).1 =
    planeSwap (stripPlane (chartCoord ψ v).1 (chartCoord ψ v).2.1) := by
  have hm := coordAt_mem (b := false) (ψ v, (0 : ℝ))
  have e : ψ v = (pointAt false (chartCoord ψ v)).1 :=
    (congrArg Prod.fst (pointAt_coordAt (ψ v, (0 : ℝ)))).symm
  exact ((congrArg (fun z : (surface false).punctured => SmoothDisc.val z.1) e).trans
    (congrArg SmoothDisc.val (pointAt_fst_val hm))).trans
      ((val_discSwap _).trans (congrArg planeSwap (val_stripPoint hm.1 _)))

/-- In strip coordinates, with the position across first, a positive chart reverses the
orientation. -/
lemma chartCoord_fderiv_neg (v : P) :
    (fderiv ℝ (chartCoord ψ) v (EuclideanSpace.single 0 1)).1 *
        (fderiv ℝ (chartCoord ψ) v (EuclideanSpace.single 1 1)).2.1 -
      (fderiv ℝ (chartCoord ψ) v (EuclideanSpace.single 0 1)).2.1 *
        (fderiv ℝ (chartCoord ψ) v (EuclideanSpace.single 1 1)).1 < 0 := by
  set G : P → P := fun w => SmoothDisc.val (ψ w).1
  have hG : G = fun w => planeSwap (stripPlane (chartCoord ψ w).1 (chartCoord ψ w).2.1) :=
    funext fun w => val_chart w
  have hcd := contDiff_chartCoord hψ
  have hGd : Differentiable ℝ G := by
    rw [hG]
    refine (contDiff_planeSwap (n := ∞)).differentiable (by simp) |>.comp ?_
    exact (contDiff_iff_contDiffAt.2 fun w => contDiffAt_planePoint
      (((contDiffAt_const.mul hcd.fst.contDiffAt).sub contDiffAt_const).mul
        (Bigon.contDiff_stripScale.comp hcd.snd.fst).contDiffAt)
      (hcd.snd.fst.contDiffAt.mul
        (Bigon.contDiff_stripScale.comp hcd.snd.fst).contDiffAt) :
      ContDiff ℝ ∞ fun w => stripPlane (chartCoord ψ w).1 (chartCoord ψ w).2.1).differentiable
        (by simp)
  set D := fderiv ℝ (chartCoord ψ) v
  have hDG : ∀ e, fderiv ℝ G v e = planeSwap
      (stripVelocity (chartCoord ψ v).1 (chartCoord ψ v).2.1 (D e).1 (D e).2.1) := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
    have h1 := (hcd.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp)
    have h2 := hasDerivAt_stripPlane (x := fun s : ℝ => (chartCoord ψ (v + s • e)).1)
      (y := fun s : ℝ => (chartCoord ψ (v + s • e)).2.1) h1.fst h1.snd.fst
    simp only [zero_smul, add_zero] at h2
    have hswap : ∀ w, planeSwap w =
        w 1 • EuclideanSpace.single 0 (1 : ℝ) + w 0 • EuclideanSpace.single 1 (1 : ℝ) := fun w =>
      plane_ext (by simp [planeSwap]) (by simp [planeSwap])
    have h3 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        h2).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        h2).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    have hl' := (hGd v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    rw [hswap]
    refine hl'.unique (h3.congr_of_eventuallyEq (.of_forall fun s => ?_))
    simp [hG, hswap]
  obtain ⟨_, hiff⟩ :=
    (surface false).orientation.isOrientationPreserving_restrict (surface false).punctured (ψ v)
  have hpos := (hiff _).1 (hψ.2.2 v)
  have hcomp : differential (𝓡 2) (𝓡∂ 2) (fun w => (ψ w).1) v =
      (differential (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : (surface false).punctured → SmoothDisc)
        (ψ v)).comp (differential (𝓡 2) (𝓡∂ 2) ψ v) :=
    mfderiv_comp v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hψ.2.1.mdifferentiableAt (by simp))
  have hdisc : ∀ e, differential (𝓡 2) (𝓡∂ 2) (fun w => (ψ w).1) v e =
      SmoothDisc.chartJac (ψ v).1 (fderiv ℝ G v e) := fun e =>
    DFunLike.congr_fun (SmoothDisc.mfderiv_of_plane (f := fun w => (ψ w).1) (hGd v)) e
  have key : ∀ w : Fin 2 → P, IsPositiveFrame (euclideanOrientation 2)
      (fun i => w (Fin.cast finrank_euclideanSpace_fin i)) → 0 < SmoothDisc.cross (w 0) (w 1) :=
    fun w hw => (SmoothDisc.isPositiveFrame_euclideanOrientation (w 0) (w 1)).1 (by
      rwa [show ![w 0, w 1] = w from funext fun i => by fin_cases i <;> rfl])
  have hcr := key (fun j => differential (𝓡 2) (𝓡∂ 2) (fun w => (ψ w).1) v
    (EuclideanSpace.single j (1 : ℝ))) (by rw [hcomp]; exact hpos)
  simp only [hdisc] at hcr
  replace hcr := hcr.trans_eq (SmoothDisc.cross_chartJac _ _ _)
  rw [hDG, hDG] at hcr
  have hs := stripScale_pos (chartCoord ψ v).2.1
  simp [SmoothDisc.cross, planeSwap, stripVelocity] at hcr
  by_contra hcon
  nlinarith [mul_nonneg (not_lt.1 hcon) (pow_pos hs 4).le]

/-- The chart stays off the sides of the triangle. -/
lemma chartCoord_mem_Ioo (v : P) : (chartCoord ψ v).1 ∈ Ioo (0 : ℝ) 1 := by
  have hd := contDiff_chartCoord hψ
  have hm : ∀ w, (chartCoord ψ w).1 ∈ Icc (0 : ℝ) 1 := fun w =>
    (coordAt_mem (b := false) (ψ w, (0 : ℝ))).1
  have hf := ((hd.differentiable (by simp) v).hasFDerivAt.fst).fderiv
  have key : fderiv ℝ (fun w => (chartCoord ψ w).1) v ≠ 0 := fun h => by
    have hz : ∀ e, (fderiv ℝ (chartCoord ψ) v e).1 = 0 := fun e => by
      have := DFunLike.congr_fun (hf.symm.trans h) e
      simpa using this
    have := chartCoord_fderiv_neg hψ v
    simp [hz] at this
  refine ⟨lt_of_le_of_ne (hm v).1 fun h => key ?_, lt_of_le_of_ne (hm v).2 fun h => key ?_⟩
  · exact IsLocalMin.fderiv_eq_zero (.of_forall fun w => h.symm.trans_le (hm w).1)
  · exact IsLocalMax.fderiv_eq_zero (.of_forall fun w => (hm w).2.trans_eq h.symm)

variable (ψ) in
/-- A column over the chart carried to the slab. -/
def columnSlab (c r : ℝ) (q : E) : E :=
  slabPoint (coordAt false (column (ψ ∘ Skein.planePoint) c r q))

variable {c r : ℝ}

omit hψ in
lemma coordAt_planeColumn (q : E) : coordAt false (column (ψ ∘ Skein.planePoint) c r q) =
    ((chartCoord ψ (Skein.planePoint q)).1, (chartCoord ψ (Skein.planePoint q)).2.1, c + r * q 2) :=
  rfl

omit hψ in
lemma contDiff_modelPlanePoint : ContDiff ℝ ∞ (Skein.planePoint : E → P) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i <;>
      exact (EuclideanSpace.proj (𝕜 := ℝ) (_ : Fin 3)).contDiff

lemma contDiff_columnSlab : ContDiff ℝ ∞ (columnSlab ψ c r) := by
  have h := (contDiff_chartCoord hψ).comp contDiff_modelPlanePoint
  have hq : ContDiff ℝ ∞ fun q : E => c + r * q 2 :=
    contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  exact contDiffOn_slabPoint.comp_contDiff (h.fst.prodMk (h.snd.fst.prodMk hq))
    fun q => stripSet_subset_slabDomain (coordAt_mem (column (ψ ∘ Skein.planePoint) c r q))

/-- The differential of a column in the slab. -/
lemma fderiv_columnSlab (q u : E) :
    fderiv ℝ (columnSlab ψ c r) q u =
      slabVector (coordAt false (column (ψ ∘ Skein.planePoint) c r q))
        ((fderiv ℝ (chartCoord ψ) (Skein.planePoint q) (Skein.planePoint u)).1,
          (fderiv ℝ (chartCoord ψ) (Skein.planePoint q) (Skein.planePoint u)).2.1, r * u 2) := by
  have hl : HasDerivAt (fun s : ℝ => q + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
  have hlp : HasDerivAt (fun s : ℝ => Skein.planePoint q + s • Skein.planePoint u)
      (Skein.planePoint u) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (Skein.planePoint u)).const_add (Skein.planePoint q)
  have hc := ((contDiff_chartCoord hψ).differentiable (by simp) (Skein.planePoint q)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hlp (by simp)
  have hz : HasDerivAt (fun s : ℝ => c + r * (q 2 + s * u 2)) (r * u 2) 0 := by
    simpa using
      ((((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).const_add (q 2)).const_mul r).const_add c
  have hC : HasDerivAt (fun s : ℝ => coordAt false (column (ψ ∘ Skein.planePoint) c r (q + s • u)))
      (((fderiv ℝ (chartCoord ψ) (Skein.planePoint q) (Skein.planePoint u)).1,
        (fderiv ℝ (chartCoord ψ) (Skein.planePoint q) (Skein.planePoint u)).2.1,
        r * u 2) : Spot) 0 := by
    refine HasDerivAt.congr_of_eventuallyEq
      (HasDerivAt.prodMk hc.fst (HasDerivAt.prodMk hc.snd.fst hz)) (.of_forall fun s => ?_)
    simp only [coordAt_planeColumn,
      show Skein.planePoint (q + s • u) = Skein.planePoint q + s • Skein.planePoint u from
      plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint])]
    simp [chartCoord, comp_apply]
  have h := hasDerivWithinAt_slabPoint (hC.hasDerivWithinAt (s := univ))
    (stripSet_subset_slabDomain (coordAt_mem _))
  rw [hasDerivWithinAt_univ, zero_smul, add_zero] at h
  have hD := ((contDiff_columnSlab hψ (c := c) (r := r)).differentiable (by simp) q).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact hD.unique h

lemma det_fderiv_columnSlab_pos (hr : 0 < r) (q : E) :
    0 < (fderiv ℝ (columnSlab ψ c r) q).det := by
  have hp : ∀ j : Fin 2, Skein.planePoint (EuclideanSpace.single j.castSucc (1 : ℝ) : E) =
      EuclideanSpace.single j (1 : ℝ) := fun j => by
    fin_cases j <;> exact plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint])
  have hp2 : Skein.planePoint (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E) = 0 :=
    plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint])
  have h0 : Skein.planePoint (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E) =
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := hp 0
  have h1 : Skein.planePoint (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E) =
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := hp 1
  have hneg := chartCoord_fderiv_neg hψ (Skein.planePoint q)
  show 0 < LinearMap.det _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, fderiv_columnSlab hψ, slabVector, h0, h1, hp2, Prod.mk_zero_zero]
  nlinarith [mul_pos hr (neg_pos.2 hneg)]

/-- A column over a positive plane chart gives a chart of the slab. -/
theorem isSlabChart_columnSlab (hr : 0 < r) : IsSlabChart (columnSlab ψ c r) := by
  have hcd := contDiff_columnSlab hψ (c := c) (r := r)
  refine ⟨?_, hcd, det_fderiv_columnSlab_pos hψ hr, fun q => ?_⟩
  · refine .of_continuous_injective_isOpenMap hcd.continuous (fun p q h => ?_) ?_
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (coordAt_injective false (slabPoint_injective h))
      have h1' := hψ.1.injective h1
      ext i
      fin_cases i
      · exact congrArg (fun w : P => w 0) h1'
      · exact congrArg (fun w : P => w 1) h1'
      · simpa [column, hr.ne'] using h2
    · refine isOpenMap_of_hasStrictFDerivAt_equiv
        (f' := fun q => (fderiv ℝ (columnSlab ψ c r) q).toContinuousLinearEquivOfDetNeZero
          (det_fderiv_columnSlab_pos hψ hr q).ne') fun q => ?_
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hcd.contDiffAt.hasStrictFDerivAt (by simp)
  · simpa [columnSlab, slabPoint, coordAt_planeColumn] using chartCoord_mem_Ioo hψ
      (Skein.planePoint q)

/-- The framed points of a model in a column go to the model in the chart of the slab. -/
theorem slabFramed_image_columnPiece (S : Set E) :
    slabFramed '' columnPiece (ψ ∘ Skein.planePoint) c r S =
      (fun q => (columnSlab ψ c r q, fderiv ℝ (columnSlab ψ c r) q Skein.vertical)) '' S := by
  rw [columnPiece, image_image]
  refine image_congr fun q _ => Prod.ext ?_ ?_
  · rw [slabFramed, frameCoord_vertical]
    rfl
  · rw [slabFramed, frameCoord_vertical, fderiv_columnSlab hψ]
    simp [Skein.vertical,
      show Skein.planePoint (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E) = 0 from
      plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint])]

/-- A column over a positive plane chart of the model triangle gives one chart of the slab in
which all tangles that agree in the column have their models. -/
theorem exists_isSlabChart_of_isColumn {K : Set (FramedPoint (surface false).punctured)}
    (hc : IsColumn (ψ ∘ Skein.planePoint) modelBox c r K) :
    ∃ φ K', IsSlabChart φ ∧
      ∀ (α : StatedTangle (surface false).punctured) (S : Set E)
        (Ends : Set (((surface false).punctured × ℝ) × ℤˣ)),
        AgreesInColumn (ψ ∘ Skein.planePoint) modelBox c r K Ends S ∅ α →
          IsSlabModel φ S K' (tangleSlab α.toTangle).1 (tangleSlab α.toTangle).2 := by
  refine ⟨columnSlab ψ c r, slabFramed '' K, isSlabChart_columnSlab hψ hc.1,
    fun α S Ends hag => ⟨?_, ?_⟩⟩
  · rw [slabFramedPoints_tangleSlab, hag.1, image_union, slabFramed_image_columnPiece hψ]
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨p, hp, e⟩
    refine Set.disjoint_left.1 hc.2.2.2 ⟨k, hk, rfl⟩ ⟨p, hp, ?_⟩
    exact coordAt_injective false (slabPoint_injective e)

end Chart

section Relations

variable {R : Type*} [CommRing R] {ω : Rˣ} {A : Type*} [Ring A] [Algebra R A] {W : RowWeights ω A}

/-- The Kauffman relation between values follows from that between slab bands with the crossing
and its two smoothings in one chart. -/
theorem modelValue_kauffman
    (hslab : ∀ {n m a l a₁ l₁ a₂ l₂ : ℕ} {φ : E → E} {K : Set (E × E)}
      {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {e₁ : Fin a₁ × Fin 2 ≃ Fin n ⊕ Fin m}
      {e₂ : Fin a₂ × Fin 2 ≃ Fin n ⊕ Fin m} {γ U : Fin a ⊕ Fin l → ℝ → E}
      {γ₁ U₁ : Fin a₁ ⊕ Fin l₁ → ℝ → E} {γ₂ U₂ : Fin a₂ ⊕ Fin l₂ → ℝ → E},
      IsSlabChart φ → IsSlabBand e γ U → IsSlabBand e₁ γ₁ U₁ → IsSlabBand e₂ γ₂ U₂ →
      IsSlabModel φ crossingModel K γ U → IsSlabModel φ smoothingModelA K γ₁ U₁ →
      IsSlabModel φ smoothingModelB K γ₂ U₂ →
      slabValue ω e (γ, U) = (smoothingWeight ω true : R) • slabValue ω e₁ (γ₁, U₁) +
        (smoothingWeight ω false : R) • slabValue ω e₂ (γ₂, U₂))
    {α αA αB : StatedTangle (surface false).punctured}
    (h : IsStatedKauffmanTriple (surface false).puncturedOrientation α αA αB) :
    modelValue W α = (smoothingWeight ω true : R) • modelValue W αA +
      (smoothingWeight ω false : R) • modelValue W αB := by
  obtain ⟨ψ, c, r, K, Ends, hψ, hc, h₀, hA, hB⟩ := h
  obtain ⟨φ, K', hφ, hmod⟩ := exists_isSlabChart_of_isColumn hψ hc
  exact modelValue_linear (h₀.2.trans hA.2.symm) (h₀.2.trans hB.2.symm) _ _
    fun n m e e₁ e₂ he he₁ he₂ => hslab hφ he.isSlabBand he₁.isSlabBand he₂.isSlabBand
      (hmod _ _ _ h₀) (hmod _ _ _ hA) (hmod _ _ _ hB)

/-- A trivial loop multiplies the value by `-(ω⁴ + ω⁻⁴)`. -/
theorem modelValue_trivialLoop {α β : StatedTangle (surface false).punctured}
    (h : IsStatedTrivialLoop (surface false).puncturedOrientation β α) :
    modelValue W α = -((ω : R) ^ 4 + ((ω⁻¹ : Rˣ) : R) ^ 4) • modelValue W β := by
  obtain ⟨ψ, c, r, hψ, hc, hα⟩ := h
  obtain ⟨φ, K', hφ, hmod⟩ := exists_isSlabChart_of_isColumn hψ hc
  have hβ : AgreesInColumn (ψ ∘ Skein.planePoint) modelBox c r β.support β.statedEnds ∅ ∅ β := by
    simp [AgreesInColumn, columnPiece, columnEnds]
  refine modelValue_smul (hα.2.trans hβ.2.symm) _ fun n m e e₁ he he₁ => ?_
  have hm₀ := hmod _ _ _ hβ
  refine slabValue_of_unknotModel ω hφ he₁.isSlabBand he.isSlabBand ?_
  have hK : slabFramedPoints (tangleSlab β.toTangle).1 (tangleSlab β.toTangle).2 = K' := by
    simpa using hm₀.framedPoints_eq
  have hm := hmod _ _ _ hα
  rwa [← hK] at hm

end Relations

end Canon.QuantumTrace

end
