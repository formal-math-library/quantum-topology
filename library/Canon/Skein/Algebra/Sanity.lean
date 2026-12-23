/-
Tests for the orientation of a thickened surface and the stacking product of its skein algebra.
-/
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.AlgebraAugmentation
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Skein.RoundCylinder
import Canon.Lemmas.Skein.CylinderBands
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Skein.TorusSlopeLinking
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Canon.Lemmas.Skein.CurveClassInterior

/-!
# Tests for `Skein.thickenedOrientation` and `Skein.SkeinAlgebra.mul`

For the orientation of the thickened surface the tests record: the thickened standard plane is
the standard space `ℝ³`, with a positive frame written out, and this fails for the reversed
plane; the positive frames of the thickened plane are those of positive determinant, a slanted
one among them; the thickened torus sits in `ℝ³` with the standard orientation; a positive frame
followed by the upward vertical vector is positive and followed by the downward one is not, and
for the thickened line the frame `(1, 0)`, `(0, 1)` is positive;
reversing the surface reverses the thickening; height changes with positive derivative preserve
the orientation and the reflection of the heights reverses it; a map of surfaces preserves
orientation exactly when its thickening does.

For the product the tests record: the product of two link classes is the class of a link made of
the first link at positive heights and the second at negative heights, or, with the line
replaced by the interval `(0, 1)`, of the first link in the upper half and the second in the
lower half; for two links of which the first lies above the second it is the class of their
union; the class of the empty link is a two-sided unit and the product is associative; the ring
and algebra structures are those of this product; classes of links over disjoint parts of the
surface commute; a trivial loop acts as the scalar `-(A² + A⁻²)`; two curves of the torus
crossing once multiply to `A` times one smoothing plus `A⁻¹` times the other, and in the opposite
order the two coefficients are exchanged; the framed links of these values exist; for a primitive
twelfth root of unity `A` the two curves of the torus do not commute; and for `A + A⁻¹ = 1` a
multiplicative linear form takes the value `1` on every link class, so that the unit is not zero.
-/

namespace Skein.AlgebraSanity

open scoped Manifold ContDiff

/-! ### The orientation of the thickened surface -/

section Orientation

open Module

/-- A value: the thickened standard plane is the standard space.  The splitting of `ℝ³` into the
plane of the first two coordinates and the line of the third carries the standard orientation of
`ℝ³` to the orientation of the thickened plane. -/
theorem preserves_thickenedOrientation_euclidean :
    (Manifold.Orientation.euclidean 3).Preserves
      (thickenedOrientation (Manifold.Orientation.euclidean 2))
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) :=
  Skein.preserves_splitEuclidean

/-- A positive frame of the thickened standard plane: the two coordinate vectors of the plane
followed by the upward vertical vector. -/
theorem exists_basis_thickenedOrientation_euclidean (q : EuclideanSpace ℝ (Fin 2) × ℝ)
    (h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    ∃ b : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ),
      b 0 = (EuclideanSpace.single 0 1, 0) ∧ b 1 = (EuclideanSpace.single 1 1, 0) ∧
        b 2 = (0, 1) ∧
          (thickenedOrientation (Manifold.Orientation.euclidean 2)).toFun q =
            (b.reindex (finCongr h)).orientation :=
  ⟨euclideanLineBasis, euclideanLineBasis_zero, euclideanLineBasis_one, euclideanLineBasis_two,
    prod_realLine_euclidean_toFun q⟩

/-- A value in which the order of the factors shows: the thickened line, the line oriented by
the vector `1`, has the horizontal vector followed by the upward vertical vector as a positive
frame at every point.  With the vertical vector first the two orientations of this plane would be
exchanged, while for a surface the two orders agree. -/
theorem thickenedOrientation_line_toFun (t s : ℝ) (h : 2 = finrank ℝ (ℝ × ℝ)) :
    (thickenedOrientation (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)).toFun
        (t, s) = ((Basis.finTwoProd ℝ).reindex (finCongr h)).orientation :=
  Orientation.prod_singleton_orientation

/-- The same splitting is an oriented coordinate ball of the thickened plane, so the pictures of
the skein relations can be read in it. -/
theorem isOrientedBall_splitEuclidean :
    IsOrientedBall (thickenedOrientation (Manifold.Orientation.euclidean 2))
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) :=
  Skein.isOrientedBall_splitEuclidean

/-- The positive frames of the thickened standard plane, computed by a determinant: a basis
orients it positively exactly when its determinant in the frame east, north, up is positive. -/
theorem thickenedOrientation_euclidean_eq_iff_det_pos (q : EuclideanSpace ℝ (Fin 2) × ℝ)
    (h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
    (c : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    (thickenedOrientation (Manifold.Orientation.euclidean 2)).toFun q =
        (c.reindex (finCongr h)).orientation ↔
      0 < euclideanLineBasis.det c := by
  have he : (euclideanLineBasis.reindex (finCongr h)).orientation =
      (c.reindex (finCongr h)).orientation ↔ 0 < euclideanLineBasis.det c := by
    rw [Basis.orientation_eq_iff_det_pos]
    simp [Basis.det_reindex, Function.comp_assoc, finCongr]
    rfl
  exact (iff_of_eq (congrArg
    (fun w : Orientation ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))) =>
      w = (c.reindex (finCongr h)).orientation) (prod_realLine_euclidean_toFun q))).trans he

/-- A frame with the vertical vector at an angle, shifted cyclically: the vectors `(0, 0, 1)`,
`(1, 0, 5)`, `(0, 1, -7)` are a positive frame of the thickened standard plane, as only their
determinant matters, and with the last two exchanged they are not. -/
theorem thickenedOrientation_euclidean_slanted (q : EuclideanSpace ℝ (Fin 2) × ℝ)
    (h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
    (c c' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2) × ℝ))
    (hc : ⇑c = ![(0, 1), (EuclideanSpace.single 0 1, 5), (EuclideanSpace.single 1 1, -7)])
    (hc' : ⇑c' = ![(0, 1), (EuclideanSpace.single 1 1, -7), (EuclideanSpace.single 0 1, 5)]) :
    (thickenedOrientation (Manifold.Orientation.euclidean 2)).toFun q =
        (c.reindex (finCongr h)).orientation ∧
      (thickenedOrientation (Manifold.Orientation.euclidean 2)).toFun q ≠
        (c'.reindex (finCongr h)).orientation := by
  have e0 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 3),
      euclideanLineBasis.repr (x, t) i = ![x 0, x 1, t] i := by
    intro x t i
    have hx : ((x, t) : EuclideanSpace ℝ (Fin 2) × ℝ) =
        x 0 • euclideanLineBasis 0 + x 1 • euclideanLineBasis 1 + t • euclideanLineBasis 2 := by
      rw [euclideanLineBasis_zero, euclideanLineBasis_one, euclideanLineBasis_two]
      refine Prod.ext ?_ (by simp)
      ext j
      fin_cases j <;> simp
    rw [hx]
    fin_cases i <;> simp
  refine ⟨(thickenedOrientation_euclidean_eq_iff_det_pos q h c).2 ?_,
    fun H => absurd ((thickenedOrientation_euclidean_eq_iff_det_pos q h c').1 H) ?_⟩
  all_goals
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, hc, hc', e0]

/-- A value on a closed surface: the standard embedding of the thickened torus in `ℝ³`, heights
pointing outwards, carries the thickening of the standard orientation of the torus to the
orientation of space, and does so at no point for the reversed orientation of the torus. -/
theorem thickenedOrientation_torus_preserves_embedding :
    (thickenedOrientation Surface.torusOrientation).Preserves (Manifold.Orientation.euclidean 3)
        TorusChart.thickTorusEmbedding ∧
      ∀ q, ¬ (thickenedOrientation (-Surface.torusOrientation)).PreservesAt
        (Manifold.Orientation.euclidean 3) TorusChart.thickTorusEmbedding q := by
  refine ⟨TorusChart.preserves_thickTorusEmbedding, fun q h => ?_⟩
  unfold thickenedOrientation at h
  rw [Manifold.Orientation.neg_prod] at h
  exact (TorusChart.preserves_thickTorusEmbedding q).not_neg h.of_neg_left

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The positive frames, on every oriented manifold `F`: if the vectors `b 0`, …, `b (n - 1)` form
a positive frame of `F` at `x`, then these vectors, horizontal, followed by the upward vertical
vector form a positive frame of the thickening at every point over `x`. -/
theorem exists_basis_thickenedOrientation (o : Manifold.Orientation I F) {x : F} (t : ℝ) {n : ℕ}
    (hn : n = finrank ℝ E) (b : Basis (Fin n) ℝ E)
    (hb : o.toFun x = (b.reindex (finCongr hn)).orientation)
    (h : n + 1 = finrank ℝ (E × ℝ)) :
    ∃ c : Basis (Fin (n + 1)) ℝ (E × ℝ),
      (∀ i : Fin n, c i.castSucc = (b i, 0)) ∧ c (Fin.last n) = (0, 1) ∧
        (thickenedOrientation o).toFun (x, t) = (c.reindex (finCongr h)).orientation := by
  refine ⟨(b.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv, fun i => ?_, ?_, ?_⟩
  · have hi : finSumFinEquiv.symm i.castSucc = Sum.inl (β := Fin 1) i :=
      finSumFinEquiv_symm_apply_castAdd i
    rw [Basis.reindex_apply, hi, Basis.prod_apply]
    simp
  · have hi : finSumFinEquiv.symm (Fin.last n) = Sum.inr (α := Fin n) (0 : Fin 1) := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
      rfl
    rw [Basis.reindex_apply, hi, Basis.prod_apply]
    simp
  · subst hn
    exact (congrArg (fun w : Orientation ℝ E (Fin (finrank ℝ E)) => Orientation.prod w
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) hb).trans
      (Orientation.prod_orientation_reindex_finSumFinEquiv rfl (finrank_self ℝ) h.symm b
        (Basis.singleton (Fin 1) ℝ))

/-- Something that fails: a positive frame of `F`, horizontal, followed by the downward vertical
vector is not a positive frame of the thickening. -/
theorem thickenedOrientation_toFun_ne_downward (o : Manifold.Orientation I F) {x : F} (t : ℝ)
    {n : ℕ} (hn : n = finrank ℝ E) (b : Basis (Fin n) ℝ E)
    (hb : o.toFun x = (b.reindex (finCongr hn)).orientation)
    (h : n + 1 = finrank ℝ (E × ℝ)) (c : Basis (Fin (n + 1)) ℝ (E × ℝ))
    (hc : ∀ i : Fin n, c i.castSucc = (b i, 0)) (hl : c (Fin.last n) = (0, -1)) :
    (thickenedOrientation o).toFun (x, t) ≠ (c.reindex (finCongr h)).orientation := by
  obtain ⟨c', hc', hl', h'⟩ := exists_basis_thickenedOrientation o t hn b hb h
  have hcc : c = c'.unitsSMul (Function.update 1 (Fin.last n) (-1)) := by
    apply Basis.eq_of_apply_eq
    intro i
    rw [Basis.unitsSMul_apply]
    induction i using Fin.lastCases with
    | last => simp [hl, hl']
    | cast i => simp [hc i, hc' i]
  intro he
  have he' : (c'.reindex (finCongr h)).orientation = (c.reindex (finCongr h)).orientation :=
    h'.symm.trans he
  rw [hcc, Basis.orientation_reindex, Basis.orientation_reindex, Basis.orientation_neg_single,
    Orientation.reindex_neg] at he'
  exact Ray.ne_neg_self _ he'

/-- Reversing the orientation of the surface reverses the orientation of the thickened
surface. -/
theorem thickenedOrientation_neg (o : Manifold.Orientation I F) :
    thickenedOrientation (-o) = -thickenedOrientation o :=
  Manifold.Orientation.neg_prod o Manifold3.realLine

/-- Something that fails: the splitting of `ℝ³` does not preserve orientation, at any point,
into the thickening of the plane with the reversed orientation. -/
theorem not_preservesAt_splitEuclidean_neg (x : EuclideanSpace ℝ (Fin 3)) :
    ¬ (Manifold.Orientation.euclidean 3).PreservesAt
      (thickenedOrientation (-Manifold.Orientation.euclidean 2))
      (fun p : EuclideanSpace ℝ (Fin 3) => ((!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)), p 2)) x := by
  rw [thickenedOrientation_neg]
  exact (preserves_thickenedOrientation_euclidean x).not_neg

/-- A height change `(x, t) ↦ (x, h t)` with positive derivative preserves the orientation of the
thickened surface; this covers the translations of the heights and the exponential. -/
theorem preserves_heightChange (o : Manifold.Orientation I F) {h : ℝ → ℝ}
    (hh : Differentiable ℝ h) (hd : ∀ t, 0 < deriv h t) :
    (thickenedOrientation o).Preserves (thickenedOrientation o) (Prod.map (id : F → F) h) :=
  thickenedOrientation_preserves_prodMap_id o hh hd

/-- The line is oriented upwards: the reflection `(x, t) ↦ (x, -t)` of the heights reverses the
orientation of the thickened surface. -/
theorem reverses_heightFlip (o : Manifold.Orientation I F) :
    (thickenedOrientation o).Reverses (thickenedOrientation o)
      (Prod.map (id : F → F) fun t : ℝ => -t) := by
  have h1 : Manifold3.realLine.Preserves (-Manifold3.realLine) (fun t : ℝ => -t) := fun s =>
    Manifold.Orientation.preservesAt_neg_real_of_deriv_neg
      (w := Manifold3.realLine.toFun s) rfl rfl (by simp)
  have h2 := Manifold.Orientation.Preserves.prodMap
    (fun x => Manifold.Orientation.preservesAt_id o x) h1 mdifferentiable_id
    (differentiable_neg.mdifferentiable)
  rw [Manifold.Orientation.prod_neg] at h2
  exact h2

/-- Something that fails: the reflection of the heights does not preserve the orientation of the
thickened surface at any point. -/
theorem not_preservesAt_heightFlip (o : Manifold.Orientation I F) (p : F × ℝ) :
    ¬ (thickenedOrientation o).PreservesAt (thickenedOrientation o)
      (Prod.map (id : F → F) fun t : ℝ => -t) p := fun h =>
  h.not_neg (reverses_heightFlip o p)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F']

/-- Thickening a differentiable map `f` of surfaces: the map `(x, t) ↦ (f x, t)` preserves the
orientations of the thickened surfaces exactly when `f` preserves the orientations of the
surfaces. -/
theorem preserves_prodMap_id_iff (o : Manifold.Orientation I F) (o' : Manifold.Orientation I' F')
    {f : F → F'} (hf : MDifferentiable I I' f) :
    (thickenedOrientation o).Preserves (thickenedOrientation o') (Prod.map f (id : ℝ → ℝ)) ↔
      o.Preserves o' f := by
  refine ⟨fun h x => ?_, fun h => preserves_prodMap_realLine h hf⟩
  have hx := h (x, 0)
  have hbij : Function.Bijective (mfderiv I I' f x) := by
    obtain ⟨B, hB, -⟩ := hx
    have hd : ∀ v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (x, (0 : ℝ)),
        B v = (mfderiv I I' f x v.1, v.2) := fun v => by
      rw [hB v, mfderiv_prodMap (hf x) mdifferentiableAt_id, mfderiv_id]
      rfl
    constructor
    · intro v w hvw
      have hv := hd (show E × ℝ from (v, 0))
      have hw := hd (show E × ℝ from (w, 0))
      have hvw' : ((mfderiv I I' f x v, (0 : ℝ)) : E' × ℝ) = (mfderiv I I' f x w, (0 : ℝ)) :=
        Prod.ext hvw rfl
      exact (Prod.ext_iff.1 (B.injective (hv.trans (hvw'.trans hw.symm)))).1
    · intro w
      obtain ⟨v, hv⟩ := B.surjective (show E' × ℝ from (w, 0))
      exact ⟨v.1, (Prod.ext_iff.1 ((hd v).symm.trans hv)).1⟩
  exact Manifold.Orientation.PreservesAt.fst_of_prodMap (p := (x, (0 : ℝ))) hx
    (Manifold.Orientation.preservesAt_id Manifold3.realLine 0) hbij (hf x) mdifferentiableAt_id

end Orientation

/-! ### The product -/

section Product

/-- The product read off directly, as laying the first link over the second, in the thickened
standard plane: the product of the classes of two framed links is the class of their stack, and
every point of the stack lies at a positive height over a point of the first link or at a
negative height over a point of the second.  This says where the points of the product lie; it is
not one of the laws of the product. -/
theorem mul_mk_mk_plane (R : Type) [CommRing R] (A : Rˣ)
    (L₁ L₂ : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    SkeinAlgebra.mul (Manifold.Orientation.euclidean 2) R A
        (SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A L₁)
        (SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A L₂) =
      SkeinModule.mk (thickenedOrientation (Manifold.Orientation.euclidean 2)) R A
        (L₁.stack L₂) ∧
    ∀ p ∈ (L₁.stack L₂ : Set (EuclideanSpace ℝ (Fin 2) × ℝ)),
      (0 < p.2 ∧ ∃ t : ℝ, (p.1, t) ∈ (L₁ : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) ∨
        (p.2 < 0 ∧ ∃ t : ℝ, (p.1, t) ∈ (L₂ : Set (EuclideanSpace ℝ (Fin 2) × ℝ))) := by
  refine ⟨SkeinAlgebra.mk_mul_mk _ R A L₁ L₂, fun p hp => ?_⟩
  rw [FramedLink.coe_stack] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨Height.up_pos q.2, q.2, hq⟩
  · exact Or.inr ⟨Height.down_neg q.2, q.2, hq⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- The same on every surface, without naming the stack: the product of two link classes is the
class of some framed link, each point of which lies at a positive height over a point of the
first link or at a negative height over a point of the second. -/
theorem mul_mk_mk_heights [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L₁)
          (SkeinModule.mk (thickenedOrientation o) R A L₂) =
        SkeinModule.mk (thickenedOrientation o) R A L ∧
      ∀ p ∈ (L : Set (F × ℝ)), (0 < p.2 ∧ ∃ t, (p.1, t) ∈ (L₁ : Set (F × ℝ))) ∨
        (p.2 < 0 ∧ ∃ t, (p.1, t) ∈ (L₂ : Set (F × ℝ))) := by
  refine ⟨L₁.stack L₂, SkeinAlgebra.mk_mul_mk o R A L₁ L₂, fun p hp => ?_⟩
  rw [FramedLink.coe_stack] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact Or.inl ⟨Height.up_pos q.2, q.2, hq⟩
  · exact Or.inr ⟨Height.down_neg q.2, q.2, hq⟩

/-- The thickening by an interval: the product of two link classes is the class of a framed link
inside `F × (0, 1)` which consists of a copy of the first link in the upper half `F × (1/2, 1)`
and a copy of the second link in the lower half `F × (0, 1/2)`.  The copies are the images of the
two links under changes of height by increasing maps of the line onto the open intervals
`(1/2, 1)` and `(0, 1/2)`: one cylinder is glued on top of the other. -/
theorem mul_mk_mk_interval [T2Space F] (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃ (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (h₁ h₂ : ℝ → ℝ),
      SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L₁)
          (SkeinModule.mk (thickenedOrientation o) R A L₂) =
        SkeinModule.mk (thickenedOrientation o) R A L ∧
      StrictMono h₁ ∧ StrictMono h₂ ∧ Set.range h₁ = Set.Ioo (1 / 2) 1 ∧
        Set.range h₂ = Set.Ioo 0 (1 / 2) ∧
      (L : Set (F × ℝ)) = Prod.map id h₁ '' (L₁ : Set (F × ℝ)) ∪
        Prod.map id h₂ '' (L₂ : Set (F × ℝ)) := by
  have hsm : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hsd : ∀ t, 0 < deriv Real.sigmoid t := fun t => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos t) (sub_pos.2 (Real.sigmoid_lt_one t))
  obtain ⟨n, b, hb, hS⟩ := (L₁.stack L₂).exists_bands
  let L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
    { carrier := Prod.map id Real.sigmoid '' (L₁.stack L₂ : Set (F × ℝ))
      exists_bands := ⟨n, _, hb.prodMap_id hsm hsd, by
        rw [show (L₁.stack L₂ : Set (F × ℝ)) = bandSet b from hS]
        exact (bandSet_comp (Prod.map id Real.sigmoid) b).symm⟩ }
  have hiso : (L₁.stack L₂).BandIsotopic L :=
    FramedLink.bandIsotopic_heightChange (L := L₁.stack L₂) contDiff_id
      (fun t => by simp) hsm hsd (by simp) rfl
  have hup : Set.range (fun t : ℝ => Real.sigmoid (Real.exp t)) = Set.Ioo (1 / 2) 1 := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨?_, Real.sigmoid_lt_one _⟩
      have := Real.sigmoid_lt (Real.exp_pos t)
      rw [Real.sigmoid_zero] at this
      linarith
    · rintro ⟨hy1, hy2⟩
      have hy : y ∈ Set.range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨by linarith, hy2⟩
      obtain ⟨x, rfl⟩ := hy
      have hx : 0 < x := by
        rw [← Real.sigmoid_lt_iff, Real.sigmoid_zero]
        linarith
      exact ⟨Real.log x, by simp [Real.exp_log hx]⟩
  have hdown : Set.range (fun t : ℝ => Real.sigmoid (-Real.exp (-t))) = Set.Ioo 0 (1 / 2) := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨Real.sigmoid_pos _, ?_⟩
      have := Real.sigmoid_lt (neg_lt_zero.2 (Real.exp_pos (-t)))
      rw [Real.sigmoid_zero] at this
      linarith
    · rintro ⟨hy1, hy2⟩
      have hy : y ∈ Set.range Real.sigmoid := by
        rw [Real.range_sigmoid]
        exact ⟨hy1, by linarith⟩
      obtain ⟨x, rfl⟩ := hy
      have hx : x < 0 := by
        rw [← Real.sigmoid_lt_iff, Real.sigmoid_zero]
        linarith
      refine ⟨-Real.log (-x), ?_⟩
      show Real.sigmoid (-Real.exp (- -Real.log (-x))) = Real.sigmoid x
      rw [neg_neg, Real.exp_log (neg_pos.2 hx), neg_neg]
  refine ⟨L, fun t => Real.sigmoid (Real.exp t), fun t => Real.sigmoid (-Real.exp (-t)), ?_,
    Real.sigmoid_strictMono.comp Real.exp_strictMono, ?_, hup, hdown, ?_⟩
  · rw [SkeinAlgebra.mul_apply, SkeinAlgebra.mk_mul_mk]
    exact SkeinModule.mk_eq_of_isotopic _ R A hiso.isotopic
  · intro s t hst
    exact Real.sigmoid_strictMono (neg_lt_neg (Real.exp_lt_exp.2 (neg_lt_neg hst)))
  · show Prod.map id Real.sigmoid '' (L₁.stack L₂ : Set (F × ℝ)) = _
    rw [FramedLink.coe_stack, Set.image_union, Set.image_image, Set.image_image]
    rfl

/-- The product of the classes of two framed links of which the first lies above the second,
wherever both lie over the same point of the surface, is the class of their union. -/
theorem mul_mk_mk_of_above [T2Space F] {L₁ L₂ U : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : ∀ p ∈ (L₁ : Set (F × ℝ)), ∀ q ∈ (L₂ : Set (F × ℝ)), p.1 = q.1 → q.2 < p.2)
    (hU : (U : Set (F × ℝ)) = (L₁ : Set (F × ℝ)) ∪ (L₂ : Set (F × ℝ))) :
    SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L₁)
        (SkeinModule.mk (thickenedOrientation o) R A L₂) =
      SkeinModule.mk (thickenedOrientation o) R A U :=
  SkeinAlgebra.mk_mul_mk_of_above o R A hd hU

/-- The classes of two framed links lying over disjoint parts of the surface commute. -/
theorem mul_mk_mk_comm_of_disjoint [T2Space F] {L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hd : Disjoint (Prod.fst '' (L₁ : Set (F × ℝ))) (Prod.fst '' (L₂ : Set (F × ℝ)))) :
    SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L₁)
        (SkeinModule.mk (thickenedOrientation o) R A L₂) =
      SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L₂)
        (SkeinModule.mk (thickenedOrientation o) R A L₁) :=
  SkeinAlgebra.commute_mk_of_disjoint o R A hd

/-- The class of the empty link is a right unit of the product. -/
theorem mul_mk_empty [T2Space F] (x : SkeinModule (thickenedOrientation o) R A) :
    SkeinAlgebra.mul o R A x (SkeinModule.mk (thickenedOrientation o) R A ∅) = x :=
  mul_one x

/-- The class of the empty link is a left unit of the product. -/
theorem mk_empty_mul [T2Space F] (x : SkeinModule (thickenedOrientation o) R A) :
    SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A ∅) x = x :=
  one_mul x

/-- The product is associative. -/
theorem mul_mul [T2Space F] (x y z : SkeinModule (thickenedOrientation o) R A) :
    SkeinAlgebra.mul o R A (SkeinAlgebra.mul o R A x y) z =
      SkeinAlgebra.mul o R A x (SkeinAlgebra.mul o R A y z) :=
  mul_assoc x y z

/-- The ring structure of the skein algebra is that of the stacking product: its multiplication
is `Skein.SkeinAlgebra.mul` and its unit is the class of the empty link. -/
theorem ring_mul_eq_and_one_eq [T2Space F] (x y : SkeinModule (thickenedOrientation o) R A) :
    x * y = SkeinAlgebra.mul o R A x y ∧
      (1 : SkeinModule (thickenedOrientation o) R A) =
        SkeinModule.mk (thickenedOrientation o) R A ∅ :=
  ⟨rfl, rfl⟩

/-- The structure map of the algebra sends a scalar to that multiple of the class of the empty
link, and the product is linear over the scalars in the first variable. -/
theorem algebraMap_eq_and_smul_mul [T2Space F] (r : R)
    (x y : SkeinModule (thickenedOrientation o) R A) :
    algebraMap R (SkeinModule (thickenedOrientation o) R A) r =
        r • SkeinModule.mk (thickenedOrientation o) R A ∅ ∧
      SkeinAlgebra.mul o R A (r • x) y = r • SkeinAlgebra.mul o R A x y :=
  ⟨SkeinAlgebra.algebraMap_apply o R A r, LinearMap.map_smul₂ (SkeinAlgebra.mul o R A) r x y⟩

/-- For a parameter with `A + A⁻¹ = 1` there is a linear form on the skein algebra which takes
the value `1` on the class of every framed link and is multiplicative for the product. -/
theorem exists_multiplicative_form [T2Space F] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1) :
    ∃ ε : SkeinModule (thickenedOrientation o) R A →ₗ[R] R,
      (∀ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        ε (SkeinModule.mk (thickenedOrientation o) R A L) = 1) ∧
      ∀ x y : SkeinModule (thickenedOrientation o) R A,
        ε (SkeinAlgebra.mul o R A x y) = ε x * ε y :=
  ⟨SkeinAlgebra.augmentationLinear o R A hA, SkeinAlgebra.augmentationLinear_mk o R A hA,
    SkeinAlgebra.augmentationLinear_mul o R A hA⟩

/-- The algebra is not zero for such a parameter: over a nontrivial ring of coefficients with
`A + A⁻¹ = 1`, the product of two link classes is never zero. -/
theorem mul_mk_mk_ne_zero [T2Space F] [Nontrivial R] (hA : (A : R) + ((A⁻¹ : Rˣ) : R) = 1)
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L₁)
      (SkeinModule.mk (thickenedOrientation o) R A L₂) ≠ 0 := by
  obtain ⟨ε, hε, hmul⟩ := exists_multiplicative_form o R A hA
  intro h
  have h1 := hmul (SkeinModule.mk (thickenedOrientation o) R A L₁)
    (SkeinModule.mk (thickenedOrientation o) R A L₂)
  rw [h, map_zero, hε, hε, mul_one] at h1
  exact zero_ne_one h1

end Product

/-! ### Values -/

section Values

/-- A trivial loop acts as a scalar.  In the thickened plane `(ℝ × ℝ) × ℝ`, for any orientation
of the plane, the product of the class of the round cylinder over the unit circle with any
element `x` is `-(A² + A⁻²)` times `x`. -/
theorem mul_mk_roundCylinder (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (R : Type*)
    [CommRing R] (A : Rˣ) {L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ)}
    (hL : (L : Set ((ℝ × ℝ) × ℝ)) = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1} ×ˢ Set.Icc (-1 : ℝ) 1)
    (x : SkeinModule (thickenedOrientation o) R A) :
    SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L) x =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • x) := by
  have hband : (L : Set ((ℝ × ℝ) × ℝ)) =
      bandSet fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 1 := by
    rw [hL, bandSet_verticalBand_const_const (fun _ : Fin 1 => unitCircleCurve) 0 one_pos,
      Set.iUnion_const, range_unitCircleCurve]
    norm_num
  have h := SkeinModule.mk_roundCylinder (thickenedOrientation o) R A hband
  show SkeinModule.mk (thickenedOrientation o) R A L * x = _
  rw [h, ← SkeinAlgebra.one_def, neg_mul, smul_mul_assoc, one_mul]

/-- The trivial loop exists: some framed link of the thickened plane has the round cylinder over
the unit circle between the heights `-1` and `1` as its underlying set, and the product of its
class with any element `x` is `-(A² + A⁻²)` times `x`. -/
theorem exists_mul_mk_roundCylinder (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ),
      (L : Set ((ℝ × ℝ) × ℝ)) = {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1} ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      ∀ x : SkeinModule (thickenedOrientation o) R A,
        SkeinAlgebra.mul o R A (SkeinModule.mk (thickenedOrientation o) R A L) x =
          -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • x) := by
  have hb : IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 1) :=
    bandConditions_cylinders (fun _ : Fin 1 => (0 : ℝ)) one_ne_zero (W := {t | |t| ≤ 1})
      fun i j _ _ _ _ _ => Subsingleton.elim i j
  have hset : bandSet (fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => 0) 1) =
      {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = 1} ×ˢ Set.Icc (-1 : ℝ) 1 := by
    rw [bandSet_verticalBand_const_const (fun _ : Fin 1 => unitCircleCurve) 0 one_pos,
      Set.iUnion_const, range_unitCircleCurve]
    norm_num
  exact ⟨⟨_, 1, _, hb, rfl⟩, hset, fun x => mul_mk_roundCylinder o R A hset x⟩

/-- A value from the sources: two curves of the torus `Circle × Circle` crossing once.  The
product of the class of the vertical annulus over the curve `{(z, 1)}` with the class of the
vertical annulus over the curve `{(1, z)}` is `A` times the class of the annulus over the
diagonal `{(z, z)}` plus `A⁻¹` times the class of the annulus over the antidiagonal
`{(z, z⁻¹)}`. -/
theorem mul_mk_mk_torus (R : Type*) [CommRing R] (A : Rˣ)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    SkeinAlgebra.mul Surface.torusOrientation R A
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁)
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂) =
      (A : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lp +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lm := by
  have h := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 0) (r := 0) (s := 1)
    (by norm_num)
  simp only [torusCurve, curveClass_of_boundaryless, zpow_zero, zpow_one, zero_add, add_zero,
    sub_zero, zero_sub, zpow_neg] at h
  rw [← h₁, ← h₂, ← hp, ← hm, FramedLink.ofSet_coe, FramedLink.ofSet_coe, FramedLink.ofSet_coe,
    FramedLink.ofSet_coe] at h
  exact h

/-- The same two curves in the opposite order: the coefficients `A` and `A⁻¹` are exchanged.
The first factor lies above, and which smoothing gets the coefficient `A` depends on it. -/
theorem mul_mk_mk_torus_swap (R : Type*) [CommRing R] (A : Rˣ)
    {L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hp : (Lp : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1)
    (hm : (Lm : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    SkeinAlgebra.mul Surface.torusOrientation R A
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂)
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁) =
      (A : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lm +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lp := by
  have h := curveClass_torusCurve_mul_of_det_eq_one R A (p := 0) (q := 1) (r := -1) (s := 0)
    (by norm_num)
  have e1 : (Set.range fun z : Circle => (z⁻¹, (1 : Circle))) =
      Set.range fun z : Circle => (z, (1 : Circle)) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have e2 : (Set.range fun z : Circle => (z⁻¹, z)) = Set.range fun z : Circle => (z, z⁻¹) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  simp only [torusCurve, curveClass_of_boundaryless, zpow_zero, zpow_one, zpow_neg, zero_add,
    add_zero, sub_neg_eq_add, sub_zero] at h
  rw [e1, e2, ← h₁, ← h₂, ← hp, ← hm, FramedLink.ofSet_coe, FramedLink.ofSet_coe,
    FramedLink.ofSet_coe, FramedLink.ofSet_coe] at h
  exact h

/-- The links of the two values exist: there are framed links of the thickened torus whose
underlying sets are the vertical annuli of heights `[-1, 1]` over the curves `{(z, 1)}`,
`{(1, z)}`, `{(z, z)}` and `{(z, z⁻¹)}`, and the products of the classes of the first two, in the
two orders, are `A [L₊] + A⁻¹ [L₋]` and `A [L₋] + A⁻¹ [L₊]` for the last two. -/
theorem exists_mul_mk_mk_torus (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ L₁ L₂ Lp Lm : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lp : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (Lm : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, z⁻¹)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      SkeinAlgebra.mul Surface.torusOrientation R A
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁)
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂) =
        (A : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lp +
          ((A⁻¹ : Rˣ) : R) •
            SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lm ∧
      SkeinAlgebra.mul Surface.torusOrientation R A
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂)
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁) =
        (A : R) • SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lm +
          ((A⁻¹ : Rˣ) : R) •
            SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lp := by
  have hI : (-1 : ℝ) < 1 := by norm_num
  have c10 : IsCoprime (1 : ℤ) 0 := isCoprime_one_left
  have c01 : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
  have c11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  have c1m : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  have h₁ := coe_ofSet_torusCurve_prod_Icc c10 hI
  have h₂ := coe_ofSet_torusCurve_prod_Icc c01 hI
  have hp := coe_ofSet_torusCurve_prod_Icc c11 hI
  have hm := coe_ofSet_torusCurve_prod_Icc c1m hI
  simp only [torusCurve, zpow_zero, zpow_one, zpow_neg] at h₁ h₂ hp hm
  exact ⟨_, _, _, _, h₁, h₂, hp, hm, mul_mk_mk_torus R A h₁ h₂ hp hm,
    mul_mk_mk_torus_swap R A h₁ h₂ hp hm⟩

/-- The product is not commutative.  Over a domain of coefficients, for a primitive twelfth root
of unity `A`, the classes of the vertical annuli over the curves `{(z, 1)}` and `{(1, z)}` of the
torus do not commute. -/
theorem mul_mk_mk_torus_ne_swap {R : Type*} [CommRing R] [IsDomain R] {A : Rˣ}
    (hA : IsPrimitiveRoot A 12)
    {L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (h₁ : (L₁ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1)
    (h₂ : (L₂ : Set ((Circle × Circle) × ℝ)) =
      (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1) :
    SkeinAlgebra.mul Surface.torusOrientation R A
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁)
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂) ≠
      SkeinAlgebra.mul Surface.torusOrientation R A
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₂)
        (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L₁) := by
  have hI : (-1 : ℝ) < 1 := by norm_num
  have c11 : IsCoprime (1 : ℤ) 1 := isCoprime_one_left
  have c1m : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  obtain ⟨Lp, hp⟩ : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = torusCurve 1 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
    ⟨_, coe_ofSet_torusCurve_prod_Icc c11 hI⟩
  obtain ⟨Lm, hm⟩ : ∃ L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ),
      (L : Set ((Circle × Circle) × ℝ)) = torusCurve 1 (-1) ×ˢ Set.Icc (-1 : ℝ) 1 :=
    ⟨_, coe_ofSet_torusCurve_prod_Icc c1m hI⟩
  have hp' := hp
  have hm' := hm
  simp only [torusCurve, zpow_one, zpow_neg] at hp' hm'
  rw [mul_mk_mk_torus R A h₁ h₂ hp' hm', mul_mk_mk_torus_swap R A h₁ h₂ hp' hm']
  intro heq
  have hA12 : A ^ 12 = 1 := hA.pow_eq_one
  -- the images of the two smoothings in `ℝ³`
  have hNp := FramedLink.coe_map TorusChart.contMDiff_thickTorusEmbedding
    TorusChart.injective_thickTorusEmbedding TorusChart.preserves_thickTorusEmbedding Lp
  have hNm := FramedLink.coe_map TorusChart.contMDiff_thickTorusEmbedding
    TorusChart.injective_thickTorusEmbedding TorusChart.preserves_thickTorusEmbedding Lm
  rw [hp] at hNp
  rw [hm] at hNm
  have e := congrArg (fun x => linkingFunctional R A hA12
    (SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (Manifold.Orientation.euclidean 3) R A TorusChart.thickTorusEmbedding x)) heq
  have hmp : SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (Manifold.Orientation.euclidean 3) R A TorusChart.thickTorusEmbedding
      (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lp) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (Lp.map TorusChart.thickTorusEmbedding) :=
    SkeinModule.map_mk TorusChart.contMDiff_thickTorusEmbedding
      TorusChart.injective_thickTorusEmbedding TorusChart.preserves_thickTorusEmbedding Lp
  have hmm : SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      (Manifold.Orientation.euclidean 3) R A TorusChart.thickTorusEmbedding
      (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Lm) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) R A
        (Lm.map TorusChart.thickTorusEmbedding) :=
    SkeinModule.map_mk TorusChart.contMDiff_thickTorusEmbedding
      TorusChart.injective_thickTorusEmbedding TorusChart.preserves_thickTorusEmbedding Lm
  simp only [map_add, map_smul] at e
  rw [hmp, hmm, linkingFunctional_mk, linkingFunctional_mk] at e
  unfold linkingValue at e
  rw [numComponents_of_coe_eq_torusCurve c11 hNp, numComponents_of_coe_eq_torusCurve c1m hNm,
    selfLinking_of_coe_eq_torusCurve c11 hNp, selfLinking_of_coe_eq_torusCurve c1m hNm] at e
  have hv1 : (((1 * 1 : ℤ) : ℤ) : ZMod 4).val = 1 := by decide
  have hv3 : (((1 * -1 : ℤ) : ℤ) : ZMod 4).val = 3 := by decide
  have hκ : ((linkingUnit R A 1 : Rˣ) : R) = -(A : R) ^ 3 := by simp [linkingUnit]
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  rw [hv1, hv3, hκ] at e
  simp only [smul_eq_mul, pow_one] at e
  have hprod : ((A : R) - ((A⁻¹ : Rˣ) : R)) *
      ((-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (-(A : R) ^ 3 - (-(A : R) ^ 3) ^ 3)) = 0 := by
    linear_combination e
  have hne : ∀ k : ℕ, 0 < k → k < 12 → (A : R) ^ k ≠ 1 := fun k hk hk' h =>
    hA.pow_ne_one_of_pos_of_lt hk.ne' hk' (Units.ext (by simpa using h))
  rcases mul_eq_zero.1 hprod with h | h
  · exact hne 2 (by norm_num) (by norm_num) (by linear_combination (A : R) * h + hab)
  rcases mul_eq_zero.1 h with h | h
  · have h4 : (A : R) ^ 4 = -1 := by
      linear_combination (-(A : R) ^ 2) * h - ((A : R) * ((A⁻¹ : Rˣ) : R) + 1) * hab
    exact hne 8 (by norm_num) (by norm_num) (by linear_combination ((A : R) ^ 4 - 1) * h4)
  · exact hne 6 (by norm_num) (by norm_num)
      (by linear_combination ((A⁻¹ : Rˣ) : R) ^ 3 * h -
        ((A : R) ^ 6 - 1) * (((A : R) * ((A⁻¹ : Rˣ) : R)) ^ 2 + (A : R) * ((A⁻¹ : Rˣ) : R) + 1) *
          hab)

/-- There is a parameter for which the skein algebra of the torus is not commutative: for some
unit `A` of the complex numbers, the classes of the vertical annuli over the curves `{(z, 1)}` and
`{(1, z)}` have different products in the two orders. -/
theorem exists_mul_mk_mk_torus_ne_swap :
    ∃ (A : ℂˣ)
      (L₁ L₂ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)),
      (L₁ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => (z, (1 : Circle))) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      (L₂ : Set ((Circle × Circle) × ℝ)) =
        (Set.range fun z : Circle => ((1 : Circle), z)) ×ˢ Set.Icc (-1 : ℝ) 1 ∧
      SkeinAlgebra.mul Surface.torusOrientation ℂ A
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L₁)
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L₂) ≠
        SkeinAlgebra.mul Surface.torusOrientation ℂ A
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L₂)
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L₁) := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ))) 12 :=
    Complex.isPrimitiveRoot_exp 12 (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : ℂˣ, IsPrimitiveRoot A 12 :=
    ⟨hζ.isUnit (by norm_num) |>.unit, IsPrimitiveRoot.coe_units_iff.1 (by simpa using hζ)⟩
  obtain ⟨L₁, L₂, -, -, h₁, h₂, -⟩ := exists_mul_mk_mk_torus ℂ A
  exact ⟨A, L₁, L₂, h₁, h₂, mul_mk_mk_torus_ne_swap hA h₁ h₂⟩

end Values

end Skein.AlgebraSanity
