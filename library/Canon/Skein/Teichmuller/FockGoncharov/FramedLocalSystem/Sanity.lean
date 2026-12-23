import Canon.Lemmas.Surface.CylinderCollar
import Canon.Manifold.Models.ClosedBallCollar
import Canon.Skein.Teichmuller.FockGoncharov.FramedLocalSystem
import Canon.Lemmas.Surface.TwistedProductGLThree

/-!
# Tests of decorations of twisted local systems

The closed disc with the round annulus `(z, t) ↦ (1 - t/2) z` at its boundary, run
counterclockwise, and the product local system of `GL₃(ℝ)`, which is twisted as `s_G = e` there.
-/

noncomputable section

open scoped Manifold ContDiff
open Module Manifold

namespace TwistedGLocalSystem.Sanity

instance instFactPlane : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### The round annulus of the disc -/

/-- **The source's collar on the disc.** The round annulus, each circle run counterclockwise,
is an annulus at the boundary for the standard orientation. -/
def discAnnuli : BoundaryAnnuli (ClosedBall.orientation 2) Unit where
  toFun _ := ClosedBall.collar
  isEmbedding := (Continuous.isClosedEmbedding
    (continuous_sigma fun _ => ClosedBall.isClosedEmbedding_collar.continuous)
    fun ⟨(), _⟩ ⟨(), _⟩ h => congrArg (Sigma.mk ()) (ClosedBall.injective_collar h)).isEmbedding
  iUnion_boundary := (Set.iUnion_const _).trans ClosedBall.range_collar_zero
  contMDiff _ := ClosedBall.contMDiff_collar
  regular _ := ClosedBall.mfderiv_collarCircle_ne_zero
  positive _ := ClosedBall.orientation_eq_of_collar

/-- The velocity of the collar circles in the plane: `(1 - t/2) i z`, counterclockwise. -/
theorem velocityLift_value (t : unitInterval) (s : ℝ) :
    (discAnnuli.velocityLift () t (Circle.exp s)).1.1 = ClosedBall.collar (Circle.exp s, t) ∧
    mvfderiv (𝓡∂ 2) ClosedBall.val (ClosedBall.collar (Circle.exp s, t))
        (discAnnuli.velocityLift () t (Circle.exp s)).1.2 =
      (1 - (t : ℝ) / 2) • ClosedBall.planeEquiv (Complex.I * Circle.exp s) := by
  refine ⟨rfl, ?_⟩
  have hv := ClosedBall.mvfderiv_val_velocity t s
  rw [← mfderiv_circle_mul_exp (fun w => ClosedBall.collar (w, t))
    ((ClosedBall.contMDiff_collarCircle t).of_le (by simp)) s] at hv
  exact hv

/-- **One annulus for each boundary component.** The disc has no pair of boundary annuli:
the two circles would cut the connected boundary circle in two. -/
theorem isEmpty_boundaryAnnuli_bool : IsEmpty (BoundaryAnnuli (ClosedBall.orientation 2) Bool) := by
  refine ⟨fun A => ?_⟩
  let c : Bool → Set (ClosedBall 2) := fun j => Set.range fun z => A.toFun j (z, 0)
  have hcont : ∀ j, Continuous fun z : Circle => A.toFun j (z, 0) := fun j =>
    A.isEmbedding.continuous.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const) :
      Continuous fun z : Circle => (⟨j, z, 0⟩ : Σ _ : Bool, Circle × unitInterval))
  have hcl : ∀ j, IsClosed (c j) := fun j => (isCompact_range (hcont j)).isClosed
  have hdisj : c true ∩ c false = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ => ?_
    exact absurd (congrArg Sigma.fst (A.isEmbedding.injective (a₁ := ⟨true, z, 0⟩)
      (a₂ := ⟨false, w, 0⟩) (hz.trans hw.symm))) Bool.noConfusion
  have hb : ⋃ j, c j = (Set.range fun z => ClosedBall.collar (z, 0)) :=
    A.iUnion_boundary.trans (discAnnuli.iUnion_boundary.symm.trans (Set.ext fun x => ⟨fun h => let ⟨_, hj⟩ := Set.mem_iUnion.1 h; hj, fun h => Set.mem_iUnion.2 ⟨(), h⟩⟩))
  have hconn : IsPreconnected (Set.range fun z => ClosedBall.collar (z, 0)) :=
    isPreconnected_range (discAnnuli.isEmbedding.continuous.comp
      (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const) :
        Continuous fun z : Circle => (⟨(), z, 0⟩ : Σ _ : Unit, Circle × unitInterval)))
  obtain ⟨x, -, hx⟩ := isPreconnected_closed_iff.1 hconn _ _ (hcl true) (hcl false)
    (fun x hx => by
      rw [← hb, Set.mem_iUnion] at hx
      obtain ⟨⟨⟩, hj⟩ := hx
      · exact Or.inr hj
      · exact Or.inl hj)
    ⟨A.toFun true (1, 0), hb ▸ Set.mem_iUnion.2 ⟨true, 1, rfl⟩, 1, rfl⟩
    ⟨A.toFun false (1, 0), hb ▸ Set.mem_iUnion.2 ⟨false, 1, rfl⟩, 1, rfl⟩
  exact (Set.eq_empty_iff_forall_notMem.1 hdisj) x hx

/-- The round annulus, run counterclockwise, is one for no orientation other than the standard
one at `1`: reversed orientations are excluded. -/
theorem orientation_eq_of_toFun_eq {o : Manifold.Orientation (𝓡∂ 2) (ClosedBall 2)}
    (A : BoundaryAnnuli o Unit) (hA : A.toFun () = ClosedBall.collar) :
    o.toFun (ClosedBall.collar (Circle.exp 0, 0)) =
      (ClosedBall.orientation 2).toFun (ClosedBall.collar (Circle.exp 0, 0)) := by
  obtain ⟨L, hL, -⟩ := ClosedBall.preserves_val (n := 2) (ClosedBall.collar (Circle.exp 0, 0))
  have hz : ‖(ClosedBall.collar (Circle.exp 0, 0)).val‖ = 1 := by simp [ClosedBall.collar, ClosedBall.val_mk]
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) (ClosedBall.collar (Circle.exp 0, 0))) :=
    ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (finCongr finrank_euclideanSpace_fin.symm)).map L.symm
  have hb : ∀ i, L (b (Fin.cast finrank_euclideanSpace_fin.symm i)) =
      EuclideanSpace.basisFun (Fin 2) ℝ i := fun i => by
    refine (congrArg L (Basis.map_apply _ _ _)).trans ((L.apply_symm_apply _).trans ?_)
    simp [Basis.reindex_apply]
    rfl
  have hout : IsOutwardPointing (𝓡∂ 2) (ClosedBall.collar (Circle.exp 0, 0))
      (b (Fin.cast finrank_euclideanSpace_fin.symm 0)) := by
    refine (ClosedBall.isOutwardPointing_iff_inner_pos hz _).2 ?_
    have := (hL _).symm.trans (hb 0)
    erw [this]
    simp [ClosedBall.collar, ClosedBall.val_mk, ClosedBall.planeEquiv,
      Complex.orthonormalBasisOneI_repr_apply, PiLp.inner_apply]
  have hvel : (b (Fin.cast finrank_euclideanSpace_fin.symm 1) : EuclideanSpace ℝ (Fin 2)) =
      (PuncturedTangentBundle.circleVelocity (I := 𝓡∂ 2) (fun w => ClosedBall.collar (w, 0))
        (Circle.exp 0)).2 := by
    refine L.injective ((hb 1).trans (((hL _).trans ((velocityLift_value 0 0).2.trans ?_)).symm))
    ext i
    fin_cases i <;> simp [ClosedBall.planeEquiv, Complex.orthonormalBasisOneI_repr_apply]
  have h1 := discAnnuli.positive () (Circle.exp 0) b hout hvel
  have h2 := A.positive () (Circle.exp 0)
  rw [hA] at h2
  exact (h2 b hout hvel).symm.trans h1

/-! ### The annuli of the cylinder -/

attribute [local instance] FiniteGauge.fact_finrank_cylinder

/-- Both boundary circles of the cylinder: the lower one run clockwise, the upper one
counterclockwise. -/
def cylinderAnnuli : BoundaryAnnuli FiniteGauge.cylinderOrientation (Fin 2) where
  toFun := FiniteGauge.cylinderCollar
  isEmbedding := (Continuous.isClosedEmbedding
    (continuous_sigma fun i => FiniteGauge.continuous_cylinderCollar i)
    fun ⟨i, a⟩ ⟨j, b⟩ h => by
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
        (FiniteGauge.injective_cylinderCollar (a₁ := (i, a)) (a₂ := (j, b)) h)
      rfl).isEmbedding
  iUnion_boundary := FiniteGauge.iUnion_range_cylinderCollar
  contMDiff := FiniteGauge.contMDiff_cylinderCollar
  regular := FiniteGauge.mfderiv_cylinderCollar_ne_zero
  positive := FiniteGauge.cylinderCollar_positive

/-- Distinct indices give distinct annuli. -/
theorem cylinder_index_injective {J : Type} (A : BoundaryAnnuli FiniteGauge.cylinderOrientation J)
    (j j' : J) (h : A.toFun j = A.toFun j') : j = j' :=
  congrArg Sigma.fst (A.isEmbedding.injective (a₁ := ⟨j, 1, 0⟩) (a₂ := ⟨j', 1, 0⟩) (congrFun h _))

/-- Every boundary circle has an annulus: the cylinder has no empty family of them. -/
theorem isEmpty_boundaryAnnuli_empty :
    IsEmpty (BoundaryAnnuli FiniteGauge.cylinderOrientation Empty) := ⟨fun A => by
  have h : FiniteGauge.cylinderCollar 1 (1, 0) ∈ ⋃ j, Set.range fun z => A.toFun j (z, 0) := by
    rw [A.iUnion_boundary, ← FiniteGauge.iUnion_range_cylinderCollar]
    exact Set.mem_iUnion.2 ⟨1, 1, rfl⟩
  obtain ⟨j, -⟩ := Set.mem_iUnion.1 h
  exact j.elim⟩

/-- The lower boundary circle of the cylinder does not run counterclockwise. -/
theorem lower_ne_counterclockwise (A : BoundaryAnnuli FiniteGauge.cylinderOrientation (Fin 2)) :
    A.toFun 0 ≠ fun x => (FiniteGauge.lowHeight x.2, x.1) := fun h => by
  obtain ⟨c, h0, h1⟩ := FiniteGauge.exists_cylinder_outward_frame 0 0
  have he : (fun w => A.toFun 0 (w, 0)) = FiniteGauge.cylinderParam 0 := funext fun w => by
    rw [h]
    simp [FiniteGauge.lowHeight, FiniteGauge.cylinderParam]
  have hp := congrFun he (Circle.exp 0)
  let c₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := c
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    c₀.reindex (finCongr FiniteGauge.fact_finrank_cylinder.out.symm)
  have hb : ∀ i, b (Fin.cast FiniteGauge.fact_finrank_cylinder.out.symm i) = c₀ i := fun i => by
    simp [b]
  have h2 := A.positive 0 (Circle.exp 0) b ((hb 0).symm ▸ hp.symm ▸ h0) ((hb 1).trans (h1.trans ?_))
  · rw [hp] at h2
    exact absurd ((FiniteGauge.cylinder_sign_iff 0 0 c h0 h1).1 h2) (by decide)
  · rw [he]
    exact (Manifold.mfderiv_circle_mul_exp (fun w => FiniteGauge.cylinderParam 0 w)
      (((FiniteGauge.contMDiff_cylinderParam 0).comp contMDiff_circleExp).of_le (by simp)) 0).symm

/-! ### General surfaces and the product local system of `GL₃(ℝ)` -/

open HopfAlgebra HopfAlgebra.GLThree Surface.ProductGLThree RootPairingExamples

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (finrank ℝ E = 2)]
  {M : Type} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} {S : Type} [TopologicalSpace S]
  [ChartedSpace M S] [IsManifold I 1 S] {o : Manifold.Orientation I S} {J : Type}

/-- A lifted point lies in the cut annuli exactly when its point of the boundary is unmarked. -/
theorem mem_liftedPieces_iff (A : BoundaryAnnuli o J) (B : Set S) (j : J) (z : Circle)
    (t : unitInterval) : A.velocityLift j t z ∈ A.liftedPieces B ↔ A.toFun j (z, 0) ∉ B := by
  constructor
  · rintro ⟨j', z', t', hB, h⟩
    have h' := A.isEmbedding.injective (a₁ := ⟨j', z', t'⟩) (a₂ := ⟨j, z, t⟩)
      (congrArg (fun v : PuncturedTangentBundle I S => v.1.1) h)
    cases h'
    exact hB
  · exact fun h => ⟨j, z, t, h, rfl⟩

/-- A decoration is determined by its values. -/
theorem decoration_ext {A : BoundaryAnnuli o J} {B : Set S} {α β : Decoration (system I S) A B}
    (h : α.toFun = β.toFun) : α = β := by
  cases α; cases β; cases h; rfl

/-- The decoration of the product with constant value `g U`. -/
def constDecoration (A : BoundaryAnnuli o J) (B : Set S) (g : Grp) :
    Decoration (system I S) A B :=
  ⟨fun v => point I S v.1 g, by
    let _ : TopologicalSpace Grp := ⊥
    exact continuous_quotient_mk'.comp (continuous_subtype_val.prodMk continuous_const),
    fun v => ⟨_, rfl, rfl⟩⟩

/-- **A decoration is a section.** Its value at a point of the lifted annuli lies over it. -/
theorem exists_eq_point (A : BoundaryAnnuli o J) (B : Set S) (α : Decoration (system I S) A B)
    (v : A.liftedPieces B) : ∃ g : Grp, α.toFun v = point I S v.1 g := by
  obtain ⟨⟨x, g⟩, he, rfl⟩ := α.exists_lift v
  exact ⟨g, he.symm⟩

/-- **A decoration is locally constant.** It takes one value along a lifted circle without
marked points. -/
theorem coord_eq_on_circle (A : BoundaryAnnuli o J) (α : Decoration (system I S) A ∅) (j : J)
    (t : unitInterval) (z w : Circle) :
    coord (α.toFun ⟨A.velocityLift j t z, j, z, t, not_false, rfl⟩) =
      coord (α.toFun ⟨A.velocityLift j t w, j, w, t, not_false, rfl⟩) := by
  let _ : TopologicalSpace (Grp ⧸ U) := ⊥
  have : DiscreteTopology (Grp ⧸ U) := ⟨rfl⟩
  exact PreconnectedSpace.constant inferInstance (continuous_coord.comp (α.continuous.comp
    ((A.velocityLift j t).continuous.subtype_mk fun z => ⟨j, z, t, not_false, rfl⟩)))

end General

/-- On the cylinder too a marked point removes exactly its radial segment. -/
theorem cylinder_mem_liftedPieces_iff
    (A : BoundaryAnnuli FiniteGauge.cylinderOrientation (Fin 2)) (B : Set (unitInterval × Circle))
    (j : Fin 2) (z : Circle) (t : unitInterval) :
    A.velocityLift j t z ∈ A.liftedPieces B ↔ A.toFun j (z, 0) ∉ B :=
  mem_liftedPieces_iff A B j z t

/-- On the cylinder a decoration is constant along the lifted circles. -/
theorem cylinder_coord_eq_on_circle
    (A : BoundaryAnnuli FiniteGauge.cylinderOrientation (Fin 2))
    (α : Decoration (system ((𝓡∂ 1).prod (𝓡 1)) (unitInterval × Circle)) A ∅) (j : Fin 2)
    (t : unitInterval) (z w : Circle) :
    coord (α.toFun ⟨A.velocityLift j t z, j, z, t, not_false, rfl⟩) =
      coord (α.toFun ⟨A.velocityLift j t w, j, w, t, not_false, rfl⟩) :=
  coord_eq_on_circle A α j t z w

/-- On the cylinder a decoration is a section. -/
theorem cylinder_exists_eq_point
    (A : BoundaryAnnuli FiniteGauge.cylinderOrientation (Fin 2)) (B : Set (unitInterval × Circle))
    (α : Decoration (system ((𝓡∂ 1).prod (𝓡 1)) (unitInterval × Circle)) A B)
    (v : A.liftedPieces B) :
    ∃ g : Grp, α.toFun v = point _ _ v.1 g :=
  exists_eq_point A B α v

/-- A marked point removes its whole radial segment, and only that. -/
theorem velocityLift_mem_singleton_iff (z w : Circle) (t : unitInterval) :
    discAnnuli.velocityLift () t z ∈ discAnnuli.liftedPieces {ClosedBall.collar (w, 0)} ↔
      z ≠ w := by
  rw [mem_liftedPieces_iff, Set.mem_singleton_iff]
  exact not_congr ⟨fun h => congrArg Prod.fst (ClosedBall.injective_collar h), fun h => by
    subst h; rfl⟩

/-- **Values are cosets of `U`.** Two constant decorations agree exactly when their values
differ by an element of `U`. -/
theorem constDecoration_eq_iff (g g' : Grp) :
    constDecoration discAnnuli ∅ g = constDecoration discAnnuli ∅ g' ↔ g⁻¹ * g' ∈ U := by
  constructor
  · intro h
    exact QuotientGroup.eq.1 (congrArg (fun α : Decoration (system (𝓡∂ 2) (ClosedBall 2))
        discAnnuli ∅ =>
      coord (α.toFun ⟨discAnnuli.velocityLift () 0 1, (), 1, 0, not_false, rfl⟩)) h)
  · intro h
    refine decoration_ext (funext fun v => Quotient.sound ⟨⟨MulOpposite.op (g'⁻¹ * g), ?_⟩, ?_⟩)
    · show g'⁻¹ * g ∈ U
      simpa using U.inv_mem h
    · exact Prod.ext rfl (mul_inv_cancel_left g' g)

/-- A twisted local system has more than one decoration: `U` is proper. -/
theorem constDecoration_scaling_ne :
    constDecoration discAnnuli ∅ scaling ≠ constDecoration discAnnuli ∅ 1 := by
  rw [Ne, constDecoration_eq_iff, mul_one, inv_mem_iff]
  exact scaling_notMem_U

/-- `U` is not trivial: moving the value by `x_α(1)` does not change the decoration. -/
theorem constDecoration_rootPoint (g : Grp) :
    constDecoration discAnnuli ∅ (g * rootPoint (rootHomGL3 ℝ 0) (1 : ℝ)) =
        constDecoration discAnnuli ∅ g ∧
      rootPoint (rootHomGL3 ℝ 0) (1 : ℝ) ≠ (1 : Grp) := by
  refine ⟨((constDecoration_eq_iff _ _).2 ?_).symm, fun h => ?_⟩
  · rw [inv_mul_cancel_left]
    exact Subgroup.subset_closure ⟨0, (gl3_isPos_iff _).2 (by decide),
      _, isRootHom_gl3 0, 1, rfl⟩
  · have := congrArg (fun g => toMatrix g 0 1) h
    simp [toMatrix_rootPoint, pos, Matrix.transvection] at this

/-- The two marked points `±1`. -/
def twoPoints : Set (ClosedBall 2) := {ClosedBall.collar (1, 0), ClosedBall.collar (-1, 0)}

/-- **A value for each piece.** With two marked points a decoration can differ on the two
pieces of the lifted annulus. -/
theorem exists_decoration_twoPoints (g g' : Grp) :
    ∃ α : Decoration (system (𝓡∂ 2) (ClosedBall 2)) discAnnuli twoPoints,
      ∀ v : discAnnuli.liftedPieces twoPoints, coord (α.toFun v) =
        if 0 < v.1.1.1.val 1 then QuotientGroup.mk g else QuotientGroup.mk g' := by
  classical
  have hne : ∀ v : discAnnuli.liftedPieces twoPoints, v.1.1.1.val 1 ≠ 0 := by
    rintro ⟨_, ⟨⟩, z, t, hz, rfl⟩
    change ((1 - (t : ℝ) / 2) • ClosedBall.planeEquiv (z : ℂ)) 1 ≠ 0
    intro h
    have him : (z : ℂ).im = 0 := by
      have : (1 - (t : ℝ) / 2) ≠ 0 := by linarith [t.2.2]
      simpa [ClosedBall.planeEquiv, Complex.orthonormalBasisOneI_repr_apply, this] using h
    have hsq := Circle.normSq_coe z
    rw [Complex.normSq_apply, him, mul_zero, add_zero] at hsq
    rcases mul_self_eq_one_iff.1 hsq with hr | hr
    · exact hz (Or.inl (congrArg (fun w => ClosedBall.collar (w, (0 : unitInterval)))
        (Circle.ext (Complex.ext (by simpa using hr) (by simpa using him)))))
    · exact hz (Or.inr (congrArg (fun w => ClosedBall.collar (w, (0 : unitInterval)))
        (Circle.ext (Complex.ext (by simpa using hr) (by simpa using him)))))
  let c : discAnnuli.liftedPieces twoPoints → ℝ := fun v => v.1.1.1.val 1
  have hc : Continuous c := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    (continuous_subtype_val.comp ((PuncturedTangentBundle.proj (I := 𝓡∂ 2)
      (M := ClosedBall 2)).continuous.comp continuous_subtype_val))
  refine ⟨⟨fun v => point _ _ v.1 (if 0 < c v then g else g'), ?_,
    fun v => ⟨_, rfl, rfl⟩⟩, fun v => apply_ite (QuotientGroup.mk (s := U)) _ _ _⟩
  let _ : TopologicalSpace Grp := ⊥
  refine continuous_quotient_mk'.comp (continuous_subtype_val.prodMk ?_)
  refine Continuous.if (fun v hv => ?_) continuous_const continuous_const
  exact absurd (frontier_lt_subset_eq continuous_const hc hv).symm (hne v)

end TwistedGLocalSystem.Sanity

end
