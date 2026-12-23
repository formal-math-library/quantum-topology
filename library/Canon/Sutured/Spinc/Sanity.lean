import Canon.FloerAnalysis.Naturality.Based
import Canon.Lemmas.Sutured.Spinc.BallForm
import Canon.Lemmas.Sutured.Spinc.ClosedManifold
import Canon.Manifold.Orientation.ModelChange
import Canon.Sutured.Diagram.Sanity
import Canon.Sutured.Models.BallSpinc
import Canon.Sutured.Models.SolidTorusSpinc
import Canon.Sutured.Models.SphereHopfFields
import Canon.Sutured.Models.TwoSpheresHopfFields
import Canon.Sutured.Spinc

/-!
# Tests for `Spin^c` structures of sutured manifolds

The ball with one suture has a compatible field; its opposite and the zero field are not compatible,
nor is any field with a jump, nor any at all when there are tori.  The boundary vectors form a
non-empty convex set without zero.  On a connected manifold two classes are equal exactly when the
fields are homotopic outside an open ball with fixed boundary values, as in the source.  The ball
has one structure and the balanced solid torus with two longitudinal sutures has at least two, whose
fields are homotopic when the boundary values are free.  On the 3-sphere one structure has two
fields that are not homotopic on the whole sphere, so removing a point matters; on two 3-spheres one
point is not enough, as a point of each component is removed.  On a closed manifold the structures
are those of Heegaard Floer homology.
-/

namespace Sutured.Test

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold

noncomputable section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- Example: the field of the ball is compatible. -/
theorem isBoundaryCompatible_ballFlow : ballSutured.IsBoundaryCompatible ballFlow :=
  ⟨contMDiff_ballFlow.continuous, ballFlow_ne_zero, isBoundaryVector_ballFlow, rfl⟩

/-- Example: the structure of that field. -/
def ballSpinc : ballSutured.Spinc :=
  SuturedManifold.Spinc.mk ballSutured ballFlow isBoundaryCompatible_ballFlow

/-- A positive multiple of a compatible field has the same class. -/
theorem spinc_mk_smul (γ : SuturedManifold o) {v : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hv : γ.IsBoundaryCompatible v) {c : ℝ} (hc : 0 < c)
    (hcv : γ.IsBoundaryCompatible fun x => c • v x) :
    SuturedManifold.Spinc.mk γ v hv = SuturedManifold.Spinc.mk γ (fun x => c • v x) hcv := by
  refine (SuturedManifold.Spinc.mk_eq_mk_iff hv hcv).2
    (SuturedManifold.areHomologousFields_of_segment_ne_zero hv hcv fun t ht y h0 => hv.2.1 y ?_)
  have h1 : ((1 - t) + t * c) • v y = 0 := by rw [← h0]; module
  refine (smul_eq_zero.1 h1).resolve_left (ne_of_gt ?_)
  rcases ht.2.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg ht.1 hc.le)
  · simpa [h] using hc

/-- Twice the field of the ball is compatible. -/
theorem isBoundaryCompatible_two_smul_ballFlow :
    ballSutured.IsBoundaryCompatible fun x => (2 : ℝ) • ballFlow x := by
  refine ⟨((contMDiff_const (c := (2 : ℝ))).smul_section contMDiff_ballFlow).continuous,
    fun x => smul_ne_zero two_ne_zero (ballFlow_ne_zero x), fun x => ⟨?_, ?_, ?_⟩, rfl⟩
  · intro hx
    have h := (isBoundaryVector_ballFlow x).1 hx
    rw [ClosedBall.isOutwardPointing_iff_inner_pos hx.1.1] at h ⊢
    rw [map_smul, real_inner_smul_left]
    linarith
  · intro hx
    have h := (isBoundaryVector_ballFlow x).2.1 hx
    rw [ClosedBall.isOutwardPointing_iff_inner_pos hx.1.1] at h ⊢
    rw [map_neg, map_smul, inner_neg_left, real_inner_smul_left]
    rw [map_neg, inner_neg_left] at h
    linarith
  · intro i z t ht he
    obtain ⟨c, hc, hcv⟩ := (isBoundaryVector_ballFlow x).2.2 i z t ht he
    refine ⟨2 * c, by positivity, ?_⟩
    change (2 : ℝ) • @id (EuclideanSpace ℝ (Fin 3)) (ballFlow x) = _
    rw [show @id (EuclideanSpace ℝ (Fin 3)) (ballFlow x) = _ from hcv, smul_smul]

/-- Different compatible fields can give one class: a field and twice it do. -/
theorem exists_spinc_mk_eq_of_ne :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (hu : γ.IsBoundaryCompatible u)
      (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ v hv ∧ u ≠ v := by
  refine ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, ballSutured, ballFlow, fun x => (2 : ℝ) • ballFlow x, isBoundaryCompatible_ballFlow,
    isBoundaryCompatible_two_smul_ballFlow,
    spinc_mk_smul _ isBoundaryCompatible_ballFlow two_pos isBoundaryCompatible_two_smul_ballFlow,
    fun h => ?_⟩
  set q : ClosedBall 3 := ClosedBall.mk 0 (by simp)
  refine ballFlow_ne_zero q ?_
  have h' := congrFun h q
  rw [two_smul] at h'
  exact left_eq_add.1 h'

/-- Non-example: the zero field. -/
theorem not_isBoundaryCompatible_zero : ∀ (X : Type) [TopologicalSpace X]
      [ChartedSpace (EuclideanHalfSpace 3) X]
      [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] [Nonempty X]
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o),
      ¬ γ.IsBoundaryCompatible fun _ => 0 :=
  fun X _ _ _ _ _ _ _ _ h => h.2.1 (Classical.arbitrary X) rfl

/-- Non-example: the opposite field leaves through the lower cap. -/
theorem not_isBoundaryCompatible_neg_ballFlow :
    ¬ ballSutured.IsBoundaryCompatible fun x => -ballFlow x := by
  intro h
  set q : ClosedBall 3 :=
    ClosedBall.mk !₂[0, 0, 1] (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])
  have hn : ‖q.val‖ = 1 := by
    simp [q, ClosedBall.val_mk, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hq : q ∈ ballSutured.rPlus \ ballSutured.annuli := by
    refine ⟨⟨hn, ?_⟩, ?_⟩
    · simp [q, ClosedBall.val_mk]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
    · rw [annuli_ballSutured]
      rintro ⟨-, h2⟩
      simp [q, ClosedBall.val_mk] at h2
      have : (1 : ℝ) < Real.sqrt 2 := Real.one_lt_sqrt_two
      linarith [inv_lt_one_of_one_lt₀ this]
  have h1 := (isBoundaryVector_ballFlow q).1 hq
  have h2 := (h.2.2.1 q).1 hq
  rw [ClosedBall.isOutwardPointing_iff_inner_pos hn] at h1 h2
  rw [map_neg, inner_neg_left] at h2
  linarith

/-- Compatible fields have no jumps: two that agree off one point are equal. -/
theorem isBoundaryCompatible_eq_of_eq_off_point : ∀ (X : Type) [TopologicalSpace X]
      [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x), γ.IsBoundaryCompatible u → γ.IsBoundaryCompatible v →
      ∀ x, (∀ y ≠ x, u y = v y) → u = v := by
  intro X _ _ _ _ _ o γ u v hu hv x h
  have hne : (𝓝[≠] x).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun U hU => ?_)
    obtain ⟨W, hW, ⟨a, ha⟩, hWt, hWU⟩ := (𝓡∂ 3).exists_isOpen_symm_mem_interior x hU
    have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 3)) a
    obtain ⟨b, hb, hab⟩ := (infinite_of_mem_nhds a (hW.mem_nhds ha)).exists_notMem_finset
      {extChartAt (𝓡∂ 3) x x}
    exact ⟨_, (hWU b hb).1, fun e => hab (Finset.mem_singleton.2 (((extChartAt (𝓡∂ 3) x).right_inv
      (hWt hb)).symm.trans (congrArg _ e)))⟩
  funext y
  rcases ne_or_eq y x with hy | rfl
  · exact h y hy
  have key : ∀ w : ∀ x : X, TangentSpace (𝓡∂ 3) x,
      Continuous (fun x => (⟨x, w x⟩ : TangentBundle (𝓡∂ 3) X)) → Tendsto
        (fun p => (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡∂ 3)) y ⟨p, w p⟩).2)
        (𝓝[≠] y) (𝓝 (trivializationAt _ (TangentSpace (𝓡∂ 3)) y ⟨y, w y⟩).2) := fun w hw =>
    ((FiberBundle.continuousAt_totalSpace _ _).1 hw.continuousAt).2.mono_left nhdsWithin_le_nhds
  refine ((trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡∂ 3)) y)
    |>.continuousLinearEquivAt ℝ y (FiberBundle.mem_baseSet_trivializationAt' y)).injective ?_
  exact tendsto_nhds_unique ((key u hu.1).congr' (eventually_mem_nhdsWithin.mono fun p hp => by
    rw [h p hp])) (key v hv.1)

/-- Value: some compatible field leaves the manifold at a point of `R₊`. -/
theorem exists_isOutwardPointing_on_rPlus :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (x : X), γ.IsBoundaryCompatible v ∧
        x ∈ γ.rPlus \ γ.annuli ∧ IsOutwardPointing (𝓡∂ 3) x (v x) := by
  set q : ClosedBall 3 :=
    ClosedBall.mk !₂[0, 0, 1] (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three])
  have hn : ‖q.val‖ = 1 := by
    simp [q, ClosedBall.val_mk, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hc : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_sqrt_two
  have hq : q ∈ ballSutured.rPlus \ ballSutured.annuli := by
    refine ⟨⟨hn, by simpa [q, ClosedBall.val_mk] using hc.le⟩, ?_⟩
    rw [annuli_ballSutured]
    rintro ⟨-, h2⟩
    simp [q, ClosedBall.val_mk] at h2
    linarith
  exact ⟨ClosedBall 3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _,
    ballSutured, ballFlow, q, isBoundaryCompatible_ballFlow, hq,
    (isBoundaryVector_ballFlow q).1 hq⟩

/-- A vector is a positive multiple of itself. -/
theorem isPositiveMultiple_self :
    SuturedManifold.IsPositiveMultiple (1 : ℝ) (1 : ℝ) :=
  ⟨1, one_pos, (one_smul ℝ _).symm⟩

/-- Non-example: a sutured manifold with tori has no compatible field. -/
theorem not_isBoundaryCompatible_of_tori : ∀ (X : Type) [TopologicalSpace X]
      [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (v : ∀ x : X, TangentSpace (𝓡∂ 3) x), γ.tori.Nonempty → ¬ γ.IsBoundaryCompatible v :=
  fun _ _ _ _ _ _ _ _ _ ht h => ht.ne_empty h.2.2.2

/-- On a balanced sutured manifold, where the source works, compatible means continuous, without
zeros, and with the boundary condition. -/
theorem isBoundaryCompatible_iff_of_isBalanced {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X]
    {o : Manifold.Orientation (𝓡∂ 3) X} (γ : SuturedManifold o) (h : γ.IsBalanced)
    (v : ∀ x : X, TangentSpace (𝓡∂ 3) x) :
    γ.IsBoundaryCompatible v ↔ Continuous (fun x => (⟨x, v x⟩ : TangentBundle (𝓡∂ 3) X)) ∧
      (∀ x, v x ≠ 0) ∧ ∀ x, γ.IsBoundaryVector x (v x) :=
  ⟨fun hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩,
    fun hv => ⟨hv.1, hv.2.1, hv.2.2, tori_eq_empty_of_isBalanced γ h⟩⟩

/-- The allowed values at a boundary point outside the tori are a non-empty convex set without
zero, so a contractible one: the choice of the field on the boundary is harmless. -/
theorem isBoundaryVector_convex_nonempty (γ : SuturedManifold o) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hxt : x ∉ γ.tori) :
    (∃ a, γ.IsBoundaryVector x a) ∧ (∀ a, γ.IsBoundaryVector x a → a ≠ 0) ∧
      ∀ a b, γ.IsBoundaryVector x a → γ.IsBoundaryVector x b → ∀ t ∈ Icc (0 : ℝ) 1,
        γ.IsBoundaryVector x ((1 - t) • a + t • b) :=
  ⟨SuturedManifold.exists_isBoundaryVector x, fun _ ha => ha.ne_zero hx hxt,
    fun _ _ ha hb _ ht => ha.segment hb ht⟩

/-- Contractibility: two compatible fields are joined along the whole boundary by their segment,
through allowed values without zeros. -/
theorem segment_boundary (γ : SuturedManifold o) {u v : ∀ x : M, TangentSpace (𝓡∂ 3) x}
    (hu : γ.IsBoundaryCompatible u) (hv : γ.IsBoundaryCompatible v) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ.IsBoundaryVector x ((1 - t) • u x + t • v x) ∧ (1 - t) • u x + t • v x ≠ 0 := by
  have h := (hu.2.2.1 x).segment (hv.2.2.1 x) ht
  exact ⟨h, h.ne_zero hx (by simp [hu.2.2.2])⟩

/-- The source's definition given back: on a connected sutured manifold two fields with the same
boundary values have one class exactly when, outside an open ball in the interior, they are
joined by a homotopy of fields without zeros that is fixed on the boundary. -/
theorem spinc_mk_eq_iff_homotopic_rel_boundary [ConnectedSpace M] (γ : SuturedManifold o)
    {u v : ∀ x : M, TangentSpace (𝓡∂ 3) x} (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) (huv : ∀ y ∈ (𝓡∂ 3).boundary M, u y = v y) :
    SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ v hv ↔
      ∃ B : Set M, SuturedManifold.IsOpenChartBall B ∧
        ∃ G : ℝ → ∀ y : M, TangentSpace (𝓡∂ 3) y,
          ContinuousOn (fun p : ℝ × M => (⟨p.2, G p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
            (Icc 0 1 ×ˢ Bᶜ) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ Bᶜ, G t y ≠ 0) ∧
          (∀ y ∈ Bᶜ, G 0 y = u y ∧ G 1 y = v y) ∧
          ∀ t, ∀ y ∈ (𝓡∂ 3).boundary M, G t y = u y :=
  SuturedManifold.spinc_mk_eq_iff_exists_ball hu hv huv

/-- The classes are no coarser than homology: being homologous is an equivalence relation. -/
theorem spinc_mk_eq_iff_areHomologousFields (γ : SuturedManifold o)
    {u v : ∀ x : M, TangentSpace (𝓡∂ 3) x} (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) :
    SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ v hv ↔
      γ.AreHomologousFields u v :=
  SuturedManifold.Spinc.mk_eq_mk_iff hu hv

/-- Value: the ball with one suture has exactly one structure, all fields having one class. -/
theorem existsUnique_spinc_ball : ∃! _s : ballSutured.Spinc, True :=
  ⟨ballSpinc, trivial, fun s _ =>
    (SuturedManifold.subsingleton_spinc_closedBall (γ := ballSutured) rfl).elim s ballSpinc⟩

/-- Value: on the balanced solid torus with two longitudinal sutures the field that wraps round
the core has another class than the plain one. -/
theorem spinc_mk_plainField_ne_wrappedField :
    SuturedManifold.Spinc.mk SolidTorusExample.sutured SolidTorusExample.plainField
        SolidTorusExample.isBoundaryCompatible_plainField ≠
      SuturedManifold.Spinc.mk SolidTorusExample.sutured SolidTorusExample.wrappedField
        SolidTorusExample.isBoundaryCompatible_wrappedField :=
  fun h => SolidTorusExample.not_areHomologousFields
    ((SuturedManifold.Spinc.mk_eq_mk_iff _ _).1 h)

/-- Some balanced sutured manifold has two different structures. -/
theorem exists_isBalanced_spinc_mk_ne :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (hu : γ.IsBoundaryCompatible u)
      (hv : γ.IsBoundaryCompatible v),
        γ.IsBalanced ∧ SuturedManifold.Spinc.mk γ u hu ≠ SuturedManifold.Spinc.mk γ v hv :=
  ⟨Manifold3.SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, SolidTorusExample.sutured, _, _, SolidTorusExample.isBoundaryCompatible_plainField,
    SolidTorusExample.isBoundaryCompatible_wrappedField, SolidTorusExample.isBalanced_sutured,
    spinc_mk_plainField_ne_wrappedField⟩

open SolidTorusExample Manifold3 in
/-- Without the boundary condition a homotopy of fields without zeros joins the two fields of the
solid torus: the disc shrinks to its centre, where the one vector turns into the other, and grows
again. -/
theorem exists_homotopy_plainField_wrappedField :
    ∃ F : ℝ → ∀ y : Manifold3.SolidTorus, TangentSpace (𝓡∂ 3) y,
      Continuous (fun p : ℝ × Manifold3.SolidTorus =>
        (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) Manifold3.SolidTorus)) ∧
        (∀ t y, F t y ≠ 0) ∧ F 0 = plainField ∧ F 1 = wrappedField := by
  let c : ℝ → ℝ := fun x => projIcc (0 : ℝ) 1 zero_le_one x
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have c0 : ∀ x ≤ 0, c x = 0 := fun x h => congrArg Subtype.val (projIcc_of_le_left zero_le_one h)
  have c1 : ∀ x, 1 ≤ x → c x = 1 := fun x h =>
    congrArg Subtype.val (projIcc_of_right_le zero_le_one h)
  have hcw : ∀ (x : ℝ) (w : EuclideanSpace ℝ (Fin 2)), ‖w‖ ≤ 1 → ‖c x • w‖ ≤ 1 := fun x w hw => by
    have h : c x ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one x).2
    rw [norm_smul, Real.norm_of_nonneg h.1]
    exact mul_le_one₀ h.2 (norm_nonneg _) hw
  let C : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun t w =>
    c (2 - 3 * t) • withCore (fun _ => upUnit) (c (1 - 3 * t) • w) +
      (1 - c (2 - 3 * t)) • withCore wrap (c (3 * t - 2) • w) +
      (c (2 - 3 * t) * (1 - c (2 - 3 * t))) • !₂[1, 0, 0]
  have hC0 : ∀ t w, ‖w‖ ≤ 1 → C t w ≠ 0 := fun t w hw => by
    rcases le_or_gt t (1 / 3) with h | h
    · simp only [C, c1 (2 - 3 * t) (by linarith)]
      simpa using withCore_ne_zero (fun _ _ => upUnit_ne_zero) _ (hcw _ w hw)
    rcases le_or_gt (2 / 3) t with h' | h'
    · simp only [C, c0 (2 - 3 * t) (by linarith)]
      simpa using withCore_ne_zero (fun q _ => wrap_ne_zero q) _ (hcw _ w hw)
    · simp only [C, c0 (1 - 3 * t) (by linarith), c0 (3 * t - 2) (by linarith)]
      intro h0
      have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      simp [withCore, upUnit, wrap] at e0 e2
      rcases e0 with e | e <;> linarith
  have key : ∀ (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ),
      Continuous φ → (∀ q, ‖q‖ = 1 → φ q = upUnit) → Continuous f →
      Continuous fun q : ℝ × Manifold3.SolidTorus =>
        withCore φ (c (f q.1) • (Manifold3.SolidTorus.disc q.2).val) :=
    fun φ f hφ hb hf => (continuousOn_withCore hφ hb).comp_continuous
      ((hc.comp (hf.comp continuous_fst)).smul (contMDiff_discVal.continuous.comp continuous_snd))
      fun q => by simpa using hcw _ _ (Manifold3.SolidTorus.disc q.2).norm_val_le
  have hc' : Continuous fun q : ℝ × Manifold3.SolidTorus => c (2 - 3 * q.1) := hc.comp (by fun_prop)
  have hC : Continuous fun q : ℝ × Manifold3.SolidTorus =>
      C q.1 (Manifold3.SolidTorus.disc q.2).val :=
    ((hc'.smul (key _ (fun t => 1 - 3 * t) continuous_const (fun _ _ => rfl) (by fun_prop))).add
      ((continuous_const.sub hc').smul (key _ (fun t => 3 * t - 2) continuous_wrap
        (fun _ h => wrap_of_norm_eq_one h) (by fun_prop)))).add
      ((hc'.mul (continuous_const.sub hc')).smul continuous_const)
  have ht : Continuous fun q : ℂ × EuclideanSpace ℝ (Fin 3) => turned q.1 q.2 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  refine ⟨fun t => fieldOf (C t), (continuous_totalSpaceMk_symm_mvfderiv
    (contMDiff_immersion.of_le (by simp)) derivEquiv fun _ _ => rfl).comp (continuous_snd.prodMk
      (ht.comp ((contMDiff_angleCoe.continuous.comp continuous_snd).prodMk hC))),
    fun t => fieldOf_ne_zero (hC0 t), congrArg fieldOf (funext fun w => ?_),
    congrArg fieldOf (funext fun w => ?_)⟩
  · simp [C, c1]
  · simp only [C, c0 (2 - 3 * 1) (by norm_num), c1 (3 * 1 - 2) (by norm_num)]
    simp

/-- Keeping the boundary condition matters: some sutured manifold has two structures whose fields a
homotopy without zeros joins on the whole manifold. -/
theorem exists_spinc_mk_ne_homotopic :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (hu : γ.IsBoundaryCompatible u)
      (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ u hu ≠ SuturedManifold.Spinc.mk γ v hv ∧
          ∃ F : ℝ → ∀ y : X, TangentSpace (𝓡∂ 3) y,
            Continuous (fun p : ℝ × X => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) X)) ∧
              (∀ t y, F t y ≠ 0) ∧ F 0 = u ∧ F 1 = v :=
  ⟨Manifold3.SolidTorus, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    _, SolidTorusExample.sutured, _, _, SolidTorusExample.isBoundaryCompatible_plainField,
    SolidTorusExample.isBoundaryCompatible_wrappedField, spinc_mk_plainField_ne_wrappedField,
    exists_homotopy_plainField_wrappedField⟩

/-- Removing a point matters: some connected sutured manifold has two fields of one class that no
homotopy with the boundary condition and without zeros joins on the whole manifold, as the field
of the Hopf map and a constant one on the 3-sphere. -/
theorem exists_spinc_mk_eq_not_homotopic :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (hu : γ.IsBoundaryCompatible u)
      (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ v hv ∧
          ¬ ∃ F : ℝ → ∀ y : X, TangentSpace (𝓡∂ 3) y,
            ContinuousOn (fun p : ℝ × X => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) X))
              (Icc 0 1 ×ˢ univ) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
            ∀ y, F 0 y = u y ∧ F 1 y = v y :=
  SphereHopfFields.exists_spinc_mk_eq_not_homotopic

/-- A point of each component is removed: two 3-spheres have two fields of one class that no
homotopy with the boundary condition and without zeros joins off one given point. -/
theorem exists_spinc_mk_eq_not_homotopic_off_point :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 3) X)
      (_ : IsManifold (𝓡∂ 3) ∞ X) (_ : CompactSpace X) (_ : T2Space X)
      (o : Manifold.Orientation (𝓡∂ 3) X) (γ : SuturedManifold o)
      (u v : ∀ x : X, TangentSpace (𝓡∂ 3) x) (hu : γ.IsBoundaryCompatible u)
      (hv : γ.IsBoundaryCompatible v),
        SuturedManifold.Spinc.mk γ u hu = SuturedManifold.Spinc.mk γ v hv ∧
          ∃ x ∈ (𝓡∂ 3).interior X, ¬ ∃ F : ℝ → ∀ y : X, TangentSpace (𝓡∂ 3) y,
            ContinuousOn (fun p : ℝ × X => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) X))
              (Icc 0 1 ×ˢ {x}ᶜ) ∧
            (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ≠ x, F t y ≠ 0 ∧ γ.IsBoundaryVector y (F t y)) ∧
            ∀ y ≠ x, F 0 y = u y ∧ F 1 y = v y :=
  SphereHopfFields.exists_spinc_mk_eq_not_homotopic_off_point

/-- On a closed oriented manifold, charted over the half-space, there is the sutured structure
without sutures, and for every sutured structure the `Spin^c` structures are those of the manifold
in Heegaard Floer homology: the identity carries the classes of fields to each other. -/
theorem exists_equiv_spinClass (X : FloerAnalysis.BasedThreeManifold) :
    Nonempty (SuturedManifold (OverHalfSpace.orientation 3 X.orientation)) ∧
      ∀ γ : SuturedManifold (OverHalfSpace.orientation 3 X.orientation),
        ∃ E : X.SpinClass ≃ γ.Spinc, ∀ u hu v hv,
          (∀ q, v (OverHalfSpace.diffeomorph 3 X.carrier ∞ q) =
            mfderiv (𝓡 3) (𝓡∂ 3) (OverHalfSpace.diffeomorph 3 X.carrier ∞) q (u q)) →
          E (VectorFieldClass.mk u hu) = SuturedManifold.Spinc.mk γ v hv :=
  ⟨⟨{ numAnnuli := 0
      collar i := i.elim0
      collar_isEmbedding i := i.elim0
      collar_subset i := i.elim0
      collar_disjoint i := i.elim0
      tori := ∅
      rPlus := ∅
      rMinus := ∅
      isClosed_tori := isClosed_empty
      isClosed_rPlus := isClosed_empty
      isClosed_rMinus := isClosed_empty
      disjoint_rPlus_rMinus := disjoint_empty _
      disjoint_tori := empty_disjoint _
      disjoint_tori_collar i := i.elim0
      tori_torus _ h := h.elim
      boundary_eq := by
        rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
        simp
      mem_rPlus_iff i := i.elim0
      mem_rMinus_iff i := i.elim0
      positive i := i.elim0 }⟩, fun γ => γ.exists_equiv_vectorFieldClass _⟩

/-- Every structure is the class of a compatible field. -/
theorem exists_spinc_mk_eq (γ : SuturedManifold o) (s : γ.Spinc) :
    ∃ (v : ∀ x : M, TangentSpace (𝓡∂ 3) x) (hv : γ.IsBoundaryCompatible v),
      SuturedManifold.Spinc.mk γ v hv = s := by
  induction s using Quot.inductionOn with
  | h v => exact ⟨v.1, v.2, rfl⟩

end

end Sutured.Test
