import Canon.Lemmas.Lasagna.Twist.Shells.Angles
import Canon.Lemmas.Links3.Manifold.TransverseSpheres
import Canon.Published3.Manifold.MinimalPosition
import Canon.Published3.Manifold.TransverseSurfaces.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for surfaces in minimal position

* Surfaces that do not meet are in minimal position, and transverse surfaces come to minimal
  position by an isotopy of one of them.
* Two unit spheres in space that meet in a circle are not in minimal position.
* Two coordinate tori in the 3-torus are in minimal position and meet in one circle.
-/

namespace Published3
namespace MinimalPositionSanity

open Metric Set Topology
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The number of components is zero exactly for the empty set. -/
theorem card_eq_zero_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    ENat.card (ConnectedComponents A) = 0 ↔ A = ∅ := by
  rw [ENat.card_eq_zero_iff_empty, ← isEmpty_coe_sort]
  exact ⟨fun h => ⟨fun x => h.elim x⟩, fun h => Quot.instIsEmpty⟩

/-- Transverse surfaces that do not meet are in minimal position. -/
theorem of_disjoint {S T : Set M} (h : AreTransverseSurfaces (𝓡 2) (𝓡 2) I S T)
    (hd : Disjoint S T) : AreInMinimalPosition I S T := by
  refine ⟨h, fun _ _ _ => ?_⟩
  rw [card_eq_zero_iff.2 hd.inter_eq]
  exact zero_le

omit [IsManifold I ∞ M] in
/-- The composite of two maps isotopic to the identity is isotopic to the identity. -/
theorem isIsotopicToIdOff_comp {W : Set M} {g h : M → M} (hg : Export.IsIsotopicToIdOff I W g)
    (hh : Export.IsIsotopicToIdOff I W h) : Export.IsIsotopicToIdOff I W (h ∘ g) := by
  obtain ⟨ψ, ⟨h1, h2, -⟩, ⟨K, hK, hKW, hKf⟩, rfl⟩ := hg
  obtain ⟨φ, ⟨h3, h4, -⟩, ⟨L, hL, hLW, hLf⟩, rfl⟩ := hh
  have hf : ∀ t, ∀ x ∉ K ∪ L, ((ψ t).trans (φ t)) x = x := fun t x hx => by
    change φ t (ψ t x) = x
    rw [hKf t x fun h => hx (Or.inl h), hLf t x fun h => hx (Or.inr h)]
  refine ⟨fun t => (ψ t).trans (φ t), ⟨h3.comp (contMDiff_fst.prodMk h1), ?_,
    K ∪ L, hK.union hL, hf⟩, ⟨K ∪ L, hK.union hL, hKW.union_left hLW, hf⟩, rfl⟩
  change (ψ 0).trans (φ 0) = _
  rw [h2, h4]
  rfl

/-- **Every surface has a position with the fewest circles**: transverse surfaces come to minimal
position by an isotopy of one of them. -/
theorem exists_areInMinimalPosition {S T : Set M} (h : AreTransverseSurfaces (𝓡 2) (𝓡 2) I S T) :
    ∃ g : M → M, Export.IsIsotopicToIdOff I (I.boundary M) g ∧
      AreInMinimalPosition I S (g '' T) := by
  let A : Set (M → M) := {g | Export.IsIsotopicToIdOff I (I.boundary M) g ∧
    AreTransverseSurfaces (𝓡 2) (𝓡 2) I S (g '' T)}
  have hA : A.Nonempty := ⟨id, ⟨fun _ => Diffeomorph.refl I M ∞,
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩,
    ⟨∅, isCompact_empty, Set.empty_disjoint _, fun _ _ _ => rfl⟩, rfl⟩, by rwa [image_id]⟩
  obtain ⟨g, hg, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ A)
    (fun g => ENat.card (ConnectedComponents ↥(S ∩ g '' T))) hA
  refine ⟨g, hg.1, hg.2, fun h hh ht => ?_⟩
  rw [← image_comp] at ht ⊢
  exact (le_total _ _).elim id fun hle => hmin ⟨isIsotopicToIdOff_comp hg.1 hh, ht⟩ hle

/-! ### Two spheres in space -/

/-- Two unit spheres whose centres have distance one meet in a circle, but they are not in minimal
position: one of them can be moved away from the other. -/
theorem not_areInMinimalPosition_spheres : ¬ AreInMinimalPosition (𝓡 3)
    (sphere (EuclideanSpace.single 0 1) 1) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 with he
  rintro ⟨-, hmin⟩
  obtain ⟨h, hh, himage⟩ := exists_isIsotopicToIdOff_image_sphere ((4 : ℝ) • e)
  have hdist : dist e ((4 : ℝ) • e) = 3 := by
    rw [dist_eq_norm, show e - (4 : ℝ) • e = (-3 : ℝ) • e by module, norm_smul]
    simp [he]
  have hd : sphere e 1 ∩ sphere ((4 : ℝ) • e) 1 = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := dist_triangle_left e ((4 : ℝ) • e) x
    rw [hdist, mem_sphere.1 hx.1, mem_sphere.1 hx.2] at h1
    norm_num at h1
  have h1 := hmin h (by rwa [ModelWithCorners.Boundaryless.boundary_eq_empty]) (himage ▸
    areTransverseSurfaces_sphere (dist_pos.1 (by rw [hdist]; norm_num)) (by rw [hdist]; norm_num))
  rw [himage, card_eq_zero_iff.2 hd, nonpos_iff_eq_zero, card_eq_zero_iff] at h1
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : !₂[1 / 2, √3 / 2, 0] ∈ sphere e 1 ∩ sphere 0 1 → False := fun hx => h1.subset hx
  refine h2 ⟨?_, ?_⟩
  · rw [mem_sphere_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp [he, div_pow, h3]
    norm_num
  · rw [mem_sphere_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_eq_one]
    simp [div_pow, h3]
    norm_num

/-- Only transverse surfaces are in minimal position: a point of space is no surface. -/
theorem not_areInMinimalPosition_point :
    ¬ AreInMinimalPosition (𝓡 3) {(0 : EuclideanSpace ℝ (Fin 3))} ∅ := fun h =>
  AreTransverseSurfacesSanity.not_point h.1

/-! ### Two tori in the 3-torus -/

/-- A map of the circle to itself that is joined to the identity by maps of the circle takes the
value one. -/
theorem exists_apply_eq_one {F : ℝ × ℝ → Circle} (hF : Continuous F)
    (h0 : ∀ θ, F (0, θ) = Circle.exp θ) (hp : ∀ t, F (t, 2 * Real.pi) = F (t, 0)) :
    ∃ θ, F (1, θ) = 1 := by
  obtain ⟨L, hL, hFL⟩ := Lasagna.exists_angle_plane (f := fun p => (F p : ℂ))
    (continuous_subtype_val.comp hF) fun p => Circle.coe_ne_zero _
  have h1 : ∀ p, F p = Circle.exp (L p) := fun p => Circle.ext <| Complex.ext
    (by rw [(hFL p).1, Circle.norm_coe, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re])
    (by rw [(hFL p).2, Circle.norm_coe, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im])
  have hcos : ∀ a b : ℝ, Circle.exp a = Circle.exp b → Real.cos (a - b) = 1 := fun a b h => by
    have h2 : Circle.exp (a - b) = 1 := by rw [Circle.exp_sub, h, div_self']
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h2
    rw [hk]
    exact Real.cos_int_mul_two_pi k
  have h2 := Lasagna.eq_of_cos_eq_one (φ := fun t => L (t, 2 * Real.pi) - L (t, 0)) (by fun_prop)
    (fun t => hcos _ _ (by rw [← h1, ← h1, hp])) 0 1
  have h3 := Lasagna.eq_of_cos_eq_one (φ := fun θ => L (0, θ) - θ) (by fun_prop)
    (fun θ => hcos _ _ (by rw [← h1, h0])) 0 (2 * Real.pi)
  have h4 : L (1, 2 * Real.pi) = L (1, 0) + 2 * Real.pi := by linarith
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hpi.le (f := fun θ => L (1, θ))
    (by fun_prop : Continuous fun θ => L (1, θ)).continuousOn
    (show (⌈L (1, 0) / (2 * Real.pi)⌉ : ℝ) * (2 * Real.pi) ∈ Icc _ _ from
      ⟨(div_le_iff₀ hpi).1 (Int.le_ceil _), by
        rw [h4]
        have := (Int.ceil_lt_add_one (L (1, 0) / (2 * Real.pi))).le
        rw [← sub_le_iff_le_add, le_div_iff₀ hpi] at this
        linarith⟩)
  exact ⟨θ, by rw [h1, show L (1, θ) = _ from hθ, Circle.exp_int_mul_two_pi]⟩

/-- In the 3-torus, the torus of the points with first coordinate one and that of the points with
second coordinate one are transverse. -/
theorem areTransverseSurfaces_tori :
    AreTransverseSurfaces (𝓡 2) (𝓡 2) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1)))
      {p : Circle × Circle × Circle | p.1 = 1} {p | p.2.1 = 1} := by
  have hS : {p : Circle × Circle × Circle | p.1 = 1} = range fun q : Circle × Circle => (1, q) := by
    ext ⟨x, q⟩
    simp [eq_comm]
  have hT : {p : Circle × Circle × Circle | p.2.1 = 1} =
      range fun q : Circle × Circle => (q.1, 1, q.2) := by
    ext ⟨x, y, z⟩
    simp [eq_comm]
  have hb (q : Circle × Circle) : HasMFDerivAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1)))
      (fun q : Circle × Circle => (q.1, (1 : Circle), q.2)) q _ :=
    (hasMFDerivAt_fst q).prodMk ((hasMFDerivAt_const 1 q).prodMk (hasMFDerivAt_snd q))
  have hbe : Manifold.IsEmbeddedSubmanifold ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1)))
      fun q : Circle × Circle => (q.1, (1 : Circle), q.2) := by
    refine ⟨(Continuous.isClosedEmbedding (by fun_prop) fun q r h => ?_).isEmbedding,
      contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd), fun q v w h => ?_⟩
    · exact Prod.ext congr(Prod.fst $h) congr(Prod.snd (Prod.snd $h))
    · rw [(hb q).mfderiv] at h
      exact Prod.ext congr(Prod.fst $h) congr(Prod.snd (Prod.snd $h))
  have L : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    .ofFinrankEq (by simp)
  rw [hS, hT]
  refine ((areTransverseSurfaces_range_iff_of_boundaryless
    (isEmbeddedSubmanifold_prodMkRight (IA := 𝓡 1) 1) hbe).2
      fun q r _ w => ⟨((w.2.1, w.2.2), (w.1, 0)), ?_⟩).change_model L L
  rw [Manifold.sumDeriv_apply, mfderiv_prod_right, (hb r).mfderiv]
  exact Prod.ext (zero_add _) (Prod.ext (add_zero _) (add_zero _))

/-- These two tori are in minimal position, and they meet in one circle: an isotopy cannot separate
them. -/
theorem areInMinimalPosition_tori :
    AreInMinimalPosition ((𝓡 1).prod ((𝓡 1).prod (𝓡 1)))
      {p : Circle × Circle × Circle | p.1 = 1} {p | p.2.1 = 1} ∧
    ENat.card (ConnectedComponents
      ↥({p : Circle × Circle × Circle | p.1 = 1} ∩ {p | p.2.1 = 1})) = 1 := by
  have h1 : ENat.card (ConnectedComponents
      ↥({p : Circle × Circle × Circle | p.1 = 1} ∩ {p | p.2.1 = 1})) ≤ 1 := by
    have h2 : {p : Circle × Circle × Circle | p.1 = 1} ∩ {p | p.2.1 = 1} =
        range fun z : Circle => ((1, 1, z) : Circle × Circle × Circle) := by
      ext ⟨a, b, c⟩
      simp [eq_comm]
    have h3 : PreconnectedSpace ↥({p : Circle × Circle × Circle | p.1 = 1} ∩ {p | p.2.1 = 1}) := by
      rw [h2]
      exact isPreconnected_iff_preconnectedSpace.1
        (isPreconnected_range (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
    exact ENat.card_le_one
  have key : ∀ h : Circle × Circle × Circle → Circle × Circle × Circle,
      Export.IsIsotopicToIdOff ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∅ h →
      1 ≤ ENat.card (ConnectedComponents
        ↥({p : Circle × Circle × Circle | p.1 = 1} ∩ h '' {p | p.2.1 = 1})) := by
    rintro _ ⟨ψ, ⟨hψ, h0, -⟩, -, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_apply_eq_one
      (F := fun q : ℝ × ℝ => (ψ q.1 (Circle.exp q.2, 1, 1)).1)
      (continuous_fst.comp (hψ.continuous.comp (by fun_prop :
        Continuous fun q : ℝ × ℝ => (q.1, ((Circle.exp q.2, 1, 1) : Circle × Circle × Circle)))))
      (fun θ => by rw [h0]; rfl) (fun t => by rw [Circle.exp_two_pi, Circle.exp_zero])
    rw [ENat.one_le_card_iff_nonempty]
    exact ⟨ConnectedComponents.mk ⟨_, hθ, _, rfl, rfl⟩⟩
  refine ⟨⟨areTransverseSurfaces_tori, fun h hh _ => h1.trans (key h ?_)⟩, h1.antisymm ?_⟩
  · rwa [ModelWithCorners.Boundaryless.boundary_eq_empty] at hh
  · have h2 := key id ⟨fun _ => Diffeomorph.refl _ _ ∞,
      ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩,
      ⟨∅, isCompact_empty, Set.disjoint_empty _, fun _ _ _ => rfl⟩, rfl⟩
    rwa [image_id] at h2

end MinimalPositionSanity
end Published3
