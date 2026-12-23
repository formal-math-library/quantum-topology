import Canon.Other.Proofs.Lemmas.Knot.SphereCurves
import Canon.Other.Proofs.Lemmas.Manifold.Radial.Collar
import Canon.Other.Proofs.TQFT.Bordism

/-!
# Round pants

The ball of radius four without the open unit balls about `(∓2, 0, 0)` as a collared domain and as
a bordism from two spheres to one, parametrised by translating and scaling the unit sphere.

## Main definitions

* `Canon.RoundPants.domain`, `Canon.RoundPants.bordism`.
-/

noncomputable section

open Set Metric Module Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open SphereCurves (sphere₂)

/-- The three boundary spheres: the two incoming ones, then the outgoing one. -/
abbrev Boundary : Type := (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2

/-- The centre of the left hole. -/
abbrev leftCentre : EuclideanSpace ℝ (Fin 3) := !₂[-2, 0, 0]

/-- The centre of the right hole. -/
abbrev rightCentre : EuclideanSpace ℝ (Fin 3) := !₂[2, 0, 0]

/-- The collars of the three spheres, inwards from the large and outwards from the small ones. -/
def collarMap (p : Boundary × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (Sum.elim (fun y ↦ RadialCollar.collarMap leftCentre (1 / 4) 1 (y, p.2))
    fun y ↦ RadialCollar.collarMap rightCentre (1 / 4) 1 (y, p.2))
    (fun y ↦ RadialCollar.collarMap 0 (-1 / 4) 4 (y, p.2)) p.1

theorem norm_sq_sub_leftCentre (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v - leftCentre‖ ^ 2 = (v 0 + 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem norm_sq_sub_rightCentre (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v - rightCentre‖ ^ 2 = (v 0 - 2) ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

theorem four_le_dist_centres : (4 : ℝ) ≤ ‖leftCentre - rightCentre‖ := by
  have h := norm_sq_sub_rightCentre leftCentre
  simp at h
  nlinarith [norm_nonneg (leftCentre - rightCentre)]

theorem norm_leftCentre : ‖leftCentre‖ = 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq] <;> simp [Fin.sum_univ_three]

theorem norm_rightCentre : ‖rightCentre‖ = 2 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_iff_eq_sq] <;> simp [Fin.sum_univ_three]

theorem exp_thirtySecond_lt : Real.exp (1 / 4 / 8 : ℝ) < 26 / 25 := by
  have h := Real.abs_exp_sub_one_sub_id_le (show |(1 / 4 / 8 : ℝ)| ≤ 1 by norm_num)
  have := abs_le.1 h
  norm_num at this ⊢
  linarith

theorem le_exp_neg_thirtySecond : (31 : ℝ) / 32 ≤ Real.exp (-1 / 4 / 8 : ℝ) := by
  have := Real.add_one_le_exp (-1 / 4 / 8 : ℝ)
  linarith

theorem norm_small_lt {c : EuclideanSpace ℝ (Fin 3)} (p : UnitSphere 2 × ℝ) :
    ‖RadialCollar.collarMap c (1 / 4) 1 p - c‖ < 26 / 25 := by
  rw [RadialCollar.norm_collarMap_sub one_pos]
  have h := RadialCollar.radius_lt (σ := 1 / 4) one_pos (by norm_num) p.2
  have := exp_thirtySecond_lt
  linarith

theorem lt_norm_large (p : UnitSphere 2 × ℝ) :
    31 / 8 < ‖RadialCollar.collarMap 0 (-1 / 4) 4 p‖ := by
  rw [← sub_zero (RadialCollar.collarMap 0 (-1 / 4) 4 p),
    RadialCollar.norm_collarMap_sub (by norm_num)]
  have h := RadialCollar.lt_radius (σ := -1 / 4) (a := 4) (by norm_num) (by norm_num) p.2
  have := le_exp_neg_thirtySecond
  linarith

theorem left_ne_right (p q : UnitSphere 2 × ℝ) :
    RadialCollar.collarMap leftCentre (1 / 4) 1 p ≠ RadialCollar.collarMap rightCentre
      (1 / 4) 1 q := fun h ↦ by
  have hp := norm_small_lt (c := leftCentre) p
  have hq := norm_small_lt (c := rightCentre) q
  rw [← h] at hq
  have := norm_sub_le_norm_sub_add_norm_sub leftCentre (RadialCollar.collarMap leftCentre
    (1 / 4) 1 p)
    rightCentre
  rw [norm_sub_rev leftCentre (RadialCollar.collarMap leftCentre (1 / 4) 1 p)] at this
  linarith [four_le_dist_centres]

theorem small_ne_large {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 2) (p q : UnitSphere 2 × ℝ) :
    RadialCollar.collarMap c (1 / 4) 1 p ≠ RadialCollar.collarMap 0 (-1 / 4) 4 q := fun h ↦ by
  have hp := norm_small_lt (c := c) p
  have hq := lt_norm_large q
  rw [h] at hp
  have := norm_le_insert' (RadialCollar.collarMap 0 (-1 / 4) 4 q) c
  linarith

theorem injective_collarMap : Injective collarMap := by
  have hl := RadialCollar.injective_collarMap (c := leftCentre) (σ := 1 / 4) one_pos (by norm_num)
  have hr := RadialCollar.injective_collarMap (c := rightCentre) (σ := 1 / 4) one_pos (by norm_num)
  have ho := RadialCollar.injective_collarMap (c := 0) (σ := -1 / 4) (a := 4) (by norm_num)
    (by norm_num)
  rintro ⟨(x | x) | x, s⟩ ⟨(y | y) | y, t⟩ h <;>
    simp only [collarMap, Sum.elim_inl, Sum.elim_inr] at h
  · simpa using hl h
  · exact absurd h (left_ne_right _ _)
  · exact absurd h (small_ne_large norm_leftCentre _ _)
  · exact absurd h.symm (left_ne_right _ _)
  · simpa using hr h
  · exact absurd h (small_ne_large norm_rightCentre _ _)
  · exact absurd h.symm (small_ne_large norm_leftCentre _ _)
  · exact absurd h.symm (small_ne_large norm_rightCentre _ _)
  · simpa using ho h

theorem isLocalDiffeomorph_collarMap :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ collarMap := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  rintro ⟨(y | y) | y, s⟩
  · exact (((isLocalDiffeomorph_inl (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inl y))).prodMap (hid s)).of_comp_right
      (f := Prod.map (Sum.inl ∘ Sum.inl) id) (h := collarMap)
      (RadialCollar.isLocalDiffeomorph_collarMap one_pos (by norm_num) (y, s))
  · exact (((isLocalDiffeomorph_inr (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inr y))).prodMap (hid s)).of_comp_right
      (f := Prod.map (Sum.inl ∘ Sum.inr) id) (h := collarMap)
      (RadialCollar.isLocalDiffeomorph_collarMap one_pos (by norm_num) (y, s))
  · exact ((isLocalDiffeomorph_inr (M' := UnitSphere 2 ⊕ UnitSphere 2) y).prodMap
      (hid s)).of_comp_right (f := Prod.map Sum.inr id) (h := collarMap)
      (RadialCollar.isLocalDiffeomorph_collarMap (by norm_num) (by norm_num) (y, s))

/-- The ball of radius four without the two open unit balls. -/
abbrev region : Set (EuclideanSpace ℝ (Fin 3)) :=
  closedBall 0 4 \ (ball leftCentre 1 ∪ ball rightCentre 1)

theorem mem_region {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ region ↔ ‖v‖ ≤ 4 ∧ 1 ≤ ‖v - leftCentre‖ ∧ 1 ≤ ‖v - rightCentre‖ := by
  simp [region, dist_eq_norm]

theorem collarMap_mem_region_iff (p : Boundary × ℝ) : collarMap p ∈ region ↔ 0 ≤ p.2 := by
  rw [mem_region]
  obtain ⟨(y | y) | y, s⟩ := p <;> simp only [collarMap, Sum.elim_inl, Sum.elim_inr]
  · have h := RadialCollar.le_radius_iff (σ := 1 / 4) (s := s) one_pos (by norm_num)
    rw [← RadialCollar.norm_collarMap_sub (c := leftCentre) one_pos (y, s)] at h
    rw [h]
    refine ⟨fun e ↦ e.2.1, fun e ↦ ?_⟩
    have hp := norm_small_lt (c := leftCentre) (y, s)
    have h1 := norm_le_insert' (RadialCollar.collarMap leftCentre (1 / 4) 1 (y, s)) leftCentre
    have h2 := norm_sub_le_norm_sub_add_norm_sub leftCentre
      (RadialCollar.collarMap leftCentre (1 / 4) 1 (y, s)) rightCentre
    rw [norm_sub_rev leftCentre (RadialCollar.collarMap leftCentre (1 / 4) 1 (y, s))] at h2
    refine ⟨?_, e, ?_⟩ <;> linarith [norm_leftCentre, four_le_dist_centres]
  · have h := RadialCollar.le_radius_iff (σ := 1 / 4) (s := s) one_pos (by norm_num)
    rw [← RadialCollar.norm_collarMap_sub (c := rightCentre) one_pos (y, s)] at h
    rw [h]
    refine ⟨fun e ↦ e.2.2, fun e ↦ ?_⟩
    have hp := norm_small_lt (c := rightCentre) (y, s)
    have h1 := norm_le_insert' (RadialCollar.collarMap rightCentre (1 / 4) 1 (y, s)) rightCentre
    have h2 := norm_sub_le_norm_sub_add_norm_sub leftCentre
      (RadialCollar.collarMap rightCentre (1 / 4) 1 (y, s)) rightCentre
    rw [norm_sub_rev leftCentre (RadialCollar.collarMap rightCentre (1 / 4) 1 (y, s))] at h2
    refine ⟨?_, ?_, e⟩ <;> linarith [norm_rightCentre, four_le_dist_centres]
  · have h := RadialCollar.radius_le_iff (σ := -1 / 4) (a := 4) (s := s) (by norm_num) (by norm_num)
    rw [← RadialCollar.norm_collarMap_sub (c := 0) (by norm_num) (y, s), sub_zero] at h
    rw [h]
    refine ⟨fun e ↦ e.1, fun e ↦ ?_⟩
    have hp := lt_norm_large (y, s)
    have h1 := norm_le_insert' (RadialCollar.collarMap 0 (-1 / 4) 4 (y, s)) leftCentre
    have h2 := norm_le_insert' (RadialCollar.collarMap 0 (-1 / 4) 4 (y, s)) rightCentre
    refine ⟨e, ?_, ?_⟩ <;> linarith [norm_leftCentre, norm_rightCentre]

theorem image_zero :
    collarMap '' {p | p.2 = 0} =
      {v | ‖v - leftCentre‖ = 1} ∪ {v | ‖v - rightCentre‖ = 1} ∪ {v | ‖v - 0‖ = 4} := by
  rw [← RadialCollar.image_zero (σ := 1 / 4) one_pos (by norm_num),
    ← RadialCollar.image_zero (σ := 1 / 4) one_pos (by norm_num),
    ← RadialCollar.image_zero (σ := -1 / 4) (by norm_num : (0 : ℝ) < 4) (by norm_num)]
  ext v
  constructor
  · rintro ⟨⟨(y | y) | y, s⟩, hs, rfl⟩
    · exact Or.inl (Or.inl ⟨(y, s), hs, rfl⟩)
    · exact Or.inl (Or.inr ⟨(y, s), hs, rfl⟩)
    · exact Or.inr ⟨(y, s), hs, rfl⟩
  · rintro ((⟨⟨y, s⟩, hs, rfl⟩ | ⟨⟨y, s⟩, hs, rfl⟩) | ⟨⟨y, s⟩, hs, rfl⟩)
    · exact ⟨(Sum.inl (Sum.inl y), s), hs, rfl⟩
    · exact ⟨(Sum.inl (Sum.inr y), s), hs, rfl⟩
    · exact ⟨(Sum.inr y, s), hs, rfl⟩

/-- The round pants, collared along the radii. -/
def domain : CollaredDomain 2 Boundary where
  carrier := region
  collarMap := collarMap
  isCompact_carrier :=
    (isCompact_closedBall 0 4).diff (isOpen_ball.union isOpen_ball)
  injective_collarMap := injective_collarMap
  isLocalDiffeomorph_collarMap := isLocalDiffeomorph_collarMap
  mem_carrier_iff := collarMap_mem_region_iff
  isOpen_diff := by
    rw [image_zero]
    have h := ((isOpen_lt continuous_norm (continuous_const (y := (4 : ℝ)))).inter
      (isOpen_lt (continuous_const (y := (1 : ℝ)))
        ((continuous_id.sub (continuous_const (y := leftCentre))).norm))).inter
      (isOpen_lt (continuous_const (y := (1 : ℝ)))
        ((continuous_id.sub (continuous_const (y := rightCentre))).norm))
    refine Eq.subst (motive := IsOpen) (Set.ext fun v ↦ ?_) h
    refine Iff.trans ?_ (and_congr_left' mem_region).symm
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, sub_zero, Pi.sub_apply, id, not_or]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨a.le, b.le, c.le⟩, ⟨b.ne', c.ne'⟩, a.ne⟩,
      fun ⟨⟨a, b, c⟩, ⟨b', c'⟩, a'⟩ ↦
        ⟨⟨lt_of_le_of_ne a a', lt_of_le_of_ne b (Ne.symm b')⟩, lt_of_le_of_ne c (Ne.symm c')⟩⟩

instance : Nonempty Boundary := ⟨Sum.inr (RadialCollar.direction 0)⟩

theorem val_collar_left (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    domain.val (domain.collar (Sum.inl (Sum.inl p.1), p.2)) =
      RadialCollar.halfCollar leftCentre (1 / 4) 1 p := rfl

theorem val_collar_right (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    domain.val (domain.collar (Sum.inl (Sum.inr p.1), p.2)) =
      RadialCollar.halfCollar rightCentre (1 / 4) 1 p := rfl

theorem val_collar_out (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    domain.val (domain.collar (Sum.inr p.1, p.2)) = RadialCollar.halfCollar 0 (-1 / 4) 4 p := rfl

/-- The collar of the incoming spheres. -/
def inCollar (p : (UnitSphere 2 ⊕ UnitSphere 2) × EuclideanHalfSpace 1) : domain.Space :=
  domain.collar (Sum.inl p.1, p.2)

/-- The collar of the outgoing sphere. -/
def outCollar (p : UnitSphere 2 × EuclideanHalfSpace 1) : domain.Space :=
  domain.collar (Sum.inr p.1, p.2)

theorem isOpenEmbedding_inCollar : Topology.IsOpenEmbedding inCollar :=
  domain.isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inl.prodMap Topology.IsOpenEmbedding.id)

theorem isOpenEmbedding_outCollar : Topology.IsOpenEmbedding outCollar :=
  domain.isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inr.prodMap Topology.IsOpenEmbedding.id)

theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ inCollar := fun p ↦
  ((isLocalDiffeomorph_inl (M' := UnitSphere 2) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    (domain.isLocalDiffeomorph_collar _)

theorem isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ outCollar := fun p ↦
  ((isLocalDiffeomorph_inr (M' := UnitSphere 2 ⊕ UnitSphere 2) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    (domain.isLocalDiffeomorph_collar _)

theorem isOrientationPreserving_smallCollar {c : EuclideanSpace ℝ (Fin 3)}
    {f : UnitSphere 2 × EuclideanHalfSpace 1 → domain.Space}
    (hf : ∀ p, domain.val (f p) = RadialCollar.halfCollar c (1 / 4) 1 p)
    (hfd : MDifferentiable (collarModel 2) (collarModel 2) f) :
    IsOrientationPreserving
      ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1)) domain.orientation
      f := fun p ↦ by
  have h := RadialCollar.preservesOrientationAt_halfCollar (c := c) (σ := 1 / 4) one_pos (by
    norm_num) p
  rw [if_pos (by norm_num), ← funext hf] at h
  exact PreservesOrientationAt.of_comp_left (g := domain.val) (o'' := standardOrientation 3)
    (domain.isOrientationPreserving_val _) h ((domain.contMDiff_val _).mdifferentiableAt (by simp))
    (hfd p)

theorem mdifferentiable_inCollar : MDifferentiable (collarModel 2) (collarModel 2) inCollar :=
  isLocalDiffeomorph_inCollar.mdifferentiable (by simp)

theorem preservesOrientationAt_inCollar_inl (y : UnitSphere 2) (s : EuclideanHalfSpace 1) :
    PreservesOrientationAt
      (((ManifoldOrientation.sphere 2).sum (ManifoldOrientation.sphere 2)).prod
        (ManifoldOrientation.halfSpace 1)) domain.orientation inCollar (Sum.inl y, s) := by
  have hj : IsOrientationPreserving
      ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1))
      (((ManifoldOrientation.sphere 2).sum (ManifoldOrientation.sphere 2)).prod
        (ManifoldOrientation.halfSpace 1)) (Prod.map Sum.inl id) :=
    ((ManifoldOrientation.sphere 2).isOrientationPreserving_inl _).prodMap
      (isOrientationPreserving_id _) mdifferentiableAt_inl mdifferentiable_id
  have hd : MDifferentiable (collarModel 2) (collarModel 2) (inCollar ∘ Prod.map Sum.inl id) :=
    mdifferentiable_inCollar.comp fun q ↦ (mdifferentiableAt_inl q.1).prodMap mdifferentiableAt_id
  exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inl id) (g := inCollar)
    (x := (y, s)) (hj (y, s))
    (isOrientationPreserving_smallCollar (c := leftCentre) val_collar_left hd (y, s))
    (mdifferentiable_inCollar _) ((mdifferentiableAt_inl y).prodMap mdifferentiableAt_id)

theorem preservesOrientationAt_inCollar_inr (y : UnitSphere 2) (s : EuclideanHalfSpace 1) :
    PreservesOrientationAt
      (((ManifoldOrientation.sphere 2).sum (ManifoldOrientation.sphere 2)).prod
        (ManifoldOrientation.halfSpace 1)) domain.orientation inCollar (Sum.inr y, s) := by
  have hj : IsOrientationPreserving
      ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1))
      (((ManifoldOrientation.sphere 2).sum (ManifoldOrientation.sphere 2)).prod
        (ManifoldOrientation.halfSpace 1)) (Prod.map Sum.inr id) :=
    ((ManifoldOrientation.sphere 2).isOrientationPreserving_inr _).prodMap
      (isOrientationPreserving_id _) mdifferentiableAt_inr mdifferentiable_id
  have hd : MDifferentiable (collarModel 2) (collarModel 2) (inCollar ∘ Prod.map Sum.inr id) :=
    mdifferentiable_inCollar.comp fun q ↦ (mdifferentiableAt_inr q.1).prodMap mdifferentiableAt_id
  exact PreservesOrientationAt.of_comp_right (f := Prod.map Sum.inr id) (g := inCollar)
    (x := (y, s)) (hj (y, s))
    (isOrientationPreserving_smallCollar (c := rightCentre) val_collar_right hd (y, s))
    (mdifferentiable_inCollar _) ((mdifferentiableAt_inr y).prodMap mdifferentiableAt_id)

theorem isOrientationPreserving_inCollar :
    IsOrientationPreserving (sphere₂.disjointUnion sphere₂).collarOrientation domain.orientation
      inCollar
  | (Sum.inl y, s) => preservesOrientationAt_inCollar_inl y s
  | (Sum.inr y, s) => preservesOrientationAt_inCollar_inr y s

theorem isOrientationReversing_outCollar :
    IsOrientationReversing sphere₂.collarOrientation domain.orientation outCollar := fun p ↦ by
  have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := -1 / 4) (a := 4)
    (by norm_num) (by norm_num) p
  rw [if_neg (by norm_num), ← funext val_collar_out] at h
  exact PreservesOrientationAt.of_comp_left (g := domain.val) (o'' := -standardOrientation 3)
    (isOrientationPreserving_neg_neg_iff.2 domain.isOrientationPreserving_val _) h
    ((domain.contMDiff_val _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp))

/-- The round pants from two spheres to one. -/
@[reducible]
def bordism : Bordism (sphere₂.disjointUnion sphere₂) sphere₂ where
  carrier := domain.Space
  orientation := domain.orientation
  inCollar := inCollar
  outCollar := outCollar
  isOpenEmbedding_inCollar := isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar := isOrientationPreserving_inCollar
  isOrientationReversing_outCollar := isOrientationReversing_outCollar
  disjoint_collars := disjoint_left.2 fun z ⟨_, hp⟩ ⟨_, hq⟩ ↦ by
    cases congrArg Prod.fst (domain.isOpenEmbedding_collar.injective (hp.trans hq.symm))
  boundary_eq := by
    rw [domain.boundary_eq]
    ext z
    constructor
    · rintro ⟨⟨y | y, s⟩, hs, rfl⟩
      · exact Or.inl ⟨(y, s), hs, rfl⟩
      · exact Or.inr ⟨(y, s), hs, rfl⟩
    · rintro (⟨⟨y, s⟩, hs, rfl⟩ | ⟨⟨y, s⟩, hs, rfl⟩)
      · exact ⟨(Sum.inl y, s), hs, rfl⟩
      · exact ⟨(Sum.inr y, s), hs, rfl⟩

end Canon.RoundPants
