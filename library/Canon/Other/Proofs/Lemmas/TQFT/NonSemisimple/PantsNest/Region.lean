import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsArcs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsDomain
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The region of two nested round pants

The ball of radius five without the open balls of radius `1/8` about `(-5/2, 0, 0)`, the origin
and `(5/2, 0, 0)` as a collared domain and as a bordism from three spheres to one.

## Main definitions

* `Canon.RoundPants.nestDomain`, `Canon.RoundPants.nestBordism`.
-/

noncomputable section

open Set Metric Function Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open SphereCurves (sphere₂)

/-- The four boundary spheres: the three incoming ones from the left, then the outgoing one. -/
abbrev NestBoundary : Type := ((UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) ⊕ UnitSphere 2

/-- The abscissas of the three small holes. -/
def nestCentres : Fin 3 → ℝ := ![-5 / 2, 0, 5 / 2]

/-- The centre of a small hole. -/
abbrev nestCentre (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := planePoint (nestCentres i) 0

theorem norm_planePoint_zero (x : ℝ) : ‖planePoint x 0‖ = |x| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_sq_planePoint, sq_abs]
  ring

theorem planePoint_zero_sub (x y : ℝ) : planePoint x 0 - planePoint y 0 = planePoint (x - y) 0 := by
  ext j
  fin_cases j <;> simp [planePoint]

theorem norm_nestCentre_le (i : Fin 3) : ‖nestCentre i‖ ≤ 5 / 2 := by
  rw [norm_planePoint_zero]
  fin_cases i <;> norm_num [nestCentres]

theorem le_norm_nestCentre_sub {i j : Fin 3} (h : i ≠ j) :
    5 / 2 ≤ ‖nestCentre i - nestCentre j‖ := by
  rw [planePoint_zero_sub, norm_planePoint_zero]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | norm_num [nestCentres]

/-- An incoming point as the number of its sphere and the point of the unit sphere. -/
def nestHole : (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2 → Fin 3 × UnitSphere 2
  | Sum.inl (Sum.inl y) => (0, y)
  | Sum.inl (Sum.inr y) => (1, y)
  | Sum.inr y => (2, y)

theorem injective_nestHole : Injective nestHole := by
  rintro ((x | x) | x) ((y | y) | y) h <;> simp_all [nestHole]

theorem exists_nestHole_eq (p : Fin 3 × UnitSphere 2) : ∃ q, nestHole q = p := by
  obtain ⟨i, y⟩ := p
  fin_cases i
  exacts [⟨Sum.inl (Sum.inl y), rfl⟩, ⟨Sum.inl (Sum.inr y), rfl⟩, ⟨Sum.inr y, rfl⟩]

/-- The collars of the four spheres, inwards from the large and outwards from the small ones. -/
def nestCollarMap (p : NestBoundary × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Sum.elim
    (fun q ↦ RadialCollar.collarMap (nestCentre (nestHole q).1) (1 / 4) (1 / 8)
      ((nestHole q).2, p.2))
    (fun y ↦ RadialCollar.collarMap 0 (-1 / 4) 5 (y, p.2)) p.1

private theorem norm_nestSmall_lt {c : EuclideanSpace ℝ (Fin 3)} (p : UnitSphere 2 × ℝ) :
    ‖RadialCollar.collarMap c (1 / 4) (1 / 8) p - c‖ < 13 / 100 := by
  rw [RadialCollar.norm_collarMap_sub (by norm_num)]
  have h := RadialCollar.radius_lt (σ := 1 / 4) (a := 1 / 8) (by norm_num) (by norm_num) p.2
  have := exp_thirtySecond_lt
  linarith

private theorem lt_norm_nestLarge (p : UnitSphere 2 × ℝ) :
    24 / 5 < ‖RadialCollar.collarMap 0 (-1 / 4) 5 p‖ := by
  rw [← sub_zero (RadialCollar.collarMap 0 (-1 / 4) 5 p),
    RadialCollar.norm_collarMap_sub (by norm_num)]
  have h := RadialCollar.lt_radius (σ := -1 / 4) (a := 5) (by norm_num) (by norm_num) p.2
  have := le_exp_neg_thirtySecond
  linarith

private theorem small_ne_small {i j : Fin 3} (h : i ≠ j) (p q : UnitSphere 2 × ℝ) :
    RadialCollar.collarMap (nestCentre i) (1 / 4) (1 / 8) p ≠
      RadialCollar.collarMap (nestCentre j) (1 / 4) (1 / 8) q := fun e ↦ by
  have hp := norm_nestSmall_lt (c := nestCentre i) p
  have hq := norm_nestSmall_lt (c := nestCentre j) q
  rw [← e] at hq
  have := norm_sub_le_norm_sub_add_norm_sub (nestCentre i)
    (RadialCollar.collarMap (nestCentre i) (1 / 4) (1 / 8) p) (nestCentre j)
  rw [norm_sub_rev (nestCentre i) (RadialCollar.collarMap _ _ _ p)] at this
  linarith [le_norm_nestCentre_sub h]

private theorem small_ne_large' (i : Fin 3) (p q : UnitSphere 2 × ℝ) :
    RadialCollar.collarMap (nestCentre i) (1 / 4) (1 / 8) p ≠
      RadialCollar.collarMap 0 (-1 / 4) 5 q := fun e ↦ by
  have hp := norm_nestSmall_lt (c := nestCentre i) p
  have hq := lt_norm_nestLarge q
  rw [e] at hp
  have := norm_le_insert' (RadialCollar.collarMap 0 (-1 / 4) 5 q) (nestCentre i)
  linarith [norm_nestCentre_le i]

theorem injective_nestCollarMap : Injective nestCollarMap := by
  have hi := fun i ↦ RadialCollar.injective_collarMap (c := nestCentre i) (σ := 1 / 4) (a := 1 / 8)
    (by norm_num) (by norm_num)
  have ho := RadialCollar.injective_collarMap (c := 0) (σ := -1 / 4) (a := 5) (by norm_num)
    (by norm_num)
  rintro ⟨x | x, s⟩ ⟨y | y, t⟩ h <;> simp only [nestCollarMap, Sum.elim_inl, Sum.elim_inr] at h
  · by_cases hxy : (nestHole x).1 = (nestHole y).1
    · rw [hxy] at h
      obtain ⟨h2, rfl⟩ := Prod.ext_iff.1 (hi _ h)
      exact congrArg (fun q ↦ (Sum.inl q, s)) (injective_nestHole (Prod.ext hxy h2))
    · exact absurd h (small_ne_small hxy _ _)
  · exact absurd h (small_ne_large' _ _ _)
  · exact absurd h.symm (small_ne_large' _ _ _)
  · simpa using ho h

theorem isLocalDiffeomorph_nestCollarMap :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ nestCollarMap := by
  have hid : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (id : ℝ → ℝ) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph
  have h1 := fun i (y : UnitSphere 2) (s : ℝ) ↦ RadialCollar.isLocalDiffeomorph_collarMap
    (c := nestCentre i) (σ := 1 / 4) (a := 1 / 8) (by norm_num) (by norm_num) (y, s)
  rintro ⟨((y | y) | y) | y, s⟩
  · exact ((((isLocalDiffeomorph_inl (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inl y))).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inl (Sum.inl y)))).prodMap
      (hid s)).of_comp_right (f := Prod.map (Sum.inl ∘ Sum.inl ∘ Sum.inl) id) (h := nestCollarMap)
      (h1 0 y s)
  · exact ((((isLocalDiffeomorph_inr (M' := UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inr y))).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inl (Sum.inr y)))).prodMap
      (hid s)).of_comp_right (f := Prod.map (Sum.inl ∘ Sum.inl ∘ Sum.inr) id) (h := nestCollarMap)
      (h1 1 y s)
  · exact (((isLocalDiffeomorph_inr (M' := UnitSphere 2 ⊕ UnitSphere 2) y).comp _ _
      (isLocalDiffeomorph_inl (M' := UnitSphere 2) (Sum.inr y))).prodMap
      (hid s)).of_comp_right (f := Prod.map (Sum.inl ∘ Sum.inr) id) (h := nestCollarMap) (h1 2 y s)
  · exact ((isLocalDiffeomorph_inr (M' := (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) y).prodMap
      (hid s)).of_comp_right (f := Prod.map Sum.inr id) (h := nestCollarMap)
      (RadialCollar.isLocalDiffeomorph_collarMap (by norm_num) (by norm_num) (y, s))

/-- The ball of radius five without the three open balls of radius `1/8`. -/
abbrev nestRegion : Set (EuclideanSpace ℝ (Fin 3)) :=
  closedBall 0 5 \ ⋃ i, ball (nestCentre i) (1 / 8)

theorem mem_nestRegion {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ nestRegion ↔ ‖v‖ ≤ 5 ∧ ∀ i, 1 / 8 ≤ ‖v - nestCentre i‖ := by
  simp [nestRegion, dist_eq_norm]

theorem nestCollarMap_mem_iff (p : NestBoundary × ℝ) :
    nestCollarMap p ∈ nestRegion ↔ 0 ≤ p.2 := by
  rw [mem_nestRegion]
  obtain ⟨q | y, s⟩ := p <;> simp only [nestCollarMap, Sum.elim_inl, Sum.elim_inr]
  · set c := nestCentre (nestHole q).1
    set w := RadialCollar.collarMap c (1 / 4) (1 / 8) ((nestHole q).2, s)
    have h := RadialCollar.le_radius_iff (σ := 1 / 4) (a := 1 / 8) (s := s) (by norm_num)
      (by norm_num)
    rw [← RadialCollar.norm_collarMap_sub (c := c) (by norm_num) ((nestHole q).2, s)] at h
    refine ⟨fun e ↦ h.1 (e.2 _), fun e ↦ ⟨?_, fun i ↦ ?_⟩⟩
    · have := norm_nestSmall_lt (c := c) ((nestHole q).2, s)
      linarith [norm_le_insert' w c, norm_nestCentre_le (nestHole q).1]
    · by_cases hi : (nestHole q).1 = i
      · exact hi ▸ h.2 e
      · have := norm_nestSmall_lt (c := c) ((nestHole q).2, s)
        have h2 := norm_sub_le_norm_sub_add_norm_sub c w (nestCentre i)
        rw [norm_sub_rev c w] at h2
        linarith [le_norm_nestCentre_sub hi]
  · have h := RadialCollar.radius_le_iff (σ := -1 / 4) (a := 5) (s := s) (by norm_num) (by norm_num)
    rw [← RadialCollar.norm_collarMap_sub (c := 0) (by norm_num) (y, s), sub_zero] at h
    refine ⟨fun e ↦ h.1 e.1, fun e ↦ ⟨h.2 e, fun i ↦ ?_⟩⟩
    have := lt_norm_nestLarge (y, s)
    linarith [norm_le_insert' (RadialCollar.collarMap 0 (-1 / 4) 5 (y, s)) (nestCentre i),
      norm_nestCentre_le i]

theorem nest_image_zero :
    nestCollarMap '' {p | p.2 = 0} = (⋃ i, {v | ‖v - nestCentre i‖ = 1 / 8}) ∪ {v | ‖v‖ = 5} := by
  have hi := fun i ↦ RadialCollar.image_zero (c := nestCentre i) (σ := 1 / 4) (a := 1 / 8)
    (by norm_num) (by norm_num)
  have ho := RadialCollar.image_zero (c := 0) (σ := -1 / 4) (a := 5) (by norm_num) (by norm_num)
  simp only [sub_zero] at ho
  simp only [← hi, ← ho]
  ext v
  constructor
  · rintro ⟨⟨q | y, s⟩, hs, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨(nestHole q).1, ((nestHole q).2, s), hs, rfl⟩)
    · exact Or.inr ⟨(y, s), hs, rfl⟩
  · rintro (h | ⟨⟨y, s⟩, hs, rfl⟩)
    · obtain ⟨i, ⟨y, s⟩, hs, rfl⟩ := mem_iUnion.1 h
      obtain ⟨q, hq⟩ := exists_nestHole_eq (i, y)
      exact ⟨(Sum.inl q, s), hs, by simp [nestCollarMap, hq]⟩
    · exact ⟨(Sum.inr y, s), hs, rfl⟩

/-- The nest, collared along the radii. -/
def nestDomain : CollaredDomain 2 NestBoundary where
  carrier := nestRegion
  collarMap := nestCollarMap
  isCompact_carrier := (isCompact_closedBall 0 5).diff (isOpen_iUnion fun _ ↦ isOpen_ball)
  injective_collarMap := injective_nestCollarMap
  isLocalDiffeomorph_collarMap := isLocalDiffeomorph_nestCollarMap
  mem_carrier_iff := nestCollarMap_mem_iff
  isOpen_diff := by
    rw [nest_image_zero]
    have h := (isOpen_lt (continuous_norm (E := EuclideanSpace ℝ (Fin 3)))
      (continuous_const (y := (5 : ℝ)))).inter (isOpen_iInter_of_finite fun i ↦
        isOpen_lt (continuous_const (y := (1 / 8 : ℝ)))
          ((continuous_id.sub (continuous_const (y := nestCentre i))).norm))
    refine Eq.subst (motive := IsOpen) (Set.ext fun v ↦ ?_) h
    refine Iff.trans ?_ (and_congr_left' mem_nestRegion).symm
    simp only [mem_union, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq, Pi.sub_apply, id,
      not_or, not_exists]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a.le, fun i ↦ (b i).le⟩, fun i ↦ (b i).ne', a.ne⟩,
      fun ⟨⟨a, b⟩, b', a'⟩ ↦ ⟨lt_of_le_of_ne a a', fun i ↦ lt_of_le_of_ne (b i) (Ne.symm (b' i))⟩⟩

instance : Nonempty NestBoundary := ⟨Sum.inr (RadialCollar.direction 0)⟩

/-- The collar of the incoming spheres of the nest. -/
def nestInCollar
    (p : ((UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) × EuclideanHalfSpace 1) :
    nestDomain.Space :=
  nestDomain.collar (Sum.inl p.1, p.2)

/-- The collar of the outgoing sphere of the nest. -/
def nestOutCollar (p : UnitSphere 2 × EuclideanHalfSpace 1) : nestDomain.Space :=
  nestDomain.collar (Sum.inr p.1, p.2)

theorem val_nestInCollar
    (p : ((UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) × EuclideanHalfSpace 1) :
    nestDomain.val (nestInCollar p) =
      RadialCollar.halfCollar (nestCentre (nestHole p.1).1) (1 / 4) (1 / 8)
        ((nestHole p.1).2, p.2) := rfl

theorem val_nestOutCollar (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    nestDomain.val (nestOutCollar p) = RadialCollar.halfCollar 0 (-1 / 4) 5 p := rfl

theorem isOpenEmbedding_nestInCollar : Topology.IsOpenEmbedding nestInCollar :=
  nestDomain.isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inl.prodMap Topology.IsOpenEmbedding.id)

theorem isOpenEmbedding_nestOutCollar : Topology.IsOpenEmbedding nestOutCollar :=
  nestDomain.isOpenEmbedding_collar.comp
    (Topology.IsOpenEmbedding.inr.prodMap Topology.IsOpenEmbedding.id)

theorem isLocalDiffeomorph_nestInCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ nestInCollar := fun p ↦
  ((isLocalDiffeomorph_inl (M' := UnitSphere 2) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    (nestDomain.isLocalDiffeomorph_collar _)

theorem isLocalDiffeomorph_nestOutCollar :
    IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ nestOutCollar := fun p ↦
  ((isLocalDiffeomorph_inr (M' := (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) p.1).prodMap
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.2)).comp _ _
    (nestDomain.isLocalDiffeomorph_collar _)

theorem isOrientationPreserving_nestInCollar :
    IsOrientationPreserving
      ((sphere₂.disjointUnion sphere₂).disjointUnion sphere₂).collarOrientation
      nestDomain.orientation nestInCollar := by
  rintro ⟨q, s⟩
  have hb : ∀ j : UnitSphere 2 → (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2, ∀ y,
      (∀ y', (nestHole (j y')).2 = y' ∧ (nestHole (j y')).1 = (nestHole (j y)).1) →
      MDifferentiable (𝓡 2) (𝓡 2) j →
      IsOrientationPreserving (ManifoldOrientation.sphere 2)
        (((ManifoldOrientation.sphere 2).sum (ManifoldOrientation.sphere 2)).sum
          (ManifoldOrientation.sphere 2)) j →
      PreservesOrientationAt
        ((((ManifoldOrientation.sphere 2).sum (ManifoldOrientation.sphere 2)).sum
          (ManifoldOrientation.sphere 2)).prod (ManifoldOrientation.halfSpace 1))
        nestDomain.orientation nestInCollar (j y, s) := by
    intro j y hy hjd hj
    have hfd : MDifferentiable (collarModel 2) (collarModel 2) (nestInCollar ∘ Prod.map j id) :=
      (isLocalDiffeomorph_nestInCollar.mdifferentiable (by simp)).comp fun p ↦
        (hjd p.1).prodMap mdifferentiableAt_id
    refine PreservesOrientationAt.of_comp_right (f := Prod.map j id) (g := nestInCollar)
      (x := (y, s)) (hj.prodMap (isOrientationPreserving_id _) hjd mdifferentiable_id (y, s))
      ?_ ((isLocalDiffeomorph_nestInCollar _).mdifferentiableAt (by simp))
      ((hjd y).prodMap mdifferentiableAt_id)
    have he : (fun p ↦ nestDomain.val (nestInCollar (j p.1, p.2))) =
        RadialCollar.halfCollar (nestCentre (nestHole (j y)).1) (1 / 4) (1 / 8) := funext fun p ↦ by
      rw [val_nestInCollar, (hy p.1).1, (hy p.1).2]
    have h := RadialCollar.preservesOrientationAt_halfCollar
      (c := nestCentre (nestHole (j y)).1) (σ := 1 / 4) (a := 1 / 8) (by norm_num) (by norm_num)
      (y, s)
    rw [if_pos (by norm_num), ← he] at h
    exact PreservesOrientationAt.of_comp_left (g := nestDomain.val) (o'' := standardOrientation 3)
      (nestDomain.isOrientationPreserving_val _) h
      ((nestDomain.contMDiff_val _).mdifferentiableAt (by simp)) (hfd _)
  set o := ManifoldOrientation.sphere 2
  obtain (y | y) | y := q
  · exact hb (Sum.inl ∘ Sum.inl) y (fun _ ↦ ⟨rfl, rfl⟩)
      (fun z ↦ (mdifferentiableAt_inl _).comp z (mdifferentiableAt_inl z))
      ((o.sum o).isOrientationPreserving_inl o |>.comp (o.isOrientationPreserving_inl o)
        (fun z ↦ mdifferentiableAt_inl z) fun z ↦ mdifferentiableAt_inl z)
  · exact hb (Sum.inl ∘ Sum.inr) y (fun _ ↦ ⟨rfl, rfl⟩)
      (fun z ↦ (mdifferentiableAt_inl _).comp z (mdifferentiableAt_inr z))
      ((o.sum o).isOrientationPreserving_inl o |>.comp (o.isOrientationPreserving_inr o)
        (fun z ↦ mdifferentiableAt_inl z) fun z ↦ mdifferentiableAt_inr z)
  · exact hb Sum.inr y (fun _ ↦ ⟨rfl, rfl⟩) (fun z ↦ mdifferentiableAt_inr z)
      ((o.sum o).isOrientationPreserving_inr o)

theorem isOrientationReversing_nestOutCollar :
    IsOrientationReversing sphere₂.collarOrientation nestDomain.orientation nestOutCollar :=
    fun p ↦ by
  have h := RadialCollar.preservesOrientationAt_halfCollar (c := 0) (σ := -1 / 4) (a := 5)
    (by norm_num) (by norm_num) p
  rw [if_neg (by norm_num), ← funext val_nestOutCollar] at h
  exact PreservesOrientationAt.of_comp_left (g := nestDomain.val) (o'' := -standardOrientation 3)
    (isOrientationPreserving_neg_neg_iff.2 nestDomain.isOrientationPreserving_val _) h
    ((nestDomain.contMDiff_val _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_nestOutCollar p).mdifferentiableAt (by simp))

/-- The nest from three spheres to one. -/
@[reducible]
def nestBordism : Bordism ((sphere₂.disjointUnion sphere₂).disjointUnion sphere₂) sphere₂ where
  carrier := nestDomain.Space
  orientation := nestDomain.orientation
  inCollar := nestInCollar
  outCollar := nestOutCollar
  isOpenEmbedding_inCollar := isOpenEmbedding_nestInCollar
  isOpenEmbedding_outCollar := isOpenEmbedding_nestOutCollar
  isLocalDiffeomorph_inCollar := isLocalDiffeomorph_nestInCollar
  isLocalDiffeomorph_outCollar := isLocalDiffeomorph_nestOutCollar
  isOrientationPreserving_inCollar := isOrientationPreserving_nestInCollar
  isOrientationReversing_outCollar := isOrientationReversing_nestOutCollar
  disjoint_collars := disjoint_left.2 fun z ⟨_, hp⟩ ⟨_, hq⟩ ↦ by
    cases congrArg Prod.fst (nestDomain.isOpenEmbedding_collar.injective (hp.trans hq.symm))
  boundary_eq := by
    rw [nestDomain.boundary_eq]
    ext z
    constructor
    · rintro ⟨⟨y | y, s⟩, hs, rfl⟩
      · exact Or.inl ⟨(y, s), hs, rfl⟩
      · exact Or.inr ⟨(y, s), hs, rfl⟩
    · rintro (⟨⟨y, s⟩, hs, rfl⟩ | ⟨⟨y, s⟩, hs, rfl⟩)
      · exact ⟨(Sum.inl y, s), hs, rfl⟩
      · exact ⟨(Sum.inr y, s), hs, rfl⟩

/-- In space an incoming face lies on the sphere of radius `1/8` about its centre. -/
theorem val_nestBordism_inFace (q : (UnitSphere 2 ⊕ UnitSphere 2) ⊕ UnitSphere 2) :
    nestDomain.val (nestBordism.inFace q) =
      nestCentre (nestHole q).1 + (1 / 8 : ℝ) • ((nestHole q).2 : EuclideanSpace ℝ (Fin 3)) := by
  show nestCollarMap (Sum.inl q, halfLineCoord (0 : EuclideanHalfSpace 1)) = _
  simp [nestCollarMap, RadialCollar.collarMap, RadialCollar.radius_zero]

/-- In space the outgoing face is the sphere of radius five. -/
theorem val_nestBordism_outFace (y : UnitSphere 2) :
    nestDomain.val (nestBordism.outFace y) = (5 : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) := by
  show nestCollarMap (Sum.inr y, halfLineCoord (0 : EuclideanHalfSpace 1)) = _
  simp [nestCollarMap, RadialCollar.collarMap, RadialCollar.radius_zero]

end Canon.RoundPants

end
