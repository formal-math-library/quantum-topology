import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Union
import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Nerve
import Canon.Lemmas.StableMappingClass.PositiveBoundary.Category
import Canon.StableMappingClass.PositiveBoundary.Proofs.PositiveCuts

/-!
# Long manifolds with positive chains of cuts and the positive nerve

The long manifolds with positive chains of cuts form, in each degree, a union of components of the
long manifolds with cuts.  Cutting the straight ones gives the chains of bordisms with positive
boundary, and at each stage those in one euclidean space are the smooth families with positive
chains.  So the comparisons
of the cobordism category with these models restrict.

## Main definitions

* `StableMappingClass.PositiveBoundary.positiveLongCuts θ`
* `StableMappingClass.PositiveBoundary.positiveBoundedCuts θ`
* `StableMappingClass.PositiveBoundary.positiveChains θ`

## Main results

* `StableMappingClass.PositiveBoundary.mem_positiveLongCuts_graphCuts_iff`
-/

open CategoryTheory Opposite Simplicial Set Bundle HigherBord CobordismProgram
  CobordismProgram.Submanifolds CobordismProgram.CutsResolution CobordismProgram.LongManifold
  CobordismProgram.Bisimplicial CobordismProgram.Smoothing CobordismProgram.Stages
open scoped ContDiff

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {d l m p q : ℕ} {X : Type} [TopologicalSpace X]
  (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The points of `ℝ^(q + 1)` in `ℝ^∞ × ℝ`, height last. -/
def coordEmbed (q : ℕ) (e : EuclideanSpace ℝ (Fin (q + 1))) : (ℕ → ℝ) × ℝ :=
  (extendZero q fun i => e i.succ, e 0)

/-- The embedding of coordinates is continuous. -/
theorem continuous_coordEmbed (q : ℕ) : Continuous (coordEmbed q) := by
  refine (continuous_pi fun i => ?_).prodMk ((height q).continuous)
  by_cases h : i < q
  · simp only [extendZero, dif_pos h]
    exact PiLp.continuous_apply 2 _ _
  · simp only [extendZero, dif_neg h]
    exact continuous_const

/-- Forgetting the coordinates added by the embedding. -/
def coordProject (q : ℕ) (x : (ℕ → ℝ) × ℝ) : EuclideanSpace ℝ (Fin (q + 1)) :=
  WithLp.toLp 2 (Fin.cons x.2 fun i => x.1 i)

/-- The embedding of coordinates has a continuous left inverse. -/
theorem coordProject_coordEmbed (q : ℕ) (e : EuclideanSpace ℝ (Fin (q + 1))) :
    coordProject q (coordEmbed q e) = e :=
  PiLp.ext (Fin.cases (by simp [coordProject, coordEmbed])
    fun i => by simp [coordProject, coordEmbed, extendZero])

/-- The projection of coordinates is continuous. -/
theorem continuous_coordProject (q : ℕ) : Continuous (coordProject q) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.cases
    (by simpa using continuous_snd) fun i => by
      simpa [Function.comp_def] using (continuous_apply (i : ℕ)).comp continuous_fst))

variable {θ}

/-- The slices of the graph of a family of values are its members. -/
theorem slice_valueGraph (v : ExtSimplex l → Member (kind θ (q + 1))) (s : ExtSimplex l) :
    slice (valueGraph v) s = coordEmbed q '' carrier (v s) := by
  ext x
  rw [mem_slice_iff]
  constructor
  · rintro ⟨z, ⟨e, t, y, w, hv, rfl⟩, h₁, h₂, h₃⟩
    obtain rfl : t = s := h₃
    exact ⟨e, Option.isSome_iff_exists.2 ⟨y, hv⟩, Prod.ext h₁ h₂⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 he
    exact ⟨_, ⟨e, s, y, 0, hy, rfl⟩, rfl, rfl, rfl⟩

/-- Reaching in the members of a stage is reaching in the slices of the graph. -/
theorem reaches_slice_valueGraph_iff (v : ExtSimplex l → Member (kind θ (q + 1)))
    (s : ExtSimplex l) (a b : ℝ) :
    Reaches (slice (valueGraph v) s) Prod.snd a b ↔ Reaches (carrier (v s)) (height q) a b := by
  rw [slice_valueGraph]
  refine ⟨fun h => ?_, fun h => h.image (continuous_coordEmbed q).continuousOn fun _ _ => rfl⟩
  have h' := h.image (f := coordProject q) (h' := height q)
    (continuous_coordProject q).continuousOn fun _ _ => rfl
  simpa only [Set.image_image, coordProject_coordEmbed, Set.image_id'] using h'

variable (θ) in
/-- The long manifolds with cuts over `θ`. -/
abbrev LongCutsOver (p l : ℕ) : Type :=
  LongCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d p l

/-- A chain of cuts is positive at a parameter when each cut reaches the later ones. -/
def IsPositiveAt (A : LongCutsOver θ p l) (s : ExtSimplex l) : Prop :=
  ∀ i j, i ≤ j → Reaches (slice A.graph s) Prod.snd (A.cuts i s) (A.cuts j s)

/-- Positivity of a long manifold of a stage. -/
theorem isPositiveAt_toLongCuts_iff {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) (s : ExtSimplex l) :
    IsPositiveAt (toLongCuts θ hv) s ↔ IsPositiveCuts (v s).1 (v s).2 :=
  forall₂_congr fun _ _ => imp_congr_right fun _ =>
    reaches_slice_valueGraph_iff (fun s => (v s).2) s _ _

/-- Every long manifold with cuts in one euclidean space comes from a stage. -/
theorem exists_toLongCuts_eq (A : LongCutsOver θ p l)
    (h : IsBoundedFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d A.graph) :
    ∃ (q : ℕ) (v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1)))
      (hv : IsSmoothCuts (kind θ (q + 1)) d p v), toLongCuts θ hv = A := by
  obtain ⟨q₀, hq₀⟩ := exists_isSmoothCuts_of_isBoundedFamily h A.isSmooth_cuts
    A.monotone_cuts A.eq_or_ne fun i z hz hzi ↦ A.regular i z.1.1.2.2 z hz
      (Prod.ext (funext fun k ↦ by rw [Subsingleton.elim k 0, hzi]) rfl)
  obtain ⟨v, hv, hcuts, hgraph⟩ := hq₀ q₀ le_rfl
  exact ⟨q₀, v, hv, LongCuts.ext (funext fun i ↦ funext fun s ↦ hcuts s i) hgraph⟩

/-- A long manifold with cuts has over any two parameters the slices and cuts of one over a line
which lies in one euclidean space. -/
theorem exists_bounded_path (A : LongCutsOver θ p l) (s t : ExtSimplex l) :
    ∃ B : LongCutsOver θ p 1,
      IsBoundedFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d B.graph ∧
      (∀ u : ExtSimplex 1, u.1 1 = 0 →
        slice B.graph u = slice A.graph s ∧ ∀ i, B.cuts i u = A.cuts i s) ∧
      ∀ u : ExtSimplex 1, u.1 1 = 1 →
        slice B.graph u = slice A.graph t ∧ ∀ i, B.cuts i u = A.cuts i t := by
  let γ : ℝ → ExtSimplex l := fun c => ⟨fun j => s.1 j + c * (t.1 j - s.1 j), by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, s.2, t.2]⟩
  let P : (Fin (1 + 1) → ℝ) → Fin (l + 1) → ℝ := fun x j =>
    (∑ i, x i) * s.1 j + Real.smoothTransition (x 1) * (t.1 j - s.1 j)
  have hPs : ContDiff ℝ ∞ P := contDiff_pi.2 fun j =>
    ((ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i).mul contDiff_const).add
      ((Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)).mul contDiff_const)
  have hP : ∀ x, ∑ j, P x j = ∑ i, x i := fun x => by
    simp only [P, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, s.2, t.2,
      sub_self, mul_zero, add_zero, mul_one]
  have hPγ : ∀ u, ExtSimplex.reparam P hP u = γ (Real.smoothTransition (u.1 1)) := fun u =>
    ExtSimplex.ext (funext fun j => by
      change (∑ i, u.1 i) * s.1 j + _ = _
      rw [u.2, one_mul])
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have key : ∀ u, slice (A.reparam hPs hP).graph u =
      slice A.graph (ExtSimplex.reparam P hP u) :=
    slice_preimage_reparam P hP A.graph
  refine ⟨A.reparam hPs hP, isBoundedFamily_of_isCompact A.isFamily hPs hP
    (K := γ '' Icc 0 1) (isCompact_Icc.image hγ) fun u => ⟨Real.smoothTransition (u.1 1),
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, (hPγ u).symm⟩,
    fun u hu => ?_, fun u hu => ?_⟩
  · have e : ExtSimplex.reparam P hP u = s := by
      rw [hPγ, hu, Real.smoothTransition.zero]
      exact ExtSimplex.ext (funext fun j => by simp [γ])
    exact ⟨by rw [key, e], fun i => congrArg (A.cuts i) e⟩
  · have e : ExtSimplex.reparam P hP u = t := by
      rw [hPγ, hu, Real.smoothTransition.one]
      exact ExtSimplex.ext (funext fun j => by simp [γ])
    exact ⟨by rw [key, e], fun i => congrArg (A.cuts i) e⟩

/-- Positivity does not depend on the parameter. -/
theorem isPositiveAt_iff (A : LongCutsOver θ p l) (s t : ExtSimplex l) :
    IsPositiveAt A s ↔ IsPositiveAt A t := by
  obtain ⟨B, hB, hs, ht⟩ := exists_bounded_path A s t
  obtain ⟨hs₁, hs₂⟩ := hs (ExtSimplex.vertex 0) (by simp [ExtSimplex.vertex])
  obtain ⟨ht₁, ht₂⟩ := ht (ExtSimplex.vertex 1) (by simp [ExtSimplex.vertex])
  have : PreconnectedSpace (ExtSimplex 1) :=
    (ExtSimplex.chart 1).symm.surjective.denseRange.preconnectedSpace
      (ExtSimplex.chart 1).symm.continuous
  obtain ⟨q, v, hv, rfl⟩ := exists_toLongCuts_eq B hB
  have h := isPositiveCuts_iff hv.1 (ExtSimplex.vertex 0) (ExtSimplex.vertex 1)
  rw [← isPositiveAt_toLongCuts_iff hv, ← isPositiveAt_toLongCuts_iff hv] at h
  simpa only [IsPositiveAt, hs₁, hs₂, ht₁, ht₂] using h

/-- The slabs of a long manifold with cuts are compact. -/
theorem isCompact_slab_slice (A : LongCutsOver θ p l) (s : ExtSimplex l) (a b : ℝ) :
    IsCompact (slab (slice A.graph s) Prod.snd a b) := by
  obtain ⟨B, hB, hs, -⟩ := exists_bounded_path A s s
  obtain ⟨hs₁, -⟩ := hs (ExtSimplex.vertex 0) (by simp [ExtSimplex.vertex])
  obtain ⟨q, v, hv, rfl⟩ := exists_toLongCuts_eq B hB
  have h := (isProperFamily_of_confined hv.1.2.2.2).isCompact_slab (ExtSimplex.vertex 0) a b
  convert h.image (continuous_coordEmbed q) using 1
  rw [← hs₁, show slice (toLongCuts θ hv).graph (ExtSimplex.vertex 0) =
      coordEmbed q '' carrier (v (ExtSimplex.vertex 0)).2 from
    slice_valueGraph (fun s => (v s).2) _]
  ext x
  constructor
  · rintro ⟨⟨e, he, rfl⟩, hx⟩
    exact ⟨e, ⟨he, hx⟩, rfl⟩
  · rintro ⟨e, ⟨he, hx⟩, rfl⟩
    exact ⟨⟨e, he, rfl⟩, hx⟩

/-- Pullback moves the parameter. -/
theorem isPositiveAt_spatial_iff (A : LongCutsOver θ p l) (f : Fin (m + 1) → Fin (l + 1))
    (s : ExtSimplex m) :
    IsPositiveAt (A.spatial f) s ↔ IsPositiveAt A (ExtSimplex.map f s) := by
  simp only [IsPositiveAt, LongCuts.spatial, slice_preimage_map]

variable (θ)

/-- The long manifolds with positive chains of cuts. -/
def positiveLongCuts : LevelSub (longCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) where
  obj P :=
    { obj := fun L => {A | ∀ s, IsPositiveAt (θ := θ) (p := P.unop.len) (l := L.unop.len) A s}
      map := fun f A hA s => (isPositiveAt_spatial_iff A f.unop.toOrderHom s).2 (hA _) }
  map_le g _ _ hA s _ _ hij := hA s _ _ (g.unop.toOrderHom.monotone hij)

/-- In each degree they form a union of components. -/
theorem isComponentUnion_positiveLongCuts (P : SimplexCategoryᵒᵖ) :
    IsComponentUnion ((positiveLongCuts θ).obj P) := fun _ v A hA s =>
  (isPositiveAt_iff A s _).2 ((isPositiveAt_spatial_iff A v.unop.toOrderHom
    (ExtSimplex.vertex 0)).1 (hA _))

/-- The straight long manifolds with positive chains of cuts. -/
def positiveStraightCuts :
    LevelSub (straightCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) :=
  (positiveLongCuts θ).preimage (straightInclusion _ _ d)

/-- The chains of morphisms with positive boundary. -/
def positiveChains :
    LevelSub (nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) where
  obj P :=
    { obj := fun L => Set.ofPred fun x : ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d))
          (TangentialFibre θ) d L.unop.len) P.unop.len => ∀ {i j} (h : i ⟶ j), IsPositive (x.map h)
      map := fun f _ hx _ _ h => isPositive_pullback f.unop.toOrderHom (hx h) }
  map_le _ _ _ hx _ _ _ := hx _

variable {θ}

/-- An identity, transported, has positive boundary. -/
theorem isPositive_eqToHom {F : Type} {Y : Type} {G : Y → Type} [∀ y, AddCommGroup (G y)]
    [∀ y, Module ℝ (G y)] [TopologicalSpace (TotalSpace F G)] {n : ℕ} {A B : CobObj F G n l}
    (h : A = B) : IsPositive (eqToHom h) := by
  subst h
  exact trivial

/-- Positivity is cut into positive boundaries. -/
theorem isPositive_cutHom_iff (A : LongCutsOver θ p l) (h : A.IsStraight) {i j : Fin (p + 1)}
    (hij : i ≤ j) : IsPositive (A.cutHom h hij) ↔
      ∀ s, Reaches (slice A.graph s) Prod.snd (A.cuts i s) (A.cuts j s) := by
  by_cases he : A.cuts i = A.cuts j
  · rw [LongCuts.cutHom, dif_pos he]
    exact iff_of_true (isPositive_eqToHom _) fun s => Reaches.of_le (congrFun he s).ge
  rw [LongCuts.cutHom, dif_neg he]
  refine forall_congr' fun s => ?_
  change Reaches (slice (A.slabGraph i j) s) Prod.snd (A.cuts i s) (A.cuts j s) ↔ _
  have e : slice (A.slabGraph i j) s = slab (slice A.graph s) Prod.snd (A.cuts i s)
      (A.cuts j s) := by
    ext x
    simp only [mem_slice_iff, mem_inter_iff, LongCuts.slabGraph, mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hz, h₁, h₂⟩, hx, hu, rfl⟩
      exact ⟨⟨z, hz, hx, hu, rfl⟩, hu ▸ h₁, hu ▸ h₂⟩
    · rintro ⟨⟨z, hz, hx, hu, rfl⟩, h₁, h₂⟩
      exact ⟨z, ⟨hz, hu ▸ h₁, hu ▸ h₂⟩, hx, hu, rfl⟩
  have hc := isCompact_slab_slice A s (A.cuts i s) (A.cuts j s)
  have ee : slab (slab (slice A.graph s) Prod.snd (A.cuts i s) (A.cuts j s)) Prod.snd
      (A.cuts i s) (A.cuts j s) = slab (slice A.graph s) Prod.snd (A.cuts i s) (A.cuts j s) := by
    simp only [slab, inter_assoc, inter_self]
  rw [e, reaches_iff_slab continuous_snd (ee.symm ▸ hc), reaches_iff_slab continuous_snd hc, ee]

/-- Cutting a straight long manifold gives a positive chain exactly for a positive chain of
cuts. -/
theorem mem_positiveStraightCuts_iff {P L : SimplexCategoryᵒᵖ}
    (A : ((straightCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj P).obj L) :
    A ∈ ((positiveStraightCuts θ).obj P).obj L ↔
      A ∈ (((positiveChains θ).preimage (cutNerve _ _ d)).obj P).obj L :=
  ⟨fun h _ _ g => (isPositive_cutHom_iff A.1 A.2 (leOfHom g)).2
      fun s => h s _ _ (leOfHom g),
    fun h s _ _ hij => (isPositive_cutHom_iff A.1 A.2 hij).1 (h (homOfLE hij)) s⟩

/-- In each degree the positive chains form a union of components. -/
theorem isComponentUnion_positiveChains (P : SimplexCategoryᵒᵖ) :
    IsComponentUnion ((positiveChains θ).obj P) := by
  intro L v x hx
  have key : ∀ {L : SimplexCategoryᵒᵖ}
      (y : ((nerveLevels (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj P).obj L),
      y ∈ ((positiveChains θ).obj P).obj L ↔
        (extendLevel _ _ d P).app L y ∈ ((positiveStraightCuts θ).obj P).obj L := fun y => by
    rw [mem_positiveStraightCuts_iff]
    exact iff_of_eq (congrArg (· ∈ ((positiveChains θ).obj P).obj _) (cutChain_extendChain y).symm)
  rw [key] at hx ⊢
  rw [NatTrans.naturality_apply] at hx
  exact ((isComponentUnion_positiveLongCuts θ P).preimage _) L v _ hx

variable (θ) in
/-- The long manifolds with positive chains of cuts in one euclidean space. -/
def positiveBoundedCuts :
    LevelSub (boundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) :=
  (positiveLongCuts θ).preimage (boundedInclusion _ _ d)

/-- At each stage the long manifolds with positive chains are the smooth families with positive
chains. -/
theorem mem_positiveLongCuts_graphCuts_iff {P L : SimplexCategoryᵒᵖ}
    (v : ((smoothCuts (kind θ (q + 1)) d).obj P).obj L) :
    v ∈ ((positiveSmoothCuts (kind θ (q + 1)) d).obj P).obj L ↔
      v ∈ (((positiveBoundedCuts θ).preimage (graphCuts θ q)).obj P).obj L := by
  rw [mem_positiveSmoothCuts_iff]
  exact forall_congr' fun s => (isPositiveAt_toLongCuts_iff v.2 s).symm

end StableMappingClass.PositiveBoundary
