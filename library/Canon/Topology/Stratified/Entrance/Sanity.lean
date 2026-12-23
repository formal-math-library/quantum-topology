/-
Tests for categories of basics and entrance ∞-categories.
-/
import Canon.Topology.Stratified.Entrance
import Canon.Topology.Stratified.Conical.Basics.Sanity
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.Topology.Conical.NerveEdge
import Canon.Lemmas.Topology.Conical.ChartFamily
import Canon.Lemmas.Topology.Conical.CategoryOfBasics
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Tests for categories of basics and entrance ∞-categories

* The ∞-category of basics: two embeddings are homotopic in it exactly when they are isotopic, as
  the identity of the line and its translation by one are; the identity and the reflection are not.
* Categories of basics: all basics, and the smooth ones, over which the fibre is a point at a
  basic with one stratum and empty at the others; a source of a morphism into the image is in the
  image, so the inclusion of the singular basics is none; over an ∞-category of basics the source
  is an ∞-category.
* Entrance ∞-categories: the objects are the basics with a morphism to `Z`, such as the ball chart
  of the plane; two points over themselves are no object. The pieces lie in `Entr(Z)`, cover its
  objects and meet only at isomorphic basics; the ball chart lies at the plane and not at the
  point, and a leg of the stratified line lies at the line and not at the stratified line, though
  it has a morphism to it. Higher simplices are decided by the vertices, and the leg and the
  non-surjective ball are morphisms of `Entr(Z)`.
-/

namespace EntranceSanity

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology
open OpenPartialHomeomorph Topology.ConicalLevel
open scoped NNReal

/-! ### Embeddings -/

/-- The plane. -/
def plane : BscInfty :=
  ⟨Conical.euclidean 2,
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean 2; ⟨φ, hφ, h⟩⟩

/-- The leg over `true` of the stratified line. -/
abbrev leg : BasicChart ConicallySmoothStructure
    (Conical.coneFiniteSet Bool).toStratifiedSpace :=
  BasicChart.mapStr (fun _ => toStructure 2) (Conical.legChart true 0 1)

theorem leg_mem : leg ∈ (Conical.coneFiniteSet Bool).charts :=
  Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 2)
    ((Conical.exists_coneFiniteSet Bool).choose_spec (Or.inr ⟨true, 0, 1, one_pos, rfl⟩))

/-- The leg as a morphism of basics from the line to the stratified line. -/
def legHom : line ⟶ stratifiedLine :=
  haveI : IsEmpty leg.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  ⟨fun z => leg.map (z.2, OpenCone.apex), isOpenEmbeddingFamily_chart (φ := leg) leg_mem _⟩

/-- The ball chart of the plane, of radius one around the origin. -/
abbrev ball : BasicChart ConicallySmoothStructure (Conical.euclidean 2).toStratifiedSpace :=
  BasicChart.mapStr (fun _ => toStructure 1) (Conical.ballChart 2 0 1)

/-- The ball chart as a morphism from the plane to the plane. -/
def ballHom : plane ⟶ plane :=
  haveI : IsEmpty ball.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  ⟨fun z => ball.map (z.2, OpenCone.apex),
    isOpenEmbeddingFamily_chart (φ := ball) (Y := Conical.euclidean 2)
      (Set.mem_image_of_mem (BasicChart.mapStr fun _ => toStructure 1)
      ((Conical.exists_euclidean 2).choose_spec ⟨0, 1, one_pos, rfl⟩)) _⟩

/-! ### The ∞-category of basics -/

/-- The edge of `Bsc` that an embedding is. -/
abbrev bscEdge {X Y : BscInfty} (f : X ⟶ Y) : bscNerve _⦋1⦌ :=
  (CoherentNerve.ofNerve BscInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- Two embeddings `f` and `g` are homotopic morphisms of `Bsc`: a 2-simplex has `f` and `g` as two
faces and an identity as the third. -/
def IsHomotopic {X Y : BscInfty} (f g : X ⟶ Y) : Prop :=
  ∃ S : bscNerve _⦋2⦌, bscNerve.δ 0 S = bscEdge (𝟙 Y) ∧ bscNerve.δ 1 S = bscEdge f ∧
    bscNerve.δ 2 S = bscEdge g

/-- `Bsc` has the spaces of embeddings as mapping spaces, not only their sets of points: two
embeddings `f` and `g` are homotopic in it exactly when they are isotopic, through a smooth family
of embeddings that begins with `f` and ends with `g`. -/
theorem isHomotopic_iff {X Y : BscInfty} (f g : X ⟶ Y) :
    IsHomotopic f g ↔ ∃ F : (Fin 1 → ℝ) × X.toSnglr.space.carrier → Y.toSnglr.space.carrier,
      IsOpenEmbeddingFamily (Fin 1 → ℝ) F ∧ ∀ x, F (fun _ => 0, x) = f.1 (0, x) ∧
        F (fun _ => 1, x) = g.1 (0, x) := by
  have h0 (s : Fin 0 → ℝ) : simplexMap (p := 1) (q := 0) (fun _ => 0) s = fun _ => 0 := by
    funext i
    simp [simplexMap, (Fin.succ_ne_zero _).symm]
  have h1 (s : Fin 0 → ℝ) : simplexMap (p := 1) (q := 0) (fun _ => 1) s = fun _ => 1 := by
    funext i
    simp [simplexMap, barycentric, Subsingleton.elim _ (0 : Fin 1)]
  have hp (h : X ⟶ Y) (s : Fin 0 → ℝ) (x) : h.1 (s, x) = h.1 (0, x) :=
    congrArg (fun s => h.1 (s, x)) (Subsingleton.elim s 0)
  refine (CoherentNerve.exists_two_simplex_iff f g).trans ⟨?_, ?_⟩
  · rintro ⟨F, hf, hg⟩
    refine ⟨F.1, F.2, fun x => ⟨?_, ?_⟩⟩
    · exact (congrArg (fun s => F.1 (s, x)) (h0 0)).symm.trans
        ((congrFun (congrArg Subtype.val hf) (0, x)).trans (hp f _ x))
    · exact (congrArg (fun s => F.1 (s, x)) (h1 0)).symm.trans
        ((congrFun (congrArg Subtype.val hg) (0, x)).trans (hp g _ x))
  · rintro ⟨F, hF, h⟩
    refine ⟨⟨F, hF⟩, Subtype.ext (funext fun z => ?_), Subtype.ext (funext fun z => ?_)⟩
    · exact (congrArg (fun s => F (s, z.2)) (h0 z.1)).trans ((h z.2).1.trans (hp f _ z.2).symm)
    · exact (congrArg (fun s => F (s, z.2)) (h1 z.1)).trans ((h z.2).2.trans (hp g _ z.2).symm)

/-- The translation of the line by one, which is not the identity, is homotopic to it in `Bsc`,
through the translations. -/
theorem isHomotopic_translation :
    ∃ f : line ⟶ line, (∀ x : EuclideanSpace ℝ (Fin 1),
      f.1 (0, x) = x + EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∧ IsHomotopic (𝟙 line) f := by
  let F : (SimplicialCategory.sHom line line) _⦋1⦌ :=
    ⟨ConicalBasicsTest.translations, ConicalBasicsTest.isOpenEmbeddingFamily_translations⟩
  refine ⟨(SimplicialCategory.homEquiv' line line).symm
    ((SimplicialCategory.sHom line line).δ 0 F), fun x => ?_,
      (isHomotopic_iff _ _).2 ⟨F.1, F.2, fun x => ⟨?_, ?_⟩⟩⟩
  · show ConicalBasicsTest.translations (simplexMap (p := 1) (q := 0) (fun _ => 1) 0, x) = _
    simp [ConicalBasicsTest.translations, simplexMap, barycentric, Subsingleton.elim _ (0 : Fin 1)]
  · show ConicalBasicsTest.translations (fun _ => 0, x) = x
    simp only [ConicalBasicsTest.translations, Finset.sum_const_zero, zero_smul]
    exact add_zero (M := EuclideanSpace ℝ (Fin 1)) x
  · show ConicalBasicsTest.translations (fun _ => 1, x) =
      ConicalBasicsTest.translations (simplexMap (p := 1) (q := 0) (fun _ => 1) 0, x)
    refine congrArg (fun s => ConicalBasicsTest.translations (s, x)) (funext fun i => ?_)
    simp [simplexMap, barycentric, Subsingleton.elim _ (0 : Fin 1)]

/-- The reflection of the line is an embedding that is not homotopic to the identity in `Bsc`. -/
theorem not_isHomotopic_reflection :
    ∃ f : line ⟶ line, (∀ x : EuclideanSpace ℝ (Fin 1), f.1 (0, x) = -x) ∧
      ¬ IsHomotopic (𝟙 line) f := by
  have hr : IsOpenEmbeddingFamily (X := Conical.euclidean 1) (Y := Conical.euclidean 1)
      (Fin (SimplexCategory.mk 0).len → ℝ)
      (fun z : (Fin (SimplexCategory.mk 0).len → ℝ) × EuclideanSpace ℝ (Fin 1) => -z.2) := by
    let e : (Fin (SimplexCategory.mk 0).len → ℝ) × EuclideanSpace ℝ (Fin 1) ≃ₜ
        (Fin (SimplexCategory.mk 0).len → ℝ) × EuclideanSpace ℝ (Fin 1) :=
      (Homeomorph.refl _).prodCongr (Homeomorph.neg _)
    refine Supplements.isOpenEmbeddingFamily_iff.2
      ⟨e.isOpenEmbedding, fun _ _ _ => Iff.rfl,
        Conical.isConicallySmoothFamilyOn_euclidean isOpen_univ contDiff_snd.neg.contDiffOn,
        fun k hk => ?_⟩
    refine (Conical.isConicallySmoothFamilyOn_euclidean e.isOpenEmbedding.isOpen_range
      contDiff_snd.neg.contDiffOn).congr ?_
    rintro _ ⟨z, rfl⟩
    exact (hk z).trans (neg_neg z.2).symm
  refine ⟨⟨_, hr⟩, fun _ => rfl, fun h => ?_⟩
  obtain ⟨F, hF, h⟩ := (isHomotopic_iff _ _).1 h
  let E := EuclideanSpace ℝ (Fin 1)
  let φ : (Fin 1 → ℝ) × E → E := F
  have hφ : IsOpenEmbedding fun z => (z.1, φ z) := hF.1
  have h0 (x : E) : φ (fun _ => 0, x) = x := (h x).1
  have h1 (x : E) : φ (fun _ => 1, x) = -x := (h x).2
  let v : E := EuclideanSpace.single 0 1
  let g : ℝ → ℝ := fun t => φ (fun _ => t, v) 0 - φ (fun _ => t, 0) 0
  have hc (x : E) : Continuous fun t : ℝ => φ (fun _ => t, x) 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : E →L[ℝ] ℝ).continuous.comp
      ((continuous_snd.comp hφ.continuous).comp
        ((continuous_pi fun _ => continuous_id).prodMk continuous_const))
  obtain ⟨t, -, ht⟩ : (0 : ℝ) ∈ g '' Set.Icc 0 1 := by
    have g0 : g 0 = 1 := by
      show (φ (fun _ => 0, v)).ofLp 0 - (φ (fun _ => 0, 0)).ofLp 0 = 1
      rw [h0, h0]
      simp [v]
    have g1 : g 1 = -1 := by
      show (φ (fun _ => 1, v)).ofLp 0 - (φ (fun _ => 1, 0)).ofLp 0 = -1
      rw [h1, h1, PiLp.neg_apply, PiLp.neg_apply]
      simp [v]
    exact intermediate_value_Icc' zero_le_one ((hc v).sub (hc 0)).continuousOn
      ⟨g1.le.trans (by norm_num), zero_le_one.trans g0.ge⟩
  have hv : φ (fun _ => t, v) = φ (fun _ => t, 0) := by
    ext i
    rw [Subsingleton.elim i 0]
    exact sub_eq_zero.1 ht
  have hv0 : v = 0 := congrArg Prod.snd
    (hφ.injective (a₁ := (fun _ => t, v)) (a₂ := (fun _ => t, 0)) (Prod.ext rfl hv))
  exact one_ne_zero (α := ℝ) (by simpa [v] using congrArg (fun x : E => x 0) hv0)

/-! ### Categories of basics -/

/-- Over the line the fibre of the smooth basics is a point and over the stratified line it is
empty. -/
theorem smoothBasics_fibre :
    (∀ v, (Set.range (bscNerve.space v).toStratifiedSpace.strat).Subsingleton →
      ∃! b, smoothBasics.toBsc.app (op ⦋0⦌) b = v) ∧
    ∀ b, bscNerve.space (smoothBasics.toBsc.app (op ⦋0⦌) b) ≠ Conical.coneFiniteSet Bool := by
  refine ⟨fun v hv => ⟨⟨v, fun u => ?_⟩, rfl, fun b hb => Subtype.ext hb⟩, fun b hb => ?_⟩
  · rw [show u = 𝟙 _ from Subsingleton.elim _ _]
    simpa using hv
  · have h := b.2 (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id] at h
    exact not_subsingleton_stratifiedLine (hb ▸ h)

/-- Morphisms into the image of a category of basics lift: their source is in the image too. -/
theorem exists_lift_source (B : CategoryOfBasics) (b : B.carrier _⦋0⦌) (e : bscNerve _⦋1⦌)
    (h : B.toBsc.app (op ⦋0⦌) b = bscNerve.δ 0 e) :
    ∃ b', B.toBsc.app (op ⦋0⦌) b' = bscNerve.δ 1 e := by
  obtain ⟨σ, -, hσ⟩ := B.isRightFibration 0 1 (by decide) (SSet.const b)
    (SSet.yonedaEquiv.symm e) (by
      ext d ⟨x, hx⟩
      have hx' : x = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1) := by
        obtain ⟨j, hj, hjx⟩ := (SSet.mem_horn_iff_notMem_range (d := d.unop.len) x 1).1 hx
        obtain rfl : j = 0 := by
          have hj' : (j : ℕ) ≠ 1 := fun he => hj (Fin.ext he)
          exact Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)
        refine SSet.stdSimplex.objEquiv.injective ?_
        rw [Equiv.apply_symm_apply]
        ext a
        exact congrArg Fin.val (Fin.eq_one_of_ne_zero _ fun e => hjx ⟨a, e⟩)
      subst hx'
      refine (NatTrans.naturality_apply B.toBsc _ b).trans ?_
      rw [h]
      exact (Functor.map_comp_apply bscNerve _ _ e).symm.trans rfl)
  refine ⟨B.carrier.δ 1 (SSet.yonedaEquiv σ), ?_⟩
  refine (SSet.δ_naturality_apply B.toBsc 1 _).trans (congrArg (bscNerve.δ 1) ?_)
  exact (SSet.yonedaEquiv_comp σ B.toBsc).symm.trans
    ((congrArg SSet.yonedaEquiv hσ).trans (Equiv.apply_symm_apply _ _))

/-- The singular basics alone form no category of basics: the line maps into the stratified
line. -/
theorem not_isRightFibration_singularBasics :
    ¬ InfinityCat.IsRightFibration (SSet.Subcomplex.ι (InfinityCat.fullSubcomplex bscNerve
      {v | ¬ (Set.range (bscNerve.space v).toStratifiedSpace.strat).Subsingleton} :
        bscNerve.Subcomplex)) := by
  intro h
  obtain ⟨e, h₁, h₀⟩ := bscNerve.exists_edge legHom
  have hmem : ∀ v : ⦋0⦌ ⟶ ⦋0⦌, ¬ (Set.range (bscNerve.space
      (bscNerve.map v.op (bscNerve.δ 0 e))).toStratifiedSpace.strat).Subsingleton := fun v => by
    rw [show v = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    intro (h' : (Set.range (bscNerve.space (bscNerve.δ 0 e)).toStratifiedSpace.strat).Subsingleton)
    rw [h₀] at h'
    exact not_subsingleton_stratifiedLine h'
  obtain ⟨⟨b, hb⟩, hb'⟩ := exists_lift_source ⟨_, _, h⟩ ⟨bscNerve.δ 0 e, hmem⟩ e rfl
  obtain rfl : b = bscNerve.δ 1 e := hb'
  refine hb (𝟙 _) ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  exact h₁ ▸ subsingleton_euclidean 1

/-- Over an ∞-category of basics the source of the right fibration is an ∞-category. -/
theorem quasicategory_carrier (B : CategoryOfBasics) [SSet.Quasicategory bscNerve] :
    SSet.Quasicategory B.carrier := by
  refine ⟨fun n i σ₀ h0 hn => ?_⟩
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling h0 hn (σ₀ ≫ B.toBsc)
  obtain ⟨σ, hσ, -⟩ := B.isRightFibration (n + 1) i h0 σ₀ τ hτ
  exact ⟨σ, hσ.symm⟩

/-! ### Entrance ∞-categories -/

variable {Z : SnglrInfty}

/-- The object of an entrance ∞-category underlying a vertex. -/
abbrev basicOf (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌) :
    ConicallySmoothStratifiedSpace :=
  snglrNerve.space ((InfinityCat.altSliceOver.forget _).app (op ⦋0⦌) s)

/-- A basic with a morphism to `Z` is an object of `Entr(Z)`. -/
theorem exists_object (X : BscInfty) (f : X.toSnglr ⟶ Z) :
    ∃ s, s ∈ (Entrance Z).obj (op ⦋0⦌) ∧ basicOf s = X.toSnglr.space := by
  obtain ⟨s, hs⟩ := snglrNerve.exists_over f
  refine ⟨s, fun v => ?_, by rw [basicOf, hs]; rfl⟩
  rw [show v = 𝟙 _ from Subsingleton.elim _ _]
  simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq]
  change (snglrNerve.space ((InfinityCat.altSliceOver.forget _).app (op ⦋0⦌) s)).IsBasic
  rw [hs]
  exact X.2

/-- The ball chart of the plane is an object of its entrance ∞-category. -/
theorem exists_object_ball :
    ∃ s, s ∈ (Entrance plane.toSnglr).obj (op ⦋0⦌) ∧ basicOf s = Conical.euclidean 2 :=
  exists_object plane ballHom

theorem mem_isoClass_iff (B : BscInfty)
    (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌) :
    s ∈ (Entrance.isoClass Z B).obj (op ⦋0⦌) ↔ s ∈ (Entrance Z).obj (op ⦋0⦌) ∧
      Nonempty (Snglr.of (basicOf s) ≅ Snglr.of B.toSnglr.space) := by
  refine ⟨fun h => ⟨h.1, by simpa using h.2 (𝟙 _)⟩, fun h => ⟨h.1, fun v => ?_⟩⟩
  rw [show v = 𝟙 _ from Subsingleton.elim _ _]
  simpa using h.2

/-- The ball chart lies in the piece of the plane and not in that of the point. -/
theorem ball_isoClass :
    ∃ s, s ∈ (Entrance.isoClass plane.toSnglr plane).obj (op ⦋0⦌) ∧
      s ∉ (Entrance.isoClass plane.toSnglr point).obj (op ⦋0⦌) := by
  obtain ⟨s, hmem, hs⟩ := exists_object_ball
  refine ⟨s, (mem_isoClass_iff _ _).2 ⟨hmem, ⟨eqToIso (congrArg Snglr.of hs)⟩⟩, fun h => ?_⟩
  obtain ⟨-, ⟨φ⟩⟩ := (mem_isoClass_iff _ _).1 h
  let ψ : Snglr.of (Conical.euclidean 2) ≅ Snglr.of (Conical.euclidean 0) :=
    eqToIso (congrArg Snglr.of hs.symm) ≪≫ φ
  have hinj : Function.Injective
      (id (α := EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 0)) ψ.hom.1) :=
    ψ.hom.2.1.2.1.injective
  exact zero_ne_one (α := ℝ) (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0)
    (hinj (a₁ := 0) (a₂ := EuclideanSpace.single 0 1) (Subsingleton.elim _ _))
    |>.trans (by simp))

/-- Some object lies outside some piece: the ball chart outside that of the point. -/
theorem exists_object_not_mem_isoClass :
    ∃ (Z : SnglrInfty) (B : BscInfty)
      (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌),
      s ∈ (Entrance Z).obj (op ⦋0⦌) ∧ s ∉ (Entrance.isoClass Z B).obj (op ⦋0⦌) :=
  let ⟨s, hs, hs'⟩ := ball_isoClass
  ⟨_, point, s, ((mem_isoClass_iff _ _).1 hs).1, hs'⟩

/-- The leg lies in the piece of the line and not in that of the stratified line, though the line
maps to the stratified line. -/
theorem exists_isoClass_ne :
    ∃ (Z : SnglrInfty) (X Y : BscInfty),
      Nonempty (Snglr.of X.toSnglr.space ⟶ Snglr.of Y.toSnglr.space) ∧
      ∃ s, s ∈ (Entrance.isoClass Z X).obj (op ⦋0⦌) ∧ s ∉ (Entrance.isoClass Z Y).obj (op ⦋0⦌) := by
  obtain ⟨s, hmem, hs⟩ := exists_object (Z := stratifiedLine.toSnglr) line legHom
  have : IsEmpty leg.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  refine ⟨_, line, stratifiedLine,
    ⟨(⟨_, isConicallySmoothOpenEmbedding_chart (φ := leg) leg_mem⟩ :
      Snglr.of line.toSnglr.space ⟶ Snglr.of stratifiedLine.toSnglr.space)⟩, s,
    (mem_isoClass_iff _ _).2 ⟨hmem, ⟨eqToIso (congrArg Snglr.of hs)⟩⟩, fun h => ?_⟩
  obtain ⟨-, ⟨φ⟩⟩ := (mem_isoClass_iff _ _).1 h
  exact not_subsingleton_stratifiedLine
    (subsingleton_range_strat φ.inv.2 (hs ▸ subsingleton_euclidean 1))

/-- The objects of `Entr(Z)` are the basics with an open embedding in `Z`. -/
theorem exists_object_iff (X : SnglrInfty) :
    (∃ s, s ∈ (Entrance Z).obj (op ⦋0⦌) ∧ basicOf s = X.space) ↔
      X.space.IsBasic ∧ Nonempty (X ⟶ Z) := by
  refine ⟨?_, fun ⟨hX, ⟨f⟩⟩ => exists_object ⟨X, hX⟩ f⟩
  rintro ⟨s, hs, hX⟩
  refine ⟨by simpa [← hX] using hs (𝟙 _), ?_⟩
  obtain ⟨⟨G, v⟩, hG₀, hG₁⟩ := s
  have one (d : SimplexCategoryᵒᵖ) (x y : (Δ[0] : SSet.{1}).obj d) : x = y :=
    SSet.stdSimplex.objEquiv.injective (by ext a; simp)
  let z : (Δ[0] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  let e : snglrNerve _⦋1⦌ :=
    G.app (op ⦋1⦌) ((z, z), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  obtain ⟨f⟩ := snglrNerve.nonempty_hom e
    (v := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (w := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (Fin.zero_le _)
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have h₀ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = v.app (op ⦋0⦌) u := by
    have h := ConcreteCategory.congr_hom (congr_app hG₀ (op ⦋0⦌))
      ((u, u) : (Δ[0] ⊗ Δ[0] : SSet.{1}) _⦋0⦌)
    refine Eq.trans ?_ h
    refine (NatTrans.naturality_apply G _ _).symm.trans (congrArg (G.app _) ?_)
    exact Prod.ext (Prod.ext (one _ _ _) (one _ _ _))
      (SSet.stdSimplex.objEquiv.injective (by ext a; fin_cases a; rfl))
  have h₁ : snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = snglrNerve.vertex Z := by
    have h := ConcreteCategory.congr_hom (congr_app hG₁ (op ⦋0⦌))
      ((u, u) : (Δ[0] ⊗ Δ[0] : SSet.{1}) _⦋0⦌)
    refine Eq.trans ?_ (h.trans ?_)
    · refine (NatTrans.naturality_apply G _ _).symm.trans (congrArg (G.app _) ?_)
      exact Prod.ext (Prod.ext (one _ _ _) (one _ _ _))
        (SSet.stdSimplex.objEquiv.injective (by ext a; fin_cases a; rfl))
    · change snglrNerve.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (snglrNerve.vertex Z) = _
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
        CategoryTheory.Functor.map_id]
      rfl
  have key : Nonempty (Quiver.Hom (V := SnglrInfty) (snglrNerve.space (v.app (op ⦋0⦌) u))
      (snglrNerve.space (snglrNerve.vertex Z))) := by
    rw [← h₀, ← h₁]
    exact ⟨f⟩
  have hX' : snglrNerve.space (v.app (op ⦋0⦌) u) = X.space := hX
  rw [hX'] at key
  exact key

/-- The pieces lie in `Entr(Z)`. -/
theorem isoClass_le (B : BscInfty) : Entrance.isoClass Z B ≤ Entrance Z :=
  inf_le_left

/-- Every object lies in the piece of its own basic, and pieces with a common object are those of
isomorphic basics. -/
theorem isoClass_cover_and_disjoint
    (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌)
    (hs : s ∈ (Entrance Z).obj (op ⦋0⦌)) :
    (∃ B, s ∈ (Entrance.isoClass Z B).obj (op ⦋0⦌)) ∧
      ∀ B B', s ∈ (Entrance.isoClass Z B).obj (op ⦋0⦌) →
        s ∈ (Entrance.isoClass Z B').obj (op ⦋0⦌) →
          Nonempty (Snglr.of B.toSnglr.space ≅ Snglr.of B'.toSnglr.space) := by
  refine ⟨⟨(⟨basicOf s, show (basicOf s).IsBasic from by simpa using hs (𝟙 _)⟩ : BscInfty),
      (mem_isoClass_iff _ _).2 ⟨hs, ⟨Iso.refl _⟩⟩⟩,
    fun B B' h h' => ?_⟩
  obtain ⟨-, ⟨φ⟩⟩ := (mem_isoClass_iff _ _).1 h
  obtain ⟨-, ⟨φ'⟩⟩ := (mem_isoClass_iff _ _).1 h'
  exact ⟨φ.symm ≪≫ φ'⟩

/-- The edge of the nerve that a morphism is. -/
abbrev edgeOf {X Y : SnglrInfty} (f : X ⟶ Y) : snglrNerve _⦋1⦌ :=
  (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The structure map of an object of the slice, as an edge of the nerve. -/
abbrev structureEdge
    (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌) :
    snglrNerve _⦋1⦌ :=
  let z : (Δ[0] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  s.1.1.app (op ⦋1⦌) ((z, z), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))

/-- Over a basic `Z`, a morphism `f` from a basic is an edge of `Entr(Z)` from the object `f` to
the identity of `Z`. -/
theorem exists_edge_entrance (X : BscInfty) (f : X.toSnglr ⟶ Z) (hZ : Z.space.IsBasic) :
    ∃ t : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋1⦌,
      t ∈ (Entrance Z).obj (op ⦋1⦌) ∧
      (InfinityCat.altSliceOver.forget _).app (op ⦋1⦌) t = edgeOf f ∧
      structureEdge ((InfinityCat.altSliceOver _).δ 1 t) = edgeOf f := by
  let m : (Δ[1] ⊗ Δ[0]) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{1}) :=
    { app := fun d => TypeCat.ofHom fun p => SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.mk ((SSet.stdSimplex.objEquiv p.1.1).toOrderHom ⊔
          (SSet.stdSimplex.objEquiv p.2).toOrderHom))
      naturality := fun _ _ _ => rfl }
  let t : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋1⦌ :=
    ⟨(m ≫ SSet.yonedaEquiv.symm (edgeOf f), SSet.yonedaEquiv.symm (edgeOf f)), by
      ext d ⟨x, y⟩
      change snglrNerve.map _ (edgeOf f) = snglrNerve.map _ (edgeOf f)
      refine congrArg (fun g => snglrNerve.map g (edgeOf f)) (congrArg Quiver.Hom.op ?_)
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a =>
        max_eq_left (Fin.zero_le _))), by
      ext d ⟨x, y⟩
      change snglrNerve.map _ (edgeOf f) = snglrNerve.map _ (snglrNerve.vertex Z)
      have h₀ : snglrNerve.map (SimplexCategory.δ 0).op (edgeOf f) = snglrNerve.vertex Z := by
        rw [← snglrNerve.ofNerve_mk₀]
        exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrInfty) (n := 0) 0 _).symm.trans
          (congrArg _ (ComposableArrows.ext₀ rfl))
      rw [← h₀]
      refine Eq.trans ?_ (Functor.map_comp_apply snglrNerve _ _ (edgeOf f))
      refine congrArg (fun g => snglrNerve.map g (edgeOf f)) (Quiver.Hom.unop_inj
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))))
      exact max_eq_right (Fin.le_last _)⟩
  have hfst : (InfinityCat.altSliceOver.forget _).app (op ⦋1⦌) t = edgeOf f :=
    Equiv.apply_symm_apply _ _
  refine ⟨t, fun v => ?_, hfst, ?_⟩
  · have h : (InfinityCat.altSliceOver.forget _).app (op ⦋0⦌)
        ((InfinityCat.altSliceOver _).map v.op t) = snglrNerve.map v.op (edgeOf f) :=
      (NatTrans.naturality_apply _ _ _).trans (congrArg _ hfst)
    simp only [Set.mem_ofPred_eq]
    rw [h]
    change ((ComposableArrows.mk₁ f).obj (v.toOrderHom 0)).space.IsBasic
    generalize v.toOrderHom 0 = a
    fin_cases a
    exacts [X.2, hZ]
  · change snglrNerve.map _ (edgeOf f) = edgeOf f
    refine Eq.trans (congrArg (fun g => snglrNerve.map g (edgeOf f)) ?_)
      (Functor.map_id_apply snglrNerve (op ⦋1⦌) (edgeOf f))
    refine Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_)))
    exact max_eq_right (Fin.zero_le _)

/-- `Entr(Z)` has morphisms which are not invertible: in that of the stratified line the leg is
one, from the leg to the identity, between basics which are not isomorphic. -/
theorem exists_edge_entrance_leg :
    ∃ t : InfinityCat.altSliceOver (Y := Δ[0])
        (SSet.const (snglrNerve.vertex stratifiedLine.toSnglr)) _⦋1⦌,
      t ∈ (Entrance stratifiedLine.toSnglr).obj (op ⦋1⦌) ∧
      (InfinityCat.altSliceOver.forget _).app (op ⦋1⦌) t =
        edgeOf (X := line.toSnglr) (Y := stratifiedLine.toSnglr) legHom ∧
      IsEmpty (Snglr.of line.toSnglr.space ≅ Snglr.of stratifiedLine.toSnglr.space) := by
  obtain ⟨t, ht, hf, -⟩ := exists_edge_entrance (Z := stratifiedLine.toSnglr) line legHom
    stratifiedLine.2
  exact ⟨t, ht, hf, ⟨fun φ => not_subsingleton_stratifiedLine
    (subsingleton_range_strat φ.inv.2 (subsingleton_euclidean 1))⟩⟩

/-- The piece of the plane over the plane has the morphism from the unit ball to the identity,
which is not onto, and the structure map of its source is the ball chart. -/
theorem exists_edge_isoClass_ball :
    ∃ t : InfinityCat.altSliceOver (Y := Δ[0])
        (SSet.const (snglrNerve.vertex plane.toSnglr)) _⦋1⦌,
      t ∈ (Entrance.isoClass plane.toSnglr plane).obj (op ⦋1⦌) ∧
      (InfinityCat.altSliceOver.forget _).app (op ⦋1⦌) t =
        edgeOf (X := plane.toSnglr) (Y := plane.toSnglr) ballHom ∧
      structureEdge ((InfinityCat.altSliceOver _).δ 1 t) =
        edgeOf (X := plane.toSnglr) (Y := plane.toSnglr) ballHom ∧
      ¬ Function.Surjective ballHom.1 := by
  obtain ⟨t, ht, hf, hs⟩ := exists_edge_entrance (Z := plane.toSnglr) plane ballHom plane.2
  refine ⟨t, ⟨ht, fun v => ?_⟩, hf, hs, fun h => ?_⟩
  · have h : (InfinityCat.altSliceOver.forget _).app (op ⦋0⦌)
        ((InfinityCat.altSliceOver _).map v.op t) = snglrNerve.map v.op
          (edgeOf (X := plane.toSnglr) (Y := plane.toSnglr) ballHom) :=
      (NatTrans.naturality_apply _ _ _).trans (congrArg _ hf)
    simp only [Set.mem_ofPred_eq]
    rw [h]
    change Nonempty (Snglr.of ((ComposableArrows.mk₁
      (show Quiver.Hom (V := SnglrInfty) plane.toSnglr plane.toSnglr from ballHom)).obj
        (v.toOrderHom 0)).space ≅ Snglr.of plane.toSnglr.space)
    generalize v.toOrderHom 0 = a
    fin_cases a <;> exact ⟨Iso.refl _⟩
  · obtain ⟨z, hz⟩ := h (EuclideanSpace.single (0 : Fin 2) (2 : ℝ))
    have hz' : univBall (0 : EuclideanSpace ℝ (Fin 2)) 1 z.2 ∈ Metric.ball 0 1 :=
      (Conical.range_univBall _ one_pos).subset ⟨_, rfl⟩
    change univBall (0 : EuclideanSpace ℝ (Fin 2)) 1 z.2 = _ at hz
    rw [hz] at hz'
    simp at hz'

/-- A simplex is in `Entr(Z)` once its vertices are. -/
theorem mem_entrance_iff {m : ℕ}
    (t : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋m⦌) :
    t ∈ (Entrance Z).obj (op ⦋m⦌) ↔ ∀ v : ⦋0⦌ ⟶ ⦋m⦌,
      (InfinityCat.altSliceOver _).map v.op t ∈ (Entrance Z).obj (op ⦋0⦌) := by
  refine ⟨fun h v => (Entrance Z).map v.op h, fun h v => ?_⟩
  simpa using h v (𝟙 _)

/-- Two points over themselves are no object of their entrance ∞-category. -/
theorem exists_not_mem_entrance :
    ∃ (Z : SnglrInfty)
      (s : InfinityCat.altSliceOver (Y := Δ[0]) (SSet.const (snglrNerve.vertex Z)) _⦋0⦌),
      s ∉ (Entrance Z).obj (op ⦋0⦌) := by
  obtain ⟨s, hs⟩ := snglrNerve.exists_over (X := (Conical.finiteSet Bool : SnglrInfty))
    (Z := (Conical.finiteSet Bool : SnglrInfty)) (𝟙 _)
  refine ⟨_, s, fun h => ?_⟩
  have h' := h (𝟙 _)
  simp only [op_id, CategoryTheory.Functor.map_id, Set.mem_ofPred_eq] at h'
  change (snglrNerve.space ((InfinityCat.altSliceOver.forget _).app (op ⦋0⦌) s)).IsBasic at h'
  rw [hs] at h'
  obtain ⟨φ, hφ, hr⟩ := h'
  have := Conical.isEmpty_link_of_mem hφ
  have hconst : ∀ z z', φ.map z = φ.map z' := fun z z' => by
    rw [show z = (z.1, OpenCone.apex) from Prod.ext rfl (Subsingleton.elim _ _),
      show z' = (z'.1, OpenCone.apex) from Prod.ext rfl (Subsingleton.elim _ _)]
    have : DiscreteTopology (Conical.finiteSet Bool).toStratifiedSpace.carrier := ⟨rfl⟩
    exact PreconnectedSpace.constant inferInstance
      (((Conical.finiteSet Bool).str.isOpenEmbedding_map hφ).continuous.comp
        (continuous_id.prodMk continuous_const))
  obtain ⟨z, hz⟩ := hr.symm.subset (Set.mem_univ (true : Bool))
  obtain ⟨z', hz'⟩ := hr.symm.subset (Set.mem_univ (false : Bool))
  exact Bool.noConfusion ((hz.symm.trans (hconst z z')).trans hz')

end

end EntranceSanity
