import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.TangleGeneral.DimensionZero.Proofs.Restriction
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Smooth choices of allowed values over the extended simplices

At each point of the extended simplices of the simplices of a simplicial set let some vectors of
a finite-dimensional real normed space be allowed, naturally, openly and forming a non-empty convex
set. The simplices with a smooth choice of allowed values then map to the simplicial set by a
trivial fibration, so choices such as the radius of a window can be made for all families at
once.

## Main definitions

* `TangleGeneral.SmoothMargins K`: the conditions.
* `TangleGeneral.SmoothMargins.marked`: the simplices with a smooth choice, and `proj` to `K`.

## Main results

* `TangleGeneral.SmoothMargins.isWeakEquivalence_proj`: choosing is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite Set HigherBord
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral

/-- A condition on vectors at the points of the extended simplices of the simplices of a
simplicial set: natural, open, and at each point satisfied on a non-empty convex set. -/
structure SmoothMargins (K : SSet.{0}) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- The value is allowed at the point of the simplex. -/
  Allows : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → ExtSimplex L.unop.len → X → Prop
  /-- The condition is natural in the simplices. -/
  map_iff : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L)
    (s : ExtSimplex L'.unop.len) (r : X),
      Allows (K.map f x) s r ↔ Allows x (ExtSimplex.map f.unop.toOrderHom s) r
  /-- The allowed pairs are open. -/
  isOpen : ∀ ⦃L⦄ (x : K.obj L),
    IsOpen ({q | Allows x q.1 q.2} : Set (ExtSimplex L.unop.len × X))
  /-- The allowed values at a point form a convex set. -/
  convex : ∀ ⦃L⦄ (x : K.obj L) (s), Convex ℝ {r | Allows x s r}
  /-- Some value is allowed at each point. -/
  exists_allows : ∀ ⦃L⦄ (x : K.obj L) (s), ∃ r, Allows x s r

namespace SmoothMargins

variable {K : SSet.{0}} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (R : SmoothMargins K X)

/-- The simplices with a smooth choice of allowed values. -/
def marked : SSet.{0} where
  obj L := {z : K.obj L × (ExtSimplex L.unop.len → X) //
    ExtSimplex.IsSmooth z.2 ∧ ∀ s, R.Allows z.1 s (z.2 s)}
  map f := ↾fun z ↦ ⟨(K.map f z.1.1, z.1.2 ∘ ExtSimplex.map f.unop.toOrderHom),
    z.2.1.comp_map _, fun s ↦ (R.map_iff f _ _ _).2 (z.2.2 _)⟩
  map_id L := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| Prod.ext (by simp)
    (funext fun s ↦ congrArg z.1.2 (ExtSimplex.map_id s))
  map_comp f g := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| Prod.ext (by simp)
    (funext fun s ↦ congrArg z.1.2 (ExtSimplex.map_comp g.unop.toOrderHom f.unop.toOrderHom s))

/-- The values are forgotten. -/
def proj : R.marked ⟶ K where
  app _ := ↾fun z ↦ z.1.1
  naturality _ _ _ := rfl

variable {n : ℕ}

variable [FiniteDimensional ℝ X]

/-- Allowed smooth values over the faces which agree where these meet extend to allowed smooth
values over the simplex. -/
theorem exists_choice_extension (x : K.obj (op ⦋n + 1⦌))
    (b : Fin (n + 2) → ExtSimplex n → X) (hb : ∀ j, ExtSimplex.IsSmooth (b j))
    (hbb : ∀ (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)), j < k → y.1 j = 0 → y.1 k = 0 →
      b j (ExtSimplex.faceProj j y) = b k (ExtSimplex.faceProj k y))
    (hbR : ∀ (j : Fin (n + 2)) (y : ExtSimplex (n + 1)), y.1 j = 0 →
      R.Allows x y (b j (ExtSimplex.faceProj j y))) :
    ∃ F : ExtSimplex (n + 1) → X, ExtSimplex.IsSmooth F ∧ (∀ s, R.Allows x s (F s)) ∧
      ∀ j z, F (ExtSimplex.map j.succAbove z) = b j z := by
  classical
  let Cl : Set (ExtSimplex (n + 1)) := {y | ∃ j, y.1 j = 0}
  have hc : ∀ j, IsClosed ({y | y.1 j = 0} : Set (ExtSimplex (n + 1))) := fun j ↦
    isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
  have hCl : IsClosed Cl := by
    simp only [Cl, ofPred_exists]
    exact isClosed_iUnion_of_finite hc
  -- the data on the union of the hyperplanes
  let v : Cl → X := fun y ↦ b y.2.choose (ExtSimplex.faceProj y.2.choose y.1)
  have hv : ∀ (j : Fin (n + 2)) (y : Cl), y.1.1 j = 0 → v y = b j (ExtSimplex.faceProj j y.1) :=
    fun j y hj ↦ by
      rcases lt_trichotomy y.2.choose j with h | h | h
      · exact hbb _ _ _ h y.2.choose_spec hj
      · subst h
        rfl
      · exact (hbb _ _ _ h hj y.2.choose_spec).symm
  have hcont : Continuous v := by
    refine LocallyFinite.continuous (f := fun j : Fin (n + 2) ↦ ({y | y.1.1 j = 0} : Set Cl))
      (locallyFinite_of_finite _) (eq_univ_of_forall fun y ↦ mem_iUnion.2 y.2)
      (fun j ↦ (hc j).preimage continuous_subtype_val) fun j ↦ ?_
    have hbj : Continuous (b j) := by
      obtain ⟨G, hG, hGb⟩ := hb j
      exact (hG.continuous.comp continuous_subtype_val).congr hGb
    exact ((hbj.comp (ExtSimplex.continuous_faceProj j)).comp
      continuous_subtype_val).continuousOn.congr fun y hy ↦ hv j y hy
  have : TietzeExtension X :=
    TietzeExtension.of_homeo (Module.finBasis ℝ X).equivFunL.toHomeomorph
  obtain ⟨G, hG⟩ := (⟨v, hcont⟩ : C(Cl, X)).exists_extension' hCl.isClosedEmbedding_subtypeVal
  have hGv : ∀ y : Cl, G y.1 = v y := fun y ↦ congrFun hG y
  -- a continuous choice
  let t : ExtSimplex (n + 1) → Set X := fun s ↦
    if s ∈ Cl then {G s} else {r | R.Allows x s r}
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local (t := t) (fun s ↦ by
      by_cases h : s ∈ Cl
      · simp [t, h]
      · simpa [t, h] using R.convex x s) fun s ↦ by
    by_cases h : s ∈ Cl
    · have hGs : R.Allows x s (G s) := by
        rw [hGv ⟨s, h⟩, hv h.choose ⟨s, h⟩ h.choose_spec]
        exact hbR _ _ h.choose_spec
      refine ⟨{y | R.Allows x y (G y)}, ((R.isOpen x).preimage
        (continuous_id.prodMk G.continuous)).mem_nhds hGs, G, G.continuous.continuousOn,
        fun y hy ↦ ?_⟩
      by_cases hy' : y ∈ Cl
      · simp [t, hy']
      · simpa [t, hy'] using hy
    · obtain ⟨r, hr⟩ := R.exists_allows x s
      refine ⟨{y | R.Allows x y r} ∩ Clᶜ,
        Filter.inter_mem (((R.isOpen x).preimage (Continuous.prodMk_left r)).mem_nhds hr)
          (hCl.isOpen_compl.mem_nhds h), fun _ ↦ r, continuousOn_const, fun y hy ↦ ?_⟩
      simpa [t, show y ∉ Cl from hy.2] using hy.1
  have hgR : ∀ s, R.Allows x s (g s) := fun s ↦ by
    by_cases h : s ∈ Cl
    · have := hg s
      simp only [t, if_pos h, mem_singleton_iff] at this
      rw [this, hGv ⟨s, h⟩, hv h.choose ⟨s, h⟩ h.choose_spec]
      exact hbR _ _ h.choose_spec
    · simpa [t, h] using hg s
  have hgj : ∀ (j : Fin (n + 2)) (y : ExtSimplex (n + 1)), y.1 j = 0 →
      g y = b j (ExtSimplex.faceProj j y) := fun j y hy ↦ by
    have := hg y
    simp only [t, if_pos (show y ∈ Cl from ⟨j, hy⟩), mem_singleton_iff] at this
    rw [this, hGv ⟨y, j, hy⟩, hv j _ hy]
  -- its smoothing relative to the hyperplanes
  obtain ⟨F, hF, hFeq, hFP⟩ := exists_smooth_approximation_faces Finset.univ g.continuous
    (fun j _ γ hγ hγj ↦ by
      rw [show g ∘ γ = (b j ∘ ExtSimplex.faceProj j) ∘ γ from funext fun w ↦ hgj j _ (hγj w)]
      exact ((hb j).comp_map _).contDiff_comp hγ)
    (R.isOpen x) hgR
  refine ⟨F, hF, fun s ↦ ?_, fun j z ↦ ?_⟩
  · simpa using hFP s 1 (right_mem_Icc.2 zero_le_one)
  · rw [hFeq j (Finset.mem_univ j) _ (ExtSimplex.map_succAbove_val_self j z),
      hgj j _ (ExtSimplex.map_succAbove_val_self j z), ExtSimplex.faceProj_map]

/-- The choices extend over every simplex from its boundary. -/
theorem rlp_proj : (MorphismProperty.monomorphisms SSet.{0}).rlp R.proj := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨l⟩
  refine ⟨fun {σ τ} sq ↦ ?_⟩
  obtain _ | n := l
  · let x : K.obj (op ⦋0⦌) := SSet.yonedaEquiv τ
    obtain ⟨r, hr⟩ := R.exists_allows x (ExtSimplex.vertex 0)
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm
      (show R.marked _⦋0⦌ from ⟨(x, fun _ ↦ r), ExtSimplex.isSmooth_const r, fun s ↦ by
        rwa [DimensionZero.subsingleton_extSimplex_zero s (ExtSimplex.vertex 0)]⟩),
      SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  let x : K.obj (op ⦋n + 1⦌) := SSet.yonedaEquiv τ
  let b : Fin (n + 2) → R.marked _⦋n⦌ := fun j ↦ SSet.yonedaEquiv (SSet.boundary.ι j ≫ σ)
  have hbx : ∀ j, (b j).1.1 = K.map (SimplexCategory.δ j).op x := fun j ↦ by
    have h : SSet.stdSimplex.δ j ≫ τ = SSet.boundary.ι j ≫ σ ≫ R.proj := by
      rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
    have h2 := congrArg SSet.yonedaEquiv h
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
    exact h2.symm
  obtain ⟨F, hF, hFR, hFb⟩ := R.exists_choice_extension x (fun j ↦ (b j).1.2)
    (fun j ↦ (b j).2.1) (fun j k y hjk hj hk ↦ by
      obtain ⟨m, f, g, w, hδ, -, hwf, hwg⟩ := DimensionZero.exists_common_face j k y hjk hj hk
      obtain ⟨f', g', rfl, rfl, hc⟩ := hδ σ
      rw [hwf, hwg]
      exact congrFun (congrArg (fun z ↦ z.1.2) hc) w)
    fun j y hy ↦ by
      have h := (b j).2.2 (ExtSimplex.faceProj j y)
      rw [hbx j, R.map_iff] at h
      convert h using 2
      exact (ExtSimplex.map_faceProj j y hy).symm
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (show R.marked _⦋n + 1⦌ from ⟨(x, F), hF, hFR⟩)
      fac_left := SSet.boundary.hom_ext fun j ↦ ?_
      fac_right := ?_ }
  · apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext (hbx j).symm (funext fun z ↦ hFb j z))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl

/-- **Choosing allowed values is a weak equivalence.** -/
theorem isWeakEquivalence_proj : Canon.IsWeakEquivalence R.proj :=
  Canon.IsWeakEquivalence.of_rlp R.rlp_proj

end SmoothMargins

end TangleGeneral
