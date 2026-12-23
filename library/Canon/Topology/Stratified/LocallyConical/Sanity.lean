import Canon.Topology.Stratified.LocallyConical
import Canon.Lemmas.Topology.OpenConeChart
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Tests for locally conical stratified spaces

* Examples: the open cone on `r` points, with its vertex and `r` open edges (`C₁` and `C₃` for
  `r = 1, 3`), is locally conical, and is so with respect to the system made of the cone model,
  but not with respect to the empty system; a stratified space of dimension zero is locally
  conical; the line is locally conical with respect to the empty system, by its coordinate, while
  a homeomorphism with the same model that is not a diffeomorphism is no chart.
* Bases of positive dimension: the cones on the line and on `C₃` are locally conical of dimension
  two, and the cone on the line is so with respect to no system of cones on discrete spaces.
* A locally conical space has points in its stratum of top dimension.  So a point, as a space of
  dimension one, is not locally conical.
-/

noncomputable section

namespace StratifiedSpace.LocallyConicalSanity

open Set Filter
open scoped Manifold ContDiff Topology
open PointedOpenCone

universe u

/-- A point of the cone at a height in `(0, 1)`. -/
def conePt {P : Type*} (p : P) (t : ℝ) (h : t ∈ Ioo (0 : ℝ) 1) : PointedOpenCone P :=
  Quotient.mk _ (Sum.inr (p, ⟨t, h.1.le, h.2⟩))

theorem conePt_ne_apex {P : Type*} (p : P) (t : ℝ) (h : t ∈ Ioo (0 : ℝ) 1) :
    conePt p t h ≠ apex := fun he => by
  rcases Quotient.exact he with h' | ⟨h', -⟩
  · exact Sum.inr_ne_inl h'
  · exact h.1.ne' h'

theorem conePt_inj {P : Type*} {p q : P} {t s : ℝ} {h : t ∈ Ioo (0 : ℝ) 1}
    {h' : s ∈ Ioo (0 : ℝ) 1} (he : conePt p t h = conePt q s h') : p = q ∧ t = s := by
  rcases Quotient.exact he with e | ⟨e, -⟩
  · simp only [Sum.inr.injEq, Prod.mk.injEq] at e
    exact ⟨e.1, congrArg Subtype.val e.2⟩
  · exact absurd e h.1.ne'

theorem eq_apex_or_conePt {P : Type*} (z : PointedOpenCone P) :
    z = apex ∨ ∃ p t h, z = conePt p t h := by
  induction z using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨⟩ | ⟨p, t⟩
    · exact Or.inl rfl
    · rcases t.2.1.eq_or_lt with h | h
      · exact Or.inl (Quotient.sound (Or.inr ⟨h.symm, trivial⟩))
      · exact Or.inr ⟨p, t, ⟨h, t.2.2⟩, rfl⟩

theorem conePt_mem_skeleton_iff {P : Type*} (s : ℕ → Set P) (j : ℕ) (p : P) (t : ℝ)
    (h : t ∈ Ioo (0 : ℝ) 1) : conePt p t h ∈ PointedOpenCone.skeleton s j ↔ ∃ i, i + 1 = j ∧ p ∈ s i := by
  constructor
  · rintro ⟨a, ha, he⟩
    rcases Quotient.exact he with e | ⟨-, e⟩
    · subst e
      exact ha.resolve_left h.1.ne'
    · exact absurd e h.1.ne'
  · exact fun hp => ⟨Sum.inr (p, ⟨t, h.1.le, h.2⟩), Or.inr hp, rfl⟩

/-- A locally conical space that has a point has a point outside all members of its filtration
below the dimension. -/
theorem exists_notMem_skeleton {X : Type u} [TopologicalSpace X] {n : ℕ}
    (S : StratifiedSpace X n) (h : S.IsLocallyConical) [Nonempty X] :
    ∃ y, ∀ j < n, y ∉ S.skeleton j := by
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    rw [IsLocallyConical] at h
    obtain ⟨k, m, dim, P, tP, T, hn, hne, hT, V, -, -, e, hfilt, -⟩ := h (Classical.arbitrary X)
    choose p hp using fun i => (haveI := hne i; ih (dim i) (hT i).1 (T i) (hT i).2)
    have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨(e.symm (0, fun i => conePt (p i) (1 / 2) ht) : X), fun j hj hmem => ?_⟩
    obtain ⟨d, hd, hz⟩ := (hfilt j _).1 hmem
    have hle : ∀ i, dim i + 1 ≤ d i := fun i => by
      have h' := hz i
      rw [e.apply_symm_apply, conePt_mem_skeleton_iff] at h'
      obtain ⟨l, hl, hpl⟩ := h'
      by_contra hlt
      exact hp i l (by omega) hpl
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hle i
    omega

/-- A point is not a locally conical space of dimension one, or of any positive dimension. -/
theorem not_isLocallyConical_of_skeleton_zero_eq_univ {X : Type u} [TopologicalSpace X]
    [Nonempty X] {n : ℕ} (hn : 0 < n) (S : StratifiedSpace X n) (h0 : S.skeleton 0 = univ) :
    ¬ S.IsLocallyConical := fun h => by
  obtain ⟨y, hy⟩ := exists_notMem_skeleton S h
  exact hy 0 hn (h0 ▸ mem_univ y)

/-- Locally conical with respect to a system implies locally conical. -/
theorem isLocallyConical_of_with {X : Type u} [TopologicalSpace X] {n : ℕ}
    {U : Set (ConicalModel.{u} n)} {S : StratifiedSpace X n} (h : S.IsLocallyConicalWith U) :
    S.IsLocallyConical := by
  rw [IsLocallyConical]
  intro x
  obtain ⟨M, -, hM⟩ := h x
  refine ⟨M.k, M.m, M.dim, M.base, M.top, M.stratified, M.dim_eq, M.nonempty_base,
    fun i => ⟨?_, M.isLocallyConical i⟩, hM⟩
  have h1 := Finset.single_le_sum (f := fun i => M.dim i + 1) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)
  have := M.dim_eq
  omega

/-- A larger system permits more spaces. -/
theorem isLocallyConicalWith_mono {X : Type u} [TopologicalSpace X] {n : ℕ}
    {U U' : Set (ConicalModel.{u} n)} (hU : U ⊆ U') {S : StratifiedSpace X n}
    (h : S.IsLocallyConicalWith U) : S.IsLocallyConicalWith U' := fun x =>
  (h x).imp fun _ hM => ⟨insert_subset_insert hU hM.1, hM.2⟩

/-- With no local model besides `ℝⁿ` there is no point in the filtration below `n`. -/
theorem skeleton_eq_empty_of_with_empty {X : Type u} [TopologicalSpace X] {n : ℕ}
    (S : StratifiedSpace X n) (h : S.IsLocallyConicalWith ∅) (j : ℕ) (hj : j < n) :
    S.skeleton j = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨M, hM, V, -, hxV, e, hfilt, -⟩ := h x
  obtain rfl : M = ConicalModel.euclidean n := hM.resolve_right (notMem_empty M)
  obtain ⟨d, hd, -⟩ := (hfilt j ⟨x, hxV⟩).1 hx
  change n + _ ≤ j at hd
  omega

/-- A map that is affine and injective in the coordinate given by an open embedding into the
line is smooth, with injective differential. -/
theorem smooth_of_affine_in_chart {Q : Type*} [TopologicalSpace Q] [Nonempty Q]
    {f : Q → EuclideanSpace ℝ (Fin 1)} (hf : Topology.IsOpenEmbedding f) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → Q) (z : E)
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hL : Function.Injective L)
    (b : EuclideanSpace ℝ (Fin 1)) (hg : ∀ᶠ w in 𝓝 z, f (g w) = L w + b) :
    letI := hf.singletonChartedSpace
    ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ g z ∧ Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 1) g z) := by
  letI := hf.singletonChartedSpace
  haveI := hf.isManifold_singleton (I := 𝓡 1) (n := ∞)
  show ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ g z ∧ _
  have heq : f ∘ g =ᶠ[𝓝 z] fun w => L w + b := hg
  have hLb : ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ (fun w => L w + b) z :=
    (L.contDiff.add contDiff_const).contMDiff.contMDiffAt
  have hcomp : ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ (f ∘ g) z := hLb.congr_of_eventuallyEq heq
  have hg' : ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ g z :=
    contMDiffAt_iff_target.2 ⟨hf.isInducing.continuousAt_iff.2 hcomp.continuousAt, hcomp⟩
  refine ⟨hg', fun a a' h => hL ?_⟩
  have hd : MDifferentiableAt (𝓡 1) (𝓡 1) f (g z) :=
    ((contMDiff_isOpenEmbedding (I := 𝓡 1) (n := ∞) hf) (g z)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp z hd (hg'.mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq, mfderiv_eq_fderiv, fderiv_add_const, L.fderiv] at h2
  have e : ∀ v : E, L v = mfderiv (𝓡 1) (𝓡 1) f (g z) (mfderiv 𝓘(ℝ, E) (𝓡 1) g z v) :=
    fun v => DFunLike.congr_fun h2 v
  exact (e a).trans ((congrArg _ h).trans (e a').symm)

section Discrete

/-- The charts of a discrete space as a manifold of dimension zero. -/
def discreteCharts (Q : Type u) [TopologicalSpace Q] [DiscreteTopology Q] :
    Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Q, (letI := c; IsManifold (𝓡 0) ∞ Q) := by
  have hemb : ∀ q : Q,
      Topology.IsOpenEmbedding (fun _ : EuclideanSpace ℝ (Fin 0) => q) := fun q =>
    .of_continuous_injective_isOpenMap continuous_const
      (fun a b _ => Subsingleton.elim a b) fun s _ => isOpen_discrete _
  letI c : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Q :=
    { atlas := range fun q => ((hemb q).toOpenPartialHomeomorph _).symm
      chartAt := fun q => ((hemb q).toOpenPartialHomeomorph _).symm
      mem_chart_source := fun q => by simp
      chart_mem_atlas := fun q => mem_range_self q }
  exact ⟨c, isManifold_of_contDiffOn _ ∞ _ fun _ _ _ _ => contDiff_of_subsingleton.contDiffOn⟩

/-- The `r` points, as a stratified space of dimension zero. -/
def finStratified (r : ℕ) : StratifiedSpace (Fin r) 0 where
  skeleton _ := univ
  isClosed_skeleton _ := isClosed_univ
  monotone_skeleton := monotone_const
  skeleton_dim := rfl
  chartedSpace
    | 0 => (discreteCharts _).1
    | k + 1 =>
      haveI : IsEmpty (Set.filtrationStratum (fun _ => (univ : Set (Fin r))) (k + 1)) :=
        isEmpty_coe_sort.2 (Set.sdiff_self)
      ChartedSpace.empty _ _
  isManifold
    | 0 => (discreteCharts _).2
    | k + 1 =>
      haveI : IsEmpty (Set.filtrationStratum (fun _ => (univ : Set (Fin r))) (k + 1)) :=
        isEmpty_coe_sort.2 (Set.sdiff_self)
      letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 1)))
        (Set.filtrationStratum (fun _ => (univ : Set (Fin r))) (k + 1)) := ChartedSpace.empty _ _
      IsManifold.empty _

/-- A map between spaces of dimension zero is smooth with injective differential. -/
theorem smooth_of_dim_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) Q]
    (g : E → Q) (z : E) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 0) ∞ g z ∧ Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 0) g z) := by
  have hg : g = fun _ => g z := funext fun w => congrArg g (Subsingleton.elim w z)
  refine ⟨hg ▸ contMDiffAt_const, fun a b _ => ?_⟩
  exact (inferInstance : Subsingleton E).elim a b

theorem smooth_of_dim_zero' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]
    {X : Type*} [TopologicalSpace X] {n : ℕ} (S : StratifiedSpace X n) {J : ℕ} (hJ : J = 0)
    (g : E → Set.filtrationStratum S.skeleton J) (z : E) :
    letI := S.chartedSpace J
    ContMDiffAt 𝓘(ℝ, E) (𝓡 J) ∞ g z ∧ Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 J) g z) := by
  subst hJ
  letI := S.chartedSpace 0
  exact smooth_of_dim_zero g z

/-- A stratified space of dimension zero has only the model `ℝ⁰`: its points are isolated. -/
theorem isLocallyConicalWith_of_dim_zero {X : Type} [TopologicalSpace X] (S : StratifiedSpace X 0) :
    S.IsLocallyConicalWith ∅ := by
  intro x
  have hd : DiscreteTopology (Set.filtrationStratum S.skeleton 0) :=
    letI := S.chartedSpace 0
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  have hs : Set.filtrationStratum S.skeleton 0 = univ := S.skeleton_dim
  have hxs : x ∈ Set.filtrationStratum S.skeleton 0 := hs.symm ▸ mem_univ x
  have hx : IsOpen ({x} : Set X) := by
    have ho : IsOpen (Set.filtrationStratum S.skeleton 0) := hs.symm ▸ isOpen_univ
    have h1 := ho.isOpenMap_subtype_val _ (isOpen_discrete
      ({⟨x, hxs⟩} : Set (Set.filtrationStratum S.skeleton 0)))
    rwa [image_singleton] at h1
  refine ⟨ConicalModel.euclidean 0, mem_insert _ _, {x}, hx, rfl,
    { toFun := fun _ => (0, fun i => i.elim0)
      invFun := fun _ => ⟨x, rfl⟩
      left_inv := fun v => Subtype.ext v.2.symm
      right_inv := fun z => Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }, fun j v => ?_, fun (d : Fin 0 → ℕ) c z _ => ?_⟩
  · refine iff_of_true (S.monotone_skeleton (Nat.zero_le j) (S.skeleton_dim.symm ▸ mem_univ _))
      ⟨fun i => i.elim0, (by simp : 0 + ∑ i : Fin 0, (i.elim0 : ℕ) ≤ j), fun i => i.elim0⟩
  · show ∃ g : (Fin 0 → ℝ) × (∀ i : Fin 0, Fin (d i) → ℝ) →
      Set.filtrationStratum S.skeleton (0 + ∑ i : Fin 0, d i), _
    have hJ : 0 + ∑ i : Fin 0, d i = 0 := by simp
    refine ⟨fun _ => ⟨x, by rw [hJ]; exact hxs⟩, Eventually.of_forall fun _ => rfl, ?_⟩
    exact smooth_of_dim_zero' (E := (Fin 0 → ℝ) × (∀ i : Fin 0, Fin (d i) → ℝ)) S hJ _ z

/-- A stratified space of dimension zero is locally conical. -/
theorem isLocallyConical_of_dim_zero {X : Type} [TopologicalSpace X] (S : StratifiedSpace X 0) :
    S.IsLocallyConical :=
  isLocallyConical_of_with (isLocallyConicalWith_of_dim_zero S)

/-- The model `ℝⁿ` is always permitted: the point is conical with respect to the empty system. -/
theorem exists_nonempty_with_empty : ∃ (X : Type) (_ : TopologicalSpace X)
    (S : StratifiedSpace X 0), Nonempty X ∧ S.IsLocallyConicalWith ∅ :=
  ⟨Fin 1, inferInstance, finStratified 1, ⟨0⟩, isLocallyConicalWith_of_dim_zero _⟩

theorem isLocallyConical_finStratified (r : ℕ) : (finStratified r).IsLocallyConical :=
  isLocallyConical_of_dim_zero _

end Discrete

section Cone

variable (r : ℕ)

/-- The vertex and the whole cone. -/
def coneSkel (j : ℕ) : Set (PointedOpenCone (Fin r)) := if j = 0 then {apex} else univ

theorem coneSkel_zero : coneSkel r 0 = {apex} := if_pos rfl

theorem coneSkel_succ (j : ℕ) : coneSkel r (j + 1) = univ := if_neg j.succ_ne_zero

theorem mem_stratum_one {z : PointedOpenCone (Fin r)} :
    z ∈ Set.filtrationStratum (coneSkel r) 1 ↔ z ≠ apex := by
  show z ∈ coneSkel r 1 \ coneSkel r 0 ↔ _
  simp [coneSkel_zero, coneSkel_succ]

theorem isEmpty_stratum (k : ℕ) : IsEmpty (Set.filtrationStratum (coneSkel r) (k + 2)) :=
  isEmpty_coe_sort.2 (by
    show coneSkel r (k + 2) \ coneSkel r (k + 1) = ∅
    rw [coneSkel_succ, coneSkel_succ]; exact Set.sdiff_self)

/-- A point of the cone over its index and height. -/
def toStratum (p : Fin r × Ioo (0 : ℝ) 1) : Set.filtrationStratum (coneSkel r) 1 :=
  ⟨conePt p.1 p.2 p.2.2, (mem_stratum_one r).2 (conePt_ne_apex _ _ _)⟩

theorem isOpenEmbedding_toStratum : Topology.IsOpenEmbedding (toStratum r) := by
  refine .of_continuous_injective_isOpenMap ?_ (fun p q h => ?_) fun W hW => ?_
  · exact Continuous.subtype_mk (continuous_quotient_mk'.comp (continuous_inr.comp
      (continuous_fst.prodMk (Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_snd) _)))) _
  · obtain ⟨h1, h2⟩ := conePt_inj (h := p.2.2) (h' := q.2.2) (congrArg Subtype.val h)
    exact Prod.ext h1 (Subtype.ext h2)
  · refine ⟨(fun p => (toStratum r p : PointedOpenCone (Fin r))) '' W, ?_, ?_⟩
    · have hpre : IsOpen ((fun p : Fin r × Ioo (0 : ℝ) 1 =>
          ((p.1, ⟨p.2, p.2.2.1.le, p.2.2.2⟩) : Fin r × Ico (0 : ℝ) 1)) '' W) :=
        (IsOpenMap.id.prodMap ((IsOpen.isOpenEmbedding_subtypeVal
          isOpen_Ioo).isOpenMap.codRestrict fun t : Ioo (0 : ℝ) 1 =>
            (⟨t.2.1.le, t.2.2⟩ : (t : ℝ) ∈ Ico (0 : ℝ) 1))) W hW
      show IsOpen (Quotient.mk (PointedOpenCone.setoid (Fin r)) ⁻¹' _)
      rw [isOpen_sum_iff]
      refine ⟨isOpen_discrete _, ?_⟩
      convert hpre using 1
      ext ⟨i, t⟩
      constructor
      · rintro ⟨p, hp, he⟩
        rcases Quotient.exact he with e | ⟨e, -⟩
        · exact ⟨p, hp, Sum.inr_injective e⟩
        · exact absurd e p.2.2.1.ne'
      · rintro ⟨p, hp, he⟩
        exact ⟨p, hp, congrArg (fun a => Quotient.mk _ (Sum.inr a)) he⟩
    · exact Subtype.val_injective.image_injective.eq_iff.1 (by
        rw [image_preimage_eq_inter_range, image_image]
        exact inter_eq_self_of_subset_left (fun _ ⟨p, _, h⟩ => h ▸ ⟨toStratum r p, rfl⟩))

theorem surjective_toStratum : Function.Surjective (toStratum r) := fun z => by
  obtain h | ⟨p, t, h, hz⟩ := eq_apex_or_conePt z.1
  · exact absurd h ((mem_stratum_one r).1 z.2)
  · exact ⟨(p, ⟨t, h⟩), Subtype.ext hz.symm⟩

/-- The edges side by side on the line. -/
def sideBySide (p : Fin r × Ioo (0 : ℝ) 1) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => 2 * (p.1 : ℝ) + p.2

theorem isOpenEmbedding_sideBySide : Topology.IsOpenEmbedding (sideBySide r) := by
  let L : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph
  refine L.isOpenEmbedding.comp (g := L) (f := fun p : Fin r × Ioo (0 : ℝ) 1 =>
    2 * (p.1 : ℝ) + p.2) (.of_continuous_injective_isOpenMap ?_ (fun p q h => ?_) fun W hW => ?_)
  · exact ((continuous_of_discreteTopology (f := fun i : Fin r => 2 * (i : ℝ))).comp
      continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  · have h1 := p.2.2.1; have h2 := p.2.2.2; have h3 := q.2.2.1; have h4 := q.2.2.2
    have hi : (p.1 : ℕ) = (q.1 : ℕ) := by
      rcases lt_trichotomy (p.1 : ℕ) (q.1 : ℕ) with hlt | heq | hgt
      · have hlt' : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast hlt
        linarith
      · exact heq
      · have hgt' : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast hgt
        linarith
    refine Prod.ext (Fin.ext hi) (Subtype.ext ?_)
    rw [hi] at h
    linarith
  · have : (fun p : Fin r × Ioo (0 : ℝ) 1 => 2 * (p.1 : ℝ) + p.2) '' W =
        ⋃ i : Fin r, (fun t : Ioo (0 : ℝ) 1 => 2 * (i : ℝ) + t) '' (Prod.mk i ⁻¹' W) := by
      ext y
      simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage, Prod.exists]
    rw [this]
    exact isOpen_iUnion fun i => ((Homeomorph.addLeft (2 * (i : ℝ))).isOpenMap.comp
      (IsOpen.isOpenMap_subtype_val isOpen_Ioo)) _ (hW.preimage (Continuous.prodMk_right i))

/-- The one chart of the edges. -/
def edgeChart (z : Set.filtrationStratum (coneSkel r) 1) : EuclideanSpace ℝ (Fin 1) :=
  sideBySide r (((isOpenEmbedding_toStratum r).isEmbedding.toHomeomorphOfSurjective
    (surjective_toStratum r)).symm z)

theorem edgeChart_toStratum (p : Fin r × Ioo (0 : ℝ) 1) :
    edgeChart r (toStratum r p) = sideBySide r p :=
  congrArg (sideBySide r) (Homeomorph.symm_apply_apply _ p)

theorem isOpenEmbedding_edgeChart : Topology.IsOpenEmbedding (edgeChart r) :=
  (isOpenEmbedding_sideBySide r).comp (Homeomorph.isOpenEmbedding _)

variable [NeZero r]

theorem nonempty_stratum_one : Nonempty (Set.filtrationStratum (coneSkel r) 1) :=
  ⟨toStratum r (0, ⟨1 / 2, by norm_num, by norm_num⟩)⟩

/-- The strata of the cone as manifolds. -/
def coneCharts (k : ℕ) : Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k))
    (Set.filtrationStratum (coneSkel r) k),
      (letI := c; IsManifold (𝓡 k) ∞ (Set.filtrationStratum (coneSkel r) k)) :=
  match k with
  | 0 =>
    haveI : DiscreteTopology (Set.filtrationStratum (coneSkel r) 0) :=
      haveI : Subsingleton (Set.filtrationStratum (coneSkel r) 0) :=
        (Set.subsingleton_coe _).2 (by
          show (coneSkel r 0).Subsingleton
          rw [coneSkel_zero]; exact Set.subsingleton_singleton)
      inferInstance
    discreteCharts _
  | 1 =>
    haveI := nonempty_stratum_one r
    ⟨(isOpenEmbedding_edgeChart r).singletonChartedSpace,
      (isOpenEmbedding_edgeChart r).isManifold_singleton⟩
  | k + 2 =>
    haveI := isEmpty_stratum r k
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 2)))
      (Set.filtrationStratum (coneSkel r) (k + 2)) := ChartedSpace.empty _ _
    ⟨inferInstance, IsManifold.empty _⟩

/-- The open cone on `r` points as a stratified space of dimension one. -/
def coneSpace : StratifiedSpace (PointedOpenCone (Fin r)) 1 where
  skeleton := coneSkel r
  isClosed_skeleton j := by
    unfold coneSkel; split_ifs
    · refine isOpen_compl_iff.1 ?_
      show IsOpen (Quotient.mk (PointedOpenCone.setoid (Fin r)) ⁻¹' _)
      rw [isOpen_sum_iff]
      refine ⟨isOpen_discrete _, ?_⟩
      convert isOpen_univ.prod ((isOpen_Ioi (a := (0 : ℝ))).preimage
        (continuous_subtype_val (p := fun t => t ∈ Ico (0 : ℝ) 1))) using 1
      ext ⟨i, t⟩
      simp only [Set.mem_preimage, Set.mem_prod,
        Set.mem_univ, true_and, Set.mem_Ioi]
      constructor
      · intro h
        exact lt_of_le_of_ne t.2.1 fun e => h (Quotient.sound (Or.inr ⟨e.symm, trivial⟩))
      · exact fun h => conePt_ne_apex i t ⟨h, t.2.2⟩
    · exact isClosed_univ
  monotone_skeleton i j h := by
    unfold coneSkel
    split_ifs <;> simp_all
  skeleton_dim := coneSkel_succ r 0
  chartedSpace k := (coneCharts r k).1
  isManifold k := (coneCharts r k).2

theorem smooth_of_dim_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ}
    (hJ : J = 1) (g : E → Set.filtrationStratum (coneSkel r) J) (z : E)
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hL : Function.Injective L)
    (b : EuclideanSpace ℝ (Fin 1))
    (hg : ∀ᶠ w in 𝓝 z, edgeChart r ⟨g w, hJ ▸ (g w).2⟩ = L w + b) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin J)) (Set.filtrationStratum (coneSkel r) J) :=
      (coneSpace r).chartedSpace J
    ContMDiffAt 𝓘(ℝ, E) (𝓡 J) ∞ g z ∧ Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 J) g z) := by
  subst hJ
  haveI := nonempty_stratum_one r
  exact smooth_of_affine_in_chart (isOpenEmbedding_edgeChart r) g z L hL b hg

/-- The single model `CPᵣ`, `Pᵣ` the `r` points. -/
def coneModel : ConicalModel.{0} 1 where
  k := 0
  m := 1
  dim _ := 0
  base _ := Fin r
  stratified _ := finStratified r
  nonempty_base _ := ⟨0⟩
  isLocallyConical _ := isLocallyConical_finStratified r
  dim_eq := rfl

theorem hasProductConeNhdAt_coneSpace (x : PointedOpenCone (Fin r)) :
    (coneSpace r).HasProductConeNhdAt x 0 (dim := fun _ : Fin 1 => 0)
      (P := fun _ : Fin 1 => Fin r) (fun _ => finStratified r) := by
  refine ⟨univ, isOpen_univ, mem_univ x, ?_⟩
  let e : (univ : Set (PointedOpenCone (Fin r))) ≃ₜ
      (Fin 0 → ℝ) × (Fin 1 → PointedOpenCone (Fin r)) :=
    { toFun := fun v => (0, fun _ => v)
      invFun := fun w => ⟨w.2 0, mem_univ _⟩
      left_inv := fun v => rfl
      right_inv := fun w => Prod.ext (Subsingleton.elim _ _)
        (funext fun i => congrArg w.2 (Subsingleton.elim 0 i))
      continuous_toFun := continuous_const.prodMk (continuous_pi fun _ => continuous_subtype_val)
      continuous_invFun := ((continuous_apply 0).comp continuous_snd).subtype_mk _ }
  refine ⟨e, fun j v => ?_, fun (d : Fin 1 → ℕ) c z hz => ?_⟩
  · constructor
    · intro hv
      refine ⟨fun _ => j, (by simp : 0 + ∑ _i : Fin 1, j ≤ j), fun i => ?_⟩
      rcases eq_apex_or_conePt (v : PointedOpenCone (Fin r)) with h | ⟨p, t, ht, h⟩
      · show (v : PointedOpenCone (Fin r)) ∈
          PointedOpenCone.skeleton (fun _ => (univ : Set (Fin r))) j
        rw [h]; exact ⟨Sum.inl (), trivial, rfl⟩
      · show (v : PointedOpenCone (Fin r)) ∈
          PointedOpenCone.skeleton (fun _ => (univ : Set (Fin r))) j
        rcases j with _ | j
        · rw [show (coneSpace r).skeleton 0 = {apex} from coneSkel_zero r] at hv
          exact absurd (h ▸ hv) (conePt_ne_apex p t ht)
        · rw [h, conePt_mem_skeleton_iff]
          exact ⟨j, rfl, mem_univ _⟩
    · rintro ⟨d', hd', hd''⟩
      rcases j with _ | j
      · show (v : PointedOpenCone (Fin r)) ∈ coneSkel r 0
        rw [coneSkel_zero]
        change 0 + ∑ i : Fin 1, d' i ≤ 0 at hd'
        have h0 : d' (0 : Fin 1) = 0 := by
          rw [Fin.sum_univ_one] at hd'
          omega
        rcases eq_apex_or_conePt (v : PointedOpenCone (Fin r)) with h | ⟨p, t, ht, h⟩
        · exact h
        · have h' : (v : PointedOpenCone (Fin r)) ∈
              PointedOpenCone.skeleton (fun _ => (univ : Set (Fin r))) (d' (0 : Fin 1)) := hd'' (0 : Fin 1)
          rw [h, conePt_mem_skeleton_iff, h0] at h'
          obtain ⟨i, hi, -⟩ := h'
          omega
      · show (v : PointedOpenCone (Fin r)) ∈ coneSkel r (j + 1)
        rw [coneSkel_succ]; exact mem_univ _
  · obtain ⟨a, rfl⟩ : ∃ a, d = fun _ => a :=
      ⟨d 0, funext fun i => congrArg d (Subsingleton.elim i 0)⟩
    show ∃ g : (Fin 0 → ℝ) × (Fin 1 → Fin a → ℝ) →
      Set.filtrationStratum (coneSkel r) (0 + ∑ _i : Fin 1, a), _
    rcases a with _ | a
    · refine ⟨fun _ => ⟨apex, by simp [Set.filtrationStratum, coneSkel_zero]⟩,
        Eventually.of_forall fun w => rfl, ?_⟩
      exact smooth_of_dim_zero' (coneSpace r) (by simp) _ z
    · rcases a with _ | a
      · obtain ⟨hz0, -⟩ := hz (0 : Fin 1)
        have hJ : (0 + ∑ _i : Fin 1, (0 + 1)) = 1 := by simp
        let c0 : Fin r := ((c (0 : Fin 1) 0 rfl : _) : Fin r)
        let g : (Fin 0 → ℝ) × (Fin 1 → Fin 1 → ℝ) →
            Set.filtrationStratum (coneSkel r) (0 + ∑ _i : Fin 1, (0 + 1)) := fun w =>
          if h : w.2 0 0 ∈ Ioo (0 : ℝ) 1 then ⟨conePt c0 _ h, by
            rw [hJ]; exact (mem_stratum_one r).2 (conePt_ne_apex _ _ _)⟩
          else ⟨conePt c0 _ hz0, by
            rw [hJ]; exact (mem_stratum_one r).2 (conePt_ne_apex _ _ _)⟩
        have hnear : ∀ᶠ w in 𝓝 z, w.2 0 0 ∈ Ioo (0 : ℝ) 1 :=
          ((continuous_apply 0).comp ((continuous_apply 0).comp continuous_snd)).continuousAt
            (isOpen_Ioo.mem_nhds hz0)
        have hchart : ∀ w : Fin 1 → ℝ, ∀ q : Set.filtrationStratum (finStratified r).skeleton 0,
            letI := (finStratified r).chartedSpace 0
            ((chartAt (EuclideanSpace ℝ (Fin 0)) q).symm (WithLp.toLp 2 (Fin.tail w))) = q := by
          intro w q
          letI := (finStratified r).chartedSpace 0
          rw [Subsingleton.elim (WithLp.toLp 2 (Fin.tail w))
            (chartAt (EuclideanSpace ℝ (Fin 0)) q q)]
          exact (chartAt (EuclideanSpace ℝ (Fin 0)) q).left_inv (mem_chart_source _ q)
        refine ⟨g, ?_, ?_⟩
        · filter_upwards [hnear] with w hw
          show (g w : PointedOpenCone (Fin r)) = stratumParam _ 1 (c (0 : Fin 1)) (w.2 0)
          simp only [g, dif_pos hw, stratumParam, hchart]
          exact (dif_pos hw).symm
        · refine smooth_of_dim_one r hJ g z
            (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap).comp
              ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
                (ContinuousLinearMap.snd ℝ _ _))) (fun w w' h => ?_)
            (WithLp.toLp 2 fun _ => 2 * (c0 : ℝ)) ?_
          · refine Prod.ext (Subsingleton.elim _ _) (funext fun i => ?_)
            rw [Subsingleton.elim i 0]
            exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.injective h
          · filter_upwards [hnear] with w hw
            have : (⟨g w, (congrArg (Set.filtrationStratum (coneSkel r)) hJ).subset (g w).2⟩ :
                Set.filtrationStratum (coneSkel r) 1) =
                toStratum r (c0, ⟨w.2 0 0, hw⟩) :=
              Subtype.ext (by simp only [g, dif_pos hw]; rfl)
            rw [this, edgeChart_toStratum]
            ext i
            rw [Subsingleton.elim i 0]
            simp [sideBySide, add_comm]
      · exact ((c (0 : Fin 1) (a + 1) rfl).2.2 (mem_univ _)).elim

theorem isLocallyConicalWith_coneSpace : (coneSpace r).IsLocallyConicalWith {coneModel r} :=
  fun x => ⟨coneModel r, mem_insert_of_mem _ rfl, hasProductConeNhdAt_coneSpace r x⟩

/-- The cone on three points, with a trivalent vertex, is locally conical. -/
theorem isLocallyConical_coneSpace : (coneSpace r).IsLocallyConical :=
  isLocallyConical_of_with (isLocallyConicalWith_coneSpace r)

/-- The vertex of a cone is not modelled on the line alone. -/
theorem not_isLocallyConicalWith_empty_coneSpace : ¬ (coneSpace r).IsLocallyConicalWith ∅ :=
  fun h => by
    have h0 := skeleton_eq_empty_of_with_empty _ h 0 one_pos
    rw [show (coneSpace r).skeleton 0 = {apex} from coneSkel_zero r] at h0
    exact singleton_ne_empty _ h0

end Cone

/-- The models of a chambering foam along an edge and at a corner: `ℝ × C₃`, with a Euclidean
factor and a cone, and `C₁ × C₁`, with two cones, are models of dimension `2`. -/
theorem exists_conicalModel_prod :
    (∃ M : ConicalModel.{0} 2, M.k = 1 ∧ M.m = 1 ∧ ∀ i, M.base i = Fin 3) ∧
      ∃ M : ConicalModel.{0} 2, M.k = 0 ∧ M.m = 2 ∧ ∀ i, M.base i = Fin 1 :=
  ⟨⟨{ k := 1, m := 1, dim := fun _ => 0, base := fun _ => Fin 3
      stratified := fun _ => finStratified 3
      nonempty_base := fun _ => inferInstance
      isLocallyConical := fun _ => isLocallyConical_finStratified 3
      dim_eq := by simp }, rfl, rfl, fun _ => rfl⟩,
    ⟨{ k := 0, m := 2, dim := fun _ => 0, base := fun _ => Fin 1
       stratified := fun _ => finStratified 1
       nonempty_base := fun _ => inferInstance
       isLocallyConical := fun _ => isLocallyConical_finStratified 1
       dim_eq := by simp }, rfl, rfl, fun _ => rfl⟩⟩

/-- `C₃` is a locally conical space that is not locally conical with respect to `ℝ` alone. -/
theorem exists_locallyConical_trivalent :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : StratifiedSpace X 1),
      S.IsLocallyConical ∧ (S.skeleton 0).Nonempty ∧
        (∃ M, S.IsLocallyConicalWith {M}) ∧ ¬ S.IsLocallyConicalWith ∅ :=
  ⟨_, inferInstance, coneSpace 3, isLocallyConical_coneSpace 3,
    ⟨apex, by rw [show (coneSpace 3).skeleton 0 = {apex} from coneSkel_zero 3]; rfl⟩,
    ⟨_, isLocallyConicalWith_coneSpace 3⟩, not_isLocallyConicalWith_empty_coneSpace 3⟩

section Line

/-- The line with no singular points. -/
def lineSkel (j : ℕ) : Set ℝ := if j = 0 then ∅ else univ

theorem lineSkel_succ (j : ℕ) : lineSkel (j + 1) = univ := if_neg j.succ_ne_zero

theorem lineSkel_one_eq : Set.filtrationStratum lineSkel 1 = univ := by
  show lineSkel 1 \ lineSkel 0 = univ
  simp [lineSkel]

theorem isEmpty_lineStratum_zero : IsEmpty (Set.filtrationStratum lineSkel 0) :=
  isEmpty_coe_sort.2 (show lineSkel 0 = ∅ from if_pos rfl)

theorem isEmpty_lineStratum (k : ℕ) : IsEmpty (Set.filtrationStratum lineSkel (k + 2)) :=
  isEmpty_coe_sort.2 (by
    show lineSkel (k + 2) \ lineSkel (k + 1) = ∅
    rw [lineSkel_succ, lineSkel_succ]; exact Set.sdiff_self)

/-- The coordinate of the line. -/
def lineChart (z : Set.filtrationStratum lineSkel 1) : EuclideanSpace ℝ (Fin 1) :=
  ((Homeomorph.setCongr lineSkel_one_eq).trans ((Homeomorph.Set.univ ℝ).trans
    ((Homeomorph.funUnique (Fin 1) ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toHomeomorph))) z

theorem isOpenEmbedding_lineChart : Topology.IsOpenEmbedding lineChart :=
  Homeomorph.isOpenEmbedding _

theorem nonempty_lineStratum : Nonempty (Set.filtrationStratum lineSkel 1) :=
  ⟨⟨0, by rw [lineSkel_one_eq]; exact mem_univ _⟩⟩

/-- The strata of the line as manifolds. -/
def lineCharts (k : ℕ) : Σ' c : ChartedSpace (EuclideanSpace ℝ (Fin k))
    (Set.filtrationStratum lineSkel k),
      (letI := c; IsManifold (𝓡 k) ∞ (Set.filtrationStratum lineSkel k)) :=
  match k with
  | 0 =>
    haveI := isEmpty_lineStratum_zero
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 0)) (Set.filtrationStratum lineSkel 0) :=
      ChartedSpace.empty _ _
    ⟨inferInstance, IsManifold.empty _⟩
  | 1 =>
    haveI := nonempty_lineStratum
    ⟨isOpenEmbedding_lineChart.singletonChartedSpace,
      isOpenEmbedding_lineChart.isManifold_singleton⟩
  | k + 2 =>
    haveI := isEmpty_lineStratum k
    letI : ChartedSpace (EuclideanSpace ℝ (Fin (k + 2)))
      (Set.filtrationStratum lineSkel (k + 2)) := ChartedSpace.empty _ _
    ⟨inferInstance, IsManifold.empty _⟩

/-- The line as a stratified space of dimension one. -/
def lineSpace : StratifiedSpace ℝ 1 where
  skeleton := lineSkel
  isClosed_skeleton j := by unfold lineSkel; split_ifs <;> simp
  monotone_skeleton i j h := by unfold lineSkel; split_ifs <;> simp_all
  skeleton_dim := lineSkel_succ 0
  chartedSpace k := (lineCharts k).1
  isManifold k := (lineCharts k).2

theorem smooth_of_affine_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ℕ}
    (hJ : J = 1) (g : E → Set.filtrationStratum lineSkel J) (z : E)
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin 1)) (hL : Function.Injective L)
    (b : EuclideanSpace ℝ (Fin 1))
    (hg : ∀ᶠ w in 𝓝 z, lineChart ⟨g w, hJ ▸ (g w).2⟩ = L w + b) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin J)) (Set.filtrationStratum lineSkel J) :=
      lineSpace.chartedSpace J
    ContMDiffAt 𝓘(ℝ, E) (𝓡 J) ∞ g z ∧ Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 J) g z) := by
  subst hJ
  haveI := nonempty_lineStratum
  exact smooth_of_affine_in_chart isOpenEmbedding_lineChart g z L hL b hg

/-- The coordinate of the line as an isomorphism with the model `ℝ¹`. -/
def lineIso : (univ : Set ℝ) ≃ₜ (Fin 1 → ℝ) ×
    (∀ i, PointedOpenCone ((ConicalModel.euclidean.{0} 1).base i)) :=
  haveI : IsEmpty (Fin (ConicalModel.euclidean.{0} 1).m) := Fin.isEmpty
  ((Homeomorph.Set.univ ℝ).trans (Homeomorph.funUnique (Fin 1) ℝ).symm).trans
    (Homeomorph.prodUnique _ _).symm

/-- The line is locally conical with respect to the empty system: every point has the model
`ℝ¹`, a Euclidean factor and no cone. -/
theorem isLocallyConicalWith_empty_lineSpace : lineSpace.IsLocallyConicalWith ∅ := by
  refine fun x => ⟨_, mem_insert _ _, univ, isOpen_univ, mem_univ x, lineIso, fun j v => ?_,
    fun d c z _ => ?_⟩
  · show (v : ℝ) ∈ lineSkel j ↔ ∃ d : Fin 0 → ℕ, 1 + ∑ i, d i ≤ j ∧ _
    rcases j with _ | j
    · simp [lineSkel]
    · rw [lineSkel_succ]
      exact iff_of_true (mem_univ _) ⟨fun i => i.elim0, by simp, fun i => i.elim0⟩
  · change Fin 0 → ℕ at d
    show ∃ g : (Fin 1 → ℝ) × (∀ i : Fin 0, Fin (d i) → ℝ) →
      Set.filtrationStratum lineSkel (1 + ∑ i, d i), _
    have hJ : 1 + ∑ i, d i = 1 := by simp
    refine ⟨fun w => ⟨w.1 0, by
      show w.1 0 ∈ Set.filtrationStratum lineSkel _
      rw [hJ, lineSkel_one_eq]; exact mem_univ _⟩, Eventually.of_forall fun w => rfl, ?_⟩
    refine smooth_of_affine_line (E := (Fin 1 → ℝ) × (∀ i : Fin 0, Fin (d i) → ℝ)) hJ _ z
      (((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap).comp
        ((ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) _))) (fun w w' h => ?_) 0
      (Eventually.of_forall fun w => ?_)
    · refine Prod.ext (funext fun i => ?_) (funext fun i => i.elim0)
      rw [Subsingleton.elim i 0]
      exact congr_fun ((EuclideanSpace.equiv (Fin 1) ℝ).symm.injective h) 0
    · rw [add_zero]
      ext i
      rfl

/-- The line is locally conical. -/
theorem isLocallyConical_lineSpace : lineSpace.IsLocallyConical :=
  isLocallyConical_of_with isLocallyConicalWith_empty_lineSpace

theorem surjective_cube : Function.Surjective fun t : ℝ => t ^ 3 := by
  refine Continuous.surjective (by fun_prop) (tendsto_pow_atTop (by norm_num)) ?_
  have h := tendsto_neg_atTop_atBot.comp
    ((tendsto_pow_atTop (α := ℝ) (by norm_num : 3 ≠ 0)).comp tendsto_neg_atBot_atTop)
  exact h.congr fun t => by simp only [Function.comp]; ring

/-- The homeomorphism whose inverse is `t ↦ t³`. -/
def cubeRoot : (univ : Set ℝ) ≃ₜ (Fin 1 → ℝ) × (Fin 0 → PointedOpenCone PEmpty.{1}) :=
  ((Homeomorph.Set.univ ℝ).trans
    (((Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).orderIsoOfSurjective _
      surjective_cube).toHomeomorph.symm.trans (Homeomorph.funUnique (Fin 1) ℝ).symm)).trans
    (Homeomorph.prodUnique (Fin 1 → ℝ) (Fin 0 → PointedOpenCone PEmpty.{1})).symm

theorem not_injective_mfderiv_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {J : ℕ} (hJ : J = 1) (g : E → Set.filtrationStratum lineSkel J) (z : E)
    (ℓ : E →L[ℝ] ℝ) (hz : ℓ z = 0) (hg : ∀ᶠ w in 𝓝 z, (g w : ℝ) = ℓ w ^ 3) :
    letI : ChartedSpace (EuclideanSpace ℝ (Fin J)) (Set.filtrationStratum lineSkel J) :=
      lineSpace.chartedSpace J
    ContMDiffAt 𝓘(ℝ, E) (𝓡 J) ∞ g z →
      ¬ Function.Injective (mfderiv 𝓘(ℝ, E) (𝓡 J) g z) := by
  subst hJ
  haveI := nonempty_lineStratum
  letI := isOpenEmbedding_lineChart.singletonChartedSpace
  show ContMDiffAt 𝓘(ℝ, E) (𝓡 1) ∞ g z → _
  intro hs hinj
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)
  have heq : lineChart ∘ g =ᶠ[𝓝 z] fun w => L (ℓ w ^ 3) := hg.mono fun w hw => by
    ext i
    show (g w : ℝ) = ℓ w ^ 3
    exact hw
  have hd : HasFDerivAt (fun w => L (ℓ w ^ 3)) (0 : E →L[ℝ] EuclideanSpace ℝ (Fin 1)) z := by
    have h := L.hasFDerivAt.comp z (HasFDerivAt.pow (ℓ.hasFDerivAt (x := z)) 3)
    rw [hz] at h
    exact h.congr_fderiv (by ext v i; simp)
  have hzero : mfderiv 𝓘(ℝ, E) (𝓡 1) g z = (0 : E →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    rw [(hs.mdifferentiableAt (by simp)).mfderiv]
    have hfd : fderiv ℝ (lineChart ∘ g) z = 0 := (hd.congr_of_eventuallyEq heq).fderiv
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id,
      fderivWithin_univ]
    exact hfd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact hv (hinj ((DFunLike.congr_fun hzero v).trans (DFunLike.congr_fun hzero 0).symm))

/-- A filtration-preserving homeomorphism with the model whose inverse is `t ↦ t³`, smooth with
zero differential at `0`, is not an isomorphism of stratified spaces. -/
theorem not_isProductConeIso_cubeRoot :
    ¬ lineSpace.IsProductConeIso 1 (dim := fun _ : Fin 0 => 0) (P := fun _ => PEmpty.{1})
      (fun i => i.elim0) cubeRoot := by
  rintro ⟨-, h⟩
  obtain ⟨g, hg, hs, hinj⟩ := h (fun _ => 0) (fun i => i.elim0) (0, fun i => i.elim0)
    fun i => i.elim0
  refine not_injective_mfderiv_cube (by simp) g _
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)) rfl
    (hg.mono fun w hw => ?_) hs hinj
  rw [hw]
  rfl

/-- The line is locally conical with respect to the empty system by its coordinate, and not by
`t ↦ t^(1/3)`: an isomorphism of stratified spaces is a diffeomorphism on each stratum, and not
merely smooth in one direction. -/
theorem isLocallyConicalWith_empty_not_cubeRoot :
    lineSpace.IsLocallyConicalWith ∅ ∧ ¬ lineSpace.IsProductConeIso 1 (dim := fun _ : Fin 0 => 0)
      (P := fun _ => PEmpty.{1}) (fun i => i.elim0) cubeRoot :=
  ⟨isLocallyConicalWith_empty_lineSpace, not_isProductConeIso_cubeRoot⟩

/-- The same homeomorphism does match the filtration of the line with that of the model. -/
theorem cubeRoot_filtration (j : ℕ) (v : (univ : Set ℝ)) :
    (v : ℝ) ∈ lineSpace.skeleton j ↔ ∃ d : Fin 0 → ℕ, 1 + ∑ i, d i ≤ j ∧
      ∀ i : Fin 0, (cubeRoot v).2 i ∈ PointedOpenCone.skeleton (fun _ => univ) (d i) := by
  show (v : ℝ) ∈ lineSkel j ↔ _
  rcases j with _ | j
  · simp [lineSkel]
  · rw [lineSkel_succ]
    exact iff_of_true (mem_univ _) ⟨fun i => i.elim0, by simp, fun i => i.elim0⟩

end Line


section PositiveBase

/-- The cone on the line, a model whose base has dimension one, is locally conical. -/
theorem isLocallyConical_openCone_line : (openCone lineSpace).IsLocallyConical :=
  isLocallyConical_openCone _ isLocallyConical_lineSpace

/-- It is locally conical with respect to the system of the one model `C(ℝ)`. -/
theorem isLocallyConicalWith_openCone_line :
    (openCone lineSpace).IsLocallyConicalWith
      {coneConicalModel lineSpace isLocallyConical_lineSpace} :=
  isLocallyConicalWith_openCone _ _

/-- There is a local model of dimension two with a base of dimension one. -/
theorem exists_model_positive_base : ∃ (M : ConicalModel.{0} 2) (i : Fin M.m), M.dim i = 1 :=
  ⟨coneConicalModel lineSpace isLocallyConical_lineSpace, ⟨0, Nat.one_pos⟩, rfl⟩

/-- The cone on `C₃`, whose base has a trivalent vertex, is locally conical. -/
theorem isLocallyConical_openCone_coneSpace : (openCone (coneSpace 3)).IsLocallyConical :=
  haveI : Nonempty (PointedOpenCone (Fin 3)) := ⟨apex⟩
  isLocallyConical_openCone _ (isLocallyConical_coneSpace 3)

theorem skeleton_one_openCone_line :
    (openCone lineSpace).skeleton 1 ⊆ (openCone lineSpace).skeleton 0 := fun v h1 => by
  rcases eq_apex_or_interiorPoint v with rfl | ⟨p, rfl⟩
  · exact apex_mem_skeleton _ _
  · obtain ⟨i, hi, hp⟩ := (interiorPoint_mem_skeleton_iff _ _ _).1 h1
    obtain rfl : i = 0 := by omega
    simp [lineSpace, lineSkel] at hp

/-- A space of dimension two whose vertices have no edge at them can be locally conical. -/
theorem exists_locallyConical_without_edges : ∃ S : StratifiedSpace (PointedOpenCone ℝ) 2,
    S.skeleton 1 ⊆ S.skeleton 0 ∧ (S.skeleton 0).Nonempty ∧ S.IsLocallyConical :=
  ⟨_, skeleton_one_openCone_line, ⟨apex, apex_mem_skeleton _ 0⟩, isLocallyConical_openCone_line⟩

/-- Such a space can be locally conical with respect to a system of one model. -/
theorem exists_locallyConicalWith_without_edges :
    ∃ (M : ConicalModel.{0} 2) (S : StratifiedSpace (PointedOpenCone ℝ) 2),
      S.skeleton 1 ⊆ S.skeleton 0 ∧ (S.skeleton 0).Nonempty ∧ S.IsLocallyConicalWith {M} :=
  ⟨_, _, skeleton_one_openCone_line, ⟨apex, apex_mem_skeleton _ 0⟩,
    isLocallyConicalWith_openCone_line⟩

/-- With bases of dimension zero only, each vertex of a space of dimension two has an edge. -/
theorem false_of_dim_zero {X : Type} [TopologicalSpace X] (S : StratifiedSpace X 2) {x : X}
    (hx0 : x ∈ S.skeleton 0) (h10 : S.skeleton 1 ⊆ S.skeleton 0) {k m : ℕ} {dim : Fin m → ℕ} {P : Fin m → Type}
    [∀ i, TopologicalSpace (P i)] (T : ∀ i, StratifiedSpace (P i) (dim i))
    (h : k + ∑ i, (dim i + 1) = 2) (h0 : ∀ i, dim i = 0) (hP : ∀ i, Nonempty (P i))
    (hx : S.HasProductConeNhdAt x k T) : False := by
  obtain ⟨V, -, hxV, e, hfilt, -⟩ := hx
  obtain ⟨d, hd, -⟩ := (hfilt 0 ⟨x, hxV⟩).1 hx0
  obtain rfl : k = 0 := by omega
  obtain rfl : m = 2 := by simpa [h0] using h
  classical
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  let z : ∀ i : Fin 2, PointedOpenCone (P i) := Function.update (fun _ => apex) 0
    (interiorPoint (Classical.arbitrary (P 0), ⟨1 / 2, ht⟩))
  let v : V := e.symm (0, z)
  have hev : (e v).2 = z := congrArg Prod.snd (e.apply_symm_apply (0, z))
  have h1 : (v : X) ∈ S.skeleton 1 := by
    refine (hfilt 1 v).2 ⟨Function.update (fun _ => 0) 0 1, by simp, fun i => ?_⟩
    rw [hev]
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [z, Function.update_self]
      refine (interiorPoint_mem_skeleton_iff _ _ _).2 ⟨0, rfl, ?_⟩
      exact (T 0).monotone_skeleton (h0 0).le ((T 0).skeleton_dim.symm ▸ mem_univ _)
    · simp only [z, Function.update_of_ne hi]
      exact apex_mem_skeleton _ _
  have h2 : (v : X) ∈ S.skeleton 0 := h10 h1
  obtain ⟨d', hd', hd''⟩ := (hfilt 0 v).1 h2
  have hz := hd'' 0
  rw [hev] at hz
  have hd0 : d' 0 = 0 := by
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (d' i)) (Finset.mem_univ (0 : Fin 2))
    omega
  simp only [z, Function.update_self, hd0, interiorPoint_mem_skeleton_iff] at hz
  obtain ⟨i, hi, -⟩ := hz
  omega

/-- No system of cones on spaces of dimension zero fits the cone on the line. -/
theorem not_isLocallyConicalWith_of_dim_zero {U : Set (ConicalModel.{0} 2)}
    (hU : ∀ M ∈ U, ∀ i, M.dim i = 0) : ¬ (openCone lineSpace).IsLocallyConicalWith U := fun h => by
  obtain ⟨M, hM, hx⟩ := h apex
  refine false_of_dim_zero _ (apex_mem_skeleton _ 0) skeleton_one_openCone_line M.stratified
    M.dim_eq (fun i => ?_) M.nonempty_base hx
  rcases hM with rfl | hM
  exacts [Fin.elim0 i, hU M hM i]

/-- A local model of dimension zero has no cone factor. -/
theorem conicalModel_zero_m (M : ConicalModel.{0} 0) : M.m = 0 := by
  by_contra h
  have := Finset.single_le_sum (f := fun i => M.dim i + 1) (fun j _ => Nat.zero_le _)
    (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero h⟩ : Fin M.m))
  have := M.dim_eq
  omega

end PositiveBase

end StratifiedSpace.LocallyConicalSanity

end
