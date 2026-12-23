/-
Tests for `TopCat.grassmannian`.
-/
import Canon.Topology.GrassmannianOfFrames
import Canon.Topology.Grassmannian
import Canon.Geometry.Manifold.Instances.Grassmannian
import Canon.Lemmas.Analysis.StarProjection
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for the Grassmannian `Gr(n, n + k)`

* The map from frames to their spans is a quotient map: it is onto, every subspace of
  dimension `n` being spanned by a frame, and a set of subspaces is open exactly when the
  frames spanning its members form an open set.
* Values: `Gr(0, k)` is the point `{0}` and `Gr(n, n)` is the point `ℝⁿ`; `Gr(1, 1 + k)` is
  the real projective space of lines in `ℝ^{1+k}`, by a homeomorphism that sends each line to
  itself.
* The topology is not trivial: in `Gr(1, 2)` the point of the first coordinate axis is not
  open, and the lines that do not contain the first basis vector form an open set that is
  neither empty nor everything.
* The link with `Grassmannian ℝ V n`, the subspaces of rank `n` of a real vector space with
  the topology coinduced from the frames.
* The link with `RealGrassmannian n ℝ^{n+k}`, the orthogonal projections of rank `n` with the
  topology of the operator norm: sending a plane to the orthogonal projection onto it is a
  homeomorphism, so the quotient topology of the frames is the topology of the operator norm
  on the projections. In particular `Gr(n, n + k)` is compact.
-/

namespace TopCat.grassmannian.Sanity

open TopCat Module Set
open scoped LinearAlgebra.Projectivization

/-! ### The quotient map -/

/-- Every linear subspace of dimension `n` of `ℝ^m` is the span of an `n`-frame. -/
theorem surjective_grassmannianSpan (n m : ℕ) :
    Function.Surjective (grassmannianSpan (n := n) (m := m)) := by
  rintro ⟨W, hW⟩
  let b := Module.finBasisOfFinrankEq ℝ W hW
  have hli : LinearIndependent ℝ fun i => (b i : EuclideanSpace ℝ (Fin m)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  refine ⟨⟨fun i => (b i : EuclideanSpace ℝ (Fin m)), hli⟩, Subtype.ext ?_⟩
  show Submodule.span ℝ (range fun i => (b i : EuclideanSpace ℝ (Fin m))) = W
  have h1 : (range fun i => (b i : EuclideanSpace ℝ (Fin m))) = W.subtype '' range b := by
    rw [← range_comp]
    rfl
  rw [h1, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- The map `q` from the `n`-frames of `ℝ^{n+k}` to `Gr(n, n + k)`: the span of a frame, as a
point of the Grassmannian. -/
noncomputable def q (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // LinearIndependent ℝ v}) :
    grassmannian n k :=
  grassmannianSpan v

/-- **The quotient topology.** The map `q` from the `n`-frames of `ℝ^{n+k}` to `Gr(n, n + k)`
is a quotient map. -/
theorem isQuotientMap_q (n k : ℕ) : Topology.IsQuotientMap (q n k) :=
  ⟨⟨rfl⟩, surjective_grassmannianSpan n (n + k)⟩

/-- **The source's wording.** A set `U` of points of `Gr(n, n + k)` is open exactly when the
frames whose span lies in `U` form an open set of frames. -/
theorem isOpen_iff (n k : ℕ) (U : Set (grassmannian n k)) : IsOpen U ↔ IsOpen (q n k ⁻¹' U) :=
  Iff.rfl

/-! ### Values -/

/-- `Gr(n, n + k)` is never empty: `ℝ^{n+k}` has `n` linearly independent vectors, and their
span is a point. -/
theorem nonempty (n k : ℕ) : Nonempty (grassmannian n k) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℝ)
    (M := EuclideanSpace ℝ (Fin (n + k))) (n := n) (by simp)
  exact ⟨q n k ⟨f, hf⟩⟩

/-- `Gr(0, k)` is a point: the zero subspace of `ℝ^k`. -/
theorem exists_eq_bot_and_forall_eq (k : ℕ) :
    ∃ X₀ : grassmannian 0 k, X₀.1 = ⊥ ∧ ∀ X : grassmannian 0 k, X = X₀ := by
  have h0 : ∀ X : grassmannian 0 k, X.1 = ⊥ := fun X => Submodule.finrank_eq_zero.1 X.2
  exact ⟨⟨⊥, finrank_bot ℝ _⟩, rfl, fun X => Subtype.ext (h0 X)⟩

/-- `Gr(n, n)` is a point: the whole space `ℝⁿ`. -/
theorem exists_eq_top_and_forall_eq (n : ℕ) :
    ∃ X₀ : grassmannian n 0, X₀.1 = ⊤ ∧ ∀ X : grassmannian n 0, X = X₀ := by
  have h0 : ∀ X : grassmannian n 0, X.1 = ⊤ := fun X =>
    Submodule.eq_top_of_finrank_eq (X.2.trans (by simp))
  exact ⟨⟨⊤, by simp⟩, rfl, fun X => Subtype.ext (h0 X)⟩

/-- `Gr(1, 1 + k)` is the projective space of lines in `ℝ^{1+k}`, by a homeomorphism that
sends each line to itself. -/
theorem exists_homeomorph_projectivization (k : ℕ) :
    ∃ h : grassmannian 1 k ≃ₜ ℙ ℝ (EuclideanSpace ℝ (Fin (1 + k))),
      ∀ X : grassmannian 1 k, (h X).submodule = X.1 := by
  have hq : Topology.IsQuotientMap (Projectivization.mk' ℝ :
      {v : EuclideanSpace ℝ (Fin (1 + k)) // v ≠ 0} → ℙ ℝ (EuclideanSpace ℝ (Fin (1 + k)))) :=
    isQuotientMap_quotient_mk'
  have hr : ∀ v : Fin 1 → EuclideanSpace ℝ (Fin (1 + k)), range v = {v 0} := fun v => by
    ext x
    simp only [mem_range, eq_comm, Fin.exists_fin_one, Fin.isValue, mem_singleton_iff]
  refine ⟨{ toFun := fun X => Projectivization.mk'' X.1 X.2
            invFun := fun p => q 1 k ⟨fun _ => p.rep, linearIndependent_unique_iff.2 p.rep_nonzero⟩
            left_inv := fun X => Subtype.ext ?_
            right_inv := fun p => Projectivization.submodule_injective ?_
            continuous_toFun := (isQuotientMap_q 1 k).continuous_iff.2 ?_
            continuous_invFun := hq.continuous_iff.2 ?_ }, fun X => ?_⟩
  · show Submodule.span ℝ (range fun _ : Fin 1 => (Projectivization.mk'' X.1 X.2).rep) = X.1
    rw [range_const, ← Projectivization.submodule_eq]
    exact Projectivization.submodule_mk'' _ _
  · refine (Projectivization.submodule_mk'' _ _).trans ?_
    show Submodule.span ℝ (range fun _ : Fin 1 => p.rep) = p.submodule
    rw [range_const, ← Projectivization.submodule_eq]
  · have hc : Continuous fun v : {v : Fin 1 → EuclideanSpace ℝ (Fin (1 + k)) //
        LinearIndependent ℝ v} => Projectivization.mk' ℝ ⟨v.1 0, v.2.ne_zero 0⟩ :=
      hq.continuous.comp (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _)
    refine hc.congr fun v => Projectivization.submodule_injective ?_
    refine Eq.trans ?_ (Projectivization.submodule_mk'' _ _).symm
    show (Projectivization.mk ℝ (v.1 0) (v.2.ne_zero 0)).submodule =
      Submodule.span ℝ (range v.1)
    rw [Projectivization.submodule_mk, hr v.1]
  · have hc : Continuous fun v : {v : EuclideanSpace ℝ (Fin (1 + k)) // v ≠ 0} =>
        q 1 k ⟨fun _ => v.1, linearIndependent_unique_iff.2 v.2⟩ :=
      (isQuotientMap_q 1 k).continuous.comp
        ((continuous_pi fun _ => continuous_subtype_val).subtype_mk _)
    refine hc.congr fun v => Subtype.ext ?_
    show Submodule.span ℝ (range fun _ : Fin 1 => v.1) =
      Submodule.span ℝ (range fun _ : Fin 1 => (Projectivization.mk ℝ v.1 v.2).rep)
    rw [range_const, range_const, ← Projectivization.submodule_eq,
      Projectivization.submodule_mk]
  · exact Projectivization.submodule_mk'' _ _

/-! ### The topology of `Gr(1, 2)` -/

/-- The frame of `ℝ²` with the single vector `(1, t)`. -/
noncomputable def slope (t : ℝ) :
    {v : Fin 1 → EuclideanSpace ℝ (Fin (1 + 1)) // LinearIndependent ℝ v} :=
  ⟨fun _ => EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1,
    linearIndependent_unique_iff.2 fun h => by
      have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v.ofLp) h) 0
      simp at h0⟩

/-- The line through `(1, t)` contains the first basis vector only for `t = 0`. -/
theorem single_mem_q_slope_iff (t : ℝ) :
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (1 + 1))) ∈ (q 1 1 (slope t)).1 ↔
      t = 0 := by
  show (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (1 + 1))) ∈
    Submodule.span ℝ (range fun _ : Fin 1 =>
      (EuclideanSpace.single 0 1 + t • EuclideanSpace.single 1 1 :
        EuclideanSpace ℝ (Fin (1 + 1)))) ↔ t = 0
  rw [range_const, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v.ofLp) hc) 0
    have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v.ofLp) hc) 1
    simp at h0 h1
    rcases h1 with h1 | h1
    · rw [h1] at h0
      exact absurd h0 zero_ne_one
    · exact h1
  · rintro rfl
    exact ⟨1, by simp⟩

/-- The first coordinate axis of `ℝ²`, a point of `Gr(1, 2)`: the line through `(1, 0)`. -/
noncomputable def xAxis : grassmannian 1 1 :=
  q 1 1 (slope 0)

/-- The line through `(1, t)` is the first coordinate axis only for `t = 0`. -/
theorem q_slope_eq_xAxis_iff (t : ℝ) : q 1 1 (slope t) = xAxis ↔ t = 0 := by
  constructor
  · intro h
    refine (single_mem_q_slope_iff t).1 ?_
    rw [h]
    exact (single_mem_q_slope_iff 0).2 rfl
  · rintro rfl
    rfl

/-- The frames `(1, t)` depend continuously on `t`. -/
theorem continuous_slope : Continuous slope :=
  (continuous_pi fun _ => continuous_const.add (continuous_id.smul continuous_const)).subtype_mk _

/-- **Not discrete.** In `Gr(1, 2)` the point of the first coordinate axis is not open: the
lines through `(1, t)` come arbitrarily close to it. -/
theorem not_isOpen_singleton_xAxis : ¬ IsOpen ({xAxis} : Set (grassmannian 1 1)) := by
  intro h
  have h1 : IsOpen (slope ⁻¹' (q 1 1 ⁻¹' {xAxis})) :=
    ((isOpen_iff 1 1 _).1 h).preimage continuous_slope
  have h2 : slope ⁻¹' (q 1 1 ⁻¹' {xAxis}) = {0} := by
    ext t
    exact q_slope_eq_xAxis_iff t
  rw [h2] at h1
  exact not_isOpen_singleton (0 : ℝ) h1

/-- **Not indiscrete.** In `Gr(1, 2)` the lines that do not contain the first basis vector
form an open set; the first coordinate axis is not among them and the diagonal is. -/
theorem exists_isOpen_and_not_mem_and_mem :
    ∃ U : Set (grassmannian 1 1), IsOpen U ∧ xAxis ∉ U ∧ q 1 1 (slope 1) ∈ U := by
  refine ⟨{X | (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (1 + 1))) ∉ X.1}, ?_,
    fun h => h ((single_mem_q_slope_iff 0).2 rfl),
    fun h => one_ne_zero ((single_mem_q_slope_iff 1).1 h)⟩
  rw [isOpen_iff]
  have h1 : q 1 1 ⁻¹' {X | (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (1 + 1))) ∉ X.1} =
      {v | (v.1 0).ofLp 1 ≠ 0} := by
    ext v
    have hr : range v.1 = {v.1 0} := by
      ext x
      simp only [mem_range, eq_comm, Fin.exists_fin_one, Fin.isValue, mem_singleton_iff]
    show (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (1 + 1))) ∉
      Submodule.span ℝ (range v.1) ↔ (v.1 0).ofLp 1 ≠ 0
    rw [hr, Submodule.mem_span_singleton]
    constructor
    · intro h hv
      have hv0 : (v.1 0).ofLp 0 ≠ 0 := by
        intro h0
        refine v.2.ne_zero 0 ?_
        ext i
        fin_cases i
        · exact h0
        · exact hv
      refine h ⟨((v.1 0).ofLp 0)⁻¹, ?_⟩
      ext i
      fin_cases i
      · simp [hv0]
      · simp [hv]
    · rintro hv ⟨c, hc⟩
      have h0 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v.ofLp) hc) 0
      have h1 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin (1 + 1)) => v.ofLp) hc) 1
      simp at h0 h1
      rcases h1 with h1 | h1
      · rw [h1] at h0
        simp at h0
      · exact hv h1
  rw [h1]
  exact isOpen_ne_fun
    ((continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp
      ((continuous_apply 0).comp continuous_subtype_val))) continuous_const

/-! ### The link with the subspaces of rank `n` -/

/-- `Gr(n, n + k)` is the space `Grassmannian ℝ ℝ^{n+k} n` of the subspaces of rank `n` with
the topology coinduced from the frames, by the homeomorphism that keeps each subspace. -/
theorem exists_homeomorph_grassmannian (n k : ℕ) :
    ∃ h : grassmannian n k ≃ₜ Grassmannian ℝ (EuclideanSpace ℝ (Fin (n + k))) n,
      ∀ X : grassmannian n k, (h X).1 = X.1 := by
  refine ⟨{ toFun := fun X => ⟨X.1, by rw [← Module.finrank_eq_rank, X.2]⟩
            invFun := fun Y => ⟨Y.1, Module.finrank_eq_of_rank_eq Y.2⟩
            left_inv := fun X => rfl
            right_inv := fun Y => rfl
            continuous_toFun := (isQuotientMap_q n k).continuous_iff.2 ?_
            continuous_invFun := continuous_coinduced_dom.2 ?_ }, fun X => rfl⟩
  · exact (continuous_coinduced_rng : Continuous (StiefelManifold.span :
      StiefelManifold ℝ (EuclideanSpace ℝ (Fin (n + k))) n → _))
  · exact (isQuotientMap_q n k).continuous

/-! ### The link with the orthogonal projections -/

/-- A map into a compact space whose graph is closed is continuous. -/
theorem continuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (f : X → Y) (h : IsClosed {p : X × Y | p.2 = f p.1}) : Continuous f := by
  refine continuous_iff_isClosed.2 fun C hC => ?_
  have h1 : f ⁻¹' C = Prod.fst '' ({p : X × Y | p.2 = f p.1} ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      show f p.1 ∈ C
      rw [← hp1]
      exact hp2
  rw [h1]
  exact isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage continuous_snd))

/-- The orthogonal projection onto a subspace of dimension `n` of `ℝ^{n+k}`, a point of
`RealGrassmannian n ℝ^{n+k}`. -/
noncomputable def ofPlane (n k : ℕ) (X : grassmannian n k) :
    RealGrassmannian n (EuclideanSpace ℝ (Fin (n + k))) :=
  ⟨X.1.starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]; exact X.2⟩

/-- The plane of the orthogonal projection onto a subspace is that subspace. -/
theorem toSubmodule_ofPlane (n k : ℕ) (X : grassmannian n k) :
    (ofPlane n k X).toSubmodule = X.1 :=
  Submodule.range_starProjection X.1

/-- A point of `RealGrassmannian d E` is determined by its plane. -/
theorem toSubmodule_injective {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Function.Injective (RealGrassmannian.toSubmodule : RealGrassmannian d E → Submodule ℝ E) :=
  fun P Q h => Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff P.2.1 Q.2.1).mpr h)

/-- The projection onto the span of a frame is the only orthogonal projection of rank `n` that
fixes the vectors of the frame. -/
theorem eq_ofPlane_q_iff (n k : ℕ)
    (v : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // LinearIndependent ℝ v})
    (P : RealGrassmannian n (EuclideanSpace ℝ (Fin (n + k)))) :
    P = ofPlane n k (q n k v) ↔ ∀ i, P.1 (v.1 i) = v.1 i := by
  have hq : (q n k v).1 = Submodule.span ℝ (Set.range v.1) := rfl
  constructor
  · rintro rfl i
    exact (Submodule.starProjection_eq_self_iff).2 (hq ▸ Submodule.subset_span ⟨i, rfl⟩)
  · intro h
    refine toSubmodule_injective ?_
    rw [toSubmodule_ofPlane, hq]
    symm
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨v.1 i, h i⟩
    · rw [finrank_span_eq_card v.2, Fintype.card_fin]
      exact P.2.2.symm

/-- The projection onto the span of a frame depends continuously on the frame. -/
theorem continuous_ofPlane_q (n k : ℕ) : Continuous fun v => ofPlane n k (q n k v) := by
  have : CompactSpace (RealGrassmannian n (EuclideanSpace ℝ (Fin (n + k)))) :=
    isCompact_iff_compactSpace.mp (StarProjection.isCompact_setOf_finrank_range_eq n)
  refine continuous_of_isClosed_graph _ ?_
  have h1 : {p : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) // LinearIndependent ℝ v} ×
      RealGrassmannian n (EuclideanSpace ℝ (Fin (n + k))) | p.2 = ofPlane n k (q n k p.1)} =
      ⋂ i, {p | p.2.1 (p.1.1 i) = p.1.1 i} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact eq_ofPlane_q_iff n k p.1 p.2
  rw [h1]
  refine isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact (continuous_subtype_val.comp continuous_snd).clm_apply
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)

/-- The projection onto a plane depends continuously on the plane. -/
theorem continuous_ofPlane (n k : ℕ) : Continuous (ofPlane n k) :=
  (isQuotientMap_q n k).continuous_iff.2 (continuous_ofPlane_q n k)

/-- Every plane of dimension `n` is the span of an orthonormal frame. -/
theorem exists_orthonormal_q_eq (n k : ℕ) (X : grassmannian n k) :
    ∃ v : Fin n → EuclideanSpace ℝ (Fin (n + k)), ∃ hv : Orthonormal ℝ v,
      q n k ⟨v, hv.linearIndependent⟩ = X := by
  let b := (stdOrthonormalBasis ℝ X.1).reindex (finCongr X.2)
  have hb : Orthonormal ℝ fun i => (b i : EuclideanSpace ℝ (Fin (n + k))) :=
    b.orthonormal.comp_linearIsometry X.1.subtypeₗᵢ
  refine ⟨_, hb, Subtype.ext ?_⟩
  show Submodule.span ℝ (Set.range fun i => (b i : EuclideanSpace ℝ (Fin (n + k)))) = X.1
  have h1 : (Set.range fun i => (b i : EuclideanSpace ℝ (Fin (n + k)))) =
      X.1.subtype '' Set.range b := by
    rw [← Set.range_comp]
    rfl
  rw [h1, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_top,
    Submodule.range_subtype]

/-- The orthonormal frames form a compact set. -/
theorem isCompact_setOf_orthonormal (n k : ℕ) :
    IsCompact {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) | Orthonormal ℝ v} := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + k))) 1) ?_ ?_
  · have h1 : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) | Orthonormal ℝ v} =
        ⋂ i, ⋂ j, {v | inner ℝ (v i) (v j) = if i = j then (1 : ℝ) else 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact orthonormal_iff_ite
    rw [h1]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  · intro v hv i _
    exact mem_sphere_zero_iff_norm.2 (hv.1 i)

/-- **Compactness.** The space `Gr(n, n + k)` is compact: it is the image of the orthonormal
frames. -/
theorem compactSpace (n k : ℕ) : CompactSpace (grassmannian n k) := by
  have := isCompact_iff_compactSpace.1 (isCompact_setOf_orthonormal n k)
  let f : {v : Fin n → EuclideanSpace ℝ (Fin (n + k)) | Orthonormal ℝ v} → grassmannian n k :=
    fun v => q n k ⟨v.1, v.2.linearIndependent⟩
  have hf : Continuous f :=
    (isQuotientMap_q n k).continuous.comp (continuous_subtype_val.subtype_mk _)
  refine Function.Surjective.compactSpace hf fun X => ?_
  obtain ⟨v, hv, h⟩ := exists_orthonormal_q_eq n k X
  exact ⟨⟨v, hv⟩, h⟩

/-- **The two descriptions agree.** The space `Gr(n, n + k)` of the `n`-planes of `ℝ^{n+k}` with
the quotient topology of the frames is the space `RealGrassmannian n ℝ^{n+k}` of the orthogonal
projections of rank `n` with the topology of the operator norm, by the homeomorphism that sends
a plane to the orthogonal projection onto it. -/
theorem exists_homeomorph_realGrassmannian (n k : ℕ) :
    ∃ h : grassmannian n k ≃ₜ RealGrassmannian n (EuclideanSpace ℝ (Fin (n + k))),
      ∀ X : grassmannian n k, (h X).toSubmodule = X.1 := by
  have := compactSpace n k
  let e : grassmannian n k ≃ RealGrassmannian n (EuclideanSpace ℝ (Fin (n + k))) :=
    { toFun := ofPlane n k
      invFun := fun P => ⟨P.toSubmodule, P.2.2⟩
      left_inv := fun X => Subtype.ext (toSubmodule_ofPlane n k X)
      right_inv := fun P => toSubmodule_injective (toSubmodule_ofPlane n k _) }
  have he : Continuous e := continuous_ofPlane n k
  exact ⟨he.homeoOfEquivCompactToT2, fun X => toSubmodule_ofPlane n k X⟩

end TopCat.grassmannian.Sanity
