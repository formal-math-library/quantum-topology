/-
Fields from pointwise conditions and prescribed germs.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields from local conditions

A field is found with values in given convex sets and equal to prescribed fields near finitely
many points.  Strict conditions on the rates of smooth functions need only a vector at the point.

## Main results

* `HandleCalculus.contMDiffOn_pushforward`: the image of a field of a vector space in coordinates.
* `HandleCalculus.exists_field_through`: a local field through a vector.
* `HandleCalculus.eventually_pos_rate`: positive rates are open.
* `HandleCalculus.exists_pos_forall_of_eventually`: what holds near a level holds on a band.
* `HandleCalculus.exists_field_of_local`: the field.
* `HandleCalculus.exists_function_of_local`: the same for functions.
-/

open Set Filter Metric Topology Function Bundle
open Canon (differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The image of a smooth field of a vector space by coordinates is smooth. -/
theorem contMDiffOn_pushforward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) (𝓡 n) E M ∞) {s : Set E} (hs : IsOpen s)
    (hsΨ : s ⊆ Ψ.source) {w : E → E} (hw : ContDiffOn ℝ ∞ w s) :
    ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y =>
      (⟨y, mfderiv 𝓘(ℝ, E) (𝓡 n) Ψ (Ψ.symm y) (w (Ψ.symm y))⟩ : TangentBundle (𝓡 n) M))
      (Ψ.toPartialEquiv '' s) := by
  have h1 := (Ψ.contMDiffOn_toFun.mono hsΨ).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    hs.uniqueMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun u : E => (⟨u, w u⟩ : TangentBundle 𝓘(ℝ, E) E)) s :=
    contMDiffOn_vectorSpace_iff_contDiffOn.2 hw
  have hinv : MapsTo Ψ.symm (Ψ.toPartialEquiv '' s) s := by
    rintro _ ⟨u, hu, rfl⟩
    exact (Ψ.left_inv (hsΨ hu)).symm ▸ hu
  have hsub : Ψ.toPartialEquiv '' s ⊆ Ψ.target := by
    rintro _ ⟨u, hu, rfl⟩
    exact Ψ.map_source (hsΨ hu)
  refine ((h1.comp h2 fun u hu => hu).comp (Ψ.symm.contMDiffOn_toFun.mono hsub) hinv).congr
    fun y hy => ?_
  simp only [comp_apply, tangentMapWithin]
  refine TotalSpace.ext (Ψ.right_inv (hsub hy)).symm (heq_of_eq ?_)
  exact (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin n) => L (w (Ψ.symm y)))
    (mfderivWithin_of_isOpen hs (hinv hy))).symm

/-- A smooth field near a point through a given vector. -/
theorem exists_field_through (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    ∃ W ∈ 𝓝 x, ∃ V : M → EuclideanSpace ℝ (Fin n),
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) M)) W ∧
        V x = v := by
  set φ := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M := IsManifold.chart_mem_maximalAtlas x
  obtain ⟨V, hV, hVd⟩ := Canon.exists_chartField hφ
    (v := fun _ => differential (𝓡 n) (𝓡 n) φ x v) contDiff_const
  refine ⟨φ.source, φ.open_source.mem_nhds (mem_chart_source _ x), V, hV, ?_⟩
  have hmd : φ.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  exact (hmd.mfderiv_bijective (mem_chart_source _ x)).injective
    (hVd x (mem_chart_source _ x)).1

/-- A positive rate of a smooth function along a field stays positive nearby. -/
theorem eventually_pos_rate {f : M → ℝ} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ f O) {W : Set M} {V : M → EuclideanSpace ℝ (Fin n)}
    (hV : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) M)) W)
    {x : M} (hx : x ∈ O) (hW : W ∈ 𝓝 x)
    (hpos : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x)) :
    ∀ᶠ y in 𝓝 x, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y) := by
  have h1 := ((hf.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hO.uniqueMDiffOn).comp
    (hV.mono (s := W) (t := W ∩ O) inter_subset_left) fun y hy => hy.2).continuousOn
  have h2 := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp_continuousOn h1
  have h3 := (h2.continuousAt (inter_mem hW (hO.mem_nhds hx))).eventually_const_lt
    (u := (0 : ℝ)) (lt_of_lt_of_eq hpos (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
      L (V x)) (mfderivWithin_of_isOpen (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (f := f) hO hx)).symm)
  filter_upwards [h3, hO.mem_nhds hx] with y hy hyO
  exact lt_of_lt_of_eq hy (congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (V y))
    (mfderivWithin_of_isOpen (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)) (f := f) hO hyO))

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- On a compact space, what holds near the zero level of a continuous function holds on a band
above it. -/
theorem exists_pos_forall_of_eventually [CompactSpace M] {τ : M → ℝ} (hτ : Continuous τ)
    {Q : M → Prop} (h : ∀ x, τ x = 0 → ∀ᶠ y in 𝓝 x, Q y) :
    ∃ δ > 0, ∀ y, 0 ≤ τ y → τ y ≤ δ → Q y := by
  set K : Set M := {y | 0 ≤ τ y} \ interior {y | Q y}
  have hK : IsCompact K := ((isClosed_le continuous_const hτ).sdiff isOpen_interior).isCompact
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · exact ⟨1, one_pos, fun y h0 _ => interior_subset (by_contra fun hy =>
      hK0.subset (show y ∈ K from ⟨h0, hy⟩))⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne hτ.continuousOn
  have hpos : 0 < τ y₀ := lt_of_le_of_ne hy₀.1 fun e =>
    hy₀.2 (mem_interior_iff_mem_nhds.2 (h y₀ e.symm))
  exact ⟨τ y₀ / 2, half_pos hpos, fun y h0 hy => interior_subset (by_contra fun hyi => by
    linarith [isMinOn_iff.1 hmin y (show y ∈ K from ⟨h0, hyi⟩)])⟩

variable [T2Space M] [CompactSpace M]

/-- A field with values in given convex sets, equal to prescribed ones near finitely many points,
when such fields exist locally. -/
theorem exists_field_of_local (t : M → Set (EuclideanSpace ℝ (Fin n))) (ht : ∀ y, Convex ℝ (t y))
    {S : Set M} (hS : S.Finite) (W : M → Set M) (L : M → M → EuclideanSpace ℝ (Fin n))
    (hW : ∀ z ∈ S, IsOpen (W z) ∧ z ∈ W z ∧
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, L z y⟩ : TangentBundle (𝓡 n) M)) (W z) ∧
      ∀ y ∈ W z, L z y ∈ t y)
    (hloc : ∀ x ∉ S, ∃ O ∈ 𝓝 x, ∃ V : M → EuclideanSpace ℝ (Fin n),
      ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) M)) O ∧
        ∀ y ∈ O, V y ∈ t y) :
    ∃ Z : M → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 n) M)) ∧
        (∀ y, Z y ∈ t y) ∧ ∀ z ∈ S, ∀ᶠ y in 𝓝 z, Z y = L z y := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M
  have := hS.to_subtype
  obtain ⟨U, hU, hdis⟩ := hS.t2_separation
  choose K hK hzK hKU using fun z : S => exists_compact_subset
    ((hU z).2.inter (hW z z.2).1) ⟨(hU z).1, (hW z z.2).2.1⟩
  have huniq : ∀ (z z' : S) (y : M), y ∈ U z → y ∈ K z' → z' = z := fun z z' y h h' =>
    by_contra fun hne => (hdis z'.2 z.2 fun e => hne (Subtype.ext e)).le_bot ⟨(hKU z' h').1, h⟩
  let t' : (y : M) → Set (TangentSpace (𝓡 n) y) := fun y =>
    {v | v ∈ t y ∧ ∀ z : S, y ∈ K z → v = L z y}
  have ht' : ∀ y, Convex ℝ (t' y) := fun y u hu v hv a b ha hb hab =>
    ⟨ht y hu.1 hv.1 ha hb hab, fun z hz => (congrArg₂
      (fun p q : EuclideanSpace ℝ (Fin n) => a • p + b • q) (hu.2 z hz) (hv.2 z hz)).trans
        (Convex.combo_self hab _)⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t' ht' fun x => by
    by_cases h₀ : ∃ z, x ∈ K z
    · obtain ⟨z, hz⟩ := h₀
      exact ⟨U z ∩ W z, ((hU z).2.inter (hW z z.2).1).mem_nhds (hKU z hz), L z,
        (hW z z.2).2.2.1.mono inter_subset_right, fun y hy => ⟨(hW z z.2).2.2.2 y hy.2,
          fun z' hz' => by rw [huniq z z' y hy.1 hz']⟩⟩
    · push Not at h₀
      obtain ⟨O, hO, V, hV, hVt⟩ := hloc x fun hx => h₀ ⟨x, hx⟩ (interior_subset (hzK ⟨x, hx⟩))
      have hKn : ∀ᶠ y in 𝓝 x, ∀ z, y ∉ K z :=
        eventually_all.2 fun z => (hK z).isClosed.isOpen_compl.mem_nhds (h₀ z)
      exact ⟨_, inter_mem hO hKn, V, hV.mono inter_subset_left,
        fun y hy => ⟨hVt y hy.1, fun z hz => absurd hz (hy.2 z)⟩⟩
  refine ⟨fun y => s y, s.contMDiff, fun y => (hs y).1, fun z hz => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 (hzK ⟨z, hz⟩)] with y hy
  exact (hs y).2 ⟨z, hz⟩ hy

/-- A function with values in given convex sets, when such functions exist locally. -/
theorem exists_function_of_local (t : M → Set ℝ) (ht : ∀ y, Convex ℝ (t y))
    (hloc : ∀ x, ∃ O ∈ 𝓝 x, ∃ g : M → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ g O ∧ ∀ y ∈ O, g y ∈ t y) :
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ y, f y ∈ t y := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 n) ht hloc
  exact ⟨g, g.contMDiff, hg⟩

end HandleCalculus

end
