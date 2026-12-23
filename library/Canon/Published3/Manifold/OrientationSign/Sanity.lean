import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Published3.Manifold.OrientationSign
import Canon.QuantumHyperbolic.StateSum

/-!
# Tests for `Published3.HasOrientationSign`

* Values: the identity has the sign `1` and a reflection of Euclidean space the sign `-1`.
* Property: the signs of composites multiply.
* Characterisation: an open embedding of a connected manifold has exactly one sign.
* Link: in dimension three the homeomorphisms of sign `1` are those that preserve orientation.
-/

namespace Published3.OrientationSignSanity

universe u

open AlgebraicTopology DoubleModels TopManifold Topology

variable {n : ℕ} {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  {μ : ROrientation ℤ n M} {ν : ROrientation ℤ n N} {π : ROrientation ℤ n P}

/-- Value. The identity of an oriented manifold has the sign `1`. -/
theorem hasOrientationSign_id (μ : ROrientation ℤ n M) :
    HasOrientationSign μ μ id continuous_id Function.injective_id 1 := fun x => by
  rw [Units.val_one, one_smul]
  exact homologyAlong.map_eq_of_eq_id ℤ id continuous_id Function.injective_id (fun _ => rfl)
    (fun y => (μ.toFun y).val) x

/-- Property. The sign of a composite is the product of the signs. -/
theorem hasOrientationSign_comp {f : M → N} {hf : Continuous f} {hfi : Function.Injective f}
    {u : ℤˣ} (h : HasOrientationSign μ ν f hf hfi u) {g : N → P} {hg : Continuous g}
    {hgi : Function.Injective g} {v : ℤˣ} (h' : HasOrientationSign ν π g hg hgi v) :
    HasOrientationSign μ π (g ∘ f) (hg.comp hf) (hgi.comp hfi) (u * v) := fun x => by
  rw [← homologyAlong.map_map ℤ f hf hfi g hg hgi, h x, map_zsmul, h' (f x), smul_smul,
    Units.val_mul]
  rfl

/-- The generators of an orientation are a locally consistent family. -/
private theorem isLocallyConsistent (μ : ROrientation ℤ n M) :
    IsLocallyConsistent ℤ n fun x => (μ.toFun x).val := fun x =>
  let ⟨U, hU, hx, z, _, hz⟩ := μ.locally_consistent x
  ⟨U, hU, hx, z, hz⟩

/-- Value. The reflection of Euclidean space in a coordinate hyperplane has the sign `-1`, for every
orientation. -/
theorem hasOrientationSign_reflect [NeZero n] (μ : ROrientation ℤ n (EuclideanSpace ℝ (Fin n))) :
    HasOrientationSign μ μ (reflect n) (continuous_reflect n) (reflect_injective n) (-1) :=
  fun x => by simpa using (isLocallyConsistent μ).map_reflect x

/-- Characterisation. An open embedding of a connected oriented manifold into an oriented manifold
of the same dimension has exactly one sign. -/
theorem existsUnique_hasOrientationSign [ConnectedSpace M] [T2Space M] [T2Space N] [RegularSpace N]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = n) (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M E, x ∈ e.source)
    (μ : ROrientation ℤ n M) (ν : ROrientation ℤ n N) {f : M → N} (hf : IsOpenEmbedding f) :
    ∃! u, HasOrientationSign μ ν f hf.continuous hf.injective u := by
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_map_eq f hf fun y => (ν.toFun y).val
  have hκc := (isLocallyConsistent ν).of_map_eq f hf hκ
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := M)
  obtain ⟨e, he⟩ := hM x₀
  obtain ⟨μ₀, hμ₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e he hE
  have hμ := (span_singleton_eq_top_iff_bijective_smul hμ₀ _).1 (μ.toFun x₀).span_eq_top
  have hfμ := (homologyAlong.bijective_smul_map_iff f hf x₀ _).2 hμ
  have hν := (span_singleton_eq_top_iff_bijective_smul hfμ _).1 (ν.toFun (f x₀)).span_eq_top
  obtain ⟨u, hu⟩ := (span_singleton_eq_top_iff_exists_units_smul hν _).1
    ((span_singleton_eq_top_iff_bijective_smul hν _).2 hfμ)
  have hc : IsLocallyConsistent ℤ n fun x => (u : ℤ) • κ x := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using hκc
    · simpa using hκc.neg
  replace hu := hu.trans (int_smul_eq_zsmul _ _ _)
  refine ⟨u, fun x => ?_, fun v hv => Units.ext (hν.1 ?_)⟩
  · have h := (isLocallyConsistent μ).eq_of_eq hM hc (x₀ := x₀)
      ((homologyAlong.bijective_map ℤ f hf x₀ n).1 (by rw [hu, map_zsmul, hκ])) x
    rw [h, map_zsmul, hκ]
  · exact (int_smul_eq_zsmul _ _ _).trans
      (((hv x₀).symm.trans hu).trans (int_smul_eq_zsmul _ _ _).symm)

/-- Link. In dimension three the homeomorphisms with the sign `1` are those that preserve the
orientations. -/
theorem hasOrientationSign_one_iff {μ : ROrientation ℤ 3 M} {ν : ROrientation ℤ 3 N} (f : M ≃ₜ N) :
    HasOrientationSign μ ν f f.continuous f.injective 1 ↔
      QuantumHyperbolic.IsOrientationPreserving μ ν f := by
  simp [HasOrientationSign, QuantumHyperbolic.IsOrientationPreserving]

end Published3.OrientationSignSanity
