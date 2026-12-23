/-
Tests for the homomorphism of stated skein algebras induced by an embedding of surfaces.
-/
import Canon.Published2.StatedSkein.Functoriality
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Lemmas.Skein.BigonTriangleStateExchange
import Canon.Lemmas.Surface.EdgeGluingPuncture

/-!
# Tests for the functoriality of the stated skein algebra

Every stated tangle has an image, the induced homomorphism sends its class to the class of the
image, and it is the only such map.  The identity induces the identity and a composite the
composite, so a diffeomorphism induces an isomorphism.  The rotation of the bigon by a half turn
exchanges the two states of an arc.  The inclusion of the half-plane without the origin into the
half-plane brings two boundary edges into one: it is not an embedding of the kind considered.
-/

namespace Published2.StatedSkein.FunctorialitySanity

open Skein Set
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H'' S''] [IsManifold I'' ∞ S'']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
  {o'' : Manifold.Orientation I'' S''} {j : S → S'} {j' : S' → S''}
  (R : Type*) [CommRing R] (r : Rˣ)

/-! ### The value on tangles -/

/-- Every stated tangle of `S` has an image, a stated tangle of `S'`. -/
theorem exists_image (h : IsEdgeEmbedding o o' j) (T : StatedSurfaceTangle I S) :
    ∃ T' : StatedSurfaceTangle I' S',
      T'.1.1 = Prod.map j id '' T.1.1 ∧ ∀ l, T'.1.2 l = Prod.map j id '' T.1.2 l := by
  obtain ⟨hs, hj, ho, hb, hc⟩ := h
  exact ⟨T.mapEmbedding ⟨hs, hj.injective, ho, hb, hb, hc⟩, rfl, fun _ => rfl⟩

/-- The induced homomorphism sends the class of a stated tangle to the class of its image. -/
theorem map_mk (h : IsEdgeEmbedding o o' j) (T : StatedSurfaceTangle I S)
    (T' : StatedSurfaceTangle I' S') (h₁ : T'.1.1 = Prod.map j id '' T.1.1)
    (h₂ : ∀ l, T'.1.2 l = Prod.map j id '' T.1.2 l) :
    map h R r (Skein.StatedSkein.mk o R r T) = Skein.StatedSkein.mk o' R r T' :=
  (Exists.choose_spec (p := fun F : Skein.StatedSkein o R r →ₐ[R] Skein.StatedSkein o' R r =>
    ∀ (T : StatedSurfaceTangle I S) (T' : StatedSurfaceTangle I' S'),
      T'.1.1 = Prod.map j id '' T.1.1 → (∀ l, T'.1.2 l = Prod.map j id '' T.1.2 l) →
        F (Skein.StatedSkein.mk o R r T) = Skein.StatedSkein.mk o' R r T') _) T T' h₁ h₂

/-- **Uniqueness.**  The induced homomorphism is the only linear map that sends the class of every
stated tangle to the class of its image. -/
theorem eq_map (h : IsEdgeEmbedding o o' j)
    (F : Skein.StatedSkein o R r →ₗ[R] Skein.StatedSkein o' R r)
    (hF : ∀ (T : StatedSurfaceTangle I S) (T' : StatedSurfaceTangle I' S'),
      T'.1.1 = Prod.map j id '' T.1.1 → (∀ l, T'.1.2 l = Prod.map j id '' T.1.2 l) →
        F (Skein.StatedSkein.mk o R r T) = Skein.StatedSkein.mk o' R r T') :
    F = (map h R r).toLinearMap := by
  refine Skein.StatedSkein.linearMap_ext o R r fun T => ?_
  obtain ⟨T', h₁, h₂⟩ := exists_image h T
  rw [hF T T' h₁ h₂]
  exact (map_mk R r h T T' h₁ h₂).symm

/-! ### The identity, composites and diffeomorphisms -/

/-- The identity induces the identity. -/
theorem map_id (h : IsEdgeEmbedding o o (id : S → S)) :
    map h R r = AlgHom.id R (Skein.StatedSkein o R r) :=
  Skein.StatedSkein.algHom_ext o R r fun T => map_mk R r h T T (by simp) (by simp)

/-- A composite of two embeddings induces the composite of the two homomorphisms. -/
theorem map_comp (h : IsEdgeEmbedding o o' j) (h' : IsEdgeEmbedding o' o'' j')
    (h'' : IsEdgeEmbedding o o'' (j' ∘ j)) :
    map h'' R r = (map h' R r).comp (map h R r) := by
  refine Skein.StatedSkein.algHom_ext o R r fun T => ?_
  obtain ⟨T', h₁, h₂⟩ := exists_image h T
  obtain ⟨T'', h₁', h₂'⟩ := exists_image h' T'
  have e : ∀ A : Set (S × ℝ), Prod.map j' (id : ℝ → ℝ) '' (Prod.map j id '' A) =
      Prod.map (j' ∘ j) id '' A := fun A => by
    rw [image_image]
    rfl
  rw [AlgHom.comp_apply, map_mk R r h T T' h₁ h₂, map_mk R r h' T' T'' h₁' h₂']
  exact map_mk R r h'' T T'' (by rw [h₁', h₁, e]) fun l => by rw [h₂', h₂, e]

/-- **Diffeomorphisms.**  Two embeddings that are inverse to one another induce inverse
isomorphisms. -/
theorem bijective_map (h : IsEdgeEmbedding o o' j) {i : S' → S} (h' : IsEdgeEmbedding o' o i)
    (hl : Function.LeftInverse i j) (hr : Function.RightInverse i j) :
    Function.Bijective (map h R r) := by
  have e₁ : i ∘ j = id := funext hl
  have e₂ : j ∘ i = id := funext hr
  have h₁ : IsEdgeEmbedding o o (i ∘ j) := by
    rw [e₁]
    exact ⟨contMDiff_id, Topology.IsEmbedding.id, Manifold.Orientation.Preserves.id o,
      fun _ hx => hx, fun _ _ _ _ hxy => hxy⟩
  have h₂ : IsEdgeEmbedding o' o' (j ∘ i) := by
    rw [e₂]
    exact ⟨contMDiff_id, Topology.IsEmbedding.id, Manifold.Orientation.Preserves.id o',
      fun _ hx => hx, fun _ _ _ _ hxy => hxy⟩
  have k₁ : (map h' R r).comp (map h R r) = AlgHom.id R _ := by
    rw [← map_comp R r h h' h₁]
    exact Skein.StatedSkein.algHom_ext o R r fun T => map_mk R r h₁ T T (by simp [e₁]) (by simp [e₁])
  have k₂ : (map h R r).comp (map h' R r) = AlgHom.id R _ := by
    rw [← map_comp R r h' h h₂]
    exact Skein.StatedSkein.algHom_ext o' R r fun T => map_mk R r h₂ T T (by simp [e₂]) (by simp [e₂])
  exact Function.bijective_iff_has_inverse.2
    ⟨map h' R r, fun x => congrArg (fun F => F x) k₁, fun x => congrArg (fun F => F x) k₂⟩

end General

/-! ### Examples -/

section Examples

/-- **The rotation of the bigon.**  The rotation `(x, y) ↦ (1 - x, -y)` of the bigon `[0, 1] × ℝ`
is an embedding that keeps the boundary edges apart. -/
theorem isEdgeEmbedding_rotate :
    IsEdgeEmbedding Bigon.orientation Bigon.orientation Bigon.rotate := by
  have h := Bigon.isMarkedEmbedding_rotate
  refine ⟨h.contMDiff, ?_, h.preserves, h.boundary, h.component⟩
  exact (Homeomorph.mk ⟨Bigon.rotate, Bigon.rotate, Bigon.rotate_rotate, Bigon.rotate_rotate⟩
    h.contMDiff.continuous h.contMDiff.continuous).isEmbedding

/-- The homomorphism that the rotation of the bigon induces exchanges the two states of a single
arc, as it exchanges the two edges of the bigon. -/
theorem map_rotate_arcs (R : Type*) [CommRing R] (r : Rˣ) (s t : ℤˣ) :
    map isEdgeEmbedding_rotate R r (Bigon.arcs R r ![s] ![t]) = Bigon.arcs R r ![t] ![s] := by
  have e := Bigon.mapEmbedding_rotate_arcs s t
  exact map_mk R r isEdgeEmbedding_rotate (Bigon.arcs.tangle 1 ![s] ![t])
    (Bigon.arcs.tangle 1 ![t] ![s]) (congrArg (fun T => T.1.1) e).symm
    fun l => (congrArg (fun T => T.1.2 l) e).symm

/-- **Into, not onto.**  The map `(x, y) ↦ (x, exp y)` carries the bigon `[0, 1] × ℝ` onto its upper
half and each boundary edge into itself: it is an embedding that keeps the boundary edges apart. -/
theorem isEdgeEmbedding_upperHalf :
    IsEdgeEmbedding Bigon.orientation Bigon.orientation
      (Prod.map id Real.exp : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ) := by
  have hb : ∀ x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ),
      Prod.map id Real.exp x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun x hx =>
    (mem_boundary_strip_iff _).2 ((mem_boundary_strip_iff x).1 hx)
  refine ⟨contMDiff_id.prodMap Real.contDiff_exp.contMDiff,
    Topology.IsEmbedding.id.prodMap Real.isOpenEmbedding_exp.isEmbedding,
    thickenedOrientation_preserves_prodMap_id _ Real.differentiable_exp
      fun t => by rw [Real.deriv_exp]; exact Real.exp_pos t, hb, fun x hx y hy h => ?_⟩
  rw [connectedComponentIn_boundary_strip (hb x hx),
    connectedComponentIn_boundary_strip (hb y hy)] at h
  have e : (x.1 : ℝ) = y.1 := h.subset rfl
  rw [connectedComponentIn_boundary_strip hx, connectedComponentIn_boundary_strip hy, e]

/-- The inclusion of an open part of a surface that contains the boundary, for instance of the
complement of an interior point, is an embedding that keeps the boundary edges apart. -/
theorem isEdgeEmbedding_subtypeVal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {V : TopologicalSpace.Opens S} (hV : I.boundary S ⊆ V) :
    IsEdgeEmbedding (o.restrictOpens V) o (Subtype.val : V → S) := by
  have h := isMarkedEmbedding_subtype_val_boundary o hV
  exact ⟨h.contMDiff, Topology.IsEmbedding.subtypeVal, h.preserves, h.boundary, h.component⟩

/-- **Two edges in one.**  The inclusion of the half-plane without the origin into the half-plane
carries two boundary edges into one, so it is not an embedding that keeps the edges apart. -/
theorem not_isEdgeEmbedding_puncturedHalfPlane :
    ¬IsEdgeEmbedding (halfPlaneOrientation.restrictOpens puncturedHalfPlane) halfPlaneOrientation
      (Subtype.val : puncturedHalfPlane → EuclideanHalfSpace 2) := by
  rintro ⟨-, -, -, hb, hc⟩
  have hne : ∀ s : ℝ, s ≠ 0 → PuncturedHalfPlane.bd s ≠ 0 := fun s hs =>
    PuncturedHalfPlane.ne_zero_of_val (Or.inr (by simpa [PuncturedHalfPlane.bd] using hs))
  have hbd : ∀ s (hs : s ≠ 0), (⟨PuncturedHalfPlane.bd s, hne s hs⟩ : puncturedHalfPlane) ∈
      (𝓡∂ 2).boundary puncturedHalfPlane := fun s hs =>
    (PuncturedHalfPlane.mem_boundary_iff _).2 (by simp [PuncturedHalfPlane.bd])
  have h1 := hbd 1 one_ne_zero
  have h2 := hbd (-1) (by norm_num)
  have h := hc _ h1 _ h2 (by
    rw [isPreconnected_boundary_halfPlane.connectedComponentIn (hb _ h1),
      isPreconnected_boundary_halfPlane.connectedComponentIn (hb _ h2)])
  have hpre := (isPreconnected_connectedComponentIn (F := (𝓡∂ 2).boundary puncturedHalfPlane)
    (x := ⟨PuncturedHalfPlane.bd 1, hne 1 one_ne_zero⟩)).image
      (fun x => (x : EuclideanHalfSpace 2).1 1)
      (PuncturedHalfPlane.continuous_val_one.comp continuous_subtype_val).continuousOn
  obtain ⟨x, hx, hx0⟩ := hpre.Icc_subset
    ⟨_, h ▸ mem_connectedComponentIn h2, rfl⟩ ⟨_, mem_connectedComponentIn h1, rfl⟩
    (show (0 : ℝ) ∈ Icc _ _ by simp [PuncturedHalfPlane.bd])
  exact x.2 (PuncturedHalfPlane.ext_val
    ((PuncturedHalfPlane.mem_boundary_iff x).1 (connectedComponentIn_subset _ _ hx)) hx0)

end Examples

end Published2.StatedSkein.FunctorialitySanity
