/-
Disjoint unions of triangulated cobordisms out of the parts of a surface.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Proofs.BendUnion
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumCircles
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.Carried

/-!
# Unions of triangulated cobordisms and of renumberings

Triangulated cobordisms out of the two parts of a triangulated surface make one out of the surface,
for a suitable triangulation of the surface at the other end, and its value is the tensor product of
their values.  This holds for the cylinders too, since the cylinder over a disjoint union is the
disjoint union of the cylinders.  Renumberings of the parts make one of the whole surface.

## Main results

* `ShortProofs.TuraevViro.isSumBordism_cylinder`: the cylinder over a disjoint union.
* `ShortProofs.TuraevViro.exists_sumTarget`: the union of two triangulated cobordisms.
* `ShortProofs.TuraevViroExtended.Vectors.IsCarried.exists_union`: the renumbering of a union.
-/

open scoped Manifold ContDiff
open CategoryTheory
open Function BordismB MonoidalCategory TensorCat TuraevViro
open scoped TensorProduct

universe w v u

noncomputable section

namespace ShortProofs.TuraevViro

section Ends

variable {N N₁ N₂ : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ S₂' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂}
  {W : TwoBordism S S'} {W₁ : TwoBordism S₁ S₁'} {W₂ : TwoBordism S₂ S₂'}
  {qS : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {qS' : (S₁'.carrier ⊕ S₂'.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S'.carrier}
  {q : (W₁.carrier ⊕ W₂.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W.carrier}
  {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}

/-- The corner of a cobordism on the source face. -/
theorem sourceCollar_outCollar (W : TwoBordism S S') (y : N.carrier) :
    W.sourceCollar (⟨0, le_rfl⟩, S.outCollar (⟨0, le_rfl⟩, y)) =
      W.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N).symm (0, y)) := by
  have h := TuraevViroExtended.sourceCollar_corner W y
  rwa [← TuraevViroExtended.zero_eq_halfLineMk, TuraevViroExtended.sidePoint,
    ← TuraevViroExtended.zero_eq_halfLineMk] at h

/-- The corner of a cobordism on the target face. -/
theorem targetCollar_outCollar (W : TwoBordism S S') (y : N.carrier) :
    W.targetCollar (⟨0, le_rfl⟩, S'.outCollar (⟨0, le_rfl⟩, y)) =
      W.outCollar (⟨0, le_rfl⟩, (cylinderDiffeomorph N).symm (1, y)) := by
  have h := TuraevViroExtended.targetCollar_corner W y
  rwa [← TuraevViroExtended.zero_eq_halfLineMk, TuraevViroExtended.sidePoint,
    ← TuraevViroExtended.zero_eq_halfLineMk] at h

namespace IsSumBordism

variable (h : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂)

include h

/-- The source surface on the circles of the first part. -/
theorem source_outCollar_left (y : N₁.carrier) :
    qS (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y) := by
  have h₁ := (h.source_left _).symm.trans ((congrArg (q ∘ Sum.inl)
    (sourceCollar_outCollar W₁ y)).trans ((h.side_left 0 y).trans
      (sourceCollar_outCollar W (ν₁ y)).symm))
  exact (Prod.ext_iff.1 (W.injective_sourceCollar h₁)).2

/-- The source surface on the circles of the second part. -/
theorem source_outCollar_right (y : N₂.carrier) :
    qS (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y) := by
  have h₁ := (h.source_right _).symm.trans ((congrArg (q ∘ Sum.inr)
    (sourceCollar_outCollar W₂ y)).trans ((h.side_right 0 y).trans
      (sourceCollar_outCollar W (ν₂ y)).symm))
  exact (Prod.ext_iff.1 (W.injective_sourceCollar h₁)).2

/-- The target surface on the circles of the first part. -/
theorem target_outCollar_left (y : N₁.carrier) :
    qS' (Sum.inl (S₁'.outCollar (⟨0, le_rfl⟩, y))) = S'.outCollar (⟨0, le_rfl⟩, ν₁ y) := by
  have h₁ := (h.target_left _).symm.trans ((congrArg (q ∘ Sum.inl)
    (targetCollar_outCollar W₁ y)).trans ((h.side_left 1 y).trans
      (targetCollar_outCollar W (ν₁ y)).symm))
  exact (Prod.ext_iff.1 (W.injective_targetCollar h₁)).2

/-- The target surface on the circles of the second part. -/
theorem target_outCollar_right (y : N₂.carrier) :
    qS' (Sum.inr (S₂'.outCollar (⟨0, le_rfl⟩, y))) = S'.outCollar (⟨0, le_rfl⟩, ν₂ y) := by
  have h₁ := (h.target_right _).symm.trans ((congrArg (q ∘ Sum.inr)
    (targetCollar_outCollar W₂ y)).trans ((h.side_right 1 y).trans
      (targetCollar_outCollar W (ν₂ y)).symm))
  exact (Prod.ext_iff.1 (W.injective_targetCollar h₁)).2

end IsSumBordism

/-- **The cylinder over a disjoint union is the disjoint union of the cylinders.** -/
theorem isSumBordism_cylinder (q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier)
    (hq : (S₁.orientation.sum S₂.orientation).Preserves S.orientation q)
    (hν : Surjective (Sum.elim ν₁ ν₂))
    (hν₁ : ∀ y, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y))
    (hν₂ : ∀ y, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y)) :
    IsSumBordism (TwoBordism.cylinder S) (TwoBordism.cylinder S₁) (TwoBordism.cylinder S₂) q q
      ((Diffeomorph.prodSumDistrib (𝓡∂ 2) (𝓡∂ 1) S₁.carrier S₂.carrier
        (Set.Icc (0 : ℝ) 1) ∞).symm.trans
          ((Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).prodCongr q)) ν₁ ν₂ where
  preserves := by
    obtain ⟨h₁, h₂⟩ := (Manifold.Orientation.preserves_sum_iff _ _ _ _).1 hq
    exact (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
      ⟨(Manifold.Orientation.Preserves.id _).prodMap h₁ mdifferentiable_id
          ((q.contMDiff.comp ContMDiff.inl).mdifferentiable (by simp)),
        (Manifold.Orientation.Preserves.id _).prodMap h₂ mdifferentiable_id
          ((q.contMDiff.comp ContMDiff.inr).mdifferentiable (by simp))⟩
  surjective := hν
  source_left _ := rfl
  source_right _ := rfl
  target_left _ := rfl
  target_right _ := rfl
  side_left u y := by
    have h₁ := (cylinderDiffeomorph N₁).apply_symm_apply (u, y)
    have h := (cylinderDiffeomorph N).apply_symm_apply (u, ν₁ y)
    simp only [TwoBordism.cylinder, h₁, h]
    exact congrArg (Prod.mk u) (hν₁ y)
  side_right u y := by
    have h₁ := (cylinderDiffeomorph N₂).apply_symm_apply (u, y)
    have h := (cylinderDiffeomorph N).apply_symm_apply (u, ν₂ y)
    simp only [TwoBordism.cylinder, h₁, h]
    exact congrArg (Prod.mk u) (hν₂ y)

variable {ι ι₁ ι₂ : Type} {p : ι → N.carrier} {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}
  {T : SurfaceTriangulation false S p} {T₁ : SurfaceTriangulation false S₁ p₁}
  {T₂ : SurfaceTriangulation false S₂ p₂}
  {i₁ : Fin T₁.triangulation.numVertices → Fin T.triangulation.numVertices}
  {i₂ : Fin T₂.triangulation.numVertices → Fin T.triangulation.numVertices} {j₁ : ι₁ → ι}
  {j₂ : ι₂ → ι}

/-- The marked points of the first part. -/
theorem IsSumSurface.apply_point_left (h : IsSumSurface T T₁ T₂ qS i₁ i₂ j₁ j₂)
    (hν : ∀ y, qS (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y))
    (a : ι₁) : ν₁ (p₁ a) = p (j₁ a) := by
  have hm : i₁ (T₁.marked a) = T.marked (j₁ a) := by
    rw [← T.closure.vert_discBase, ← T₁.closure.vert_discBase, h.closure.left.discBase a]
  have hc := h.isCirclePoint_left hν (TuraevViroExtended.Vectors.isCirclePoint_marked T₁ a)
  rw [stdSimplex.map_vertex, hm] at hc
  exact eq_of_isCirclePoint hc (TuraevViroExtended.Vectors.isCirclePoint_marked T (j₁ a))

/-- The marked points of the second part. -/
theorem IsSumSurface.apply_point_right (h : IsSumSurface T T₁ T₂ qS i₁ i₂ j₁ j₂)
    (hν : ∀ y, qS (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y))
    (a : ι₂) : ν₂ (p₂ a) = p (j₂ a) := by
  have hm : i₂ (T₂.marked a) = T.marked (j₂ a) := by
    rw [← T.closure.vert_discBase, ← T₂.closure.vert_discBase, h.closure.right.discBase a]
  have hc := h.isCirclePoint_right hν (TuraevViroExtended.Vectors.isCirclePoint_marked T₂ a)
  rw [stdSimplex.map_vertex, hm] at hc
  exact eq_of_isCirclePoint hc (TuraevViroExtended.Vectors.isCirclePoint_marked T (j₂ a))

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  [Fintype ι] [Fintype ι₁] [Fintype ι₂] {T₁' : SurfaceTriangulation false S₁' p₁}
  {T₂' : SurfaceTriangulation false S₂' p₂}

/-- An increasing key extends along an increasing map. -/
theorem prefixKey_extend {a b : ℕ} {e : Fin a → Fin b} (he : StrictMono e) {f : Fin a → ℕ}
    (hf : Monotone f) (x : Fin a) : prefixKey (extend e f fun _ => 0) (e x) = f x := by
  have h0 : ∀ z, extend e f (fun _ => 0) z ≠ 0 → z ∈ Set.range e := fun z hz =>
    by_contra fun hn => hz (extend_apply' f (fun _ => 0) z hn)
  rw [prefixKey_comp he h0, extend_comp he.injective]
  exact prefixKey_eq_self fun c hc => hf hc

/-- **Triangulated cobordisms out of the two parts of a surface make one out of the surface**,
whose value is the tensor product of their values. -/
theorem exists_sumTarget (h : IsSumBordism W W₁ W₂ qS qS' q ν₁ ν₂)
    (hq : (S₁'.orientation.sum S₂'.orientation).Preserves S'.orientation qS')
    (hT : IsSumSurface T T₁ T₂ qS i₁ i₂ j₁ j₂) (K₁ : CobordismTriangulation W₁ T₁ T₁')
    (K₂ : CobordismTriangulation W₂ T₂ T₂') :
    ∃ (T' : SurfaceTriangulation false S' p)
      (i₁' : Fin T₁'.triangulation.numVertices → Fin T'.triangulation.numVertices)
      (i₂' : Fin T₂'.triangulation.numVertices → Fin T'.triangulation.numVertices)
      (hT' : IsSumSurface T' T₁' T₂' qS' i₁' i₂' j₁ j₂) (K : CobordismTriangulation W T T'),
      ∀ Y : ι → Center C,
        rangeValue k r D K Y ∘ₗ (hT.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap =
          (hT'.closure.rangeUnion k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
            TensorProduct.map (rangeValue k r D K₁ (Y ∘ j₁)) (rangeValue k r D K₂ (Y ∘ j₂)) := by
  let L₁ : Fin K₁.triangulation.numVertices → ℕ :=
    extend K₁.relative.source (fun x => (i₁ x : ℕ) + 1) fun _ => 0
  let L₂ : Fin K₂.triangulation.numVertices → ℕ :=
    extend K₂.relative.source (fun x => (i₂ x : ℕ)) fun _ => 0
  have hμ₁ : ∀ x, prefixKey L₁ (K₁.relative.source x) = (i₁ x : ℕ) + 1 :=
    prefixKey_extend K₁.relative.source_strictMono fun _ _ hab =>
      Nat.succ_le_succ (hT.triangulation.strictMono_left.monotone hab)
  have hμ₂ : ∀ x, prefixKey L₂ (K₂.relative.source x) = (i₂ x : ℕ) :=
    prefixKey_extend K₂.relative.source_strictMono hT.triangulation.strictMono_right.monotone
  obtain ⟨T', i₁', i₂', hT', hord⟩ := exists_sum_surface T₁' T₂' qS' hq hT.closure.discs
    (fun a => (h.target_outCollar_left _).trans
      (by rw [hT.apply_point_left h.source_outCollar_left]))
    (fun b => (h.target_outCollar_right _).trans
      (by rw [hT.apply_point_right h.source_outCollar_right]))
    ((prefixKey_monotone L₁).comp K₁.relative.target_strictMono.monotone)
    ((prefixKey_monotone L₂).comp K₂.relative.target_strictMono.monotone)
  obtain ⟨K, f₁, f₂, -, hK⟩ := exists_sum_bordism h hT hT' K₁ K₂ (prefixKey_monotone L₁)
    (prefixKey_monotone L₂) (fun x y => by rw [hμ₁, hμ₂]; exact Iff.rfl) hord
  exact ⟨T', i₁', i₂', hT', K, rangeValue_union k r D hT.closure hT'.closure hK⟩

end Ends

end ShortProofs.TuraevViro

namespace ShortProofs.TuraevViroExtended.Vectors

open ShortProofs.TuraevViro (IsSumSurface IsSumTriangulation)

section Union

variable {N N₁ N₂ : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  {S₂ : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₂}
  {q : (S₁.carrier ⊕ S₂.carrier) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier}
  {ν₁ : N₁.carrier → N.carrier} {ν₂ : N₂.carrier → N.carrier}
  {ι ι₁ ι₂ : Type} {p : ι → N.carrier} {p₁ : ι₁ → N₁.carrier} {p₂ : ι₂ → N₂.carrier}
  {T U : SurfaceTriangulation false S p} {T₁ U₁ : SurfaceTriangulation false S₁ p₁}
  {T₂ U₂ : SurfaceTriangulation false S₂ p₂} {i₁ : Vertex T₁ → Vertex T} {i₂ : Vertex T₂ → Vertex T}
  {a₁ : Vertex U₁ → Vertex U} {a₂ : Vertex U₂ → Vertex U} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
  {τ₁ : Vertex T₁ ≃ Vertex U₁} {τ₂ : Vertex T₂ ≃ Vertex U₂}

/-- Maps of the parts carry the simplices of a union. -/
theorem image_mem_of_isSumTriangulation {X X₁ X₂ : Type*} [TopologicalSpace X] [TopologicalSpace X₁]
    [TopologicalSpace X₂] {A B : TriangulationB X} {A₁ B₁ : TriangulationB X₁}
    {A₂ B₂ : TriangulationB X₂} {e : X₁ ⊕ X₂ ≃ₜ X} {f : Fin A₁.numVertices → Fin A.numVertices}
    {g : Fin A₂.numVertices → Fin A.numVertices} {f' : Fin B₁.numVertices → Fin B.numVertices}
    {g' : Fin B₂.numVertices → Fin B.numVertices} (hA : IsSumTriangulation A A₁ A₂ e f g)
    (hB : IsSumTriangulation B B₁ B₂ e f' g') {σ : Fin A.numVertices → Fin B.numVertices}
    {σ₁ : Fin A₁.numVertices → Fin B₁.numVertices} {σ₂ : Fin A₂.numVertices → Fin B₂.numVertices}
    (h₁ : ∀ s ∈ A₁.faces, s.image σ₁ ∈ B₁.faces) (h₂ : ∀ s ∈ A₂.faces, s.image σ₂ ∈ B₂.faces)
    (hσ₁ : ∀ x, σ (f x) = f' (σ₁ x)) (hσ₂ : ∀ x, σ (g x) = g' (σ₂ x)) {s} (hs : s ∈ A.faces) :
    s.image σ ∈ B.faces := by
  rcases (hA.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · refine (hB.faces_iff _).2 (Or.inl ⟨_, h₁ t ht, ?_⟩)
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (hσ₁ x).symm
  · refine (hB.faces_iff _).2 (Or.inr ⟨_, h₂ t ht, ?_⟩)
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun x _ => (hσ₂ x).symm

/-- **Renumberings of the parts make one of the union.** -/
theorem IsCarried.exists_union (hT : IsSumSurface T T₁ T₂ q i₁ i₂ j₁ j₂)
    (hU : IsSumSurface U U₁ U₂ q a₁ a₂ j₁ j₂) (hν : Surjective (Sum.elim ν₁ ν₂))
    (hν₁ : ∀ y, q (Sum.inl (S₁.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₁ y))
    (hν₂ : ∀ y, q (Sum.inr (S₂.outCollar (⟨0, le_rfl⟩, y))) = S.outCollar (⟨0, le_rfl⟩, ν₂ y))
    (R₁ : IsCarried T₁ U₁ id (Equiv.refl ι₁) τ₁) (R₂ : IsCarried T₂ U₂ id (Equiv.refl ι₂) τ₂) :
    ∃ τ : Vertex T ≃ Vertex U, IsCarried T U id (Equiv.refl ι) τ ∧ (∀ x, τ (i₁ x) = a₁ (τ₁ x)) ∧
      ∀ x, τ (i₂ x) = a₂ (τ₂ x) := by
  obtain ⟨τ, e, R, h₁, h₂, he₁, he₂⟩ := Pieces.IsRelabelling.exists_union hT.closure hU.closure
    R₁.relabelling R₂.relabelling
  obtain rfl : e = Equiv.refl ι := Equiv.ext fun c => by
    obtain ⟨c | c, rfl⟩ := hT.closure.discs.2 c
    exacts [he₁ c, he₂ c]
  refine ⟨τ, ⟨R, fun s => ⟨fun hs => ?_, ?_⟩, ?_, side_iff_of_lt fun a b hc hab => ?_⟩, h₁, h₂⟩
  · have h := image_mem_of_isSumTriangulation hU.triangulation hT.triangulation (σ := τ.symm)
      (σ₁ := τ₁.symm) (σ₂ := τ₂.symm) (fun s => ((R₁.symm (e' := id) fun _ => rfl).faces_iff s).2)
      (fun s => ((R₂.symm (e' := id) fun _ => rfl).faces_iff s).2)
      (fun x => by rw [τ.symm_apply_eq, h₁, τ₁.apply_symm_apply])
      (fun x => by rw [τ.symm_apply_eq, h₂, τ₂.apply_symm_apply]) hs
    rwa [Finset.image_image, τ.symm_comp_self, Finset.image_id] at h
  · exact image_mem_of_isSumTriangulation hT.triangulation hU.triangulation
      (fun s => (R₁.faces_iff s).2) (fun s => (R₂.faces_iff s).2) h₁ h₂
  · exact ShortProofs.TuraevViro.point_of_map τ fun x hx hy =>
      hT.triangulation.point_of_comp hU.triangulation h₁ h₂ (φ := id) (φ₁ := id) (φ₂ := id)
        (fun _ => rfl) (fun _ => rfl) R₁.exists_point R₂.exists_point x hx hy
  · rcases (hT.triangulation.faces_iff _).1 (pair_mem_of_onCircles hc) with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self a {b})
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1
        (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rw [h₁, h₁]
      refine hU.triangulation.strictMono_left (R₁.lt_of_onCircles ?_
        (hT.triangulation.strictMono_left.lt_iff_lt.1 hab))
      exact hT.onCircles_of_left hν₁ hν₂ hν (Finset.insert_nonempty _ _)
        (by rwa [Finset.image_insert, Finset.image_singleton])
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self a {b})
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1
        (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rw [h₂, h₂]
      refine hU.triangulation.strictMono_right (R₂.lt_of_onCircles ?_
        (hT.triangulation.strictMono_right.lt_iff_lt.1 hab))
      exact hT.onCircles_of_right hν₁ hν₂ hν (Finset.insert_nonempty _ _)
        (by rwa [Finset.image_insert, Finset.image_singleton])

end Union

end ShortProofs.TuraevViroExtended.Vectors
