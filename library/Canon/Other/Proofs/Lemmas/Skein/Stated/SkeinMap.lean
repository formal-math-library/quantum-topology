import Canon.Other.Proofs.Lemmas.Skein.TangleMap
import Canon.Other.Proofs.Skein.Stated.Algebra

/-!
# Stated skein algebras under diffeomorphisms

An orientation preserving diffeomorphism of surfaces with boundary carries isotopies, stackings
and the defining relations to themselves, so it induces a homomorphism of stated skein algebras.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  [IsManifold (𝓡∂ 2) ∞ F']
  (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F')

/-- The map of framed points over a diffeomorphism. -/
def framedMap : FramedPoint F → FramedPoint F' :=
  tangentMap thickeningModel thickeningModel (thickMap ψ)

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma proj_framedMap (q : FramedPoint F) : (framedMap ψ q).proj = (ψ q.proj.1, q.proj.2) := rfl

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma vector_framedMap (q : FramedPoint F) :
    (framedMap ψ q).vector = (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ q.proj.1 q.vector.1, q.vector.2) :=
  mfderiv_thickMap ψ q.proj q.vector

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma framedMap_heightMap (a b : ℝ) (q : FramedPoint F) :
    framedMap ψ (heightMap a b q) = heightMap a b (framedMap ψ q) :=
  framedPoint_ext rfl <| by
    show _ = ((framedMap ψ q).vector.1, a * (framedMap ψ q).vector.2)
    rw [vector_framedMap, vector_framedMap]
    rfl

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
/-- Framed points taken back and forth along a diffeomorphism. -/
lemma framedMap_symm_apply (q : FramedPoint F') : framedMap ψ (framedMap ψ.symm q) = q := by
  refine (congrFun (tangentMap_comp (g := thickMap ψ)
    ((contMDiff_thickMap ψ).mdifferentiable (by simp))
    ((contMDiff_thickMap ψ.symm).mdifferentiable (by simp))) q).symm.trans ?_
  rw [show thickMap ψ ∘ thickMap ψ.symm = id from
    funext fun z => Prod.ext (ψ.apply_symm_apply z.1) rfl, tangentMap_id]
  rfl

lemma isTangleBand_map {n m : ℕ} {l : Fin n → ℝ → FramedPoint F} {a : Fin m → ℝ → FramedPoint F}
    (h : IsTangleBand l a) :
    IsTangleBand (fun i t => framedMap ψ (l i t)) fun i t => framedMap ψ (a i t) :=
  (Tangle.map ⟨n, m, l, a, h⟩ ψ).isTangleBand

/-- The image of a stated tangle, the signs travelling with the ends. -/
def StatedTangle.map (α : StatedTangle F) : StatedTangle F' :=
  ⟨Tangle.map α.toTangle ψ, α.state⟩

lemma StatedTangle.support_map (α : StatedTangle F) :
    (α.map ψ).support = framedMap ψ '' α.support := by
  simp only [Tangle.support, StatedTangle.map, Tangle.map, image_union, image_iUnion,
    ← range_comp, image_image]
  rfl

lemma StatedTangle.statedEnds_map (α : StatedTangle F) :
    (α.map ψ).statedEnds =
      (fun q : (F × ℝ) × ℤˣ => ((ψ q.1.1, q.1.2), q.2)) '' α.statedEnds :=
  (range_comp (fun q : (F × ℝ) × ℤˣ => ((ψ q.1.1, q.1.2), q.2))
    fun p : α.End => ((α.endPoint p).proj, α.state p))

lemma StatedTangle.IsotopyStep.map {α β : StatedTangle F} (h : α.IsotopyStep β) :
    (α.map ψ).IsotopyStep (β.map ψ) := by
  obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hs⟩ := h
  have hm := (contMDiff_thickMap ψ).contMDiff_tangentMap (m := ∞) (by simp)
  exact ⟨e, r, ⟨e', r', fun i p => framedMap ψ (Φ i p), fun i p => framedMap ψ (Ψ i p),
    fun i => hm.comp (hΦ i), fun i => hm.comp_contMDiffOn (hΨ i),
    fun s => isTangleBand_map ψ (hb s), fun i t => congrArg (framedMap ψ) (h0 i t),
    fun i t ht => congrArg (framedMap ψ) (h0' i t ht),
    fun i t => congrArg (framedMap ψ) (h1 i t),
    fun i t ht => congrArg (framedMap ψ) (h1' i t ht)⟩, hs⟩

lemma StatedTangle.IsIsotopic.map {α β : StatedTangle F} (h : α.IsIsotopic β) :
    (α.map ψ).IsIsotopic (β.map ψ) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.map ψ)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Carrying a stated tangle back along a diffeomorphism and then along it gives it again. -/
lemma StatedTangle.map_symm_map (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (A : StatedTangle F') :
    StatedTangle.map ψ (StatedTangle.map ψ.symm A) = A := by
  obtain ⟨⟨n, m, l, a, hb⟩, st⟩ := A
  have hl : (fun i t => framedMap ψ (framedMap ψ.symm (l i t))) = l :=
    funext fun i => funext fun t => framedMap_symm_apply ψ _
  have ha : (fun i t => framedMap ψ (framedMap ψ.symm (a i t))) = a :=
    funext fun i => funext fun t => framedMap_symm_apply ψ _
  simp only [StatedTangle.map, Tangle.map]
  congr 1
  congr 1

lemma StatedTangle.map_stack (α β : StatedTangle F) :
    (α.stack β).map ψ = (α.map ψ).stack (β.map ψ) := by
  have h : ∀ {n m : ℕ} (f : Fin n → ℝ → FramedPoint F) (g : Fin m → ℝ → FramedPoint F),
      (fun i t => framedMap ψ (Fin.append (fun i t => heightMap (1/2) (1/2) (f i t))
        (fun i t => heightMap (1/2) 0 (g i t)) i t)) =
      Fin.append (fun i t => heightMap (1/2) (1/2) (framedMap ψ (f i t)))
        fun i t => heightMap (1/2) 0 (framedMap ψ (g i t)) := by
    intro n m f g
    funext i t
    induction i using Fin.addCases <;> simp [framedMap_heightMap]
  simp only [StatedTangle.map, StatedTangle.stack, Tangle.map]
  congr 2
  · exact h _ _
  · exact h _ _

/-- The map of isotopy classes over a diffeomorphism, as a homomorphism for stacking. -/
def TangleClass.mapHom : TangleClass F →* TangleClass F' where
  toFun := Quotient.map (StatedTangle.map ψ) fun _ _ h => StatedTangle.IsIsotopic.map ψ h
  map_one' := congrArg TangleClass.mk <| by
    simp only [StatedTangle.map, StatedTangle.empty, Tangle.map, Tangle.empty]
    congr 2 <;> exact funext fun i => i.elim0
  map_mul' x y := Quotient.inductionOn₂ x y fun α β =>
    congrArg TangleClass.mk (StatedTangle.map_stack ψ α β)

section Columns

variable {π : EuclideanSpace ℝ (Fin 3) → F} {box : Set (EuclideanSpace ℝ (Fin 3))} {c r : ℝ}
  {K : Set (FramedPoint F)}

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma IsColumn.map (h : IsColumn π box c r K) :
    IsColumn (ψ ∘ π) box c r (framedMap ψ '' K) := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨p, hp, e⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact Set.disjoint_left.1 h.2.2.2 ⟨k, hk, rfl⟩ ⟨p, hp, Prod.ext (ψ.injective e₁) e₂⟩

omit [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F'] in
lemma IsHeightGap.map {x : F} (h : IsHeightGap x c r K) :
    IsHeightGap (ψ x) c r (framedMap ψ '' K) := by
  rintro _ ⟨k, hk, rfl⟩ hs
  refine h k hk ?_
  simpa [proj_framedMap] using hs.map ψ.symm

lemma AgreesInColumn.map {E : Set ((F × ℝ) × ℤˣ)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {α : StatedTangle F}
    (h : AgreesInColumn π box c r K E S e α) :
    AgreesInColumn (ψ ∘ π) box c r (framedMap ψ '' K)
      ((fun q : (F × ℝ) × ℤˣ => ((ψ q.1.1, q.1.2), q.2)) '' E) S e (α.map ψ) := by
  constructor
  · rw [StatedTangle.support_map, h.1, image_union, columnPiece, columnPiece, image_image]
    congr 1
    refine image_congr fun p _ => framedPoint_ext rfl ?_
    rw [vector_framedMap]
    exact Prod.ext (map_zero _) rfl
  · rw [StatedTangle.statedEnds_map, h.2, image_union, columnEnds, columnEnds, image_image]
    rfl

end Columns

variable {o : ManifoldOrientation (𝓡∂ 2) F} {o' : ManifoldOrientation (𝓡∂ 2) F'} {ψ}
  (hψ : IsOrientationPreserving o o' ψ)

include hψ in
lemma isPositiveFrame_differential_comp {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → F} {p : M} (hf : MDifferentiableAt J (𝓡∂ 2) f p)
    {v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) → E}
    (h : IsPositiveFrame (o.orient (f p)) fun i => differential J (𝓡∂ 2) f p (v i)) :
    IsPositiveFrame (o'.orient (ψ (f p))) fun i => differential J (𝓡∂ 2) (ψ ∘ f) p (v i) := by
  obtain ⟨hd, h'⟩ := hψ (f p)
  have := (h' _).1 h
  refine (congrArg (IsPositiveFrame (o'.orient (ψ (f p)))) (funext fun i => ?_)).mp this
  exact (congrArg (fun L => L (v i))
    (mfderiv_comp p (ψ.contMDiff.mdifferentiableAt (by simp)) hf)).symm

include hψ in
lemma IsPositivePlaneChart.map {f : EuclideanSpace ℝ (Fin 2) → F}
    (h : IsPositivePlaneChart o f) : IsPositivePlaneChart o' (ψ ∘ f) :=
  ⟨ψ.toHomeomorph.isOpenEmbedding.comp h.1, ψ.contMDiff.comp h.2.1, fun p =>
    isPositiveFrame_differential_comp hψ (h.2.1.mdifferentiableAt (by simp)) (h.2.2 p)⟩

include hψ in
lemma IsPositiveHalfPlaneChart.map {f : EuclideanHalfSpace 2 → F}
    (h : IsPositiveHalfPlaneChart o f) : IsPositiveHalfPlaneChart o' (ψ ∘ f) :=
  ⟨ψ.toHomeomorph.isOpenEmbedding.comp h.1, ψ.contMDiff.comp h.2.1, fun p =>
    isPositiveFrame_differential_comp hψ (h.2.1.mdifferentiableAt (by simp)) (h.2.2 p)⟩

namespace StatedSkeinAlgebra

variable {R : Type*} [CommRing R]

/-- The linear extension to combinations of tangles. -/
def tangleModuleMap (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') : TangleModule F R →ₐ[R] TangleModule F' R :=
  MonoidAlgebra.mapDomainAlgHom R R (TangleClass.mapHom ψ)

lemma tangleModuleMap_freeClass (α : StatedTangle F) :
    tangleModuleMap ψ (freeClass R α) = freeClass R (α.map ψ) :=
  MonoidAlgebra.mapDomain_single

variable (o o') in
include hψ in
lemma tangleModuleMap_mem {u : Rˣ} {x : TangleModule F R}
    (hx : x ∈ kauffmanRelators o (u ^ 2) ∪ boundaryRelators o u) :
    tangleModuleMap ψ x ∈ kauffmanRelators o' (u ^ 2) ∪ boundaryRelators o' u := by
  rcases hx with (⟨α, αA, αB, ⟨f, c, r, K, E, hf, hc, h₀, h₁, h₂⟩, rfl⟩ |
      ⟨β, α, ⟨f, c, r, hf, hc, h₀⟩, rfl⟩) |
    (⟨β, α, ⟨f, c, r, hf, hc, hg, h₀⟩, rfl⟩ | ⟨ε, β, α, ⟨f, c, r, hf, hc, hg, h₀⟩, rfl⟩) |
    ⟨α, α', β, ⟨f, c, r, K, E, hf, hc, hg, h₀, h₁, h₂⟩, rfl⟩
  · exact .inl (.inl ⟨_, _, _, ⟨ψ ∘ f, c, r, _, _, hf.map hψ, hc.map ψ, h₀.map ψ, h₁.map ψ,
      h₂.map ψ⟩, by simp [map_sub, map_smul, tangleModuleMap_freeClass]⟩)
  · refine .inl (.inr ⟨β.map ψ, α.map ψ, ⟨ψ ∘ f, c, r, hf.map hψ, ?_, ?_⟩,
      by simp [map_add, map_smul, tangleModuleMap_freeClass]⟩)
    · simpa only [StatedTangle.support_map] using! hc.map ψ
    · simpa only [StatedTangle.support_map, StatedTangle.statedEnds_map] using! h₀.map ψ
  · refine .inr (.inl (.inl ⟨β.map ψ, α.map ψ, ⟨ψ ∘ f, c, r, hf.map hψ, ?_, ?_, ?_⟩,
      by simp [map_sub, map_smul, tangleModuleMap_freeClass]⟩))
    · simpa only [StatedTangle.support_map] using! hc.map ψ
    · simpa only [StatedTangle.support_map] using! hg.map ψ
    · simpa only [StatedTangle.support_map, StatedTangle.statedEnds_map] using! h₀.map ψ
  · refine .inr (.inl (.inr ⟨ε, β.map ψ, α.map ψ, ⟨ψ ∘ f, c, r, hf.map hψ, ?_, ?_, ?_⟩,
      tangleModuleMap_freeClass α⟩))
    · simpa only [StatedTangle.support_map] using! hc.map ψ
    · simpa only [StatedTangle.support_map] using! hg.map ψ
    · simpa only [StatedTangle.support_map, StatedTangle.statedEnds_map] using! h₀.map ψ
  · exact .inr (.inr ⟨_, _, _, ⟨ψ ∘ f, c, r, _, _, hf.map hψ, hc.map ψ, hg.map ψ, h₀.map ψ,
      h₁.map ψ, h₂.map ψ⟩, by simp [map_sub, map_smul, tangleModuleMap_freeClass]⟩)

variable (o o') in
include hψ in
lemma tangleModuleMap_mem_relatorIdeal {u : Rˣ} {x : TangleModule F R}
    (hx : x ∈ relatorIdeal (isStackClosed_statedRelators o u)) :
    tangleModuleMap ψ x ∈ relatorIdeal (isStackClosed_statedRelators o' u) := by
  change x ∈ Submodule.span R (kauffmanRelators o (u ^ 2) ∪ boundaryRelators o u) at hx
  show tangleModuleMap ψ x ∈ Submodule.span R (kauffmanRelators o' (u ^ 2) ∪ boundaryRelators o' u)
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span (tangleModuleMap_mem o o' hψ h)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- An orientation preserving diffeomorphism carries the stated skein algebra of its source to
that of its target. -/
def mapHom (hψ : IsOrientationPreserving o o' ψ) (u : Rˣ) :
    StatedSkeinAlgebra o u →ₐ[R] StatedSkeinAlgebra o' u :=
  Ideal.Quotient.liftₐ (relatorIdeal (isStackClosed_statedRelators o u))
    ((Ideal.Quotient.mkₐ R (relatorIdeal (isStackClosed_statedRelators o' u))).comp
      (tangleModuleMap ψ))
    fun _ hx => Ideal.Quotient.eq_zero_iff_mem.2 (tangleModuleMap_mem_relatorIdeal o o' hψ hx)

lemma mapHom_mk (u : Rˣ) (α : StatedTangle F) :
    mapHom hψ u (mk o u α) = mk o' u (α.map ψ) :=
  congrArg (Ideal.Quotient.mk _) (tangleModuleMap_freeClass α)

end StatedSkeinAlgebra

end Canon.Skein
