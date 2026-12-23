/-
The value of an identity class between a triangulated surface and its renumbering.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.Circles
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.RenumberMap
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RenumberOrder
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Proofs.RangeValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Transport
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueEquiv

/-!
# Renumbered surfaces

A triangulated cobordism is renumbered so that its target is a renumbered copy of a surface which
keeps the order on the circles.  So a triangulated identity class between a surface and such a copy
has the projector followed by the relabelling as its value.

## Main results

* `exists_renumberedCylinder`: the renumbered cobordism and its map.
* `value_eq_relabel_comp_projector`: the value of an identity class.
-/

universe w v u

noncomputable section

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex
open ShortProofs.TuraevViro (rangeValue)
open scoped Manifold ContDiff

namespace ShortProofs.TuraevViroExtended.Pieces

variable {N : BordismB.ClosedOrientedManifold 1} {ι : Type} [Fintype ι] {p : ι → N.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {W : TwoBordism S S'}
  {T : SurfaceTriangulation false S p} {T₁ T₂ : SurfaceTriangulation false S' p}

omit [Fintype ι] in
/-- A vertex of both ends of a triangulated cobordism is on the circles. -/
theorem onCircles_of_mem_range_source (K : CobordismTriangulation W T T₁)
    {b : Fin T₁.triangulation.numVertices}
    (hb : K.relative.target b ∈ range K.relative.source) : T₁.OnCircles {b} := by
  classical
  obtain ⟨a, ha⟩ := hb
  obtain ⟨j, d, hd, hsub⟩ := K.relative.common_faces {a} (T.triangulation.singleton_mem a) {b}
    (T₁.triangulation.singleton_mem b) (by rw [Finset.image_singleton, Finset.image_singleton, ha])
  have hmem : (K.relative.source d.1.1, K.relative.source d.1.2) ∈
      (StringNet.walk T.closure.toMap (T.closure.base.1 (Sum.inr j))).map
        fun d => (K.relative.source d.1.1, K.relative.source d.1.2) := List.mem_map.2 ⟨d, hd, rfl⟩
  rw [K.relative.disc_sides j, List.mem_map] at hmem
  obtain ⟨d', hd', he⟩ := hmem
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 he
  have hface : T₁.closure.face d' = Sum.inr j :=
    ((StringNet.mem_walk_iff _ _ _).1 hd').trans (T₁.closure.base.2 _)
  obtain ⟨x, y, hxy, hpos⟩ := (onCircles_pair_iff d').2 (Or.inl ⟨j, hface⟩)
  refine ⟨x, y, hxy, fun v hv => hpos v ?_⟩
  obtain rfl := Finset.mem_singleton.1 hv
  have ha' := hsub (Finset.mem_singleton_self a)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha' h₁ h₂ ⊢
  rcases ha' with rfl | rfl
  · exact Or.inl (K.relative.target_strictMono.injective (ha.symm.trans h₁.symm))
  · exact Or.inr (K.relative.target_strictMono.injective (ha.symm.trans h₂.symm))

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (Y : ι → Center C)
  {σ : Fin T₁.triangulation.numVertices ≃ Fin T₂.triangulation.numVertices}
  (h : IsRelabelling T₁.closure T₂.closure σ (Equiv.refl ι))
  (hfaces : ∀ s, s.image σ ∈ T₂.triangulation.faces ↔ s ∈ T₁.triangulation.faces)
  (hpoint : ∀ (y : T₁.triangulation.complex.stdRealization)
    (y' : T₂.triangulation.complex.stdRealization),
    (∀ a, (y' : Fin T₂.triangulation.numVertices → ℝ) (σ a) =
      (y : Fin T₁.triangulation.numVertices → ℝ) a) →
    T₂.triangulation.toHomeomorph y' = T₁.triangulation.toHomeomorph y)
  (hord : StrictMonoOn σ {a | T₁.OnCircles {a}})

omit [Fintype ι] in
include h hfaces hpoint hord in
/-- **A triangulated cobordism renumbered at its target**: the map is followed by the
relabelling. -/
theorem exists_renumberedCylinder (K : CobordismTriangulation W T T₁) :
    ∃ K₂ : CobordismTriangulation W T T₂, K₂.relative.map k Y r D =
      (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ K.relative.map k Y r D := by
  classical
  obtain ⟨f, hfs, hft⟩ := exists_perm_amalgam K.relative.source_strictMono
    K.relative.target_strictMono σ fun b b' hb hb' hlt =>
      hord (onCircles_of_mem_range_source K hb) (onCircles_of_mem_range_source K hb') hlt
  set o := orientBy false W.orientation
  set U := reindex K.triangulation f with hU
  have hiff : ∀ w : Fin 4 → Fin K.triangulation.numVertices,
      U.IsPositiveOrderingOver o (Quot.mk _) (fun i => f (w i)) ↔
        K.triangulation.IsPositiveOrderingOver o (Quot.mk _) w := fun w =>
    isPositiveOrderingOver_reindex_iff o (Quot.mk _) K.triangulation f w
  have hsmooth : U.IsSmoothlyOrientable o (Quot.mk _) 3 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces K.triangulation f hs
    have hc : (t.image f).card = t.card := Finset.card_image_of_injective _ f.injective
    have hsm : K.triangulation.IsSmoothlyOrientable o (Quot.mk _) 3 := fun t ht => by
      refine ⟨K.relative.isOrientation.2.2.2.2 t ht, fun h4 => ?_⟩
      obtain ⟨u, hu, huinj⟩ : ∃ u : Fin 4 → Fin K.triangulation.numVertices,
          Finset.univ.image u = t ∧ Function.Injective u := by
        obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.1 h4
        refine ⟨![a, b, c, d], by ext x; simp [Fin.exists_fin_succ, eq_comm], fun i j hij => ?_⟩
        fin_cases i <;> fin_cases j <;> first | rfl | simp_all
      by_cases hpos : u ∈ {s | K.triangulation.IsPositiveOrderingOver o (Quot.mk _) s}
      · exact ⟨u, hu, hpos⟩
      · refine ⟨u ∘ Equiv.swap 0 1, ?_, ?_⟩
        · rw [← Finset.image_image, Finset.image_univ_equiv, hu]
        · exact (K.relative.isOrientation.2.1 u huinj (hu ▸ ht) _).2
            (iff_of_false hpos (by rw [Equiv.Perm.sign_swap (by decide)]; decide))
    refine ⟨hc.trans_le (hsm t ht).1, fun h4 => ?_⟩
    obtain ⟨u, hu, hpos⟩ := (hsm t ht).2 (hc.symm.trans h4)
    exact ⟨fun i => f (u i), by rw [← hu, Finset.image_image]; rfl, (hiff u).2 hpos⟩
  have hmapf : ∀ {n : ℕ} (g : Fin n → Fin K.triangulation.numVertices) (z : stdSimplex ℝ (Fin n))
      (v : Fin K.triangulation.numVertices),
      (stdSimplex.map (f ∘ g) z : Fin K.triangulation.numVertices → ℝ) (f v) =
        (stdSimplex.map g z).1 v := fun g z v => by
    rw [← stdSimplex.map_comp_apply]
    exact map_apply_injective f.injective _ v
  have hsp : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map (f ∘ K.relative.source) x : Fin U.numVertices → ℝ) ∈
        U.complex.stdRealization),
      U.toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
    intro x hx hy
    have hy₀ := TuraevViro.CobordismTriangulation.map_mem_stdRealization K.relative.source
      (fun s hs => K.relative.image_source_mem s hs) x hx
    refine (reindex_apply K.triangulation f ⟨_, hy₀⟩ ⟨_, hy⟩ fun v => ?_).trans
      (K.source_point x hx hy₀)
    exact hmapf _ x v
  have hsymm : ∀ s ∈ T₂.triangulation.faces, s.image σ.symm ∈ T₁.triangulation.faces := by
    intro s hs
    rw [← hfaces, Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    exact hs
  have htp : ∀ (x : stdSimplex ℝ (Fin T₂.triangulation.numVertices))
      (hx : (x : Fin T₂.triangulation.numVertices → ℝ) ∈ T₂.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map (f ∘ K.relative.target ∘ σ.symm) x : Fin U.numVertices → ℝ) ∈
        U.complex.stdRealization),
      U.toHomeomorph ⟨_, hy⟩ =
        Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T₂.triangulation.toHomeomorph ⟨_, hx⟩)) := by
    intro x hx hy
    have hx₁ := TuraevViro.CobordismTriangulation.map_mem_stdRealization σ.symm
      (L := T₁.triangulation.complex) (fun s hs => hsymm s hs) x hx
    have hy₀ := TuraevViro.CobordismTriangulation.map_mem_stdRealization K.relative.target
      (fun s hs => K.relative.image_target_mem s hs) _ hx₁
    refine (reindex_apply K.triangulation f ⟨_, hy₀⟩ ⟨_, hy⟩ fun v => ?_).trans
      ((K.target_point _ hx₁ hy₀).trans ?_)
    · refine (hmapf _ x v).trans ?_
      rw [← stdSimplex.map_comp_apply]
      rfl
    · refine congrArg (fun q => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, q))) ?_
      refine (hpoint ⟨_, hx₁⟩ ⟨_, hx⟩ fun a => ?_).symm
      show (x : Fin T₂.triangulation.numVertices → ℝ) (σ a) = _
      conv_rhs => rw [← σ.symm_apply_apply a]
      exact (map_apply_injective σ.symm.injective x (σ a)).symm
  obtain ⟨R, hRs, hRt⟩ := exists_relativeComplex_of_points W U hsmooth (f ∘ K.relative.source)
    (f ∘ K.relative.target ∘ σ.symm) hfs hft
    (fun a ha => (congrArg (· ∈ U.faces) Finset.image_image).mp
      ((mem_reindex_faces K.triangulation f).2 (K.relative.image_source_mem a ha)))
    (fun a ha => by
      have hm := (mem_reindex_faces K.triangulation f).2
        (K.relative.image_target_mem _ (hsymm a ha))
      have e : ((a.image σ.symm).image K.relative.target).image f =
          a.image (f ∘ K.relative.target ∘ σ.symm) := by
        rw [Finset.image_image, Finset.image_image]
        rfl
      exact (congrArg (· ∈ U.faces) e).mp hm)
    hsp htp
  refine ⟨⟨U, R, hRs ▸ hsp, hRt ▸ htp⟩, ?_⟩
  have hL : U.complex.toPreAbstractSimplicialComplex =
      K.triangulation.complex.toPreAbstractSimplicialComplex.map f := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces K.triangulation f hs
      exact mem_faces_map.2 ⟨t, ht, rfl⟩
    · intro hs
      obtain ⟨t, ht, rfl⟩ := mem_faces_map.1 hs
      exact (mem_reindex_faces K.triangulation f).2 ht
  have key : ∀ {L' : PreAbstractSimplicialComplex (Fin K.triangulation.numVertices)}
      {Q' : Set (Fin 4 → Fin K.triangulation.numVertices)}
      (_ : L' = K.triangulation.complex.toPreAbstractSimplicialComplex.map f)
      (R : RelativeComplex T.closure T₂.closure L' Q')
      (_ : R.source = f ∘ K.relative.source)
      (_ : R.target = f ∘ K.relative.target ∘ σ.symm)
      (_ : ∀ w : Fin 4 → Fin K.triangulation.numVertices, f ∘ w ∈ Q' ↔
        K.triangulation.IsPositiveOrderingOver o (Quot.mk _) w),
      R.map k Y r D =
        (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ K.relative.map k Y r D := by
    rintro _ Q' rfl R hs ht hQ
    exact map_renumber h K.relative R (fun a => congrFun hs a)
      (fun a => (congrFun ht (σ a)).trans (by simp)) k Y (fun w _ _ => hQ w) r D
  exact key hL R hRs hRt fun w => hiff w

variable {T₀ : SurfaceTriangulation false S' p} {W₀ : TwoBordism S' S'} (hD₀ : D.1 ≠ 0)

omit [Fintype ι] in
include hfaces hpoint hord in
/-- Renumbering keeping the order on the circles carries the circles along. -/
theorem isCircleMap_renumbering : SurfaceTriangulation.IsCircleMap T₁ T₂ σ := by
  classical
  refine ⟨hord, fun x y ⟨hx, he⟩ => ?_⟩
  have hx' := TuraevViro.CobordismTriangulation.map_mem_stdRealization σ
    (L := T₂.triangulation.complex) (fun s hs => (hfaces s).2 hs) x hx
  exact ⟨hx', (hpoint ⟨_, hx⟩ ⟨_, hx'⟩ fun a => map_apply_injective σ.injective x a).trans he⟩

include h hfaces hpoint hord hD₀ in
/-- **An identity class between a surface and its renumbering** has the projector followed by
the relabelling as its value. -/
theorem value_eq_relabel_comp_projector
    (hW₀ : TwoBordism.Class.mk W₀ = TwoBordism.Class.id S')
    (K : CobordismTriangulation W₀ T₁ T₂) :
    K.value k Y r D = (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ
      T₁.closure.projector k Y ⟨r.1, r.2.1⟩ := by
  classical
  have hno : T₁.HaveNoCommonChord T₁ := fun φ hφ a ha hv _ =>
    K.haveNoCommonChord σ (isCircleMap_renumbering hfaces hpoint hord) a ha hv ((hfaces a).2 ha)
  obtain ⟨K₀⟩ := ShortProofs.TuraevViroExtended.nonempty_cobordismTriangulation W₀
    (SurfaceTriangulation.AgreeOnCircles.refl T₁) hno
  obtain ⟨K₂, hK₂⟩ := exists_renumberedCylinder k r D Y h hfaces hpoint hord K₀
  rw [CobordismTriangulation.value,
    ShortProofs.TVInvariance.map_eq_of_mk_eq_mk Y r D hD₀ rfl K K₂, hK₂]
  refine LinearMap.ext fun x => ?_
  refine (LinearMap.congr_fun (h.relabel_comp_projector k Y ⟨r.1, r.2.1⟩)
    (K₀.relative.map k Y r D x)).symm.trans ?_
  exact congrArg (h.relabel k Y ⟨r.1, r.2.1⟩)
    (LinearMap.congr_fun (projector_comp_map_identity k r D hD₀ hW₀ K₀ Y) x)

include h hfaces hpoint hord hD₀ in
/-- **On the image of the projector it is the relabelling.** -/
theorem coe_rangeValue_eq_relabel (hW₀ : TwoBordism.Class.mk W₀ = TwoBordism.Class.id S')
    (K : CobordismTriangulation W₀ T₁ T₂)
    (x : LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩)) :
    (rangeValue k r D K Y x : T₂.closure.space k Y) = h.relabel k Y ⟨r.1, r.2.1⟩ x.1 := by
  rw [ShortProofs.TuraevViro.coe_rangeValue,
    value_eq_relabel_comp_projector k r D Y h hfaces hpoint hord hD₀ hW₀ K]
  exact congrArg (h.relabel k Y ⟨r.1, r.2.1⟩)
    ((ShortProofs.TuraevViroExtended.mem_range_projector_iff k _ _
      (ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀) Y _).1 x.2)

end ShortProofs.TuraevViroExtended.Pieces
