/-
A triangulated cobordism read through a diffeomorphism of the circles, renumbered at both ends.
-/
import Canon.Lemmas.Bordism.Oriented.TwoSideRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.WhiskeredTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelRange
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelTube
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.RenumberEnds
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Renumber

/-!
# Moved triangulated cobordisms

A diffeomorphism of the circles reads a cobordism between two surfaces as one between the moved
surfaces.  When the vertices of the two surfaces are renumbered keeping the directions of the
sides of the discs, its triangulations are renumbered at both ends, and the state sum commutes
with the relabellings.

## Main results

* `source_eq_target_of_isRelabelling`: the common vertices correspond.
* `exists_movedTriangulation`: **the moved triangulation and its state sum.**
-/

universe w v u

noncomputable section

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro.Excision (CellRelabel)
open scoped Manifold ContDiff

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)
open BordismB.ClosedOrientedManifold (OrientedDiffeo)

section Common

variable {n n' m n₁ n₁' m₁ : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι' → Fin n₁} {K₁' : PreAbstractSimplicialComplex (Fin n₁')}
  {P₁' : Set (Fin 3 → Fin n₁')} {v₁' : ι' → Fin n₁'} {S : DiscClosure K P v}
  {T : DiscClosure K' P' v'} {S₁ : DiscClosure K₁ P₁ v₁} {T₁ : DiscClosure K₁' P₁' v₁'}
  {L : PreAbstractSimplicialComplex (Fin m)} {Q : Set (Fin 4 → Fin m)}
  {L₁ : PreAbstractSimplicialComplex (Fin m₁)} {Q₁ : Set (Fin 4 → Fin m₁)}
  {σ₀ : Fin n ≃ Fin n₁} {σ : Fin n' ≃ Fin n₁'} {e : ι ≃ ι'}

/-- The sides of a disc go to the sides of its image. -/
theorem map_walk_mapDart (h : IsRelabelling S S₁ σ₀ e) (j : ι) :
    (walk S.toMap (S.base.1 (Sum.inr j))).map h.mapDart =
      walk S₁.toMap (S₁.base.1 (Sum.inr (e j))) :=
  CellRelabel.map_walk_dart h.cells S₁.orientation (Subtype.ext (h.discBase j).symm)

/-- **Vertices shared by the two ends stay shared**: they are vertices of the discs, and the
sides of the discs of the two ends agree in every complex between them. -/
theorem source_eq_target_of_isRelabelling (h₀ : IsRelabelling S S₁ σ₀ e)
    (h : IsRelabelling T T₁ σ e) (W : RelativeComplex S T L Q) (R : RelativeComplex S₁ T₁ L₁ Q₁)
    {a : Fin n} {b : Fin n'} (ha : {a} ∈ K.faces) (hb : {b} ∈ K'.faces)
    (hab : W.source a = W.target b) : R.source (σ₀ a) = R.target (σ b) := by
  classical
  obtain ⟨j, d, hd, hsub⟩ := W.common_faces {a} ha {b} hb
    (by rw [Finset.image_singleton, Finset.image_singleton, hab])
  have hW := W.disc_sides j
  have hR := R.disc_sides (e j)
  rw [← map_walk_mapDart h₀ j, ← map_walk_mapDart h j, List.map_map, List.map_map] at hR
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hlen := congrArg List.length hW
  simp only [List.length_map] at hlen
  have hi' : i < (walk T.toMap (T.base.1 (Sum.inr j))).length := hlen ▸ hi
  have e₁ := List.getElem_of_eq hW (i := i) (by simpa using hi)
  have e₂ := List.getElem_of_eq hR (i := i) (by simpa using hi)
  simp only [List.getElem_map, Function.comp_apply, Prod.mk.injEq] at e₁ e₂
  have hmem := hsub (Finset.mem_singleton_self a)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hm | hm
  · have hb' : b = ((walk T.toMap (T.base.1 (Sum.inr j)))[i]).1.1 :=
      W.target_strictMono.injective (hab.symm.trans ((congrArg W.source hm).trans e₁.1))
    rw [hm, hb']
    exact e₂.1
  · have hb' : b = ((walk T.toMap (T.base.1 (Sum.inr j)))[i]).1.2 :=
      W.target_strictMono.injective (hab.symm.trans ((congrArg W.source hm).trans e₁.2))
    rw [hm, hb']
    exact e₂.2

end Common

/-- A numbering that increases on both ends, read in the orders of two renumberings which agree
on the common vertices. -/
theorem exists_perm_amalgam_ends {n n' n₁ n₁' m : ℕ} {src : Fin n → Fin m}
    (hsrc : Function.Injective src) {tgt : Fin n' → Fin m} (htgt : Function.Injective tgt)
    (σ₀ : Fin n ≃ Fin n₁) (σ : Fin n' ≃ Fin n₁')
    (hagree : ∀ a a' b b', src a = tgt b → src a' = tgt b' → (σ₀ a < σ₀ a' ↔ σ b < σ b')) :
    ∃ f : Fin m ≃ Fin m, StrictMono (f ∘ src ∘ σ₀.symm) ∧ StrictMono (f ∘ tgt ∘ σ.symm) := by
  classical
  -- first any numbering increasing on the first end, then the amalgam with the second
  have hext : ∀ {l : ℕ} (g : Fin l → Fin m), Function.Injective g →
      ∃ q : Fin m ≃ Fin m, StrictMono (q ∘ g) := fun {l} g hg => by
    obtain ⟨q, hq⟩ := DefectTQFT.exists_perm_strictMono
      (fun x : Fin m => toLex (extend g (fun c => (c : ℕ)) (fun _ => l) x, x))
      fun x y hxy => (Prod.ext_iff.1 (toLex.injective hxy)).2
    refine ⟨q, fun c c' hc => hq _ _ (Prod.Lex.lt_iff.2 (Or.inl ?_))⟩
    rw [hg.extend_apply, hg.extend_apply]
    exact hc
  obtain ⟨g₁, hg₁⟩ := hext (src ∘ σ₀.symm) (hsrc.comp σ₀.symm.injective)
  obtain ⟨q, hq⟩ := DefectTQFT.exists_perm_strictMono (fun c : Fin n' => g₁ (tgt c))
    (g₁.injective.comp htgt)
  have hmono : StrictMono fun c => g₁ (tgt (q.symm c)) := fun c c' hc => by
    by_contra hle
    rcases (not_lt.1 hle).eq_or_lt with he | hlt
    · exact hc.ne (q.symm.injective (htgt (g₁.injective he)).symm)
    · have := hq _ _ hlt
      rw [q.apply_symm_apply, q.apply_symm_apply] at this
      exact lt_asymm hc this
  obtain ⟨g₂, hs, ht⟩ := exists_perm_amalgam hg₁ hmono (q.symm.trans σ)
    fun c c' hc hc' hlt => by
      obtain ⟨a, ha⟩ := hc
      obtain ⟨a', ha'⟩ := hc'
      refine ((hagree _ _ _ _ (g₁.injective ha) (g₁.injective ha')).1 ?_)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine hg₁.lt_iff_lt.1 ?_
      rw [ha, ha']
      exact hmono hlt
  refine ⟨g₁.trans g₂, hs, ?_⟩
  have heq : g₂ ∘ (fun c => g₁ (tgt (q.symm c))) ∘ (q.symm.trans σ).symm =
      (g₁.trans g₂) ∘ tgt ∘ σ.symm := funext fun c => by simp
  exact heq ▸ ht

section Moved

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {N N₁ : BordismB.ClosedOrientedManifold 1} (g : OrientedDiffeo N N₁)
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {p : ι → N.carrier} {p₁ : ι' → N₁.carrier}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {S₁ S₁' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N₁}
  (Φ : CollarDiffeo (S.readOut g) S₁) (Φ' : CollarDiffeo (S'.readOut g) S₁')
  {W : TwoBordism S S'} {T : SurfaceTriangulation false S p} {T' : SurfaceTriangulation false S' p}
  {T₁ : SurfaceTriangulation false S₁ p₁} {T₁' : SurfaceTriangulation false S₁' p₁}
  {σ₀ : Fin T.triangulation.numVertices ≃ Fin T₁.triangulation.numVertices}
  {σ : Fin T'.triangulation.numVertices ≃ Fin T₁'.triangulation.numVertices} {e : ι ≃ ι'}
  (h₀ : IsRelabelling T.closure T₁.closure σ₀ e) (h : IsRelabelling T'.closure T₁'.closure σ e)
  (hfaces₀ : ∀ s, s.image σ₀ ∈ T₁.triangulation.faces ↔ s ∈ T.triangulation.faces)
  (hfaces : ∀ s, s.image σ ∈ T₁'.triangulation.faces ↔ s ∈ T'.triangulation.faces)
  (hpt₀ : ∀ (y : T.triangulation.complex.stdRealization)
    (y' : T₁.triangulation.complex.stdRealization),
    (∀ a, (y' : Fin T₁.triangulation.numVertices → ℝ) (σ₀ a) =
      (y : Fin T.triangulation.numVertices → ℝ) a) →
    T₁.triangulation.toHomeomorph y' = Φ.toDiffeomorph (T.triangulation.toHomeomorph y))
  (hpt : ∀ (y : T'.triangulation.complex.stdRealization)
    (y' : T₁'.triangulation.complex.stdRealization),
    (∀ a, (y' : Fin T₁'.triangulation.numVertices → ℝ) (σ a) =
      (y : Fin T'.triangulation.numVertices → ℝ) a) →
    T₁'.triangulation.toHomeomorph y' = Φ'.toDiffeomorph (T'.triangulation.toHomeomorph y))
  (hdisc : ∀ j, ∀ d ∈ walk T.closure.toMap (T.closure.base.1 (Sum.inr j)),
    (d.1.2 < d.1.1 ↔ σ₀ d.1.2 < σ₀ d.1.1))
  (hagree : T₁.AgreeOnCircles T₁') (hno : T₁.HaveNoCommonChord T₁')

omit [Fintype ι] [Fintype ι'] in
/-- State sums that commute with relabellings give values between the images that do. -/
theorem rangeValue_rangeRelabel {W₁ : TwoBordism S₁ S₁'}
    (h₀ : IsRelabelling T.closure T₁.closure σ₀ e) (h : IsRelabelling T'.closure T₁'.closure σ e)
    (K : CobordismTriangulation W T T') (K₁ : CobordismTriangulation W₁ T₁ T₁') {Y : ι' → Center C}
    (hmap : K₁.relative.map k Y r D ∘ₗ (h₀.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap =
      (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ K.relative.map k (Y ∘ e) r D)
    (x : LinearMap.range (T.closure.projector k (Y ∘ e) ⟨r.1, r.2.1⟩)) :
    ShortProofs.TuraevViro.rangeValue k r D K₁ Y (h₀.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
      h.rangeRelabel k ⟨r.1, r.2.1⟩ Y
        (ShortProofs.TuraevViro.rangeValue k r D K (Y ∘ e) x) := by
  refine Subtype.ext ?_
  refine Eq.trans (congrArg (T₁'.closure.projector k Y ⟨r.1, r.2.1⟩)
    (LinearMap.congr_fun hmap x.1)) ?_
  exact (LinearMap.congr_fun (h.relabel_comp_projector k Y ⟨r.1, r.2.1⟩)
    (K.relative.map k (Y ∘ e) r D x.1)).symm

omit [Fintype ι] [Fintype ι'] in
include hfaces₀ hpt₀ in
/-- One end of a triangulation read on the moved surface: the faces and the points. -/
theorem renumberedEnd {X X₁ : Type} [TopologicalSpace X] [TopologicalSpace X₁]
    (ε : X ≃ₜ X₁) (V : TriangulationB X) (f : Fin V.numVertices ≃ Fin V.numVertices)
    (i : Fin T.triangulation.numVertices → Fin V.numVertices)
    (hi : ∀ a ∈ T.triangulation.faces, a.image i ∈ V.faces) (c : S.carrier → X)
    (c₁ : S₁.carrier → X₁) (hc : ∀ z, ε (c z) = c₁ (Φ.toDiffeomorph z))
    (hV : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map i x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization),
      V.toHomeomorph ⟨_, hy⟩ = c (T.triangulation.toHomeomorph ⟨_, hx⟩)) :
    (∀ a ∈ T₁.triangulation.faces,
        a.image (f ∘ i ∘ σ₀.symm) ∈ (reindex (V.mapHomeomorph ε) f).faces) ∧
      ∀ (x : stdSimplex ℝ (Fin T₁.triangulation.numVertices))
        (hx : (x : Fin T₁.triangulation.numVertices → ℝ) ∈ T₁.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map (f ∘ i ∘ σ₀.symm) x :
            Fin (reindex (V.mapHomeomorph ε) f).numVertices → ℝ) ∈
          (reindex (V.mapHomeomorph ε) f).complex.stdRealization),
        (reindex (V.mapHomeomorph ε) f).toHomeomorph ⟨_, hy⟩ =
          c₁ (T₁.triangulation.toHomeomorph ⟨_, hx⟩) := by
  classical
  have hsymm : ∀ a ∈ T₁.triangulation.faces, a.image σ₀.symm ∈ T.triangulation.faces := by
    intro a ha
    rw [← hfaces₀, Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
    exact ha
  refine ⟨fun a ha => ?_, fun x hx hy => ?_⟩
  · have := (mem_reindex_faces (V.mapHomeomorph ε) f).2 (hi _ (hsymm a ha))
    rwa [Finset.image_image, Finset.image_image] at this
  have hx' := TuraevViro.CobordismTriangulation.map_mem_stdRealization σ₀.symm
    (L := T.triangulation.complex) hsymm x hx
  have hy₀ := TuraevViro.CobordismTriangulation.map_mem_stdRealization i
    (L := V.complex) hi _ hx'
  refine (reindex_apply (V.mapHomeomorph ε) f ⟨_, hy₀⟩ ⟨_, hy⟩ fun u => ?_).trans ?_
  · show (stdSimplex.map (f ∘ i ∘ σ₀.symm) x : Fin V.numVertices → ℝ) (f u) =
      (stdSimplex.map i (stdSimplex.map σ₀.symm x)).1 u
    rw [← stdSimplex.map_comp_apply, ← stdSimplex.map_comp_apply]
    exact map_apply_injective f.injective _ u
  show ε (V.toHomeomorph ⟨_, hy₀⟩) = _
  rw [hV _ hx' hy₀, hc]
  refine congrArg c₁ (hpt₀ ⟨_, hx'⟩ ⟨_, hx⟩ fun a => ?_).symm
  show (x : Fin T₁.triangulation.numVertices → ℝ) (σ₀ a) = _
  conv_rhs => rw [← σ₀.symm_apply_apply a]
  exact (map_apply_injective σ₀.symm.injective x (σ₀ a)).symm

include h₀ h hfaces₀ hfaces hpt₀ hpt hdisc hagree hno in
/-- A triangulated cobordism carried by a diffeomorphism over the moves of its two surfaces, and
renumbered at both ends. -/
theorem exists_renumberedBothEnds (K : CobordismTriangulation W T T') (W₁ : TwoBordism S₁ S₁')
    (φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 2), (𝓡∂ 1).prod (𝓡∂ 2)⟯ W₁.carrier)
    (hφ : W.orientation.Preserves W₁.orientation φ) (ε : W.Collapsed ≃ₜ W₁.Collapsed)
    (hε : ∀ z, Quot.mk W₁.SameSegment (φ z) = ε (Quot.mk W.SameSegment z))
    (hs : ∀ z, φ (W.sourceCollar (⟨0, le_rfl⟩, z)) =
      W₁.sourceCollar (⟨0, le_rfl⟩, Φ.toDiffeomorph z))
    (ht : ∀ z, φ (W.targetCollar (⟨0, le_rfl⟩, z)) =
      W₁.targetCollar (⟨0, le_rfl⟩, Φ'.toDiffeomorph z)) :
    ∃ K₁ : CobordismTriangulation W₁ T₁ T₁', ∀ (Y : ι' → Center C) x,
        ShortProofs.TuraevViro.rangeValue k r D K₁ Y (h₀.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
          h.rangeRelabel k ⟨r.1, r.2.1⟩ Y
            (ShortProofs.TuraevViro.rangeValue k r D K (Y ∘ e) x) := by
  classical
  obtain ⟨Kseed⟩ :=
    ShortProofs.TuraevViroExtended.nonempty_cobordismTriangulation W₁ hagree hno
  have hcommon : ∀ a b, K.relative.source a = K.relative.target b →
      Kseed.relative.source (σ₀ a) = Kseed.relative.target (σ b) := fun a b =>
    source_eq_target_of_isRelabelling h₀ h K.relative Kseed.relative
      (T.triangulation.singleton_mem a) (T'.triangulation.singleton_mem b)
  obtain ⟨f, hfs, hft⟩ := exists_perm_amalgam_ends K.relative.source_strictMono.injective
    K.relative.target_strictMono.injective σ₀ σ fun a a' b b' hab hab' =>
      Kseed.relative.source_strictMono.lt_iff_lt.symm.trans
        ((iff_of_eq (congrArg₂ (· < ·) (hcommon a b hab) (hcommon a' b' hab'))).trans
          Kseed.relative.target_strictMono.lt_iff_lt)
  let o := orientBy false W.orientation
  let o₁ := orientBy false W₁.orientation
  let U₀ := K.triangulation.mapHomeomorph ε
  let U := reindex U₀ f
  have hiff₀ : ∀ w : Fin 4 → Fin K.triangulation.numVertices,
      U₀.IsPositiveOrderingOver o₁ (Quot.mk W₁.SameSegment) w ↔
        K.triangulation.IsPositiveOrderingOver o (Quot.mk W.SameSegment) w := fun w =>
    isPositiveOrderingOver_mapHomeomorph_iff K.triangulation ε
      φ hφ hε w
  have hiff : ∀ w : Fin 4 → Fin K.triangulation.numVertices,
      U.IsPositiveOrderingOver o₁ (Quot.mk W₁.SameSegment) (fun i => f (w i)) ↔
        K.triangulation.IsPositiveOrderingOver o (Quot.mk W.SameSegment) w := fun w =>
    (isPositiveOrderingOver_reindex_iff o₁ (Quot.mk W₁.SameSegment) U₀ f w).trans (hiff₀ w)
  have hsmooth : U.IsSmoothlyOrientable o₁ (Quot.mk W₁.SameSegment) 3 := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces U₀ f hs
    have hc : (t.image f).card = t.card := Finset.card_image_of_injective _ f.injective
    have hsm := isSmoothlyOrientable_of_triangulation K t ht
    refine ⟨hc.trans_le hsm.1, fun h4 => ?_⟩
    obtain ⟨u, hu, hpos⟩ := hsm.2 (hc.symm.trans h4)
    exact ⟨fun i => f (u i), by rw [← hu, Finset.image_image]; rfl, (hiff u).2 hpos⟩
  obtain ⟨himgS, hsp⟩ := renumberedEnd g Φ hfaces₀ hpt₀ ε K.triangulation f K.relative.source
    (fun a ha => K.relative.image_source_mem a ha)
    (fun z => Quot.mk W.SameSegment (W.sourceCollar (⟨0, le_rfl⟩, z)))
    (fun z => Quot.mk W₁.SameSegment (W₁.sourceCollar (⟨0, le_rfl⟩, z)))
    (fun z => (hε _).symm.trans (congrArg (Quot.mk W₁.SameSegment) (hs z))) K.source_point
  obtain ⟨himgT, htp⟩ := renumberedEnd g Φ' hfaces hpt ε K.triangulation f K.relative.target
    (fun a ha => K.relative.image_target_mem a ha)
    (fun z => Quot.mk W.SameSegment (W.targetCollar (⟨0, le_rfl⟩, z)))
    (fun z => Quot.mk W₁.SameSegment (W₁.targetCollar (⟨0, le_rfl⟩, z)))
    (fun z => (hε _).symm.trans (congrArg (Quot.mk W₁.SameSegment) (ht z))) K.target_point
  obtain ⟨R, hRs, hRt⟩ := exists_relativeComplex_of_points W₁ U hsmooth
    (f ∘ K.relative.source ∘ σ₀.symm) (f ∘ K.relative.target ∘ σ.symm) hfs hft himgS himgT hsp htp
  refine ⟨⟨U, R, hRs ▸ hsp, hRt ▸ htp⟩, fun Y x => ?_⟩
  have hL : U.complex.toPreAbstractSimplicialComplex =
      K.triangulation.complex.toPreAbstractSimplicialComplex.map f := by
    refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ⟨fun hs => ?_, ?_⟩)
    · obtain ⟨t, ht, rfl⟩ := exists_of_mem_reindex_faces U₀ f hs
      exact mem_faces_map.2 ⟨t, ht, rfl⟩
    · intro hs
      obtain ⟨t, ht, rfl⟩ := mem_faces_map.1 hs
      exact (mem_reindex_faces U₀ f).2 ht
  have key : ∀ {L' : PreAbstractSimplicialComplex (Fin K.triangulation.numVertices)}
      {Q' : Set (Fin 4 → Fin K.triangulation.numVertices)}
      (_ : L' = K.triangulation.complex.toPreAbstractSimplicialComplex.map f)
      (R : RelativeComplex T₁.closure T₁'.closure L' Q')
      (_ : R.source = f ∘ K.relative.source ∘ σ₀.symm)
      (_ : R.target = f ∘ K.relative.target ∘ σ.symm)
      (_ : ∀ w : Fin 4 → Fin K.triangulation.numVertices, f ∘ w ∈ Q' ↔
        K.triangulation.IsPositiveOrderingOver o (Quot.mk _) w),
      R.map k Y r D ∘ₗ (h₀.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap =
        (h.relabel k Y ⟨r.1, r.2.1⟩).toLinearMap ∘ₗ K.relative.map k (Y ∘ e) r D := by
    rintro _ Q' rfl R hs' ht' hQ
    exact map_renumber_ends h₀ h K.relative R
      (fun a => (congrFun hs' (σ₀ a)).trans (by simp))
      (fun a => (congrFun ht' (σ a)).trans (by simp)) hdisc k Y (fun w _ _ => hQ w) r D
  exact rangeValue_rangeRelabel k r D h₀ h K ⟨U, R, hRs ▸ hsp, hRt ▸ htp⟩
    (key hL R hRs hRt fun w => hiff w) x

include h₀ h hfaces₀ hfaces hpt₀ hpt hdisc hagree hno in
/-- **A triangulated cobordism moved along a diffeomorphism of the circles**: its state sum
commutes with the relabellings of the ends. -/
theorem exists_movedTriangulation (K : CobordismTriangulation W T T') :
    ∃ (W₁ : TwoBordism S₁ S₁') (K₁ : CobordismTriangulation W₁ T₁ T₁'),
      Class.mk W₁ = Class.vcomp (Class.ofDiffeo Φ.symm)
        (Class.vcomp ((Class.mk W).relabelOut g) (Class.ofDiffeo Φ')) ∧
      ∀ (Y : ι' → Center C) x,
        ShortProofs.TuraevViro.rangeValue k r D K₁ Y (h₀.rangeRelabel k ⟨r.1, r.2.1⟩ Y x) =
          h.rangeRelabel k ⟨r.1, r.2.1⟩ Y
            (ShortProofs.TuraevViro.rangeValue k r D K (Y ∘ e) x) := by
  let Wg := (W.relabelOut g).relabelTarget Φ'.toDiffeomorph Φ'.preserves Φ'.inCollar Φ'.outCollar
  let W₁ := Wg.relabelSource Φ.symm.toDiffeomorph Φ.symm.preserves Φ.symm.inCollar
    Φ.symm.outCollar
  have hclass : Class.mk W₁ = Class.vcomp (Class.ofDiffeo Φ.symm)
      (Class.vcomp ((Class.mk W).relabelOut g) (Class.ofDiffeo Φ')) :=
    (Class.mk_relabelSource Wg Φ.symm).trans
      (congrArg (Class.vcomp _) (Class.mk_relabelTarget (W.relabelOut g) Φ'))
  have hseg : ∀ a b, W.SameSegment a b ↔ W₁.SameSegment a b := fun a b => by
    constructor
    · rintro ⟨u, u', y, rfl, rfl⟩
      refine ⟨u, u', g.1 y, ?_, ?_⟩ <;>
      · show _ = W.outCollar (_, cylinderCongrDiffeomorph g.symm.1 _)
        rw [cylinderCongrDiffeomorph_apply]
        exact congrArg (fun z => W.outCollar (_, (cylinderDiffeomorph N).symm (_, z)))
          (g.1.symm_apply_apply y).symm
    · rintro ⟨u, u', y, rfl, rfl⟩
      exact ⟨u, u', g.symm.1 y, rfl, rfl⟩
  let ε : W.Collapsed ≃ₜ W₁.Collapsed :=
    { toEquiv := Quot.congrRight hseg
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }
  obtain ⟨K₁, hK₁⟩ := exists_renumberedBothEnds k r D g Φ Φ' h₀ h hfaces₀ hfaces hpt₀ hpt hdisc
    hagree hno K W₁ (Diffeomorph.refl _ W.carrier ∞) (Manifold.Orientation.Preserves.id _) ε
    (fun _ => rfl)
    (fun z => congrArg (fun y => W.sourceCollar (_, y))
      (Φ.toDiffeomorph.symm_apply_apply z).symm)
    fun z => congrArg (fun y => W.targetCollar (_, y))
      (Φ'.toDiffeomorph.symm_apply_apply z).symm
  exact ⟨W₁, K₁, hclass, hK₁⟩

end Moved

end ShortProofs.TuraevViroExtended.Pieces

end
