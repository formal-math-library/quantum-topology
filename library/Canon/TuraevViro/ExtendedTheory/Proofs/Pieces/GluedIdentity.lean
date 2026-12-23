/-
The identity class on glued states with one piece triangulated anew.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.ExactBanded
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.PartReplacement
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedReplaceRight
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueEquiv

/-!
# A new triangulation of one of two glued pieces

Two canonical glued pieces of one surface with different triangulations of the first piece, or of
the second one, are joined by the identity: it carries a glued state to the glued state with the
changed factor carried by the identity.  The surface may have any source: the triangulation of
the piece is replaced at the end of a cylinder over the whole surface, the other piece and the
prism being kept.

## Main results

* `Piece.IsPrismPiece.exists_replaced_left`, `Piece.IsPrismPiece.exists_replaced_right`: the
  state sum of the cylinder.
* `Piece.IsPrismPiece.value_glue_left`, `Piece.IsPrismPiece.value_glue_right`: **these rules.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory BordismB DefectTQFT TensorCat TuraevViro
open TuraevViro.Excision TuraevViro.Surfaces PreAbstractSimplicialComplex TriangulationB
open ShortProofs.TuraevViro (bandVertex)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

/-- Two increasing maps, the values of the first below those of the second, make one. -/
theorem strictMono_addCases {a b n : ℕ} {u : Fin a → Fin n} {v : Fin b → Fin n}
    (hu : StrictMono u) (hv : StrictMono v) (h : ∀ x y, u x < v y) :
    StrictMono (Fin.addCases u v : Fin (a + b) → Fin n) := by
  intro x y hxy
  dsimp only
  induction x using Fin.addCases with
  | left x =>
    induction y using Fin.addCases with
    | left y =>
      rw [Fin.addCases_left, Fin.addCases_left]
      exact hu hxy
    | right y =>
      rw [Fin.addCases_left, Fin.addCases_right]
      exact h x y
  | right x =>
    induction y using Fin.addCases with
    | left y =>
      exact absurd hxy (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
    | right y =>
      rw [Fin.addCases_right, Fin.addCases_right]
      exact hv (by simp only [Fin.lt_def, Fin.val_natAdd] at hxy ⊢; omega)

/-- Two injective maps with disjoint values make one. -/
theorem injective_addCases {a b : ℕ} {α : Type*} {u : Fin a → α} {v : Fin b → α}
    (hu : Function.Injective u) (hv : Function.Injective v) (h : ∀ x y, u x ≠ v y) :
    Function.Injective (Fin.addCases u v : Fin (a + b) → α) := by
  intro x y he
  dsimp only at he
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right] at he
  exacts [congrArg _ (hu he), absurd he (h _ _), absurd he.symm (h _ _), congrArg _ (hv he)]

/-- Points carried by a common family of simplices are at one place in both triangulations. -/
theorem point_eq_and_mem_range {X XS : Type*} [TopologicalSpace X] [TopologicalSpace XS]
    {C C' : TriangulationB X} (S : TriangulationB XS) {j : XS → X} {n : ℕ}
    {i : Fin S.numVertices → Fin n} {iR : Fin n → Fin C.numVertices}
    {iR' : Fin n → Fin C'.numVertices} {l : Fin S.numVertices → Fin C.numVertices}
    {l' : Fin S.numVertices → Fin C'.numVertices} (hi : Function.Injective i) (hc : iR ∘ i = l)
    (hc' : iR' ∘ i = l')
    (hl : ∀ (x : stdSimplex ℝ (Fin S.numVertices))
      (hx : (x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization)
      (hy : (stdSimplex.map l x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization),
      C.toHomeomorph ⟨_, hy⟩ = j (S.toHomeomorph ⟨_, hx⟩))
    (hl' : ∀ (x : stdSimplex ℝ (Fin S.numVertices))
      (hx : (x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization)
      (hy : (stdSimplex.map l' x : Fin C'.numVertices → ℝ) ∈ C'.complex.stdRealization),
      C'.toHomeomorph ⟨_, hy⟩ = j (S.toHomeomorph ⟨_, hx⟩))
    {x : stdSimplex ℝ (Fin n)} (hx : ∃ t ∈ S.faces, t.image i = carrier x)
    (hy : (stdSimplex.map iR x : Fin C.numVertices → ℝ) ∈ C.complex.stdRealization)
    (hy' : (stdSimplex.map iR' x : Fin C'.numVertices → ℝ) ∈ C'.complex.stdRealization) :
    C'.toHomeomorph ⟨_, hy'⟩ = C.toHomeomorph ⟨_, hy⟩ ∧ C.toHomeomorph ⟨_, hy⟩ ∈ range j := by
  obtain ⟨t, ht, he⟩ := hx
  obtain ⟨y, hyt, rfl⟩ := exists_map_eq_of_carrier hi he.symm
  have hm : (y : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization :=
    (mem_stdRealization_iff _ _).2 (hyt ▸ ht)
  have h₁ : stdSimplex.map iR (stdSimplex.map i y) = stdSimplex.map l y := by
    rw [stdSimplex.map_comp_apply, hc]
  have h₂ : stdSimplex.map iR' (stdSimplex.map i y) = stdSimplex.map l' y := by
    rw [stdSimplex.map_comp_apply, hc']
  have e₁ : C.toHomeomorph ⟨_, hy⟩ = j (S.toHomeomorph ⟨_, hm⟩) :=
    (congrArg C.toHomeomorph (Subtype.ext (congrArg
      (fun w : stdSimplex ℝ (Fin C.numVertices) => w.1) h₁))).trans (hl y hm (h₁ ▸ hy))
  exact ⟨((congrArg C'.toHomeomorph (Subtype.ext (congrArg
    (fun w : stdSimplex ℝ (Fin C'.numVertices) => w.1) h₂))).trans (hl' y hm (h₂ ▸ hy'))).trans
      e₁.symm, _, e₁.symm⟩

namespace Piece

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N} {P P' : Piece A B f}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- The state sum of the identity on a piece is that of every triangulated cylinder. -/
theorem value_id_eq_rangeValue (K : CobordismTriangulation (TwoBordism.cylinder f.bendIn)
      P.surface P'.surface) (Y : B.Letter → Center C) (X : A.Letter → Center C) :
    P.value k r D P' Y X (Class.id f) =
      ShortProofs.TuraevViro.rangeValue k r D K (Sum.elim Y X) := by
  rw [← Class.ofDiffeo_refl f]
  refine value_ofDiffeo k r D Y X hD₀ ?_ K
  exact (Class.ofDiffeo_refl f.bendIn).symm.trans
    (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl))

open Classical in
include hD₀ in
/-- The map of a triangulated identity class between pieces carries a state to its value. -/
theorem map_eq_value_id (K : CobordismTriangulation (TwoBordism.cylinder f.bendIn)
      P.surface P'.surface) (Y : B.Letter → Center C) (X : A.Letter → Center C)
    (x : P.space k ⟨r.1, r.2.1⟩ Y X) :
    K.relative.map k (Sum.elim Y X) r D x.1 = (P.value k r D P' Y X (Class.id f) x).1 := by
  rw [value_id_eq_rangeValue k r D hD₀ K]
  refine Eq.symm ?_
  show P'.surface.closure.projector k _ ⟨r.1, r.2.1⟩ (K.relative.map k _ r D x.1) = _
  refine (LinearMap.congr_fun (projector_comp_map k K.relative _ r D hD₀) _).trans ?_
  exact congrArg _ ((mem_range_projector_iff k P.surface.closure _
    (categoryDim_ne_zero k D.2 hD₀) _ _).1 x.2)

open Classical in
include hD₀ in
/-- When a cylinder is one from a piece to itself followed by a linear map, the identity carries
a state to its image under that map. -/
theorem value_id_eq_of_map_eq {Z : CobordismTriangulation (TwoBordism.cylinder f.bendIn)
      P.surface P.surface} {K : CobordismTriangulation (TwoBordism.cylinder f.bendIn)
      P.surface P'.surface} (Y : B.Letter → Center C) (X : A.Letter → Center C)
    {F : P.surface.closure.space k (Sum.elim Y X) →ₗ[k]
      P'.surface.closure.space k (Sum.elim Y X)}
    (hmap : K.relative.map k (Sum.elim Y X) r D = F ∘ₗ Z.relative.map k (Sum.elim Y X) r D)
    {x : P.space k ⟨r.1, r.2.1⟩ Y X} {x' : P'.space k ⟨r.1, r.2.1⟩ Y X} (hx : F x.1 = x'.1) :
    P.value k r D P' Y X (Class.id f) x = x' := by
  refine Subtype.ext ((map_eq_value_id k r D hD₀ K Y X x).symm.trans
    ((LinearMap.congr_fun hmap _).trans ((congrArg F ?_).trans hx)))
  have hv := (mem_range_projector_iff k P.surface.closure _
    (categoryDim_ne_zero k D.2 hD₀) _ _).1 x.2
  refine Eq.trans ?_ hv
  refine Eq.trans ?_
    (LinearMap.congr_fun (projector_comp_map_identity k r D hD₀ rfl Z (Sum.elim Y X)) _)
  refine Eq.trans ?_
    (LinearMap.congr_fun (projector_comp_map k Z.relative (Sum.elim Y X) r D hD₀) _).symm
  exact congrArg _ hv.symm

end Piece

namespace Piece.IsPrismPiece

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f : BordismB M N} {g : BordismB N L} {h : BordismB M L}
  {P P' : Piece A B f} {Q Q' : Piece B E g} {R R' : Piece A E h}
  {jP : f.carrier → h.carrier} {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁) (hjT : jT = j₁ ∘ i₂)

open Classical in
include hG₁ hG₂ hjP hjT in
/-- **The first piece triangulated anew**: the state sum of the identity is that of a cylinder
followed by the map of a replacement under which the banded surfaces agree, the second piece
staying in place. -/
theorem exists_replaced_left {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}
    (hR' : IsPrismPiece R' P' Q jP jQ jT gA' gR')
    (K : CobordismTriangulation (TwoBordism.cylinder f.bendIn) P.surface P'.surface) :
    ∃ (Z : CobordismTriangulation (TwoBordism.cylinder h.bendIn) R.surface R.surface)
      (K₁ : CobordismTriangulation (TwoBordism.cylinder h.bendIn) R.surface R'.surface)
      (mM : ℕ) (Mc : PreAbstractSimplicialComplex (Fin mM))
      (q : Fin R.surface.triangulation.numVertices → Fin mM)
      (q' : Fin R'.surface.triangulation.numVertices → Fin mM)
      (g₀ : Fin K.triangulation.numVertices → Fin mM)
      (hrep : IsReplacement K.relative R.surface.closure R'.surface.closure Mc
        (P.surfaceMap R gA) (P'.surfaceMap R' gA') q q' g₀),
      (∀ Y : (E.sum A.reverse).Letter → Center C, K₁.relative.map k Y r D =
        hrep.partialMap k Y r D ∘ₗ Z.relative.map k Y r D) ∧
      (∀ z, q (Q.surfaceMap R gR z) = q' (Q.surfaceMap R' gR' z)) ∧
      IsBandedReplacement P.complex P'.complex (P.surfaceMap R gA) (P'.surfaceMap R' gA') q q'
        R.complex R.orderings
        (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
        (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex)
        R'.complex R'.orderings
        (imageUnion P'.complex Q.complex (P'.surfaceMap R' gA') (Q.surfaceMap R' gR'))
        (P'.surfaceMap R' gA' ∘ P'.outVertex) (Q.surfaceMap R' gR' ∘ Q.inVertex) := by
  subst hjP hjT
  have hp := hR.isPrismGlued
  have hp' := hR'.isPrismGlued
  let iR : Fin (Q.surface.triangulation.numVertices + B.triangulation.numVertices) →
      Fin R.surface.triangulation.numVertices :=
    Fin.addCases (Q.surfaceMap R gR) (P.surfaceMap R gA ∘ P.outVertex)
  let iR' : Fin (Q.surface.triangulation.numVertices + B.triangulation.numVertices) →
      Fin R'.surface.triangulation.numVertices :=
    Fin.addCases (Q.surfaceMap R' gR') (P'.surfaceMap R' gA' ∘ P'.outVertex)
  let ι : Fin (B.triangulation.numVertices + B.triangulation.numVertices) →
      Fin (Q.surface.triangulation.numVertices + B.triangulation.numVertices) :=
    Fin.addCases (Fin.natAdd _) (Fin.castAdd _ ∘ Q.inVertex)
  let F : Set (Finset (Fin (Q.surface.triangulation.numVertices + B.triangulation.numVertices))) :=
    {c |
    (∃ t ∈ Q.surface.triangulation.faces, t.image (Fin.castAdd B.triangulation.numVertices) = c) ∨
      ∃ t ∈ B.triangulation.prismFaces, t.image ι = c}
  have hι : Function.Injective ι := injective_addCases (Fin.natAdd_injective _ _)
    ((Fin.castAdd_injective _ _).comp Q.isRim_inVertex.strictMono.injective) fun x z he =>
      absurd (congrArg Fin.val he) (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
  have hQ : iR ∘ Fin.castAdd B.triangulation.numVertices = Q.surfaceMap R gR :=
    funext fun z => by simp [iR]
  have hQ' : iR' ∘ Fin.castAdd B.triangulation.numVertices = Q.surfaceMap R' gR' :=
    funext fun z => by simp [iR']
  have hT : iR ∘ ι = bandVertex (P.surfaceMap R gA) (Q.surfaceMap R gR) P.outVertex Q.inVertex :=
    funext fun z => by induction z using Fin.addCases <;>
      simp only [iR, ι, bandVertex, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]
  have hT' : iR' ∘ ι =
      bandVertex (P'.surfaceMap R' gA') (Q.surfaceMap R' gR') P'.outVertex Q.inVertex :=
    funext fun z => by induction z using Fin.addCases <;>
      simp only [iR', ι, bandVertex, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]
  obtain ⟨Z, K₁, mM, Mc, q, q', g₀, hrep, φ, pM, hc, hkept, hswap⟩ :=
    exists_replaced_square (a := j₁ ∘ i₁) (F := F) (iR := iR) (iR' := iR')
      (hG₂.continuous_left.comp hG₁.continuous_left)
      (hG₂.injective_left.comp hG₁.injective_left)
      (fun w hw => by
        have hw' := notMem_image_zero_of_isInteriorPoint f.isLocalDiffeomorph_outCollar hw
        have hd := hG₁.isLocalDiffeomorphAt_left w hw'
        have hi' := notMem_image_zero_of_isInteriorPoint y.isLocalDiffeomorph_outCollar
          ((hd.isInteriorPoint_iff (by simp)).1 hw)
        have hd' := hG₂.isLocalDiffeomorphAt_left _ hi'
        exact ⟨IsLocalDiffeomorphAt.comp _ _ hd hd',
          (hG₂.preservesAt_left _ hi').comp (hG₁.preservesAt_left w hw')
            (hd'.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩)
      K R.isChordFree_surface.haveNoCommonChord hp.strictMono_left
      (fun s hs => (hp.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)) hp.point_left hR.full_left
      hp'.strictMono_left (fun s hs => (hp'.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)) hp'.point_left
      (fun x => by
        induction x using Fin.addCases with
        | left z =>
          exact Or.inl ⟨{z}, Q.surface.triangulation.singleton_mem z, Finset.image_singleton _ _⟩
        | right u =>
          exact Or.inr ⟨{Fin.castAdd _ u}, B.triangulation.prismComplex.singleton_mem _,
            by simp only [Finset.image_singleton, ι, Fin.addCases_left]⟩)
      (strictMono_addCases hp.strictMono_right
        (hp.strictMono_left.comp P.isRim_outVertex.strictMono) fun _ _ => hp.lt _ _)
      (strictMono_addCases hp'.strictMono_right
        (hp'.strictMono_left.comp P'.isRim_outVertex.strictMono) fun _ _ => hp'.lt _ _)
      (by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact (hp.faces_iff _).2 (Or.inr (Or.inl ⟨t, ht, by rw [Finset.image_image, hQ]⟩))
        · exact (hp.faces_iff _).2 (Or.inr (Or.inr ⟨t, ht, by rw [Finset.image_image, hT]⟩)))
      (by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact (hp'.faces_iff _).2 (Or.inr (Or.inl ⟨t, ht, by rw [Finset.image_image, hQ']⟩))
        · exact (hp'.faces_iff _).2
            (Or.inr (Or.inr ⟨t, ht, by rw [Finset.image_image, hT']⟩)))
      (fun x hx hy hy' => by
        rcases hx with hx | hx
        · obtain ⟨he, w, hw⟩ := point_eq_and_mem_range Q.surface.triangulation
            (Fin.castAdd_injective _ _) hQ hQ' hp.point_right hp'.point_right hx hy hy'
          refine ⟨he, fun s hs hsw => ?_⟩
          obtain ⟨c, hc, -⟩ := (hG₂.eq_iff _ _).1 (hsw.trans hw.symm)
          have hs' := notMem_image_zero_of_isInteriorPoint f.isLocalDiffeomorph_outCollar hs
          exact notMem_image_zero_of_isInteriorPoint y.isLocalDiffeomorph_outCollar
            (((hG₁.isLocalDiffeomorphAt_left s hs').isInteriorPoint_iff (by simp)).1 hs)
            ⟨(Manifold.halfLineMk 0, c), Manifold.halfLineCoord_mk_of_nonneg le_rfl, hc.symm⟩
        · obtain ⟨he, w, hw⟩ := point_eq_and_mem_range (prismCylinder (m := 1) B.triangulation)
            hι hT hT' hp.point_band hp'.point_band hx hy hy'
          refine ⟨he, fun s hs hsw => ?_⟩
          obtain ⟨c, hc, -⟩ := (hG₁.eq_iff _ _).1 (hG₂.injective_left (hsw.trans hw.symm))
          exact notMem_image_zero_of_isInteriorPoint f.isLocalDiffeomorph_outCollar hs
            ⟨(Manifold.halfLineMk 0, c), Manifold.halfLineCoord_mk_of_nonneg le_rfl, hc.symm⟩)
      (fun c hc => by
        rcases (hp.faces_iff c).1 hc with hc | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact Or.inl hc
        · exact Or.inr ⟨_, Or.inl ⟨t, ht, rfl⟩, by rw [Finset.image_image, hQ]⟩
        · exact Or.inr ⟨_, Or.inr ⟨t, ht, rfl⟩, by rw [Finset.image_image, hT]⟩)
      (fun c hc => by
        rcases (hp'.faces_iff c).1 hc with hc | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact Or.inl hc
        · exact Or.inr ⟨_, Or.inl ⟨t, ht, rfl⟩, by rw [Finset.image_image, hQ']⟩
        · exact Or.inr ⟨_, Or.inr ⟨t, ht, rfl⟩, by rw [Finset.image_image, hT']⟩)
      fun x hx z => by
        induction x using Fin.addCases with
        | left w =>
          simp only [iR, iR', Fin.addCases_left]
          exact Or.inl ⟨hp'.lt _ _, fun z₀ => hp.lt _ _⟩
        | right u => exact absurd ⟨P'.outVertex u, by simp [iR']⟩ hx
  have hkQ : ∀ z, q (Q.surfaceMap R gR z) = q' (Q.surfaceMap R' gR' z) := fun z => by
    have := hkept (Fin.castAdd B.triangulation.numVertices z)
    rwa [show iR (Fin.castAdd B.triangulation.numVertices z) = _ from congrFun hQ z,
      show iR' (Fin.castAdd B.triangulation.numVertices z) = _ from congrFun hQ' z] at this
  refine ⟨Z, K₁, mM, Mc, q, q', g₀, hrep,
    fun Y => (hc.partialMap_comp_map k Y r D).symm, hkQ,
    hswap.isBandedReplacement hkQ (fun u => ?_) fun u => hkQ _⟩
  simpa [iR, iR'] using hkept (Fin.natAdd Q.surface.triangulation.numVertices u)

open Classical in
include hG₂ hjP hjT in
/-- **The second piece triangulated anew**: the state sum of the identity is that of a cylinder
followed by the map of a replacement under which the banded surfaces agree, the first piece
staying in place. -/
theorem exists_replaced_right {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    {gA' : Fin P.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
    (hR' : IsPrismPiece R' P Q' jP jQ jT gA' gR')
    (K : CobordismTriangulation (TwoBordism.cylinder g.bendIn) Q.surface Q'.surface) :
    ∃ (Z : CobordismTriangulation (TwoBordism.cylinder h.bendIn) R.surface R.surface)
      (K₁ : CobordismTriangulation (TwoBordism.cylinder h.bendIn) R.surface R'.surface)
      (mM : ℕ) (Mc : PreAbstractSimplicialComplex (Fin mM))
      (q : Fin R.surface.triangulation.numVertices → Fin mM)
      (q' : Fin R'.surface.triangulation.numVertices → Fin mM)
      (g₀ : Fin K.triangulation.numVertices → Fin mM)
      (hrep : IsReplacement K.relative R.surface.closure R'.surface.closure Mc
        (Q.surfaceMap R gR) (Q'.surfaceMap R' gR') q q' g₀),
      (∀ Y : (E.sum A.reverse).Letter → Center C, K₁.relative.map k Y r D =
        hrep.partialMap k Y r D ∘ₗ Z.relative.map k Y r D) ∧
      (∀ z, q (P.surfaceMap R gA z) = q' (P.surfaceMap R' gA' z)) ∧
      IsBandedReplacement Q.complex Q'.complex (Q.surfaceMap R gR) (Q'.surfaceMap R' gR') q q'
        R.complex R.orderings
        (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
        (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex)
        R'.complex R'.orderings
        (imageUnion P.complex Q'.complex (P.surfaceMap R' gA') (Q'.surfaceMap R' gR'))
        (P.surfaceMap R' gA' ∘ P.outVertex) (Q'.surfaceMap R' gR' ∘ Q'.inVertex) := by
  subst hjP hjT
  have hp := hR.isPrismGlued
  have hp' := hR'.isPrismGlued
  let iR : Fin (B.triangulation.numVertices + P.surface.triangulation.numVertices) →
      Fin R.surface.triangulation.numVertices :=
    Fin.addCases (Q.surfaceMap R gR ∘ Q.inVertex) (P.surfaceMap R gA)
  let iR' : Fin (B.triangulation.numVertices + P.surface.triangulation.numVertices) →
      Fin R'.surface.triangulation.numVertices :=
    Fin.addCases (Q'.surfaceMap R' gR' ∘ Q'.inVertex) (P.surfaceMap R' gA')
  let ι : Fin (B.triangulation.numVertices + B.triangulation.numVertices) →
      Fin (B.triangulation.numVertices + P.surface.triangulation.numVertices) :=
    Fin.addCases (Fin.natAdd _ ∘ P.outVertex) (Fin.castAdd _)
  let F : Set (Finset (Fin (B.triangulation.numVertices + P.surface.triangulation.numVertices))) :=
    {c |
    (∃ t ∈ P.surface.triangulation.faces, t.image (Fin.natAdd B.triangulation.numVertices) = c) ∨
      ∃ t ∈ B.triangulation.prismFaces, t.image ι = c}
  have hι : Function.Injective ι := injective_addCases
    ((Fin.natAdd_injective _ _).comp P.isRim_outVertex.strictMono.injective)
    (Fin.castAdd_injective _ _) fun x z he =>
      absurd (congrArg Fin.val he) (by simp [Fin.val_natAdd, Fin.val_castAdd]; omega)
  have hP : iR ∘ Fin.natAdd B.triangulation.numVertices = P.surfaceMap R gA :=
    funext fun z => by simp [iR]
  have hP' : iR' ∘ Fin.natAdd B.triangulation.numVertices = P.surfaceMap R' gA' :=
    funext fun z => by simp [iR']
  have hT : iR ∘ ι = bandVertex (P.surfaceMap R gA) (Q.surfaceMap R gR) P.outVertex Q.inVertex :=
    funext fun z => by induction z using Fin.addCases <;>
      simp only [iR, ι, bandVertex, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]
  have hT' : iR' ∘ ι =
      bandVertex (P.surfaceMap R' gA') (Q'.surfaceMap R' gR') P.outVertex Q'.inVertex :=
    funext fun z => by induction z using Fin.addCases <;>
      simp only [iR', ι, bandVertex, Function.comp_apply, Fin.addCases_left, Fin.addCases_right]
  obtain ⟨Z, K₁, mM, Mc, q, q', g₀, hrep, φ, pM, hc, hkept, hswap⟩ :=
    exists_replaced_square (a := jQ) (F := F) (iR := iR) (iR' := iR')
      hG₂.continuous_right hG₂.injective_right
      (fun w hw => by
        have hw' := notMem_image_zero_of_isInteriorPoint g.isLocalDiffeomorph_inCollar hw
        exact ⟨hG₂.isLocalDiffeomorphAt_right w hw', hG₂.preservesAt_right w hw'⟩)
      K R.isChordFree_surface.haveNoCommonChord hp.strictMono_right
      (fun s hs => (hp.faces_iff _).2 (Or.inr (Or.inl ⟨s, hs, rfl⟩))) hp.point_right
      hR.full_right hp'.strictMono_right
      (fun s hs => (hp'.faces_iff _).2 (Or.inr (Or.inl ⟨s, hs, rfl⟩))) hp'.point_right
      (fun x => by
        induction x using Fin.addCases with
        | left u =>
          exact Or.inr ⟨{Fin.natAdd _ u}, B.triangulation.prismComplex.singleton_mem _,
            by simp only [Finset.image_singleton, ι, Fin.addCases_right]⟩
        | right z =>
          exact Or.inl ⟨{z}, P.surface.triangulation.singleton_mem z, Finset.image_singleton _ _⟩)
      (strictMono_addCases (hp.strictMono_right.comp Q.isRim_inVertex.strictMono)
        hp.strictMono_left fun _ _ => hp.lt _ _)
      (strictMono_addCases (hp'.strictMono_right.comp Q'.isRim_inVertex.strictMono)
        hp'.strictMono_left fun _ _ => hp'.lt _ _)
      (by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact (hp.faces_iff _).2 (Or.inl ⟨t, ht, by rw [Finset.image_image, hP]⟩)
        · exact (hp.faces_iff _).2 (Or.inr (Or.inr ⟨t, ht, by rw [Finset.image_image, hT]⟩)))
      (by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact (hp'.faces_iff _).2 (Or.inl ⟨t, ht, by rw [Finset.image_image, hP']⟩)
        · exact (hp'.faces_iff _).2
            (Or.inr (Or.inr ⟨t, ht, by rw [Finset.image_image, hT']⟩)))
      (fun x hx hy hy' => by
        have hne : ∀ z w, (𝓡∂ (1 + 1)).IsInteriorPoint (show g.bendIn.carrier from w) →
            j₁ z ≠ jQ w := fun z w hw he => by
          obtain ⟨c, -, hc⟩ := (hG₂.eq_iff _ _).1 he
          exact notMem_image_zero_of_isInteriorPoint g.isLocalDiffeomorph_inCollar hw
            ⟨(Manifold.halfLineMk 0, c), Manifold.halfLineCoord_mk_of_nonneg le_rfl, hc.symm⟩
        rcases hx with hx | hx
        · obtain ⟨he, w, hw⟩ := point_eq_and_mem_range P.surface.triangulation
            (Fin.natAdd_injective _ _) hP hP' hp.point_left hp'.point_left hx hy hy'
          exact ⟨he, fun s hs hsw => hne (i₁ w) s hs (hw.trans hsw.symm)⟩
        · obtain ⟨he, w, hw⟩ := point_eq_and_mem_range (prismCylinder (m := 1) B.triangulation)
            hι hT hT' hp.point_band hp'.point_band hx hy hy'
          exact ⟨he, fun s hs hsw => hne (i₂ w) s hs (hw.trans hsw.symm)⟩)
      (fun c hc => by
        rcases (hp.faces_iff c).1 hc with ⟨t, ht, rfl⟩ | hc | ⟨t, ht, rfl⟩
        · exact Or.inr ⟨_, Or.inl ⟨t, ht, rfl⟩, by rw [Finset.image_image, hP]⟩
        · exact Or.inl hc
        · exact Or.inr ⟨_, Or.inr ⟨t, ht, rfl⟩, by rw [Finset.image_image, hT]⟩)
      (fun c hc => by
        rcases (hp'.faces_iff c).1 hc with ⟨t, ht, rfl⟩ | hc | ⟨t, ht, rfl⟩
        · exact Or.inr ⟨_, Or.inl ⟨t, ht, rfl⟩, by rw [Finset.image_image, hP']⟩
        · exact Or.inl hc
        · exact Or.inr ⟨_, Or.inr ⟨t, ht, rfl⟩, by rw [Finset.image_image, hT']⟩)
      fun x hx z => by
        induction x using Fin.addCases with
        | left u => exact absurd ⟨Q'.inVertex u, by simp [iR']⟩ hx
        | right w =>
          simp only [iR, iR', Fin.addCases_right]
          exact Or.inr ⟨hp'.lt _ _, fun z₀ => hp.lt _ _⟩
  have hkP : ∀ z, q (P.surfaceMap R gA z) = q' (P.surfaceMap R' gA' z) := fun z => by
    have := hkept (Fin.natAdd B.triangulation.numVertices z)
    rwa [show iR (Fin.natAdd B.triangulation.numVertices z) = _ from congrFun hP z,
      show iR' (Fin.natAdd B.triangulation.numVertices z) = _ from congrFun hP' z] at this
  have hcomm : ∀ {n₁ n₂ n₃ : ℕ} (KA : PreAbstractSimplicialComplex (Fin n₁))
      (KB : PreAbstractSimplicialComplex (Fin n₂)) (u : Fin n₁ → Fin n₃) (v : Fin n₂ → Fin n₃),
      imageUnion KA KB u v = imageUnion KB KA v u := fun KA KB u v =>
    PreAbstractSimplicialComplex.ext (Set.ext fun s => or_comm)
  refine ⟨Z, K₁, mM, Mc, q, q', g₀, hrep,
    fun Y => (hc.partialMap_comp_map k Y r D).symm, hkP, ?_⟩
  rw [hcomm P.complex, hcomm P.complex]
  refine hswap.isBandedReplacement hkP (fun u => hkP _) fun u => ?_
  simpa [iR, iR'] using hkept (Fin.castAdd P.surface.triangulation.numVertices u)

variable (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (Xc : A.Letter → Center C)
  (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))

open Classical in
include hD₀ hjT in
/-- **A new triangulation of the first piece.** -/
theorem value_glue_left {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}
    (hR' : IsPrismPiece R' P' Q jP jQ jT gA' gR') (x : P.space k ⟨r.1, r.2.1⟩ z Xc)
    (w : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    R.value k r D R' Y Xc (Class.id h)
        ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z Xc π x w) =
      (hR'.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z Xc π
        (P.value k r D P' z Xc (Class.id f) x) w := by
  obtain ⟨K⟩ := P.nonempty_triangulation P' (TwoBordism.cylinder f.bendIn)
  obtain ⟨Z, K₁, mM, Mc, q, q', g₀, hrep, hmap, hkept, hband⟩ :=
    hR.exists_replaced_left k r D hG₁ hG₂ hjP hjT hR' K
  obtain ⟨M₀, h₀, hsq⟩ :=
    hR.exists_glued_square hR' hG₁ hG₂ hjP hG₁ hG₂ hjP k r D hrep hband
  exact value_id_eq_of_map_eq k r D hD₀ Y Xc (hmap (Sum.elim Y Xc))
    ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).partialMap_glue r D
      (hR'.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1) hrep h₀ hsq hkept Y z' z Xc π
      (map_eq_value_id k r D hD₀ K z Xc x) w)

open Classical in
include hD₀ hjT in
/-- **A new triangulation of the second piece.** -/
theorem value_glue_right {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices} (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    {gA' : Fin P.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
    (hR' : IsPrismPiece R' P Q' jP jQ jT gA' gR') (x : P.space k ⟨r.1, r.2.1⟩ z Xc)
    (w : Q.space k ⟨r.1, r.2.1⟩ Y z') :
    R.value k r D R' Y Xc (Class.id h)
        ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z Xc π x w) =
      (hR'.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z Xc π x
        (Q.value k r D Q' Y z' (Class.id g) w) := by
  obtain ⟨K⟩ := Q.nonempty_triangulation Q' (TwoBordism.cylinder g.bendIn)
  obtain ⟨Z, K₁, mM, Mc, q, q', g₀, hrep, hmap, hkept, hband⟩ :=
    hR.exists_replaced_right k r D hG₂ hjP hjT hR' K
  obtain ⟨M₀, h₀, hsq⟩ :=
    hR.exists_glued_square_right hR' hG₁ hG₂ hjP hG₁ hG₂ hjP k r D hrep hband
  exact value_id_eq_of_map_eq k r D hD₀ Y Xc (hmap (Sum.elim Y Xc))
    ((hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).partialMap_glue_right r D
      (hR'.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1) hrep h₀ hsq hkept Y z' z Xc π x
      (map_eq_value_id k r D hD₀ K Y z' w))

end Piece.IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces

end
