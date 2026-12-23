/-
Labelled nets on relabelled triangulated surfaces and on disjoint unions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Closure
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelClosure

/-!
# Labelled nets under renamed vertices and on disjoint unions

A labelled net on a triangulated surface is a simple object on every edge and a vector in every
2-cell.  A relabelling of surfaces which increases on every edge keeps the orientation of the edges
and the first sides of the 2-cells.  So it carries the state of a net to that of the net with the
same labels and vectors.  On a disjoint union the state of a net is the product of the states of
its two parts.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.exists_face_inl`: the image of a triangle.
* `ShortProofs.TuraevViroExtended.Pieces.IsRelabelling.relabel_incl_of_lt`: **the net is carried
  with its labels and vectors.**
* `ShortProofs.TuraevViro.IsDisjointUnion.spaceUnion_incl`: **the net on a disjoint union.**
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open _root_.TuraevViro _root_.TuraevViro.Excision
open scoped TensorProduct

namespace ShortProofs.TuraevViroExtended.Pieces

namespace IsRelabelling

variable {n n' : ℕ} {ι ι' : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {σ : Fin n ≃ Fin n'} {e : ι ≃ ι'} (h : IsRelabelling S S' σ e)
  (hσ : ∀ a : K.OrdEdge, σ a.1.1 < σ a.1.2)

omit h in
/-- The edge of an increasing dart. -/
theorem coe_edge_of_lt (d : K.Dart) (hd : d.1.1 < d.1.2) : d.edge.1 = d.1 :=
  congrArg (fun a : K.OrdEdge => a.1) (dif_pos hd)

include hσ in
/-- The image of an edge. -/
theorem coe_cells_edge (a : K.OrdEdge) : (h.cells.edge a).1 = (σ a.1.1, σ a.1.2) :=
  coe_edge_of_lt (h.mapDart ⟨a.1, a.2.1.ne, a.2.2⟩) (hσ a)

include hσ in
/-- The orientations of the edges correspond. -/
theorem orientation_mapDart (d : K.Dart) :
    S.orientation.1 d = S'.orientation.1 (h.mapDart d) := by
  refine decide_eq_decide.2 ⟨fun hd => hσ ⟨(d.1.2, d.1.1), hd, d.swap.2.2⟩, fun hd => ?_⟩
  by_contra hn
  exact hd.not_gt (hσ ⟨d.1, lt_of_le_of_ne (not_lt.1 hn) d.2.1, d.2.2⟩)

include hσ in
/-- The image of a triangle, with its first side. -/
theorem exists_face_inl (t : K.OrdTriangle) :
    ∃ t', h.cells.face (Sum.inl t) = Sum.inl t' ∧
      t'.1 = (σ t.1.1, σ t.1.2.1, σ t.1.2.2) ∧
      h.cells.dart (S.base.1 (Sum.inl t)) = S'.base.1 (Sum.inl t') := by
  classical
  obtain ⟨t', ht'⟩ := h.exists_mapFaceFun_inl t
  have hmem : ∀ d, S.face d = Sum.inl t → h.mapDart d ∈
      walk S'.toMap (S'.base.1 (Sum.inl t')) := fun d hd =>
    (mem_walk_base_iff S'.toMap S'.base.2 _ _).2
      ((h.mapFaceFun_face d).symm.trans ((congrArg h.mapFaceFun hd).trans ht'))
  have hside : ∀ i, S.face (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) i) = Sum.inl t :=
    fun i => (mem_walk_base_iff S.toMap S.base.2 _ _).1 (by
      rw [S.walk_triangle t]
      fin_cases i <;> simp)
  have h₀ := hmem _ (hside 0)
  have h₁ := hmem _ (hside 1)
  have h₂ := hmem _ (hside 2)
  rw [S'.walk_triangle t'] at h₀ h₁ h₂
  refine ⟨t', ht', ?_⟩
  show _ ∧ h.mapDart (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) 0) =
    t'.side (decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P')) 0
  have hxy : σ t.1.1 < σ t.1.2.1 := hσ t.edge2
  have hyz : σ t.1.2.1 < σ t.1.2.2 := hσ t.edge0
  have hxy' : t'.1.1 < t'.1.2.1 := t'.2.1
  have hyz' : t'.1.2.1 < t'.1.2.2 := t'.2.2.1
  clear hmem hside ht' hσ
  generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) = b at *
  generalize decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P') = b' at *
  obtain ⟨⟨x, y, z⟩, ht⟩ := t
  obtain ⟨⟨x', y', z'⟩, ht'⟩ := t'
  have hxz := hxy.trans hyz
  have hxz' := hxy'.trans hyz'
  simp only [List.mem_cons, List.not_mem_nil, or_false, Subtype.ext_iff, Prod.ext_iff] at *
  cases b <;> cases b' <;>
    simp only [OrdTriangle.side, Dart.swap, mapDart, Equiv.coe_fn_mk] at h₀ h₁ h₂ ⊢
  all_goals clear ht ht'; omega

include hσ in
/-- The first sides of the 2-cells correspond. -/
theorem dart_base (f : K.OrdTriangle ⊕ ι) :
    h.cells.dart (S.base.1 f) = S'.base.1 (h.cells.face f) := by
  rcases f with t | a
  · obtain ⟨t', ht', -, hb⟩ := h.exists_face_inl hσ t
    rw [ht']
    exact hb
  · rw [h.cells_face_inr a]
    exact Subtype.ext (h.discBase a).symm

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] (Y : ι' → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

include hσ in
omit [IsSpherical C] in
/-- **A labelled net is carried with its labels and vectors.** -/
theorem relabel_incl_of_lt (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {l : K.OrdEdge → SimpleClass C} {L : K'.OrdEdge → SimpleClass C}
    (hL : ∀ a, L (h.cells.edge a) = l a)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (S.colours (Y ∘ e) f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (l a).out) f))
    (x : ∀ f, 𝟙_ C ⟶ discWord (S'.colours Y f)
      (boundaryWord S'.toMap S'.orientation S'.base.1 (fun a => (L a).out) f))
    (hx : ∀ f, x (h.cells.face f) ≍ ψ f) :
    h.relabel k Y r (discLabelIncl k S.toMap S.orientation S.base (S.colours (Y ∘ e)) l
        (PiTensorProduct.tprod k ψ)) =
      discLabelIncl k S'.toMap S'.orientation S'.base (S'.colours Y) L
        (PiTensorProduct.tprod k x) := by
  obtain rfl : (fun a => L (h.cells.edge a)) = l := funext hL
  have key : ∀ {Z W W' : C} (H : W' = W) (p : Z ⟶ W') (q : Z ⟶ W), p ≍ q → q = p ≫ eqToHom H := by
    rintro Z W _ rfl p q hpq
    rw [eqToHom_refl, Category.comp_id, eq_of_heq hpq]
  obtain rfl := funext fun f => key (discWord_relabel h.cells (h.colours_face Y)
    (h.orientation_mapDart hσ) (h.dart_base hσ) L f) _ _ (hx f)
  exact state_tprod_of_agree h.cells (h.colours_face Y) (h.orientation_mapDart hσ)
    (h.dart_base hσ) r hr L x

end IsRelabelling

end ShortProofs.TuraevViroExtended.Pieces

namespace ShortProofs.TuraevViro.IsDisjointUnion

variable {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁} {K₂ : PreAbstractSimplicialComplex (Fin n₂)}
  {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂} {S : DiscClosure K P v}
  {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι} (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂)
  (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsAlgClosed k] [IsSpherical C] [IsFusion k C] (Y : ι → Center C)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- **A labelled net on a disjoint union is the product of its two parts.** -/
theorem spaceUnion_incl {l₁ : K₁.OrdEdge → SimpleClass C} {l₂ : K₂.OrdEdge → SimpleClass C}
    {L : K.OrdEdge → SimpleClass C} (hL₁ : ∀ a, L (h.left.embedding.edge a) = l₁ a)
    (hL₂ : ∀ a, L (h.right.embedding.edge a) = l₂ a)
    (ψ₁ : ∀ f, 𝟙_ C ⟶ discWord (S₁.colours (Y ∘ j₁) f)
      (boundaryWord S₁.toMap S₁.orientation S₁.base.1 (fun a => (l₁ a).out) f))
    (ψ₂ : ∀ f, 𝟙_ C ⟶ discWord (S₂.colours (Y ∘ j₂) f)
      (boundaryWord S₂.toMap S₂.orientation S₂.base.1 (fun a => (l₂ a).out) f))
    (x : ∀ f, 𝟙_ C ⟶ discWord (S.colours Y f)
      (boundaryWord S.toMap S.orientation S.base.1 (fun a => (L a).out) f))
    (hx₁ : ∀ f, x (h.left.embedding.face f) ≍ ψ₁ f)
    (hx₂ : ∀ f, x (h.right.embedding.face f) ≍ ψ₂ f) :
    h.spaceUnion k Y
        (discLabelIncl k S₁.toMap S₁.orientation S₁.base (S₁.colours (Y ∘ j₁)) l₁
            (PiTensorProduct.tprod k ψ₁) ⊗ₜ
          discLabelIncl k S₂.toMap S₂.orientation S₂.base (S₂.colours (Y ∘ j₂)) l₂
            (PiTensorProduct.tprod k ψ₂)) =
      discLabelIncl k S.toMap S.orientation S.base (S.colours Y) L (PiTensorProduct.tprod k x) := by
  refine (CellEmbedding.spaceUnion_incl h.isUnion_embedding k (h.left.colours_eq Y)
    (h.right.colours_eq Y) (fun a => (hL₁ a).symm) (fun a => (hL₂ a).symm) _ _).trans ?_
  have key : ∀ {Z W W' : C} (H : W' = W) (p : Z ⟶ W) (q : Z ⟶ W'), p ≍ q → p = q ≫ eqToHom H := by
    rintro Z W _ rfl p q hpq
    rw [eqToHom_refl, Category.comp_id, eq_of_heq hpq]
  exact congrArg _ (tensorUnion_tprod h.isUnion_embedding.face _ _ ψ₁ ψ₂ x
    (fun f => key _ _ _ (hx₁ f)) fun f => key _ _ _ (hx₂ f))

end ShortProofs.TuraevViro.IsDisjointUnion

end
