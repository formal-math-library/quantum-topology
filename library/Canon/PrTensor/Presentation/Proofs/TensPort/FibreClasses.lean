import Canon.PrTensor.Presentation.Proofs.TensPort.HomotopyHom
import Canon.PrTensor.Presentation.Proofs.TensPort.KanSquare

/-!
# Components of homotopy fibres over tuples of objects

For Kan levels, two points of such a fibre are in one component exactly when an edge between
their simplices carries the classes of the paths of one to those of the other.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace PathGroupoid

open Canon.PathGroupoid

variable {Z : SSet.{w}} [SSet.KanComplex Z]

/-- A relation `cls a ≫ cls b = cls c` depends only on the three underlying simplices. -/
theorem triangle_congr {x y z x' y' z' : Z _⦋0⦌} {a : SSet.Edge x y} {b : SSet.Edge y z}
    {c : SSet.Edge x z} {a' : SSet.Edge x' y'} {b' : SSet.Edge y' z'} {c' : SSet.Edge x' z'}
    (h : cls a ≫ cls b = cls c) (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (hc : c.edge = c'.edge) : cls a' ≫ cls b' = cls c' :=
  cls_comp ((nonempty_compStruct h).some.ofEq ha hb hc)

/-- A map of Kan complexes preserves relations `cls a ≫ cls b = cls c`. -/
theorem triangle_map {W : SSet.{w}} [SSet.KanComplex W] (f : Z ⟶ W) {x y z : Z _⦋0⦌}
    {a : SSet.Edge x y} {b : SSet.Edge y z} {c : SSet.Edge x z}
    (h : cls a ≫ cls b = cls c) : cls (a.map f) ≫ cls (b.map f) = cls (c.map f) :=
  cls_comp ((nonempty_compStruct h).some.map f)

/-- Every morphism is inverted by the class of an edge. -/
theorem exists_symm {x y : Z _⦋0⦌} (e : SSet.Edge x y) :
    ∃ g : SSet.Edge y x, cls e ≫ cls g = 𝟙 _ ∧ cls g ≫ cls e = 𝟙 _ := by
  obtain ⟨g, hg⟩ := exists_right_inverse e
  refine ⟨g, hg, ?_⟩
  have : IsIso (cls e) := IsGroupoid.all_isIso _
  rw [← cancel_epi (cls e), ← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- The edge of a family of paths over a point. -/
noncomputable def pathEdge (p : (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ Z) {a b : Z _⦋0⦌}
    (h₀ : SSet.ι₀ ≫ p = SSet.const a) (h₁ : SSet.ι₁ ≫ p = SSet.yonedaEquiv.symm b) :
    SSet.Edge a b :=
  (homotopyEdge p (SSet.yonedaEquiv (𝟙 Δ[0]))).ofEq
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) _).trans
      ((SSet.yonedaEquiv_comp (𝟙 _) (SSet.const a)).symm.trans
        (by rw [Category.id_comp, SSet.yonedaEquiv_const])))
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _).trans
      ((SSet.yonedaEquiv_comp (𝟙 _) (SSet.yonedaEquiv.symm b)).symm.trans
        (by rw [Category.id_comp, Equiv.apply_symm_apply])))

omit [SSet.KanComplex Z] in
/-- A family of paths over a point is recovered from its edge. -/
theorem snd_comp_pathEdge (p : (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ Z) {a b : Z _⦋0⦌}
    (h₀ : SSet.ι₀ ≫ p = SSet.const a) (h₁ : SSet.ι₁ ≫ p = SSet.yonedaEquiv.symm b) :
    snd _ _ ≫ SSet.yonedaEquiv.symm (pathEdge p h₀ h₁).edge = p := by
  let k : (Δ[1] : SSet.{w}) ⟶ Δ[0] ⊗ Δ[1] :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hk : snd _ _ ≫ k = 𝟙 ((Δ[0] : SSet.{w}) ⊗ Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp [k])
  have he : SSet.yonedaEquiv (k ≫ p) = (pathEdge p h₀ h₁).edge := by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (p.app _) (Prod.ext (SSet.stdSimplex.objEquiv.injective
      (Subsingleton.elim _ _)) (SSet.stdSimplex.objEquiv.injective ?_))
    ext i; fin_cases i <;> rfl
  rw [← he, Equiv.symm_apply_apply, ← Category.assoc, hk, Category.id_comp]

omit [SSet.KanComplex Z] in
theorem pathEdge_edge_congr {p p' : (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ Z} {a b a' b' : Z _⦋0⦌}
    {h₀ : SSet.ι₀ ≫ p = SSet.const a} {h₁ : SSet.ι₁ ≫ p = SSet.yonedaEquiv.symm b}
    {h₀' : SSet.ι₀ ≫ p' = SSet.const a'} {h₁' : SSet.ι₁ ≫ p' = SSet.yonedaEquiv.symm b'}
    (h : p = p') : (pathEdge p h₀ h₁).edge = (pathEdge p' h₀' h₁').edge := by
  subst h; rfl

/-- A family of paths read from an edge. -/
noncomputable def edgePath {a b : Z _⦋0⦌} (e : SSet.Edge a b) :
    (Δ[0] : SSet.{w}) ⊗ Δ[1] ⟶ Z :=
  snd _ _ ≫ SSet.yonedaEquiv.symm e.edge

omit [SSet.KanComplex Z] in
theorem edgePath_zero {a b : Z _⦋0⦌} (e : SSet.Edge a b) :
    SSet.ι₀ ≫ edgePath e = SSet.const a := by
  rw [edgePath, SSet.ι₀_snd_assoc, ← SSet.stdSimplex.δ_one_eq_const,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

omit [SSet.KanComplex Z] in
theorem edgePath_one {a b : Z _⦋0⦌} (e : SSet.Edge a b) :
    SSet.ι₁ ≫ edgePath e = SSet.yonedaEquiv.symm b := by
  rw [edgePath, SSet.ι₁_snd_assoc, ← SSet.stdSimplex.δ_zero_eq_const,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq]

omit [SSet.KanComplex Z] in
theorem pathEdge_edgePath {a b : Z _⦋0⦌} (e : SSet.Edge a b) {a' b' : Z _⦋0⦌}
    (h₀ : SSet.ι₀ ≫ edgePath e = SSet.const a')
    (h₁ : SSet.ι₁ ≫ edgePath e = SSet.yonedaEquiv.symm b') :
    (pathEdge (edgePath e) h₀ h₁).edge = e.edge := by
  change (SSet.yonedaEquiv.symm e.edge).app _ (SSet.stdSimplex.objMk₁ 1) = _
  have : (SSet.stdSimplex.objMk₁.{w} (n := 1) 1 : (Δ[1] : SSet.{w}) _⦋1⦌) =
      SSet.yonedaEquiv (𝟙 Δ[1]) := by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext i; fin_cases i <;> rfl
  rw [this, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

end PathGroupoid

namespace SimplicialSpace

open Canon.SimplicialSpace

open PathGroupoid

variable {X : SimplicialSpace.{w}} [∀ a, SSet.KanComplex (X.obj a)] {a b : SimplexCategory}
  {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌}

/-- The constant map on an interval is the identity edge. -/
theorem yonedaEquiv_const_edge {Z : SSet.{w}} (z : Z _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const (X := Δ[1]) z) = (SSet.Edge.id z).edge :=
  congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ Z.map g.op z) (Subsingleton.elim _ _)

/-- The `i`-th vertex map. -/
abbrev vertexMap (X : SimplicialSpace.{w}) (a : SimplexCategory) (i : Fin (a.len + 1)) :
    X.obj (op a) ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ a i).op

namespace VertexFibreSimplex



/-- The edge in `X₀` of the `i`-th path of a point of a homotopy fibre. -/
noncomputable def edge (s : (VertexFibreSimplex X) x (op ⦋0⦌)) (i : Fin (a.len + 1)) :
    SSet.Edge (x i) (((vertexMap X) a i).app _ s.simplex) :=
  pathEdge (s.path i) (s.path_zero i) (s.path_one i)

/-- An edge between the simplices carries the paths of one point to those of the other. -/
def Related (s t : (VertexFibreSimplex X) x (op ⦋0⦌)) : Prop :=
  ∃ e : SSet.Edge s.simplex t.simplex, ∀ i,
    cls (s.edge i) ≫ cls (e.map ((vertexMap X) a i)) = cls (t.edge i)

theorem Related.refl (s : (VertexFibreSimplex X) x (op ⦋0⦌)) : Related s s :=
  ⟨SSet.Edge.id _, fun i ↦ by rw [SSet.Edge.map_id, cls_id, Category.comp_id]⟩

theorem Related.symm {s t : (VertexFibreSimplex X) x (op ⦋0⦌)} (h : Related s t) : Related t s := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg, -⟩ := exists_symm e
  refine ⟨g, fun i ↦ ?_⟩
  rw [← he i, Category.assoc, triangle_map ((vertexMap X) a i) (hg.trans (cls_id _).symm),
    SSet.Edge.map_id, cls_id, Category.comp_id]

theorem Related.trans {s t u : (VertexFibreSimplex X) x (op ⦋0⦌)} (h : Related s t)
    (h' : Related t u) : Related s u := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨g, hg⟩ := cls_surjective (cls e ≫ cls e')
  refine ⟨g, fun i ↦ ?_⟩
  rw [← he' i, ← he i, Category.assoc, triangle_map ((vertexMap X) a i) hg.symm]

end VertexFibreSimplex

open VertexFibreSimplex

/-- The ends of an edge of a fibre are related. -/
theorem related_of_edge {s t : ((vertexFibre X) x) _⦋0⦌} (E : SSet.Edge s t) : Related s t := by
  have hs : ((vertexFibre X) x).δ 1 E.edge = s := E.src_eq
  have ht : ((vertexFibre X) x).δ 0 E.edge = t := E.tgt_eq
  refine ⟨SSet.Edge.mk E.edge.simplex (congrArg VertexFibreSimplex.simplex hs)
    (congrArg VertexFibreSimplex.simplex ht), fun i ↦ ?_⟩
  let H : (Δ[1] : SSet.{w}) ⊗ Δ[1] ⟶ X _⦋0⦌ := E.edge.path i
  let v : Fin 2 → (Δ[1] : SSet.{w}) _⦋0⦌ := fun j ↦ SSet.stdSimplex.obj₀Equiv.symm j
  let d : SSet.Edge (v 0) (v 1) := SSet.Edge.mk (SSet.stdSimplex.objMk₁ 1)
    (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl))
    (SSet.stdSimplex.objEquiv.injective (by ext j; fin_cases j; rfl))
  have hn := homotopyEdge_natural H d
  have hd : SSet.yonedaEquiv (𝟙 Δ[1]) = d.edge := by
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext j; fin_cases j <;> rfl
  have bottom : (d.map (SSet.ι₀ ≫ H)).edge = (SSet.Edge.id (x i)).edge := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (E.edge.path_zero i) _) _).trans ?_
    refine (congrArg _ hd.symm).trans ?_
    refine ((SSet.yonedaEquiv_comp (𝟙 Δ[1]) _).symm.trans
      (congrArg SSet.yonedaEquiv (Category.id_comp _))).trans ?_
    exact yonedaEquiv_const_edge (x i)
  have top : (d.map (SSet.ι₁ ≫ H)).edge =
      (((vertexMap X) a i).app _ E.edge.simplex) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (E.edge.path_one i) _) _).trans ?_
    refine (congrArg _ hd.symm).trans ?_
    exact ((SSet.yonedaEquiv_comp (𝟙 Δ[1]) _).symm.trans
      (congrArg SSet.yonedaEquiv (Category.id_comp _))).trans (Equiv.apply_symm_apply _ _)
  have side : ∀ (j : Fin 2) (k : Fin 2) (u : ((vertexFibre X) x) _⦋0⦌),
      ((vertexFibre X) x).δ j E.edge = u → j ≠ k →
      (u.edge i).edge = (homotopyEdge H (v k)).edge := by
    intro j k u hu hjk
    subst hu
    refine congrArg (H.app _) (Prod.ext ?_ rfl)
    refine SSet.stdSimplex.objEquiv.injective ?_
    fin_cases j <;> fin_cases k <;> simp_all <;> (ext q; fin_cases q <;> rfl)
  obtain ⟨w, hw⟩ := cls_surjective (cls (homotopyEdge H (v 0)) ≫ cls (d.map (SSet.ι₁ ≫ H)))
  have hx : (SSet.ι₀ ≫ H).app _ (v 0) = x i ∧ (SSet.ι₀ ≫ H).app _ (v 1) = x i := by
    constructor <;>
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (E.edge.path_zero i) _) _).trans
        (by simp)
  have hy : (SSet.ι₁ ≫ H).app _ (v 1) = ((vertexMap X) a i).app _ t.simplex := by
    rw [← (d.map (SSet.ι₁ ≫ H)).tgt_eq, top]
    exact (NatTrans.naturality_apply ((vertexMap X) a i) _ _).symm.trans
      (congrArg _ (congrArg VertexFibreSimplex.simplex ht))
  let w' : SSet.Edge (x i) (((vertexMap X) a i).app _ t.simplex) := w.ofEq hx.1 hy
  have lower : cls (t.edge i) = cls w' := by
    refine (Category.id_comp _).symm.trans ?_
    rw [← cls_id]
    exact triangle_congr (hn.trans hw.symm) bottom (side 0 1 t ht (by decide)).symm
      rfl
  rw [lower]
  exact triangle_congr hw.symm (side 1 0 s hs (by decide)).symm top rfl

/-- Related points lie in one component. -/
theorem π₀_mk_eq_of_related {s t : ((vertexFibre X) x) _⦋0⦌} (h : Related s t) :
    SSet.π₀.mk s = SSet.π₀.mk t := by
  obtain ⟨e, he⟩ := h
  have hsq : ∀ i, cls (SSet.Edge.id (x i)) ≫ cls (t.edge i) =
      cls (s.edge i) ≫ cls (e.map ((vertexMap X) a i)) := fun i ↦ by
    rw [cls_id, Category.id_comp, he i]
  choose H h₀ h₁ hl hr using fun i ↦ exists_square _ _ _ _ (hsq i)
  let E : ((vertexFibre X) x) _⦋1⦌ :=
    { simplex := e.edge
      path := H
      path_zero := fun i ↦ (h₀ i).trans (by
        apply SSet.yonedaEquiv.injective
        exact (Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const_edge (x i)).symm)
      path_one := h₁ }
  have hsrc : ((vertexFibre X) x).δ 1 E = s :=
    VertexFibreSimplex.ext e.src_eq (funext fun i ↦ (hl i).trans (snd_comp_pathEdge _ _ _))
  have htgt : ((vertexFibre X) x).δ 0 E = t :=
    VertexFibreSimplex.ext e.tgt_eq (funext fun i ↦ (hr i).trans (snd_comp_pathEdge _ _ _))
  exact SSet.π₀.sound (SSet.Edge.mk E hsrc htgt)

/-- Two points are in one component exactly when they are related. -/
theorem π₀_mk_eq_iff_related {s t : ((vertexFibre X) x) _⦋0⦌} :
    SSet.π₀.mk s = SSet.π₀.mk t ↔ Related s t := by
  refine ⟨fun h ↦ ?_, π₀_mk_eq_of_related⟩
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel _ _ e => exact related_of_edge e.some
  | refl s => exact Related.refl s
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SimplicialSpace

end BraidedDualizability.BrTensModel.Universe
