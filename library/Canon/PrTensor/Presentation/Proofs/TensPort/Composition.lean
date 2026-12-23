import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.HomotopyFiber
import Canon.PrTensor.Presentation.Proofs.TensPort.KanWeakEquivalence
import Canon.PrTensor.Presentation.Proofs.TensPort.FibreClasses

/-!
# Splitting homotopy fibres of a Segal space

For a Segal space the components of the homotopy fibre over a tuple of objects are the pairs of
components over its front and back parts. This is the composition of morphisms in the homotopy
category.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace PathGroupoid

open Canon.PathGroupoid

variable {A B Z : SSet.{w}} [SSet.KanComplex Z]

omit [SSet.KanComplex Z] in
/-- The map out of a point at a vertex is the constant map. -/
theorem yonedaEquiv_symm_vertex (z : Z _⦋0⦌) :
    SSet.yonedaEquiv.symm z = SSet.const (X := Δ[0]) z := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]

omit [SSet.KanComplex Z] in
/-- The edge of a constant path is the identity edge. -/
theorem homotopyEdge_fst (z : Z _⦋0⦌) :
    (homotopyEdge (fst (Δ[0] : SSet.{w}) Δ[1] ≫ SSet.yonedaEquiv.symm z)
      (SSet.yonedaEquiv (𝟙 Δ[0]))).edge = (SSet.Edge.id z).edge := by
  rw [yonedaEquiv_symm_vertex, SSet.comp_const]
  exact congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ Z.map r.op z) (Subsingleton.elim _ _)

/-- The edge traced by the tautological homotopy at a point is the path of that point. -/
theorem homotopyEdge_hofibEval_edge (f : A ⟶ Z) (g : B ⟶ Z)
    (q : (homotopyFiberProduct f g) _⦋0⦌) :
    (homotopyEdge (hofibEval f g) q).edge =
      (homotopyEdge q.path (SSet.yonedaEquiv (𝟙 Δ[0]))).edge := by
  simp only [homotopyEdge_edge]
  rw [← whiskerRight_hofibEval f g q]
  refine congrArg ((hofibEval f g).app _) (Prod.ext ?_ rfl)
  exact ((NatTrans.naturality_apply (SSet.yonedaEquiv.symm q) (SimplexCategory.σ 0).op
    (SSet.yonedaEquiv (𝟙 Δ[0]))).trans (congrArg _
      ((SSet.yonedaEquiv_comp (𝟙 _) (SSet.yonedaEquiv.symm q)).symm.trans
        (by rw [Category.id_comp]; exact Equiv.apply_symm_apply _ q)))).symm

/-- Along an edge of a homotopy fibre product the paths of its ends commute with the images of
its two projections. -/
theorem hofibEval_natural (f : A ⟶ Z) (g : B ⟶ Z) {q q' : (homotopyFiberProduct f g) _⦋0⦌}
    (E : SSet.Edge q q') {γ : SSet.Edge (f.app _ q.fst) (g.app _ q.snd)}
    {γ' : SSet.Edge (f.app _ q'.fst) (g.app _ q'.snd)}
    (h : (homotopyEdge q.path (SSet.yonedaEquiv (𝟙 Δ[0]))).edge = γ.edge)
    (h' : (homotopyEdge q'.path (SSet.yonedaEquiv (𝟙 Δ[0]))).edge = γ'.edge) :
    cls ((E.map (hofibSource f g)).map f) ≫ cls γ' =
      cls γ ≫ cls ((E.map (hofibTarget f g)).map g) := by
  obtain ⟨w, hw⟩ := cls_surjective
    (cls (E.map (SSet.ι₀ ≫ hofibEval f g)) ≫ cls (homotopyEdge (hofibEval f g) q'))
  have v₀ : (SSet.ι₀ ≫ hofibEval f g).app _ q = f.app _ q.fst := by rw [ι₀_hofibEval]; rfl
  have v₁ : (SSet.ι₁ ≫ hofibEval f g).app _ q' = g.app _ q'.snd := by rw [ι₁_hofibEval]; rfl
  have e₀ : (E.map (SSet.ι₀ ≫ hofibEval f g)).edge = ((E.map (hofibSource f g)).map f).edge := by
    simp only [SSet.Edge.map_edge]; rw [ι₀_hofibEval]; rfl
  have e₁ : (E.map (SSet.ι₁ ≫ hofibEval f g)).edge = ((E.map (hofibTarget f g)).map g).edge := by
    simp only [SSet.Edge.map_edge]; rw [ι₁_hofibEval]; rfl
  have hq := (homotopyEdge_hofibEval_edge f g q).trans h
  have hq' := (homotopyEdge_hofibEval_edge f g q').trans h'
  have hw' : (w.ofEq v₀ v₁).edge = w.edge := rfl
  exact (triangle_congr hw.symm e₀ hq' hw'.symm).trans
    (triangle_congr ((homotopyEdge_natural (hofibEval f g) E).symm.trans hw.symm)
      hq e₁ hw'.symm).symm

end PathGroupoid

namespace SimplicialSpace

open Canon.SimplicialSpace

open PathGroupoid VertexFibreSimplex

variable {X : SimplicialSpace.{w}} {m l : ℕ} {x : Fin (m + l + 1) → (X _⦋0⦌) _⦋0⦌}

theorem frontIncl_last_eq_backIncl_zero (m l : ℕ) :
    (frontIncl m l).toOrderHom (Fin.last m) = (backIncl m l).toOrderHom 0 :=
  Fin.ext (show m = m + ((0 : Fin (l + 1)) : ℕ) by simp)

namespace vertexFibre



/-- The two halves of a point over a tuple of objects, up to paths. -/
noncomputable def splitting (x : Fin (m + l + 1) → (X _⦋0⦌) _⦋0⦌)
    {xf : Fin (m + 1) → (X _⦋0⦌) _⦋0⦌} {xb : Fin (l + 1) → (X _⦋0⦌) _⦋0⦌}
    (hf : ∀ i, xf i = x ((frontIncl m l).toOrderHom i))
    (hb : ∀ i, xb i = x ((backIncl m l).toOrderHom i))
    (c : SSet.π₀ ((vertexFibre X (a := ⦋m + l⦌)) x)) :
    SSet.π₀ ((vertexFibre X (a := ⦋m⦌)) xf) × SSet.π₀ ((vertexFibre X (a := ⦋l⦌)) xb) :=
  (SSet.mapπ₀ (reindex (frontIncl m l) hf) c, SSet.mapπ₀ (reindex (backIncl m l) hb) c)

theorem splitting_injective (hX : X.IsSegalSpace) {xf : Fin (m + 1) → (X _⦋0⦌) _⦋0⦌}
    {xb : Fin (l + 1) → (X _⦋0⦌) _⦋0⦌} (hf : ∀ i, xf i = x ((frontIncl m l).toOrderHom i))
    (hb : ∀ i, xb i = x ((backIncl m l).toOrderHom i)) :
    Function.Injective (splitting x hf hb) := by
  have := hX.isKan
  obtain rfl : xf = _ := funext hf
  obtain rfl : xb = _ := funext hb
  intro c c' h
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c'
  obtain ⟨e₁, he₁⟩ := π₀_mk_eq_iff_related.1 (congrArg Prod.fst h)
  obtain ⟨e₂, he₂⟩ := π₀_mk_eq_iff_related.1 (congrArg Prod.snd h)
  let f := (vertexMap X) ⦋m⦌ (Fin.last m)
  let g := (vertexMap X) ⦋l⦌ (0 : Fin (l + 1))
  have hw (σ : (X _⦋m + l⦌) _⦋0⦌) :
      g.app _ ((X.map (backIncl m l).op).app _ σ) =
        f.app _ ((X.map (frontIncl m l).op).app _ σ) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_frontIncl_last m l) _) σ).symm
  let e₂' := (e₂.map g).ofEq (hw s.simplex) (hw t.simplex)
  have hk := frontIncl_last_eq_backIncl_zero m l
  have hcls : cls (e₁.map f) = cls e₂' := by
    have h₁ := he₁ (Fin.last m)
    refine (cancel_epi (cls (VertexFibreSimplex.edge
      ((reindex (frontIncl m l) hf).app _ s) (Fin.last m)))).1 ?_
    refine h₁.trans (Eq.symm ?_)
    refine triangle_congr (he₂ 0) ?_ rfl ?_
    · exact pathEdge_edge_congr (congrArg s.path hk.symm)
    · exact pathEdge_edge_congr (congrArg t.path hk.symm)
  obtain ⟨H, hH₀, hH₁, hHl, hHr⟩ := exists_square (e₁.map f) e₂'
    (SSet.Edge.id _) (SSet.Edge.id _)
    ((Category.comp_id _).trans (hcls.trans (Category.id_comp _).symm))
  let φ := homotopyFiberProduct.lift (f := f) (g := g) (X.map (frontIncl m l).op)
    (X.map (backIncl m l).op) (X.map_frontIncl_last m l)
  have : SSet.KanComplex (homotopyFiberProduct f g) := kanComplex_homotopyFiberProduct f g
  have : (PathGroupoid.map φ).IsEquivalence := isEquivalence_map (hX.segal m l)
  let E : (homotopyFiberProduct f g) _⦋1⦌ :=
    { fst := e₁.edge, snd := e₂.edge, path := H, path_zero := hH₀, path_one := hH₁ }
  have hconst : ∀ z : (X _⦋0⦌) _⦋0⦌,
      snd (Δ[0] : SSet.{w}) Δ[1] ≫ SSet.yonedaEquiv.symm (SSet.Edge.id z).edge =
        fst _ _ ≫ SSet.yonedaEquiv.symm z := fun z ↦ by
    rw [← yonedaEquiv_const_edge, Equiv.symm_apply_apply, yonedaEquiv_symm_vertex,
      SSet.comp_const, SSet.comp_const]
  let Ee : SSet.Edge (φ.app _ s.simplex) (φ.app _ t.simplex) := SSet.Edge.mk E
    (HomotopyFiberProductSimplex.ext e₁.src_eq e₂.src_eq (hHl.trans (hconst _)))
    (HomotopyFiberProductSimplex.ext e₁.tgt_eq e₂.tgt_eq (hHr.trans (hconst _)))
  obtain ⟨r, hr⟩ := cls_surjective
    ((PathGroupoid.map φ).preimage (X := PathGroupoid.vertex s.simplex)
        (Y := PathGroupoid.vertex t.simplex) (cls Ee))
  have hr' : cls (r.map φ) = cls Ee :=
    (map_cls φ r).symm.trans ((congrArg _ hr).trans (Functor.map_preimage _ _))
  have hfront : cls (r.map (X.map (frontIncl m l).op)) = cls e₁ :=
    congrArg ((PathGroupoid.map (hofibSource f g)).map) hr'
  have hback : cls (r.map (X.map (backIncl m l).op)) = cls e₂ :=
    congrArg ((PathGroupoid.map (hofibTarget f g)).map) hr'
  refine π₀_mk_eq_of_related ⟨r, fun i ↦ ?_⟩
  by_cases hi : i.val ≤ m
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (m + 1), (frontIncl m l).toOrderHom j = i :=
      ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, Fin.ext rfl⟩
    have h₁ := he₁ j
    have hv : cls ((r.map (X.map (frontIncl m l).op)).map ((vertexMap X) ⦋m⦌ j)) =
        cls (e₁.map ((vertexMap X) ⦋m⦌ j)) :=
      congrArg (PathGroupoid.map ((vertexMap X) ⦋m⦌ j)).map hfront
    exact triangle_congr ((congrArg (_ ≫ ·) hv).trans h₁) rfl
        (const_map_apply (frontIncl m l) j _ r.edge) rfl
  · obtain ⟨j, rfl⟩ : ∃ j : Fin (l + 1), (backIncl m l).toOrderHom j = i :=
      ⟨⟨i.val - m, by have : i.val < m + l + 1 := i.isLt; omega⟩,
        Fin.ext (show m + (i.val - m) = i.val by omega)⟩
    have h₁ := he₂ j
    have hv : cls ((r.map (X.map (backIncl m l).op)).map ((vertexMap X) ⦋l⦌ j)) =
        cls (e₂.map ((vertexMap X) ⦋l⦌ j)) :=
      congrArg (PathGroupoid.map ((vertexMap X) ⦋l⦌ j)).map hback
    exact triangle_congr ((congrArg (_ ≫ ·) hv).trans h₁) rfl
        (const_map_apply (backIncl m l) j _ r.edge) rfl

theorem splitting_surjective (hX : X.IsSegalSpace) {xf : Fin (m + 1) → (X _⦋0⦌) _⦋0⦌}
    {xb : Fin (l + 1) → (X _⦋0⦌) _⦋0⦌} (hf : ∀ i, xf i = x ((frontIncl m l).toOrderHom i))
    (hb : ∀ i, xb i = x ((backIncl m l).toOrderHom i)) :
    Function.Surjective (splitting x hf hb) := by
  have := hX.isKan
  obtain rfl : xf = _ := funext hf
  obtain rfl : xb = _ := funext hb
  rintro ⟨c, c'⟩
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective c'
  let f := (vertexMap X) ⦋m⦌ (Fin.last m)
  let g := (vertexMap X) ⦋l⦌ (0 : Fin (l + 1))
  have hk := frontIncl_last_eq_backIncl_zero m l
  let b := (VertexFibreSimplex.edge t 0).ofEq (congrArg x hk.symm) rfl
  obtain ⟨γ, hγ⟩ := cls_surjective (inv (cls (VertexFibreSimplex.edge s (Fin.last m))) ≫ cls b)
  let p : (homotopyFiberProduct f g) _⦋0⦌ :=
    { fst := s.simplex, snd := t.simplex, path := edgePath γ
      path_zero := (edgePath_zero γ).trans (yonedaEquiv_symm_vertex _).symm
      path_one := edgePath_one γ }
  let φ := homotopyFiberProduct.lift (f := f) (g := g) (X.map (frontIncl m l).op)
    (X.map (backIncl m l).op) (X.map_frontIncl_last m l)
  have : SSet.KanComplex (homotopyFiberProduct f g) := kanComplex_homotopyFiberProduct f g
  have : (PathGroupoid.map φ).IsEquivalence := isEquivalence_map (hX.segal m l)
  obtain ⟨⟨σ⟩, ⟨iso⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := PathGroupoid.map φ) (PathGroupoid.vertex p)
  obtain ⟨E, -⟩ := cls_surjective (x := φ.app _ σ) (y := p) iso.hom
  let e₁ : SSet.Edge ((X.map (frontIncl m l).op).app _ σ) s.simplex := E.map (hofibSource f g)
  let e₂ : SSet.Edge ((X.map (backIncl m l).op).app _ σ) t.simplex := E.map (hofibTarget f g)
  let a₂ := (e₂.map g).ofEq
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_frontIncl_last m l) _) σ).symm rfl
  have hγ₂ : cls (e₁.map f) ≫ cls γ = cls a₂ := by
    have hn := hofibEval_natural f g E
      (γ := (SSet.Edge.id (f.app _ ((X.map (frontIncl m l).op).app _ σ))).ofEq rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_frontIncl_last m l) _) σ))
      (γ' := γ) (homotopyEdge_fst _) (pathEdge_edgePath γ (edgePath_zero γ) (edgePath_one γ))
    obtain ⟨w, hw⟩ := cls_surjective (cls (e₁.map f) ≫ cls γ)
    rw [← hw]
    refine ((triangle_congr (a' := SSet.Edge.id _) (b' := a₂) (hn.symm.trans hw.symm)
      rfl rfl rfl).symm.trans ?_)
    exact (congrArg (· ≫ cls a₂) (cls_id _)).trans (Category.id_comp _)
  have hfr : ∀ j : Fin (m + 1), ∃ r : SSet.Edge (x ((frontIncl m l).toOrderHom j))
      (((vertexMap X) ⦋m⦌ j).app _ ((X.map (frontIncl m l).op).app _ σ)),
      cls r ≫ cls (e₁.map ((vertexMap X) ⦋m⦌ j)) = cls (VertexFibreSimplex.edge s j) := fun j ↦ by
    obtain ⟨r, hr⟩ := cls_surjective
      (cls (VertexFibreSimplex.edge s j) ≫ inv (cls (e₁.map ((vertexMap X) ⦋m⦌ j))))
    exact ⟨r, by rw [hr, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  have hbk : ∀ j : Fin (l + 1), ∃ r : SSet.Edge (x ((backIncl m l).toOrderHom j))
      (((vertexMap X) ⦋l⦌ j).app _ ((X.map (backIncl m l).op).app _ σ)),
      cls r ≫ cls (e₂.map ((vertexMap X) ⦋l⦌ j)) = cls (VertexFibreSimplex.edge t j) := fun j ↦ by
    obtain ⟨r, hr⟩ := cls_surjective
      (cls (VertexFibreSimplex.edge t j) ≫ inv (cls (e₂.map ((vertexMap X) ⦋l⦌ j))))
    exact ⟨r, by rw [hr, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
  choose rf hrf using hfr
  choose rb hrb using hbk
  have hbound (i : Fin (m + l + 1)) : i.val - m < l + 1 := by have := i.isLt; omega
  let r : ∀ i, SSet.Edge (x i) (((vertexMap X) ⦋m + l⦌ i).app _ σ) := fun i ↦
    if hi : i.val ≤ m then
      (rf ⟨i.val, Nat.lt_succ_of_le hi⟩).ofEq rfl (const_map_apply (frontIncl m l) _ _ σ)
    else
      (rb ⟨i.val - m, hbound i⟩).ofEq
        (congrArg x (Fin.ext (show m + (i.val - m) = i.val by omega)))
        ((const_map_apply (backIncl m l) _ _ σ).trans
          (congrArg (fun k ↦ ((vertexMap X) ⦋m + l⦌ k).app _ σ)
            (Fin.ext (show m + (i.val - m) = i.val by omega))))
  let u : ((vertexFibre X (a := ⦋m + l⦌)) x) _⦋0⦌ :=
    { simplex := σ
      path := fun i ↦ edgePath (r i)
      path_zero := fun i ↦ edgePath_zero (r i)
      path_one := fun i ↦ edgePath_one (r i) }
  have hr₁ : ∀ j, (r ((frontIncl m l).toOrderHom j)).edge = (rf j).edge := fun j ↦ by
    simp only [r]
    rw [dif_pos (show ((frontIncl m l).toOrderHom j).val ≤ m from Nat.le_of_lt_succ j.isLt)]
    rfl
  have hr₂ : ∀ j : Fin (l + 1), j ≠ 0 →
      (r ((backIncl m l).toOrderHom j)).edge = (rb j).edge := fun j hj ↦ by
    have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp only [r]
    rw [dif_neg (show ¬ ((backIncl m l).toOrderHom j).val ≤ m from
      show ¬ (m + j.val ≤ m) by omega)]
    exact congrArg (fun k ↦ (rb k).edge) (Fin.ext (show m + j.val - m = j.val by omega))
  refine ⟨SSet.π₀.mk u, Prod.ext (π₀_mk_eq_of_related ⟨e₁, fun j ↦ ?_⟩)
    (π₀_mk_eq_of_related ⟨e₂, fun j ↦ ?_⟩)⟩
  · exact triangle_congr (hrf j)
      ((hr₁ j).symm.trans (pathEdge_edgePath _ _ _).symm) rfl rfl
  · by_cases hj : j = 0
    · subst hj
      have hlast : cls (rf (Fin.last m)) ≫ cls a₂ = cls b := by
        refine (congrArg (cls (rf (Fin.last m)) ≫ ·) hγ₂.symm).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ cls γ) (hrf _))).trans ?_
        exact (congrArg (_ ≫ ·) hγ).trans (IsIso.hom_inv_id_assoc _ _)
      refine triangle_congr hlast ?_ rfl rfl
      refine ((hr₁ (Fin.last m)).symm.trans ?_).trans (pathEdge_edgePath _ _ _).symm
      exact congrArg (fun k ↦ (r k).edge) hk
    · exact triangle_congr (hrb j)
        ((hr₂ j hj).symm.trans (pathEdge_edgePath _ _ _).symm) rfl rfl

/-- Composition of morphisms up to paths: the components over a tuple of objects of a Segal space
are the pairs of components over its two parts. -/
theorem splitting_bijective (hX : X.IsSegalSpace) {xf : Fin (m + 1) → (X _⦋0⦌) _⦋0⦌}
    {xb : Fin (l + 1) → (X _⦋0⦌) _⦋0⦌} (hf : ∀ i, xf i = x ((frontIncl m l).toOrderHom i))
    (hb : ∀ i, xb i = x ((backIncl m l).toOrderHom i)) :
    Function.Bijective (splitting x hf hb) :=
  ⟨splitting_injective hX hf hb, splitting_surjective hX hf hb⟩

end vertexFibre

end SimplicialSpace

end BraidedDualizability.BrTensModel.Universe
