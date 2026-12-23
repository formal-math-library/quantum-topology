/-
The component of an arrow of the homotopy category among the edges.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathNaturality
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Cells

/-!
# The component of an arrow among the edges

An arrow of the homotopy category of a simplicial space has an edge under it, well defined up to
paths of edges (`HigherCat.HoArrow.edgeClass`). In a complete Segal space composing with
isomorphisms on either side does not change this component, as isomorphisms come from paths of
objects. In any Segal space an arrow is its edge between isomorphisms, which are arrows of paths.

* `exists_edge_conj_paths`, `exists_edge_between_isos`: an arrow is its edge between isomorphisms.
* `edgeClass_conj`: invariance under isomorphisms.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

open HigherCat HigherCat.HoPoint

variable {Z Z' : SimplicialObject SSet.{u}}

/-- Moving the ends along paths keeps the component. -/
theorem mapπ₀_fst_pathEquiv [SSet.KanComplex (Z _⦋1⦌)] [SSet.KanComplex (Z _⦋0⦌ ⊗ Z _⦋0⦌)]
    {x y x' y' : (Z _⦋0⦌) _⦋0⦌} (P Q : Δ[1] ⟶ Z _⦋0⦌)
    (hP₀ : intervalVertex 0 ≫ P = SSet.const x) (hP₁ : intervalVertex 1 ≫ P = SSet.const x')
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const y) (hQ₁ : intervalVertex 1 ≫ Q = SSet.const y')
    (f : SSet.π₀ (mapSpace Z x y)) :
    SSet.mapπ₀ (hoPullback.fst _ _) (mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ f) =
      SSet.mapπ₀ (hoPullback.fst _ _) f := by
  have h := (hoPullback.pathEquiv_eq_iff _ _ _ _ f _).1
    (rfl : mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ f = _)
  have h' := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) h
  refine Eq.trans ?_ (((SSet.mapπ₀_comp_apply _ _ _).trans h').trans
    (SSet.mapπ₀_comp_apply _ _ _).symm).symm |>.trans ?_ <;>
    rw [hoPullback.map_fst, Category.comp_id]

variable {hZ : IsSegalSpace Z} {p p' q q' : HoPoint hZ}

/-- The path arrow of a path is the identity moved along it. -/
theorem eq_pathEquiv_of_arrow_eq [SSet.KanComplex (Z _⦋1⦌)]
    [SSet.KanComplex (Z _⦋0⦌ ⊗ Z _⦋0⦌)] (R : Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ R = SSet.const p.point)
    (h₁ : intervalVertex 1 ≫ R = SSet.const q.point) (w : p ⟶ q)
    (hw : arrow w = (pathArrow R).map (constMap Z)) :
    w = mapSpace.pathEquiv Z (SSet.const p.point) R (SSet.comp_const _ _) (SSet.comp_const _ _)
      h₀ h₁ (𝟙 p) := by
  refine arrow_injective (hw.trans ?_)
  have e₀ : pathEnd R 0 = p.point :=
    (congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)
  have e₁ : pathEnd R 1 = q.point :=
    (congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)
  refine (HoArrow.map_mk_pathPoint (constMap Z) ((constMap_app_zero_apply Z _).trans e₀)
    ((constMap_app_zero_apply Z _).trans e₁) _ _ _ _ _ _ _).trans ?_
  refine congrArg (fun c => (⟨p.point, q.point, c⟩ : HoArrow Z)) (Eq.trans ?_
    (pathEquiv_mk_point_eq _ (mapSpace.edgeSource_σ Z _) (mapSpace.edgeTarget_σ Z _)
      (SSet.const p.point) R (SSet.comp_const _ _) (SSet.comp_const _ _) h₀ h₁).symm)
  refine congrArg (fun c => SSet.π₀.mk (SSet.yonedaEquiv c))
    (mapSpace.pathPoint_ext ?_ ?_ ?_ _ _ _ _ _ _ _ _)
  · rw [e₀]
    exact congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => (Z.map k.op).app (op ⦋0⦌) p.point) (Subsingleton.elim _ _)
  · rw [constMap_app_zero, Category.comp_id, e₀]
  · rw [constMap_app_zero, Category.comp_id]

/-- Composing with the arrow of a path keeps the component. -/
theorem edgeClass_comp_pathArrow (f : p ⟶ q) (R : Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ R = SSet.const q.point)
    (h₁ : intervalVertex 1 ≫ R = SSet.const q'.point) (v : q ⟶ q')
    (hv : arrow v = (pathArrow R).map (constMap Z)) :
    (arrow (f ≫ v)).edgeClass = (arrow f).edgeClass := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  have hc : ∀ (x : (Z _⦋0⦌) _⦋0⦌) i,
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Z _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  obtain ⟨f₀, rfl⟩ := (mapSpace.pathEquiv Z (SSet.const p.point) (SSet.const q.point)
    (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1)).surjective f
  have key := composite_eq hZ ((isComposite_pathEquiv_iff Z (SSet.const p.point)
    (SSet.const q.point) R (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) h₀ h₁ f₀ _ _).1
      (isComposite_idPoint_right Z (hZ.1 0) f₀))
  rw [eq_pathEquiv_of_arrow_eq R h₀ h₁ v hv]
  refine (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) key).trans ?_
  exact (mapπ₀_fst_pathEquiv _ _ _ _ _ _ f₀).trans (mapπ₀_fst_pathEquiv _ _ _ _ _ _ f₀).symm

/-- Composing after the arrow of a path keeps the component. -/
theorem edgeClass_pathArrow_comp (f : p ⟶ q) (R : Δ[1] ⟶ Z _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ R = SSet.const p'.point)
    (h₁ : intervalVertex 1 ≫ R = SSet.const p.point) (v : p' ⟶ p)
    (hv : arrow v = (pathArrow R).map (constMap Z)) :
    (arrow (v ≫ f)).edgeClass = (arrow f).edgeClass := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  have hc : ∀ (x : (Z _⦋0⦌) _⦋0⦌) i,
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Z _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  obtain ⟨f₀, rfl⟩ := (mapSpace.pathEquiv Z R (SSet.const q.point)
    h₀ h₁ (hc _ 0) (hc _ 1)).surjective f
  have key := composite_eq hZ ((isComposite_pathEquiv_iff Z (SSet.const p'.point) R
    (SSet.const q.point) (hc _ 0) (hc _ 1) h₀ h₁ (hc _ 0) (hc _ 1) _ f₀ _).1
      (isComposite_idPoint_left Z (hZ.1 0) f₀))
  rw [eq_pathEquiv_of_arrow_eq R h₀ h₁ v hv]
  refine (congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) key).trans ?_
  exact (mapπ₀_fst_pathEquiv _ _ _ _ _ _ f₀).trans (mapπ₀_fst_pathEquiv _ _ _ _ _ _ f₀).symm

/-- **An arrow is conjugate along paths of points to an edge of its component.** -/
theorem exists_edge_conj_paths (f : p ⟶ q) : ∃ (e : (Z _⦋1⦌) _⦋0⦌) (s t : HoPoint hZ)
    (hs : edgeSource Z e = s.point) (ht : edgeTarget Z e = t.point) (v : s ⟶ p) (w : t ⟶ q)
    (P Q : Δ[1] ⟶ Z _⦋0⦌),
    intervalVertex 0 ≫ P = SSet.const s.point ∧ intervalVertex 1 ≫ P = SSet.const p.point ∧
    intervalVertex 0 ≫ Q = SSet.const t.point ∧ intervalVertex 1 ≫ Q = SSet.const q.point ∧
    arrow v = (pathArrow P).map (constMap Z) ∧ arrow w = (pathArrow Q).map (constMap Z) ∧
    IsIso v ∧ IsIso w ∧ SSet.π₀.mk e = (arrow f).edgeClass ∧
      v ≫ f = edgeHom e hs ht ≫ w := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  have hc : ∀ (x : (Z _⦋0⦌) _⦋0⦌) i,
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Z _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  obtain ⟨k, hk⟩ := SSet.π₀.mk_surjective (f : SSet.π₀ (mapSpace Z p.point q.point))
  obtain ⟨e, P, Q, hP₀, hP₁, hQ₀, hQ₁, hkP⟩ :=
    mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm k)
  let s : HoPoint hZ := ⟨edgeSource Z e⟩
  let t : HoPoint hZ := ⟨edgeTarget Z e⟩
  have hf : f = mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ (edgeHom (p := s) (q := t) e rfl rfl) := by
    refine hk.symm.trans (Eq.trans ?_ (mapSpace.pathEquiv_mk_ofEdge Z e P Q hP₀ hP₁ hQ₀ hQ₁).symm)
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm_apply_eq.1 hkP)
  -- moving one end at a time
  have hfix : mapSpace.pathEquiv Z (SSet.const s.point) (SSet.const t.point) (hc _ 0) (hc _ 1)
      (hc _ 0) (hc _ 1) (edgeHom (p := s) (q := t) e rfl rfl) =
        edgeHom (p := s) (q := t) e rfl rfl :=
    Bridge.pathEquiv_mk_point Z (SSet.const e) (SSet.comp_const _ _) (SSet.comp_const _ _)
      rfl rfl rfl rfl _ _ (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm
      (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1)
  have kl := composite_eq hZ ((isComposite_pathEquiv_iff Z P (SSet.const s.point)
    (SSet.const t.point) hP₀ hP₁ (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) _
    (edgeHom (p := s) (q := t) e rfl rfl) _).1 (isComposite_idPoint_left Z (hZ.1 0) _))
  have kr := composite_eq hZ ((isComposite_pathEquiv_iff Z P (SSet.const t.point) Q
    hP₀ hP₁ (hc _ 0) (hc _ 1) hQ₀ hQ₁ (edgeHom (p := s) (q := t) e rfl rfl) _ _).1
      (isComposite_idPoint_right Z (hZ.1 0) _))
  rw [hfix] at kl
  let a : p ⟶ s := mapSpace.pathEquiv Z P (SSet.const s.point) hP₀ hP₁ (hc _ 0) (hc _ 1)
    (SSet.π₀.mk (mapSpace.idPoint Z s.point))
  let b : t ⟶ q := mapSpace.pathEquiv Z (SSet.const t.point) Q (hc _ 0) (hc _ 1) hQ₀ hQ₁
    (SSet.π₀.mk (mapSpace.idPoint Z t.point))
  let moved : ∀ {x y : HoPoint hZ} {c : (Z _⦋0⦌) _⦋0⦌} (R R' : Δ[1] ⟶ Z _⦋0⦌)
      (_ : intervalVertex 0 ≫ R = SSet.const c) (_ : intervalVertex 1 ≫ R = SSet.const x.point)
      (_ : intervalVertex 0 ≫ R' = SSet.const c)
      (_ : intervalVertex 1 ≫ R' = SSet.const y.point), x ⟶ y :=
    fun {x y c} R R' h₀ h₁ h₀' h₁' =>
      mapSpace.pathEquiv Z R R' h₀ h₁ h₀' h₁' (SSet.π₀.mk (mapSpace.idPoint Z c))
  have back : ∀ {x y : HoPoint hZ} {c : (Z _⦋0⦌) _⦋0⦌} (R R' : Δ[1] ⟶ Z _⦋0⦌) (h₀ :
        intervalVertex 0 ≫ R = SSet.const c) (h₁ : intervalVertex 1 ≫ R = SSet.const x.point)
      (h₀' : intervalVertex 0 ≫ R' = SSet.const c)
      (h₁' : intervalVertex 1 ≫ R' = SSet.const y.point),
      moved R R' h₀ h₁ h₀' h₁' ≫ moved R' R h₀' h₁' h₀ h₁ = 𝟙 x := fun R R' h₀ h₁ h₀' h₁' =>
    (composite_eq hZ ((isComposite_pathEquiv_iff Z R R' R h₀ h₁ h₀' h₁' h₀ h₁ _ _ _).1
      (isComposite_idPoint_left Z (hZ.1 0) _))).trans (mapSpace.pathEquiv_mk_idPoint Z R h₀ h₁)
  have inv_of : ∀ {x y : HoPoint hZ} {c : (Z _⦋0⦌) _⦋0⦌} (R R' : Δ[1] ⟶ Z _⦋0⦌) (h₀ :
        intervalVertex 0 ≫ R = SSet.const c) (h₁ : intervalVertex 1 ≫ R = SSet.const x.point)
      (h₀' : intervalVertex 0 ≫ R' = SSet.const c)
      (h₁' : intervalVertex 1 ≫ R' = SSet.const y.point), IsIso (moved R R' h₀ h₁ h₀' h₁') :=
    fun R R' h₀ h₁ h₀' h₁' =>
      ⟨moved R' R h₀' h₁' h₀ h₁, back R R' h₀ h₁ h₀' h₁', back R' R h₀' h₁' h₀ h₁⟩
  have ends : ∀ {x y : HoPoint hZ} (R : Δ[1] ⟶ Z _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ R = SSet.const x.point)
      (h₁ : intervalVertex 1 ≫ R = SSet.const y.point),
      ∃ c : x ⟶ y, arrow c = (pathArrow R).map (constMap Z) ∧
        c = moved (SSet.const x.point) R (hc _ 0) (hc _ 1) h₀ h₁ := fun R h₀ h₁ => by
    obtain ⟨c, hc'⟩ := exists_arrow_eq (hZ := hZ) ((pathArrow R).map (constMap Z))
      ((constMap_app_zero_apply Z _).trans
        ((congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)))
      ((constMap_app_zero_apply Z _).trans
        ((congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)))
    exact ⟨c, hc', eq_pathEquiv_of_arrow_eq R h₀ h₁ c hc'⟩
  obtain ⟨v, hv, hv'⟩ := ends (x := s) (y := p) P hP₀ hP₁
  obtain ⟨w, hw, hw'⟩ := ends (x := t) (y := q) Q hQ₀ hQ₁
  refine ⟨e, s, t, rfl, rfl, v, w, P, Q, hP₀, hP₁, hQ₀, hQ₁, hv, hw,
    hv' ▸ inv_of _ _ _ _ _ _, hw' ▸ inv_of _ _ _ _ _ _, ?_, ?_⟩
  · rw [hf]
    exact (HoArrow.edgeClass_ofEdge e).symm.trans (mapπ₀_fst_pathEquiv _ _ _ _ _ _ _).symm
  · have hfa : f = a ≫ edgeHom (p := s) (q := t) e rfl rfl ≫ b := by
      rw [← Category.assoc, hf]
      exact kr.symm.trans (congrArg (· ≫ b) kl.symm)
    rw [hv', hw', hfa, ← Category.assoc]
    exact (congrArg (· ≫ _) (back _ _ _ _ _ _)).trans (Category.id_comp _)

/-- **An arrow is an edge of its component between isomorphisms.** -/
theorem exists_edge_between_isos (f : p ⟶ q) : ∃ (e : (Z _⦋1⦌) _⦋0⦌) (s t : HoPoint hZ)
    (hs : edgeSource Z e = s.point) (ht : edgeTarget Z e = t.point) (a : p ⟶ s) (b : t ⟶ q),
    IsIso a ∧ IsIso b ∧ SSet.π₀.mk e = (arrow f).edgeClass ∧ f = a ≫ edgeHom e hs ht ≫ b := by
  obtain ⟨e, s, t, hs, ht, v, w, _, _, _, _, _, _, _, _, hv, hw, he, h⟩ := exists_edge_conj_paths f
  exact ⟨e, s, t, hs, ht, inv v, w, inferInstance, hw, he, ((IsIso.inv_comp_eq v).2 h.symm).symm⟩

/-- **Composing with isomorphisms keeps the component** in a complete Segal space. -/
theorem edgeClass_conj (hc : IsCompleteSegalSpace Z) (a : p' ⟶ p) [IsIso a] (f : p ⟶ q)
    (b : q ⟶ q') [IsIso b] :
    (arrow (a ≫ f ≫ b)).edgeClass = (arrow f).edgeClass := by
  suffices h : ∀ {x y : HoPoint hZ} (t : x ⟶ y) [IsIso t],
      (∀ {z : HoPoint hZ} (g : z ⟶ x), (arrow (g ≫ t)).edgeClass = (arrow g).edgeClass) ∧
        ∀ {z : HoPoint hZ} (g : y ⟶ z), (arrow (t ≫ g)).edgeClass = (arrow g).edgeClass from
    ((h a).2 _).trans ((h b).1 f)
  intro x y t _
  obtain ⟨g, hs, ht, hg⟩ := CobordismLow.DimensionTwo.DualPart.isPath_of_isIso hc t
  have := hZ.1 0
  let hK : IsSegalSpace (constSimplicialSpace (Z _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨g, rfl⟩ := exists_arrow_eq (hZ := hK) g (p := ⟨x.point⟩) (q := ⟨y.point⟩) hs ht
  obtain ⟨c, p, q, P, Q, hP₀, hP₁, hQ₀, hQ₁, hp, hq, hpq⟩ := exists_pathArrow_comp g
  obtain ⟨p', hp'⟩ := exists_arrow_eq (hZ := hZ) ((arrow p).map (constMap Z)) (p := ⟨c.point⟩)
    (q := x) (constMap_app_zero_apply Z _) (constMap_app_zero_apply Z _)
  obtain ⟨q', hq'⟩ := exists_arrow_eq (hZ := hZ) ((arrow q).map (constMap Z)) (p := ⟨c.point⟩)
    (q := y) (constMap_app_zero_apply Z _) (constMap_app_zero_apply Z _)
  have hcomp : p' ≫ t = q' := by
    refine (isComposite_arrow_iff _ _ _).1 ?_
    rw [hp', hq', ← hg, ← hpq]
    exact (isComposite_arrow p g).map (constMap Z)
  rw [hp] at hp'
  rw [hq] at hq'
  have : IsIso q' := IsPath.isIso ⟨pathArrow Q,
    (congrArg SSet.yonedaEquiv hQ₀).trans (SSet.yonedaEquiv_const _),
    (congrArg SSet.yonedaEquiv hQ₁).trans (SSet.yonedaEquiv_const _), hq'.symm⟩
  have : IsIso p' := by
    have : IsIso (p' ≫ t) := by rw [hcomp]; infer_instance
    exact IsIso.of_isIso_comp_right p' t
  refine ⟨fun {z} w => ?_, fun {z} w => ?_⟩
  · refine (congrArg (fun s => (arrow s).edgeClass)
      (show w ≫ t = (w ≫ inv p') ≫ q' by rw [← hcomp]; simp)).trans ?_
    rw [edgeClass_comp_pathArrow _ Q hQ₀ hQ₁ q' hq',
      ← edgeClass_comp_pathArrow (w ≫ inv p') P hP₀ hP₁ p' hp']
    simp
  · rw [← edgeClass_pathArrow_comp (t ≫ w) P hP₀ hP₁ p' hp', ← Category.assoc, hcomp,
      edgeClass_pathArrow_comp w Q hQ₀ hQ₁ q' hq']

end BraidedDualizability.FFT
