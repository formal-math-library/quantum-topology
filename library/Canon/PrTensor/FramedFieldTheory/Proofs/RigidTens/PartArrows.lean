/-
Arrows of a space over a Tens with framed pointings.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.Part

/-!
# Arrows of a space with framed pointings

An arrow of the homotopy category of the first direction is its edge moved along two paths. As
pointings are carried along paths, its image is good exactly when this edge is a good cell. So
the arrows of the part on good cells are the arrows with good images.

* `BraidedDualizability.FramedPointing.exists_paths_edge`: an arrow is an edge moved along paths.
* `BraidedDualizability.FramedPointing.Pointings.isGoodAt_map_iff`: goodness of its image.
* `BraidedDualizability.FramedPointing.Pointings.exists_map_eq_of_isGoodAt`: good arrows lift to
  the part.
-/

noncomputable section

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.HoPoint PrTensor CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability.FramedPointing

open TensBridge SegalDiagram

/-- The image along the identity of an arrow of a path. -/
theorem arrow_pathImage_id {Z : SimplicialObject SSet.{v}} {hZ : IsSegalSpace Z}
    [SSet.KanComplex (Z _⦋0⦌)] {x y : HoPoint (isSegalSpace_const (Z _⦋0⦌))} (r : x ⟶ y)
    (R : Δ[1] ⟶ Z _⦋0⦌) (hr : arrow r = pathArrow R) :
    arrow (pathImage hZ (𝟙 _) r) = (pathArrow R).map (constMap Z) := by
  rw [arrow_pathImage, hr]
  exact congrArg (fun a => HoArrow.map a (pathArrow R))
    ((congrArg (· ≫ constMap Z) ((Functor.const SimplexCategoryᵒᵖ).map_id _)).trans
      (Category.id_comp _))

/-- An arrow is an edge of its component moved along two paths. -/
theorem exists_moved_edge {Z : SimplicialObject SSet.{v}} {hZ : IsSegalSpace Z}
    [SSet.KanComplex (Z _⦋0⦌)] {p q : HoPoint hZ} (f : p ⟶ q) :
    ∃ (e : (Z _⦋1⦌) _⦋0⦌) (P Q : Δ[1] ⟶ Z _⦋0⦌),
      intervalVertex 0 ≫ P = SSet.const (edgeSource Z e) ∧
        intervalVertex 1 ≫ P = SSet.const p.point ∧
      intervalVertex 0 ≫ Q = SSet.const (edgeTarget Z e) ∧
        intervalVertex 1 ≫ Q = SSet.const q.point ∧
      SSet.π₀.mk e = (arrow f).edgeClass ∧
      ∀ (s t : HoPoint hZ) (hs : edgeSource Z e = s.point) (ht : edgeTarget Z e = t.point)
        (u : s ⟶ p) (v : t ⟶ q), arrow u = (pathArrow P).map (constMap Z) →
          arrow v = (pathArrow Q).map (constMap Z) → edgeHom e hs ht ≫ v = u ≫ f := by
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
  let g : (⟨edgeSource Z e⟩ : HoPoint hZ) ⟶ ⟨edgeTarget Z e⟩ := edgeHom e rfl rfl
  have hf : f = mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ g := by
    refine hk.symm.trans (Eq.trans ?_ (mapSpace.pathEquiv_mk_ofEdge Z e P Q hP₀ hP₁ hQ₀ hQ₁).symm)
    exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm_apply_eq.1 hkP)
  refine ⟨e, P, Q, hP₀, hP₁, hQ₀, hQ₁, ?_, ?_⟩
  · rw [hf]
    exact (HoArrow.edgeClass_ofEdge e).symm.trans (FFT.mapπ₀_fst_pathEquiv _ _ _ _ _ _ _).symm
  rintro ⟨s⟩ ⟨t⟩ hs ht u v hu hv
  change edgeSource Z e = s at hs
  change edgeTarget Z e = t at ht
  subst hs ht
  have hfix : mapSpace.pathEquiv Z (SSet.const (edgeSource Z e)) (SSet.const (edgeTarget Z e))
      (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) g = g :=
    Bridge.pathEquiv_mk_point Z (SSet.const e) (SSet.comp_const _ _) (SSet.comp_const _ _)
      rfl rfl rfl rfl _ _ (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm
      (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1)
  have kl := composite_eq hZ ((isComposite_pathEquiv_iff Z (SSet.const (edgeSource Z e)) P Q
    (hc _ 0) (hc _ 1) hP₀ hP₁ hQ₀ hQ₁ _ g _).1 (isComposite_idPoint_left Z (hZ.1 0) _))
  have kr := composite_eq hZ ((isComposite_pathEquiv_iff Z (SSet.const (edgeSource Z e))
    (SSet.const (edgeTarget Z e)) Q (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) hQ₀ hQ₁ g _ _).1
      (isComposite_idPoint_right Z (hZ.1 0) _))
  rw [hfix] at kr
  rw [FFT.eq_pathEquiv_of_arrow_eq P hP₀ hP₁ u hu, FFT.eq_pathEquiv_of_arrow_eq Q hQ₀ hQ₁ v hv, hf]
  exact kr.trans kl.symm

/-- An arrow is an edge of its component between the arrows of two paths. -/
theorem exists_paths_edge {Z : SimplicialObject SSet.{v}} {hZ : IsSegalSpace Z}
    [SSet.KanComplex (Z _⦋0⦌)] {p q : HoPoint hZ} (f : p ⟶ q) :
    ∃ (e : (Z _⦋1⦌) _⦋0⦌)
      (t₀ : (⟨edgeSource Z e⟩ : HoPoint (isSegalSpace_const (Z _⦋0⦌))) ⟶ ⟨p.point⟩)
      (t₁ : (⟨edgeTarget Z e⟩ : HoPoint (isSegalSpace_const (Z _⦋0⦌))) ⟶ ⟨q.point⟩),
      SSet.π₀.mk e = (arrow f).edgeClass ∧
        edgeHom (p := objAt hZ (𝟙 _) ⟨edgeSource Z e⟩) (q := objAt hZ (𝟙 _) ⟨edgeTarget Z e⟩)
            e rfl rfl ≫ pathImage hZ (𝟙 _) t₁ = pathImage hZ (𝟙 _) t₀ ≫ f := by
  obtain ⟨e, P, Q, hP₀, hP₁, hQ₀, hQ₁, he, h⟩ := exists_moved_edge f
  have ends : ∀ {R : Δ[1] ⟶ Z _⦋0⦌} {i : Fin 2} {x : (Z _⦋0⦌) _⦋0⦌},
      intervalVertex i ≫ R = SSet.const x → pathEnd R i = x := fun h =>
    (congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _)
  obtain ⟨t₀, h₀⟩ := exists_arrow_eq (hZ := isSegalSpace_const (Z _⦋0⦌)) (pathArrow P)
    (p := ⟨edgeSource Z e⟩) (q := ⟨p.point⟩) (ends hP₀) (ends hP₁)
  obtain ⟨t₁, h₁⟩ := exists_arrow_eq (hZ := isSegalSpace_const (Z _⦋0⦌)) (pathArrow Q)
    (p := ⟨edgeTarget Z e⟩) (q := ⟨q.point⟩) (ends hQ₀) (ends hQ₁)
  exact ⟨e, t₀, t₁, he, h _ _ rfl rfl _ _ (arrow_pathImage_id t₀ P h₀)
    (arrow_pathImage_id t₁ Q h₁)⟩

namespace Pointings

variable {n : ℕ} {C T : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)} {k : Type u} [Field k]
  {hT : IsSymmetricMonoidal T}
  {L : @LabelData k _ (gammaLevel (hoPointsDiagram hT) 1) _
    (segalDiagram_hoPointsDiagram hT).monoidalCategory}
  {π : C ⟶ T} {E : gammaLevel (hoPointsDiagram hT) 0} [∀ m, SSet.KanComplex ((line C m) _⦋0⦌)]
  (ϖ : Pointings hT L π E) (hC : IsSymmetricMonoidal C) {m : ℕ}
  {p q : gammaLevel (hoPointsDiagram hC) m}

/-- An image of an arrow is good exactly when an edge of its component is a good cell. -/
theorem isGoodAt_map_iff (f : p ⟶ q) {z : ((line C m) _⦋1⦌) _⦋0⦌}
    (hz : SSet.π₀.mk z = (arrow f).edgeClass) :
    LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L (ϖ.pt p.point) (ϖ.pt q.point)
        ((HoPoint.map (hZ := isSegalSpace_firstSlice hC m) (hZ' := isSegalSpace_firstSlice hT m)
          (lineMap π m)).map f) ↔ ϖ.IsGoodCell z := by
  have := (isSegalSpace_firstSlice hC m).1 1
  have := (isSegalSpace_firstSlice hT m).1 0
  let hS := isSegalSpace_firstSlice hC m
  let hS' := isSegalSpace_firstSlice hT m
  let φ := (lineMap π m).app (op ⦋0⦌)
  let M := HoPoint.map (hZ := hS) (hZ' := hS') (lineMap π m)
  obtain ⟨e, t₀, t₁, he, h⟩ := exists_paths_edge f
  have himg : ∀ {x y : HoPoint (isSegalSpace_const ((line C m) _⦋0⦌))} (r : x ⟶ y),
      arrow (M.map (pathImage hS (𝟙 _) r)) = arrow (pathImage hS' φ r) := fun r =>
    (arrow_map_pathImage (hZ' := hS') (lineMap π m) (𝟙 _) r).trans
      (congrArg (fun a => arrow (pathImage hS' a r)) (Category.id_comp _))
  let K₀ := HoPoint (isSegalSpace_const ((line C m) _⦋0⦌))
  have hedge : arrow (M.map (edgeHom (p := objAt hS (𝟙 _) (⟨edgeSource (line C m) e⟩ : K₀))
      (q := objAt hS (𝟙 _) (⟨edgeTarget (line C m) e⟩ : K₀)) e rfl rfl)) =
        arrow (cellHom (hT := hT) π e) :=
    (arrow_map _ _).trans ((congrArg (HoArrow.map _) (arrow_edgeHom _ _ _)).trans
      ((HoArrow.map_ofEdge _ _).trans (arrow_edgeHom _ _ _).symm))
  have hw : cellHom (hT := hT) π e ≫ pathImage hS' φ t₁ = pathImage hS' φ t₀ ≫ M.map f := by
    have e₁ : M.map (pathImage hS (𝟙 _) t₁) = pathImage hS' φ t₁ := arrow_injective (himg t₁)
    have e₀ : M.map (pathImage hS (𝟙 _) t₀) = pathImage hS' φ t₀ := arrow_injective (himg t₀)
    rw [← e₁, ← e₀, ← arrow_injective hedge]
    exact ((M.map_comp _ _).symm.trans (congrArg M.map h)).trans (M.map_comp _ _)
  have hcell : ϖ.IsGoodCell z ↔ ϖ.IsGoodCell e :=
    ⟨fun g => g.congr ϖ (hz.trans he.symm), fun g => g.congr ϖ (he.trans hz.symm)⟩
  refine Iff.trans ?_ hcell.symm
  let eS := asIso (pathImage hS' φ t₀)
  let eT := asIso (pathImage hS' φ t₁)
  have hp : ϖ.pt (edgeSource (line C m) e) ≫ eS.hom = ϖ.pt p.point := ϖ.path t₀
  have hq : ϖ.pt (edgeTarget (line C m) e) ≫ eT.hom = ϖ.pt q.point := ϖ.path t₁
  constructor
  · refine fun g => LabelData.IsGoodAt.congr _ g eS.symm eT.symm ?_ ?_ ?_
    · rw [← hp]
      exact (Category.assoc _ _ _).trans
        ((congrArg (ϖ.pt _ ≫ ·) eS.hom_inv_id).trans (Category.comp_id _))
    · rw [← hq]
      exact (Category.assoc _ _ _).trans
        ((congrArg (ϖ.pt _ ≫ ·) eT.hom_inv_id).trans (Category.comp_id _))
    · refine (Iso.comp_inv_eq _).2 (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact (Iso.eq_inv_comp _).2 hw.symm
  · exact fun g => LabelData.IsGoodAt.congr _ g eS eT hp hq hw

/-- The maps of an interval to itself are the identity and the constants. -/
theorem eq_id_or_eq_const (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    θ = 𝟙 _ ∨ ∃ i : Fin 2, θ = SimplexCategory.const ⦋1⦌ ⦋1⦌ i := by
  have key : ∀ a b : Fin 2, a ≤ b → (a = 0 ∧ b = 1) ∨ a = b := by decide
  rcases key _ _ (θ.toOrderHom.monotone (Fin.zero_le (1 : Fin 2))) with ⟨h₀, h₁⟩ | h
  · left
    ext i : 3
    fin_cases i
    · exact h₀
    · exact h₁
  · refine Or.inr ⟨θ.toOrderHom 0, ?_⟩
    ext i : 3
    fin_cases i
    · rfl
    · exact h.symm

include hC in
/-- A good cell is in the part on good cells. -/
theorem mem_goodPart_of_isGoodCell {z : ((line C m) _⦋1⦌) _⦋0⦌} (h : ϖ.IsGoodCell z) :
    z ∈ ϖ.goodPart m (op (cellShape n)) := by
  intro v
  let S := sliceFunctor (0 : Fin (n + 1)) (zeroIndex (n + 1))
  obtain ⟨θ, rfl⟩ : ∃ θ : ⦋1⦌ ⟶ ⦋1⦌, S.map θ = v := by
    refine ⟨v 0, funext fun i => ?_⟩
    by_cases hi : i = 0
    · subst hi
      rfl
    · have : Subsingleton (cellShape n i ⟶ cellShape n i) := by
        rw [show cellShape n i = ⦋0⦌ by simp [cellShape, sliceFunctor, hi]]
        infer_instance
      exact Subsingleton.elim _ _
  rcases eq_id_or_eq_const θ with rfl | ⟨i, rfl⟩
  · rwa [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
  · have e : SimplexCategory.const ⦋1⦌ ⦋1⦌ i =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
      ext j : 3
      rfl
    rw [e, Functor.map_comp, op_comp, Functor.map_comp]
    exact ϖ.isGoodCell_σ _

/-- A good arrow between images of the objects of the part on good cells comes from the part,
when it comes from the space. -/
theorem exists_map_eq_of_isGoodAt {D : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)} (ι : D ⟶ C)
    (hι : ∀ (j : SegalGamma) K, IsComponentInclusion ((ι.app j).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app j).app K).app (op ⦋0⦌)) ↔ z ∈ ϖ.goodPart j K)
    (hD : IsSymmetricMonoidal D) {x y : gammaLevel (hoPointsDiagram hD) m}
    (f : (HoPoint.map (hZ := isSegalSpace_firstSlice hD m) (hZ' := isSegalSpace_firstSlice hC m)
        (lineMap ι m)).obj x ⟶
      (HoPoint.map (hZ := isSegalSpace_firstSlice hD m) (hZ' := isSegalSpace_firstSlice hC m)
        (lineMap ι m)).obj y)
    (hf : LabelData.IsGoodAt (segalDiagram_hoPointsDiagram hT) L (ϖ.pt _) (ϖ.pt _)
      ((HoPoint.map (hZ := isSegalSpace_firstSlice hC m) (hZ' := isSegalSpace_firstSlice hT m)
        (lineMap π m)).map f)) :
    ∃ g : x ⟶ y, (HoPoint.map (lineMap ι m)).map g = f := by
  have := (isSegalSpace_firstSlice hC m).1 1
  obtain ⟨t, ht⟩ := SSet.π₀.mk_surjective (f : SSet.π₀ (mapSpace (line C m) _ _))
  let e := (hoPullback.fst _ _).app (op ⦋0⦌) t
  have he : SSet.π₀.mk e = (arrow f).edgeClass :=
    (SSet.mapπ₀_mk _ t).symm.trans (congrArg (SSet.mapπ₀ _) ht)
  have hgood := (ϖ.isGoodAt_map_iff hC f he).1 hf
  have hrange : e ∈ Set.range (((lineMap ι m).app (op ⦋1⦌)).app (op ⦋0⦌)) := by
    exact ((hι _ _).2 e).2 (ϖ.mem_goodPart_of_isGoodCell hC hgood)
  obtain ⟨c, hc⟩ := exists_mapπ₀_eq (φ := lineMap ι m) (fun j => (hι _ _).1) t hrange
  exact ⟨c, hc.trans ht⟩

end Pointings

end BraidedDualizability.FramedPointing

end
