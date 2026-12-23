import Canon.TangleGeneral.Labels.Proofs.Framed
import Canon.TangleGeneral.Labels.Proofs.Point
import Canon.TangleGeneral.Local.Proofs.Pointed
import Mathlib.Topology.Homotopy.Contractible

/-!
# Tangles with labels in a contractible space

Maps of labels that are weak equivalences on every level do not change pointed maps into a
target, nor their values at labelled points, and labels joined by a path over the base plane give
homotopic evaluations. So in a contractible space of labels the pointed maps are the values at
any one labelled point, as soon as this holds for framed tangles.

## Main results

* `TangleGeneral.Labels.isWeakEquivalence_evLabel_map_iff`: maps of labels.
* `TangleGeneral.Labels.isWeakEquivalence_evLabel_of_path`: labels in one path component over
  the base plane.
* `TangleGeneral.Labels.isWeakEquivalence_evLabel_of_contractible`: contractible label spaces.
-/

open CategoryTheory Simplicial Opposite HigherCat

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

open HigherBord HigherTangle TangleGeneral.Local

section Change

variable {r e n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
  {C : NUpleSimplicialSpace.{0} (e + n)} {x : C.Obj}

/-- The restriction of pointed maps along a map of labels. -/
abbrev restrictLabels (f : C(P, P')) (hf : ∀ z, a' (f z) = a z)
    (C : NUpleSimplicialSpace.{0} (e + n)) (x : C.Obj) :
    pointedMapSpace (emptyLabelled a') C x ⟶ pointedMapSpace (emptyLabelled a) C x :=
  pointedPrecomp (Labelled.map f hf) (emptyLabelled_map f hf) C x

/-- Restriction along a map of labels followed by evaluation is evaluation at the image. -/
theorem restrictLabels_evLabel (f : C(P, P')) (hf : ∀ z, a' (f z) = a z) (p : P)
    (hp : a p = basePoint r e n) :
    restrictLabels f hf C x ≫ evLabel a p hp C x = evLabel a' (f p) ((hf p).trans hp) C x := by
  simp only [restrictLabels, pointedPrecomp, evLabel, pointedMapSpace.map_comp,
    labelledPointMap_map, Category.comp_id]

/-- Restriction along a levelwise weak equivalence of labelled tangles is a weak equivalence. -/
theorem isWeakEquivalence_restrictLabels (f : C(P, P')) (hf : ∀ z, a' (f z) = a z)
    (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : ∀ K, IsWeakEquivalence ((Labelled.map f hf (a := a) (a' := a')).app K)) :
    IsWeakEquivalence (restrictLabels f hf C x) :=
  isWeakEquivalence_pointedPrecomp _ _ hC (HigherCat.Bridge.isWeakEquivalence_precomp h hC) x

/-- A levelwise weak equivalence of labels preserves and reflects that evaluation is a weak
equivalence. -/
theorem isWeakEquivalence_evLabel_map_iff (f : C(P, P')) (hf : ∀ z, a' (f z) = a z)
    (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : ∀ K, IsWeakEquivalence ((Labelled.map f hf (a := a) (a' := a')).app K)) (p : P)
    (hp : a p = basePoint r e n) {q : P'} (hq : f p = q) (hq' : a' q = basePoint r e n) :
    IsWeakEquivalence (evLabel a' q hq' C x) ↔ IsWeakEquivalence (evLabel a p hp C x) := by
  subst hq
  rw [← restrictLabels_evLabel f hf p hp]
  have hw := isWeakEquivalence_restrictLabels (x := x) f hf hC h
  exact ⟨fun H => hw.of_comp_left H, hw.comp⟩

variable (r e n) in
/-- The labels on an interval over the base plane. -/
abbrev intervalMap :
    C(unitInterval, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))) :=
  ContinuousMap.const unitInterval (basePoint r e n)

variable (r e n) in
/-- The interval of labels over the base plane is levelwise weakly equivalent to one label. -/
theorem isWeakEquivalence_intervalCollapse (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((Labelled.map (a := intervalMap r e n) (a' := baseMap r e n)
      (ContinuousMap.const unitInterval PUnit.unit) fun _ => rfl).app K) :=
  Labelled.isWeakEquivalence_map_app (a := intervalMap r e n) (a' := baseMap r e n)
    (ContinuousMap.const unitInterval PUnit.unit) (fun _ => rfl)
    (ContinuousMap.const PUnit (0 : unitInterval)) (fun _ => rfl)
    ⟨fun w => w.1 * w.2, continuous_fst.mul continuous_snd⟩ (fun _ _ => rfl)
    (fun z => zero_mul z) (fun z => one_mul z) ⟨fun w => w.2, continuous_snd⟩ (fun _ _ => rfl)
    (fun _ => rfl) (fun _ => rfl) K

/-- Labels joined by a path over the base plane: evaluation at one is a weak equivalence when
evaluation at the other is. -/
theorem isWeakEquivalence_evLabel_of_path (hC : ∀ d, SSet.KanComplex (C.obj d))
    (c : C(unitInterval, P))
    (hc : ∀ u, a (c u) = basePoint r e n) {p q : P} (h₀ : c 0 = p) (h₁ : c 1 = q)
    (hp : a p = basePoint r e n) (hq : a q = basePoint r e n)
    (h : IsWeakEquivalence (evLabel a p hp C x)) : IsWeakEquivalence (evLabel a q hq C x) := by
  subst h₀ h₁
  let ρ := restrictLabels (a := intervalMap r e n) (a' := baseMap r e n)
    (ContinuousMap.const unitInterval PUnit.unit) (fun _ => rfl) C x
  let sec (u : unitInterval) := restrictLabels (a := baseMap r e n) (a' := intervalMap r e n)
    (ContinuousMap.const PUnit u) (fun _ => rfl) C x
  have hρsec : ∀ u, ρ ≫ sec u = 𝟙 _ := fun u => by
    refine (pointedPrecomp_comp _ _ _ _ C x).trans ?_
    refine Eq.trans ?_ (pointedMapSpace.map_id _ C x)
    unfold pointedPrecomp
    congr 1
  have := kanComplex_pointedMapSpace (emptyLabelled (intervalMap r e n)) hC x
  have := kanComplex_pointedMapSpace (emptyLabelled (baseMap r e n)) hC x
  obtain ⟨g, -, hg⟩ := (isWeakEquivalence_restrictLabels (x := x)
    (ContinuousMap.const unitInterval PUnit.unit) (fun _ => rfl) hC
    (isWeakEquivalence_intervalCollapse r e n)).exists_homotopyInverse
  have hsec : ∀ u, HomotopyClass.mk (sec u) = HomotopyClass.mk g := fun u => by
    have h' := HomotopyClass.mk_comp_congr_left hg (sec u)
    rw [Category.id_comp, Category.assoc] at h'
    exact h'.symm.trans
      (congrArg HomotopyClass.mk ((congrArg (g ≫ ·) (hρsec u)).trans (Category.comp_id g)))
  have hev : ∀ u, evLabel a (c u) (hc u) C x = restrictLabels c hc C x ≫ sec u ≫
      evLabel (baseMap r e n) PUnit.unit rfl C x := fun u =>
    ((congrArg (restrictLabels c hc C x ≫ ·)
      (restrictLabels_evLabel (a := baseMap r e n) (a' := intervalMap r e n)
        (ContinuousMap.const PUnit u) (fun _ => rfl) PUnit.unit rfl)).trans
      (restrictLabels_evLabel (a := intervalMap r e n) c hc u rfl)).symm
  rw [hev] at h ⊢
  exact h.of_homotopyClass_eq (HomotopyClass.mk_comp_congr_right _
    (HomotopyClass.mk_comp_congr_left ((hsec 0).trans (hsec 1).symm) _))

end Change

section Contractible

variable {e n : ℕ} {C : NUpleSimplicialSpace.{0} (e + n)} {x : C.Obj}

/-- The only label of framed tangles at the framed point. -/
def baseLoop (r e n : ℕ) : PathSpace (baseMap r e n) :=
  ⟨(PUnit.unit, ContinuousMap.const unitInterval (basePoint r e n)), rfl⟩

/-- Evaluation at the framed point of tangles with one label is a weak equivalence when
evaluation at the origin is one. -/
theorem isWeakEquivalence_evLabel_baseLoop (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsWeakEquivalence (evOrigin e n C x)) :
    IsWeakEquivalence (evLabel (pathStart (baseMap 0 e n)) (baseLoop 0 e n) rfl C x) := by
  have he : Tang.empty 0 e n ≫ ofTang 0 e n = emptyLabelled (pathStart (baseMap 0 e n)) := by
    ext K L : 3
    refine ConcreteCategory.hom_ext _ _ fun I => ?_
    exact LabelledSimplex.ext_label (σ := ((Tang.empty 0 e n ≫ ofTang 0 e n).app K).app L I)
      (τ := LabelledSimplex.empty _ I) rfl fun _ hq _ => hq.elim
  have hp : representable.desc (Tang.point 0 e n) ≫ ofTang 0 e n =
      labelledPointMap (pathStart (baseMap 0 e n)) (baseLoop 0 e n) rfl := by
    ext m L : 3
    refine ConcreteCategory.hom_ext _ _ fun g => ?_
    exact LabelledSimplex.ext_label
      (σ := ((representable.desc (Tang.point 0 e n) ≫ ofTang 0 e n).app m).app L g)
      (τ := ((labelledPointMap _ (baseLoop 0 e n) rfl).app m).app L g) rfl
      fun _ _ _ => rfl
  have hw : IsWeakEquivalence (pointedPrecomp (ofTang 0 e n) he C x) :=
    isWeakEquivalence_pointedPrecomp _ _ hC (HigherCat.Bridge.isWeakEquivalence_precomp
      (fun K => isWeakEquivalence_of_isIso ((tangIso 0 e n).app K).inv) hC) x
  have hev : evLabel (pathStart (baseMap 0 e n)) (baseLoop 0 e n) rfl C x =
      pointedPrecomp (ofTang 0 e n) he C x ≫ evOrigin e n C x := by
    simp only [pointedPrecomp, evOrigin, evLabel, pointedMapSpace.map_comp, hp, Category.comp_id]
  rw [hev]
  exact hw.comp h

open unitInterval

/-- Evaluation at the point whose label is a path from the base plane, for labels over the end
of the path, is a weak equivalence when evaluation at the origin is one. -/
theorem isWeakEquivalence_evLabel_path (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsWeakEquivalence (evOrigin e n C x))
    {Q : RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))}
    (one : PathSpace (ContinuousMap.const PUnit Q))
    (h₀ : pathStart _ one = basePoint 0 e n) :
    IsWeakEquivalence (evLabel (pathStart _) one h₀ C x) := by
  let γ := one.1.2
  let Γ : C(I × PUnit, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))) :=
    γ.comp ContinuousMap.fst
  have hΓ₀ : ∀ z, Γ (0, z) = baseMap 0 e n z := fun _ => h₀
  have hΓ₁ : ∀ z, Γ (1, z) = ContinuousMap.const PUnit Q z := fun _ => one.2
  let part : C(I, C(I, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n))))) :=
    (γ.comp ⟨fun w : I × I => w.1 * w.2, continuous_fst.mul continuous_snd⟩).curry
  let walk : C(I, PathSpace Γ) :=
    ⟨fun u => ⟨((u, PUnit.unit), part u), congrArg γ (mul_one u)⟩,
      ((continuous_id.prodMk continuous_const).prodMk part.continuous).subtype_mk _⟩
  have hwalk : ∀ u, pathStart Γ (walk u) = basePoint 0 e n := fun u =>
    (congrArg γ (mul_zero u)).trans h₀
  have hstart : pathMap (endIncl₀ PUnit) hΓ₀ (baseLoop 0 e n) = walk 0 :=
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
      (h₀.symm.trans (congrArg γ (zero_mul t).symm) :)))
  have hend : pathMap (endIncl₁ PUnit) hΓ₁ one = walk 1 :=
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => (congrArg γ (one_mul t).symm :)))
  have s₁ : IsWeakEquivalence (evLabel (pathStart Γ) (walk 0) (hwalk 0) C x) :=
    (isWeakEquivalence_evLabel_map_iff (pathMap (endIncl₀ PUnit) hΓ₀) (fun _ => rfl) hC
      (isWeakEquivalence_cylinder_zero Γ hΓ₀) (baseLoop 0 e n) rfl hstart (hwalk 0)).2
      (isWeakEquivalence_evLabel_baseLoop hC h)
  exact (isWeakEquivalence_evLabel_map_iff (pathMap (endIncl₁ PUnit) hΓ₁) (fun _ => rfl) hC
    (isWeakEquivalence_cylinder_one Γ hΓ₁) one h₀ hend (hwalk 1)).1
    (isWeakEquivalence_evLabel_of_path hC walk hwalk rfl rfl (hwalk 0) (hwalk 1) s₁)

variable {X : Type} [TopologicalSpace X]
  {π : C(X, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n))))}

/-- Over a constant plane and a contractible space, evaluation at every labelled point is a weak
equivalence when evaluation at the origin is one. -/
theorem isWeakEquivalence_evLabel_flat (hC : ∀ d, SSet.KanComplex (C.obj d))
    (h : IsWeakEquivalence (evOrigin e n C x))
    {Q : RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))}
    (z : PathSpace (ContinuousMap.const X Q)) (hz : pathStart _ z = basePoint 0 e n)
    (c : C(I × X, X)) (hc₀ : ∀ y, c (0, y) = z.1.1) (hc₁ : ∀ y, c (1, y) = y) :
    IsWeakEquivalence (evLabel (pathStart _) z hz C x) :=
  (isWeakEquivalence_evLabel_map_iff (pathMap (ContinuousMap.const X PUnit.unit) fun _ => rfl)
    (fun _ => rfl) hC (isWeakEquivalence_collapse Q z.1.1 c hc₀ hc₁) z hz
    (q := pathMap (ContinuousMap.const X PUnit.unit) (fun _ => rfl) z) rfl hz).1
    (isWeakEquivalence_evLabel_path hC h _ hz)

/-- **Contractible labels.** If evaluation at the origin of framed tangles is a weak equivalence,
so is evaluation at every labelled point of tangles with labels in the paths over a contractible
space. -/
theorem isWeakEquivalence_evLabel_of_contractible [ContractibleSpace X]
    (hC : ∀ d, SSet.KanComplex (C.obj d)) (h : IsWeakEquivalence (evOrigin e n C x))
    (z : PathSpace π) (hz : pathStart π z = basePoint 0 e n) :
    IsWeakEquivalence (evLabel (pathStart π) z hz C x) := by
  obtain ⟨x₀, ⟨h₀⟩⟩ := id_nullhomotopic X
  let p := PathConnectedSpace.somePath x₀ z.1.1
  let c : C(I × X, X) := (h₀.trans (⟨⟨fun w => p w.1, p.continuous.comp continuous_fst⟩,
    fun _ => p.source, fun _ => p.target⟩ : (ContinuousMap.const X x₀).Homotopy
      (ContinuousMap.const X z.1.1))).symm.toContinuousMap
  have hc₀ : ∀ y, c (0, y) = z.1.1 := ContinuousMap.Homotopy.apply_zero _
  have hc₁ : ∀ y, c (1, y) = y := ContinuousMap.Homotopy.apply_one _
  let H : C(I × X, RealGrassmannian (0 + e) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (e + n)))) :=
    π.comp c
  have hH₀ : ∀ y, H (0, y) = ContinuousMap.const X (π z.1.1) y := fun y => congrArg π (hc₀ y)
  have hH₁ : ∀ y, H (1, y) = π y := fun y => congrArg π (hc₁ y)
  let track : C(I × (I × X), I × X) :=
    ⟨fun w => (σ w.1 * w.2.1, w.2.2), ((continuous_symm.comp continuous_fst).mul
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd)⟩
  have ht : ∀ w, track (0, w) = w := fun w => Prod.ext (by simp [track]) rfl
  let z₁ : PathSpace H := pathMap (endIncl₁ X) hH₁ z
  let z₀ := followHomotopy track ht (0, z₁)
  have hz₀ : z₀.1.1 = ((0 : I), z.1.1) := by
    change track (σ 0, ((1 : I), z.1.1)) = _
    exact Prod.ext (by simp [track]) rfl
  have hstart : ∀ u, pathStart H (followHomotopy track ht (u, z₁)) = basePoint 0 e n := fun u =>
    (pathStart_followHomotopy track ht u z₁).trans hz
  let flat : PathSpace (ContinuousMap.const X (π z.1.1)) :=
    ⟨(z.1.1, z₀.1.2), z₀.2.trans ((congrArg H hz₀).trans (congrArg π (hc₀ _)))⟩
  have s₀ : IsWeakEquivalence (evLabel (pathStart H) z₀ (hstart 0) C x) :=
    (isWeakEquivalence_evLabel_map_iff (pathMap (endIncl₀ X) hH₀) (fun _ => rfl) hC
      (isWeakEquivalence_cylinder_zero H hH₀) flat (hstart 0)
      (Subtype.ext (Prod.ext hz₀.symm rfl)) (hstart 0)).2
      (isWeakEquivalence_evLabel_flat hC h flat (hstart 0) c hc₀ hc₁)
  have s₁ := isWeakEquivalence_evLabel_of_path (a := pathStart H) hC
    ((followHomotopy track ht).comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I z₁)))
    hstart rfl (followHomotopy_one track ht z₁) (hstart 0) (hz : pathStart H z₁ = _) s₀
  exact (isWeakEquivalence_evLabel_map_iff (pathMap (endIncl₁ X) hH₁) (fun _ => rfl) hC
    (isWeakEquivalence_cylinder_one H hH₁) z hz rfl hz).1 s₁

end Contractible

end TangleGeneral.Labels
