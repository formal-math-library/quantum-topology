import Canon.TangleGeneral.Labels.Proofs.Labelled
import Canon.TangleGeneral.Local.Proofs.Pointed

/-!
# Tangles with labels in a part of the label space

The tangles with all labels in a set form a subdiagram of the labelled tangles.  An embedding of
labels identifies the tangles labelled in its source with those with all labels in its image.
The union of the subdiagrams of two sets is a pushout along that of the intersection, so pointed
maps out of it are the pairs of pointed maps that agree there; when the union includes locally in
the subdiagram of a third set, those out of the latter are these pairs up to weak equivalence.

## Main definitions

* `TangleGeneral.Labels.labelSub a S`: the tangles with all labels in `S`.
* `TangleGeneral.Labels.mapLabelSub a f`: the map given by labels with values in `S`.

## Main results

* `TangleGeneral.Local.isWeakEquivalence_pullback_lift_pointedPrecomp`: pointed maps on a local
  union of two subdiagrams.
* `TangleGeneral.Labels.isIso_mapLabelSub`: embeddings of labels.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra HigherCat

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Local

variable {k : ℕ} {F : Diagram k}

/-- **Pointed maps on a local union.** If the union of two subdiagrams containing the base
includes locally in a third, the pointed maps out of the third are, up to weak equivalence, the
pairs of pointed maps out of the two that agree on their intersection. -/
theorem isWeakEquivalence_pullback_lift_pointedPrecomp {r a b w : Sub F} (hra : r ≤ a)
    (hrb : r ≤ b) (haw : a ≤ w) (hbw : b ≤ w)
    (hab : ∀ {d : (Fin k → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (F.obj d).obj l),
      a.Mem z → b.Mem z → r.Mem z)
    (hunion : Sub.union a b ≤ w) (hloc : IsLocal (Sub.homOfLE hunion))
    {A₀ : Diagram k} (jr : A₀ ⟶ r.toDiagram) {ja : A₀ ⟶ a.toDiagram} {jb : A₀ ⟶ b.toDiagram}
    {jw : A₀ ⟶ w.toDiagram} (ha : jr ≫ Sub.homOfLE hra = ja) (hb : jr ≫ Sub.homOfLE hrb = jb)
    (hwa : ja ≫ Sub.homOfLE haw = jw) (hwb : jb ≫ Sub.homOfLE hbw = jw)
    {C : Diagram k} (hK : ∀ d, SSet.KanComplex (C.obj d)) (hS : IsNUpleSegal C)
    (x : NUpleSimplicialSpace.Obj C) :
    HigherCat.IsWeakEquivalence (pullback.lift (f := pointedPrecomp (Sub.homOfLE hra) ha C x)
      (g := pointedPrecomp (Sub.homOfLE hrb) hb C x)
      (pointedPrecomp (Sub.homOfLE haw) hwa C x) (pointedPrecomp (Sub.homOfLE hbw) hwb C x)
      (by rw [pointedPrecomp_comp, pointedPrecomp_comp]; rfl)) := by
  let ju : A₀ ⟶ (Sub.union a b).toDiagram := ja ≫ Sub.homOfLE (Sub.le_union_left a b)
  have hju : jb ≫ Sub.homOfLE (Sub.le_union_right a b) = ju := by
    simp only [ju, ← ha, ← hb, Category.assoc, Sub.homOfLE_comp]
  have hjw : ju ≫ Sub.homOfLE hunion = jw := by
    simp only [ju, Category.assoc, Sub.homOfLE_comp, hwa]
  have sq := isPullback_pointedPrecomp_of_isPushout (Sub.isPushout_union hra hrb hab) ha hb rfl
    hju C x
  rw [show pullback.lift (f := pointedPrecomp (Sub.homOfLE hra) ha C x)
      (g := pointedPrecomp (Sub.homOfLE hrb) hb C x)
      (pointedPrecomp (Sub.homOfLE haw) hwa C x) (pointedPrecomp (Sub.homOfLE hbw) hwb C x) _ =
      pointedPrecomp (Sub.homOfLE hunion) hjw C x ≫ sq.isoPullback.hom from
    pullback.hom_ext
      (by rw [pullback.lift_fst, Category.assoc, sq.isoPullback_hom_fst, pointedPrecomp_comp]; rfl)
      (by rw [pullback.lift_snd, Category.assoc, sq.isoPullback_hom_snd, pointedPrecomp_comp]; rfl)]
  exact (hloc.isWeakEquivalence_pointedPrecomp hjw hK hS x).comp
    (isWeakEquivalence_of_isIso _)

end TangleGeneral.Local

namespace TangleGeneral.Labels

open HigherBord HigherTangle TangleGeneral.Local

variable {r e n : ℕ} {P : Type} [TopologicalSpace P]
  (a : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)))))

/-- The subdiagram of the labelled tangles with all labels in a set. -/
def labelSub (S : Set P) : Sub (Labelled a) :=
  Sub.ofMem (fun {K l} z ↦ ∀ q, LabelledSimplex.label (a := a)
      (k := fun i ↦ (K.unop i).len) (l := l.unop.len) z q ∈ S)
    (fun _ _ h _ ↦ h _) fun _ _ _ h _ ↦ h _

/-- A larger set of labels gives a larger subdiagram. -/
theorem labelSub_mono {S T : Set P} (h : S ⊆ T) : labelSub a S ≤ labelSub a T :=
  fun _ _ _ hσ q ↦ h (hσ q)

/-- Labels moved into `S` all lie in `S`. -/
theorem mem_labelSub_map {P' : Type} [TopologicalSpace P']
    {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (f : C(P', P)) (hf : ∀ z, a (f z) = a' z) {S : Set P} (hS : ∀ z, f z ∈ S)
    {K : (Fin (e + n) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (σ : ((Labelled a').obj K).obj l) :
    (labelSub a S).Mem (((Labelled.map f hf).app K).app l σ) :=
  fun q ↦ hS (LabelledSimplex.label (a := a') σ q)

/-- A map of labels over the Grassmannian with values in `S`, as a map into the tangles with
labels in `S`. -/
def mapLabelSub {P' : Type} [TopologicalSpace P']
    {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (f : C(P', P)) (hf : ∀ z, a (f z) = a' z) {S : Set P} (hS : ∀ z, f z ∈ S) :
    Labelled a' ⟶ (labelSub a S).toDiagram :=
  Sub.lift (Labelled.map f hf) _ fun σ ↦ mem_labelSub_map a f hf hS σ

/-- An embedding of labels identifies the tangles labelled in its source with those having all
labels in its image. -/
theorem isIso_mapLabelSub {P' : Type} [TopologicalSpace P']
    {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (f : C(P', P)) (hf : ∀ z, a (f z) = a' z) {S : Set P} (hS : ∀ z, f z ∈ S)
    (hemb : Topology.IsEmbedding f) (hrange : S ⊆ Set.range f) :
    IsIso (mapLabelSub a f hf hS) := by
  refine Sub.isIso_lift _ _ (fun σ ↦ mem_labelSub_map a f hf hS σ) (fun {K l} σ τ h ↦ ?_)
    fun {K l} σ hσ ↦ ?_
  · refine LabelledSimplex.ext_label (congrArg LabelledSimplex.toPBordSimplex h :)
      fun q hq hq' ↦ hemb.injective ?_
    have key : ∀ {ρ ρ' : LabelledSimplex a (fun i ↦ (K.unop i).len) l.unop.len} (_ : ρ = ρ')
        (h₁ : q.1 ∈ fibre ρ.M q.2) (h₂ : q.1 ∈ fibre ρ'.M q.2),
        ρ.label ⟨q, h₁⟩ = ρ'.label ⟨q, h₂⟩ := by
      rintro _ _ rfl _ _
      rfl
    exact (key h hq hq' :)
  · have hinv : ∀ q, f (hemb.toHomeomorph.symm ⟨σ.label q, hrange (hσ q)⟩) = σ.label q :=
      fun q ↦ congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply _)
    refine ⟨⟨σ.toPBordSimplex, σ.isSubmanifold,
      ⟨fun q ↦ hemb.toHomeomorph.symm ⟨σ.label q, hrange (hσ q)⟩,
        hemb.toHomeomorph.symm.continuous.comp (σ.label.continuous.subtype_mk _)⟩, fun q ↦ ?_⟩,
      LabelledSimplex.ext_label rfl fun q h h' ↦ hinv ⟨q, h'⟩⟩
    exact (congrArg RealGrassmannian.toSubmodule
      ((hf _).symm.trans (congrArg a (hinv q)))).trans (σ.toSubmodule_label q)

/-- Moving labels before moving them into `S` is moving them by the composite. -/
theorem map_comp_mapLabelSub {P' P'' : Type} [TopologicalSpace P'] [TopologicalSpace P'']
    {a' : C(P', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    {a'' : C(P'', RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))}
    (g : C(P'', P')) (hg : ∀ z, a' (g z) = a'' z) (f : C(P', P)) (hf : ∀ z, a (f z) = a' z)
    {S : Set P} (hS : ∀ z, f z ∈ S) :
    Labelled.map g hg ≫ mapLabelSub a f hf hS =
      mapLabelSub a (f.comp g) (fun z ↦ (hf _).trans (hg z)) fun z ↦ hS (g z) :=
  (cancel_mono (labelSub a S).ι).1
    ((Category.assoc _ _ _).trans (Labelled.map_comp_map g hg f hf))

end TangleGeneral.Labels
