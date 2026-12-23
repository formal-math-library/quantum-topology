import Canon.TangleGeneral.Values.Proofs.Bridge.Labels
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# Maps out of sets of faces and out of shapes

A set of faces with one label cuts out a subdiagram of the diagram corepresented by the index
`(⟨1⟩, K)`, and at one label this subdiagram contains the shape of the set.  Restriction thus
sends maps out of the subdiagram to maps out of the shape into the value of the target at one
label.

When the target is contractible without labels this restriction is a weak equivalence: the
subdiagram is the extension of the shape from one label, glued along its faces without labels to
the unlabelled faces of the set, and maps out of the latter form contractible spaces.

## Main definitions

* `TangleGeneral.Values.shapeAtOne s`: the inclusion of a shape at one label.
* `TangleGeneral.Values.shapeRestrict s Z`: restriction of maps to shapes.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_shapeRestrict`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Values

variable {N : ℕ} {K : Fin N → SimplexCategory}

/-- A shape lies in the subdiagram of its faces at one label. -/
def shapeAtOne (s : Faces K) :
    (shape s).toDiagram ⟶ atLabels 1 N ⋙ (CobordismLow.Local.part s).toDiagram where
  app J :=
    { app := fun _ ↦ ↾fun x ↦ ⟨CobordismLow.Local.vertexIndex 1 (k' := J.unop) x.1.unop, x.2⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality J J' a := by
    ext l x
    refine Subtype.ext ?_
    exact (CobordismLow.Local.vertexIndex_comp 1 _ _).symm

/-- Restriction of maps out of a set of faces to maps out of its shape, at one label. -/
def shapeRestrict (s : Faces K) (Z : CobordismLow.Local.Diagram N) :
    Canon.mapSpace (CobordismLow.Local.part s).toDiagram Z ⟶
      Canon.mapSpace (shape s).toDiagram (atLabels 1 N ⋙ Z) :=
  CobordismLow.Powers.reindexMap (atLabels 1 N) _ Z ≫
    Canon.mapSpace.precomp (shapeAtOne s) (atLabels 1 N ⋙ Z)

/-- Restriction to shapes is natural in the set of faces. -/
theorem precomp_shapeRestrict {s t : Faces K} (h : s ≤ t) (Z : CobordismLow.Local.Diagram N) :
    Canon.mapSpace.precomp
        (CobordismLow.Local.Sub.homOfLE (CobordismLow.Local.part_mono h)) Z ≫ shapeRestrict s Z =
      shapeRestrict t Z ≫ Canon.mapSpace.precomp (shapeMap h) (atLabels 1 N ⋙ Z) :=
  rfl

/-- A map of indices without labels is unchanged by forgetting the labels. -/
theorem comp_toNone_fromNone {r : ℕ} {d : CobordismLow.Local.Index N}
    (f : CobordismLow.Local.Index.mk r K ⟶ d) (h : CobordismLow.Local.labels f = ∅) :
    f ≫ (toNone N).app d ≫ (fromNone N).app d = f := by
  refine Prod.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j ↦ ?_)))
    ((congrArg (f.2 ≫ ·) (Category.id_comp _)).trans (Category.comp_id _))
  change Fin (r + 1) at j
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ j
  · exact f.1.hom.map_point.symm
  · by_contra hne
    exact Finset.notMem_empty i (h ▸ CobordismLow.Local.mem_labels.2 fun h' ↦ hne h'.symm)

open CobordismLow.Local in
/-- Into a target which is contractible without labels, maps out of a set of faces are maps out of
its shape into the value of the target at one label. -/
theorem isWeakEquivalence_shapeRestrict {Z : CobordismLow.Local.Diagram N}
    (hZ : Canon.IsInjectivelyFibrant Z)
    (h₀ : ∀ J, Canon.IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit (Z.obj ((atLabels 0 N).obj J))))
    (s : Faces K) : Canon.IsWeakEquivalence (shapeRestrict s Z) := by
  let P := (extendLabels 1 N).obj (shape s).toDiagram
  let φ : P ⟶ CobordismLow.Local.corep (Index.mk 1 K) :=
    { app := fun d ↦
        { app := fun l ↦ ↾fun z ↦ ((z.1, z.2.1) : Index.mk 1 K ⟶ d)
          naturality := fun _ _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ rfl }
  let V := part (s ⊓ noLabels 1 K)
  have hVW : V ≤ part s := part_mono inf_le_left
  have hφ : ∀ {d : Index N} {l : SimplexCategoryᵒᵖ} (z : (P.obj d).obj l),
      (part s).Mem ((φ.app d).app l z) := fun {d l} z ↦
    s.lower (Prod.le_def.2 ⟨fun _ ↦ subset_rfl, fun β _ ↦ mem_labels.2 (Fin.succ_ne_zero β)⟩ :
      face (d := d) (z.1, z.2.1) ≤ labelledFace z.2.1) z.2.2
  have sq := Sub.isPushout_attach φ hVW hφ (fun {d l} z hz ↦ ?_) fun {d l} y y' _ _ e ↦
    Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  swap
  · rcases (labels z).eq_empty_or_nonempty with h | ⟨γ, hγ⟩
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨(z.1, ⟨z.2, s.lower (Prod.le_def.2 ⟨fun _ ↦ subset_rfl,
        fun β _ ↦ Subsingleton.elim γ β ▸ hγ⟩ : labelledFace z.2 ≤ face z) hz⟩), rfl⟩
  have hV : ∀ d, V.toDiagram.map ((toNone N).app d ≫ (fromNone N).app d) = 𝟙 _ := fun d ↦ by
    ext l z
    exact Subtype.ext (comp_toNone_fromNone (d := d) z.1 z.2.2)
  have hP : ∀ d, (Sub.preimage φ V).toDiagram.map ((toNone N).app d ≫ (fromNone N).app d) = 𝟙 _ :=
    fun d ↦ by
      ext l z
      have e := comp_toNone_fromNone (d := d) ((z.1.1, z.1.2.1) : Index.mk 1 K ⟶ d) z.2.2
      exact Subtype.ext (Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :)))
  have := Canon.mapSpace.fibration_precomp (Sub.preimage φ V).ι hZ
  have := Canon.mapSpace.kanComplex (X := V.toDiagram) hZ
  have := Canon.mapSpace.kanComplex (X := (Sub.preimage φ V).toDiagram) hZ
  have hd : Canon.IsWeakEquivalence (Canon.mapSpace.precomp (Sub.lift φ (part s) hφ) Z) :=
    Canon.IsWeakEquivalence.of_isPullback (isWeakEquivalence_precomp_of_noLabels hZ h₀ hP hV _)
      (Canon.mapSpace.isPullback_precomp sq Z).flip
  have e : shapeRestrict s Z = Canon.mapSpace.precomp (Sub.lift φ (part s) hφ) Z ≫
      CobordismLow.Powers.reindexMap (atLabels 1 N) P Z ≫
      Canon.mapSpace.precomp ((extendLabelsAdjunction 1 N).unit.app (shape s).toDiagram)
        (atLabels 1 N ⋙ Z) := rfl
  rw [e]
  exact hd.comp (isWeakEquivalence_extendLabels 1 (shape s).toDiagram Z)

end TangleGeneral.Values
