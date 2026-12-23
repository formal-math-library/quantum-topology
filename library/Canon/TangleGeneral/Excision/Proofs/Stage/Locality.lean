import Canon.TangleGeneral.Excision.Proofs.Stage.Chains
import Canon.TangleGeneral.Excision.Proofs.Stage.Images
import Canon.TangleGeneral.Excision.Proofs.Stage.Insertion
import Canon.TangleGeneral.Excision.Proofs.Stage.Marks
import Canon.TangleGeneral.Local.Proofs.UnitIntervals

/-!
# Stage locality

Let an insertion system make every simplex marked by `V` the deletion of one satisfying `G`, and
let `Y` be a subdiagram whose simplices satisfy `G` with the largest mark.  When the images of
the marked simplices in `Y` are cut out locally and the marks valid on each simplex have a
contractible nerve, `Y` includes locally in the simplices marked near each parameter.

The file adapts `CobordismLow.Structured.Proofs.Stage.Stage` from diagrams with a monoidal direction
to diagrams in `N` directions alone, with `IsStageMonotone` for its `IsSpanMonotone`.

## Main definitions

* `TangleGeneral.Local.IsStageMonotone Y i`: membership in `Y` passes to smaller faces, measured by
  the span in the direction `i`.

## Main results

* `TangleGeneral.Local.isLocal_imageSub`: the Segal criterion for the images in `Y`.
* `TangleGeneral.Local.isLocal_le_locallyMarked`: locality of the stage.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace TangleGeneral.Local

variable {N : ℕ} {X : Diagram N} {P : Type}

/-- Membership in a subdiagram of the images of a simplex passes to maps with a smaller span in
the direction `i` and fewer vertices in the other directions. -/
def IsStageMonotone (Y : Sub X) (i : Fin N) : Prop :=
  ∀ {c d d' : Index N} {L : SimplexCategoryᵒᵖ} (σ : (X.obj c).obj L)
    (f : c ⟶ d) (g : c ⟶ d'),
    (g.unop i).toOrderHom 0 ≤ (f.unop i).toOrderHom 0 →
      (f.unop i).toOrderHom (Fin.last _) ≤ (g.unop i).toOrderHom (Fin.last _) →
        (∀ j, j ≠ i → Set.range (f.unop j).toOrderHom ⊆ Set.range (g.unop j).toOrderHom) →
          Y.Mem ((X.map g).app L σ) → Y.Mem ((X.map f).app L σ)

variable [PartialOrder P] {G : Marking X P} {L : SimplexCategoryᵒᵖ}

omit [PartialOrder P] in
/-- When a marked simplex maps into `Y` along every map whose span in the direction `i` is a unit
interval, its images in `Y` are cut out locally. -/
theorem isLocal_imageSub {Y : Sub X} {i : Fin N} (hY : IsStageMonotone Y i)
    (hunit : ∀ {c d : Index N} {σ : (X.obj c).obj L} {S : P}, G.Holds σ S →
      ∀ f : c ⟶ d, ((f.unop i).toOrderHom (Fin.last _) : ℕ) ≤ (f.unop i).toOrderHom 0 + 1 →
        Y.Mem ((X.map f).app L σ))
    (x : Marked G L) : IsLocal (imageSub (subMarking Y) x).ι := by
  let e := gridToRepresentable x.idx.unop
  have : IsIso e := isIso_gridToRepresentable x.idx.unop
  let U := Sub.preimage e (imageSub (subMarking Y) x)
  have hU : IsLocal U.ι := by
    refine isLocal_of_unitIntervals (i := i) (fun f g hi hj hg ↦ ?_) fun f hf ↦ ?_
    · refine hY x.fam _ _ ?_ ?_ (fun j hji ↦ ?_) hg
      · exact (Finset.mem_Icc.1 (hi (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))).1
      · exact (Finset.mem_Icc.1 (hi (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).2
      · rintro _ ⟨a, rfl⟩
        obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (hj j hji (Finset.mem_image_of_mem _
          (Finset.mem_univ a)))
        exact ⟨b, hb⟩
    · exact hunit x.source _ hf
  let φ := Sub.lift (U.ι ≫ e) (imageSub (subMarking Y) x) fun z ↦ z.2
  have : IsIso φ := by
    have hb : ∀ K l, Function.Bijective ((e.app K).app l) := fun K l ↦
      (isIso_iff_bijective _).1 inferInstance
    refine Sub.isIso_lift _ _ _ (fun {K l} ↦ (hb K l).1.comp Subtype.val_injective)
      fun {K l} z hz ↦ ?_
    obtain ⟨y, rfl⟩ := (hb K l).2 z
    exact ⟨⟨y, hz⟩, rfl⟩
  exact (isLocal_of_isIso φ).of_comp_left (hU.comp (isLocal_of_isIso e) :)

variable {V : StableMarking X P} (I : InsertionSystem G V) (pl : ∀ d : Index N, Pullbacks (X.obj d))
  (hnat : ∀ {d d' : Index N} (f : d ⟶ d') {a b : ℕ}
    (u : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex b)) (σ : (X.obj d) _⦋b⦌),
    (X.map f).app (op ⦋a⦌) ((pl d).pull u σ) = (pl d').pull u ((X.map f).app (op ⦋b⦌) σ))
  (Y : Sub X) (top : P) (htop : ∀ S : P, S ≤ top)
  (hYG : ∀ {d : Index N} {L : SimplexCategoryᵒᵖ} {y : (X.obj d).obj L},
    Y.Mem y → G.Holds y top)
  (hseg : ∀ (L : SimplexCategoryᵒᵖ) (x : Marked G L), IsLocal (imageSub (subMarking Y) x).ι)

include hseg in
/-- The marked arrows with image in `Y` include locally in all of them. -/
theorem isLocal_barIncl_sub :
    IsLocal (diagonal.map (barIncl (G := G) (R := subMarking Y) (R' := allMarking)
      fun _ ↦ trivial)) :=
  isLocal_of_degrees _ fun L ↦ isLocal_barDegree_incl (R := allMarking) (R' := subMarking Y)
    (fun _ ↦ trivial) (fun _ _ ↦ trivial) (fun h ↦ h) L (hseg L)

include htop hYG in
/-- The marked arrows with image in `Y` and the largest mark include locally in those with image
in `Y`. -/
theorem isLocal_barIncl_top :
    IsLocal (diagonal.map (barIncl (G := G) (R := topMarking Y top) (R' := subMarking Y)
      fun h ↦ h.1)) := by
  refine (isLocal_barToImage (G := G) (R := subMarking Y) (Y := Y) (fun h ↦ h) top htop hYG
    fun h ↦ h).of_comp_right ?_
  rw [← Functor.map_comp]
  exact isLocal_barToImage (G := G) (R := topMarking Y top) (Y := Y) (fun h ↦ h.1) top htop hYG
    fun h ↦ ⟨h, rfl⟩

include I htop hYG hseg in
/-- The simplices of `Y` with the largest mark include locally in the marked points. -/
theorem isLocal_imageToPoints :
    IsLocal (diagonal.map (imageToPoints (V := V) (Y := Y) top fun h ↦ I.holds (hYG h))) := by
  refine (isLocal_barToImage (G := G) (R := topMarking Y top) (Y := Y) (fun h ↦ h.1) top htop
    hYG fun h ↦ ⟨h, rfl⟩).of_comp_left ?_
  rw [← Functor.map_comp, ← barIncl_barToPoints (R := topMarking Y top) (R' := allMarking)
    top (fun h ↦ h.1) (fun h ↦ I.holds (hYG h)) (fun h ↦ h.2) (fun _ ↦ trivial) I.holds]
  have e : barIncl (G := G) (R := topMarking Y top) (R' := allMarking) (fun _ ↦ trivial) =
      barIncl (R := topMarking Y top) (R' := subMarking Y) (fun h ↦ h.1) ≫
        barIncl (fun _ ↦ trivial) := rfl
  rw [e, Functor.map_comp, Functor.map_comp]
  exact ((isLocal_barIncl_top Y top htop hYG).comp (isLocal_barIncl_sub Y hseg)).comp
    (isLocal_diagonal_map_of_levelwise _ fun L d ↦
      (HigherCat.Bridge.isWeakEquivalence_iff _).2 (I.isWeakEquivalence_toPoint L d))

variable (hpull : ∀ {d : Index N} {m n : ℕ}
  (u : C(Canon.TopologicalSimplex m, Canon.TopologicalSimplex n)) {σ : (X.obj d) _⦋n⦌} {S : P},
  V.Holds σ S → V.Holds ((pl _).pull u σ) S)

include I hYG hpull in
/-- The simplices of `Y` are marked near each parameter, by the largest mark. -/
theorem le_locallyMarked_of_top : Y ≤ locallyMarked V pl hnat :=
  fun _ _ _ h ↦ le_locallyMarked V pl hnat hpull (I.holds (hYG h))

include htop hseg in
/-- Stage locality: `Y` includes locally in the simplices marked near each parameter. -/
theorem isLocal_le_locallyMarked
    (hcontr : ∀ {d : Index N} {n : ℕ} (σ : (X.obj d) _⦋n⦌) (S : P), V.Holds σ S →
      Canon.IsContractibleSSet (nerve {S : P // V.Holds σ S})) :
    IsLocal (Sub.homOfLE (le_locallyMarked_of_top I pl hnat Y top hYG hpull)) := by
  have e : Sub.homOfLE (le_locallyMarked_of_top I pl hnat Y top hYG hpull) =
      (degreesIso Y.toDiagram).inv ≫
        diagonal.map (imageToPoints (V := V) top fun h ↦ I.holds (hYG h)) ≫
          pointsToMarks V ≫ markToLocally V pl hnat hpull := rfl
  rw [e]
  exact (isLocal_of_isIso _).comp ((isLocal_imageToPoints I Y top htop hYG hseg).comp
    ((isLocal_of_isIso (pointsToMarks V)).comp (isLocal_of_levelwise fun d ↦
      isWeakEquivalence_markToLocally V pl hnat hpull hcontr d)))

end TangleGeneral.Local
