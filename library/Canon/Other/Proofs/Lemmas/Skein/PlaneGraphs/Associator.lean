import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Juxtaposed

/-!
# Associator and unitors of juxtaposition

Juxtaposition is functorial. The vertical ribbons over three juxtaposed objects slide from the
left nesting of the squeezes to the right one, and those over an object next to no points slide
from a half to the whole line. These isomorphisms are natural.

## Main definitions

* `Canon.RibbonIsotopyCategory.associatorIso`, `Canon.RibbonIsotopyCategory.leftUnitorIso`,
  `Canon.RibbonIsotopyCategory.rightUnitorIso`.

## Main results

* `Canon.RibbonIsotopyCategory.juxtaposeHom_comp`: juxtaposition is functorial.
* `Canon.RibbonIsotopyCategory.associatorIso_naturality` and those of the unitors.
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff
open Canon.Skein Canon.Skein.PlaneGraphs

namespace Canon

universe u v

namespace Skein.RibbonPicture

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*}

/-- A union with one member. -/
lemma iUnion_eq_single (P : ι → RibbonPicture κ Coupon I M) (i₀ : ι) (h : ∀ i, i = i₀) :
    iUnion P = P i₀ := by
  refine Prod.ext ?_ ?_ <;> ext d <;>
  · simp only [iUnion, ribbons, coupons, mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => h i ▸ hi, fun hd => ⟨i₀, hd⟩⟩

/-- A union without members. -/
lemma iUnion_eq_empty_of_isEmpty [IsEmpty ι] (P : ι → RibbonPicture κ Coupon I M) :
    iUnion P = (∅, ∅) :=
  Prod.ext (iUnion_of_empty _) (iUnion_of_empty _)

/-- The image under the identity. -/
lemma map_id_self (P : RibbonPicture κ Coupon I M) :
    (P.map id : RibbonPicture κ Coupon I M) = P := by
  refine Prod.ext ?_ ?_ <;> simp [map, ribbons, coupons, tangentMap_id, RibbonPoint.framed,
    RibbonPoint.direction, RibbonPoint.colour]

end Skein.RibbonPicture

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Skein.PlaneGraphs.LineConfiguration

variable {m n : ℕ} {c : LineConfiguration n} {c' : LineConfiguration m}
  {X : Fin n → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
  {Z : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}

/-- The plane map of the identity of the line is the identity. -/
lemma prodMap_productMap_id :
    Prod.map (productMap id id) id =
      (id : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) :=
  funext fun z => Prod.ext (PiLp.ext fun l => by fin_cases l <;> rfl) rfl

/-- An object is placed on the whole line by itself. -/
lemma isArranged_whole (X : Fin 1 → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    whole.IsArranged X (X 0) := fun J => by
  rw [RibbonPicture.iUnion_eq_single _ 0 Fin.fin_one_eq_zero]
  simp [map, whole, prodMap_productMap_id, RibbonPicture.map_id_self]

/-- An object right of no points is squeezed onto the right half. -/
lemma isArranged_half_true (X : Fin 1 → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    (half true).IsArranged X ((SkeinObject.noPoints V).juxtapose (X 0)) := fun J => by
  rw [RibbonPicture.iUnion_eq_single _ 0 Fin.fin_one_eq_zero, SkeinObject.column_juxtapose_squeeze,
    SkeinObject.column_noPoints]
  exact Prod.ext (by simp [RibbonPicture.union, RibbonPicture.map, RibbonPicture.ribbons, map,
    half, squeezePlane_eq_productMap]) (by simp [RibbonPicture.union, RibbonPicture.map,
      RibbonPicture.coupons, map, half, squeezePlane_eq_productMap])

/-- An object left of no points is squeezed onto the left half. -/
lemma isArranged_half_false (X : Fin 1 → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    (half false).IsArranged X ((X 0).juxtapose (SkeinObject.noPoints V)) := fun J => by
  rw [RibbonPicture.iUnion_eq_single _ 0 Fin.fin_one_eq_zero, SkeinObject.column_juxtapose_squeeze,
    SkeinObject.column_noPoints]
  exact Prod.ext (by simp [RibbonPicture.union, RibbonPicture.map, RibbonPicture.ribbons, map,
    half, squeezePlane_eq_productMap]) (by simp [RibbonPicture.union, RibbonPicture.map,
      RibbonPicture.coupons, map, half, squeezePlane_eq_productMap])

/-- Objects that are themselves placed are placed by the composed configuration. -/
lemma IsArranged.refine {X' : Fin m → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    (h : c.IsArranged X Z) (p : Fin m → Fin n) (f : Fin m → ℝ → ℝ)
    (hc : ∀ i, c'.line i = c.line (p i) ∘ f i) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hX : ∀ j J, (X j).column (CouponColour V) J = RibbonPicture.iUnion fun i : {i // p i = j} =>
      ((X' i).column (CouponColour V) J).map (Prod.map (productMap (f i) id) id)) :
    c'.IsArranged X' Z := fun J => by
  rw [h J]
  simp only [hX, RibbonPicture.map_iUnion, map, hc]
  simp only [map_map_productMap _ (c.contDiff_line _) (hf _)]
  refine Prod.ext (Set.ext fun x => ?_) (Set.ext fun x => ?_) <;>
  · simp only [RibbonPicture.iUnion, RibbonPicture.ribbons, RibbonPicture.coupons, mem_iUnion,
      Subtype.exists]
    constructor
    · rintro ⟨_, i, rfl, hx⟩
      exact ⟨i, hx⟩
    · rintro ⟨i, hx⟩
      exact ⟨_, i, rfl, hx⟩

/-- Slid lines depend only on the configurations and the objects. -/
lemma slide_lines_congr {d c₁ d₁ : LineConfiguration n}
    {X₁ : Fin n → SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
    {W : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))} (hc : c = c₁) (hd : d = d₁)
    (hX : X = X₁) (hZ : c.IsArranged X Z) (hW : d.IsArranged X W) (hZ₁ : c₁.IsArranged X₁ Z)
    (hW₁ : d₁.IsArranged X₁ W) :
    slide c d hZ hW (fun j => .lines (X j)) = slide c₁ d₁ hZ₁ hW₁ fun j => .lines (X₁ j) := by
  subst hc hd hX
  rfl

end Skein.PlaneGraphs.LineConfiguration

open Skein.PlaneGraphs.LineConfiguration

namespace RibbonIsotopyCategory

variable {X Y Z X' Y' Z' A B C : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))}

/-- Vertical lines side by side are vertical lines. -/
theorem juxtaposeHom_id (X X' : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    juxtaposeHom (𝟙 (obj X)) (𝟙 (obj X')) = 𝟙 (obj (X.juxtapose X')) := by
  rw [← mk_lines X, ← mk_lines X']
  exact (juxtaposeHom_slide_halves fun j : Fin 2 => SkeinDiagram.lines (![X, X'] j)).trans
    (slide_eq_id _ fun j => SkeinDiagram.isVerticalLines_lines _)

/-- Juxtaposition is functorial. -/
theorem juxtaposeHom_comp (f : obj X ⟶ obj Y) (g : obj X' ⟶ obj Y') (f' : obj Y ⟶ obj A)
    (g' : obj Y' ⟶ obj B) :
    juxtaposeHom f g ≫ juxtaposeHom f' g' = juxtaposeHom (f ≫ f') (g ≫ g') := by
  obtain ⟨T, rfl⟩ := exists_mk_eq f
  obtain ⟨S, rfl⟩ := exists_mk_eq g
  obtain ⟨T', rfl⟩ := exists_mk_eq f'
  obtain ⟨S', rfl⟩ := exists_mk_eq g'
  obtain ⟨U, hU⟩ := T.exists_isStack T'
  obtain ⟨U', hU'⟩ := S.exists_isStack S'
  rw [mk_comp_mk hU, mk_comp_mk hU']
  let t : ∀ j : Fin 2, SkeinDiagram (![X, X'] j) (![Y, Y'] j) :=
    Fin.cases T (Fin.cases S fun i => i.elim0)
  let t' : ∀ j : Fin 2, SkeinDiagram (![Y, Y'] j) (![A, B] j) :=
    Fin.cases T' (Fin.cases S' fun i => i.elim0)
  let w : ∀ j : Fin 2, SkeinDiagram (![X, X'] j) (![A, B] j) :=
    Fin.cases U (Fin.cases U' fun i => i.elim0)
  exact (congrArg₂ CategoryStruct.comp (juxtaposeHom_slide_halves t)
    (juxtaposeHom_slide_halves t')).trans ((slide_comp _ _ _
      (Fin.cases hU (Fin.cases hU' fun i => i.elim0))).trans (juxtaposeHom_slide_halves w).symm)

/-- The vertical ribbons over three juxtaposed objects, slid from the left nesting of the halves
to the right one. -/
def associatorIso (X Y Z : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    obj ((X.juxtapose Y).juxtapose Z) ≅ obj (X.juxtapose (Y.juxtapose Z)) :=
  slideIso halves.appendRight halves.prependLeft (X := ![X, Y, Z]) (isArranged_halves _).appendRight
    (isArranged_halves _).prependLeft

/-- The vertical ribbons over an object right of no points, slid to the whole line. -/
def leftUnitorIso (X : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    obj ((SkeinObject.noPoints V).juxtapose X) ≅ obj X :=
  slideIso (half true) whole (isArranged_half_true ![X]) (isArranged_whole _)

/-- The vertical ribbons over an object left of no points, slid to the whole line. -/
def rightUnitorIso (X : SkeinObject V (𝓡 2) (EuclideanSpace ℝ (Fin 2))) :
    obj (X.juxtapose (SkeinObject.noPoints V)) ≅ obj X :=
  slideIso (half false) whole (isArranged_half_false ![X]) (isArranged_whole _)

/-- The associator is natural. -/
theorem associatorIso_naturality (f : obj X ⟶ obj A) (g : obj Y ⟶ obj B) (h : obj Z ⟶ obj C) :
    juxtaposeHom (juxtaposeHom f g) h ≫ (associatorIso A B C).hom =
      (associatorIso X Y Z).hom ≫ juxtaposeHom f (juxtaposeHom g h) := by
  obtain ⟨T, rfl⟩ := exists_mk_eq f
  obtain ⟨S, rfl⟩ := exists_mk_eq g
  obtain ⟨R, rfl⟩ := exists_mk_eq h
  let t : ∀ j : Fin 3, SkeinDiagram (![X, Y, Z] j) (![A, B, C] j) :=
    Fin.cases T (Fin.cases S (Fin.cases R fun i => i.elim0))
  have h1 : juxtaposeHom (juxtaposeHom (mk T) (mk S)) (mk R) =
      slide halves.appendRight halves.appendRight (isArranged_halves _).appendRight
        (isArranged_halves _).appendRight t :=
    (congrArg (juxtaposeHom · (mk (t (Fin.last 2))))
      (juxtaposeHom_slide_halves fun j : Fin 2 => t j.castSucc)).trans
      (juxtaposeHom_slide_right _ _ t)
  have h2 : juxtaposeHom (mk T) (juxtaposeHom (mk S) (mk R)) =
      slide halves.prependLeft halves.prependLeft (isArranged_halves _).prependLeft
        (isArranged_halves _).prependLeft t :=
    (congrArg (juxtaposeHom (mk (t 0)))
      (juxtaposeHom_slide_halves fun j : Fin 2 => t j.succ)).trans
      (juxtaposeHom_slide_left _ _ t)
  exact (congrArg (· ≫ (associatorIso A B C).hom) h1).trans
    ((slide_natural _ _ _ _ t).trans (congrArg ((associatorIso X Y Z).hom ≫ ·) h2).symm)

/-- Diagrams on the whole line are themselves. -/
lemma slide_whole (T : SkeinDiagram X Y) :
    slide whole whole (isArranged_whole ![X]) (isArranged_whole ![Y])
      (Fin.cases T fun i => i.elim0) = mk T := by
  refine (mk_eq_slide_self _ _ ?_).symm
  rw [RibbonPicture.iUnion_eq_single _ 0 Fin.fin_one_eq_zero]
  simp [map, whole, prodMap_productMap_id, RibbonPicture.map_id_self]
  rfl

/-- The left unitor is natural. -/
theorem leftUnitorIso_naturality (f : obj X ⟶ obj Y) :
    juxtaposeHom (𝟙 (obj (SkeinObject.noPoints V))) f ≫ (leftUnitorIso Y).hom =
      (leftUnitorIso X).hom ≫ f := by
  obtain ⟨T, rfl⟩ := exists_mk_eq f
  let t : ∀ j : Fin 1, SkeinDiagram (![X] j) (![Y] j) := Fin.cases T fun i => i.elim0
  let t' : ∀ j : Fin 2,
      SkeinDiagram (![SkeinObject.noPoints V, X] j) (![SkeinObject.noPoints V, Y] j) :=
    Fin.cases (SkeinDiagram.lines _) (Fin.cases T fun i => i.elim0)
  have h1 : juxtaposeHom (𝟙 (obj (SkeinObject.noPoints V))) (mk T) =
      slide (half true) (half true) (isArranged_half_true ![X]) (isArranged_half_true ![Y]) t := by
    rw [← mk_lines]
    refine (juxtaposeHom_slide_halves t').trans (slide_refine (fun _ => 1) (fun _ => id)
      (fun i => rfl) (fun i => rfl) (fun _ => contDiff_id) ?_ _ _ _ _)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have : IsEmpty {i : Fin 1 // (1 : Fin 2) = 0} := ⟨fun i => absurd i.2 (by decide)⟩
      rw [RibbonPicture.iUnion_eq_empty_of_isEmpty]
      exact (SkeinDiagram.isVerticalLines_lines _).trans (SkeinObject.column_noPoints _)
    · refine Eq.trans ?_ (RibbonPicture.iUnion_eq_single _ ⟨0, rfl⟩
        fun i => Subtype.ext (Fin.fin_one_eq_zero _)).symm
      show T.picture = T.picture.map _
      rw [prodMap_productMap_id, RibbonPicture.map_id_self]
  exact (congrArg (· ≫ (leftUnitorIso Y).hom) h1).trans
    ((slide_natural _ _ _ _ t).trans (congrArg ((leftUnitorIso X).hom ≫ ·) (slide_whole T)))

/-- The right unitor is natural. -/
theorem rightUnitorIso_naturality (f : obj X ⟶ obj Y) :
    juxtaposeHom f (𝟙 (obj (SkeinObject.noPoints V))) ≫ (rightUnitorIso Y).hom =
      (rightUnitorIso X).hom ≫ f := by
  obtain ⟨T, rfl⟩ := exists_mk_eq f
  let t : ∀ j : Fin 1, SkeinDiagram (![X] j) (![Y] j) := Fin.cases T fun i => i.elim0
  let t' : ∀ j : Fin 2,
      SkeinDiagram (![X, SkeinObject.noPoints V] j) (![Y, SkeinObject.noPoints V] j) :=
    Fin.cases T (Fin.cases (SkeinDiagram.lines _) fun i => i.elim0)
  have h1 : juxtaposeHom (mk T) (𝟙 (obj (SkeinObject.noPoints V))) =
      slide (half false) (half false) (isArranged_half_false ![X]) (isArranged_half_false ![Y])
        t := by
    rw [← mk_lines]
    refine (juxtaposeHom_slide_halves t').trans (slide_refine (fun _ => 0) (fun _ => id)
      (fun i => rfl) (fun i => rfl) (fun _ => contDiff_id) ?_ _ _ _ _)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · refine Eq.trans ?_ (RibbonPicture.iUnion_eq_single _ ⟨0, rfl⟩
        fun i => Subtype.ext (Fin.fin_one_eq_zero _)).symm
      show T.picture = T.picture.map _
      rw [prodMap_productMap_id, RibbonPicture.map_id_self]
    · have : IsEmpty {i : Fin 1 // (0 : Fin 2) = 1} := ⟨fun i => absurd i.2 (by decide)⟩
      rw [RibbonPicture.iUnion_eq_empty_of_isEmpty]
      exact (SkeinDiagram.isVerticalLines_lines _).trans (SkeinObject.column_noPoints _)
  exact (congrArg (· ≫ (rightUnitorIso Y).hom) h1).trans
    ((slide_natural _ _ _ _ t).trans (congrArg ((rightUnitorIso X).hom ≫ ·) (slide_whole T)))

end RibbonIsotopyCategory

end Canon

end
