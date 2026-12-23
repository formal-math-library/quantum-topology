/-
Pictures of planar surfaces behind exchanges of their incoming circles.
-/
import Canon.Lemmas.Bordism.CircleBalance
import Canon.Lemmas.BordismPresentation.Model.Hexagon
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.SlotPicture

/-!
# Slots behind an exchange of circles

A 1-cell which exchanges circles is isomorphic to the cylinder of a diffeomorphism.  In front of a
planar surface with slots it gives a planar surface with the exchanged slots, and a 2-cell whiskered
with it is drawn by the same map of the plane.

## Main definitions

* `PlanarBook.Marked s ρ' ρ`: the 1-cell `s` exchanges circles.
* `PlanarBook.Slotted.behind`: the slots of the surface behind the exchange.

## Main results

* `PlanarBook.Draws.whiskerLeft`: the map which draws a whiskered 2-cell.
-/

open Set Filter Function CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat
open BordismPresentation.Model
open Manifold (halfLineMk halfLineCoord halfLineCoord_nonneg collarTwist_of_notMem_range
  shrunkCollar)
open PlanarDomain
open scoped Topology ComplexConjugate CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

variable {X X' X'' Y Y' : CobBicat 1}

/-- A 1-cell which exchanges circles: an isomorphism with the cylinder of a diffeomorphism which
carries a reflection to that of the cylinder. -/
structure Marked (s : X' ⟶ X) (ρ' : X'.as.carrier → X'.as.carrier)
    (ρ : X.as.carrier → X.as.carrier) where
  /-- The diffeomorphism. -/
  tight : Tight X' X
  /-- The reflection. -/
  refl : BordismB.carrier s → BordismB.carrier s
  /-- The isomorphism. -/
  iso : s ≅ companion tight
  /-- The isomorphism carries the reflection to that of the cylinder. -/
  isReflectedCell : IsReflectedCell iso.hom ρ' ρ refl (cylinderReflection X'.as ρ')

/-- The cylinder of a diffeomorphism exchanges circles. -/
def Marked.ofTight (φ : Tight X' X) {ρ' : X'.as.carrier → X'.as.carrier}
    {ρ : X.as.carrier → X.as.carrier} (h : Involutive ρ') (hφ : ∀ x, φ.1 (ρ' x) = ρ (φ.1 x)) :
    Marked (companion φ) ρ' ρ where
  tight := φ
  refl := cylinderReflection X'.as ρ'
  iso := Iso.refl _
  isReflectedCell := isReflectedCell_id (isReflection_companion φ h hφ)

/-- The composite of two exchanges of circles. -/
def Marked.comp {s : X'' ⟶ X'} {t : X' ⟶ X} {ρ'' : X''.as.carrier → X''.as.carrier}
    {ρ' : X'.as.carrier → X'.as.carrier} {ρ : X.as.carrier → X.as.carrier} (j : Marked s ρ'' ρ')
    (k : Marked t ρ' ρ) : Marked (s ≫ t) ρ'' ρ where
  tight := j.tight.trans k.tight
  refl := mapGlue j.refl k.refl
  iso := markComp j.iso k.iso
  isReflectedCell := isReflectedCell_markComp j.isReflectedCell k.isReflectedCell

/-- Two exchanges of circles side by side. -/
def Marked.sum {s : X' ⟶ X} {t : Y' ⟶ Y} {ρ' : X'.as.carrier → X'.as.carrier}
    {ρ : X.as.carrier → X.as.carrier} {υ' : Y'.as.carrier → Y'.as.carrier}
    {υ : Y.as.carrier → Y.as.carrier} (j : Marked s ρ' ρ) (k : Marked t υ' υ) :
    Marked ((tensorAssociator 1).tensorHom s t) (Sum.map ρ' υ') (Sum.map ρ υ) where
  tight := j.tight.sum k.tight
  refl := Sum.map j.refl k.refl
  iso := markSum j.iso k.iso
  isReflectedCell := isReflectedCell_markSum j.isReflectedCell k.isReflectedCell

section Behind

variable {s : X' ⟶ X} {φ : Tight X' X} (p : CollarDiffeo (M := X'.as) (N := X.as) s (companion φ))
  (f : X ⟶ Y)

/-- The isomorphism which absorbs an exchange of circles into the collar of a surface. -/
def absorbMark : CollarDiffeo (M := X'.as) (N := Y.as) (s ≫ f) (BordismB.readIn f φ) :=
  (glueDiffeo p (CollarDiffeo.refl f)).trans (absorbDiffeo φ f)

/-- For the cylinder of a diffeomorphism the isomorphism is the squeeze into the collar. -/
theorem absorbMark_refl (x : BordismB.carrier (companion φ ≫ f)) :
    absorbMark (CollarDiffeo.refl (companion φ)) f x = absorbDiffeo φ f x := by
  refine congrArg (absorbDiffeo φ f) ?_
  rcases glue_cases (companion φ) f x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact glueDiffeo_glueL _ _ w
  · exact glueDiffeo_glueR _ _ w

/-- The isomorphism is the squeeze of the cylinder of the diffeomorphism. -/
theorem mapCyl_absorbMark : (mapCyl (X := X') (Y := Y) (absorbMark p f)).hom =
    (mapCyl p).hom ▷ f ≫ (inUnit φ f).hom := by
  rw [inUnit_eq_mapCyl, mapCyl_whiskerRight]
  exact (mapCyl_trans_hom _ _).symm

/-- The isomorphism fixes the outgoing collar. -/
theorem absorbMark_outCollar (q : EuclideanHalfSpace 1 × Y.as.carrier) :
    absorbMark p f ((s ≫ f).outCollar q) = f.outCollar q := by
  refine (congrArg (absorbDiffeo φ f) (glueDiffeo_glueR p (CollarDiffeo.refl f) _)).trans
    ((absorbDiffeo_glueR φ f _).trans (collarTwist_of_notMem_range ?_ _))
  rintro ⟨⟨t, y⟩, h⟩
  exact Set.disjoint_left.1 f.disjoint_range ⟨_, h⟩ ⟨q, rfl⟩

/-- The isomorphism carries the reflection of the glued surface to that of the surface. -/
theorem absorbMark_mapGlue {p : CollarDiffeo (M := X'.as) (N := X.as) s (companion φ)}
    {f : X ⟶ Y} {ρ' : X'.as.carrier → X'.as.carrier} {ρ : X.as.carrier → X.as.carrier}
    {ρ₁ : Y.as.carrier → Y.as.carrier} {υ : BordismB.carrier s → BordismB.carrier s}
    {τ : BordismB.carrier f → BordismB.carrier f} (hs : IsReflection s ρ' ρ υ)
    (hφ : ∀ x, φ.1 (ρ' x) = ρ (φ.1 x)) (hp : ∀ x, p (υ x) = cylinderReflection X'.as ρ' (p x))
    (hf : IsReflection f ρ ρ₁ τ) (x : BordismB.carrier (s ≫ f)) :
    absorbMark p f (mapGlue υ τ x) = τ (absorbMark p f x) := by
  rcases glue_cases s f x with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · have e : ∀ w, absorbMark p f (glueL s f w) = absorbDiffeo φ f (glueL (companion φ) f (p w)) :=
      fun w => congrArg (absorbDiffeo φ f) (glueDiffeo_glueL p (CollarDiffeo.refl f) w)
    refine (congrArg _ (BordismPresentation.Model.mapGlue_glueL _ _ w)).trans ((e (υ w)).trans ?_)
    refine Eq.trans ?_ (congrArg τ (e w)).symm
    rw [hp]
    obtain ⟨⟨v, y⟩, hy⟩ := (cylinderDiffeomorph X'.as).symm.surjective (p w)
    rw [← hy]
    have h : cylinderReflection X'.as ρ' ((cylinderDiffeomorph X'.as).symm (v, y)) =
        (cylinderDiffeomorph X'.as).symm (v, ρ' y) :=
      congrArg (fun q : Set.Icc (0 : ℝ) 1 × X'.as.carrier =>
        (cylinderDiffeomorph X'.as).symm (q.1, ρ' q.2))
          ((cylinderDiffeomorph X'.as).apply_symm_apply (v, y))
    refine (congrArg (fun z => absorbDiffeo φ f (glueL (companion φ) f z)) h).trans ?_
    refine (absorbDiffeo_glueL φ f v (ρ' y)).trans ?_
    refine Eq.trans ?_ (congrArg τ (absorbDiffeo_glueL φ f v y)).symm
    rw [hf.inCollar_eq, hφ]
  · have e : ∀ w, absorbMark p f (glueR s f w) = absorbDiffeo φ f (glueR (companion φ) f w) :=
      fun w => congrArg (absorbDiffeo φ f) (glueDiffeo_glueR p (CollarDiffeo.refl f) w)
    refine (congrArg _ (mapGlue_glueR hs hf w)).trans ((e (τ w)).trans ?_)
    refine Eq.trans ?_ (congrArg τ (e w)).symm
    refine (absorbDiffeo_glueR φ f _).trans
      (Eq.trans ?_ (congrArg τ (absorbDiffeo_glueR φ f w)).symm)
    exact collarTwist_comm (Manifold.injective_shrunkCollar f.injective_inCollar one_pos)
      hf.involutive (ρ := ρ) (fun t x => hf.inCollar_eq _ x) _ w

end Behind

/-- Absorbing an exchange of circles is natural in the surface. -/
theorem whiskerLeft_mapCyl {s : X' ⟶ X} {φ : Tight X' X}
    (p : CollarDiffeo (M := X'.as) (N := X.as) s (companion φ)) {f g : X ⟶ Y}
    (P : CollarDiffeo (M := X.as) (N := Y.as) f g) :
    s ◁ (mapCyl P).hom = (mapCyl (X := X') (Y := Y)
      (((absorbMark p f).trans (P.relabelIn φ)).trans (absorbMark p g).symm)).hom := by
  have e₁ : s ◁ (mapCyl P).hom ≫ (mapCyl (X := X') (Y := Y) (absorbMark p g)).hom =
      (mapCyl (X := X') (Y := Y) (absorbMark p f)).hom ≫
        (mapCyl (X := X') (Y := Y) (P.relabelIn φ)).hom :=
    (congrArg (fun t => s ◁ (mapCyl P).hom ≫ t) (mapCyl_absorbMark p g)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (inUnit φ g).hom)
        (whisker_exchange (mapCyl p).hom (mapCyl P).hom)).trans ((Category.assoc _ _ _).trans
          ((congrArg (fun t => (mapCyl p).hom ▷ f ≫ t) ((inUnit_natural φ (mapCyl P).hom).trans
            (congrArg (fun t => (inUnit φ f).hom ≫ t) (relIn_mapCyl φ P)))).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ _) (mapCyl_absorbMark p f).symm))))))
  refine ((Iso.eq_comp_inv _).2 e₁).trans ?_
  exact (congrArg (· ≫ _) (mapCyl_trans_hom _ _)).trans (mapCyl_trans_hom _ (absorbMark p g).symm)

variable {f g : X ⟶ CobBicat.of circle} {s : X' ⟶ X} {ρ' : X'.as.carrier → X'.as.carrier}
  {ρ : X.as.carrier → X.as.carrier}

/-- A picture of a surface gives one of the surface behind an exchange of circles. -/
theorem IsPicture.behind {t : Slotted f ρ} (k : Marked s ρ' ρ)
    {p : CollarDiffeo (M := X'.as) (N := X.as) s (companion k.tight)}
    (hp : ∀ x, p (k.refl x) = cylinderReflection X'.as ρ' (p x)) {δ : ℝ}
    {κ : BordismB.carrier f → ℂ} (h : t.IsPicture δ κ) :
    IsPicture (s ≫ f) (fun y => t.slot (k.tight.1 y)) (fun y => t.dir (k.tight.1 y))
      (mapGlue k.refl t.refl) δ fun x => κ (absorbMark p f x) where
  isAxialModel := isAxialModel_collarDiffeo (isAxialModel_readIn h.isAxialModel k.tight)
    (absorbMark p f)
  conj_eq x := (congrArg κ (absorbMark_mapGlue k.isReflectedCell.1
    k.isReflectedCell.2.1.companion_comm hp t.isReflection x)).trans (h.conj_eq _)
  outCollar_eq q hq := (congrArg κ (absorbMark_outCollar p f q)).trans (h.outCollar_eq q hq)

/-- **The slots of a surface behind an exchange of circles.** -/
def Slotted.behind (k : Marked s ρ' ρ) (t : Slotted f ρ) : Slotted (s ≫ f) ρ' where
  num := t.num
  slot y := t.slot (k.tight.1 y)
  dir y := t.dir (k.tight.1 y)
  refl := mapGlue k.refl t.refl
  slot_lt _ := t.slot_lt _
  isReflection := k.isReflectedCell.1.comp t.isReflection
  exists_picture := by
    obtain ⟨p, -, hp⟩ := k.isReflectedCell.exists_mapCyl
    exact t.exists_picture.mono fun _ ⟨_, h⟩ => ⟨_, h.behind k hp⟩

/-- **A 2-cell whiskered with an exchange of circles is drawn by the same map.** -/
theorem Draws.whiskerLeft {t : Slotted f ρ} {u : Slotted g ρ} {η : f ⟶ g} {G : ℂ → ℂ}
    (h : Draws t u η G) (k : Marked s ρ' ρ) : Draws (t.behind k) (u.behind k) (s ◁ η) G := by
  refine Draws.of_eventually ?_
  obtain ⟨p, hp, hpτ⟩ := k.isReflectedCell.exists_mapCyl
  filter_upwards [h, t.exists_picture, u.exists_picture] with δ h ⟨κ, hκ⟩ ⟨κ', hκ'⟩
  obtain ⟨P, rfl, hP⟩ := h κ κ' hκ hκ'
  refine ⟨_, _, hκ.behind k hpτ, hκ'.behind k hpτ,
    ((absorbMark p f).trans (P.relabelIn k.tight)).trans (absorbMark p g).symm, ?_, fun x => ?_⟩
  · exact whiskerLeft_mapCyl p P
  · exact Eq.trans (congrArg κ' ((absorbMark p g).apply_symm_apply _)) (hP _)

end FurtherProofs.PlanarBook
