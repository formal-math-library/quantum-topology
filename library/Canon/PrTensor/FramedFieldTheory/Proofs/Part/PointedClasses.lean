/-
Lifting morphisms through a functor to pointed objects read on classes of 1-morphisms.
-/
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedIsos

/-!
# Lifts over classes of 1-morphisms

Let a category map by a faithful functor to pointed objects, with image the pointings of a class
`V` stable under invertible 2-morphisms and containing the invertible ones, and by another to a
category whose morphisms are the classes of the 1-morphisms. Then a morphism with an invertible
pointing is invertible when its class is, so is an endomorphism over an invertible class fixing a
unit pointed morphism, and morphisms of classes lift through those with invertible pointings and,
when the factors through unit pointings are in `V`, through unit pointed ones.

* `BraidedDualizability.FFT.ClassReading`: the reading of classes.
* `ClassReading.isInvertible_of_isIso`, `isIso_of_hasIsoPointing`, `isIso_of_isUnitPointed`.
* `ClassReading.exists_lift_right`, `exists_lift_left`: the lifts.
-/

universe u v v' w w'

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace BraidedDualizability.FFT

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a : MarkedBicat h}

/-- A functor to pointed objects and one whose morphisms are the classes of their 1-morphisms. -/
structure ClassReading {D : Type w} [Category.{w'} D] {C : Type v} [Category.{v'} C]
    (G : D ⥤ C) (Φ : D ⥤ PointedObj a) where
  /-- The class of a 1-morphism. -/
  cls {x y : D} : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj → (G.obj x ⟶ G.obj y)
  exists_cls_eq {x y : D} (f : G.obj x ⟶ G.obj y) : ∃ m, cls m = f
  cls_eq_iff {x y : D} {m m' : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj} :
    cls m = cls m' ↔ Nonempty (m.point ≅ m'.point)
  cls_comp {x y z : D} (m : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj)
    (m' : MarkedArr h (Φ.obj y).obj (Φ.obj z).obj) : cls (compArr m m') = cls m ≫ cls m'
  map_eq {x y : D} (φ : x ⟶ y) {m : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj}
    {π : Pointing (Φ.obj x).point (Φ.obj y).point m} :
    Φ.map φ = PointedObj.homMk m π → G.map φ = cls m

namespace ClassReading

open PointedObj

variable {D : Type w} [Category.{w'} D] {C : Type v} [Category.{v'} C] {G : D ⥤ C}
  {Φ : D ⥤ PointedObj a} (K : ClassReading G Φ)

/-- The class of an identity is an identity. -/
theorem cls_idArr (x : D) : K.cls (idArr (Φ.obj x).obj) = 𝟙 (G.obj x) :=
  (K.map_eq (𝟙 x) ((Φ.map_id x).trans (PointedObj.id_eq _))).symm.trans (G.map_id x)

/-- A 1-morphism of invertible class is invertible. -/
theorem isInvertible_of_isIso {x y : D} (m : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj)
    [IsIso (K.cls m)] : IsInvertible (a := (Φ.obj x).obj) (b := (Φ.obj y).obj) m := by
  obtain ⟨m', hm'⟩ := K.exists_cls_eq (inv (K.cls m))
  obtain ⟨η⟩ := K.cls_eq_iff.1 (show K.cls (idArr _) = K.cls (compArr m m') by
    rw [K.cls_comp, hm', IsIso.hom_inv_id, K.cls_idArr])
  obtain ⟨e⟩ := K.cls_eq_iff.1 (show K.cls (compArr m' m) = K.cls (idArr _) by
    rw [K.cls_comp, hm', IsIso.inv_hom_id, K.cls_idArr])
  exact ⟨m', ⟨isoOfCell η⟩, ⟨isoOfCell e⟩⟩

variable (V : ∀ {z : MarkedBicat h} {q t : MarkedArr h a z}, (q.point ⟶ t.point) → Prop)
  [Φ.Faithful]
  (hfull : ∀ {x y : D} {m : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj}
    (π : Pointing (Φ.obj x).point (Φ.obj y).point m), V π → ∃ φ : x ⟶ y, Φ.map φ = homMk m π)

section Iso

variable (hiso : ∀ (x : D) {t : MarkedArr h a (Φ.obj x).obj} (π : (Φ.obj x).point.point ⟶ t.point),
  IsIso π → V π)
include hfull hiso

/-- A morphism whose image is invertible is invertible. -/
theorem isIso_of_isIso_map {x y : D} (φ : x ⟶ y) [IsIso (Φ.map φ)] : IsIso φ := by
  obtain ⟨m, π, hm⟩ := homMk_surjective (inv (Φ.map φ))
  have : IsIso (homMk m π) := by rw [hm]; infer_instance
  obtain ⟨ψ, hψ⟩ := hfull π (hiso x π (isIso_homMk_iff.1 this).2)
  rw [hm] at hψ
  exact ⟨ψ, Φ.map_injective (by simp [hψ]), Φ.map_injective (by simp [hψ])⟩

include K

/-- A morphism with an invertible pointing and an invertible class is invertible. -/
theorem isIso_of_hasIsoPointing {x y : D} (φ : x ⟶ y) (hφ : HasIsoPointing (Φ.map φ))
    [IsIso (G.map φ)] : IsIso φ := by
  obtain ⟨m, π, hm⟩ := homMk_surjective (Φ.map φ)
  have : IsIso (K.cls m) := by rw [← K.map_eq φ hm.symm]; infer_instance
  rw [← hm] at hφ
  have : IsIso (Φ.map φ) := hm ▸ hφ.isIso (K.isInvertible_of_isIso m)
  exact isIso_of_isIso_map V hfull hiso φ

/-- An endomorphism over an invertible class which fixes a unit pointed morphism is invertible. -/
theorem isIso_of_isUnitPointed {x y : D} (c : x ⟶ y) (hc : IsUnitPointed (Φ.map c)) (b : x ⟶ x)
    [IsIso (G.map b)] (e : b ≫ c = c) : IsIso b := by
  obtain ⟨m, π, hm⟩ := homMk_surjective (Φ.map b)
  have : IsIso (K.cls m) := by rw [← K.map_eq b hm.symm]; infer_instance
  have : IsIso (Φ.map b) := hm ▸ hc.isIso_of_comp (μ := π) (K.isInvertible_of_isIso m)
    (by rw [hm, ← Φ.map_comp, e])
  exact isIso_of_isIso_map V hfull hiso b

end Iso

variable (hvalid : ∀ {x y : D} (φ : x ⟶ y) {m : MarkedArr h (Φ.obj x).obj (Φ.obj y).obj}
    (π : Pointing (Φ.obj x).point (Φ.obj y).point m), Φ.map φ = homMk m π → V π)
  (hcomp : ∀ {z : MarkedBicat h} {q t t' : MarkedArr h a z} (π : q.point ⟶ t.point)
    (θ : t.point ≅ t'.point), V π → V (π ≫ θ.hom))
include K hfull

include hvalid hcomp in
/-- Classes lift through morphisms with invertible pointings. -/
theorem exists_lift_right {x z w : D} (s : x ⟶ z) (c : x ⟶ w) (f : G.obj z ⟶ G.obj w)
    (hs : HasIsoPointing (Φ.map s)) (e : G.map s ≫ f = G.map c) :
    ∃ φ, G.map φ = f ∧ s ≫ φ = c := by
  obtain ⟨ms, πs, hms, hπs⟩ := hs
  obtain ⟨mc, πc, hmc⟩ := homMk_surjective (Φ.map c)
  obtain ⟨m, rfl⟩ := K.exists_cls_eq f
  rw [K.map_eq s hms.symm, K.map_eq c hmc.symm, ← K.cls_comp, K.cls_eq_iff] at e
  obtain ⟨θ⟩ := e
  have := isIso_horCell (𝟙 (Φ.obj x).point.point) θ.inv
  have := isIso_horCell (inv πs) (𝟙 m.point)
  obtain ⟨φ, hφ⟩ := hfull
    (πc ≫ horCell (𝟙 (Φ.obj x).point.point) θ.inv ≫ (assocIso _ ms m).inv ≫
      horCell (inv πs) (𝟙 m.point))
    (hcomp πc (asIso (horCell (𝟙 _) θ.inv ≫ (assocIso _ ms m).inv ≫
      horCell (inv πs) (𝟙 m.point))) (hvalid c πc hmc.symm))
  refine ⟨φ, K.map_eq φ hφ, Φ.map_injective ?_⟩
  rw [Φ.map_comp, hφ, ← hms, ← hmc, homMk_comp, homMk_eq_homMk_iff]
  refine ⟨θ, ?_⟩
  simp only [compPointing, moveTo, Category.assoc]
  rw [← Category.assoc (horCell (inv πs) _) (horCell πs _), horCell_comp, IsIso.inv_hom_id,
    Category.comp_id, horCell_id, Category.id_comp, Iso.inv_hom_id_assoc, horCell_comp,
    θ.inv_hom_id, Category.comp_id, horCell_id, Category.comp_id]

/-- Classes lift through unit pointed morphisms, when factors through unit pointings are in the
class. -/
theorem exists_lift_left
    (hmate : ∀ {x z : D} {m : MarkedArr h (Φ.obj z).obj (Φ.obj x).obj}
      {t : MarkedArr h a (Φ.obj z).obj} (π : Pointing (Φ.obj z).point (Φ.obj x).point m),
      IsUnitPointing (B := MarkedBicat h) (r := (Φ.obj x).point) (q := (Φ.obj z).point) (g := m) π →
      ∀ e : (Φ.obj x).point.point ≅ (compArr t m).point,
      ∃ τ : (Φ.obj z).point.point ⟶ t.point, V τ ∧ π ≫ horCell τ (𝟙 m.point) = e.hom)
    {w z x : D} (c : z ⟶ x) (p : w ⟶ x) (f : G.obj w ⟶ G.obj z) (hc : IsUnitPointed (Φ.map c))
    (hp : HasIsoPointing (Φ.map p)) (e : f ≫ G.map c = G.map p) :
    ∃ φ, G.map φ = f ∧ φ ≫ c = p := by
  obtain ⟨mp, πp, hmp, hπp⟩ := hp
  obtain ⟨mc, πc, hmc, hu⟩ := hc
  obtain ⟨m, rfl⟩ := K.exists_cls_eq f
  rw [K.map_eq p hmp.symm, K.map_eq c hmc.symm, ← K.cls_comp, K.cls_eq_iff] at e
  obtain ⟨θ⟩ := e
  have := isIso_horCell (𝟙 (Φ.obj w).point.point) θ.inv
  obtain ⟨τ, hτ, hτ'⟩ := hmate (t := compArr (Φ.obj w).point m) πc hu
    (asIso (πp ≫ horCell (𝟙 (Φ.obj w).point.point) θ.inv ≫ (assocIso _ m mc).inv))
  obtain ⟨φ, hφ⟩ := hfull τ hτ
  refine ⟨φ, K.map_eq φ hφ, Φ.map_injective ?_⟩
  rw [Φ.map_comp, hφ, ← hmp, ← hmc, homMk_comp, homMk_eq_homMk_iff]
  refine ⟨θ, ?_⟩
  rw [compPointing, moveTo, ← Category.assoc πc, hτ']
  simp only [asIso_hom, Category.assoc]
  rw [Iso.inv_hom_id_assoc, horCell_comp, θ.inv_hom_id, Category.comp_id, horCell_id,
    Category.comp_id]

end ClassReading

end BraidedDualizability.FFT

end
