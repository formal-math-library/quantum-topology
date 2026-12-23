/-
Tests for the pairs of dual objects that satisfy the framed HOMFLYPT relations.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.Homfly.SkeinCategory.TangleFunctor
import Canon.Published2.HomflyPair
import Canon.TensorCat.PartialTrace
import Canon.TensorCat.VecG.Braided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests for the dual objects that satisfy the HOMFLYPT relations

* The two points of the HOMFLYPT skein category are such a pair, with the parameters of the
  category.
* The unit object has exactly the parameters `z = x⁻¹ - x`, `κ = 1` and `δ = 1`.
* An invertible object whose braiding with itself is a scalar `q` is such a pair with its dual, for
  `κ = q` and `δ = 1`; the graded vector spaces of dimension `1` are an example.
* A negative curl is `κ⁻¹` times a strand, and the parameters satisfy `z δ = x⁻¹ κ - x κ⁻¹`.
* In a pivotal category the curls are partial traces of the braiding.
-/

namespace Published2.HomflyPairTest

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {R : Type w} [CommRing R] [Linear R C] {X X' : C} [ExactPairing X X'] [ExactPairing X' X]
  {x κ : Rˣ} {z δ : R}

/-! ### Examples -/

section SkeinCategory

open TangleB Homfly Homfly.SkeinCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Example.  The images of an upward and a downward point under a braided functor from framed
tangles that satisfies the three skein relations. -/
theorem isHomflyPair_of_braided [MonoidalPreadditive C] [MonoidalLinear R C] (F : FT ⥤ C)
    [F.Braided] {x v : Rˣ} {z d : R}
    (hcross : (↑x⁻¹ : R) • F.map (β_ (FT.of [false]) (FT.of [false])).hom -
      (x : R) • F.map (β_ (FT.of [false]) (FT.of [false])).inv =
        z • 𝟙 (F.obj (FT.of [false] ⊗ FT.of [false])))
    (hkink : F.map (FT.twist.hom.app (FT.of [false])) =
      ((x : R) * (↑v⁻¹ : R)) • 𝟙 (F.obj (FT.of [false])))
    (hcirc : F.map Homfly.circle = d • 𝟙 (F.obj (FT.of []))) :
    letI := posPairing F
    letI := negPairing F
    IsHomflyPair (F.obj (FT.of [false])) (F.obj (FT.of [true])) x z (x * v⁻¹) d := by
  let _ := posPairing F
  let _ := negPairing F
  let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
  let _ : ExactPairing (FT.of [true]) (FT.of [false]) := FT.strandPairing' false
  have hb : (β_ (F.obj (FT.of [false])) (F.obj (FT.of [false]))).hom =
      μ F (FT.of [false]) (FT.of [false]) ≫ F.map (β_ (FT.of [false]) (FT.of [false])).hom ≫
        δ F (FT.of [false]) (FT.of [false]) := by
    rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  have hb' : (β_ (F.obj (FT.of [false])) (F.obj (FT.of [false]))).inv =
      μ F (FT.of [false]) (FT.of [false]) ≫ F.map (β_ (FT.of [false]) (FT.of [false])).inv ≫
        δ F (FT.of [false]) (FT.of [false]) := by
    have e : β_ (F.obj (FT.of [false])) (F.obj (FT.of [false])) = Functor.Monoidal.μIso F _ _ ≪≫
        F.mapIso (β_ (FT.of [false]) (FT.of [false])) ≪≫
          (Functor.Monoidal.μIso F _ _).symm := Iso.ext hb
    simp [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb, hb', ← Linear.comp_smul, ← Linear.smul_comp, ← Linear.comp_smul, ← Linear.smul_comp,
      ← Preadditive.comp_sub, ← Preadditive.sub_comp, hcross]
    simp
  · change Pivotal.rightPartialTrace _ (F.obj (FT.of [true])) _ = _
    rw [hb, ← Functor.Monoidal.map_rightPartialTrace F (FT.of [false]) (FT.of [true]),
      ← twist_eq_rightPartialTrace, hkink, Units.val_mul]
  · change Pivotal.leftPartialTrace _ (F.obj (FT.of [true])) _ = _
    rw [hb, ← Functor.Monoidal.map_leftPartialTrace F (FT.of [false]) (FT.of [true]),
      ← twist_eq_leftPartialTrace, hkink, Units.val_mul]
  · change (ε F ≫ F.map _ ≫ δ F (FT.of [false]) (FT.of [true])) ≫
      (μ F (FT.of [false]) (FT.of [true]) ≫ F.map _ ≫ η F) = _
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← Functor.map_comp_assoc]
    erw [hcirc]
    rw [Linear.smul_comp, Linear.comp_smul]
    exact congrArg (d • ·)
      ((congrArg _ (Category.id_comp _)).trans (Functor.Monoidal.ε_η F))

/-- Example.  An upward and a downward point of the HOMFLYPT skein category, with its cups and
caps, satisfy the relations with the parameters of the category. -/
theorem isHomflyPair_skeinCategory {k : Type w} [Field k] (x v : kˣ) (z d : k) :
    letI := posPairing (tangleFunctor x v z d)
    letI := negPairing (tangleFunctor x v z d)
    IsHomflyPair ((tangleFunctor x v z d).obj (FT.of [false]))
      ((tangleFunctor x v z d).obj (FT.of [true])) x z (x * v⁻¹) d :=
  isHomflyPair_of_braided (tangleFunctor x v z d) (map_crossing x v z d) (map_kink x v z d)
    (map_circle x v z d)

end SkeinCategory

section Unit

variable {R : Type} [CommRing R] (x κ : Rˣ) (z δ : R)

/-- Example.  The unit object of the category of modules, which is its own dual, satisfies the
relations for exactly these parameters. -/
theorem isHomflyPair_unit_iff :
    IsHomflyPair (𝟙_ (ModuleCat.{0} R)) (𝟙_ (ModuleCat.{0} R)) x z κ δ ↔
      z = (↑x⁻¹ : R) - x ∧ κ = 1 ∧ δ = 1 := by
  set I := 𝟙_ (ModuleCat.{0} R)
  have hb : β_ I I = Iso.refl _ := by
    ext1
    rw [braiding_tensorUnit_left, unitors_equal]
    simp [I]
  have h0 {M : ModuleCat.{0} R} (e : M ≅ I) (a b : R) : a • 𝟙 M = b • 𝟙 M ↔ a = b := by
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have h1 := congrArg (fun f => e.inv ≫ f ≫ e.hom) h
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id] at h1
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) (1 : R)
    simpa using h2
  have hr : (ρ_ I).inv ≫ I ◁ η_ I I ≫ (α_ I I I).inv ≫ (β_ I I).hom ▷ I ≫ (α_ I I I).hom ≫
      I ◁ ε_ I I ≫ (ρ_ I).hom = (1 : R) • 𝟙 I := by
    rw [hb, one_smul]
    change (ρ_ I).inv ≫ I ◁ (ρ_ I).inv ≫ (α_ I I I).inv ≫ 𝟙 _ ▷ I ≫ (α_ I I I).hom ≫
      I ◁ (ρ_ I).hom ≫ (ρ_ I).hom = 𝟙 I
    monoidal
  have hl : (λ_ I).inv ≫ η_ I I ▷ I ≫ (α_ I I I).hom ≫ I ◁ (β_ I I).hom ≫ (α_ I I I).inv ≫
      ε_ I I ▷ I ≫ (λ_ I).hom = (1 : R) • 𝟙 I := by
    rw [hb, one_smul]
    change (λ_ I).inv ≫ (ρ_ I).inv ▷ I ≫ (α_ I I I).hom ≫ I ◁ 𝟙 _ ≫ (α_ I I I).inv ≫
      (ρ_ I).hom ▷ I ≫ (λ_ I).hom = 𝟙 I
    monoidal
  have hc : η_ I I ≫ ε_ I I = (1 : R) • 𝟙 I := by
    rw [one_smul]
    exact (ρ_ I).inv_hom_id
  have hx : (↑x⁻¹ : R) • (β_ I I).hom - (x : R) • (β_ I I).inv =
      ((↑x⁻¹ : R) - x) • 𝟙 (I ⊗ I) := by
    rw [hb, sub_smul]
    rfl
  constructor
  · intro h
    refine ⟨((h0 (ρ_ I) _ _).1 (hx.symm.trans h.crossing)).symm,
      Units.ext ((h0 (Iso.refl I) _ _).1 (hr.symm.trans h.curl_right)).symm,
      ((h0 (Iso.refl I) _ _).1 (hc.symm.trans h.circle)).symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨hx, hr, hl, hc⟩

end Unit

/-- Example.  An invertible object whose braiding with itself is the scalar `q`. -/
theorem isHomflyPair_of_scalar [MonoidalPreadditive C] [MonoidalLinear R C] {q : Rˣ}
    (hb : (β_ X X).hom = (q : R) • 𝟙 _) (h : η_ X X' ≫ ε_ X' X = 𝟙 _)
    (h' : η_ X' X ≫ ε_ X X' = 𝟙 _) (x : Rˣ) :
    IsHomflyPair X X' x ((↑x⁻¹ : R) * q - x * (↑q⁻¹ : R)) q 1 := by
  have hb' : (β_ X X).inv = (↑q⁻¹ : R) • 𝟙 _ := by
    rw [← cancel_epi (β_ X X).hom, Iso.hom_inv_id, hb, Linear.smul_comp, Linear.comp_smul,
      smul_smul]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb, hb', smul_smul, smul_smul, sub_smul]
  · rw [hb]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc, h]
  · rw [hb]
    simp [← comp_whiskerRight_assoc, h']
  · rw [h, one_smul]

section Graded

open TensorCat TensorCat.VecG groupCohomology Multiplicative

variable {k : Type u} [CommRing k]

/-- The bicharacter `(a, b) ↦ q ^ (a b)` of the integers. -/
def bicharacter (q : kˣ) : mulAbelianCocycles₃ (Multiplicative ℤ) kˣ :=
  ⟨(1, fun a b => q ^ (toAdd a * toAdd b)), fun _ _ _ _ => by simp,
    fun a b c => by simp [mul_add, zpow_add, mul_comm],
    fun a b c => by simp [add_mul, zpow_add]⟩

/-- The one-dimensional graded vector space of degree `a`. -/
abbrev line (q : kˣ) (a : Multiplicative ℤ) :
    VecG k (mulAbelianCocycles₃.toCocycle (bicharacter q)) :=
  single k (mulAbelianCocycles₃.toCocycle (bicharacter q)) a

theorem degPreserving_coevaluation (q : kˣ) {a b : Multiplicative ℤ} (h : a * b = 1) :
    Obj.DegPreserving (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (bicharacter q))))
      (line q a ⊗ line q b) (Equiv.punitProd PUnit).symm := fun _ => h

/-- The one-dimensional spaces of the degrees `a` and `b = a⁻¹` are dual to each other. -/
@[reducible]
def linePairing (q : kˣ) {a b : Multiplicative ℤ} (h : a * b = 1) :
    ExactPairing (line q a) (line q b) where
  coevaluation' := mono _ (degPreserving_coevaluation q h) fun _ => 1
  evaluation' := mono _ (degPreserving_coevaluation q ((mul_comm b a).trans h)).symm fun _ => 1
  coevaluation_evaluation' := by
    rw [whiskerLeft_mono, associator_inv_eq, mono_whiskerRight, mono_comp_mono, mono_comp_mono,
      rightUnitor_hom_eq, leftUnitor_inv_eq, mono_comp_mono]
    exact mono_congr (fun _ => rfl) fun _ => by simp [bicharacter, mulAbelianCocycles₃.toCocycle]
  evaluation_coevaluation' := by
    rw [whiskerLeft_mono, associator_hom_eq, mono_whiskerRight, mono_comp_mono, mono_comp_mono,
      leftUnitor_hom_eq, rightUnitor_inv_eq, mono_comp_mono]
    exact mono_congr (fun _ => rfl) fun _ => by simp [bicharacter, mulAbelianCocycles₃.toCocycle]

/-- A circle has the value `1`. -/
theorem linePairing_circle (q : kˣ) {a b : Multiplicative ℤ} (h : a * b = 1) (h' : b * a = 1) :
    (linePairing q h).coevaluation' ≫ (linePairing q h').evaluation' = 𝟙 _ := by
  change mono _ (degPreserving_coevaluation q h) _ ≫
    mono _ (degPreserving_coevaluation q ((mul_comm a b).trans h')).symm _ = _
  rw [mono_comp_mono, id_eq_mono]
  exact mono_congr (fun _ => rfl) fun _ => one_mul 1

/-- A multiple of the identity. -/
theorem smul_id_eq_mono {ω : mulCocycles₃ (Multiplicative ℤ) kˣ} (X : VecG k ω) (a : k) :
    a • 𝟙 X = mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) fun _ => a := by
  refine hom_ext fun i j => ?_
  rw [mat_smul, mat_id, mat_mono_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rfl

/-- Example.  The one-dimensional graded vector space of degree `1`, with the braiding `q`. -/
theorem isHomflyPair_line (q x : kˣ) :
    letI := linePairing q (a := ofAdd 1) (b := ofAdd (-1)) (by simp)
    letI := linePairing q (a := ofAdd (-1)) (b := ofAdd 1) (by simp)
    IsHomflyPair (line q (ofAdd 1)) (line q (ofAdd (-1))) x ((↑x⁻¹ : k) * q - x * (↑q⁻¹ : k)) q
      1 := by
  let _ := linePairing q (a := ofAdd 1) (b := ofAdd (-1)) (by simp)
  let _ := linePairing q (a := ofAdd (-1)) (b := ofAdd 1) (by simp)
  have hc : η_ (line q (ofAdd 1)) (line q (ofAdd (-1))) ≫
      ε_ (line q (ofAdd (-1))) (line q (ofAdd 1)) = 𝟙 _ := linePairing_circle q _ _
  have hc' : η_ (line q (ofAdd (-1))) (line q (ofAdd 1)) ≫
      ε_ (line q (ofAdd 1)) (line q (ofAdd (-1))) = 𝟙 _ := linePairing_circle q _ _
  have hb : (β_ (line q (ofAdd 1)) (line q (ofAdd 1))).hom = (q : k) • 𝟙 _ := by
    rw [smul_id_eq_mono]
    refine mono_congr (he := degPreserving_prodComm _ _) (fun _ => rfl) fun _ => ?_
    change ((q ^ ((1 : ℤ) * 1) : kˣ) : k) = q
    simp
  exact isHomflyPair_of_scalar hb hc hc' x

end Graded

/-! ### Properties -/

variable [MonoidalPreadditive C] [MonoidalLinear R C]

/-- Property.  A strand with a negative curl is `κ⁻¹` times the strand. -/
theorem curl_inv (h : IsHomflyPair X X' x z κ δ) :
    (ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ (β_ X X).inv ▷ X' ≫
      (α_ X X X').hom ≫ X ◁ ε_ X' X ≫ (ρ_ X).hom = (↑κ⁻¹ : R) • 𝟙 X := by
  have h1 : η_ X X' ≫ (β_ X X').hom = (↑κ⁻¹ : R) • η_ X' X := by
    have h2 := Pivotal.coevaluation_comp_leftPartialTrace_braiding_hom X X'
    rw [show Pivotal.leftPartialTrace X X' (β_ X X).hom = (κ : R) • 𝟙 X from h.curl_left] at h2
    rw [← h2]
    simp [smul_smul]
  rw [← Pivotal.whiskerLeft_braiding_comp_cap X X' X (ε_ X' X),
    ← MonoidalCategory.whiskerLeft_comp_assoc, h1]
  simp

/-- Property.  Closing a crossing gives a relation between the parameters. -/
theorem circle_smul (h : IsHomflyPair X X' x z κ δ) :
    (z * δ) • 𝟙 X = ((↑x⁻¹ : R) * κ - x * (↑κ⁻¹ : R)) • 𝟙 X := by
  have h1 := congrArg (fun f => (ρ_ X).inv ≫ X ◁ η_ X X' ≫ (α_ X X X').inv ≫ f ▷ X' ≫
    (α_ X X X').hom ≫ X ◁ ε_ X' X ≫ (ρ_ X).hom) (sub_eq_iff_eq_add.1 h.crossing)
  have h2 : X ◁ η_ X X' ≫ X ◁ ε_ X' X = δ • 𝟙 (X ⊗ 𝟙_ C) := by
    rw [← MonoidalCategory.whiskerLeft_comp, h.circle]
    simp
  simp only [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight,
    Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, h.curl_right,
    curl_inv h, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc, smul_smul] at h1
  rw [sub_smul, h1, reassoc_of% h2]
  simp [smul_smul]

/-! ### Pivotal categories -/

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Link.  For an object of a pivotal category and its dual the curls are the two partial traces of
the braiding and the circle is the dimension. -/
theorem isHomflyPair_pivotal_iff [RightRigidCategory C] (ψ : 𝟭 C ≅ doubleDualFunctor C) (X : C) :
    letI : ExactPairing (Xᘁ : C) X := exactPairingCongrRight (Y' := ((Xᘁ : C)ᘁ : C)) (ψ.app X)
    IsHomflyPair X (Xᘁ : C) x z κ δ ↔
      (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X) ∧
        TensorCat.partialTracePlus ψ (β_ X X).hom = (κ : R) • 𝟙 X ∧
          TensorCat.partialTraceMinus ψ (β_ X X).hom = (κ : R) • 𝟙 X ∧
            quantumTraceB (ψ.hom.app X) = δ • 𝟙 (𝟙_ C) := by
  let _ : ExactPairing (Xᘁ : C) X := exactPairingCongrRight (Y' := ((Xᘁ : C)ᘁ : C)) (ψ.app X)
  have hε : ε_ (Xᘁ : C) X = ψ.hom.app X ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := rfl
  have hη : η_ (Xᘁ : C) X = η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ψ.inv.app X := rfl
  have h1 : TensorCat.partialTracePlus ψ (β_ X X).hom = (ρ_ X).inv ≫ X ◁ η_ X (Xᘁ : C) ≫
      (α_ X X (Xᘁ : C)).inv ≫ (β_ X X).hom ▷ (Xᘁ : C) ≫ (α_ X X (Xᘁ : C)).hom ≫
        X ◁ ε_ (Xᘁ : C) X ≫ (ρ_ X).hom := by
    rw [hε, TensorCat.partialTracePlus]
    erw [MonoidalCategory.whiskerLeft_comp_assoc]
  have h2 : TensorCat.partialTraceMinus ψ (β_ X X).hom = (λ_ X).inv ≫ η_ (Xᘁ : C) X ▷ X ≫
      (α_ (Xᘁ : C) X X).hom ≫ (Xᘁ : C) ◁ (β_ X X).hom ≫ (α_ (Xᘁ : C) X X).inv ≫
        ε_ X (Xᘁ : C) ▷ X ≫ (λ_ X).hom := by
    rw [hη, TensorCat.partialTraceMinus]
    erw [comp_whiskerRight_assoc, associator_naturality_middle_assoc]
    rfl
  rw [h1, h2]
  exact ⟨fun h => ⟨h.crossing, h.curl_right, h.curl_left, h.circle⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end Published2.HomflyPairTest
