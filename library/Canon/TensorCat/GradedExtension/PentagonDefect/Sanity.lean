/-
Tests for scalar automorphisms and the pentagon defect.
-/
import Canon.Lemmas.TensorCat.GradedExtension.CyclicLift
import Canon.Lemmas.TensorCat.GradedExtension.DefectOfRealisation
import Canon.Lemmas.TensorCat.GradedExtension.GlueRealisation
import Canon.Lemmas.TensorCat.GradedExtension.PentagonClass
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.Lemmas.TensorCat.Picard.HasScalarAutomorphisms
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.ZeroCat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import Canon.TensorCat.GradedExtension.PentagonDefect

/-!
# Tests for the fourth obstruction

* Over an algebraically closed field a fusion category has scalar automorphisms, the zero category
  has not; in that setting every lift has one and only one pentagon defect, which is zero for the
  lift of an extension and for a cyclic group.
* For the group of order two over the rationals the defect of the trivial lift is not the class of
  the cup fourth power of the sign.
* The trivial lift has pentagon defect `0` in every group, and no other class when the unit of
  `C` has scalar endomorphisms.
* For lines of self-braiding of order three over the field with seven elements, a lift of the
  group of order three has a single defect, a class that is neither zero nor its own opposite.
-/

noncomputable section

namespace TensorCat.PentagonDefectSanity

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

universe u

variable {k : Type u} [Field k] (C : FinTensorCat.{u, u, u + 1} k) (G : Type u) [Group G]

/-- The trivial lift. -/
abbrev trivialLift :
    MonoidalFunctor (Discrete G) (EquivClassCat.invertible C).FullSubcategory :=
  MonoidalFunctor.trivial _ _

/-- The tensorator of the trivial lift carries the chosen product of `C` with itself to the unit
law. -/
theorem isInduced_trivialLift {g h m : G} (p : g * h = m) :
    ((brauerPicardPresentation C).tensor ((trivialLift C G).obj ⟨g⟩)
        ((trivialLift C G).obj ⟨h⟩)).IsInduced (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C))
      (𝟙 _) (𝟙 _)
      ((brauerPicardPresentation C).map
        ((Functor.Monoidal.μIso (trivialLift C G).toFunctor ⟨g⟩ ⟨h⟩).hom ≫
          eqToHom (congrArg (fun j => (trivialLift C G).obj ⟨j⟩) p))) := by
  subst p
  rw [eqToHom_refl, Category.comp_id]
  exact EquivClassCat.isInduced_rep_leftUnitor (C := C) ⟨FinBimodCat.regular C⟩

/-- **An example**: the pentagon defect of the trivial lift is `0`, as the associator of `C`
satisfies the pentagon. -/
theorem isPentagonDefect_trivialLift :
    (brauerPicardPresentation C).IsPentagonDefect (trivialLift C G) 0 := by
  refine ⟨fun {_ _ _} _ => FinBimodCat.Composite.leftUnit (FinBimodCat.regular C),
    fun {_ _ _ _ _ _} _ _ _ _ => BimodClass.leftUnitAssocIso (FinBimodCat.regular C), 0, map_zero _,
    fun p => isInduced_trivialLift C G p, ?_⟩
  intro g h l n gh hl ln ghl hln m _ _ _ _ _ _ _ _ _ _ u v r s
  have h0 : ∀ w : Fin 4 → G, groupCohomology.iCocycles (unitsModule k G) 4 0 w = 0 :=
    fun w => by rw [map_zero]; rfl
  rw [h0, toMul_zero, Units.val_one, one_smul]
  exact (MonoidalCategory.pentagon (C := C.carrier) u v r s).symm

section Unique

variable {C} {G}

/-- The image of a pair of isomorphisms under a functor of two variables. -/
def biMap {M N P : FinBimodCat k C C} (t : FinBimodCat.Composite M N P) {m m' : M.carrier}
    {n n' : N.carrier} (f : m ≅ m') (g : n ≅ n') :
    (t.functor.functor.obj m).obj n ≅ (t.functor.functor.obj m').obj n' :=
  (t.functor.functor.mapIso f).app n ≪≫ (t.functor.functor.obj m').mapIso g

/-- Four composites of `M` with itself with the value `I` at `(I, I)`, where `I` has only scalar
endomorphisms, and an associativity isomorphism between their bracketings: at objects isomorphic
to `I` it differs by one scalar from the isomorphism given by those identifications. -/
theorem exists_scalar {M : FinBimodCat k C C} {I : M.carrier}
    (hend : ∀ f : I ⟶ I, ∃ c : k, f = c • 𝟙 I) (h1 : 𝟙 I ≠ 0)
    {cP cX cQ cY : FinBimodCat.Composite M M M} (a : BimodClass.AssocIso cP cX cQ cY)
    (φP : (cP.functor.functor.obj I).obj I ≅ I) (φX : (cX.functor.functor.obj I).obj I ≅ I)
    (φQ : (cQ.functor.functor.obj I).obj I ≅ I) (φY : (cY.functor.functor.obj I).obj I ≅ I) :
    ∃ α : kˣ, ∀ {U V W : M.carrier} (f : U ≅ I) (g : V ≅ I) (r : W ≅ I),
      (a.iso U V W).hom ≫ (biMap cY f (biMap cQ g r ≪≫ φQ) ≪≫ φY).hom =
        (α : k) • (biMap cX (biMap cP f g ≪≫ φP) r ≪≫ φX).hom := by
  let u : (cX.functor.functor.obj ((cP.functor.functor.obj I).obj I)).obj I ≅ I :=
    biMap cX φP (Iso.refl I) ≪≫ φX
  let e : I ≅ I := u.symm ≪≫ a.iso I I I ≪≫ biMap cY (Iso.refl I) φQ ≪≫ φY
  obtain ⟨α, he⟩ := hend e.hom
  have hα0 : α ≠ 0 := fun h => h1 (by
    rw [← e.inv_hom_id, he, h, zero_smul, Limits.comp_zero])
  refine ⟨Units.mk0 α hα0, fun {U V W} f g r => ?_⟩
  have hn := a.iso_naturality f.hom g.hom r.hom
  have hI : (a.iso I I I).hom ≫ (biMap cY (Iso.refl I) φQ ≪≫ φY).hom = α • u.hom := by
    rw [← Iso.cancel_iso_inv_left u, Linear.comp_smul, Iso.inv_hom_id]
    exact he
  simp only [biMap, u, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.refl_hom,
    CategoryTheory.Functor.map_id, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    Category.comp_id, Category.id_comp, NatTrans.id_app] at hn hI ⊢
  rw [← reassoc_of% hn]
  have hx : ((cX.functor.functor.map φP.hom).app W) ≫
      (cX.functor.functor.obj I).map r.hom =
      (cX.functor.functor.obj ((cP.functor.functor.obj I).obj I)).map r.hom ≫
        (cX.functor.functor.map φP.hom).app I :=
    ((cX.functor.functor.map φP.hom).naturality r.hom).symm
  rw [reassoc_of% hx, Units.val_mk0]
  simp only [hI, Linear.comp_smul]

/-- The differential of a three-cochain with values in trivial coefficients. -/
theorem d_three_apply (f : (Fin 3 → G) → Additive kˣ) (a b c d : G) :
    inhomogeneousCochains.d (unitsModule k G) 3 f ![a, b, c, d] =
      f ![b, c, d] - f ![a * b, c, d] + f ![a, b * c, d] - f ![a, b, c * d] + f ![a, b, c] := by
  rw [inhomogeneousCochains.d_hom_apply]
  simp only [Representation.trivial_apply]
  erw [Fin.sum_univ_four]
  have h0 : (fun i : Fin 3 => ![a, b, c, d] i.succ) = ![b, c, d] := by
    funext i; fin_cases i <;> rfl
  have h1 : Fin.contractNth (0 : Fin 4) (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    funext i; fin_cases i <;> rfl
  have h2 : Fin.contractNth (1 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    funext i; fin_cases i <;> rfl
  have h3 : Fin.contractNth (2 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    funext i; fin_cases i <;> rfl
  have h4 : Fin.contractNth (3 : Fin 4) (· * ·) ![a, b, c, d] = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  rw [h0, h1, h2, h3, h4]
  simp [sub_eq_add_neg, add_assoc]

/-- A class whose cocycle is a coboundary is zero. -/
theorem π_eq_zero (z : groupCohomology.cocycles (unitsModule k G) 4) (f : (Fin 3 → G) → Additive kˣ)
    (hz : ∀ g h l n : G, groupCohomology.iCocycles (unitsModule k G) 4 z ![g, h, l, n] =
      f ![h, l, n] - f ![g * h, l, n] + f ![g, h * l, n] - f ![g, h, l * n] + f ![g, h, l]) :
    groupCohomology.π (unitsModule k G) 4 z = 0 := by
  have e : z = groupCohomology.toCocycles (unitsModule k G) 3 4 f := by
    apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles (unitsModule k G) 4)).1
      inferInstance
    funext v
    have hd : groupCohomology.iCocycles (unitsModule k G) 4
        (groupCohomology.toCocycles (unitsModule k G) 3 4 f) =
        inhomogeneousCochains.d (unitsModule k G) 3 f := by
      rw [← groupCohomology.inhomogeneousCochains.d_def]
      exact congrArg (fun F : (groupCohomology.inhomogeneousCochains (unitsModule k G)).X 3 ⟶ _ =>
        F f) (HomologicalComplex.toCycles_i _ 3 4)
    rw [hd, show v = ![v 0, v 1, v 2, v 3] by funext i; fin_cases i <;> rfl, hz, d_three_apply]
  rw [e]
  exact congrArg (fun F : (groupCohomology.inhomogeneousCochains (unitsModule k G)).X 3 ⟶
    groupCohomology (unitsModule k G) 4 => F f) (HomologicalComplex.toCycles_comp_homologyπ _ 3 4)

/-- **A non-example**: when the endomorphisms of the unit of `C` are the scalars, the trivial lift
has no pentagon defect other than `0`. -/
theorem eq_zero_of_isPentagonDefect_trivialLift
    (hend : Function.Surjective (algebraMap k (End (𝟙_ C.carrier))))
    (h1 : 𝟙 (𝟙_ C.carrier) ≠ 0) {x : groupCohomology (unitsModule k G) 4}
    (hx : (brauerPicardPresentation C).IsPentagonDefect (trivialLift C G) x) : x = 0 := by
  obtain ⟨t, a, z, rfl, hind, hpent⟩ := hx
  let R := FinBimodCat.regular C
  let I : R.carrier := 𝟙_ C.carrier
  let τ : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite R R R := fun p => t p
  let β : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m), BimodClass.AssocIso (τ p) (τ p') (τ q) (τ q') := fun p q p' q' => a p q p' q'
  have hI : ∀ f : I ⟶ I, ∃ c : k, f = c • 𝟙 I := fun f => by
    obtain ⟨c, hc⟩ := hend (End.of (f : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier))
    exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩
  have hφ : ∀ {g h m : G} (p : g * h = m),
      Nonempty (((τ p).functor.functor.obj I).obj I ≅ I) := fun p => by
    obtain ⟨e, -⟩ := hind p
    obtain ⟨e', -⟩ := isInduced_trivialLift C G p
    exact ⟨(e I I).symm ≪≫ e' I I ≪≫ (λ_ (𝟙_ C.carrier) :)⟩
  let φ := fun {g h m : G} (p : g * h = m) => (hφ p).some
  have hex : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m), ∃ α : kˣ, ∀ {U V W : R.carrier} (f : U ≅ I) (r : V ≅ I) (s : W ≅ I),
      ((β p q p' q').iso U V W).hom ≫ (biMap (τ q') f (biMap (τ q) r s ≪≫ φ q) ≪≫ φ q').hom =
        (α : k) • (biMap (τ p') (biMap (τ p) f r ≪≫ φ p) s ≪≫ φ p').hom :=
    fun p q p' q' => exists_scalar hI h1 (β p q p' q') (φ p) (φ p') (φ q) (φ q')
  let α := fun g h l : G =>
    (hex (g := g) (h := h) (l := l) rfl rfl rfl (mul_assoc g h l).symm).choose
  have hα : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) {U V W : R.carrier} (f : U ≅ I) (r : V ≅ I) (s : W ≅ I),
      ((β p q p' q').iso U V W).hom ≫ (biMap (τ q') f (biMap (τ q) r s ≪≫ φ q) ≪≫ φ q').hom =
        (α g h l : k) • (biMap (τ p') (biMap (τ p) f r ≪≫ φ p) s ≪≫ φ p').hom := by
    intro g h l gh hl m p q p' q' U V W f r s
    subst p q p'
    exact (hex (g := g) (h := h) (l := l) rfl rfl rfl q').choose_spec f r s
  refine π_eq_zero z (fun v => -Additive.ofMul (α (v 0) (v 1) (v 2))) fun g h l n => ?_
  obtain ⟨gh, p₁⟩ : ∃ x, g * h = x := ⟨_, rfl⟩
  obtain ⟨hl, p₂⟩ : ∃ x, h * l = x := ⟨_, rfl⟩
  obtain ⟨ln, p₃⟩ : ∃ x, l * n = x := ⟨_, rfl⟩
  obtain ⟨ghl, p₄⟩ : ∃ x, gh * l = x := ⟨_, rfl⟩
  obtain ⟨hln, p₆⟩ : ∃ x, hl * n = x := ⟨_, rfl⟩
  obtain ⟨m, p₈⟩ : ∃ x, ghl * n = x := ⟨_, rfl⟩
  have p₅ : g * hl = ghl := by rw [← p₄, ← p₂, ← p₁, mul_assoc]
  have p₇ : h * ln = hln := by rw [← p₆, ← p₃, ← p₂, mul_assoc]
  have p₉ : gh * ln = m := by rw [← p₈, ← p₄, ← p₃, mul_assoc]
  have p₁₀ : g * hln = m := by rw [← p₈, ← p₅, ← p₆, mul_assoc]
  set c : kˣ := Additive.toMul (α := kˣ)
    (groupCohomology.iCocycles (unitsModule k G) 4 z ![g, h, l, n]) with hc
  have key : ((β p₄ p₃ p₈ p₉).iso (((τ p₁).functor.functor.obj I).obj I) I I).hom ≫
      ((β p₁ p₇ p₉ p₁₀).iso I I (((τ p₃).functor.functor.obj I).obj I)).hom =
    (c : k) • (((τ p₈).functor.functor.map ((β p₁ p₂ p₄ p₅).iso I I I).hom).app I ≫
      ((β p₅ p₆ p₈ p₁₀).iso I (((τ p₂).functor.functor.obj I).obj I) I).hom ≫
        ((τ p₁₀).functor.functor.obj I).map ((β p₂ p₃ p₆ p₇).iso I I I).hom) :=
    hpent p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ I I I I
  have hrefl : ∀ t : FinBimodCat.Composite R R R,
      biMap t (Iso.refl I) (Iso.refl I) = Iso.refl _ := fun t => Iso.ext (by simp [biMap])
  let ψ₁ := biMap (τ p₈) (biMap (τ p₄) (φ p₁) (Iso.refl I) ≪≫ φ p₄) (Iso.refl I) ≪≫ φ p₈
  let ψ₅ := biMap (τ p₁₀) (Iso.refl I) (biMap (τ p₇) (Iso.refl I) (φ p₃) ≪≫ φ p₇) ≪≫ φ p₁₀
  have e₁ := hα p₄ p₃ p₈ p₉ (φ p₁) (Iso.refl I) (Iso.refl I)
  have e₂ := hα p₁ p₇ p₉ p₁₀ (Iso.refl I) (Iso.refl I) (φ p₃)
  have e₃ := hα p₁ p₂ p₄ p₅ (Iso.refl I) (Iso.refl I) (Iso.refl I)
  have e₄ := hα p₅ p₆ p₈ p₁₀ (Iso.refl I) (φ p₂) (Iso.refl I)
  have e₅ := hα p₂ p₃ p₆ p₇ (Iso.refl I) (Iso.refl I) (Iso.refl I)
  simp only [hrefl, Iso.refl_trans] at e₁ e₂ e₃ e₄ e₅
  obtain ⟨ha₁₀, hl₁₀, -⟩ := (τ p₁₀).functor.isRightExactBilinear.1 I
  obtain ⟨ha₈, hl₈, -⟩ := (τ p₈).functor.isRightExactBilinear.2 I
  have f₅ : ((τ p₁₀).functor.functor.obj I).map ((β p₂ p₃ p₆ p₇).iso I I I).hom ≫ ψ₅.hom =
      (α h l n : k) •
        (biMap (τ p₁₀) (Iso.refl I) (biMap (τ p₆) (φ p₂) (Iso.refl I) ≪≫ φ p₆) ≪≫ φ p₁₀).hom := by
    have := congrArg (fun t => ((τ p₁₀).functor.functor.obj I).map t ≫ (φ p₁₀).hom) e₅
    simpa [ψ₅, biMap] using this
  have f₃ : ((τ p₈).functor.functor.map ((β p₁ p₂ p₄ p₅).iso I I I).hom).app I ≫
      (biMap (τ p₈) (biMap (τ p₅) (Iso.refl I) (φ p₂) ≪≫ φ p₅) (Iso.refl I) ≪≫ φ p₈).hom =
      (α g h l : k) • ψ₁.hom := by
    have := congrArg
      (fun t => ((τ p₈).functor.functor.flip.obj I).map t ≫ (φ p₈).hom) e₃
    simp only [Functor.map_smul] at this
    simpa [ψ₁, biMap] using this
  have hL : (((β p₄ p₃ p₈ p₉).iso (((τ p₁).functor.functor.obj I).obj I) I I).hom ≫
      ((β p₁ p₇ p₉ p₁₀).iso I I (((τ p₃).functor.functor.obj I).obj I)).hom) ≫ ψ₅.hom =
      ((α g h ln * α gh l n : kˣ) : k) • ψ₁.hom := by
    rw [Category.assoc, show _ ≫ ψ₅.hom = _ from e₂, Linear.comp_smul,
      show _ ≫ (biMap (τ p₉) (φ p₁) (φ p₃) ≪≫ φ p₉).hom = _ from e₁, smul_smul, Units.val_mul]
  have hR : (((τ p₈).functor.functor.map ((β p₁ p₂ p₄ p₅).iso I I I).hom).app I ≫
      ((β p₅ p₆ p₈ p₁₀).iso I (((τ p₂).functor.functor.obj I).obj I) I).hom ≫
        ((τ p₁₀).functor.functor.obj I).map ((β p₂ p₃ p₆ p₇).iso I I I).hom) ≫ ψ₅.hom =
      ((α h l n * α g hl n * α g h l : kˣ) : k) • ψ₁.hom := by
    simp only [Category.assoc, f₅, Linear.comp_smul]
    rw [show _ ≫ (biMap (τ p₁₀) (Iso.refl I) _ ≪≫ φ p₁₀).hom = _ from e₄, Linear.comp_smul,
      f₃, smul_smul, smul_smul, Units.val_mul, Units.val_mul, mul_assoc]
  have hz : α g h ln * α gh l n = c * (α h l n * α g hl n * α g h l) := by
    have h2 := congrArg (fun t => ψ₁.inv ≫ t ≫ ψ₅.hom) key
    simp only [Linear.smul_comp, hL, hR, Linear.comp_smul, smul_smul, Iso.inv_hom_id] at h2
    exact Units.ext (by rw [Units.val_mul c]; exact smul_left_injective k h1 h2)
  subst p₁ p₂ p₃
  simp only [Matrix.cons_val]
  apply Additive.toMul.injective
  simp only [sub_eq_add_neg, toMul_add, toMul_neg, toMul_ofMul, neg_neg]
  refine hc.symm.trans ((eq_mul_inv_of_mul_eq hz.symm).trans ?_)
  simp only [mul_inv]
  ac_rfl

end Unique

section Fusion

variable {K : Type u} [Field K] [IsAlgClosed K] {D : FinTensorCat.{u, u, u + 1} K}
  [IsFusion K D.carrier] {P : Type*} [Category P] [MonoidalCategory P]

/-- For a fusion category over an algebraically closed field every presentation has scalar
automorphisms. -/
theorem hasScalarAutomorphisms_fusion (S : BrauerPicardPresentation K D P) :
    S.HasScalarAutomorphisms :=
  have := IsFusion.simple_unit K D.carrier
  S.hasScalarAutomorphisms

/-- **The defect is an invariant of the lift**: for a fusion category over an algebraically closed
field a lift has exactly one pentagon defect, whatever the choices. -/
theorem existsUnique_defect [IsCategoricalGroup P] {H : Type u} [Group H] (S : BrauerPicardPresentation K D P)
    (T : MonoidalFunctor (Discrete H) P) : ∃! x, S.IsPentagonDefect T x :=
  have := IsFusion.simple_unit K D.carrier
  S.existsUnique_isPentagonDefect T

/-- The units of an algebraically closed field, modulo powers by the order of a cyclic group, are
trivial, and this quotient is the fourth cohomology. -/
theorem eq_zero_of_isCyclic {H : Type u} [CommGroup H] [Finite H] [IsCyclic H]
    (x : groupCohomology (unitsModule K H) 4) : x = 0 := by
  have := Fintype.ofFinite H
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := H)
  have h4 : Even 4 := by decide
  let A := unitsModule K H
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective
    ((Rep.FiniteCyclicGroup.normHomCompSub A g).homologyπ)).1 inferInstance
      ((Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg 4 h4).hom x)
  let y' : LinearMap.ker (A.applyAsHom g - 𝟙 A).hom.toLinearMap :=
    (Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatCyclesIso.hom y
  have hx : Rep.FiniteCyclicGroup.groupCohomologyπEven A g hg 4 h4 y' = x := by
    change (Rep.FiniteCyclicGroup.groupCohomologyIsoEven A g hg 4 h4).inv
      ((Rep.FiniteCyclicGroup.normHomCompSub A g).homologyπ
        ((Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatCyclesIso.inv
          ((Rep.FiniteCyclicGroup.normHomCompSub A g).moduleCatCyclesIso.hom y))) = x
    rw [Iso.hom_inv_id_apply, hy, Iso.hom_inv_id_apply]
  refine hx.symm.trans
    ((Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A g hg 4 h4 y').2 ?_)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul (α := Kˣ) y'.1 : Kˣ) : K)
    (Nat.card_pos (α := H))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Additive.toMul (α := Kˣ) y'.1).ne_zero (ha.symm.trans (zero_pow Nat.card_pos.ne'))
  refine ⟨Additive.ofMul (Units.mk0 a ha0), ?_⟩
  have hn : (∑ _h : H, Additive.ofMul (Units.mk0 a ha0)) = (y'.1 : Additive Kˣ) := by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← ofMul_pow]
    exact congrArg Additive.ofMul (Units.ext ha)
  exact (LinearMap.sum_apply Finset.univ (fun h : H => A.ρ h) _).trans hn

/-- **The fourth obstruction of a cyclic group vanishes**: over an algebraically closed field the
only pentagon defect of a lift of a finite cyclic group is zero. -/
theorem isPentagonDefect_iff_of_isCyclic [IsCategoricalGroup P] {H : Type u} [CommGroup H]
    [Finite H] [IsCyclic H] (S : BrauerPicardPresentation K D P)
    (T : MonoidalFunctor (Discrete H) P) (x : groupCohomology (unitsModule K H) 4) :
    S.IsPentagonDefect T x ↔ x = 0 := by
  obtain ⟨y, hy, -⟩ := existsUnique_defect S T
  exact ⟨fun _ => eq_zero_of_isCyclic x,
    fun hx => hx.trans (eq_zero_of_isCyclic y).symm ▸ hy⟩

/-- The pentagon of an extension makes the defect of its lift zero. -/
theorem isPentagonDefect_of_realisation [IsCategoricalGroup P] {H : Type u} [Group H]
    {S : BrauerPicardPresentation K D P} {T : MonoidalFunctor (Discrete H) P}
    {E : GradedExtension D H} (R : E.Realisation S T) (x : groupCohomology (unitsModule K H) 4) :
    S.IsPentagonDefect T x ↔ x = 0 := by
  obtain ⟨y, -, hu⟩ := existsUnique_defect S T
  exact ⟨fun hx => (hu x hx).trans (hu 0 R.isPentagonDefect_zero).symm,
    fun hx => hx ▸ R.isPentagonDefect_zero⟩

/-- Over an algebraically closed field every lift of a finite cyclic group is that of an extension,
there being no obstruction. -/
theorem exists_realisation_of_isCyclic [IsCategoricalGroup P] {H : Type u} [CommGroup H] [Finite H]
    [IsCyclic H] (S : BrauerPicardPresentation K D P) (T : MonoidalFunctor (Discrete H) P) :
    ∃ E : GradedExtension D H, Nonempty (E.Realisation S T) :=
  exists_realisation_of_isPentagonDefect_zero ‹IsFusion K D.carrier›
    ((isPentagonDefect_iff_of_isCyclic S T 0).2 rfl)

end Fusion

section Examples

/-- The zero category with its only monoidal structure. -/
@[implicit_reducible]
def zeroMonoidal : MonoidalCategory (ZeroCat.{u, u + 1}) :=
  let S : MonoidalCategoryStruct (ZeroCat.{u, u + 1}) :=
    { tensorObj := fun _ _ => default
      whiskerLeft := fun _ _ _ _ => PUnit.unit
      whiskerRight := fun _ _ => PUnit.unit
      tensorUnit := default
      associator := fun _ _ _ => eqToIso (Subsingleton.elim _ _)
      leftUnitor := fun _ => eqToIso (Subsingleton.elim _ _)
      rightUnitor := fun _ => eqToIso (Subsingleton.elim _ _) }
  { S with
    tensorHom_def := fun _ _ => Subsingleton.elim _ _
    id_tensorHom_id := fun _ _ => Subsingleton.elim _ _
    tensorHom_comp_tensorHom := fun _ _ _ _ => Subsingleton.elim _ _
    whiskerLeft_id := fun _ _ => Subsingleton.elim _ _
    id_whiskerRight := fun _ _ => Subsingleton.elim _ _
    associator_naturality := fun _ _ _ => Subsingleton.elim _ _
    leftUnitor_naturality := fun _ => Subsingleton.elim _ _
    rightUnitor_naturality := fun _ => Subsingleton.elim _ _
    pentagon := fun _ _ _ _ => Subsingleton.elim _ _
    triangle := fun _ _ => Subsingleton.elim _ _ }

variable (k) in
/-- The zero tensor category, whose unit is not simple. -/
def zeroTensor : FinTensorCat.{u, u, u + 1} k :=
  letI := zeroMonoidal.{u}
  { carrier := ZeroCat.{u, u + 1}
    isFiniteAbelian := ZeroCat.isFiniteAbelian k
    tensor_bilinear := ⟨fun _ => isRightExactLinear_toZeroCat _, fun _ => isRightExactLinear_toZeroCat _⟩
    rigid :=
      haveI hp : ∀ _X _Y : ZeroCat.{u, u + 1}, ExactPairing _X _Y := fun _ _ =>
        { coevaluation' := PUnit.unit
          evaluation' := PUnit.unit
          coevaluation_evaluation' := Subsingleton.elim _ _
          evaluation_coevaluation' := Subsingleton.elim _ _ }
      ⟨{ toRightRigidCategory := { rightDual := fun X => { rightDual := X, exact := hp X X } }
         toLeftRigidCategory := { leftDual := fun X => { leftDual := X, exact := hp X X } } }⟩ }

open Classical in
/-- **An example**: over the complex numbers every presentation for graded vector spaces has
scalar automorphisms. -/
theorem hasScalarAutomorphisms_vecG :
    (brauerPicardPresentation (FinTensorCat.vecG ℂ
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))).HasScalarAutomorphisms :=
  haveI : IsFusion ℂ (FinTensorCat.vecG ℂ
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)).carrier := VecG.isFusion
  haveI := IsFusion.simple_unit ℂ (FinTensorCat.vecG ℂ
      (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)).carrier
  BrauerPicardPresentation.hasScalarAutomorphisms _

/-- **A non-example**: for the zero category the scalar of an automorphism is not unique. -/
theorem not_hasScalarAutomorphisms_zeroTensor :
    ¬ (brauerPicardPresentation (zeroTensor ℚ)).HasScalarAutomorphisms := by
  intro h
  let X : (EquivClassCat.invertible (zeroTensor ℚ)).FullSubcategory := 𝟙_ _
  obtain ⟨a, -, ha⟩ := h (X := X) (Y := X) (𝟙 X) (Iso.refl _)
  have hs : ∀ b : ℚˣ, b = a := fun b => ha b fun m => @Subsingleton.elim _
    (ZeroCat.subsingleton_hom _ _) _ _
  exact absurd ((hs 1).trans (hs (-1)).symm) (by decide)

/-- The signs of the cup product of four copies of the generator. -/
def signs (v : Fin 4 → Multiplicative (ZMod 2)) : ℤˣ :=
  if ∀ i, v i ≠ 1 then -1 else 1

/-- The signs, as a cochain with values in the rational units. -/
def signPower (v : Fin 4 → Multiplicative (ZMod 2)) : Additive ℚˣ :=
  Additive.ofMul (Units.map (Int.castRingHom ℚ).toMonoidHom (signs v))

theorem neg_signPower (v : Fin 4 → Multiplicative (ZMod 2)) : -signPower v = signPower v := by
  rw [signPower, ← ofMul_inv, ← map_inv, Int.units_inv_eq_self]

/-- The cochain of signs is a cocycle. -/
theorem signPower_cocycle :
    inhomogeneousCochains.d (unitsModule ℚ (Multiplicative (ZMod 2))) 4 signPower = 0 := by
  funext v
  rw [inhomogeneousCochains.d_hom_apply]
  simp only [Representation.trivial_apply]
  erw [Fin.sum_univ_five]
  have hprod : signs (fun i => v i.succ) * (signs (Fin.contractNth 0 (· * ·) v) *
      signs (Fin.contractNth 1 (· * ·) v) * signs (Fin.contractNth 2 (· * ·) v) *
      signs (Fin.contractNth 3 (· * ·) v) * signs (Fin.contractNth 4 (· * ·) v)) = 1 := by
    revert v
    decide
  have key := congrArg (fun x => Additive.ofMul (Units.map (Int.castRingHom ℚ).toMonoidHom x)) hprod
  simp only [map_mul, map_one, ofMul_mul, ofMul_one] at key
  change signPower (fun i => v i.succ) + (signPower (Fin.contractNth 0 (· * ·) v) +
      signPower (Fin.contractNth 1 (· * ·) v) + signPower (Fin.contractNth 2 (· * ·) v) +
      signPower (Fin.contractNth 3 (· * ·) v) + signPower (Fin.contractNth 4 (· * ·) v)) = 0 at key
  change _ = (0 : Additive ℚˣ)
  simpa [pow_succ, neg_signPower] using key

/-- The sum over the pairs `(a, b)` of the values at `(1, a, 1, b)` of a coboundary is even. -/
theorem signPower_class_ne_zero :
    groupCohomology.π (unitsModule ℚ (Multiplicative (ZMod 2))) 4
      (groupCohomology.cocyclesMk signPower signPower_cocycle) ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ : ∃ f, groupCohomology.toCocycles (unitsModule ℚ (Multiplicative (ZMod 2))) 3 4 f =
      groupCohomology.cocyclesMk signPower signPower_cocycle :=
    (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ (HomologicalComplex.toCycles_comp_homologyπ _ 3 4))
      (HomologicalComplex.homologyIsCokernel _ 3 4 (by simp))) _ h
  have h1 := congrArg (groupCohomology.iCocycles (unitsModule ℚ (Multiplicative (ZMod 2))) 4) hf
  rw [groupCohomology.iCocycles_mk] at h1
  change ((groupCohomology.toCocycles _ 3 4) ≫ groupCohomology.iCocycles _ 4) f = _ at h1
  rw [HomologicalComplex.toCycles_i, groupCohomology.inhomogeneousCochains.d_def] at h1
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  let T := fun a b => ((Additive.toMul (α := ℚˣ)
    (inhomogeneousCochains.d (unitsModule ℚ (Multiplicative (ZMod 2))) 3 f ![g, a, g, b])) : ℚ)
  have hsq : ∃ q : ℚ, T 1 1 * T 1 g * T g 1 * T g g = q ^ 2 := by
    refine ⟨((Additive.toMul (α := ℚˣ) (f ![g, 1, g] + f ![g, g, g]) : ℚˣ) : ℚ), ?_⟩
    simp only [T]
    erw [d_three_apply f g 1 g 1, d_three_apply f g 1 g g, d_three_apply f g g g 1,
      d_three_apply f g g g g]
    simp only [show g * g = 1 by decide, one_mul, mul_one, toMul_add, toMul_sub, Units.val_mul,
      Units.val_div_eq_div_val]
    field_simp
  have hneg : T 1 1 * T 1 g * T g 1 * T g g = -1 := by
    simp [T, h1, signPower, show signs ![g, 1, g, 1] = 1 by decide,
      show signs ![g, 1, g, g] = 1 by decide, show signs ![g, g, g, 1] = 1 by decide,
      show signs ![g, g, g, g] = -1 by decide]
  obtain ⟨q, hq⟩ := hsq
  nlinarith [sq_nonneg q]

open Classical in
/-- **A non-example**: the fourth power of the sign of the group of order two is not a pentagon
defect of the trivial lift over the rationals. -/
theorem not_isPentagonDefect_signPower :
    let C := FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ)
    ¬ (brauerPicardPresentation C).IsPentagonDefect (trivialLift C (Multiplicative (ZMod 2)))
      (groupCohomology.π (unitsModule ℚ (Multiplicative (ZMod 2))) 4
        (groupCohomology.cocyclesMk signPower signPower_cocycle)) := by
  intro C h
  have : IsFusion ℚ C.carrier := VecG.isFusion
  exact signPower_class_ne_zero (eq_zero_of_isPentagonDefect_trivialLift
    (IsFusion.unit_end (k := ℚ) (C := C.carrier)).2
    (id_ne_zero_of_bijective_algebraMap (IsFusion.unit_end (k := ℚ) (C := C.carrier))) h)

/-- **A value**: the lift that twists the product by the carry has as its only pentagon defect the
class of `2 ^ (carry (l, n) carry (g, h))`, which is not zero and is not its own opposite. -/
theorem isPentagonDefect_cyclicLift_iff
    (x : groupCohomology (unitsModule (ZMod 7) CyclicLift.G) 4) :
    (brauerPicardPresentation CyclicLift.lines).IsPentagonDefect CyclicLift.lift x ↔
      x = CyclicLift.carryClass := by
  constructor
  · rintro ⟨t, a, z, rfl, ht, hz⟩
    let z₁ : CyclicLift.G → CyclicLift.G → CyclicLift.G → CyclicLift.G → (ZMod 7)ˣ := fun g h l n =>
      Additive.toMul (α := (ZMod 7)ˣ)
        (groupCohomology.iCocycles (unitsModule (ZMod 7) CyclicLift.G) 4 z ![g, h, l, n])
    obtain ⟨β, hβ⟩ := CyclicLift.exists_eq_mul_differential (t := @t) (a := @a) (z := z₁) ht hz
    rw [CyclicLift.carryClass, ← sub_eq_zero, ← map_sub]
    refine π_eq_zero _ (fun v => Additive.ofMul (β (v 0) (v 1) (v 2))) fun g h l n => ?_
    rw [map_sub, groupCohomology.iCocycles_mk]
    apply Additive.toMul.injective
    change z₁ g h l n / CyclicLift.factor g h l n =
      β h l n / β (g * h) l n * β g (h * l) n / β g h (l * n) * β g h l
    have e := hβ g h l n
    apply Units.ext
    have e' := congrArg Units.val e
    simp only [Units.val_mul, Units.val_div_eq_div_val] at e' ⊢
    field_simp
    linear_combination e'
  · rintro rfl
    refine ⟨@CyclicLift.twists, @CyclicLift.assocs, _, rfl, CyclicLift.isInduced_lift,
      fun p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => ?_⟩
    rw [groupCohomology.iCocycles_mk]
    exact CyclicLift.isPentagonScalar p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s

/-- **A non-example**: the trivial lift to the same category does not have that class as pentagon
defect, although some composites of the regular bimodule category fail the pentagon by it. -/
theorem not_isPentagonDefect_carryClass :
    ¬ (brauerPicardPresentation CyclicLift.lines).IsPentagonDefect
      (trivialLift CyclicLift.lines CyclicLift.G) CyclicLift.carryClass := fun h =>
  have : IsFusion (ZMod 7) CyclicLift.lines.carrier := VecG.isFusion
  CyclicLift.π_carryCochain_ne_zero (eq_zero_of_isPentagonDefect_trivialLift
    (IsFusion.unit_end (k := ZMod 7) (C := CyclicLift.lines.carrier)).2
    (id_ne_zero_of_bijective_algebraMap
      (IsFusion.unit_end (k := ZMod 7) (C := CyclicLift.lines.carrier))) h)

end Examples

end TensorCat.PentagonDefectSanity

end
