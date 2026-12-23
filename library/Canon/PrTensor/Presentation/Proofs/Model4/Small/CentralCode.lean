import Canon.PrTensor.Presentation.Proofs.Model4.Small.CentralAgreement
import Canon.PrTensor.Presentation.Proofs.Model4.Small.CodeEquivalence

/-!
# Codes of central algebras

A code of a central algebra on codes of its two braided categories is a monoidal code of the
compact objects of its tensor category with the values, constraints and half-braidings of the
central functor. Every multifusion central algebra of multifusion categories realises a code, and
two which realise one code are equivalent compatibly with the central functors.

## Main definitions

* `BraidedDualizability.BrTensModel.Small.CentCode`, `CentCode.Realises`

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_realises`
* `BraidedDualizability.BrTensModel.Small.exists_equivalence_of_realises`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace BraidedDualizability.BrTensModel.Small

attribute [local instance] Cardinal.fact_isRegular_aleph0

open PrTensor

/-- A code of a central algebra over a small monoidal category of pairs. -/
structure CentCode (k : Type u) [Field k] (P : Type u) [SmallCategory P] [MonoidalCategory P] :
    Type u where
  /-- The code of the tensor category. -/
  alg : MonCode k
  /-- The values of the central functor. -/
  value : P ⥤ alg.Obj
  /-- The tensor constraint. -/
  tensor (p q : P) : value.obj p ⊗ value.obj q ⟶ value.obj (p ⊗ q)
  /-- The unit constraint. -/
  unit : 𝟙_ alg.Obj ⟶ value.obj (𝟙_ P)
  /-- The half-braidings. -/
  cross (p : P) (x : alg.Obj) : value.obj p ⊗ x ⟶ x ⊗ value.obj p

variable {k : Type u} [Field k] {A B : BrTensCat k} {P : Type u} [SmallCategory P]
  [MonoidalCategory P]

/-- A central algebra realises a code over a functor to pairs. -/
def CentCode.Realises (s : CentCode k P) (jP : P ⥤ A.carrier × B.bop.carrier) [jP.Monoidal]
    (C : CentralAlg A B) : Prop :=
  ∃ (j : s.alg.Obj ⥤ C.carrier) (_ : j.Monoidal), j.Additive ∧ j.Linear k ∧ IsCompactDense j ∧
    ∃ θ : (p : P) → ((C.functor.obj (jP.obj p)).1 ≅ j.obj (s.value.obj p)),
      (∀ {p q} (f : p ⟶ q), (C.functor.map (jP.map f)).f ≫ (θ q).hom =
          (θ p).hom ≫ j.map (s.value.map f)) ∧
      (∀ p q, ((θ p).hom ⊗ₘ (θ q).hom) ≫ μ j _ _ ≫ j.map (s.tensor p q) =
          (μ C.functor (jP.obj p) (jP.obj q)).f ≫ (C.functor.map (μ jP p q)).f ≫
            (θ (p ⊗ q)).hom) ∧
      (ε j ≫ j.map s.unit = (ε C.functor).f ≫ (C.functor.map (ε jP)).f ≫ (θ (𝟙_ P)).hom) ∧
      ∀ p x, (θ p).hom ▷ j.obj x ≫ μ j _ _ ≫ j.map (s.cross p x) =
        ((C.functor.obj (jP.obj p)).2.β (j.obj x)).hom ≫ j.obj x ◁ (θ p).hom ≫ μ j _ _

/-- A multifusion central algebra of multifusion categories realises a code. -/
theorem exists_realises (C : CentralAlg A B) (hC : IsPrMultifusion k C.carrier)
    (hA : IsPrMultifusion k A.carrier) (hB : IsPrMultifusion k B.bop.carrier)
    (jP : P ⥤ A.carrier × B.bop.carrier) [jP.Monoidal]
    (h₁ : ∀ p, IsFinitelyPresentable.{u} (jP.obj p).1)
    (h₂ : ∀ p, IsFinitelyPresentable.{u} (jP.obj p).2) :
    ∃ s : CentCode k P, s.Realises jP C := by
  have hs : IsFiniteSemisimple k C.carrier :=
    Closure.isFiniteSemisimple_of_isPrMultifusion C.toTensCat hC
  have : (isCardinalPresentable C.carrier Cardinal.aleph0.{u}).IsMonoidal :=
    isMonoidal_compacts C.toTensCat hC
  obtain ⟨r, hr⟩ := exists_cover_compacts k hs
  have := finite_hom_compacts k hs
  obtain ⟨c, G, _, _, _, _⟩ := BrTensModel.exists_monCode k r hr
  let j : c.Obj ⥤ C.carrier := G ⋙ (isCardinalPresentable C.carrier Cardinal.aleph0.{u}).ι
  have hj : IsCompactDense j := isCompactDense_comp_ι k hs G
  have := hj.full
  have := hj.faithful
  let F : P ⥤ C.carrier := jP ⋙ C.functor ⋙ Center.forget C.carrier
  let L : P ⥤ Compacts C.carrier := ObjectProperty.lift _ F fun p ↦
    isFinitelyPresentable_centralValue C hC hA hB (jP.obj p) (h₁ p) (h₂ p)
  let θ : F ≅ (L ⋙ G.inv) ⋙ j :=
    (ObjectProperty.liftCompιIso _ F _).symm ≪≫
      Functor.isoWhiskerRight (L.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft L
        G.asEquivalence.counitIso.symm ≪≫ (Functor.associator _ _ _).symm)
        (isCardinalPresentable C.carrier Cardinal.aleph0.{u}).ι ≪≫
      Functor.associator _ _ _
  let s : CentCode k P :=
    { alg := c
      value := L ⋙ G.inv
      tensor := fun p q ↦ j.preimage (δ j _ _ ≫ ((θ.inv.app p) ⊗ₘ (θ.inv.app q)) ≫
        (μ C.functor (jP.obj p) (jP.obj q)).f ≫ (C.functor.map (μ jP p q)).f ≫
          θ.hom.app (p ⊗ q))
      unit := j.preimage (η j ≫ (ε C.functor).f ≫ (C.functor.map (ε jP)).f ≫ θ.hom.app (𝟙_ P))
      cross := fun p x ↦ j.preimage (δ j _ _ ≫ θ.inv.app p ▷ j.obj x ≫
        ((C.functor.obj (jP.obj p)).2.β (j.obj x)).hom ≫ j.obj x ◁ θ.hom.app p ≫ μ j _ _) }
  refine ⟨s, j, inferInstance, inferInstance, inferInstance, hj, fun p ↦ θ.app p,
    fun f ↦ θ.hom.naturality f, fun p q ↦ ?_, ?_, fun p x ↦ ?_⟩
  · change (θ.hom.app p ⊗ₘ θ.hom.app q) ≫ _ ≫ j.map (j.preimage _) = _
    rw [Functor.map_preimage, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app, id_tensorHom_id]
    exact Category.id_comp _
  · change _ ≫ j.map (j.preimage _) = _
    rw [Functor.map_preimage, Functor.Monoidal.ε_η_assoc]
    rfl
  · change θ.hom.app p ▷ _ ≫ _ ≫ j.map (j.preimage _) = _
    rw [Functor.map_preimage, Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc,
      Iso.hom_inv_id_app, id_whiskerRight]
    exact Category.id_comp _

variable {a b : Type u} [SmallCategory a] [SmallCategory b] [MonoidalCategory a]
  [MonoidalCategory b]

-- Rewriting matches objects under the forgetful functor of the centre only up to unfolding.
set_option backward.isDefEq.respectTransparency false in
/-- Two central algebras which realise one code over compact dense subcategories are monoidally
equivalent, compatibly with the central functors and their half-braidings. -/
theorem exists_equivalence_of_realises (jA : a ⥤ A.carrier) (jB : b ⥤ B.bop.carrier)
    [jA.Monoidal] [jB.Monoidal] (hjA : IsCompactDense jA) (hjB : IsCompactDense jB)
    (s : CentCode k (a × b)) (C C₀ : CentralAlg A B) (h : s.Realises (jA.prod jB) C)
    (h₀ : s.Realises (jA.prod jB) C₀) :
    ∃ (Φ : C.carrier ⥤ C₀.carrier) (_ : Φ.Monoidal)
      (φ : (C.functor ⋙ Center.forget C.carrier) ⋙ Φ ≅ C₀.functor ⋙ Center.forget C₀.carrier),
      Φ.IsEquivalence ∧ IsCocontinuousLinear k Φ ∧
      (∀ p q, μ Φ (C.functor.obj p).1 (C.functor.obj q).1 ≫ Φ.map (μ C.functor p q).f ≫
          φ.hom.app (p ⊗ q) = (φ.hom.app p ⊗ₘ φ.hom.app q) ≫ (μ C₀.functor p q).f) ∧
      (ε Φ ≫ Φ.map (ε C.functor).f ≫ φ.hom.app (𝟙_ _) = (ε C₀.functor).f) ∧
      ∀ p c, φ.hom.app p ▷ Φ.obj c ≫ ((C₀.functor.obj p).2.β (Φ.obj c)).hom =
        μ Φ (C.functor.obj p).1 c ≫ Φ.map ((C.functor.obj p).2.β c).hom ≫
          δ Φ c (C.functor.obj p).1 ≫ Φ.obj c ◁ φ.hom.app p := by
  obtain ⟨j, _, _, _, hj, θ, hθn, hθμ, hθε, hθβ⟩ := h
  obtain ⟨i, _, _, _, hi, σ, hσn, hσμ, hσε, hσβ⟩ := h₀
  obtain ⟨Φ, mΦ, ι, hΦe, hΦ, hι⟩ :=
    exists_monoidal_equivalence C.toTensCat C₀.toTensCat j i hj hi
  have := C₀.toTensCat.isPrTensor.locallyPresentable
  let F : A.carrier × B.bop.carrier ⥤ C₀.carrier :=
    (C.functor ⋙ Center.forget C.carrier) ⋙ Φ
  let F₀ : A.carrier × B.bop.carrier ⥤ C₀.carrier := C₀.functor ⋙ Center.forget C₀.carrier
  let φ₀ (p : a × b) : F.obj ((jA.prod jB).obj p) ≅ F₀.obj ((jA.prod jB).obj p) :=
    Φ.mapIso (θ p) ≪≫ ι.app (s.value.obj p) ≪≫ (σ p).symm
  have hφ₀ {p q : a × b} (f : p ⟶ q) :
      F.map ((jA.prod jB).map f) ≫ (φ₀ q).hom = (φ₀ p).hom ≫ F₀.map ((jA.prod jB).map f) := by
    change Φ.map (C.functor.map ((jA.prod jB).map f)).f ≫ Φ.map (θ q).hom ≫ ι.hom.app _ ≫
        (σ q).inv =
      (Φ.map (θ p).hom ≫ ι.hom.app _ ≫ (σ p).inv) ≫ (C₀.functor.map ((jA.prod jB).map f)).f
    have n := ι.hom.naturality (s.value.map f)
    dsimp only [Functor.comp_map, Functor.comp_obj] at n
    rw [← Φ.map_comp_assoc, hθn, Φ.map_comp_assoc, reassoc_of% n]
    simp only [Category.assoc]
    congr 2
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((σ p).inv_hom_id_assoc (i.map (s.value.map f))).symm.trans
      (congrArg ((σ p).inv ≫ ·) (hσn f).symm)
  have hF : IsCocontinuousBilinear k (Functor.curry.obj F) :=
    (TensDual.isCocontinuousBilinear_comp C.isCocontinuousBilinear hΦ).of_iso
      (NatIso.ofComponents (fun x ↦ Iso.refl _)
        (fun f ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
  obtain ⟨γ, hγ⟩ := (isCocontDense_of_isCompactDense (k := k) hjA).exists_natIso₂
    (isCocontDense_of_isCompactDense hjB) hF C₀.isCocontinuousBilinear
    (fun x y ↦ φ₀ (x, y))
    (fun {x x'} f y ↦ by
      have e : (jA.prod jB).map (Prod.mkHom f (𝟙 y)) = Prod.mkHom (jA.map f) (𝟙 (jB.obj y)) :=
        Prod.ext rfl (jB.map_id y)
      have h := hφ₀ (Prod.mkHom f (𝟙 y))
      rw [e] at h
      exact h)
    (fun x {y y'} g ↦ by
      have e : (jA.prod jB).map (Prod.mkHom (𝟙 x) g) = Prod.mkHom (𝟙 (jA.obj x)) (jB.map g) :=
        Prod.ext (jA.map_id x) rfl
      have h := hφ₀ (Prod.mkHom (𝟙 x) g)
      rw [e] at h
      exact h)
  let φ : F ≅ F₀ := (Functor.currying.fullyFaithfulInverse).preimageIso γ
  have hφ (p : a × b) : φ.hom.app ((jA.prod jB).obj p) = (φ₀ p).hom := by
    refine Eq.trans ?_ (hγ p.1 p.2)
    change φ.hom.app (jA.obj p.1, jB.obj p.2) = _
    have e := congrArg (fun t => (t.hom.app (jA.obj p.1)).app (jB.obj p.2))
      ((Functor.currying.fullyFaithfulInverse).isoEquiv.right_inv γ)
    exact e
  have hιμ (x y : s.alg.Obj) : μ Φ (j.obj x) (j.obj y) ≫ Φ.map (μ j x y) ≫
      ι.hom.app (x ⊗ y) = (ι.hom.app x ⊗ₘ ι.hom.app y) ≫ μ i x y :=
    (Category.assoc _ _ _).symm.trans (hι.tensor x y)
  have hφn {p q : A.carrier × B.bop.carrier} (f : p ⟶ q) :
      Φ.map (C.functor.map f).f ≫ φ.hom.app q = φ.hom.app p ≫ (C₀.functor.map f).f :=
    φ.hom.naturality f
  have hL := C₀.toTensCat.isPrTensor.preservesColimits_tensorLeft
  have hR := C₀.toTensCat.isPrTensor.preservesColimits_tensorRight
  have h₂ (x) : PreservesColimitsOfSize.{u, u} ((Functor.curry.obj F).obj x) := (hF.1 x).2.2
  have h₁ (y) : PreservesColimitsOfSize.{u, u} ((Functor.curry.obj F).flip.obj y) := (hF.2 y).2.2
  refine ⟨Φ, mΦ, φ, hΦe, hΦ, ?_, ?_, ?_⟩
  · intro p q
    let : F.LaxMonoidal :=
      inferInstanceAs ((C.functor ⋙ Center.forget C.carrier) ⋙ Φ).LaxMonoidal
    let : F₀.LaxMonoidal :=
      inferInstanceAs (C₀.functor ⋙ Center.forget C₀.carrier).LaxMonoidal
    have e (p q : A.carrier × B.bop.carrier) :
        μ F p q = μ Φ _ _ ≫ Φ.map (μ C.functor p q).f := by
      change _ ≫ Φ.map (𝟙 _ ≫ _) = _
      exact congrArg (fun t ↦ _ ≫ Φ.map t) (Category.id_comp _)
    have e₀ (p q : A.carrier × B.bop.carrier) : μ F₀ p q = (μ C₀.functor p q).f :=
      Category.id_comp _
    have key (t t' : a × b) : μ F ((jA.prod jB).obj t) ((jA.prod jB).obj t') ≫
          φ.hom.app ((jA.prod jB).obj t ⊗ (jA.prod jB).obj t') =
        (φ.hom.app ((jA.prod jB).obj t) ⊗ₘ φ.hom.app ((jA.prod jB).obj t')) ≫
          μ F₀ ((jA.prod jB).obj t) ((jA.prod jB).obj t') := by
      have : IsIso (C₀.functor.map (μ (jA.prod jB) t t')).f :=
        inferInstanceAs (IsIso ((C₀.functor ⋙ Center.forget C₀.carrier).map _))
      rw [e, e₀, ← cancel_mono (C₀.functor.map (μ (jA.prod jB) t t')).f]
      simp only [Category.assoc]
      rw [← hφn, hφ, hφ, hφ, ← cancel_mono (σ (t ⊗ t')).hom]
      simp only [φ₀, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
      rw [← hσμ, tensorHom_comp_tensorHom_assoc]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← tensorHom_comp_tensorHom_assoc, ← reassoc_of% hιμ, ← Φ.map_comp_assoc,
        ← Φ.map_comp_assoc, Category.assoc, ← hθμ, Φ.map_comp_assoc, Φ.map_comp_assoc,
        ← μ_natural_assoc]
      have n := ι.hom.naturality (s.tensor t t')
      dsimp only [Functor.comp_map] at n
      rw [n]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e p q).symm).trans
      ((tensor_of_generators hjA hjB hL hR h₂ h₁ φ.hom
        (fun x y x' y' ↦ key (x, y) (x', y')) p q).trans (congrArg (_ ≫ ·) (e₀ p q))))
  · have : IsIso (C₀.functor.map (ε (jA.prod jB))).f :=
      inferInstanceAs (IsIso ((C₀.functor ⋙ Center.forget C₀.carrier).map _))
    rw [← cancel_mono (C₀.functor.map (ε (jA.prod jB))).f]
    simp only [Category.assoc]
    rw [← hφn, hφ, ← cancel_mono (σ (𝟙_ _)).hom]
    simp only [φ₀, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
    rw [← hσε, Iso.inv_hom_id, Category.comp_id, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc,
      Category.assoc, ← hθε, Φ.map_comp_assoc]
    have hιε : ε Φ ≫ Φ.map (ε j) ≫ ι.hom.app (𝟙_ s.alg.Obj) = ε i :=
      (Category.assoc _ _ _).symm.trans hι.unit
    have n := ι.hom.naturality s.unit
    dsimp only [Functor.comp_map] at n
    rw [n, reassoc_of% hιε]
  · intro p c
    have base (t : a × b) (x : s.alg.Obj) :
        φ.hom.app ((jA.prod jB).obj t) ▷ Φ.obj (j.obj x) ≫
            ((C₀.functor.obj ((jA.prod jB).obj t)).2.β (Φ.obj (j.obj x))).hom =
          μ Φ (C.functor.obj ((jA.prod jB).obj t)).1 (j.obj x) ≫
            Φ.map ((C.functor.obj ((jA.prod jB).obj t)).2.β (j.obj x)).hom ≫
              δ Φ (j.obj x) (C.functor.obj ((jA.prod jB).obj t)).1 ≫
                Φ.obj (j.obj x) ◁ φ.hom.app ((jA.prod jB).obj t) := by
      have hθ' : ((C.functor.obj ((jA.prod jB).obj t)).2.β (j.obj x)).hom ≫ j.obj x ◁ (θ t).hom =
          (θ t).hom ▷ j.obj x ≫ μ j _ _ ≫ j.map (s.cross t x) ≫ δ j _ _ := by
        rw [← cancel_mono (μ j x (s.value.obj t))]
        simpa using (hθβ t x).symm
      have hσ' : ((C₀.functor.obj ((jA.prod jB).obj t)).2.β (i.obj x)).hom ≫ i.obj x ◁ (σ t).hom =
          (σ t).hom ▷ i.obj x ≫ μ i _ _ ≫ i.map (s.cross t x) ≫ δ i _ _ := by
        rw [← cancel_mono (μ i x (s.value.obj t))]
        simpa using (hσβ t x).symm
      have hιδ : Φ.map (δ j x (s.value.obj t)) ≫ δ Φ _ _ ≫
          (ι.hom.app x ⊗ₘ ι.hom.app (s.value.obj t)) =
            ι.hom.app (x ⊗ s.value.obj t) ≫ δ i _ _ := by
        rw [← cancel_mono (μ i x (s.value.obj t))]
        simp only [Category.assoc, ← hιμ, Functor.Monoidal.δ_μ, Functor.Monoidal.δ_μ_assoc,
          ← Φ.map_comp_assoc, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [hφ, ← cancel_mono (Φ.obj (j.obj x) ◁ (σ t).hom ≫ ι.hom.app x ▷ i.obj (s.value.obj t))]
      simp only [φ₀, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
      rw [whisker_exchange,
        ← reassoc_of% (C₀.functor.obj ((jA.prod jB).obj t)).2.naturality (ι.hom.app x),
        hσ', whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← whisker_exchange,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, comp_whiskerRight,
        MonoidalCategory.whiskerLeft_comp]
      rw [← tensorHom_def_assoc, ← reassoc_of% hιμ]
      have n := ι.hom.naturality (s.cross t x)
      dsimp only [Functor.comp_map] at n
      rw [← reassoc_of% n, ← hιδ, μ_natural_left_assoc, δ_natural_right_assoc,
        ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc,
        hθ', tensorHom_def']
      simp only [Category.assoc]
      rfl
    have hgen (x : s.alg.Obj) (p : A.carrier × B.bop.carrier) :
        φ.hom.app p ▷ Φ.obj (j.obj x) ≫ ((C₀.functor.obj p).2.β (Φ.obj (j.obj x))).hom =
          μ Φ (C.functor.obj p).1 (j.obj x) ≫ Φ.map ((C.functor.obj p).2.β (j.obj x)).hom ≫
            δ Φ (j.obj x) (C.functor.obj p).1 ≫ Φ.obj (j.obj x) ◁ φ.hom.app p := by
      let c := j.obj x
      let l : F ⋙ tensorRight (Φ.obj c) ⟶ F₀ ⋙ tensorLeft (Φ.obj c) :=
        { app := fun p ↦ φ.hom.app p ▷ Φ.obj c ≫ ((C₀.functor.obj p).2.β (Φ.obj c)).hom
          naturality := fun p q f ↦ by
            change Φ.map (C.functor.map f).f ▷ Φ.obj c ≫ _ ≫ _ =
              (_ ≫ _) ≫ Φ.obj c ◁ (C₀.functor.map f).f
            rw [← comp_whiskerRight_assoc, hφn, comp_whiskerRight_assoc, Category.assoc,
              (C₀.functor.map f).comm] }
      let r : F ⋙ tensorRight (Φ.obj c) ⟶ F₀ ⋙ tensorLeft (Φ.obj c) :=
        { app := fun p ↦ μ Φ (C.functor.obj p).1 c ≫ Φ.map ((C.functor.obj p).2.β c).hom ≫
            δ Φ c (C.functor.obj p).1 ≫ Φ.obj c ◁ φ.hom.app p
          naturality := fun p q f ↦ by
            change Φ.map (C.functor.map f).f ▷ Φ.obj c ≫ _ =
              _ ≫ Φ.obj c ◁ (C₀.functor.map f).f
            simp only [Category.assoc]
            rw [μ_natural_left_assoc, ← Φ.map_comp_assoc, (C.functor.map f).comm,
              Φ.map_comp_assoc, ← δ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
              hφn, MonoidalCategory.whiskerLeft_comp] }
      refine natTrans_ext₂ hjA hjB (α := l) (β := r) (fun y ↦ ?_) (fun y ↦ ?_)
        (fun y y' ↦ base (y, y') x) p
      · have := h₂ y
        have := hR (Φ.obj c)
        exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
          ((Functor.curry.obj F).obj y ⋙ tensorRight (Φ.obj c)))
      · have := h₁ y
        have := hR (Φ.obj c)
        exact inferInstanceAs (PreservesColimitsOfSize.{u, u}
          ((Functor.curry.obj F).flip.obj y ⋙ tensorRight (Φ.obj c)))
    have := hΦ.2.2
    have := hL (F.obj p)
    have : PreservesColimitsOfSize.{u, u} (Φ ⋙ tensorLeft (F.obj p)) := inferInstance
    have : PreservesFilteredColimitsOfSize.{u, u} (Φ ⋙ tensorLeft (F.obj p)) :=
      ⟨fun J _ _ ↦ inferInstance⟩
    refine family_ext hj (Φ ⋙ tensorLeft (F.obj p)) (Φ ⋙ tensorRight (F₀.obj p))
      (fun c ↦ φ.hom.app p ▷ Φ.obj c ≫ ((C₀.functor.obj p).2.β (Φ.obj c)).hom)
      (fun c ↦ μ Φ (C.functor.obj p).1 c ≫ Φ.map ((C.functor.obj p).2.β c).hom ≫
        δ Φ c (C.functor.obj p).1 ≫ Φ.obj c ◁ φ.hom.app p)
      (fun {c c'} g ↦ ?_) (fun {c c'} g ↦ ?_) (fun x ↦ hgen x p) c
    · change (Φ.obj (C.functor.obj p).1 ◁ Φ.map g) ≫ _ ≫ _ =
        (_ ≫ _) ≫ Φ.map g ▷ (C₀.functor.obj p).1
      rw [whisker_exchange_assoc, Category.assoc]
      exact congrArg (_ ≫ ·) ((C₀.functor.obj p).2.naturality (Φ.map g))
    · change (Φ.obj (C.functor.obj p).1 ◁ Φ.map g) ≫ _ =
        _ ≫ Φ.map g ▷ (C₀.functor.obj p).1
      simp only [Category.assoc]
      rw [μ_natural_right_assoc, ← Φ.map_comp_assoc, (C.functor.obj p).2.naturality,
        Φ.map_comp_assoc, ← δ_natural_left_assoc]
      exact congrArg (_ ≫ _ ≫ _ ≫ ·) (whisker_exchange (Φ.map g) (φ.hom.app p)).symm

end BraidedDualizability.BrTensModel.Small
