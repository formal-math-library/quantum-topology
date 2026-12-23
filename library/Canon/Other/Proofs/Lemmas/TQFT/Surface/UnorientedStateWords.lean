import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapWhisker
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.SumOrientation
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CrosscapScalars
import Canon.Other.Proofs.Lemmas.TQFT.Surface.StateWords
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedGeneration

/-!
# Bordisms of circles without orientations are made of operations, reflections and crosscaps

Every morphism of unoriented bordisms between powers of the circle is a composite of Frobenius
operations, exchanges, a reflection and the Möbius band: a diffeomorphism reverses some circles
and otherwise preserves orientations, and oriented morphisms are values of words.

## Main results

* `TQFT.forget_map_eval`: forgetting orientations keeps the values of words;
* `TQFT.isCrosscapHom_of_isCylinderHom`: diffeomorphisms are exchanges and reflections;
* `TQFT.isCrosscapHom_unorientedCircle`: every morphism between powers of the circle is a
  composite.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped MonObj ComonObj

noncomputable section

namespace Canon.TQFT

open FrobeniusWord

/-- A morphism of unoriented bordisms is the cylinder of a diffeomorphism. -/
def IsCylinderHom {X Y : UnorientedBord 1} (f : X ⟶ Y) : Prop :=
  ∃ σ, f = UnorientedBord.ofDiffeomorph σ

namespace IsCylinderHom

variable {X Y Z X' Y' : UnorientedBord 1}

theorem id (X : UnorientedBord 1) : IsCylinderHom (𝟙 X) :=
  ⟨Diffeomorph.refl _ _ _, rfl⟩

theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsCylinderHom f) (hg : IsCylinderHom g) :
    IsCylinderHom (f ≫ g) := by
  obtain ⟨σ, rfl⟩ := hf
  obtain ⟨τ, rfl⟩ := hg
  exact ⟨_, UnorientedBord.ofDiffeomorph_comp σ τ⟩

theorem tensorHom {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : IsCylinderHom f) (hg : IsCylinderHom g) :
    IsCylinderHom (f ⊗ₘ g) := by
  obtain ⟨σ, rfl⟩ := hf
  obtain ⟨τ, rfl⟩ := hg
  exact ⟨_, UnorientedBord.sumHom_ofDiffeomorph σ τ⟩

theorem exists_iso {f : X ⟶ Y} (hf : IsCylinderHom f) :
    ∃ i : X ≅ Y, i.hom = f ∧ IsCylinderHom i.inv := by
  obtain ⟨σ, rfl⟩ := hf
  exact ⟨UnorientedBord.isoOfDiffeomorph σ, rfl, σ.symm, rfl⟩

theorem of_isDiffeoHom {A B : Bord 1} {f : A ⟶ B} (hf : IsDiffeoHom f) :
    IsCylinderHom (Bord.forget.map f) := by
  obtain ⟨σ, hσ, rfl⟩ := hf
  exact ⟨σ, rfl⟩

end IsCylinderHom

/-- Forgetting orientations keeps a factor in front. -/
theorem forget_map_whiskerLeft (P : Bord 1) {X Y : Bord 1} (f : X ⟶ Y) :
    Bord.forget.map (P ◁ f) = Bord.forget.obj P ◁ Bord.forget.map f := by
  rw [← id_tensorHom, Bord.forget_map_tensorHom, CategoryTheory.Functor.map_id, id_tensorHom]

/-- Forgetting orientations keeps a factor behind. -/
theorem forget_map_whiskerRight {X Y : Bord 1} (f : X ⟶ Y) (P : Bord 1) :
    Bord.forget.map (f ▷ P) = Bord.forget.map f ▷ Bord.forget.obj P := by
  rw [← tensorHom_id, Bord.forget_map_tensorHom, CategoryTheory.Functor.map_id, tensorHom_id]

/-- A power of the circle without orientations. -/
def forgetPow : ∀ n : ℕ, Bord.forget.obj (tensorPow Bord.circle n) ≅ tensorPow unorientedCircle n
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso unorientedCircle (forgetPow n)

/-- The comparisons of powers are cylinders of diffeomorphisms. -/
theorem isCylinderHom_forgetPow : ∀ n : ℕ,
    IsCylinderHom (forgetPow n).hom ∧ IsCylinderHom (forgetPow n).inv
  | 0 => ⟨.id _, .id _⟩
  | n + 1 => ⟨(IsCylinderHom.id _).tensorHom (isCylinderHom_forgetPow n).1,
      (IsCylinderHom.id _).tensorHom (isCylinderHom_forgetPow n).2⟩

/-- Every closed one-manifold is a power of the circle. -/
theorem exists_isCylinderHom_tensorPow (X : UnorientedBord 1) :
    ∃ (n : ℕ) (d : tensorPow unorientedCircle n ⟶ X), IsCylinderHom d := by
  obtain ⟨k, ⟨P⟩⟩ := exists_circlePower_diffeomorph_unoriented X.manifold
  obtain ⟨d, hd⟩ := exists_isDiffeoHom_tensorPow (circlePower k)
  exact ⟨_, _, ((isCylinderHom_forgetPow _).2.comp (.of_isDiffeoHom hd)).comp
    ⟨P, (rfl : UnorientedBord.ofDiffeomorph (X := Bord.forget.obj (circlePower k)) (Y := X) P = _)⟩⟩

variable [MonObj unorientedCircle] [ComonObj unorientedCircle]
  (hη : η[unorientedCircle] = (Bord.forget.map discFromHom : (𝟙_ _) ⟶ unorientedCircle))
  (hμ : μ[unorientedCircle] =
    (Bord.forget.map pantsMulHom : unorientedCircle ⊗ unorientedCircle ⟶ unorientedCircle))
  (hΔ : Δ[unorientedCircle] =
    (Bord.forget.map pantsComulHom : unorientedCircle ⟶ unorientedCircle ⊗ unorientedCircle))
  (hε : ε[unorientedCircle] = (Bord.forget.map discToHom : unorientedCircle ⟶ (𝟙_ _)))

attribute [local instance] circleMonObj circleComonObj

omit [MonObj unorientedCircle] [ComonObj unorientedCircle] in
/-- Forgetting orientations keeps the crossing of two factors. -/
theorem forget_map_tensorCrossing (A B P : Bord 1) :
    Bord.forget.map (tensorCrossing A B P) =
      tensorCrossing (Bord.forget.obj A) (Bord.forget.obj B) (Bord.forget.obj P) := by
  simp only [tensorCrossing, Functor.map_comp, forget_map_whiskerRight]
  rfl

omit [MonObj unorientedCircle] [ComonObj unorientedCircle] in
/-- Forgetting orientations keeps the exchanges of adjacent factors. -/
theorem forget_map_swapAt : ∀ {n : ℕ} (k : Fin n),
    Bord.forget.map (swapAt Bord.circle k) ≫ (forgetPow (n + 1)).hom =
      (forgetPow (n + 1)).hom ≫ swapAt unorientedCircle k := by
  intro n
  induction n with
  | zero => exact fun k ↦ k.elim0
  | succ n ih =>
    intro k
    induction k using Fin.cases with
    | zero =>
      have h {A P P' : UnorientedBord 1} (j : P ⟶ P') :
          tensorCrossing A A P ≫ A ◁ A ◁ j = A ◁ A ◁ j ≫ tensorCrossing A A P' := by
        simpa using (tensorCrossing_naturality (𝟙 A) (𝟙 A) j).symm
      exact (congrArg (· ≫ _) (forget_map_tensorCrossing _ _ _)).trans
        (h (A := unorientedCircle) (forgetPow n).hom)
    | succ k =>
      have h {A P P' : UnorientedBord 1} (f : P ⟶ P) (g : P' ⟶ P') (j : P ⟶ P')
          (e : f ≫ j = j ≫ g) : A ◁ f ≫ A ◁ j = A ◁ j ≫ A ◁ g := by
        rw [← MonoidalCategory.whiskerLeft_comp, e, MonoidalCategory.whiskerLeft_comp]
      exact (congrArg (· ≫ _) (forget_map_whiskerLeft _ _)).trans
        (h (A := unorientedCircle) _ _ _ (ih k))

include hη hμ hΔ hε in
/-- Forgetting orientations keeps the values of words. -/
theorem forget_map_eval {a b : ℕ} (w : FrobeniusWord a b) :
    Bord.forget.map (w.eval Bord.circle) ≫ (forgetPow b).hom =
      (forgetPow a).hom ≫ w.eval unorientedCircle := by
  induction w with
  | id n =>
    exact ((congrArg (· ≫ _) (Bord.forget.map_id _)).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm
  | unit n =>
    have h {A P P' : UnorientedBord 1} (t : 𝟙_ _ ⟶ A) (j : P ⟶ P') :
        ((λ_ P).inv ≫ t ▷ P) ≫ A ◁ j = j ≫ (λ_ P').inv ≫ t ▷ P' := by
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc]
    have e (P : Bord 1) : Bord.forget.map ((λ_ P).inv ≫ η[Bord.circle] ▷ P) =
        (λ_ (Bord.forget.obj P)).inv ≫
          (Bord.forget.map discFromHom : 𝟙_ _ ⟶ unorientedCircle) ▷ Bord.forget.obj P := by
      rw [Functor.map_comp, forget_map_whiskerRight]
      rfl
    have := (congrArg (· ≫ _) (e (tensorPow Bord.circle n))).trans
      (h (A := unorientedCircle) _ (forgetPow n).hom)
    rw [← hη] at this
    exact this
  | counit n =>
    have h {A P P' : UnorientedBord 1} (t : A ⟶ 𝟙_ _) (j : P ⟶ P') :
        (t ▷ P ≫ (λ_ P).hom) ≫ j = A ◁ j ≫ t ▷ P' ≫ (λ_ P').hom := by
      rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc]
    have e (P : Bord 1) : Bord.forget.map (ε[Bord.circle] ▷ P ≫ (λ_ P).hom) =
        (Bord.forget.map discToHom : unorientedCircle ⟶ 𝟙_ _) ▷ Bord.forget.obj P ≫
          (λ_ (Bord.forget.obj P)).hom := by
      rw [Functor.map_comp, forget_map_whiskerRight]
      rfl
    have := (congrArg (· ≫ _) (e (tensorPow Bord.circle n))).trans
      (h (A := unorientedCircle) _ (forgetPow n).hom)
    rw [← hε] at this
    exact this
  | mul n =>
    have h {A P P' : UnorientedBord 1} (t : A ⊗ A ⟶ A) (j : P ⟶ P') :
        ((α_ A A P).inv ≫ t ▷ P) ≫ A ◁ j = A ◁ A ◁ j ≫ (α_ A A P').inv ≫ t ▷ P' := by
      rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]
    have e (P : Bord 1) :
        Bord.forget.map ((α_ Bord.circle Bord.circle P).inv ≫ μ[Bord.circle] ▷ P) =
          (α_ unorientedCircle unorientedCircle (Bord.forget.obj P)).inv ≫
            (Bord.forget.map pantsMulHom :
              unorientedCircle ⊗ unorientedCircle ⟶ unorientedCircle) ▷ Bord.forget.obj P := by
      rw [Functor.map_comp, forget_map_whiskerRight]
      rfl
    have := (congrArg (· ≫ _) (e (tensorPow Bord.circle n))).trans
      (h (A := unorientedCircle) _ (forgetPow n).hom)
    rw [← hμ] at this
    exact this
  | comul n =>
    have h {A P P' : UnorientedBord 1} (t : A ⟶ A ⊗ A) (j : P ⟶ P') :
        (t ▷ P ≫ (α_ A A P).hom) ≫ A ◁ A ◁ j = A ◁ j ≫ t ▷ P' ≫ (α_ A A P').hom := by
      rw [whisker_exchange_assoc, associator_naturality_right, Category.assoc]
    have e (P : Bord 1) :
        Bord.forget.map (Δ[Bord.circle] ▷ P ≫ (α_ Bord.circle Bord.circle P).hom) =
          (Bord.forget.map pantsComulHom :
              unorientedCircle ⟶ unorientedCircle ⊗ unorientedCircle) ▷ Bord.forget.obj P ≫
            (α_ unorientedCircle unorientedCircle (Bord.forget.obj P)).hom := by
      rw [Functor.map_comp, forget_map_whiskerRight]
      rfl
    have := (congrArg (· ≫ _) (e (tensorPow Bord.circle n))).trans
      (h (A := unorientedCircle) _ (forgetPow n).hom)
    rw [← hΔ] at this
    exact this
  | swap k => exact forget_map_swapAt k
  | comp f g hf hg =>
    have h {X₀ X₁ X₂ Y₀ Y₁ Y₂ : UnorientedBord 1} {f : X₀ ⟶ X₁} {g : X₁ ⟶ X₂} {f' : Y₀ ⟶ Y₁}
        {g' : Y₁ ⟶ Y₂} {i₀ : X₀ ⟶ Y₀} {i₁ : X₁ ⟶ Y₁} {i₂ : X₂ ⟶ Y₂} (ef : f ≫ i₁ = i₀ ≫ f')
        (eg : g ≫ i₂ = i₁ ≫ g') : (f ≫ g) ≫ i₂ = i₀ ≫ f' ≫ g' := by
      rw [Category.assoc, eg, reassoc_of% ef]
    exact (congrArg (· ≫ _) (Bord.forget.map_comp _ _)).trans (h hf hg)

open scoped _root_.Manifold ContDiff

variable {r : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle}
  (hr : IsOrientationReversing circleOrientation circleOrientation r)

omit [MonObj unorientedCircle] [ComonObj unorientedCircle] in
include hr in
/-- Reflecting some circles of a power makes a local diffeomorphism preserve orientations. -/
theorem exists_reflection : ∀ (n : ℕ) (Y : Bord 1)
    (σ : (tensorPow Bord.circle n).manifold.carrier → Y.manifold.carrier),
    IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ σ →
    ∃ (R : (tensorPow Bord.circle n).manifold.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        (tensorPow Bord.circle n).manifold.carrier) (e : Fin n → Bool),
      IsOrientationPreserving (tensorPow Bord.circle n).manifold.orientation
          Y.manifold.orientation (σ ∘ R.symm) ∧
        UnorientedBord.ofDiffeomorph (X := Bord.forget.obj (tensorPow Bord.circle n))
            (Y := Bord.forget.obj (tensorPow Bord.circle n)) R ≫ (forgetPow n).hom =
          (forgetPow n).hom ≫ pointwise unorientedCircle
            (twist (UnorientedBord.ofDiffeomorph (X := unorientedCircle) (Y := unorientedCircle) r)
              ∘ e)
  | 0, Y, σ, _ =>
    ⟨Diffeomorph.refl _ _ _, Fin.elim0,
      fun x ↦ isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x, by
        have h : UnorientedBord.ofDiffeomorph (X := Bord.forget.obj (tensorPow Bord.circle 0))
            (Y := Bord.forget.obj (tensorPow Bord.circle 0)) (Diffeomorph.refl _ _ _) = 𝟙 _ :=
          UnorientedBord.ofDiffeomorph_eq_id fun _ ↦ rfl
        exact (congrArg (fun t ↦ t ≫ (forgetPow 0).hom) h).trans
          ((Category.id_comp _).trans (Category.comp_id _).symm)⟩
  | n + 1, Y, σ, hσ => by
    obtain ⟨R, e, hR, hRe⟩ := exists_reflection n Y (σ ∘ Sum.inr)
      (hσ.comp isLocalDiffeomorph_inr)
    have hl : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (σ ∘ (Sum.inl : Circle → _)) :=
      hσ.comp isLocalDiffeomorph_inl
    obtain ⟨R₀, b, hR₀, hb⟩ : ∃ (R₀ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) (b : Bool),
        IsOrientationPreserving circleOrientation Y.manifold.orientation
            ((σ ∘ Sum.inl) ∘ R₀.symm) ∧
          UnorientedBord.ofDiffeomorph (X := unorientedCircle) (Y := unorientedCircle) R₀ =
            twist (UnorientedBord.ofDiffeomorph (X := unorientedCircle) (Y := unorientedCircle) r)
              b := by
      have : IsManifold (𝓡 1) 1 Circle := IsManifold.of_le (n := ∞) (by simp)
      have hall : ∀ o' : ManifoldOrientation (𝓡 1) Y.manifold.carrier,
          PreservesOrientationAt circleOrientation o' (σ ∘ Sum.inl) (1 : Circle) →
            ∀ z, PreservesOrientationAt circleOrientation o' (σ ∘ Sum.inl) z :=
        fun o' h z ↦ h.of_isPreconnected isPreconnected_univ
          (fun y _ ↦ hl.contMDiff.contMDiffAt.of_le (by simp))
          (fun y _ ↦ bijective_differential (hl y) (by simp)) (mem_univ _) (mem_univ z)
      rcases preservesOrientationAt_or_neg (o := circleOrientation)
        (o' := Y.manifold.orientation) (bijective_differential (hl (1 : Circle)) (by simp))
        with h | h
      · exact ⟨Diffeomorph.refl _ _ _, false, hall _ h,
          UnorientedBord.ofDiffeomorph_eq_id fun _ ↦ rfl⟩
      · refine ⟨r, true, ?_, rfl⟩
        have hneg : IsOrientationReversing circleOrientation Y.manifold.orientation
            (σ ∘ Sum.inl) := hall _ h
        have hrs : IsOrientationReversing circleOrientation circleOrientation r.symm := by
          have := hr.symm_diffeomorph
          exact isOrientationPreserving_neg_neg_iff.1 (by rwa [neg_neg])
        have := (isOrientationPreserving_neg_neg_iff.2 hneg).comp hrs
          (hl.mdifferentiable (by simp)) (r.symm.mdifferentiable (by simp))
        rwa [neg_neg] at this
    refine ⟨R₀.sumCongr R, Fin.cons b e, ?_, ?_⟩
    · refine .of_sum ((hσ.mdifferentiable (by simp)).comp
        ((R₀.sumCongr R).symm.mdifferentiable (by simp))) ?_ ?_
      · exact hR₀
      · exact hR
    · have h₁ : UnorientedBord.ofDiffeomorph (X := Bord.forget.obj (tensorPow Bord.circle (n + 1)))
          (Y := Bord.forget.obj (tensorPow Bord.circle (n + 1))) (R₀.sumCongr R) =
            UnorientedBord.ofDiffeomorph (X := unorientedCircle) (Y := unorientedCircle) R₀ ⊗ₘ
              UnorientedBord.ofDiffeomorph (X := Bord.forget.obj (tensorPow Bord.circle n))
                (Y := Bord.forget.obj (tensorPow Bord.circle n)) R :=
        (UnorientedBord.sumHom_ofDiffeomorph (X := unorientedCircle) (Y := unorientedCircle)
          (X' := Bord.forget.obj (tensorPow Bord.circle n))
          (Y' := Bord.forget.obj (tensorPow Bord.circle n)) R₀ R).symm
      rw [h₁, hb, pointwise_succ]
      have h {P P' : UnorientedBord 1} (t : unorientedCircle ⟶ unorientedCircle) (f : P ⟶ P)
          (g : P' ⟶ P') (j : P ⟶ P') (e : f ≫ j = j ≫ g) :
          (t ⊗ₘ f) ≫ (unorientedCircle ◁ j) =
            (unorientedCircle ◁ j) ≫ (t ▷ P') ≫ (unorientedCircle ◁ g) := by
        rw [whisker_exchange_assoc, tensorHom_def, Category.assoc,
          ← MonoidalCategory.whiskerLeft_comp, e, MonoidalCategory.whiskerLeft_comp]
      exact h _ _ _ _ hRe

include hη hμ hΔ hε hr in
/-- A diffeomorphism of powers of the circle is made of exchanges and reflections. -/
theorem isCrosscapHom_of_isCylinderHom (θ : 𝟙_ (UnorientedBord 1) ⟶ unorientedCircle) {a b : ℕ}
    {f : tensorPow unorientedCircle a ⟶ tensorPow unorientedCircle b} (hf : IsCylinderHom f) :
    IsCrosscapHom (UnorientedBord.ofDiffeomorph r) θ f := by
  obtain ⟨σ, hσ⟩ := ((isCylinderHom_forgetPow a).1.comp hf).comp (isCylinderHom_forgetPow b).2
  obtain ⟨R, e, hR, hRe⟩ := exists_reflection hr a (tensorPow Bord.circle b) σ
    σ.isLocalDiffeomorph
  let g : tensorPow Bord.circle a ⟶ tensorPow Bord.circle b :=
    Bord.ofDiffeomorph (R.symm.trans σ) hR
  obtain ⟨w, hw⟩ := isValue_of_isDiffeoHom (f := g) ⟨_, hR, rfl⟩
  have hσR : UnorientedBord.ofDiffeomorph (X := Bord.forget.obj (tensorPow Bord.circle a))
      (Y := Bord.forget.obj (tensorPow Bord.circle b)) σ =
        UnorientedBord.ofDiffeomorph (X := Bord.forget.obj (tensorPow Bord.circle a))
          (Y := Bord.forget.obj (tensorPow Bord.circle a)) R ≫ Bord.forget.map g := by
    refine Eq.trans ?_ (UnorientedBord.ofDiffeomorph_comp
      (X := Bord.forget.obj (tensorPow Bord.circle a))
      (Y := Bord.forget.obj (tensorPow Bord.circle a))
      (Z := Bord.forget.obj (tensorPow Bord.circle b)) R (R.symm.trans σ)).symm
    exact UnorientedBord.ofDiffeomorph_congr fun x ↦
      (congrArg (fun y ↦ σ y) (R.symm_apply_apply x)).symm
  have key : (forgetPow a).hom ≫ f = (forgetPow a).hom ≫
      pointwise unorientedCircle (twist (UnorientedBord.ofDiffeomorph r) ∘ e) ≫
        w.eval unorientedCircle := by
    have h := congrArg (· ≫ (forgetPow b).hom) (hσ.trans hσR)
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h, ← hw, forget_map_eval hη hμ hΔ hε, ← Category.assoc, hRe, Category.assoc]
  rw [cancel_epi] at key
  exact key ▸ (IsCrosscapHom.pointwise _ θ e).comp (.word w)

include hη hμ hΔ hε hr in
/-- Every morphism between powers of the circle is a composite of operations, exchanges, the
reflection and the Möbius band. -/
theorem isCrosscapHom_unorientedCircle {a b : ℕ}
    (φ : tensorPow unorientedCircle a ⟶ tensorPow unorientedCircle b) :
    IsCrosscapHom (UnorientedBord.ofDiffeomorph r) mobiusHom φ := by
  set ι : unorientedCircle ⟶ unorientedCircle := UnorientedBord.ofDiffeomorph r
  let P : ∀ {X Y : UnorientedBord 1}, (X ⟶ Y) → Prop := fun {X Y} φ ↦
    ∀ ⦃a b : ℕ⦄ (d : tensorPow unorientedCircle a ⟶ X) (e : Y ⟶ tensorPow unorientedCircle b),
      IsCylinderHom d → IsCylinderHom e → IsCrosscapHom ι mobiusHom (d ≫ φ ≫ e)
  suffices h : ∀ {X Y : UnorientedBord 1} (φ : X ⟶ Y), P φ by
    simpa using h φ (𝟙 _) (𝟙 _) (.id _) (.id _)
  -- one reading suffices
  have of_one : ∀ {X Y : UnorientedBord 1} {φ : X ⟶ Y} {a b : ℕ}
      {d : tensorPow unorientedCircle a ⟶ X} {e : Y ⟶ tensorPow unorientedCircle b},
      IsCylinderHom d → IsCylinderHom e → IsCrosscapHom ι mobiusHom (d ≫ φ ≫ e) → P φ :=
    fun {X Y φ a b d e} hd he h a' b' d' e' hd' he' ↦ by
      obtain ⟨i, rfl, hi⟩ := hd.exists_iso
      obtain ⟨k, rfl, hk⟩ := he.exists_iso
      convert ((isCrosscapHom_of_isCylinderHom hη hμ hΔ hε hr mobiusHom (hd'.comp hi)).comp h).comp
        (isCrosscapHom_of_isCylinderHom hη hμ hΔ hε hr mobiusHom (hk.comp he')) using 1
      simp
  intro X Y φ
  refine hom_induction_unoriented (motive := fun {X Y} φ ↦ P φ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ φ
  · intro X Y Z φ ψ hφ hψ a b d e hd he
    obtain ⟨n, k, hk⟩ := exists_isCylinderHom_tensorPow Y
    obtain ⟨i, rfl, hi⟩ := hk.exists_iso
    convert (hφ d i.inv hd hi).comp (hψ i.hom e hk he) using 1
    simp
  · intro X Y X' Y' φ ψ hφ hψ
    obtain ⟨a, d, hd⟩ := exists_isCylinderHom_tensorPow X
    obtain ⟨a', d', hd'⟩ := exists_isCylinderHom_tensorPow X'
    obtain ⟨b, k, hk⟩ := exists_isCylinderHom_tensorPow Y
    obtain ⟨b', k', hk'⟩ := exists_isCylinderHom_tensorPow Y'
    obtain ⟨i, rfl, hi⟩ := hk.exists_iso
    obtain ⟨i', rfl, hi'⟩ := hk'.exists_iso
    have hcat : ∀ m n, IsCylinderHom (tensorPowConcatIso unorientedCircle m n).hom ∧
        IsCylinderHom (tensorPowConcatIso unorientedCircle m n).inv := fun m n ↦ by
      induction m with
      | zero => exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
      | succ m ih =>
        exact ⟨IsCylinderHom.comp ⟨_, rfl⟩ ((IsCylinderHom.id _).tensorHom ih.1),
          ((IsCylinderHom.id _).tensorHom ih.2).comp ⟨_, rfl⟩⟩
    refine of_one ((hcat a a').2.comp (hd.tensorHom hd'))
      ((hi.tensorHom hi').comp (hcat b b').1) ?_
    convert ((hφ d i.inv hd hi).whiskerRight a').comp ((hψ d' i'.inv hd' hi').whiskerLeft b)
      using 1
    simp [tensorHom_def, whisker_exchange_assoc]
  · exact fun σ a b d e hd he ↦ isCrosscapHom_of_isCylinderHom hη hμ hΔ hε hr mobiusHom
      (hd.comp (IsCylinderHom.comp ⟨σ, rfl⟩ he))
  rotate_right
  · refine of_one (a := 0) (b := 1) (.id _)
      (⟨_, rfl⟩ : IsCylinderHom (ρ_ unorientedCircle).inv) ?_
    convert IsCrosscapHom.crosscap (φ := ι) (θ := mobiusHom) 0 using 1
    simp [consState, unitors_inv_equal]
  all_goals
    have models : ∀ {A B : Bord 1} (ψ : A ⟶ B), P (Bord.forget.map ψ) := fun {A B} ψ ↦ by
      obtain ⟨d, hd⟩ := exists_isDiffeoHom_tensorPow A
      obtain ⟨k, hk⟩ := exists_isDiffeoHom_tensorPow B
      have := hk.isIso
      obtain ⟨w, hw⟩ := isValue_circle (d ≫ ψ ≫ inv k)
      refine of_one ((isCylinderHom_forgetPow _).2.comp (.of_isDiffeoHom hd))
        ((IsCylinderHom.of_isDiffeoHom hk.inv).comp (isCylinderHom_forgetPow _).1) ?_
      have h := forget_map_eval hη hμ hΔ hε w
      rw [hw, Functor.map_comp, Functor.map_comp] at h
      refine (congrArg (IsCrosscapHom ι mobiusHom) ?_).mpr (.word w)
      rw [← cancel_epi (forgetPow _).hom, ← h]
      simp
    exact models _

end Canon.TQFT
