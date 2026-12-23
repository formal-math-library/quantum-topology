import Canon.Other.Proofs.Lemmas.Category.Modular.SMatrix
import Canon.Other.Proofs.Lemmas.Category.Ribbon.SlideKink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LineTrace

/-!
# The slide identity for closed words

In a closed word the colour of the component `none` is `U ⊗ V` or `V ⊗ U`, where `V` is the
colour of the component `a` that crosses over it at one place; there one crossing of `V` with
itself is left out. The sum over `U` in a complete family, weighted by the dimensions, is the sum
over the colours of the component `none` with a plain crossing and the inverse twist on `a`.

## Main definitions

* `Canon.BraidLine.withColour`: the colours with one component added.

## Main results

* `Canon.BraidLine.sum_qdim_mul_trace_slideRight`, `Canon.BraidLine.sum_qdim_mul_trace_slideLeft`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

universe w v u w' i

variable {C : Type u} [Category.{v} C] {β : Type w'}

/-- The colours `f` with the component `none` coloured `T`. -/
abbrev withColour (f : β → C) (T : C) : Option β → C := fun c => c.elim T f

/-- The morphism of the colours given by one of the colour of `none`. -/
abbrev withColourMap (f : β → C) {T T' : C} (φ : T ⟶ T') :
    ∀ c : Option β, withColour f T c ⟶ withColour f T' c
  | none => φ
  | some c => 𝟙 (f c)

variable [MonoidalCategory C] {α : Type w'}

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The inserted morphism as a linear map. -/
def insertPairLinear (f : α → C) : ∀ (l r : List α) (a b : α),
    (f a ⊗ f b ⟶ f b ⊗ f a) →ₗ[k]
      (tensorList f (l ++ a :: b :: r) ⟶ tensorList f (l ++ b :: a :: r))
  | l, r, a, b => { toFun := insertPair f l r
                    map_add' := fun m m' => by
                      induction l with
                      | nil => simp [insertPair, MonoidalPreadditive.add_whiskerRight]; rfl
                      | cons c l ih => simp [insertPair, ih]; rfl
                    map_smul' := fun x m => by
                      induction l with
                      | nil => simp [insertPair]; rfl
                      | cons c l ih => simp [insertPair, ih]; rfl }

end Linear

variable [BraidedCategory C]

/-- The braiding of one object past a tensor product that ends in it, the last crossing left
out. -/
def skipLast (A U : C) : A ⊗ U ⊗ A ⟶ (U ⊗ A) ⊗ A :=
  (α_ A U A).inv ≫ (β_ A U).hom ▷ A

/-- The braiding of one object past a tensor product that begins with it, the first crossing left
out. -/
def skipFirst (A U : C) : A ⊗ A ⊗ U ⟶ (A ⊗ U) ⊗ A :=
  A ◁ (β_ A U).hom ≫ (α_ A U A).inv

variable [RightRigidCategory C] [RibbonCategory C]

open RibbonCategory (twist)

omit [RightRigidCategory C] [RibbonCategory C] in
theorem whiskerLeft_comp_skipLast {A U c : C} (δ : c ⟶ U ⊗ A) (γ : U ⊗ A ⟶ c) :
    A ◁ δ ≫ skipLast A U ≫ γ ▷ A = (β_ A c).hom ≫ StateSum.splitCrossing δ γ := by
  rw [StateSum.splitCrossing, ← BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_tensor_right_hom, skipLast]
  simp

omit [RightRigidCategory C] [RibbonCategory C] in
theorem whiskerLeft_comp_skipFirst {A U c : C} (δ : c ⟶ A ⊗ U) (γ : A ⊗ U ⟶ c) :
    A ◁ δ ≫ skipFirst A U ≫ γ ▷ A = (β_ A c).hom ≫
      StateSum.splitCrossing (δ ≫ (β_ A U).hom) ((β_ A U).inv ≫ γ) := by
  have key : skipFirst A U = (β_ A (A ⊗ U)).hom ≫ (β_ A U).hom ▷ A ≫ (α_ U A A).hom ≫
      U ◁ (β_ A A).inv ≫ (α_ U A A).inv ≫ (β_ A U).inv ▷ A := by
    rw [← cancel_mono ((β_ A U).hom ▷ A), ← cancel_mono (α_ U A A).hom,
      ← cancel_mono (U ◁ (β_ A A).hom), skipFirst, BraidedCategory.braiding_tensor_right_hom]
    simpa using (BraidedCategory.yang_baxter A A U).symm
  rw [StateSum.splitCrossing, comp_whiskerRight, comp_whiskerRight, key]
  simp only [Category.assoc, BraidedCategory.braiding_naturality_right_assoc]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] {ι : Type i} [Fintype ι] [DecidableEq ι]
  {J : ι → C}

open StateSum

variable (k) in
/-- The scalar trace of a closed word with `m` inserted at its lowest place. -/
noncomputable def insertedTrace (f : α → C) {l r : List α} {a b : α} {v : List (ℕ × Bool)}
    (htop : top (l ++ b :: a :: r) v = l ++ a :: b :: r) :
    (f a ⊗ f b ⟶ f b ⊗ f a) →ₗ[k] k :=
  (traceScalar k _).comp ((Linear.rightComp k _
    (act f (l ++ b :: a :: r) v ≫ eqToHom (congrArg (tensorList f) htop))).comp
      (insertPairLinear f l r a b))

theorem insertedTrace_apply (f : α → C) {l r : List α} {a b : α} {v : List (ℕ × Bool)}
    (htop : top (l ++ b :: a :: r) v = l ++ a :: b :: r) (m : f a ⊗ f b ⟶ f b ⊗ f a) :
    insertedTrace k f htop m = traceScalar k _ (insertPair f l r m ≫
      act f (l ++ b :: a :: r) v ≫ eqToHom (congrArg (tensorList f) htop)) :=
  rfl

variable (k) in
/-- The scalar trace of a closed word with the colour `T` on the component `none`, as a function
of the morphism at the place where the component `a` crosses over it. -/
noncomputable def slideTrace (f : β → C) {a : β} {l r : List (Option β)} {v : List (ℕ × Bool)}
    (htop : top (l ++ none :: some a :: r) v = l ++ some a :: none :: r) (T : C) :
    (f a ⊗ T ⟶ T ⊗ f a) →ₗ[k] k :=
  insertedTrace k (withColour f T) htop

variable {f : β → C} {a : β} {l r : List (Option β)} {v : List (ℕ × Bool)}
  (hv : ∀ y ∈ v, y.1 + 1 < (l ++ none :: some a :: r).length)
  (htop : top (l ++ none :: some a :: r) v = l ++ some a :: none :: r)
  (hcyc : ∀ i, (l ++ some a :: none :: r)[i]? = some none →
    ∃ n : ℕ, ((posPerm v * Equiv.swap l.length (l.length + 1))⁻¹ ^ n) (l.length + 1) = i)

include hv hcyc in
/-- The colour of the component `none` taken apart. -/
theorem slideTrace_eq_sum (hJ : IsCompleteSimpleFamily k J) (T : C)
    (m : f a ⊗ T ⟶ T ⊗ f a) :
    slideTrace k f htop T m = ∑ c, qdim k (J c) •
      ∑ j, slideTrace k f htop (J c)
        (f a ◁ Module.finBasis k (J c ⟶ T) j ≫ m ≫
          traceDual (Module.finBasis k (J c ⟶ T)) j ▷ f a) := by
  let κ := Σ c, Fin (Module.finrank k (J c ⟶ T))
  let δ : ∀ x : κ, J x.1 ⟶ T := fun x => Module.finBasis k (J x.1 ⟶ T) x.2
  let γ : ∀ x : κ, T ⟶ J x.1 := fun x => traceDual (Module.finBasis k (J x.1 ⟶ T)) x.2
  have hone : ∑ x : κ, (qdim k (J x.1) • γ x) ≫ δ x = 𝟙 T := by
    simp only [Linear.smul_comp]
    rw [Fintype.sum_sigma]
    simp only [δ, γ, ← Finset.smul_sum]
    exact hJ.sum_qdim_smul_dual_comp T fun c => Module.finBasis k (J c ⟶ T)
  have hδ : ∀ x : κ, δ x ≫ (qdim k (J x.1) • γ x) = 𝟙 (J x.1) := by
    intro x
    have := hJ.hasScalarEnd x.1
    rw [Linear.comp_smul, basis_comp_traceDual, if_pos rfl, smul_smul,
      mul_inv_cancel₀ (qdim_ne_zero_of_hasScalarEnd (k := k) _), one_smul]
  have h := catTrace_insertPair_eq_sum (f := withColour f T) (fun x : κ => withColour f (J x.1))
    (fun x => withColourMap f (qdim k (J x.1) • γ x)) (fun x => withColourMap f (δ x))
    (a := some a) (b := none)
    (fun x c => by cases c <;> simp [hδ])
    (fun x c hc => by
      cases c with
      | none => exact absurd rfl hc
      | some c => simp)
    hone (by simp) l r v hv htop hcyc m
  have h' := congrArg (endScalar k) h
  rw [endScalar_sum, Fintype.sum_sigma] at h'
  refine Eq.trans (show slideTrace k f htop T m = _ from h') (Finset.sum_congr rfl fun c _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← LinearMap.map_smul]
  refine congrArg (fun m' => slideTrace k f htop (J c) m') ?_
  simp [tensorHom_def, δ, γ]

include hv hcyc in
/-- **The slide over a component whose copy lies last.** -/
theorem sum_qdim_mul_trace_slideRight (hJ : IsCompleteSimpleFamily k J) :
    ∑ s, qdim k (J s) * slideTrace k f htop (J s ⊗ f a) (skipLast (f a) (J s)) =
      ∑ c, qdim k (J c) * slideTrace k f htop (J c)
        ((β_ (f a) (J c)).hom ≫ J c ◁ (twist (f a)).inv) := by
  rw [Finset.sum_congr rfl fun s _ => congrArg (qdim k (J s) * ·)
    (slideTrace_eq_sum hv htop hcyc hJ (f := f) (J s ⊗ f a) (skipLast (f a) (J s)))]
  simp only [whiskerLeft_comp_skipLast, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← sum_qdim_smul_splitCrossing hJ (f a) (J c) fun s =>
    Module.finBasis k (J c ⟶ J s ⊗ f a)]
  simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

include hv hcyc in
/-- **The slide over a component whose copy lies first.** -/
theorem sum_qdim_mul_trace_slideLeft (hJ : IsCompleteSimpleFamily k J) :
    ∑ s, qdim k (J s) * slideTrace k f htop (f a ⊗ J s) (skipFirst (f a) (J s)) =
      ∑ c, qdim k (J c) * slideTrace k f htop (J c)
        ((β_ (f a) (J c)).hom ≫ J c ◁ (twist (f a)).inv) := by
  rw [Finset.sum_congr rfl fun s _ => congrArg (qdim k (J s) * ·)
    (slideTrace_eq_sum hv htop hcyc hJ (f := f) (f a ⊗ J s) (skipFirst (f a) (J s)))]
  simp only [whiskerLeft_comp_skipFirst, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  let D := fun s => (Module.finBasis k (J c ⟶ f a ⊗ J s)).map
    (Linear.homCongr k (Iso.refl (J c)) (β_ (f a) (J s)))
  have hD : ∀ s j, traceDual (D s) j =
      (β_ (f a) (J s)).inv ≫ traceDual (Module.finBasis k (J c ⟶ f a ⊗ J s)) j := by
    intro s j
    refine (eq_pairingDualBasis _ _ _ _ _ fun l => ?_).symm
    rw [← pairing_pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
      (Module.finBasis k (J c ⟶ f a ⊗ J s)) l j]
    simp [D, homTracePairing_apply, Linear.homCongr_apply, traceScalar_apply]
  rw [← sum_qdim_smul_splitCrossing hJ (f a) (J c) D]
  simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, hD]
  simp only [D, Module.Basis.map_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Canon.BraidLine
