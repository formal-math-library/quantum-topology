import Canon.Topology.ConfigurationSpace.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Tactic.FinCases

section

universe u

open Function CategoryTheory Limits MonoidalCategory Operad
open scoped Manifold

namespace ConfigurationSpaceBasicSanity

/-- `Conf_i(pt)` is empty for `i ≥ 2`.
Catalogue: qt-def-ordered-configuration-space. -/
theorem isEmpty_configurationSpace_punit (i : ℕ) :
    IsEmpty (TopCat.configurationSpace (Fin (i + 2)) PUnit) :=
  ⟨fun c ↦ absurd (congrArg Fin.val (c.2 (Subsingleton.elim (c.1 0) (c.1 1))))
    (by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, zero_ne_one,
      not_false_eq_true])⟩

/-- `Conf_i(pt)` is a single point for `i ≤ 1`.
Catalogue: qt-def-ordered-configuration-space. -/
theorem unique_configurationSpace_punit (i : ℕ) (hi : i ≤ 1) :
    Nonempty (TopCat.configurationSpace (Fin i) PUnit) ∧
      Subsingleton (TopCat.configurationSpace (Fin i) PUnit) :=
  ⟨⟨⟨fun _ ↦ PUnit.unit, fun a b _ ↦ Fin.ext (by have := a.2; have := b.2; omega)⟩⟩,
    ⟨fun _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩⟩

/-- The configuration space of a single point in `X` is homeomorphic to `X`.
Catalogue: qt-def-ordered-configuration-space. -/
theorem nonempty_homeomorph_configurationSpace_one (X : Type u) [TopologicalSpace X] :
    Nonempty (TopCat.configurationSpace (Fin 1) X ≃ₜ X) :=
  ⟨{ toFun := fun c ↦ c.1 0
     invFun := fun x ↦ ⟨fun _ ↦ x, fun a b _ ↦ Subsingleton.elim a b⟩
     left_inv := fun c ↦ Subtype.ext (funext fun k ↦ congrArg c.1 (Subsingleton.elim 0 k))
     right_inv := fun _ ↦ rfl
     continuous_toFun := (continuous_apply 0).comp continuous_subtype_val
     continuous_invFun := (continuous_pi fun _ ↦ continuous_id).subtype_mk _ }⟩

/-- The configuration `(0, (t, t))` of two points of `ℝ²`, `t ≠ 0`. -/
def planePair (t : ℝ) (ht : t ≠ 0) : TopCat.configurationSpace (Fin 2) (Fin 2 → ℝ) :=
  ⟨fun k _ ↦ t * (k : ℕ), fun a b h ↦
    Fin.ext (by exact_mod_cast mul_left_cancel₀ ht (congrFun h 0))⟩

/-- Characterisation: in `X_2` a configuration and its relabelling `(z₂, z₁)` are the same point.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
theorem planeConfigurationSpace_mk_swap (c : TopCat.configurationSpace (Fin 2) (Fin 2 → ℝ)) :
    PlaneConfigurationSpace.mk c =
      PlaneConfigurationSpace.mk ⟨c.1 ∘ Equiv.swap 0 1, c.2.comp (Equiv.injective _)⟩ :=
  Quot.sound ⟨Equiv.swap 0 1, rfl⟩

/-- Degenerate: `X_0` is a single point.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
theorem unique_planeConfigurationSpace_zero :
    Nonempty (PlaneConfigurationSpace 0) ∧ Subsingleton (PlaneConfigurationSpace 0) :=
  ⟨⟨PlaneConfigurationSpace.mk ⟨Fin.elim0, fun a ↦ a.elim0⟩⟩,
    ⟨fun x y ↦ Quot.ind (β := fun x ↦ x = y) (fun a ↦ Quot.ind (β := fun y ↦ Quot.mk _ a = y)
      (fun _ ↦ congrArg (Quot.mk _) (Subtype.ext (funext fun k ↦ k.elim0))) y) x⟩⟩

/-- Non-instance: `X_2` is not a point; configurations with different underlying sets differ.
Catalogue: qt-con-configuration-space-of-n-points-in-the-plane. -/
theorem planeConfigurationSpace_mk_ne :
    PlaneConfigurationSpace.mk (planePair 1 one_ne_zero) ≠
      PlaneConfigurationSpace.mk (planePair 2 two_ne_zero) := by
  intro h
  have hr : Set.range (planePair 1 one_ne_zero).1 = Set.range (planePair 2 two_ne_zero).1 :=
    congrArg (Quot.lift (fun c : TopCat.configurationSpace (Fin 2) (Fin 2 → ℝ) ↦ Set.range c.1)
      (by rintro f g ⟨σ, hσ⟩; rw [hσ]; exact (σ.surjective.range_comp _).symm)) h
  have hmem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ Set.range (planePair 2 two_ne_zero).1 :=
    hr ▸ ⟨1, funext fun _ ↦ by
      simp only [planePair, one_mul, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.cast_one]⟩
  obtain ⟨k, hk⟩ := hmem
  have := congrFun hk 0
  fin_cases k <;>
    simp only [planePair, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.mod_succ, CharP.cast_eq_zero, Nat.cast_one, mul_zero, mul_one, zero_ne_one,
      OfNat.ofNat_ne_one] at this

/-- The configuration `(a, ¬a)` of two points of `Bool`. -/
def boolPair (a : Bool) : TopCat.configurationSpace (Fin 2) Bool :=
  ⟨![a, !a], by cases a <;> decide⟩

/-- `pt ⊔ P → Conf_P(pt)`, the empty configuration and the point labeled by `p`. -/
def punitLabeled (P : Type) : Option P → LabeledConfigurationSpace PUnit P
  | none => LabeledConfigurationSpace.mk 0 (⟨Fin.elim0, fun a ↦ a.elim0⟩, Fin.elim0)
  | some p => LabeledConfigurationSpace.mk 1
      (⟨fun _ ↦ PUnit.unit, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦ p)

/-- `Conf_P(pt) ≅ 𝟙 ⊔ P` (only `j = 0, 1` contribute), as a bijection `pt ⊔ P → Conf_P(pt)`.
Catalogue: qt-def-labeled-configuration-space. -/
theorem bijective_punitLabeled (P : Type) : Bijective (punitLabeled P) := by
  constructor
  · rintro (_ | p) (_ | p') h
    · rfl
    · exact absurd (show (0 : ℕ) = 1 from congrArg Sigma.fst h) (by decide)
    · exact absurd (show (1 : ℕ) = 0 from congrArg Sigma.fst h) (by decide)
    · exact congrArg some (congrArg (Quot.lift
        (fun x : TopCat.configurationSpace (Fin 1) PUnit × (Fin 1 → P) ↦ x.2 0)
        (by rintro x y ⟨σ, -, h2⟩; rw [h2]; exact congrArg x.2 (Subsingleton.elim _ _)))
        (eq_of_heq (Sigma.mk.inj h).2))
  · rintro ⟨j, q⟩
    induction q using Quot.ind with
    | mk x =>
      rcases j with _ | _ | j
      · exact ⟨none, congrArg (fun y ↦ (⟨0, Quot.mk _ y⟩ : LabeledConfigurationSpace PUnit P))
          (Prod.ext (Subtype.ext (funext fun k ↦ k.elim0)) (funext fun k ↦ k.elim0))⟩
      · exact ⟨some (x.2 0),
          congrArg (fun y ↦ (⟨1, Quot.mk _ y⟩ : LabeledConfigurationSpace PUnit P))
          (Prod.ext (Subtype.ext (funext fun _ ↦ rfl))
            (funext fun k ↦ congrArg x.2 (Subsingleton.elim 0 k)))⟩
      · exact absurd (congrArg Fin.val (x.1.2 (Subsingleton.elim (x.1.1 0) (x.1.1 1))))
          (by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, zero_ne_one,
            not_false_eq_true])

/-- Characterisation: `Σ_j` acts diagonally; `((a, b), (p, q))` and `((b, a), (q, p))` coincide.
Catalogue: qt-def-labeled-configuration-space. -/
theorem labeledConfigurationSpace_mk_swap {P : Type} (p q : P) :
    (LabeledConfigurationSpace.mk 2 (boolPair false, ![p, q]) : LabeledConfigurationSpace Bool P) =
      LabeledConfigurationSpace.mk 2 (boolPair true, ![q, p]) :=
  congrArg (Sigma.mk 2) (Quot.sound ⟨Equiv.swap 0 1, funext fun k ↦ by fin_cases k <;> rfl,
    funext fun k ↦ by fin_cases k <;> rfl⟩)

/-- Non-instance: permuting the points but not their labels changes the labeled configuration.
Catalogue: qt-def-labeled-configuration-space. -/
theorem labeledConfigurationSpace_mk_ne :
    (LabeledConfigurationSpace.mk 2 (boolPair false, ![false, true]) :
        LabeledConfigurationSpace Bool Bool) ≠
      LabeledConfigurationSpace.mk 2 (boolPair true, ![false, true]) := by
  intro h
  have hr : (Set.range fun k : Fin 2 ↦ ((boolPair false).1 k, (![false, true] : Fin 2 → Bool) k)) =
      Set.range fun k : Fin 2 ↦ ((boolPair true).1 k, (![false, true] : Fin 2 → Bool) k) :=
    congrArg (Quot.lift (fun x : TopCat.configurationSpace (Fin 2) Bool × (Fin 2 → Bool) ↦
      Set.range fun k ↦ (x.1.1 k, x.2 k))
    (by
      rintro x y ⟨σ, h1, h2⟩
      rw [h1, h2]; exact (σ.surjective.range_comp fun k ↦ (x.1.1 k, x.2 k)).symm))
    (eq_of_heq (Sigma.mk.inj h).2)
  have hmem : ((false, false) : Bool × Bool) ∈
      Set.range fun k : Fin 2 ↦ ((boolPair false).1 k, (![false, true] : Fin 2 → Bool) k) :=
    ⟨0, rfl⟩
  rw [hr] at hmem
  obtain ⟨k, hk⟩ := hmem
  fin_cases k <;>
    simp only [boolPair, Bool.not_true, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, Bool.true_eq_false, and_true,
      and_false] at hk

/-- Topology: the map `Conf^j(M) × P^j → Conf_P(M)` onto the `j`-th summand is continuous.
Catalogue: qt-def-labeled-configuration-space. -/
theorem continuous_labeled_mk (M P : Type) [TopologicalSpace M] [TopologicalSpace P] (j : ℕ) :
    Continuous (LabeledConfigurationSpace.mk (M := M) (P := P) j) :=
  continuous_sigmaMk.comp continuous_quot_mk

/-- Topology: the `j`-th summand `(Conf^j(M) × P^j)_{Σ_j}` is open in `Conf_P(M)`.
Catalogue: qt-def-labeled-configuration-space. -/
theorem isOpen_labeled_summand (M P : Type) [TopologicalSpace M] [TopologicalSpace P] (j : ℕ) :
    IsOpen {x : LabeledConfigurationSpace M P | x.1 = j} :=
  isOpen_sigma_fst_preimage {j}

/-- `Conf_P(pt) ≅ 𝟙 ⊔ P` as spaces (only `j = 0, 1` contribute), a homeomorphism.
Catalogue: qt-def-labeled-configuration-space. -/
theorem nonempty_homeomorph_labeledConfigurationSpace_punit (P : Type) [TopologicalSpace P] :
    Nonempty (LabeledConfigurationSpace PUnit P ≃ₜ PUnit ⊕ P) := by
  have he (j : ℕ) : IsEmpty (TopCat.configurationSpace (Fin (j + 2)) PUnit) :=
    ⟨fun c ↦ absurd (congrArg Fin.val (c.2 (Subsingleton.elim (c.1 0) (c.1 1))))
      (by simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, zero_ne_one,
        not_false_eq_true])⟩
  let f : (j : ℕ) → TopCat.configurationSpace (Fin j) PUnit × (Fin j → P) → PUnit ⊕ P
    | 0 => fun _ ↦ .inl PUnit.unit
    | 1 => fun x ↦ .inr (x.2 0)
    | j + 2 => fun x ↦ (he j).elim x.1
  have hf : ∀ j x y, (∃ σ : Equiv.Perm (Fin j), y.1.1 = x.1.1 ∘ σ ∧ y.2 = x.2 ∘ σ) →
      f j x = f j y := by
    rintro (_ | _ | j) x y ⟨σ, -, h2⟩
    · rfl
    · exact congrArg Sum.inr (by rw [h2]; exact congrArg x.2 (Subsingleton.elim (α := Fin 1) _ _))
    · exact (he j).elim x.1
  let g : LabeledConfigurationSpace PUnit P → PUnit ⊕ P := fun x ↦ Quot.lift (f x.1) (hf x.1) x.2
  refine ⟨{ toFun := g
            invFun := Sum.elim (fun _ ↦ LabeledConfigurationSpace.mk 0
                (⟨Fin.elim0, fun a ↦ a.elim0⟩, Fin.elim0))
              (fun p ↦ LabeledConfigurationSpace.mk 1
                (⟨fun _ ↦ PUnit.unit, fun a b _ ↦ Subsingleton.elim a b⟩, fun _ ↦ p))
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · rintro ⟨j, q⟩
    induction q using Quot.ind with
    | mk x =>
      rcases j with _ | _ | j
      · exact congrArg (fun y ↦ (⟨0, Quot.mk _ y⟩ : LabeledConfigurationSpace PUnit P))
          (Prod.ext (Subtype.ext (funext fun k ↦ k.elim0)) (funext fun k ↦ k.elim0))
      · exact congrArg (fun y ↦ (⟨1, Quot.mk _ y⟩ : LabeledConfigurationSpace PUnit P))
          (Prod.ext (Subtype.ext (funext fun _ ↦ rfl))
            (funext fun k ↦ congrArg x.2 (Subsingleton.elim 0 k)))
      · exact (he j).elim x.1
  · rintro (_ | p) <;> rfl
  · refine continuous_sigma fun j ↦ ?_
    change Continuous (Quot.lift (f j) (hf j))
    refine continuous_quot_lift _ ?_
    rcases j with _ | _ | j
    · exact continuous_const
    · exact continuous_inr.comp ((continuous_apply 0).comp continuous_snd)
    · exact continuous_iff_continuousAt.2 fun x ↦ (he j).elim x.1
  · exact continuous_const.sumElim ((continuous_sigmaMk.comp continuous_quot_mk).comp
      (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)))

/-- Degenerate: `Conf_0(M, A) = S⁰`, two points, for every `M` and `A`.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem relativeConfigurationSpace_zero {M : Type u} [TopologicalSpace M] (A : Set M)
    (c : TopCat.configurationSpace (Fin 0) M) :
    (RelativeConfigurationSpace.mk c : RelativeConfigurationSpace 0 M A) ≠
      RelativeConfigurationSpace.base ∧
    ∀ x : RelativeConfigurationSpace 0 M A,
      x = RelativeConfigurationSpace.mk c ∨ x = RelativeConfigurationSpace.base := by
  refine ⟨fun h ↦ ?_, fun x ↦ ?_⟩
  · have := congrArg (Quot.lift (fun x : TopCat.configurationSpace (Fin 0) M ⊕ Unit ↦
        Sum.elim (fun c ↦ ∃ k, c.1 k ∈ A) (fun _ ↦ True) x)
      (by rintro x y ⟨c, hx, hy, hk⟩; subst hx hy; exact eq_true hk)) h
    simp only [IsEmpty.exists_iff, RelativeConfigurationSpace.mk, Sum.elim_inl,
      RelativeConfigurationSpace.base, Sum.elim_inr, eq_iff_iff, iff_true] at this
  · induction x using Quot.ind with
    | mk y =>
      rcases y with d | ⟨⟩
      · exact .inl (congrArg (fun d ↦ Quot.mk _ (Sum.inl d)) (Subtype.ext (funext fun k ↦ k.elim0)))
      · exact .inr rfl

/-- Characterisation: a configuration with one point in `A` (and one outside) is collapsed.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem relativeConfigurationSpace_mk_eq_base :
    (RelativeConfigurationSpace.mk (boolPair true) : RelativeConfigurationSpace 2 Bool {true}) =
      RelativeConfigurationSpace.base :=
  Quot.sound ⟨boolPair true, rfl, rfl, 0, rfl⟩

/-- Non-instance: a configuration with no point in `A` is not the base point.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem relativeConfigurationSpace_mk_ne_base {i : ℕ} {M : Type u} [TopologicalSpace M]
    {A : Set M}
    (c : TopCat.configurationSpace (Fin i) M) (hc : ∀ k, c.1 k ∉ A) :
    (RelativeConfigurationSpace.mk c : RelativeConfigurationSpace i M A) ≠
      RelativeConfigurationSpace.base := by
  intro h
  have := congrArg (Quot.lift (fun x : TopCat.configurationSpace (Fin i) M ⊕ Unit ↦
      Sum.elim (fun c ↦ ∃ k, c.1 k ∈ A) (fun _ ↦ True) x)
    (by rintro x y ⟨c, hx, hy, hk⟩; subst hx hy; exact eq_true hk)) h
  simp only [RelativeConfigurationSpace.mk, Sum.elim_inl, RelativeConfigurationSpace.base,
    Sum.elim_inr, eq_iff_iff, iff_true] at this
  obtain ⟨k, hk⟩ := this
  exact hc k hk

/-- Agreement: for a manifold without boundary (`ℝ`), `Conf_i(M, ∂M) = Conf_i(M)₊`; the map from
`Conf_i(M)` is injective.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem injective_boundaryRelative_mk_real (i : ℕ) :
    Injective (RelativeConfigurationSpace.mk :
      TopCat.configurationSpace (Fin i) ℝ → BoundaryRelativeConfigurationSpace 𝓘(ℝ, ℝ) ℝ i) := by
  intro c d h
  have key : ∀ x y, Relation.EqvGen (fun x y : TopCat.configurationSpace (Fin i) ℝ ⊕ Unit ↦
      ∃ c : TopCat.configurationSpace (Fin i) ℝ, x = .inl c ∧ y = .inr () ∧
        ∃ k, c.1 k ∈ 𝓘(ℝ, ℝ).boundary ℝ) x y → x = y := fun x y hxy ↦ by
    induction hxy with
    | rel x y hr =>
      obtain ⟨c, -, -, k, hk⟩ := hr
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hk
      exact absurd hk (Set.notMem_empty _)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Sum.inl_injective (key _ _ (Quot.eqvGen_exact h))

/-- Topology: the map `Conf_i(M) → Conf_i(M, A)` is continuous.
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem continuous_relative_mk (i : ℕ) (M : Type) [TopologicalSpace M] (A : Set M) :
    Continuous (RelativeConfigurationSpace.mk :
      TopCat.configurationSpace (Fin i) M → RelativeConfigurationSpace i M A) :=
  continuous_quot_mk.comp continuous_inl

/-- Topology: for `A = ∅` the base point of `Conf_i(M, ∅) = Conf_i(M)₊` is closed (for `i = 0`,
one of the two points of `S⁰`).
Catalogue: qt-def-configuration-space-relative-to-the-boundary. -/
theorem isClosed_relative_base_empty (i : ℕ) (M : Type) [TopologicalSpace M] :
    IsClosed {(RelativeConfigurationSpace.base : RelativeConfigurationSpace i M ∅)} := by
  let g : RelativeConfigurationSpace i M ∅ → Bool :=
    Quot.lift (Sum.elim (fun _ ↦ false) (fun _ ↦ true))
      (by rintro _ _ ⟨c, -, -, k, hk⟩; exact absurd hk (Set.notMem_empty _))
  have hg : Continuous g :=
    continuous_quot_lift _ (continuous_const.sumElim continuous_const)
  have he : {(RelativeConfigurationSpace.base : RelativeConfigurationSpace i M ∅)} =
      g ⁻¹' {true} := by
    ext x
    induction x using Quot.ind with
    | mk y =>
      rcases y with c | ⟨⟩
      · constructor
        · intro h
          exact absurd (congrArg g h) Bool.false_ne_true
        · intro h
          exact absurd h Bool.false_ne_true
      · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [he]
  exact (isClosed_discrete _).preimage hg

/-- The arrow `∅ → pt` in `Type`. -/
def emptyToPoint : Arrow Type := Arrow.mk (TypeCat.ofHom fun x : PEmpty ↦ x.elim : PEmpty ⟶ PUnit)

/-- Degenerate: `□ⁿ(∅ → pt) = ∅` for every `n`, including `□⁰ = ∅`.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem isEmpty_pushoutProductPow_emptyToPoint (n : ℕ) :
    IsEmpty (Arrow.pushoutProductPow emptyToPoint n).left := by
  induction n with
  | zero => exact ⟨fun x ↦ (initial.to PEmpty x).elim⟩
  | succ n ih =>
    have g : (Arrow.pushoutProductPow emptyToPoint (n + 1)).left ⟶ PEmpty :=
      pushout.desc
        (TypeCat.ofHom fun p : PUnit × (Arrow.pushoutProductPow emptyToPoint n).left ↦ ih.elim p.2)
        (TypeCat.ofHom fun p : PEmpty × (Arrow.pushoutProductPow emptyToPoint n).right ↦ p.1.elim)
        (ConcreteCategory.hom_ext _ _ fun p ↦ (p.1 : PEmpty).elim)
    exact ⟨fun x ↦ (g x).elim⟩

/-- Characterisation: `∧¹(f) ≅ f` in a cartesian closed category with pushouts and `∅`.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem nonempty_pushoutProductPow_one_iso {C : Type u} [Category.{u} C]
    [CartesianMonoidalCategory C] [MonoidalClosed C] [HasPushouts C] [HasInitial C]
    (f : Arrow C) : Nonempty (Arrow.pushoutProductPow f 1 ≅ f) :=
  ⟨Arrow.PushoutProduct.rightUnitor f⟩

/-- The arrow `∅ → Y` in `Type`. -/
def emptyTo (Y : Type) : Arrow Type := Arrow.mk (TypeCat.ofHom fun x : PEmpty ↦ x.elim : PEmpty ⟶ Y)

/-- Degenerate: for `f = (∅ → Y)` in `Type`, `σⁿ(f)` has empty source, `Symⁿ(Y; ∅) = ∅`.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem isEmpty_relSymPow_emptyTo (Y : Type) (n : ℕ) : IsEmpty (Arrow.relSymPow (emptyTo Y) n) := by
  have hP : IsEmpty (Arrow.pushoutProductPow (emptyTo Y) n).left := by
    induction n with
    | zero => exact ⟨fun x ↦ (initial.to PEmpty x).elim⟩
    | succ n ih =>
      have g : (Arrow.pushoutProductPow (emptyTo Y) (n + 1)).left ⟶ PEmpty :=
        pushout.desc
          (TypeCat.ofHom fun p : Y × (Arrow.pushoutProductPow (emptyTo Y) n).left ↦ ih.elim p.2)
          (TypeCat.ofHom fun p : PEmpty × (Arrow.pushoutProductPow (emptyTo Y) n).right ↦
            p.1.elim)
          (ConcreteCategory.hom_ext _ _ fun p ↦ (p.1 : PEmpty).elim)
      exact ⟨fun x ↦ (g x).elim⟩
  exact ⟨fun x ↦ (Multicoequalizer.desc
    (Arrow.pushoutProductPowSwapIndex (emptyTo Y) n Arrow.leftFunc) PEmpty
    (fun _ ↦ TypeCat.ofHom fun y ↦ hP.elim y)
    (fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ hP.elim p) x).elim⟩

/-- Characterisation: `σ¹(f) ≅ f` (`Σ_1` is trivial) in a cartesian closed symmetric monoidal
category with finite colimits.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem nonempty_symPowMap_one_iso {C : Type u} [Category.{u} C]
    [CartesianMonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] [HasFiniteColimits C]
    (f : Arrow C) : Nonempty (Arrow.mk (Arrow.symPowMap f 1) ≅ f) := by
  let e (F : Arrow C ⥤ C) : multicoequalizer (Arrow.pushoutProductPowSwapIndex f 1 F) ≅
      F.obj (Arrow.pushoutProductPow f 1) :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
      (Multicofork.IsColimit.mk
        (Multicofork.ofπ (Arrow.pushoutProductPowSwapIndex f 1 F) _ (fun _ ↦ 𝟙 _)
          (fun a : Fin 0 ↦ a.elim0))
        (fun E ↦ E.π ()) (fun _ _ ↦ Category.id_comp _)
        (fun _ m hm ↦ (Category.id_comp m).symm.trans (hm ())))
  exact ⟨(Arrow.isoMk (f := Arrow.pushoutProductPow f 1) (g := Arrow.mk (Arrow.symPowMap f 1))
    (e Arrow.leftFunc).symm (e Arrow.rightFunc).symm
    (Multicoequalizer.π_desc (Arrow.pushoutProductPowSwapIndex f 1 Arrow.leftFunc)
      (Arrow.symPow f 1) (fun _ ↦ (Arrow.pushoutProductPow f 1).hom ≫
        Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex f 1 Arrow.rightFunc) ()) _ ())).symm ≪≫
    Arrow.PushoutProduct.rightUnitor f⟩

/-- The element `(a, (b, *))` of `Y^⊗2 = Y ⊗ (Y ⊗ 𝟙)`, the target of `∧²(∅ → Y)`. -/
def tensorPair (Y : Type) (a b : Y) : (Arrow.pushoutProductPow (emptyTo Y) 2).right :=
  (a, (b, PUnit.unit))

/-- Characterisation: `Σ_2` acts on `Y^⊗2` by exchanging the factors, so `(a, b)` and `(b, a)`
have the same class in `Sym²(Y)`, for `f = (∅ → Y)` in `Type`.
Catalogue: qt-not-pushout-product-leibniz-tensor-product. -/
theorem symPow_two_swap (Y : Type) (a b : Y) :
    Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc) ()
        (tensorPair Y a b) =
      Multicoequalizer.π (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc) ()
        (tensorPair Y b a) := by
  have hs : (Arrow.pushoutProductPowSwap (emptyTo Y) 2 0 (by omega)).hom.right
      (tensorPair Y b a) = tensorPair Y a b := rfl
  have h := congrArg (fun g ↦ g (tensorPair Y b a)) (Multicoequalizer.condition
    (Arrow.pushoutProductPowSwapIndex (emptyTo Y) 2 Arrow.rightFunc) ⟨0, by omega⟩)
  exact (congrArg _ hs).symm.trans h.symm

/-- Non-instance: the fold map `⟨2⟩ → ⟨1⟩` is not a morphism of `E₀^⊗`.
Catalogue: qt-con-multiplication-map-on-e-0. -/
theorem not_e0_fold : ¬ FinPointed.e0 (FinPointed.fold 2) :=
  fun h ↦ absurd (h (some 0) (some 1) rfl (Option.some_ne_none _)) (by decide)

/-- Instance: `⟨2⟩ → ⟨0⟩` (everything to the base point) is a morphism of `E₀^⊗`: the fibre over
the base point, here of two elements, is unrestricted.
Catalogue: qt-con-multiplication-map-on-e-0. -/
theorem e0_toBase : FinPointed.e0 (FinPointed.ofPartial fun _ : Fin 2 ↦ (none : Option (Fin 0))) :=
  fun a _ _ hn ↦ by rcases a with _ | a <;> exact absurd rfl hn

/-- The `E₀^⊗`-morphism `⟨1⟩ → ⟨2⟩`, `1 ↦ 2`. -/
def e0OneToTwo : (⟨FinPointed.of 1⟩ : FinPointed.E0Tensor) ⟶ ⟨FinPointed.of 2⟩ :=
  ⟨FinPointed.ofPartial fun _ ↦ some 1, fun a b h hn ↦ by
    rcases a with _ | a
    · exact absurd rfl hn
    rcases b with _ | b
    · exact absurd h hn
    exact congrArg some (Subsingleton.elim a b)⟩

/-- Test (Lurie's indexing `γ(an + b − n) = (α a, β b)`): for `α : ⟨1⟩ → ⟨2⟩`, `1 ↦ 2`, and
`β = id_⟨2⟩`, the `E₀`-multiplication `α ∧ β : ⟨2⟩ → ⟨4⟩` sends `1 ↦ 3`, `2 ↦ 4` (0-indexed:
`0 ↦ 2`, `1 ↦ 3`).
Catalogue: qt-con-multiplication-map-on-e-0. -/
theorem e0Tensor_smash_apply_example :
    (FinPointed.E0Tensor.smash.map (X := (⟨FinPointed.of 1⟩, ⟨FinPointed.of 2⟩))
        (Y := (⟨FinPointed.of 2⟩, ⟨FinPointed.of 2⟩)) (e0OneToTwo, 𝟙 _)).hom.hom.toFun
        (some (0 : Fin 2)) = (some (2 : Fin 4)) ∧
      (FinPointed.E0Tensor.smash.map (X := (⟨FinPointed.of 1⟩, ⟨FinPointed.of 2⟩))
        (Y := (⟨FinPointed.of 2⟩, ⟨FinPointed.of 2⟩)) (e0OneToTwo, 𝟙 _)).hom.hom.toFun
        (some (1 : Fin 2)) = (some (3 : Fin 4)) :=
  ⟨rfl, rfl⟩

/-- Characterisation: the `E₀`-multiplication of the identities of `⟨2⟩` and `⟨3⟩` is the
identity of `⟨6⟩`.
Catalogue: qt-con-multiplication-map-on-e-0. -/
theorem e0Tensor_smash_id :
    (FinPointed.E0Tensor.smash.map (X := (_, _)) (Y := (_, _))
      (𝟙 (⟨FinPointed.of 2⟩ : FinPointed.E0Tensor),
        𝟙 (⟨FinPointed.of 3⟩ : FinPointed.E0Tensor))).hom =
        FinPointed.ofPartial (m := 2 * 3) (n := 2 * 3) some := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ ?_))
  rcases o with _ | k
  · rfl
  · revert k; decide

/-- Agreement: the `E₀`-multiplication lifts the smash product `FinPointed.smash` of `Fin_*`.
Catalogue: qt-con-multiplication-map-on-e-0. -/
theorem e0Tensor_smash_comp_inclusion :
    FinPointed.E0Tensor.smash ⋙ wideSubcategoryInclusion FinPointed.e0 =
      (wideSubcategoryInclusion FinPointed.e0).prod (wideSubcategoryInclusion FinPointed.e0) ⋙
        FinPointed.smash :=
  rfl

/-- Agreement: `FinPointed.smash` on `ofPartial α, ofPartial β` is `ofPartial (finSmash α β)`.
Catalogue: qt-con-multiplication-map-on-e-0. -/
theorem finPointed_smash_ofPartial {m m' n n' : ℕ} (α : Fin m → Option (Fin m'))
    (β : Fin n → Option (Fin n')) :
    FinPointed.smash.map ((FinPointed.ofPartial α, FinPointed.ofPartial β) :
        (FinPointed.of m, FinPointed.of n) ⟶ (FinPointed.of m', FinPointed.of n')) =
      FinPointed.ofPartial (m := m * n) (n := m' * n') (finSmash α β) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ ?_))
  rcases o with _ | k <;> rfl

/-- Agreement: `IsE0Hom α` is the `E₀^⊗` condition on `ofPartial α`.
Catalogue: qt-con-multiplication-map-on-e-0. -/
theorem isE0Hom_iff_e0 {m n : ℕ} (α : Fin m → Option (Fin n)) :
    IsE0Hom α ↔ FinPointed.e0 (FinPointed.ofPartial α) := by
  refine ⟨fun h a b hab hn ↦ ?_, fun h a b j ha hb ↦ ?_⟩
  · rcases a with _ | a
    · exact absurd rfl hn
    rcases b with _ | b
    · exact absurd hab hn
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hn
    exact congrArg some (h a b j hj (hab.symm.trans hj))
  · refine Option.some_injective _ (h (some a) (some b) (ha.trans hb.symm) ?_)
    change α a ≠ none
    rw [ha]; exact Option.some_ne_none _

end ConfigurationSpaceBasicSanity

end
