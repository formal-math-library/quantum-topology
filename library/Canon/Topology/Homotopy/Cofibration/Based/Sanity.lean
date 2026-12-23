import Canon.Topology.Homotopy.Cofibration.Based
import Canon.Topology.Constructions.SmashProduct

universe u

open CategoryTheory Topology unitInterval

namespace ReducedCylinder

/-- Degenerate case: the reduced cylinder on the one-point space is a point.
Catalogue: ht-def-reduced-cylinder. -/
theorem subsingleton_punit : Subsingleton (ReducedCylinder PUnit.unit.{u + 1}) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  exact Quot.sound ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Off the basepoint the line `{x} × I` is not collapsed: `[x, 0] ≠ [x, 1]` for `x ≠ x₀`.
Catalogue: ht-def-reduced-cylinder. -/
theorem incl_zero_ne_incl_one {X : Type u} [TopologicalSpace X] {x₀ x : X} (hx : x ≠ x₀) :
    incl x₀ 0 x ≠ incl x₀ 1 x := by
  classical
  intro h
  have := congrArg (Quot.lift (fun p : X × I ↦ if p.1 = x₀ then (0 : ℝ) else (p.2 : ℝ))
    fun a b hab ↦ by simp_all) h
  simp [incl, hx] at this

/-- A based homotopy `F : f ≃ g` rel `x₀` is a based map `X ∧ I₊ → Y`, `[x, t] ↦ F(t, x)`.
Catalogue: ht-def-reduced-cylinder. -/
theorem exists_of_basedHomotopy {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {f g : C(X, Y)} (F : ContinuousMap.BasedHomotopy f g x₀ y₀) :
    ∃ h : ContinuousMap.BasedMap (pt x₀) y₀, ∀ x t, h.1 (incl x₀ t x) = F (t, x) := by
  have key : ∀ t, F (t, x₀) = y₀ := fun t ↦ F.prop t (Set.mem_singleton x₀)
  refine ⟨⟨⟨Quot.lift (fun p : X × I ↦ F (p.2, p.1)) fun a b hab ↦ ?_,
    continuous_quot_lift _ (F.continuous.comp continuous_swap)⟩, key 0⟩, fun _ _ ↦ rfl⟩
  obtain ⟨h1, h2⟩ := hab
  simp only [h1, h2, key]

/-- Agreement with Canon's smash product: `X ∧ I₊` is homeomorphic to
`SmashProduct x₀ (Sum.inr PUnit.unit : I ⊕ PUnit)`, with `I₊ = I ⊔ *` based at the added point,
by `[x, t] ↦ x ∧ t`.
Catalogue: ht-def-reduced-cylinder. -/
theorem exists_homeomorph_smashProduct {X : Type u} [TopologicalSpace X] (x₀ : X) :
    ∃ e : ReducedCylinder x₀ ≃ₜ SmashProduct x₀ (Sum.inr PUnit.unit : I ⊕ PUnit.{1}),
      ∀ x t, e (incl x₀ t x) = SmashProduct.mk _ _ x (Sum.inl t) := by
  let g : X × (I ⊕ PUnit.{1}) → ReducedCylinder x₀ := fun p ↦
    Sum.elim (fun q : X × I ↦ Quot.mk _ q) (fun _ ↦ pt x₀) (Homeomorph.prodSumDistrib p)
  have hg : Continuous g :=
    (continuous_quot_mk.sumElim continuous_const).comp Homeomorph.prodSumDistrib.continuous
  have hpt : ∀ p : X × (I ⊕ PUnit.{1}), p.1 = x₀ ∨ p.2 = Sum.inr PUnit.unit → g p = pt x₀ := by
    rintro ⟨x, t | ⟨⟩⟩ hp
    · obtain rfl : x = x₀ := hp.resolve_right Sum.inl_ne_inr
      exact Quot.sound ⟨rfl, rfl⟩
    · rfl
  refine ⟨{
    toFun := Quot.lift (fun p : X × I ↦ SmashProduct.mk _ _ p.1 (Sum.inl p.2))
      fun a b h ↦ Quot.sound ⟨.inl h.1, .inl h.2⟩
    invFun := Quot.lift g fun p q hpq ↦ (hpt p hpq.1).trans (hpt q hpq.2).symm
    left_inv := fun a ↦ by induction a using Quot.ind; rfl
    right_inv := fun a ↦ by
      induction a using Quot.ind with
      | mk p =>
        obtain ⟨x, t | ⟨⟩⟩ := p
        · rfl
        · exact Quot.sound ⟨.inl rfl, .inr rfl⟩
    continuous_toFun := continuous_quot_lift _ <|
      (continuous_quot_mk (X := X × (I ⊕ PUnit.{1}))).comp
        (continuous_fst.prodMk (continuous_inl.comp continuous_snd))
    continuous_invFun := continuous_quot_lift _ hg }, fun _ _ ↦ rfl⟩

end ReducedCylinder

/-- Evaluation at `0`, `p₀ : F(I₊, Y) → Y`, is surjective (the constant paths); it is constant on
the based path space and on the loop space.
Catalogue: ht-def-reduced-cocylinder. -/
theorem reducedCocylinder_eval_zero_surjective {Y : Type u} [TopologicalSpace Y] (y₀ : Y) :
    Function.Surjective fun γ : (reducedCocylinder y₀).right ↦ (show C(I, Y) from γ) 0 :=
  fun y ↦ ⟨show C(I, Y) from .const I y, rfl⟩

/-- Exponential law, easy half: for a map `h : X → F(I₊, Y)` the adjoint `X × I → Y`,
`(x, t) ↦ h(x)(t)`, is continuous.
Catalogue: ht-def-reduced-cocylinder. -/
theorem continuous_uncurry_reducedCocylinder {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (y₀ : Y) (h : C(X, (reducedCocylinder y₀).right)) :
    Continuous fun p : X × I ↦ (show C(I, Y) from h p.1) p.2 :=
  (show C(X, C(I, Y)) from h).continuous.fst'.eval continuous_snd

/-- A based homotopy `F : f ≃ g` rel `x₀` is a based map `X → F(I₊, Y)`, `x ↦ (t ↦ F(t, x))`.
Catalogue: ht-def-reduced-cocylinder. -/
theorem exists_reducedCocylinder_of_basedHomotopy {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} {f g : C(X, Y)}
    (F : ContinuousMap.BasedHomotopy f g x₀ y₀) :
    ∃ h : ContinuousMap.BasedMap x₀ (reducedCocylinder y₀).pt,
      ∀ x t, (show C(I, Y) from h.1 x) t = F (t, x) := by
  have hc : (F.toContinuousMap.comp ContinuousMap.prodSwap).curry x₀ = .const I y₀ := by
    ext t
    exact F.prop t (Set.mem_singleton x₀)
  exact ⟨⟨show C(X, C(I, Y)) from (F.toContinuousMap.comp ContinuousMap.prodSwap).curry, hc⟩,
    fun _ _ ↦ rfl⟩

/-- Degenerate case: the reduced cocylinder on the one-point space is a point.
Catalogue: ht-def-reduced-cocylinder. -/
theorem reducedCocylinder_punit_subsingleton :
    Subsingleton (reducedCocylinder PUnit.unit.{u + 1}).right :=
  ⟨fun _ _ ↦ ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _⟩

namespace ContinuousMap

/-- The inclusion `* → X` of the basepoint is a based cofibration, for every based space
`(X, x₀)` (the source asks it for nondegenerately based `X`; no such hypothesis is needed).
Catalogue: ht-def-cofibration-3. -/
theorem isBasedCofibration_const {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IsBasedCofibration (⟨.const PUnit.{u + 1} x₀, rfl⟩ : BasedMap PUnit.unit x₀) := by
  intro Z _ z₀ φ h _
  have hc : ((φ.1.comp ContinuousMap.fst : C(X × I, Z)).curry x₀ : C(I, Z)) = .const I z₀ := by
    ext t
    exact φ.2
  refine ⟨⟨show C(X, C(I, Z)) from (φ.1.comp ContinuousMap.fst : C(X × I, Z)).curry, hc⟩,
    fun a ↦ ?_, fun x ↦ rfl⟩
  cases a
  exact hc.trans h.2.symm

/-- Non-instance: the based collapse `(Bool, false) → *` is not a based cofibration.
Catalogue: ht-def-cofibration-3. -/
theorem not_isBasedCofibration_bool :
    ¬ IsBasedCofibration (⟨.const Bool PUnit.unit, rfl⟩ : BasedMap false PUnit.unit.{1}) := by
  intro hc
  obtain ⟨l, hl, -⟩ := hc (I : Type) 0 ⟨.const PUnit 0, rfl⟩
    ⟨show C(Bool, C(I, I)) from
      ⟨fun b ↦ bif b then ContinuousMap.id I else .const I 0, continuous_of_discreteTopology⟩, rfl⟩
    fun b ↦ by cases b <;> rfl
  have h1 : (1 : I) = 0 := congrArg (fun γ : (reducedCocylinder (0 : I)).right ↦
    (show C(I, I) from γ) 1) ((hl true).symm.trans (hl false))
  exact absurd (congrArg Subtype.val h1) (by norm_num)

/-- The projection `(X × F, (x₀, f₀)) → (X, x₀)` is a based fibration.
Catalogue: ht-def-based-fibration. -/
theorem isBasedFibration_fst {X F : Type u} [TopologicalSpace X] [TopologicalSpace F] (x₀ : X)
    (f₀ : F) : IsBasedFibration (⟨ContinuousMap.fst, rfl⟩ : BasedMap (x₀, f₀) x₀) := by
  intro Z _ z₀ e h hh
  let q : C(ReducedCylinder z₀, Z) :=
    ⟨Quot.lift Prod.fst fun a b hab ↦ by simp_all, continuous_quot_lift _ continuous_fst⟩
  exact ⟨⟨⟨fun w ↦ (h.1 w, (e.1 (q w)).2), by fun_prop⟩,
      Prod.ext h.2 (congrArg Prod.snd e.2 : (e.1 z₀).2 = f₀)⟩,
    fun z ↦ Prod.ext (hh z) rfl, fun _ ↦ rfl⟩

/-- Non-instance: the inclusion `(*, *) → (I, 0)` of an endpoint is not a based fibration.
Catalogue: ht-def-based-fibration. -/
theorem not_isBasedFibration_const_zero :
    ¬ IsBasedFibration (⟨.const PUnit.{1} (0 : I), rfl⟩ : BasedMap PUnit.unit (0 : I)) := by
  intro hp
  let g : C(ReducedCylinder false, I) :=
    ⟨Quot.lift (fun p : Bool × I ↦ bif p.1 then p.2 else 0) fun a b hab ↦ by simp_all,
      continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun b ↦ by
        cases b; exacts [continuous_const, continuous_id])⟩
  obtain ⟨l, -, hl⟩ := hp Bool false ⟨.const Bool PUnit.unit, rfl⟩ ⟨g, rfl⟩
    fun b ↦ by cases b <;> rfl
  have h1 : (0 : I) = 1 := hl (ReducedCylinder.incl false 1 true)
  exact absurd (congrArg Subtype.val h1) (by norm_num)

/-- The projection `X × F → X` is a free (Hurewicz) fibration.
Catalogue: ht-def-free-cofibration-and-free-fibration. -/
theorem isHFibration_fst {X F : Type u} [TopologicalSpace X] [TopologicalSpace F] :
    (ContinuousMap.fst : C(X × F, X)).IsHFibration := by
  intro Z _ e h hh
  exact ⟨⟨fun w ↦ (h w, (e w.1).2), by fun_prop⟩, fun z ↦ Prod.ext (hh z) rfl, fun _ ↦ rfl⟩

/-- Non-instance: the inclusion `* → I` of an endpoint is not a free fibration.
Catalogue: ht-def-free-cofibration-and-free-fibration. -/
theorem not_isHFibration_const_zero : ¬ (ContinuousMap.const PUnit.{1} (0 : I)).IsHFibration := by
  intro hp
  obtain ⟨l, -, hl⟩ := hp PUnit (ContinuousMap.id _) ContinuousMap.snd fun _ ↦ rfl
  have h1 : (0 : I) = 1 := hl (PUnit.unit, 1)
  exact absurd (congrArg Subtype.val h1) (by norm_num)

end ContinuousMap

namespace PointedTopCat

/-- Degenerate case: the one-point based space is an object of `HoT`.
Catalogue: ht-def-based-homotopy-category. -/
theorem hasCWHomotopyType_punit :
    hasCWHomotopyType ⟨PointedTopCat.of PUnit.{u + 1} PUnit.unit⟩ := by
  refine ⟨show UCompactlyGeneratedSpace.{u} PUnit.{u + 1} by infer_instance,
    show WeakHausdorffSpace.{u} PUnit.{u + 1} from
      ⟨fun _ g ↦ (isCompact_range g.continuous).isClosed⟩, ?_,
    PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, PUnit.unit, ⟨?_⟩⟩
  · intro Y _ φ H hH
    exact ⟨H.comp ((ContinuousMap.const _ PUnit.unit).prodMap (ContinuousMap.id I)),
      fun _ ↦ hH PUnit.unit, fun _ _ ↦ rfl⟩
  · exact
      { toFun := ⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩, rfl⟩
        invFun := ⟨⟨fun _ ↦ PUnit.unit, continuous_const⟩, rfl⟩
        left_inv := .refl (ContinuousMap.id _) fun _ h ↦ h
        right_inv := .refl (ContinuousMap.id _) fun _ h ↦ h }

/-- Non-instance: the two-point indiscrete space is not an object of `HoT` (it is contractible,
compactly generated and nondegenerately based, but not weak Hausdorff).
Catalogue: ht-def-based-homotopy-category. -/
theorem not_hasCWHomotopyType_indiscrete :
    ¬ hasCWHomotopyType ⟨@PointedTopCat.of Bool ⊤ true⟩ := by
  rintro ⟨-, hwh, -⟩
  have h := hwh.isClosed_range (CompHaus.of PUnit.{1}) ⟨fun _ ↦ true, continuous_const⟩
  have ho : IsOpen[⊤] (Set.range fun _ : PUnit.{1} ↦ true)ᶜ := h.isOpen_compl
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h0
  · have hf : false ∈ (Set.range fun _ : PUnit.{1} ↦ true)ᶜ := by simp
    rw [h0] at hf
    exact hf
  · have ht : true ∈ (Set.range fun _ : PUnit.{1} ↦ true)ᶜ := h0 ▸ Set.mem_univ _
    simp at ht

end PointedTopCat
