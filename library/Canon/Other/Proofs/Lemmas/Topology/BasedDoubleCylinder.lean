import Canon.Other.Proofs.Lemmas.Topology.BasedMappingCone
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Reduced double mapping cylinders

The reduced double mapping cylinder of two based maps `f : A → X` and `g : A → Y`, glued to `X` at
time `0` and to `Y` at time `1`. Collapsing `X` gives a map to the mapping cone of `g`. The map
followed by a map from that cone to the mapping cone of the inclusion of `X` is based homotopic to
the inclusion, which is what the Mayer–Vietoris sequence needs.
-/

noncomputable section

namespace Canon

open scoped unitInterval

variable {A X Y Z : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- The identifications in a reduced double mapping cylinder. -/
inductive DoubleCylinderRel (f : C(A, X)) (g : C(A, Y)) (a₀ : A) (x₀ : X) :
    (A × I) ⊕ X ⊕ Y → (A × I) ⊕ X ⊕ Y → Prop
  | left (a : A) : DoubleCylinderRel f g a₀ x₀ (.inl (a, 0)) (.inr (.inl (f a)))
  | right (a : A) : DoubleCylinderRel f g a₀ x₀ (.inl (a, 1)) (.inr (.inr (g a)))
  | segment (τ : I) : DoubleCylinderRel f g a₀ x₀ (.inl (a₀, τ)) (.inr (.inl x₀))

/-- The reduced double mapping cylinder of `f : A → X` and `g : A → Y`. -/
abbrev DoubleCylinder (f : C(A, X)) (g : C(A, Y)) (a₀ : A) (x₀ : X) : Type :=
  Quot (DoubleCylinderRel f g a₀ x₀)

namespace DoubleCylinder

variable (f : C(A, X)) (g : C(A, Y)) (a₀ : A) (x₀ : X)

/-- The first space in the double mapping cylinder. -/
def ofLeft : C(X, DoubleCylinder f g a₀ x₀) :=
  ⟨fun x => Quot.mk _ (.inr (.inl x)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

/-- The second space in the double mapping cylinder. -/
def ofRight : C(Y, DoubleCylinder f g a₀ x₀) :=
  ⟨fun y => Quot.mk _ (.inr (.inr y)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

/-- The lines of the double mapping cylinder. -/
def ofLine : C(A × I, DoubleCylinder f g a₀ x₀) :=
  ⟨fun p => Quot.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

/-- The base point of the double mapping cylinder, that of the first space. -/
abbrev base : DoubleCylinder f g a₀ x₀ := ofLeft f g a₀ x₀ x₀

variable {f g a₀ x₀} {y₀ : Y}

theorem ofLine_zero (a : A) : ofLine f g a₀ x₀ (a, 0) = ofLeft f g a₀ x₀ (f a) :=
  Quot.sound (.left a)

theorem ofLine_one (a : A) : ofLine f g a₀ x₀ (a, 1) = ofRight f g a₀ x₀ (g a) :=
  Quot.sound (.right a)

theorem ofLine_base (τ : I) : ofLine f g a₀ x₀ (a₀, τ) = base f g a₀ x₀ :=
  Quot.sound (.segment τ)

/-- The base point of the second space is that of the double mapping cylinder. -/
theorem ofRight_base (hg : g a₀ = y₀) : ofRight f g a₀ x₀ y₀ = base f g a₀ x₀ :=
  hg ▸ (ofLine_one a₀).symm.trans (ofLine_base 1)

/-- A property of the points of the cylinder holds everywhere when it holds on the three pieces. -/
theorem induction {P : DoubleCylinder f g a₀ x₀ → Prop}
    (line : ∀ a τ, P (ofLine f g a₀ x₀ (a, τ))) (left : ∀ x, P (ofLeft f g a₀ x₀ x))
    (right : ∀ y, P (ofRight f g a₀ x₀ y)) (c : DoubleCylinder f g a₀ x₀) : P c := by
  obtain ⟨⟨a, τ⟩ | x | y⟩ := c
  exacts [line a τ, left x, right y]

/-- A map out of a double mapping cylinder. -/
def desc (F : C(X, Z)) (G : C(Y, Z)) (H : C(A × I, Z)) (h₀ : ∀ a, H (a, 0) = F (f a))
    (h₁ : ∀ a, H (a, 1) = G (g a)) (hb : ∀ τ, H (a₀, τ) = F x₀) :
    C(DoubleCylinder f g a₀ x₀, Z) where
  toFun := Quot.lift (Sum.elim H (Sum.elim F G)) (by
    rintro _ _ (a | a | τ)
    exacts [h₀ a, h₁ a, hb τ])
  continuous_toFun := continuous_quot_lift _
    (H.continuous.sumElim (F.continuous.sumElim G.continuous))

/-- The two composites out of `A` are based homotopic along the lines. -/
theorem homotopicRel_ofLeft_ofRight (hf : f a₀ = x₀) :
    ((ofLeft f g a₀ x₀).comp f).HomotopicRel ((ofRight f g a₀ x₀).comp g) {a₀} :=
  ⟨{ toFun := fun p => ofLine f g a₀ x₀ (p.2, p.1)
     continuous_toFun := (ofLine f g a₀ x₀).continuous.comp continuous_swap
     map_zero_left := ofLine_zero
     map_one_left := ofLine_one
     prop' := fun τ a (ha : a = a₀) => by
      subst ha
      show ofLine f g a x₀ (a, τ) = ofLeft f g a x₀ (f a)
      rw [ofLine_base, hf] }⟩

variable (f g a₀ x₀ y₀) in
/-- The collapse of the first space, onto the mapping cone of the second map. -/
def collapseLeft : C(DoubleCylinder f g a₀ x₀, MappingCone g a₀ y₀) :=
  desc (.const X (MappingCone.ofTarget g a₀ y₀ y₀)) (MappingCone.ofTarget g a₀ y₀)
    ⟨fun p => MappingCone.ofLine g a₀ y₀ (p.1, σ p.2), (MappingCone.ofLine g a₀ y₀).continuous.comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩
    (fun a => by simp [MappingCone.ofLine_one])
    (fun a => by simp [MappingCone.ofLine_zero])
    (fun τ => MappingCone.ofLine_base (σ τ))

/-- The time `r` cut off at the ends of the interval. -/
private def clamp (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

private theorem clamp_le {r : ℝ} (h : r ≤ 0) : clamp r = 0 := Set.projIcc_of_le_left _ h

private theorem le_clamp {r : ℝ} (h : 1 ≤ r) : clamp r = 1 := Set.projIcc_of_right_le _ h

private theorem clamp_coe (t : I) : clamp t = t := Set.projIcc_val _ t

/-- A line of the cone of the first inclusion after a line of the cylinder, in the time `L`:
the cylinder for `L ≥ 0`, the cone for `L ≤ 0`. -/
private def brokenLine : C(A × ℝ, MappingCone (ofLeft f g a₀ x₀) x₀
    (base f g a₀ x₀)) where
  toFun p := if 0 ≤ p.2 then MappingCone.ofTarget _ x₀ _ (ofLine f g a₀ x₀ (p.1, clamp p.2))
    else MappingCone.ofLine _ x₀ _ (f p.1, clamp (-p.2))
  continuous_toFun := by
    refine continuous_if_le continuous_const continuous_snd ?_ ?_ fun p hp => ?_
    · exact ((MappingCone.ofTarget _ x₀ _).continuous.comp ((ofLine f g a₀ x₀).continuous.comp
        (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))).continuousOn
    · exact ((MappingCone.ofLine _ x₀ _).continuous.comp ((f.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd.neg))).continuousOn
    · rw [← hp, neg_zero, clamp_le le_rfl, ofLine_zero, MappingCone.ofLine_zero]

private theorem brokenLine_of_nonneg (a : A) {L : ℝ} (h : 0 ≤ L) :
    brokenLine (g := g) (f := f) (a₀ := a₀) (x₀ := x₀) (a, L) =
      MappingCone.ofTarget _ x₀ _ (ofLine f g a₀ x₀ (a, clamp L)) :=
  if_pos h

private theorem brokenLine_of_nonpos (a : A) {L : ℝ} (h : L ≤ 0) :
    brokenLine (g := g) (f := f) (a₀ := a₀) (x₀ := x₀) (a, L) =
      MappingCone.ofLine _ x₀ _ (f a, clamp (-L)) := by
  rcases h.eq_or_lt with rfl | h
  · rw [brokenLine_of_nonneg a le_rfl, neg_zero, clamp_le le_rfl, ofLine_zero,
      MappingCone.ofLine_zero]
  · exact if_neg h.not_ge

private theorem brokenLine_base (hf : f a₀ = x₀) (L : ℝ) :
    brokenLine (g := g) (f := f) (a₀ := a₀) (x₀ := x₀) (a₀, L) =
      MappingCone.ofTarget _ x₀ _ (base f g a₀ x₀) := by
  rcases le_total 0 L with h | h
  · rw [brokenLine_of_nonneg _ h, ofLine_base]
  · rw [brokenLine_of_nonpos _ h, hf, MappingCone.ofLine_base]

/-- The map back from the cone of the second map to the cone of the first inclusion. -/
def coneSection (hf : f a₀ = x₀) (hg : g a₀ = y₀) :
    C(MappingCone g a₀ y₀, MappingCone (ofLeft f g a₀ x₀) x₀ (base f g a₀ x₀)) :=
  MappingCone.desc ((MappingCone.ofTarget _ x₀ _).comp (ofRight f g a₀ x₀))
    (brokenLine.comp ⟨fun p => (p.1, 1 - 2 * (p.2 : ℝ)), by fun_prop⟩)
    (fun a => by
      show brokenLine (a, 1 - 2 * ((0 : I) : ℝ)) = _
      rw [Set.Icc.coe_zero, mul_zero, sub_zero, brokenLine_of_nonneg a zero_le_one,
        le_clamp le_rfl, ofLine_one]
      rfl)
    (fun a => by
      show brokenLine (a, 1 - 2 * ((1 : I) : ℝ)) = _
      rw [Set.Icc.coe_one, brokenLine_of_nonpos a (by norm_num),
        le_clamp (by norm_num), MappingCone.ofLine_one]
      exact congrArg _ (ofRight_base hg).symm)
    (fun τ => (brokenLine_base hf _).trans (congrArg _ (ofRight_base hg).symm))

theorem coneSection_base (hf : f a₀ = x₀) (hg : g a₀ = y₀) :
    coneSection hf hg (MappingCone.ofTarget g a₀ y₀ y₀) =
      MappingCone.ofTarget _ x₀ _ (base f g a₀ x₀) :=
  congrArg (MappingCone.ofTarget (ofLeft f g a₀ x₀) x₀ (base f g a₀ x₀)) (ofRight_base hg)

/-- The collapse followed by the map back is based homotopic to the inclusion in the cone. -/
theorem homotopicRel_coneSection_collapseLeft (hf : f a₀ = x₀) (hg : g a₀ = y₀) :
    (MappingCone.ofTarget (ofLeft f g a₀ x₀) x₀ (base f g a₀ x₀)).HomotopicRel
      ((coneSection hf hg).comp (collapseLeft f g a₀ x₀ y₀)) {base f g a₀ x₀} := by
  let H : C(DoubleCylinder f g a₀ x₀,
      C(I, MappingCone (ofLeft f g a₀ x₀) x₀ (base f g a₀ x₀))) :=
    desc (ContinuousMap.curry (MappingCone.ofLine (ofLeft f g a₀ x₀) x₀ (base f g a₀ x₀)))
      (ContinuousMap.curry
        (((MappingCone.ofTarget _ x₀ _).comp (ofRight f g a₀ x₀)).comp ⟨Prod.fst, continuous_fst⟩))
      (ContinuousMap.curry (brokenLine.comp
        ⟨fun p : (A × I) × I => (p.1.1, (1 + (p.2 : ℝ)) * p.1.2 - p.2), by fun_prop⟩))
      (fun a => ContinuousMap.ext fun t => by
        show brokenLine (a, (1 + (t : ℝ)) * ((0 : I) : ℝ) - t) = _
        rw [Set.Icc.coe_zero, mul_zero, zero_sub,
          brokenLine_of_nonpos a (by linarith [t.2.1]), neg_neg, clamp_coe]
        rfl)
      (fun a => ContinuousMap.ext fun t => by
        show brokenLine (a, (1 + (t : ℝ)) * ((1 : I) : ℝ) - t) = _
        rw [Set.Icc.coe_one, mul_one, add_sub_cancel_right,
          brokenLine_of_nonneg a zero_le_one, le_clamp le_rfl, ofLine_one]
        rfl)
      (fun τ => ContinuousMap.ext fun t =>
        (brokenLine_base hf _).trans (MappingCone.ofLine_base t).symm)
  refine ⟨{
    toFun := fun p => H p.2 p.1
    continuous_toFun := ((map_continuous H).comp continuous_snd).eval continuous_fst
    map_zero_left := fun c => ?_
    map_one_left := fun c => ?_
    prop' := fun t c (hc : c = base f g a₀ x₀) => by
      subst hc
      exact MappingCone.ofLine_base t }⟩
  · induction c using induction with
    | line a τ =>
      show brokenLine (a, (1 + ((0 : I) : ℝ)) * τ - ((0 : I) : ℝ)) = _
      rw [Set.Icc.coe_zero, add_zero, one_mul, sub_zero, brokenLine_of_nonneg a τ.2.1,
        clamp_coe]
    | left x => exact MappingCone.ofLine_zero x
    | right y => rfl
  · induction c using induction with
    | line a τ =>
      show brokenLine (a, (1 + ((1 : I) : ℝ)) * τ - ((1 : I) : ℝ)) =
        brokenLine (a, 1 - 2 * ((σ τ : I) : ℝ))
      rw [Set.Icc.coe_one, unitInterval.coe_symm_eq]
      exact congrArg (fun L => brokenLine (a, L)) (by ring)
    | left x => exact (MappingCone.ofLine_one x).trans (coneSection_base hf hg).symm
    | right y => rfl

end DoubleCylinder

end Canon

end
