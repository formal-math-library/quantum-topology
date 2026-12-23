/-
Tests for field theories of dimension 1|1.
-/
import Canon.Lemmas.Checks.Supergeometry.TransportedTheory
import Canon.Lemmas.FurtherNotions.ComplexFrame
import Canon.Lemmas.FurtherNotions.ComplexTheory
import Canon.Lemmas.FurtherNotions.HalfCylinderConcordance
import Canon.Lemmas.Supergeometry.IdentityMaps
import Canon.Lemmas.Supergeometry.Line.CircleValue
import Canon.Lemmas.Supergeometry.Line.Concordance
import Canon.Lemmas.Supergeometry.Line.ConstantTheory
import Canon.Lemmas.Supergeometry.Line.Interval
import Canon.Lemmas.Supergeometry.Line.LabelPoint
import Canon.Lemmas.Supergeometry.Line.PartTheory
import Canon.Lemmas.Supergeometry.Line.Untwisted
import Canon.Lemmas.Supergeometry.Line.ZeroTheory
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Tests for field theories of dimension `1|1`

The field theories of the constant twist are the symmetric monoidal functors on the bordisms, and
one of them is constant. A field theory has a partition function: one value at each closed bordism
and section of the twist, which is natural in the parameter space, turns gluing and disjoint union
into products, and is the same for isomorphic theories. A twist of `n` labels has `n` field theories
with linearly independent values. Intervals act as a representation of the semigroup of translations
of the super line. Isomorphism is an equivalence relation weaker than equality: the isomorphisms
from a theory are the families of isomorphisms from its modules, without a twist they are those of
the functors on the bordisms, and two that agree at two objects agree at their disjoint union.
Pullbacks of twists and field theories are functorial. Concordance is weaker than isomorphism,
symmetric and preserved by pullback, and the slices at `0` and `1` may be replaced by the two half
cylinders beyond `±1`. Concordant theories have the same values at periodic circles, so that not all
theories are concordant.
-/

noncomputable section

namespace Supermanifold

open TopologicalSpace Set ModuleSheaf LineBordism.Over
open scoped Manifold ContDiff

namespace LineFieldTheorySanity

/-- The constant twist has, over every manifold, a field theory that gives every object the
functions. -/
theorem exists_constant : ∃ T : LineTwist.{0} 𝓘(ℝ) ℝ, ∀ g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯,
    ∃ Φ : LineFieldTheory T 𝓘(ℝ) ℝ g, ∀ {S : Supermanifold.{0}} (A : LineObject.Over 𝓘(ℝ) ℝ S),
      ∃ e : Cohomomorphism (.id S) (functionsSheaf S) (Φ.obj A),
        ∀ U, Function.Bijective (e.app U) :=
  ⟨constantTwist 𝓘(ℝ) ℝ, fun g => ⟨constantTheory g,
    fun _ => ⟨.id _, fun _ => Function.bijective_id⟩⟩⟩

/-- The constant twist also has, over every manifold, a field theory with values in complex vector
spaces.  It gives every object the complex functions: pairs of functions, which the imaginary unit
multiplies like a real and an imaginary part. -/
theorem exists_complex : ∃ T : LineTwist.{0} 𝓘(ℝ) ℝ, ∀ g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯,
    ∃ Φ : LineFieldTheory T 𝓘(ℝ) ℝ g ℂ, ∀ {S : Supermanifold.{0}} (A : LineObject.Over 𝓘(ℝ) ℝ S),
      ∃ e : Cohomomorphism (.id S) (freeFamily S (Fin 2)) (Φ.obj A), ∀ U,
        Function.Bijective (e.app U) ∧ ∀ r r' : S.functions U,
          (Φ.scalars A).app U Complex.I (e.app U ![r, r']) = e.app U ![-r', r] :=
  ⟨constantTwist 𝓘(ℝ) ℝ, fun g => ⟨(constantTheory g).complexification, fun _ => ⟨.id _, fun _ =>
    ⟨Function.bijective_id, fun r r' => (FurtherNotions.app_I _).trans (funext fun i => by
      fin_cases i <;> rfl)⟩⟩⟩⟩

/-- The field theories of the constant twist are the untwisted ones, which assign a linear map to a
bordism. -/
theorem bijective_untwist (g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯) : Function.Bijective
    (LineFieldTheory.untwist : LineFieldTheory (constantTwist 𝓘(ℝ) ℝ) 𝓘(ℝ) ℝ g →
      UntwistedTheory.{0} 𝓘(ℝ) ℝ) :=
  (untwistedEquiv g).bijective

section Values

variable {T : LineTwist.{0} 𝓘(ℝ) ℝ} {g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯} (Φ Ψ Θ : LineFieldTheory T 𝓘(ℝ) ℝ g)
  {S' S : Supermanifold.{0}} {f : Hom S' S} {A₀' A₁' : LineObject.Over 𝓘(ℝ) ℝ S'}
  {A₀ A₁ A₂ C₀ C₁ D₀ D₁ : LineObject.Over 𝓘(ℝ) ℝ S}

/-- The unit of the empty object over a nonempty parameter space is not zero. -/
theorem unit_ne_zero [Nonempty S.space] (h : IsEmpty A₀.1.core.space) : Φ.unit A₀ h ≠ 0 := by
  intro e
  obtain ⟨s⟩ := ‹Nonempty S.space›
  have : Nontrivial (S.functions ⊤) := (S.evalAt (⟨s, trivial⟩ : (⊤ : Opens _))).domain_nontrivial
  let := S.functionsTopology ⊤
  have k := ((Φ.isFreeOn_unit A₀ h).real ⊤).injective
  refine zero_ne_one (@k (0 : S.functions ⊤) (1 : S.functions ⊤) ?_)
  simp [e]

/-- Maps of objects over one parameter space induce isomorphisms. -/
theorem bijective_map (φ : Map (.id S) (refl A₀) (refl A₁)) (U) :
    Function.Bijective ((Φ.map φ).app U) :=
  (Φ.isPullback_map φ).bijective U

/-- The unit of a disjoint union of empty objects is the product of the units. -/
theorem union_unit (w : Union (refl A₀) (refl A₁) (refl A₂)) (h₀ : IsEmpty A₀.1.core.space)
    (h₁ : IsEmpty A₁.1.core.space) (h₂ : IsEmpty A₂.1.core.space) :
    (Φ.union w).app ⊤ (Φ.unit A₀ h₀) (Φ.unit A₁ h₁) = Φ.unit A₂ h₂ := by
  let φ : Map (.id S) (refl A₁) (refl A₂) :=
    ⟨w.right, w.right.isFibrewise_of_isEmpty, w.isOver_right⟩
  refine (bijective_map Φ φ ⊤).1 ?_
  have k := Φ.unit_union w h₀ φ rfl ⊤ (Φ.unit A₁ h₁)
  rw [(Φ.obj A₀).restrict_refl] at k
  exact k.trans (Φ.map_unit φ h₁ h₂).symm

/-- The function `r` is the value of the field theory at the closed bordism `B` with the section `x`
of the twist. -/
def IsValue (B : LineBordism.Over A₀ A₁) (h₀ : IsEmpty A₀.1.core.space)
    (h₁ : IsEmpty A₁.1.core.space) (x : ((T.pullback g).obj B).sections ⊤) (r : S.functions ⊤) :
    Prop :=
  (Φ.act B).app ⊤ x (Φ.unit A₀ h₀) = r • Φ.unit A₁ h₁

section Bordism

variable {Φ} {B' : LineBordism.Over A₀' A₁'} {B : LineBordism.Over A₀ A₁}
  {B₂ : LineBordism.Over A₁ A₂} {B₁₂ : LineBordism.Over A₀ A₂} {C : LineBordism.Over C₀ C₁}
  {D : LineBordism.Over D₀ D₁} (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space)

variable (Φ B) in
/-- The partition function: a field theory has one value at a closed bordism and a section of the
twist. -/
theorem existsUnique_value (x) : ∃! r, IsValue Φ B h₀ h₁ x r := by
  let := S.functionsTopology ⊤
  have e := (Φ.isFreeOn_unit A₁ h₁).real ⊤
  rw [(Φ.obj A₁).restrict_refl] at e
  obtain ⟨r, hr⟩ := e.surjective ((Φ.act B).app ⊤ x (Φ.unit A₀ h₀))
  exact ⟨r, hr.symm, fun r' hr' => e.injective (hr'.symm.trans hr.symm)⟩

variable (Φ B) in
/-- The values at a closed bordism form one map from the sections of the twist to the functions. -/
theorem existsUnique_partition : ∃! Z : Operator ((T.pullback g).obj B) (functionsSheaf S),
    ∀ U x, (Φ.act B).app U x ((Φ.obj A₀).restrict le_top (Φ.unit A₀ h₀)) =
      (show S.functions U from Z.app U x) • (Φ.obj A₁).restrict le_top (Φ.unit A₁ h₁) := by
  refine ⟨Φ.partition B h₀ h₁, fun U x => (Φ.partition_smul B h₀ h₁ x).symm, fun Z hZ => ?_⟩
  refine Operator.ext (funext fun U => LinearMap.ext fun x => ?_)
  exact ((Φ.isFreeOn_unit A₁ h₁).real.bijective U).1
    ((hZ U x).symm.trans (Φ.partition_smul B h₀ h₁ x).symm)

variable {h₀ h₁} {x : ((T.pullback g).obj B).sections ⊤} {r : S.functions ⊤}

variable (Φ) in
/-- The empty bordism has the value one. -/
theorem value_refl (h : IsEmpty A₀.1.core.space) :
    IsValue Φ (refl A₀) h h ((T.pullback g).one A₀) (1 : S.functions ⊤) := by
  have k := Φ.one_act A₀ ⊤ (Φ.unit A₀ h)
  rw [((T.pullback g).obj (refl A₀)).restrict_refl] at k
  exact k.trans (one_smul (S.functions ⊤) _).symm

/-- Values are natural in the parameter space. -/
theorem value_map (φ : Map f B' B) (h₀' : IsEmpty A₀'.1.core.space) (h₁' : IsEmpty A₁'.1.core.space)
    (h : IsValue Φ B h₀ h₁ x r) :
    IsValue Φ B' h₀' h₁' (((T.pullback g).map φ).app ⊤ x) (f.onGlobal r) := by
  have k := Φ.map_act φ φ.source φ.target rfl rfl ⊤ x (Φ.unit A₀ h₀)
  rw [h, Φ.map_unit φ.source h₀' h₀, (Φ.map φ.target).app_smul, Φ.map_unit φ.target h₁' h₁] at k
  exact k.symm.trans (congrArg (fun a : S'.functions ⊤ => a • Φ.unit A₁' h₁')
    (S'.restrict_refl ⊤ _).symm)

/-- Values multiply when closed bordisms are glued along empty objects. -/
theorem value_gluing (k : Gluing B B₂ B₁₂) (h₂ : IsEmpty A₂.1.core.space)
    {x₂ : ((T.pullback g).obj B₂).sections ⊤} {r₂ : S.functions ⊤}
    (hx : ((T.pullback g).obj B₂).parity ⊤ x₂ = x₂) (h : IsValue Φ B h₀ h₁ x r)
    (h' : IsValue Φ B₂ h₁ h₂ x₂ r₂) :
    IsValue Φ B₁₂ h₀ h₂ (((T.pullback g).glue k).app ⊤ x₂ x) (r * r₂) := by
  refine (Φ.glue_act k ⊤ x₂ x _).trans ?_
  rw [h, (Φ.act B₂).app_smul_right, hx, h', ← add_smul, evenPart_add_oddComponent, smul_smul]

/-- Values multiply under disjoint union. -/
theorem value_union (w : Union B C D) (k₀ : IsEmpty C₀.1.core.space) (k₁ : IsEmpty C₁.1.core.space)
    (l₀ : IsEmpty D₀.1.core.space) (l₁ : IsEmpty D₁.1.core.space)
    {x' : ((T.pullback g).obj C).sections ⊤} {r' : S.functions ⊤}
    (hx : ((T.pullback g).obj C).parity ⊤ x' = x') (h : IsValue Φ B h₀ h₁ x r)
    (h' : IsValue Φ C k₀ k₁ x' r') :
    IsValue Φ D l₀ l₁ (((T.pullback g).union w).app ⊤ x x') (r * r') := by
  have k := Φ.act_union w w.source w.target rfl rfl rfl rfl ⊤ x x' (Φ.unit A₀ h₀) (Φ.unit C₀ k₀) 0 0
    (by rw [HasDegree, hx, pow_zero, one_smul])
    (by rw [HasDegree, Φ.parity_unit, pow_zero, one_smul])
  rw [mul_zero, pow_zero, one_smul] at k
  refine (congrArg ((Φ.act D).app ⊤ _) (union_unit Φ w.source h₀ k₀ l₀)).symm.trans (k.trans
    ((congrArg₂ (fun e e' => (Φ.union w.target).app ⊤ e e') h h').trans ?_))
  rw [(Φ.union w.target).app_smul_left, (Φ.union w.target).app_smul_right, Φ.parity_unit A₁ h₁,
    ← add_smul, evenPart_add_oddComponent, union_unit Φ w.target h₁ k₁ l₁, smul_smul]

end Bordism

/-- Isomorphic field theories have the same values. -/
theorem iso_value {Φ Ψ : LineFieldTheory T 𝓘(ℝ) ℝ g} (e : Φ.Iso Ψ) {B : LineBordism.Over A₀ A₁}
    {h₀ : IsEmpty A₀.1.core.space} {h₁ : IsEmpty A₁.1.core.space}
    {x : ((T.pullback g).obj B).sections ⊤} {r : S.functions ⊤} (h : IsValue Φ B h₀ h₁ x r) :
    IsValue Ψ B h₀ h₁ x r := by
  have k := e.hom_act B ⊤ x (Φ.unit A₀ h₀)
  rw [h, e.hom_unit, map_smul, e.hom_unit] at k
  exact k.symm

/-- A field theory with values in complex vector spaces gives the empty object the complex line: the
unit and `i` times the unit are a basis over the functions. -/
theorem isFrame_unit_complex (Φ : LineFieldTheory T 𝓘(ℝ) ℝ g ℂ) (h : IsEmpty A₀.1.core.space) :
    (Φ.obj A₀).IsFrame ![Φ.unit A₀ h, (Φ.scalars A₀).app ⊤ Complex.I (Φ.unit A₀ h)] :=
  (Φ.isFreeOn_unit A₀ h).isFrame_complex

/-- The partition function of such a field theory is complex: its value at a closed bordism and a
section of the twist has a real and an imaginary part. -/
theorem existsUnique_complexValue (Φ : LineFieldTheory T 𝓘(ℝ) ℝ g ℂ) (B : LineBordism.Over A₀ A₁)
    (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space) (x) :
    ∃! r : Fin 2 → S.functions ⊤, r 0 • Φ.unit A₁ h₁ +
      r 1 • (Φ.scalars A₁).app ⊤ Complex.I (Φ.unit A₁ h₁) = (Φ.act B).app ⊤ x (Φ.unit A₀ h₀) := by
  have k := ((isFrame_unit_complex Φ h₁).bijective le_rfl).existsUnique
    ((Φ.act B).app ⊤ x (Φ.unit A₀ h₀))
  simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, (Φ.obj A₁).restrict_refl] at k
  exact k

/-- The complexification of a field theory has the same values. -/
theorem exists_complexification (Φ : LineFieldTheory T 𝓘(ℝ) ℝ g) :
    ∃ Ψ : LineFieldTheory T 𝓘(ℝ) ℝ g ℂ, ∀ {S : Supermanifold.{0}}
      {A₀ A₁ : LineObject.Over 𝓘(ℝ) ℝ S} (B : LineBordism.Over A₀ A₁)
      (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space) x r, IsValue Φ B h₀ h₁ x r →
        (Ψ.act B).app ⊤ x (Ψ.unit A₀ h₀) = r • Ψ.unit A₁ h₁ := by
  refine ⟨Φ.complexification, fun B h₀ h₁ x r h => funext fun i => ?_⟩
  fin_cases i
  · exact h
  · exact (map_zero ((Φ.act B).app ⊤ x)).trans (smul_zero r).symm

/-- Two isomorphisms that agree at two objects agree at their disjoint union. -/
theorem iso_union {Φ Ψ : LineFieldTheory T 𝓘(ℝ) ℝ g} (e e' : Φ.Iso Ψ)
    (w : Union (refl A₀) (refl A₁) (refl A₂)) (h₀ : e.hom A₀ = e'.hom A₀)
    (h₁ : e.hom A₁ = e'.hom A₁) : e.hom A₂ = e'.hom A₂ := by
  have k : ((e.component A₂).hom.trans (e'.component A₂).inv).toOperator = .id _ :=
    ((Φ.isTensor_union w).real _ (Φ.union w)).unique (fun U x y => ?_) fun _ _ _ => rfl
  · refine funext fun U => ContinuousLinearEquiv.ext (funext fun x => ?_)
    exact (e'.hom A₂ U).symm_apply_eq.1 (congrArg (fun L => L.app U x) k)
  · refine (e'.hom A₂ U).symm_apply_eq.2 ?_
    rw [e'.hom_union, ← h₀, ← h₁]
    exact e.hom_union w U x y

/-- Two isomorphisms agree at the empty object, whose module has only the multiples of the unit. -/
theorem iso_empty {𝕜 : Type} [RCLike 𝕜] {Φ Ψ : LineFieldTheory T 𝓘(ℝ) ℝ g 𝕜} (e e' : Φ.Iso Ψ)
    (h : IsEmpty A₀.1.core.space) : e.hom A₀ = e'.hom A₀ := by
  let L (e : Φ.Iso Ψ) : Operator (Φ.obj A₀) (Ψ.obj A₀) :=
    (Equivalence.ofSections (e.hom A₀) (e.hom_restrict A₀) (e.hom_parity A₀)).hom.toOperator
  have k : L e = L e' :=
    ((Φ.isFreeOn_unit A₀ h).2 _ (Ψ.scalars A₀) (Ψ.unit A₀ h) (Ψ.parity_unit A₀ h)).unique
      ⟨e.hom_scalars A₀, e.hom_unit A₀ h⟩ ⟨e'.hom_scalars A₀, e'.hom_unit A₀ h⟩
  exact funext fun U => ContinuousLinearEquiv.ext (funext fun x => congrArg (fun L => L.app U x) k)

/-- The structure of a field theory is carried along all isomorphisms of the families of its
objects, which become the components of an isomorphism. -/
theorem exists_iso {V : ∀ {S : Supermanifold.{0}}, LineObject.Over 𝓘(ℝ) ℝ S → ModuleSheaf S}
    (e : ∀ {S : Supermanifold.{0}} (A : LineObject.Over 𝓘(ℝ) ℝ S), Equivalence (Φ.obj A) (V A)) :
    ∃ i : Φ.Iso (Φ.transport e), ∀ {S : Supermanifold.{0}} (A : LineObject.Over 𝓘(ℝ) ℝ S),
      i.hom A = (e A).onSections :=
  ⟨Φ.transportIso e, fun _ => rfl⟩

/-- Every isomorphism arises so: the other theory has the structure carried along the components. -/
theorem transport_iso {Φ Ψ : LineFieldTheory T 𝓘(ℝ) ℝ g} (i : Φ.Iso Ψ) :
    Φ.transport i.component = Ψ :=
  LineFieldTheory.transport_component i

/-- Every field theory is isomorphic to another one, by multiplication by two. -/
theorem exists_iso_ne : ∃ Ψ, Ψ ≠ Φ ∧ Nonempty (Φ.Iso Ψ) := by
  refine ⟨Φ.transport fun A => .scale (Φ.obj A) two_ne_zero, fun h => ?_, ⟨Φ.transportIso _⟩⟩
  let A := emptyOver 𝓘(ℝ) ℝ (superDomain 0 0 ⊤)
  have : Nonempty (superDomain 0 0 ⊤).space := ⟨⟨0, trivial⟩⟩
  have k : ∀ Ψ, Ψ = Φ → HEq (Ψ.unit A inferInstance) (Φ.unit A inferInstance) := fun _ h => h ▸ .rfl
  have k' : (2 : ℝ) • Φ.unit A inferInstance = Φ.unit A inferInstance := eq_of_heq (k _ h)
  rw [two_smul, add_eq_left] at k'
  exact unit_ne_zero Φ _ k'

/-- The field theories of the constant twist have the isomorphisms of the untwisted ones. -/
theorem exists_untwist_iso (Φ Ψ : LineFieldTheory (constantTwist.{0} 𝓘(ℝ) ℝ) 𝓘(ℝ) ℝ g) :
    ∃ e : Φ.Iso Ψ ≃ Φ.untwist.Iso Ψ.untwist, ∀ i {S : Supermanifold.{0}}
      (A : LineObject.Over 𝓘(ℝ) ℝ S), (e i).hom A = i.hom A :=
  ⟨Φ.isoUntwist Ψ, fun _ _ _ => rfl⟩

/-- Twists can have many field theories: for a twist of `n` labels there are `n` field theories
whose values at every family of nonempty closed bordisms are linearly independent. -/
theorem exists_twisted : ∀ n : ℕ, ∃ T : LineTwist.{0} 𝓘(ℝ) ℝ, ∀ g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯,
    ∃ Φ : Fin n → LineFieldTheory T 𝓘(ℝ) ℝ g, ∀ {S : Supermanifold.{0}}
      {A₀ A₁ : LineObject.Over 𝓘(ℝ) ℝ S} (B : LineBordism.Over A₀ A₁)
      (h₀ : IsEmpty A₀.1.core.space) (h₁ : IsEmpty A₁.1.core.space),
      (∀ s, Nonempty (B.toLineBordism.CoreAt s)) →
        ∃ e : Fin n → ((T.pullback g).obj B).sections ⊤, ∀ i j,
          IsValue (Φ i) B h₀ h₁ (e j) (if i = j then 1 else 0) := by
  intro n
  refine ⟨labelTwist (Fin n) _ _, fun g => ⟨fun i => labelTheory i g, fun {S} _ _ B h₀ h₁ h =>
    ⟨fun j => FiniteCovering.delta (B.toLineBordism.constLabels j ⊤), fun i j => ?_⟩⟩⟩
  refine congrArg (· * (1 : S.functions ⊤)) ((LineBordism.value_delta_constLabels h i j).trans ?_)
  by_cases e : i = j
  · rw [truthValue_of e, if_pos e]
  · rw [truthValue_of_not e, if_neg e]
    rfl

end Values

section Interval

open SuperCommAlgebra (LineIsometry)

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
  {a a₁ a₂ : LineIsometry ((superDomain p q W).functions ⊤)}

/-- The interval from zero to the point `a` of the line, with a constant map to the target. -/
def intervalOver (ha : ∀ s, 0 ≤ domainValue a.shift s) (x : ℝ) :
    LineBordism.Over (I := 𝓘(ℝ)) ⟨line q W, LineWitness.constant _ _ x⟩
      ⟨line q W, LineWitness.constant _ _ x⟩ :=
  ⟨interval ha, LineWitness.constant _ _ x, Germ.isOver_constant _ x, Germ.isOver_constant _ x⟩

variable (h₁ : ∀ s, 0 ≤ domainValue a₁.shift s) (h₂ : ∀ s, 0 ≤ domainValue a₂.shift s)
  (h : ∀ s, 0 ≤ domainValue (a₂ * a₁).shift s) (x : ℝ)

/-- Intervals are glued like the isometries of the super line multiply. -/
def gluingInterval : Gluing (intervalOver h₁ x) (intervalOver h₂ x) (intervalOver h x) :=
  ⟨_, _, isGluing_interval h₁ h₂ h, Germ.isOver_constant _ x, Germ.isOver_constant _ x⟩

/-- The operators of intervals compose like the isometries of the super line: the composite of those
of `(t₁, θ₁)` and `(t₂, θ₂)` is that of `(t₁ + t₂ + θ₂ θ₁, θ₁ + θ₂)`. -/
theorem evolution_interval {g : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ), ℝ⟯}
    (Φ : LineFieldTheory (constantTwist.{0} 𝓘(ℝ) ℝ) 𝓘(ℝ) ℝ g)
    (U) (e) : (Φ.evolution (intervalOver h x)).app U e =
      (Φ.evolution (intervalOver h₂ x)).app U ((Φ.evolution (intervalOver h₁ x)).app U e) :=
  Φ.untwist.hom_glue (gluingInterval h₁ h₂ h x) U e

end Interval

section Cylinder

variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {H G G' : Type} [TopologicalSpace H]
  [TopologicalSpace G] [TopologicalSpace G'] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F G} [J.Boundaryless] {K : ModelWithCorners ℝ F' G'} [K.Boundaryless]
  {X Y Z : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold J ∞ Y]
  [T2Space Y] [SecondCountableTopology Y] [TopologicalSpace Z] [ChartedSpace G' Z]
  [IsManifold K ∞ Z] [T2Space Z] [SecondCountableTopology Z] {𝕜 : Type} [RCLike 𝕜]
  {T : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}} {Φ Ψ Θ : LineFieldTheory T I X (𝕜 := 𝕜)}

open EuclideanFieldTheory (slice)
open FurtherNotions.HalfCylinder

/-- Isomorphism of field theories is an equivalence relation. -/
theorem equivalence_iso :
    Equivalence fun Φ Ψ : LineFieldTheory T I X (𝕜 := 𝕜) => Nonempty (Φ.Iso Ψ) :=
  ⟨fun Φ => ⟨.refl Φ⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- A twist is its pullback along the identity. -/
theorem twist_pullback_id (T : LineTwist.{0} I X) : T.pullback (.id : C^∞⟮I, X; I, X⟯) = T :=
  rfl

/-- Pullbacks of twists compose. -/
theorem twist_pullback_comp (T : LineTwist.{0} I X) (g : C^∞⟮J, Y; I, X⟯) (h : C^∞⟮K, Z; J, Y⟯) :
    (T.pullback g).pullback h = T.pullback (g.comp h) :=
  rfl

/-- The constant twist pulls back to the constant twist. -/
theorem pullback_constantTwist (g : C^∞⟮J, Y; I, X⟯) :
    (constantTwist.{0} I X).pullback g = constantTwist J Y :=
  rfl

/-- The twist that is constant on a closed and open part `P` of `X`, and zero outside, pulls back to
that of the preimage of `P`. -/
theorem pullback_partTwist (P : Clopens X) (g : C^∞⟮J, Y; I, X⟯) : (partTwist.{0} I P).pullback g =
    partTwist J ⟨g ⁻¹' P, P.isClopen.preimage g.contMDiff.continuous⟩ :=
  rfl

/-- The constant field theory pulls back to the constant field theory. -/
theorem pullback_constantTheory (g : C^∞⟮J, Y; I, X⟯) (k : C^∞⟮I, X; K, Z⟯) :
    (constantTheory.{0} k).pullback g = constantTheory (k.comp g) :=
  rfl

/-- The field theory of a closed and open part `P` of `Z` pulls back to that over `Y`. -/
theorem pullback_partTheory (P : Clopens Z) (g : C^∞⟮J, Y; I, X⟯) (k : C^∞⟮I, X; K, Z⟯) :
    (partTheory.{0} P k).pullback g = partTheory P (k.comp g) :=
  rfl

/-- A field theory is its pullback along the identity. -/
theorem pullback_id (Φ : LineFieldTheory T I X (𝕜 := 𝕜)) :
    Φ.pullback (.id : C^∞⟮I, X; I, X⟯) = Φ :=
  rfl

/-- Pullbacks of field theories compose. -/
theorem pullback_comp (Φ : LineFieldTheory T I X (𝕜 := 𝕜)) (g : C^∞⟮J, Y; I, X⟯)
    (h : C^∞⟮K, Z; J, Y⟯) : (Φ.pullback g).pullback h = Φ.pullback (g.comp h) :=
  rfl

/-- The pullback of an isomorphism has the same components. -/
theorem pullback_iso (e : Φ.Iso Ψ) (g : C^∞⟮J, Y; I, X⟯) :
    ∃ e' : (Φ.pullback g).Iso (Ψ.pullback g), ∀ {S : Supermanifold.{0}}
      (A : LineObject.Over J Y S), e'.hom A = e.hom (A.push g) :=
  ⟨(LineFieldTheory.pullbackFunctor g).map e, fun _ => rfl⟩

/-- Isomorphic field theories are concordant. -/
theorem isConcordant_of_iso (e : Φ.Iso Ψ) : Φ.IsConcordant Ψ :=
  ⟨Φ.pullback ⟨Prod.fst, contMDiff_fst⟩, ⟨.refl Φ⟩, ⟨e⟩⟩

/-- The slices of a field theory over the cylinder at any two times are concordant. -/
theorem isConcordant_slices (Θ : LineFieldTheory T (I.prod 𝓘(ℝ)) (X × ℝ) (𝕜 := 𝕜)) (a b : ℝ) :
    (Θ.comap (slice I X a)).IsConcordant (Θ.comap (slice I X b)) :=
  Θ.isConcordant_comap_of_homotopy ⟨fun p => (p.1, a + p.2 * (b - a)), contMDiff_fst.prodMk
    ((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.comp contMDiff_snd)⟩
    (fun x => Prod.ext rfl (show a + 0 * (b - a) = a by ring))
    fun x => Prod.ext rfl (show a + 1 * (b - a) = b by ring)

/-- Concordance is symmetric. -/
theorem isConcordant_symm (h : Φ.IsConcordant Ψ) : Ψ.IsConcordant Φ := by
  obtain ⟨Θ, e, e'⟩ := h
  let r : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ := ⟨fun p => (p.1, 1 - p.2),
    contMDiff_fst.prodMk ((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_snd)⟩
  have k : r.comp (slice I X 1) = slice I X 0 :=
    ContMDiffMap.ext fun x => Prod.ext rfl (sub_self (1 : ℝ))
  have k' : r.comp (slice I X 0) = slice I X 1 :=
    ContMDiffMap.ext fun x => Prod.ext rfl (sub_zero (1 : ℝ))
  have h : Nonempty ((Θ.comap (slice I X 0)).Iso Φ) := e
  have h' : Nonempty ((Θ.comap (slice I X 1)).Iso Ψ) := e'
  rw [← k, ← LineFieldTheory.comap_comap] at h
  rw [← k', ← LineFieldTheory.comap_comap] at h'
  exact ⟨Θ.comap r, h', h⟩

/-- Concordant field theories pull back to concordant ones. -/
theorem isConcordant_pullback (h : Φ.IsConcordant Ψ) (g : C^∞⟮J, Y; I, X⟯) :
    (Φ.comap g).IsConcordant (Ψ.comap g) :=
  h.comap g

/-- The pullbacks along smoothly homotopic maps are concordant. -/
theorem isConcordant_of_homotopy (Φ : LineFieldTheory T I X (𝕜 := 𝕜))
    (h : C^∞⟮J.prod 𝓘(ℝ), Y × ℝ; I, X⟯) :
    (Φ.comap (h.comp (slice J Y 0))).IsConcordant (Φ.comap (h.comp (slice J Y 1))) :=
  Φ.isConcordant_comap_of_homotopy h (fun _ => rfl) fun _ => rfl

/-- The survey's definition gives the same relation: some theory over the cylinder restricts on the
two half cylinders beyond `±1` to the pullbacks of the two theories. -/
theorem isConcordant_iff : Φ.IsConcordant Ψ ↔
    ∃ Θ : LineFieldTheory T (I.prod 𝓘(ℝ)) (X × ℝ) (𝕜 := 𝕜),
      Nonempty ((Θ.comap (cylinderInclusion I X ⟨Ioi 1, isOpen_Ioi⟩)).Iso
        (Φ.comap (cylinderProjection I X ⟨Ioi 1, isOpen_Ioi⟩))) ∧
      Nonempty ((Θ.comap (cylinderInclusion I X ⟨Iio (-1), isOpen_Iio⟩)).Iso
        (Ψ.comap (cylinderProjection I X ⟨Iio (-1), isOpen_Iio⟩))) :=
  isConcordant_line_iff Φ Ψ

end Cylinder

open PeriodicCircle in
/-- Concordant field theories of the constant twist have the same value at a circle with periodic
spin structure and a constant map to the target. -/
theorem isConcordant_value
    {Φ Ψ : LineFieldTheory (constantTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1}) 𝓘(ℝ) ℝ}
    (h : Φ.IsConcordant Ψ) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) {r r' : (superDomain 0 0 ⊤).functions ⊤}
    (hr : Φ.IsClosedValue (periodicCircle hℓ 0 ⊤) (isProperMap_proj hℓ)
      (LineWitness.constant 𝓘(ℝ) _ t) r)
    (hr' : Ψ.IsClosedValue (periodicCircle hℓ 0 ⊤) (isProperMap_proj hℓ)
      (LineWitness.constant 𝓘(ℝ) _ t) r') : r = r' :=
  eq_of_isConcordant hℓ h t hr hr'

/-- Not all field theories are concordant.  The value at a circle is one for the constant theory,
and zero for the theory that vanishes on all nonempty objects. -/
theorem exists_not_isConcordant : ∃ (T : LineTwist.{0} 𝓘(ℝ, PUnit.{1}) PUnit.{1})
    (Φ Ψ : LineFieldTheory T 𝓘(ℝ) ℝ), ¬Φ.IsConcordant Ψ := by
  let Φ := constantTheory (.const ⟨⟩ : C^∞⟮𝓘(ℝ), ℝ; 𝓘(ℝ, PUnit.{1}), PUnit.{1}⟯)
  refine ⟨_, Φ, Φ.onEmpty, fun h => ?_⟩
  have : Nontrivial ((superDomain 0 0 ⊤).functions ⊤) :=
    ((superDomain 0 0 ⊤).evalAt (⟨⟨0, trivial⟩, trivial⟩ : (⊤ : Opens _))).domain_nontrivial
  refine one_ne_zero (α := (superDomain 0 0 ⊤).functions ⊤)
    (isConcordant_value h one_pos 0 rfl (Φ.isClosedValue_onEmpty _ _ _ fun s => ⟨(s, 0), ?_⟩))
  exact (LineFamily.productCoords 0 ⊤).proj_circle _ (s, 0)

end LineFieldTheorySanity

end Supermanifold

end
