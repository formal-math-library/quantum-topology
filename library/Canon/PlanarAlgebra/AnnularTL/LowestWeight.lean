import Canon.PlanarAlgebra.AnnularTL.Representation
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Closure
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Invariants and lowest weight modules of shaded annular Temperley–Lieb representations

The invariant of an irreducible Hilbert representation is its lowest weight together with the
scalar by which the rotation or the double loop acts there, and a shading when that scalar is the
zero of the double loop. Each possible invariant has a lowest weight module, spanned by the
diagrams that start at the lowest weight, and an invariant sesquilinear form on it is a family
of forms for which the reflected diagram is adjoint to the diagram.

## Main definitions

* `AnnularTL.Invariant`: the invariants `(k, ω)`, `(0, t)` and `(0, 0, ±)`.
* `AnnularTL.HilbertRep.HasInvariant`: the representation has the given invariant.
* `AnnularTL.Invariant.LowestWeightModule`: the lowest weight modules, with the action
  `AnnularTL.Invariant.act` of diagrams.
* `AnnularTL.Invariant.CarriesPositiveForm`: the lowest weight module carries a positive
  semidefinite invariant form.
-/

universe u

namespace AnnularTL

/-- The possible invariants of an irreducible Hilbert representation of the shaded annular
category: `rotation k ω` for lowest weight `k ≥ 1` with rotation eigenvalue `ω`, `loop t` for
lowest weight `0` with double loop `t`, and `shading s` for lowest weight `0` with double loop
`0`, the empty object next to shading `s` being the one with nonzero space.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
See more: jones-planar-algebras-i p.109
Convention: at weight zero the parameter `t` is the scalar of a pair of circles around the hole, that is `μ ^ 2` for the parameter `μ` of Jones, and `shading s` is his `0,±`, with `+` unshaded. -/
inductive Invariant : Type
  | rotation (k : ℕ+) (ω : ℂ)
  | loop (t : ℝ)
  | shading (shaded : Bool)

namespace Invariant

/-- The invariants on the list at the loop value `δ`: `ω` is a `k`-th root of unity; at lowest
weight zero `μ = √t` satisfies `0 < μ ≤ δ`, and `μ = 0` stands for the two invariants `shading s`.
With `δ` left out (`⊤`) there is no upper bound on `μ`: the invariant is on the list at some `δ`.
The bound holds for the invariant of every irreducible Hilbert representation at `δ`, so among
these the two conditions are the same.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
See more: jones-annular-structure-subfactors p.22
Convention: no `δ`: no bound on `μ`; these are the parameters `(k, ω)`, `(0, t)`, `(0, 0, ±)` for which a lowest weight module is defined; which of them belong to Hilbert representations at a given `δ` is decided by positivity, `Invariant.CarriesPositiveForm`, and is not part of validity. -/
def IsValid (inv : Invariant) (δ : WithTop ℝ := ⊤) : Prop :=
  match inv, δ with
  | rotation k ω, _ => ω ^ (k : ℕ) = 1
  | loop t, ⊤ => 0 < t
  | loop t, (δ : ℝ) => 0 < t ∧ √t ≤ δ
  | shading _, _ => True

/-- The object at which the lowest weight module is generated. For `loop t` it is `0⁺`. -/
def base : Invariant → ShadedObj
  | rotation k _ => .marked k
  | loop _ => .empty false
  | shading s => .empty s

open Finsupp in
/-- The combinations of diagrams from the lowest weight to `x` that vanish in the lowest weight
module: differences of loosely equivalent diagrams; for `rotation k ω` also the diagrams with
fewer than `2k` curves joining the circles and `D ∘ ρ - ω • D`; for `loop t` also
`D ∘ λ - t • D`; for `shading s` also the diagrams with a closed curve around the hole. -/
noncomputable def relations : (inv : Invariant) → (x : ShadedObj) →
    Submodule ℂ (ShadedDiagram inv.base x →₀ ℂ)
  | inv, x => Submodule.span ℂ
      ({v | ∃ D D' : ShadedDiagram inv.base x, D.1.LooselyEquivalent D'.1 ∧
          v = single D' 1 - single D 1} ∪
        match inv with
        | rotation k ω => {v | ∃ D : ShadedDiagram (ShadedObj.marked k) x,
              D.1.throughCount < 2 * (k : ℕ) ∧ v = single D 1} ∪
            {v | ∃ D D' : ShadedDiagram (ShadedObj.marked k) x,
              D'.1 = D.1.comp (ShadedDiagram.rho k).1 ∧ v = single D' 1 - ω • single D 1}
        | loop t => {v | ∃ D D' : ShadedDiagram (ShadedObj.empty false) x,
              D'.1 = D.1.comp (ShadedDiagram.doubleLoop false).1 ∧
                v = single D' 1 - (t : ℂ) • single D 1}
        | shading s => {v | ∃ D : ShadedDiagram (ShadedObj.empty s) x,
              D.1.loops ≠ 0 ∧ v = single D 1})

/-- The component at the object `x` of the lowest weight module of an invariant, the space
`V^{k,ω}_m` of Jones for `rotation k ω` at `x = marked m`: the span of the shaded diagrams from the
lowest weight to `x`, modulo the relations. A diagram from `x` to `y` maps it to the component at
`y` by `Invariant.act`.

See more: jones-annular-structure-subfactors p.14
See more: jones-annular-structure-subfactors p.15
See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2)
See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: one graded component, `V^{k,ω}_m` or `V^μ_m` of Jones, the `TL`-structure of the whole graded family being `Invariant.act`; the `ω`-eigenspace of the internal rotation is taken as the isomorphic quotient by `D ∘ ρ = ω • D`, and nothing is divided out for the null vectors of a form. -/
abbrev LowestWeightModule (inv : Invariant) (x : ShadedObj) : Type :=
  (ShadedDiagram inv.base x →₀ ℂ) ⧸ inv.relations x

/-- The class of a diagram in the lowest weight module. -/
noncomputable def classOf (inv : Invariant) {x : ShadedObj} (D : ShadedDiagram inv.base x) :
    inv.LowestWeightModule x :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- Composition with a diagram `T` on combinations of diagrams, each erased circle counting
`δ`. -/
noncomputable def push (inv : Invariant) (δ : ℂ) {x y : ShadedObj} (T : ShadedDiagram x y) :
    (ShadedDiagram inv.base x →₀ ℂ) →ₗ[ℂ] (ShadedDiagram inv.base y →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun D =>
    δ ^ T.1.circles D.1 • Finsupp.single ⟨T.1.comp D.1, T.2.comp D.2⟩ 1

/-- Composition with a diagram takes the relations at `x` to relations at `y`. -/
theorem push_mem_relations (inv : Invariant) (δ : ℂ) {x y : ShadedObj} (T : ShadedDiagram x y) :
    inv.relations x ≤ (inv.relations y).comap (inv.push δ T) := by
  let image : ShadedDiagram inv.base x → ShadedDiagram inv.base y :=
    fun D => ⟨T.1.comp D.1, T.2.comp D.2⟩
  have hp : ∀ D, inv.push δ T (Finsupp.single D 1) =
      δ ^ T.1.circles D.1 • Finsupp.single (image D) 1 := fun D =>
    (Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _)
  have hscale : ∀ (D D' : ShadedDiagram inv.base x) (c : ℂ),
      T.1.circles D'.1 = T.1.circles D.1 →
      Finsupp.single (image D') 1 - c • Finsupp.single (image D) 1 ∈ inv.relations y →
      Finsupp.single D' 1 - c • Finsupp.single D 1 ∈ (inv.relations y).comap (inv.push δ T) := by
    intro D D' c hc h
    rw [Submodule.mem_comap, map_sub, map_smul, hp, hp, hc, smul_comm c, ← smul_sub]
    exact Submodule.smul_mem _ _ h
  have hkill : ∀ D : ShadedDiagram inv.base x,
      Finsupp.single (image D) 1 ∈ inv.relations y →
      Finsupp.single D 1 ∈ (inv.relations y).comap (inv.push δ T) := fun D h => by
    rw [Submodule.mem_comap, hp]
    exact Submodule.smul_mem _ _ h
  have hloose : ∀ D D' : ShadedDiagram inv.base x, D.1.LooselyEquivalent D'.1 →
      Finsupp.single D' 1 - Finsupp.single D 1 ∈ (inv.relations y).comap (inv.push δ T) := by
    intro D D' h
    obtain ⟨h', hc⟩ := Diagram.LooselyEquivalent.comp (Diagram.LooselyEquivalent.refl T.1) h
    have := hscale D D' 1 hc (by
      rw [one_smul]
      cases inv <;> exact Submodule.subset_span (Or.inl ⟨image D, image D', h', rfl⟩))
    rwa [one_smul] at this
  have hcirc : ∀ (D : Diagram inv.base.size x.size) (R : Diagram inv.base.size inv.base.size),
      D.circles R = 0 → (T.1.comp D).circles R = 0 → T.1.circles (D.comp R) = T.1.circles D := by
    intro D R h₁ h₂
    have := Diagram.circles_assoc T.1 D R
    omega
  have hmono : ∀ {n m p : ℕ} (E : Diagram m p) (D : Diagram n m),
      (E.comp D).throughCount ≤ D.throughCount := by
    intro n m p E D
    refine Finset.card_le_card fun a ha => ?_
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hb : D.arc (Sum.inl (0, a)) with b | b
    · simp [Diagram.comp, Gluing.arc, Gluing.start, hb, Gluing.walk_inl] at ha
    · rfl
  rcases inv with ⟨k, ω⟩ | t | s
  all_goals refine Submodule.span_le.2 ?_
  · rintro v (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · exact hloose D D' h
    · refine hkill D (Submodule.subset_span (Or.inr (Or.inl ⟨image D, ?_, rfl⟩)))
      exact lt_of_le_of_lt (hmono T.1 D.1) h
    · refine hscale D D' _ ?_ (Submodule.subset_span (Or.inr (Or.inr ⟨image D, image D', ?_, rfl⟩)))
      · rw [h]
        exact hcirc _ _ (Diagram.comp_rotation D.1 2).2 (Diagram.comp_rotation _ 2).2
      · show T.1.comp D'.1 = (T.1.comp D.1).comp _
        rw [h, Diagram.comp_assoc]
  · rintro v (⟨D, D', h, rfl⟩ | ⟨D, D', h, rfl⟩)
    · exact hloose D D' h
    · refine hscale D D' _ ?_ (Submodule.subset_span (Or.inr ⟨image D, image D', ?_, rfl⟩))
      · rw [h]
        exact hcirc _ _ (Diagram.comp_concentric D.1 2).2.2 (Diagram.comp_concentric _ 2).2.2
      · show T.1.comp D'.1 = (T.1.comp D.1).comp _
        rw [h, Diagram.comp_assoc]
  · rintro v (⟨D, D', h, rfl⟩ | ⟨D, h, rfl⟩)
    · exact hloose D D' h
    · refine hkill D (Submodule.subset_span (Or.inr ⟨image D, ?_, rfl⟩))
      show D.1.loops + T.1.loops + _ ≠ 0
      omega

/-- The action at loop value `δ` of a diagram `T` from `x` to `y` on the lowest weight module:
the class of `D` goes to `δ` to the number of erased circles times the class of `T ∘ D`. -/
noncomputable def act (inv : Invariant) (δ : ℂ) {x y : ShadedObj} (T : ShadedDiagram x y) :
    inv.LowestWeightModule x →ₗ[ℂ] inv.LowestWeightModule y :=
  Submodule.mapQ (inv.relations x) (inv.relations y) (inv.push δ T)
    (inv.push_mem_relations δ T)

/-- The action on the class of a diagram. -/
theorem act_classOf (inv : Invariant) (δ : ℂ) {x y : ShadedObj} (T : ShadedDiagram x y)
    (D : ShadedDiagram inv.base x) :
    inv.act δ T (inv.classOf D) =
      δ ^ T.1.circles D.1 • inv.classOf ⟨T.1.comp D.1, T.2.comp D.2⟩ := by
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  exact congrArg Submodule.Quotient.mk
    ((Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _))

/-- A family of sesquilinear forms, conjugate linear in the first variable, on the lowest weight
module is invariant at loop value `δ` when the reflected diagram `T*` is adjoint to `T` for the
action `Invariant.act`, stated on the spanning classes of diagrams.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: invariance alone, which at the lowest weight leaves a form free up to a scalar; positivity and the normalisation at the generator are conditions of `Invariant.CarriesPositiveForm`, so the zero form is invariant. -/
def IsInvariantForm (inv : Invariant) (δ : ℝ)
    (B : ∀ x, inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ) : Prop :=
  ∀ (x y : ShadedObj) (T : ShadedDiagram x y) (D : ShadedDiagram inv.base x)
    (D' : ShadedDiagram inv.base y) (TD : ShadedDiagram inv.base y)
    (T'D' : ShadedDiagram inv.base x),
    TD.1 = T.1.comp D.1 → T'D'.1 = T.1.adjoint.comp D'.1 →
      (δ : ℂ) ^ T.1.circles D.1 * B y (inv.classOf TD) (inv.classOf D') =
        (δ : ℂ) ^ T.1.adjoint.circles D'.1 * B x (inv.classOf D) (inv.classOf T'D')

/-- The lowest weight module carries a positive semidefinite invariant form at loop value `δ`
that takes the value `1` on its generator, the class of the radial diagram.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: the form is normalised at the generator, so that the zero form does not count. -/
def CarriesPositiveForm (inv : Invariant) (δ : ℝ) : Prop :=
  ∃ B : ∀ x, inv.LowestWeightModule x →ₗ⋆[ℂ] inv.LowestWeightModule x →ₗ[ℂ] ℂ,
    inv.IsInvariantForm δ B ∧
    (∀ x v, 0 ≤ (B x v v).re ∧ (B x v v).im = 0) ∧
    B inv.base (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩)
      (inv.classOf ⟨Diagram.id _, Diagram.isShaded_id _⟩) = 1

end Invariant

/-- The representation has the invariant: for `rotation k ω` its lowest weight is `k` and the
rotation by two marked points multiplies the lowest weight vectors by `ω`; for `loop t` its
lowest weight is `0`, `t` is positive and both double loops act as `t`; for `shading s` its
lowest weight is `0`, both double loops act as zero, the space at that empty object is nonzero and
the other one is zero.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: the parameter `t` of `loop t` is the scalar of the double loop, `μ ^ 2` for the parameter `μ` of Jones. -/
def HilbertRep.HasInvariant {δ : ℝ} (V : ShadedRep.{u} δ) : Invariant → Prop
  | .rotation k ω => V.HasLowestWeight k ∧
      ∀ v ∈ V.lowestWeightVectors (.marked k), V.map (ShadedDiagram.rho k) v = ω • v
  | .loop t => V.HasLowestWeight 0 ∧ 0 < t ∧
      ∀ s, V.map (ShadedDiagram.doubleLoop s) = (t : ℂ) • ContinuousLinearMap.id ℂ _
  | .shading s => V.HasLowestWeight 0 ∧ (∀ s', V.map (ShadedDiagram.doubleLoop s') = 0) ∧
      Nontrivial (V.space (.empty s)) ∧ Subsingleton (V.space (.empty !s))

end AnnularTL
