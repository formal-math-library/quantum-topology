import Canon.Other.Proofs.Lemmas.TQFT.Surface.ClosedNormalForm
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Exchange
import Canon.Other.Proofs.Lemmas.TQFT.Surface.GenusExistence
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelClassification

/-!
# Unit laws force discs and pairs of pants

If a bordism from the empty manifold to a connected one-manifold beside a cylinder, followed by a
bordism from two copies to one, is a cylinder, then the first is connected of Euler characteristic
`1` and the second connected of Euler characteristic `-1`; so also for the dual law.

## Main results

* `Bordism.shape_of_unit`, `Bordism.shape_of_counit`.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- Two middle components that lie on different components of one part, in a connected chain, are
all of that part and lie on the only component of the other. -/
theorem eq_or_of_pair_connected {S A B : Type*} {α : S → A} {β : S → B} {s t : S}
    (hst : ∀ u, u = s ∨ u = t) (hα : α s ≠ α t)
    (h : ∀ P : A ⊕ B → Prop, (∀ u, P (.inl (α u)) ↔ P (.inr (β u))) → ∀ z z', P z → P z') :
    (∀ a, a = α s ∨ a = α t) ∧ ∀ b, b = β s := by
  have hA : ∀ a, a = α s ∨ a = α t := fun a ↦ by
    by_contra ha
    rw [not_or] at ha
    refine ha.1 (Sum.inl_injective (h (· = .inl a) (fun u ↦ iff_of_false ?_ (by simp))
      (.inl a) (.inl (α s)) rfl)).symm
    rcases hst u with rfl | rfl <;> simp [Ne.symm ha.1, Ne.symm ha.2]
  have hB : β t = β s := by
    by_contra hne
    have := h (fun z ↦ z = .inl (α s) ∨ z = .inr (β s)) (fun u ↦ by
      rcases hst u with rfl | rfl
      · simp
      · simp [hα.symm, hne]) (.inl (α s)) (.inl (α t)) (Or.inl rfl)
    simp [hα.symm] at this
  refine ⟨hA, fun b ↦ ?_⟩
  by_contra hb
  refine absurd (h (· = .inr b) (fun u ↦ iff_of_false (by simp) ?_) (.inr b) (.inl (α s)) rfl)
    (by simp)
  rcases hst u with rfl | rfl <;> simp [Ne.symm hb, hB]

namespace Bordism

/-- One component. -/
theorem subsingleton_components {M : Type*} [TopologicalSpace M] [PreconnectedSpace M] :
    Subsingleton (ConnectedComponents M) :=
  ⟨fun a b ↦ by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe b
    exact ConnectedComponents.coe_eq_coe'.2 (PreconnectedSpace.isPreconnected_univ
      |>.subset_connectedComponent (mem_univ b) (mem_univ a))⟩

/-- A space with one component is connected. -/
theorem connectedSpace_of_eq {M : Type*} [TopologicalSpace M] {c : ConnectedComponents M}
    (h : ∀ c', c' = c) : ConnectedSpace M := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  exact connectedSpace_iff_connectedComponent.2
    ⟨x, eq_univ_of_forall fun y ↦ ConnectedComponents.coe_eq_coe'.1 (h y)⟩

/-- A connected bordism has a genus. -/
theorem exists_eulerChar_eq {X Y : ClosedOrientedManifold 1} (W : Bordism X Y)
    [ConnectedSpace W.carrier] :
    ∃ g : ℕ, HasEulerChar W.carrier (2 - 2 * (g : ℤ) - TQFT.componentCount X.carrier -
      TQFT.componentCount Y.carrier) := by
  obtain ⟨g, hg⟩ := exists_isComponentGenus TQFT.isModelHom_of_oneCriticalPoint W
  have := subsingleton_components (M := W.carrier)
  set c := ConnectedComponents.mk (Classical.arbitrary W.carrier)
  refine ⟨g c, ?_⟩
  have h := hg c
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun s ↦ Subsingleton.elim _ _),
    Nat.card_congr (Equiv.subtypeUnivEquiv fun s ↦ Subsingleton.elim _ _),
    show (ConnectedComponents.mk ⁻¹' {c} : Set W.carrier) = univ from
      eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _] at h
  exact h.of_homeomorph (Homeomorph.Set.univ W.carrier)

variable {A E : Bord 1} [ConnectedSpace A.manifold.carrier] [IsEmpty E.manifold.carrier]

/-- A bordism equivalent to a cylinder on one component has one component and Euler
characteristic `0`. -/
theorem eq_of_isDiffeoHom {X Y : Bord 1}
    (hX : Subsingleton (ConnectedComponents X.manifold.carrier))
    {W : Bordism X.manifold Y.manifold} (h : TQFT.IsDiffeoHom (Bord.homMk W)) :
    Subsingleton (ConnectedComponents W.carrier) ∧ HasEulerChar W.carrier 0 := by
  obtain ⟨φ, hφ, h⟩ := h
  have he := Bord.homMk_eq_iff.1 h
  obtain ⟨e, -, -, -⟩ := W.exists_equiv_of_isEquivalent he
  obtain ⟨eφ, -⟩ := exists_equiv_cylinder φ hφ
  obtain ⟨Φ, -⟩ := he
  exact ⟨(e.trans eφ.symm).injective.subsingleton,
    ((TQFT.hasEulerChar_cylinder_clopen (X := X.manifold) isClopen_univ).of_homeomorph
      (Homeomorph.Set.univ _)).of_homeomorph Φ.toHomeomorph.symm⟩

/-- The disjoint union with an empty one-manifold has one component. -/
theorem subsingleton_components_sum_empty :
    Subsingleton (ConnectedComponents (A.manifold.disjointUnion E.manifold).carrier) := by
  have := subsingleton_components (M := A.manifold.carrier)
  have : IsEmpty (ConnectedComponents E.manifold.carrier) :=
    ConnectedComponents.surjective_coe.isEmpty
  have := (Equiv.sumEmpty (ConnectedComponents A.manifold.carrier)
    (ConnectedComponents E.manifold.carrier)).injective.subsingleton
  exact (TQFT.Labelling.sumComponentsEquiv A.manifold.carrier
      E.manifold.carrier).injective.subsingleton

/-- A left factor beside a cylinder and a right factor composing to a cylinder: a disc and a pair
of pants. -/
theorem shape_of_unit {D : Bordism E.manifold A.manifold}
    {V : Bordism (A.manifold.disjointUnion A.manifold) A.manifold}
    (h : TQFT.IsDiffeoHom (Bord.sumHom (𝟙 A) (Bord.homMk D) ≫
      Bord.homMk (X := { manifold := A.manifold.disjointUnion A.manifold }) (Y := A) V)) :
    (ConnectedSpace D.carrier ∧ HasEulerChar D.carrier 1) ∧
      ConnectedSpace V.carrier ∧ HasEulerChar V.carrier (-1) := by
  set C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) A.manifold.carrier ∞)
    (isOrientationPreserving_id _)
  set W := C.sum D
  obtain ⟨hc, hχ⟩ := eq_of_isDiffeoHom
    (X := { manifold := A.manifold.disjointUnion E.manifold }) subsingleton_components_sum_empty
    (W := W.comp V) ((Bord.homMk_comp W V).symm ▸ h)
  have := subsingleton_components (M := A.manifold.carrier)
  obtain ⟨a⟩ : Nonempty (ConnectedComponents A.manifold.carrier) :=
    ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩
  obtain ⟨e, -, he, -⟩ := C.exists_equiv_sum D
  set eY := TQFT.Labelling.sumComponentsEquiv A.manifold.carrier A.manifold.carrier
  have hes : ∀ u, e (W.outComponent u) = Sum.map C.outComponent D.outComponent (eY u) := he
  obtain ⟨hW, hV⟩ := eq_or_of_pair_connected (α := W.outComponent) (β := V.inComponent)
    (s := eY.symm (.inl a)) (t := eY.symm (.inr a))
    (fun u ↦ by
      rcases hu : eY u with x | x <;> [left; right] <;>
        rw [Equiv.eq_symm_apply, hu, Subsingleton.elim x a])
    (fun hh ↦ by
      have := congrArg e hh
      simp [hes] at this)
    (fun P hP z z' hz ↦ W.compComponent_minimal V P hP (hc.elim _ _) hz)
  have hD : ConnectedSpace D.carrier := connectedSpace_of_eq (c := D.outComponent a) fun c ↦ by
    rcases hW (e.symm (.inr c)) with h' | h' <;>
      simpa [hes] using congrArg e h'
  have hV' : ConnectedSpace V.carrier := connectedSpace_of_eq hV
  obtain ⟨g, hg⟩ := D.exists_eulerChar_eq
  obtain ⟨k, hk⟩ := V.exists_eulerChar_eq
  have hA : TQFT.componentCount A.manifold.carrier = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨a⟩⟩
  have hE : TQFT.componentCount E.manifold.carrier = 0 :=
    have : IsEmpty (ConnectedComponents E.manifold.carrier) :=
      ConnectedComponents.surjective_coe.isEmpty
    Nat.card_of_isEmpty
  have hAA : TQFT.componentCount (A.manifold.disjointUnion A.manifold).carrier = 2 :=
    (TQFT.Labelling.componentCount_sum _ _).trans (by rw [hA])
  rw [hA, hE] at hg
  rw [hA, hAA] at hk
  have hC : HasEulerChar C.carrier 0 :=
    (TQFT.hasEulerChar_cylinder_clopen (X := A.manifold) isClopen_univ).of_homeomorph
      (Homeomorph.Set.univ _)
  have hsum := hχ.unique (TQFT.hasEulerChar_comp W V (hC.sum hg) hk)
  refine ⟨⟨hD, ?_⟩, hV', ?_⟩
  · convert hg using 1; omega
  · convert hk using 1; omega

/-- A left factor followed by a right factor beside a cylinder composing to a cylinder: a pair of
pants and a disc. -/
theorem shape_of_counit {V : Bordism A.manifold (A.manifold.disjointUnion A.manifold)}
    {D : Bordism A.manifold E.manifold}
    (h : TQFT.IsDiffeoHom (Bord.homMk (X := A)
      (Y := { manifold := A.manifold.disjointUnion A.manifold }) V ≫
        Bord.sumHom (𝟙 A) (Bord.homMk D))) :
    (ConnectedSpace D.carrier ∧ HasEulerChar D.carrier 1) ∧
      ConnectedSpace V.carrier ∧ HasEulerChar V.carrier (-1) := by
  set C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) A.manifold.carrier ∞)
    (isOrientationPreserving_id _)
  set W := C.sum D
  obtain ⟨hc, hχ⟩ := eq_of_isDiffeoHom (subsingleton_components (M := A.manifold.carrier))
    (Y := { manifold := A.manifold.disjointUnion E.manifold })
    (W := V.comp W) ((Bord.homMk_comp V W).symm ▸ h)
  have := subsingleton_components (M := A.manifold.carrier)
  obtain ⟨a⟩ : Nonempty (ConnectedComponents A.manifold.carrier) :=
    ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩
  obtain ⟨e, he, -, -⟩ := C.exists_equiv_sum D
  set eY := TQFT.Labelling.sumComponentsEquiv A.manifold.carrier A.manifold.carrier
  have hes : ∀ u, e (W.inComponent u) = Sum.map C.inComponent D.inComponent (eY u) := he
  obtain ⟨hW, hV⟩ := eq_or_of_pair_connected (α := W.inComponent) (β := V.outComponent)
    (s := eY.symm (.inl a)) (t := eY.symm (.inr a))
    (fun u ↦ by
      rcases hu : eY u with x | x <;> [left; right] <;>
        rw [Equiv.eq_symm_apply, hu, Subsingleton.elim x a])
    (fun hh ↦ by
      have := congrArg e hh
      simp [hes] at this)
    (fun P hP z z' hz ↦ by
      have := V.compComponent_minimal W (P ∘ Sum.swap) (fun u ↦ (hP u).symm) (z := z.swap)
        (z' := z'.swap) (hc.elim _ _)
      simpa using this (by simpa using hz))
  have hD : ConnectedSpace D.carrier := connectedSpace_of_eq (c := D.inComponent a) fun c ↦ by
    rcases hW (e.symm (.inr c)) with h' | h' <;>
      simpa [hes] using congrArg e h'
  have hV' : ConnectedSpace V.carrier := connectedSpace_of_eq hV
  obtain ⟨g, hg⟩ := D.exists_eulerChar_eq
  obtain ⟨k, hk⟩ := V.exists_eulerChar_eq
  have hA : TQFT.componentCount A.manifold.carrier = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨a⟩⟩
  have hE : TQFT.componentCount E.manifold.carrier = 0 :=
    have : IsEmpty (ConnectedComponents E.manifold.carrier) :=
      ConnectedComponents.surjective_coe.isEmpty
    Nat.card_of_isEmpty
  have hAA : TQFT.componentCount (A.manifold.disjointUnion A.manifold).carrier = 2 :=
    (TQFT.Labelling.componentCount_sum _ _).trans (by rw [hA])
  rw [hA, hE] at hg
  rw [hA, hAA] at hk
  have hC : HasEulerChar C.carrier 0 :=
    (TQFT.hasEulerChar_cylinder_clopen (X := A.manifold) isClopen_univ).of_homeomorph
      (Homeomorph.Set.univ _)
  have hsum := hχ.unique (TQFT.hasEulerChar_comp V W hk (hC.sum hg))
  refine ⟨⟨hD, ?_⟩, hV', ?_⟩
  · convert hg using 1; omega
  · convert hk using 1; omega

end Bordism

end Canon
