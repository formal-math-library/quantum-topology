/-
Tests for the Ptolemy groupoid and its operators.
-/
import Canon.QuantumTeichmuller.PtolemyGroupoid
import Canon.Cluster.QuantumIntertwiner.Sanity
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.FlipCommute
import Canon.Lemmas.FareySet.FlipExistence
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.FlipUnique
import Canon.Lemmas.FareySet.PuncturedMonogon
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.QuantumTeichmuller.Polygon
import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary
import Canon.Lemmas.Cluster.QuantumIntertwiner.Phase
import Canon.Lemmas.FurtherTheory.PtolemyTransport

/-!
# Tests for `FareySet.PtolemyGroupoid`

* A flip keeps the other labels and a relabelling moves the label `l` to `σ l`; the folded edge of
  the once-punctured monogon has no flip.
* The pentagon gives an instance of the pentagon relation, every relation has one of six shapes,
  and every morphism of the groupoid is invertible.
* A flip and the flip back invert one another up to a number of modulus one.
* The operators of composites are isometries and are those of the feed cluster transformations
  along the composites, composed in the reversed order; on the sphere with three punctures a flip
  acts by the reflection of the flipped coordinate, and on the torus with one puncture its
  monomial part is that of the feed of the triangulation that is flipped.
-/

noncomputable section

open CategoryTheory MeasureTheory

namespace FareySet.PtolemyGroupoidTests

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T T' T'' : IdealTriangulation G p cusp ι}

/-- Property: a flip changes the triangulation only at its label, a relabelling by `σ` gives the
edge labelled `l` the label `σ l`. -/
theorem step_spec (e : PtolemyStep T T') :
    (∀ k, e = Sum.inl k → T ≠ T' ∧
      ∀ (s : Sym2 C) (j : ι), j ≠ k.1 → (T.label s = some j ↔ T'.label s = some j)) ∧
    ∀ σ, e = Sum.inr σ → ∀ (s : Sym2 C) (l : ι), T.label s = some l →
      T'.label s = some (σ.1 l) := by
  refine ⟨fun k _ => k.2, fun σ _ s l h => ?_⟩
  obtain ⟨σ, rfl⟩ := σ
  show (T.label s).map _ = _
  rw [h]
  rfl

/-- Example: on the torus with one puncture the edge `1` has a flip. -/
theorem exists_step_puncturedTorus :
    ∃ T', ∃ e : PtolemyStep Modular.puncturedTorus T', ∃ k, e = Sum.inl k ∧ k.1 = 1 := by
  obtain ⟨T', h, -⟩ := Modular.exists_isFlip_puncturedTorus
  exact ⟨T', Sum.inl ⟨1, h⟩, _, rfl, rfl⟩

open PuncturedPolygon in
/-- Failure: no step is a flip of the folded edge of the once-punctured monogon. -/
theorem monogon_no_step (T' : ModelTriangulation (Multiplicative ℤ) (Cusp 1) (Fin 2))
    (e : PtolemyStep monogon T') (k : {k // monogon.IsFlip T' k}) (_h : e = Sum.inl k) :
    k.1 ≠ 1 := by
  intro hk
  have hf : monogon.IsFlip T' 1 := hk ▸ k.2
  refine absurd (cornerCount_self_of_isFlip hf) ?_
  rw [← ne_eq, ← isFoldedEdge_iff]
  refine ⟨(puncture 1, vertex 1 0, vertex 1 1), ?_, rfl, rfl, rfl⟩
  show sbtw _ _ _
  rw [PuncturedPolygon.sbtw_iff, vertex_lt_vertex]
  exact Or.inr (Or.inl ⟨by omega, vertex_lt_puncture _⟩)

/-- The letters of a composite: the flipped labels and the permutations, in their order. -/
def word : {T' : IdealTriangulation G p cusp ι} → Quiver.Path T T' → List (ι ⊕ Equiv.Perm ι)
  | _, .nil => []
  | _, .cons c e => word c ++ [Sum.map Subtype.val Subtype.val e]

variable [DecidableEq ι]

/-- Property: a relation has one of six shapes, and its side conditions hold at its source. -/
theorem rel_shape {a b : (Paths.of _).obj T ⟶ (Paths.of _).obj T'} (h : PtolemyRel a b) :
    (∃ k, word a = [.inl k, .inl k] ∧ word b = []) ∨
    (∃ k l, k ≠ l ∧ T.cornerCount k l = 0 ∧ T.cornerCount l k = 0 ∧
      word a = [.inl k, .inl l] ∧ word b = [.inl l, .inl k]) ∨
    (∃ i j, i ≠ j ∧ ¬ T.IsFoldedEdge i ∧ ¬ T.IsFoldedEdge j ∧
      T.cornerCount i j + T.cornerCount j i = 1 ∧
      word a = [.inl i, .inl j, .inl i, .inl j, .inl i] ∧ word b = [.inr (Equiv.swap i j)]) ∨
    (∃ σ k, word a = [.inl k, .inr σ] ∧ word b = [.inr σ, .inl (σ k)]) ∨
    (∃ σ τ, word a = [.inr σ, .inr τ] ∧ word b = [.inr (τ * σ)]) ∨
    (word a = [.inr 1] ∧ word b = []) := by
  cases h with
  | flip_flip k h h' => exact Or.inl ⟨k, rfl, rfl⟩
  | flip_comm k l hkl hc hc' h₁ h₁₃ h₂ h₂₃ =>
    exact Or.inr (Or.inl ⟨k, l, hkl, hc, hc', rfl, rfl⟩)
  | pentagon i j hij hi hj hc h₁ h₂ h₃ h₄ h₅ =>
    exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, hi, hj, hc, rfl, rfl⟩))
  | relabel_flip σ k h h' => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨σ, k, rfl, rfl⟩)))
  | relabel_comp σ τ h h' h'' =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨σ, τ, rfl, rfl⟩))))
  | relabel_one h => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

/-- Failure: four flips at one edge against none are no relation. -/
theorem not_rel_four_flips (k : ι) (h : T.IsFlip T' k) (h' : T'.IsFlip T k) :
    ¬ PtolemyRel (flipPath k h ≫ flipPath k h' ≫ flipPath k h ≫ flipPath k h')
      (𝟙 ((Paths.of _).obj T)) := by
  intro hr
  rcases rel_shape hr with ⟨_, e, -⟩ | ⟨_, _, -, -, -, e, -⟩ | ⟨_, _, -, -, -, -, e, -⟩ |
    ⟨_, _, e, -⟩ | ⟨_, _, e, -⟩ | ⟨e, -⟩ <;> simpa using (show (4 : ℕ) = _ from congrArg List.length e)

/-- Property: relabellings carry a flip at `k` to the flip at `σ k`. -/
theorem rel_relabel_flip (σ : Equiv.Perm ι) (k : ι) (h : T.IsFlip T' k) :
    ∃ h' : (T.reindex σ.symm).IsFlip (T'.reindex σ.symm) (σ k),
      PtolemyRel (flipPath k h ≫ relabelPath σ rfl) (relabelPath σ rfl ≫ flipPath (σ k) h') := by
  have h' := h.reindex σ.symm
  rw [Equiv.symm_symm] at h'
  exact ⟨h', PtolemyRel.relabel_flip σ k h h'⟩

/-- Property: two relabellings compose as permutations do. -/
theorem rel_relabel_comp (σ τ : Equiv.Perm ι) :
    ∃ h'' : (T.reindex σ.symm).reindex τ.symm = T.reindex (τ * σ).symm,
      PtolemyRel (relabelPath σ rfl ≫ relabelPath τ rfl) (relabelPath (τ * σ) h'') := by
  have h'' : (T.reindex σ.symm).reindex τ.symm = T.reindex (τ * σ).symm :=
    reindex_reindex T σ.symm τ.symm
  exact ⟨h'', PtolemyRel.relabel_comp σ τ rfl rfl h''⟩

open Polygon in
attribute [local instance] sbtwDecidable in
/-- Example: the five triangulations of the pentagon with labelled diagonals give the pentagon
relation, with the transposition of the two labels. -/
theorem pentagon_rel :
    ∃ (h₁ : (Polygon.pentagon 0 true).IsFlip (Polygon.pentagon 3 false) 5)
      (h₂ : (Polygon.pentagon 3 false).IsFlip (Polygon.pentagon 1 true) 6)
      (h₃ : (Polygon.pentagon 1 true).IsFlip (Polygon.pentagon 4 false) 5)
      (h₄ : (Polygon.pentagon 4 false).IsFlip (Polygon.pentagon 2 true) 6)
      (h₅ : (Polygon.pentagon 2 true).IsFlip
        ((Polygon.pentagon 0 true).reindex (Equiv.swap 5 6).symm) 5),
      PtolemyRel
        (flipPath 5 h₁ ≫ flipPath 6 h₂ ≫ flipPath 5 h₃ ≫ flipPath 6 h₄ ≫ flipPath 5 h₅)
        (relabelPath (Equiv.swap 5 6) rfl) := by
  have key : ∀ (v w : Fin 5) (b d : Bool) (k : Fin 7),
      (∃ x y, pentagonLabel v b x y ≠ pentagonLabel w d x y) →
      (∀ x y j, j ≠ k → (pentagonLabel v b x y = some j ↔ pentagonLabel w d x y = some j)) →
      (Polygon.pentagon v b).IsFlip (Polygon.pentagon w d) k := by
    rintro v w b d k ⟨x, y, hne⟩ hk
    refine ⟨fun e => hne ?_, fun s => ?_⟩
    · rw [← pentagon_label, ← pentagon_label, e]
    · induction s using Sym2.ind with
      | _ x y => exact hk x y
  have e0 : (Polygon.pentagon 0 true).reindex (Equiv.swap (5 : Fin 7) 6).symm =
      Polygon.pentagon 0 false := by
    refine ext_label (funext fun s => ?_)
    induction s using Sym2.ind with
    | _ x y =>
      show (pentagonLabel 0 true x y).map _ = pentagonLabel 0 false x y
      revert x y
      decide
  have h₁ := key 0 3 true false 5 (by decide) (by decide)
  have h₂ := key 3 1 false true 6 (by decide) (by decide)
  have h₃ := key 1 4 true false 5 (by decide) (by decide)
  have h₄ := key 4 2 false true 6 (by decide) (by decide)
  have h₅ := key 2 0 true false 5 (by decide) (by decide)
  rw [← e0] at h₅
  refine ⟨h₁, h₂, h₃, h₄, h₅, PtolemyRel.pentagon 5 6 (by decide) ?_ ?_ ?_ h₁ h₂ h₃ h₄ h₅⟩
  · rw [isFoldedEdge_iff, not_not]
    exact cornerCount_self_of_isFlip h₁
  · rw [isFoldedEdge_iff, not_not, cornerCount_eq_card]
    decide
  · rw [cornerCount_eq_card, cornerCount_eq_card]
    decide

/-- Property: two flips at edges with no corner between them close up to a relation. -/
theorem exists_rel_flip_comm {T₁ T₂ : IdealTriangulation G p cusp ι} {k l : ι}
    (h₁ : T.IsFlip T₁ k) (h₂ : T.IsFlip T₂ l) (hkl : k ≠ l) (hc : T.cornerCount k l = 0)
    (hc' : T.cornerCount l k = 0) :
    ∃ (T₃ : IdealTriangulation G p cusp ι) (h₁₃ : T₁.IsFlip T₃ l) (h₂₃ : T₂.IsFlip T₃ k),
      PtolemyRel (flipPath k h₁ ≫ flipPath l h₁₃) (flipPath l h₂ ≫ flipPath k h₂₃) := by
  have := T.isFareyAction
  obtain ⟨T₃, h₂₃, h₁₃⟩ := h₁.exists_isFlip_of_cornerCount_eq_zero
    (fun U j v₁ v₂ v₃ v₄ hq hj a b c d => (hq.exists_isFlip hj a b c d).imp fun _ h => h.1)
    h₂ hkl hc hc'
  exact ⟨T₃, h₁₃, h₂₃, PtolemyRel.flip_comm k l hkl hc hc' h₁ h₁₃ h₂ h₂₃⟩

/-- Value: in the groupoid a flip followed by the flip back is the identity. -/
theorem flip_flip_eq (k : ι) (h : T.IsFlip T' k) :
    (CategoryTheory.Quotient.functor PtolemyRel).map (flipPath k h ≫ flipPath k h.symm) =
      𝟙 ((CategoryTheory.Quotient.functor PtolemyRel).obj ((Paths.of _).obj T)) := by
  rw [CategoryTheory.Quotient.sound _ (PtolemyRel.flip_flip k h h.symm)]
  exact CategoryTheory.Functor.map_id _ _

/-- Property: every morphism of the Ptolemy groupoid is invertible. -/
theorem isIso_map : ∀ {T' : IdealTriangulation G p cusp ι}
    (c : (Paths.of _).obj T ⟶ (Paths.of _).obj T'),
    IsIso ((CategoryTheory.Quotient.functor PtolemyRel).map c) := by
  let F := CategoryTheory.Quotient.functor (PtolemyRel (G := G) (p := p) (cusp := cusp) (ι := ι))
  have hflip : ∀ {A B : IdealTriangulation G p cusp ι} (k : ι) (h : A.IsFlip B k),
      IsIso (F.map (flipPath k h)) := fun k h =>
    ⟨F.map (flipPath k h.symm), by rw [← F.map_comp]; exact flip_flip_eq k h,
      by rw [← F.map_comp]; exact flip_flip_eq k h.symm⟩
  have h1 : ∀ {A : IdealTriangulation G p cusp ι} (h : A = A.reindex (1 : Equiv.Perm ι).symm),
      F.map (relabelPath 1 h) = 𝟙 _ := fun h => by
    rw [CategoryTheory.Quotient.sound _ (PtolemyRel.relabel_one h)]
    exact F.map_id _
  have hrel : ∀ {A B : IdealTriangulation G p cusp ι} (σ : Equiv.Perm ι)
      (h : B = A.reindex σ.symm), IsIso (F.map (relabelPath σ h)) := fun {A B} σ h => by
    have hb : A = B.reindex (σ⁻¹).symm := by
      subst h
      rw [reindex_reindex]
      simp [← Equiv.Perm.inv_def, reindex_one]
    refine ⟨F.map (relabelPath σ⁻¹ hb), ?_, ?_⟩
    · rw [← F.map_comp]
      have ha : A = A.reindex (σ⁻¹ * σ).symm := by simp [← Equiv.Perm.inv_def, reindex_one]
      refine (CategoryTheory.Quotient.sound _ (PtolemyRel.relabel_comp σ σ⁻¹ h hb ha)).trans ?_
      have := inv_mul_cancel σ
      generalize σ⁻¹ * σ = ρ at ha this ⊢
      subst this
      exact h1 ha
    · rw [← F.map_comp]
      have ha : B = B.reindex (σ * σ⁻¹).symm := by simp [← Equiv.Perm.inv_def, reindex_one]
      refine (CategoryTheory.Quotient.sound _ (PtolemyRel.relabel_comp σ⁻¹ σ hb h ha)).trans ?_
      have := mul_inv_cancel σ
      generalize σ * σ⁻¹ = ρ at ha this ⊢
      subst this
      exact h1 ha
  intro T' c
  change Quiver.Path T T' at c
  induction c with
  | nil => exact inferInstanceAs (IsIso (F.map (𝟙 _)))
  | @cons B C' c e ih =>
    have he : IsIso (F.map (show (Paths.of _).obj B ⟶ (Paths.of _).obj C' from e.toPath)) := by
      obtain ⟨k, h⟩ | ⟨σ, h⟩ := e
      · exact hflip k h
      · exact hrel σ h
    have hc : F.map (Quiver.Path.cons c e) =
        F.map c ≫ F.map (show (Paths.of _).obj B ⟶ (Paths.of _).obj C' from e.toPath) :=
      F.map_comp (Y := (Paths.of _).obj B) (Z := (Paths.of _).obj C') c e.toPath
    show IsIso (F.map (Quiver.Path.cons c e))
    have : IsIso (F.map c) := ih
    exact hc ▸ IsIso.comp_isIso' ih he

/-- Property: in the Ptolemy groupoid every morphism is invertible. -/
theorem ptolemyGroupoid_isIso {X Y : PtolemyGroupoid G p cusp ι} (f : X ⟶ Y) : IsIso f := by
  obtain ⟨c, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective
    (X := X.as) (Y := Y.as) f
  exact isIso_map c

/-- Value: in the Ptolemy groupoid of the pentagon five flips are the transposition of the two
diagonals. -/
theorem ptolemyGroupoid_pentagon :
    ∃ (h₁ : (Polygon.pentagon 0 true).IsFlip (Polygon.pentagon 3 false) 5)
      (h₂ : (Polygon.pentagon 3 false).IsFlip (Polygon.pentagon 1 true) 6)
      (h₃ : (Polygon.pentagon 1 true).IsFlip (Polygon.pentagon 4 false) 5)
      (h₄ : (Polygon.pentagon 4 false).IsFlip (Polygon.pentagon 2 true) 6)
      (h₅ : (Polygon.pentagon 2 true).IsFlip
        ((Polygon.pentagon 0 true).reindex (Equiv.swap 5 6).symm) 5),
      ((CategoryTheory.Quotient.functor PtolemyRel).map
          (flipPath 5 h₁ ≫ flipPath 6 h₂ ≫ flipPath 5 h₃ ≫ flipPath 6 h₄ ≫ flipPath 5 h₅) :
        (⟨(Paths.of _).obj (Polygon.pentagon 0 true)⟩ :
          PtolemyGroupoid (⊥ : Subgroup (Equiv.Perm (Fin 5)))
            (modelProj (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7))
            (modelCusp (⊥ : Subgroup (Equiv.Perm (Fin 5))) (Fin 5) (Fin 7)) (Fin 7)) ⟶ _) =
        (CategoryTheory.Quotient.functor PtolemyRel).map
          (relabelPath (Equiv.swap 5 6) rfl) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h⟩ := pentagon_rel
  exact ⟨h₁, h₂, h₃, h₄, h₅, CategoryTheory.Quotient.sound _ h⟩

variable [Fintype ι] (ħ : ℝ)

/-- Value: the operators of the empty composite, of a single step and of a composite. -/
theorem operator_laws :
    ptolemyOperator ħ (Quiver.Path.nil : Quiver.Path T T) = ContinuousLinearMap.id ℂ _ ∧
    (∀ (k : ι) (h : T.IsFlip T' k), ptolemyOperator ħ (flipPath k h) =
      T.surfaceFeed.mutationIntertwiner ħ k (Equiv.refl ι)) ∧
    ∀ (c : Quiver.Path T T') (d : Quiver.Path T' T''),
      ptolemyOperator ħ (c.comp d) = ptolemyOperator ħ c ∘L ptolemyOperator ħ d := by
  refine ⟨rfl, fun k h => ContinuousLinearMap.id_comp _, fun c d => ?_⟩
  induction d with
  | nil => exact (ContinuousLinearMap.comp_id _).symm
  | cons d e ih =>
    rw [Quiver.Path.comp_cons, ptolemyOperator, ptolemyOperator, ih]
    rfl

/-- Value: a relabelling by `σ` takes `h` to `a ↦ h (a ∘ σ⁻¹)`: the label `l` of the source is
the label `σ l` of the target. -/
theorem operator_relabelPath (σ : Equiv.Perm ι) (hT : T' = T.reindex σ.symm)
    (h : Schrodinger.L2 ι) :
    (ptolemyOperator ħ (relabelPath σ hT) h : (ι → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (a ∘ σ.symm) :=
  Cluster.QuantumIntertwinerSanity.coeFn_relabelling σ h

/-- Value: two relabellings act as the one by their product. -/
theorem operator_relabelPath_comp (σ τ : Equiv.Perm ι) (h₁ : T' = T.reindex σ.symm)
    (h₂ : T'' = T'.reindex τ.symm) (h : Schrodinger.L2 ι) :
    (ptolemyOperator ħ (relabelPath σ h₁ ≫ relabelPath τ h₂) h : (ι → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (a ∘ (τ * σ : Equiv.Perm ι).symm) := by
  have e : ptolemyOperator ħ (relabelPath σ h₁ ≫ relabelPath τ h₂) =
      Cluster.relabelling σ ∘L Cluster.relabelling τ := by
    show (_ ∘L Cluster.relabelling σ) ∘L Cluster.relabelling τ = _
    exact congrArg (· ∘L _) (ContinuousLinearMap.id_comp _)
  rw [e, Cluster.QuantumIntertwinerSanity.relabelling_comp]
  exact Cluster.QuantumIntertwinerSanity.coeFn_relabelling _ h

/-- Property: the operators of composites are isometries. -/
theorem norm_operator (c : Quiver.Path T T') (h : Schrodinger.L2 ι) :
    ‖ptolemyOperator ħ c h‖ = ‖h‖ := by
  induction c generalizing h with
  | nil => rfl
  | cons c e ih =>
    rw [ptolemyOperator, ContinuousLinearMap.comp_apply, ih]
    obtain k | σ := e
    · exact Cluster.QuantumIntertwinerSanity.norm_mutationIntertwiner _ ħ _ _ _
    · exact LinearIsometry.norm_map _ _

/-- Property: the operator of the flip back, from the space of the source to that of the target,
inverts that of the flip up to a number of modulus one. -/
theorem operator_flip_back (hħ : 0 < ħ) (k : ι) (h : T.IsFlip T' k) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ptolemyOperator ħ (flipPath k h) ∘L
      ptolemyOperator ħ (flipPath k h.symm) = a • ContinuousLinearMap.id ℂ _ := by
  rw [(operator_laws (T'' := T') ħ).2.1 k h, (operator_laws (T'' := T) ħ).2.1 k h.symm,
    Cluster.RationalFeed.eq_of_isMutation h.isMutation_surfaceFeed]
  exact T.surfaceFeed.toRationalFeed.exists_mutationIntertwiner_sq hħ k

open Cluster in
open Classical in
/-- Link to the operators of feed cluster transformations: a composite of flips and relabellings
has the operator of the feed cluster transformation along it, from the feed of its source to that
of its target, and a flip that of the mutation at the flipped edge. -/
theorem operator_eq_quantumIntertwiner {ι : Type} [Finite ι]
    {T T' : IdealTriangulation G p cusp ι} (c : Quiver.Path T T') :
    letI := Fintype.ofFinite ι
    quantumIntertwiner ħ (FurtherTheory.forwardPath c) = ptolemyOperator ħ c ∧
      ∀ (k : ι) (h : T.IsFlip T' k), ptolemyOperator ħ (flipPath k h) =
        quantumIntertwiner ħ (mutationPath (f := T.indexedFeed) (g := T'.indexedFeed) k
          (Equiv.refl ι) h.isMutation_surfaceFeed) :=
  ⟨FurtherTheory.quantumIntertwiner_forwardPath ħ c,
    fun k h => (FurtherTheory.quantumIntertwiner_forwardPath ħ (flipPath k h)).symm.trans
      (congrArg (quantumIntertwiner ħ) (Category.id_comp _))⟩

open Modular in
/-- Value: on the sphere with three punctures a flip acts by the reflection of the flipped
coordinate. -/
theorem sphere_operator_flip {T' : ModelTriangulation sanov Modular.Cusp (Fin 3)} (k : Fin 3)
    (hf : thricePuncturedSphere.IsFlip T' k) (h : Schrodinger.L2 (Fin 3)) :
    (ptolemyOperator ħ (flipPath k hf) h : (Fin 3 → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (Function.update a k (-a k)) := by
  have h0 : thricePuncturedSphere.signedAdjacency = 0 := by
    ext a b
    rw [IsNondegenerate.signedAdjacency_apply
      (isNondegenerate_iff.2 fun i => by simp [cornerCount_thricePuncturedSphere]),
      adjacency_thricePuncturedSphere]
    rfl
  rw [(operator_laws (T'' := T') ħ).2.1 k hf]
  exact Cluster.QuantumIntertwinerSanity.coeFn_mutationIntertwiner_isolated _ ħ k
    (fun q => congrFun (congrFun h0 k) q) h

open Modular in
/-- Value: the torus with one puncture has one step to itself, the relabelling by the identity; in
particular no flip keeps the triangulation. -/
theorem puncturedTorus_subsingleton_step :
    Subsingleton (PtolemyStep puncturedTorus puncturedTorus) := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ σ : Equiv.Perm (Fin 3), puncturedTorus = puncturedTorus.reindex σ.symm → σ = 1 := by
    intro σ hσ
    refine Equiv.ext fun i => ?_
    obtain ⟨s, hs⟩ := puncturedTorus.exists_label_eq i
    have h1 : (puncturedTorus.label s).map σ.symm.symm = some i := by
      rw [← hs]
      exact (congrArg (fun T => IdealTriangulation.label T s) hσ).symm
    rw [hs] at h1
    exact Option.some_injective _ h1
  obtain ⟨k, hk⟩ | ⟨σ, hσ⟩ := a
  · exact absurd rfl hk.1
  obtain ⟨k, hk⟩ | ⟨τ, hτ⟩ := b
  · exact absurd rfl hk.1
  exact congrArg Sum.inr (Subtype.ext ((h σ hσ).trans (h τ hτ).symm))

open Modular in
/-- Value: on the torus with one puncture a relabelling by `σ` gives the edge from `∞` to `0` the
label `σ 0`. -/
theorem puncturedTorus_relabel_label {T' : ModelTriangulation torusGroup Modular.Cusp (Fin 3)}
    (e : PtolemyStep puncturedTorus T') : ∀ σ, e = Sum.inr σ →
      T'.label s(infty, ofRat 0) = some (σ.1 0) :=
  fun σ h => (step_spec e).2 σ h _ 0 torusLabel_infty_zero

open Modular in
/-- Value: on the torus with one puncture a relabelling carries a flip at `k` to the flip at
`σ k`. -/
theorem puncturedTorus_rel_relabel_flip
    {T T' : ModelTriangulation torusGroup Modular.Cusp (Fin 3)} (σ : Equiv.Perm (Fin 3))
    (k : Fin 3) (h : T.IsFlip T' k) :
    ∃ h' : (T.reindex σ.symm).IsFlip (T'.reindex σ.symm) (σ k),
      PtolemyRel (flipPath k h ≫ relabelPath σ rfl) (relabelPath σ rfl ≫ flipPath (σ k) h') :=
  rel_relabel_flip σ k h

open Modular in
/-- Value: on the torus with one puncture two relabellings compose as permutations do. -/
theorem puncturedTorus_rel_relabel_comp (σ τ : Equiv.Perm (Fin 3)) :
    ∃ h'' : (puncturedTorus.reindex σ.symm).reindex τ.symm =
        puncturedTorus.reindex (τ * σ).symm,
      PtolemyRel (relabelPath σ rfl ≫ relabelPath τ rfl) (relabelPath (τ * σ) h'') :=
  rel_relabel_comp σ τ

open Modular in
/-- Value: on the torus with one puncture the cyclic relabelling rotates the variables. -/
theorem puncturedTorus_operator_rotate (ħ : ℝ) (h : Schrodinger.L2 (Fin 3)) :
    (ptolemyOperator ħ (relabelPath (T := puncturedTorus) (finRotate 3) rfl) h :
      (Fin 3 → ℝ) → ℂ) =ᵐ[volume] fun a => h (a ∘ (finRotate 3).symm) :=
  operator_relabelPath ħ _ rfl h

open Modular in
/-- Value: on the torus with one puncture two transpositions act as their product. -/
theorem puncturedTorus_operator_swaps (ħ : ℝ) (h : Schrodinger.L2 (Fin 3)) :
    (ptolemyOperator ħ
      (relabelPath (T := puncturedTorus) (Equiv.swap 0 1) rfl ≫
        relabelPath (T := puncturedTorus.reindex (Equiv.swap (0 : Fin 3) 1).symm)
          (Equiv.swap 1 2) rfl) h : (Fin 3 → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (a ∘ (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)).symm) :=
  operator_relabelPath_comp ħ _ _ rfl rfl h

open Modular in
/-- Value: on the torus with one puncture the monomial part of the flip of the edge `1` is that of
the feed of the flipped triangulation, `a₁ ↦ 2 a₂ - a₁`, and not `2 a₀ - a₁`, that of the new
one. At `ħ = 0` the dilogarithms are `1`, so this part is the whole operator. -/
theorem puncturedTorus_operator_flip
    {T' : ModelTriangulation torusGroup Modular.Cusp (Fin 3)} (hf : puncturedTorus.IsFlip T' 1)
    (h : Schrodinger.L2 (Fin 3)) :
    (ptolemyOperator 0 (flipPath 1 hf) h : (Fin 3 → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (Function.update a 1 (2 * a 2 - a 1)) := by
  have hn : puncturedTorus.IsNondegenerate :=
    isNondegenerate_iff.2 fun i => by simp [cornerCount_puncturedTorus]
  have hε : ∀ q, puncturedTorus.surfaceFeed.ε 1 q =
      if q = 0 then 2 else if q = 2 then -2 else 0 := fun q => by
    show puncturedTorus.signedAdjacency 1 q = _
    rw [IsNondegenerate.signedAdjacency_apply hn, adjacency_puncturedTorus]
    revert q
    decide
  rw [(operator_laws (T'' := T') 0).2.1 1 hf,
    Cluster.QuantumIntertwinerSanity.mutationIntertwiner_of_nonpos _ 0 le_rfl]
  refine (Cluster.QuantumIntertwinerSanity.coeFn_mutationPullback _ _ _ h).trans
    (Filter.Eventually.of_forall fun a => ?_)
  beta_reduce
  rw [Cluster.QuantumIntertwinerSanity.logMutationPrime_apply]
  simp [hε, Fin.sum_univ_three]

open Modular in
/-- Value: in the Ptolemy groupoid of the torus with one puncture every morphism is invertible. -/
theorem puncturedTorus_ptolemyGroupoid_isIso
    {X Y : PtolemyGroupoid torusGroup (modelProj torusGroup Modular.Cusp (Fin 3))
      (modelCusp torusGroup Modular.Cusp (Fin 3)) (Fin 3)} (f : X ⟶ Y) : IsIso f :=
  ptolemyGroupoid_isIso f

end FareySet.PtolemyGroupoidTests

end
