import Canon.Topology.Covering.DeckAction
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMultiples

universe u v

open CategoryTheory

noncomputable section

namespace DeckAction.Sanity

/-- The quotient functor `Top → hU`. -/
local notation "hU" => CategoryTheory.Quotient.functor TopCat.homotopic

section General

variable {E : Type u} {Y : Type v} [TopologicalSpace E] [TopologicalSpace Y] {p : E → Y}
  [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {y₀ : Y}

/-- Characterisation (basepoint convention): the deck transformation of `[α]` sends `ỹ₀` to the
endpoint `α̃(1)` of the lift of `α` starting at `ỹ₀`. Catches the trivial identification and one
sending `ỹ₀` to the start of a lift ending at `ỹ₀` (`α⁻¹` in place of `α`).
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem loopDeckHom_apply_basepoint (cov : IsCoveringMap p) (e₀ : p ⁻¹' {y₀})
    (g : FundamentalGroup.Concat Y y₀) :
    ((cov.loopDeckHom e₀ g : deckTransformations p) : E ≃ₜ E) e₀ = cov.monodromy g.unop e₀ :=
  (cov.existsUnique_continuousMap_lifts ⟨p, cov.continuous⟩ e₀.1 (cov.monodromy g.unop e₀).1
    (Eq.trans (cov.monodromy g.unop e₀).2 e₀.2.symm)).exists.choose_spec.1

/-- Characterisation (half of `π₁(Y, y₀) ≅ Deck(Ỹ)`): the identification is injective. Catches a
trivial or non-faithful identification.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem loopDeckHom_injective (cov : IsCoveringMap p) (e₀ : p ⁻¹' {y₀}) :
    Function.Injective (cov.loopDeckHom e₀) := by
  intro g h hgh
  have hm : (cov.monodromy g.unop e₀ : E) = cov.monodromy h.unop e₀ := by
    rw [← loopDeckHom_apply_basepoint cov e₀ g, ← loopDeckHom_apply_basepoint cov e₀ h, hgh]
  have key : ∀ y y' : E, y = y' → ∀ (a : Path.Homotopic.Quotient (e₀ : E) y)
      (b : Path.Homotopic.Quotient (e₀ : E) y'),
      a.map ⟨p, cov.continuous⟩ ≍ b.map ⟨p, cov.continuous⟩ := by
    rintro y _ rfl a b
    exact heq_of_eq (congrArg (fun c => Path.Homotopic.Quotient.map c ⟨p, cov.continuous⟩)
      (Subsingleton.elim a b))
  apply MulOpposite.unop_injective
  exact eq_of_heq ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans
    ((heq_of_eq (cov.map_liftPathQuotient g.unop e₀)).symm.trans
      ((key _ _ hm _ _).trans ((heq_of_eq (cov.map_liftPathQuotient h.unop e₀)).trans
        (Path.Homotopic.Quotient.cast_heq _ _)))))

/-- Agreement: `π₁(Y, y₀)` acts on `[X, Ỹ]` by post-composition with the deck transformation
`loopDeckHom cov ỹ₀ [α]`. Proved by unfolding; it ties the action to the identification, whose
content the other propositions test. Catches an action not routed through `loopDeckHom`.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem loopPostcompAction_smul (cov : IsCoveringMap p) (e₀ : p ⁻¹' {y₀}) (X : Type u)
    [TopologicalSpace X] (g : FundamentalGroup.Concat Y y₀)
    (f : (hU).obj (TopCat.of X) ⟶ (hU).obj (TopCat.of E)) :
    letI := cov.loopPostcompAction e₀ X
    g • f = f ≫ (hU).map
      (TopCat.ofHom (((cov.loopDeckHom e₀ g : deckTransformations p) : E ≃ₜ E) : C(E, E))) :=
  rfl

end General

/-- Hatcher's `p : ℝ → S¹`, as the quotient map onto `ℝ / ℤ`. -/
abbrev circleCover : ℝ → AddCircle (1 : ℝ) := (↑)

/-- `ℝ → ℝ/ℤ` is a covering map. -/
theorem circleCover_isCoveringMap : IsCoveringMap circleCover :=
  AddCircle.isCoveringMap_coe 1

/-- The standard generator loop `t ↦ [t]` of `ℝ/ℤ` at `0`. -/
def circleLoop : Path (0 : AddCircle (1 : ℝ)) 0 where
  toFun t := circleCover t
  continuous_toFun := circleCover_isCoveringMap.continuous.comp continuous_subtype_val
  source' := by simp only [circleCover, Set.Icc.coe_zero, QuotientAddGroup.mk_zero]
  target' := by simp only [circleCover, Set.Icc.coe_one, AddCircle.coe_period]

/-- The basepoint `0 ∈ ℝ` over `0 ∈ ℝ/ℤ`. -/
def circleBase : circleCover ⁻¹' {0} :=
  ⟨0, by simp only [circleCover, Set.mem_preimage, QuotientAddGroup.mk_zero,
    Set.mem_singleton_iff]⟩

/-- The generator `[t ↦ t]` of `π₁(ℝ/ℤ, 0)`. -/
abbrev circleGen : FundamentalGroup.Concat (AddCircle (1 : ℝ)) 0 :=
  FundamentalGroup.Concat.mk circleLoop

/-- The deck transformation assigned to the generator. -/
abbrev circleDeck : ℝ ≃ₜ ℝ :=
  (circleCover_isCoveringMap.loopDeckHom circleBase circleGen : deckTransformations circleCover)

/-- The generator of `π₁(S¹)` acts on the universal cover `ℝ` by the translation
`t ↦ t + 1`, as in the field's left-action transcription `[α]•[f] = [τ_α ∘ f]`. Catches the
trivial identification (`t ↦ t`) and an identification that realises Davis–Kirk's own
right-action convention (p. 160), whose translation for the generator is `t ↦ t - 1`.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem circleDeck_apply (x : ℝ) : circleDeck x = x + 1 := by
  have hl : (⟨Subtype.val, continuous_subtype_val⟩ : C(unitInterval, ℝ)) =
      circleCover_isCoveringMap.liftPath circleLoop 0
        (circleLoop.source.trans circleBase.2.symm) :=
    (circleCover_isCoveringMap.eq_liftPath_iff' _).mpr ⟨rfl, rfl⟩
  have h0 : circleDeck 0 = 1 :=
    (loopDeckHom_apply_basepoint circleCover_isCoveringMap circleBase circleGen).trans
      (congrArg (fun Γ : C(unitInterval, ℝ) => Γ 1) hl).symm
  have he : circleCover 1 = circleCover 0 := by
    simp only [circleCover, AddCircle.coe_period, QuotientAddGroup.mk_zero]
  have hT : circleCover ∘ (fun y : ℝ => y + 1) = circleCover := funext fun y => by
    simp only [circleCover, Function.comp_apply, AddSubgroup.mem_zmultiples,
      QuotientAddGroup.mk_add_of_mem]
  have hDp : circleCover ∘ circleDeck = circleCover :=
    (circleCover_isCoveringMap.loopDeckHom circleBase circleGen).2
  have hu := (circleCover_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨circleCover, circleCover_isCoveringMap.continuous⟩ 0 1 he).unique
    (y₁ := (circleDeck : C(ℝ, ℝ))) (y₂ := ⟨fun y => y + 1, continuous_add_const 1⟩)
    ⟨h0, hDp⟩ ⟨zero_add 1, hT⟩
  exact DFunLike.congr_fun hu x

/-- On `[X, ℝ]`: the generator of `π₁(S¹)` sends the class of `f : C(X, ℝ)` to the class of
`f + 1`. Since `ℝ` is contractible, `[X, ℝ]` is a point and this does not separate actions on
`[X, ℝ]`; it fixes that the action is post-composition with `circleDeck`.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem circleGen_smul (X : Type) [TopologicalSpace X] (f : C(X, ℝ)) :
    letI := circleCover_isCoveringMap.loopPostcompAction circleBase X
    circleGen • (hU).map (TopCat.ofHom f) =
      (hU).map (TopCat.ofHom ⟨fun x => f x + 1, by fun_prop⟩) := by
  refine ((hU).map_comp (TopCat.ofHom f) (TopCat.ofHom (circleDeck : C(ℝ, ℝ)))).symm.trans
    (congrArg (hU).map ?_)
  ext x
  exact circleDeck_apply (f x)

/-- The unit sphere `S²` in `ℝ³`. -/
abbrev twoSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A point of `S²` is not its own antipode. -/
theorem twoSphere_ne_neg (x : twoSphere) : x ≠ -x := by
  intro h
  have h2 : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h1 := eq_neg_iff_add_eq_zero.mp ((congrArg Subtype.val h).trans (coe_neg_sphere x))
    rw [← two_smul ℝ, smul_eq_zero] at h1
    exact h1.resolve_left two_ne_zero
  have hx := x.2
  simp only [mem_sphere_iff_norm, sub_zero, h2, norm_zero] at hx
  exact zero_ne_one hx

/-- For a covering `q : S² → P` identifying exactly the antipodal pairs, the deck transformation
of a nontrivial `α ∈ π₁(P, y₀)` is the antipodal map: it sends each `x` to `x` or `-x`, the two
closed sets where it does are disjoint and cover the connected `S²`, and it is not `𝟙` because
`loopDeckHom` is injective. -/
theorem antipodalCover_deck_apply [SimplyConnectedSpace twoSphere] {P : Type}
    [TopologicalSpace P] {q : twoSphere → P} (cov : IsCoveringMap q)
    (hq : ∀ x y, q x = q y ↔ y = x ∨ y = -x) {y₀ : P} (e₀ : q ⁻¹' {y₀})
    (g : FundamentalGroup.Concat P y₀) (hg : g ≠ 1) (x : twoSphere) :
    letI := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) twoSphere
    ((cov.loopDeckHom e₀ g : deckTransformations q) : twoSphere ≃ₜ twoSphere) x = -x := by
  let _ := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) twoSphere
  set τ : twoSphere ≃ₜ twoSphere := (cov.loopDeckHom e₀ g).1
  have hτ : ∀ x, τ x = x ∨ τ x = -x := fun x =>
    (hq x (τ x)).1 (congrFun (cov.loopDeckHom e₀ g).2 x).symm
  have : ConnectedSpace twoSphere :=
    Subtype.connectedSpace (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hcl : IsClopen {x : twoSphere | τ x = x} := by
    refine ⟨isClosed_eq τ.continuous continuous_id, ?_⟩
    have hc : {x : twoSphere | τ x = x}ᶜ = {x : twoSphere | τ x = -x} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact ⟨fun h => (hτ x).resolve_left h, fun h h' => twoSphere_ne_neg x (h'.symm.trans h)⟩
    rw [← isClosed_compl_iff, hc]
    exact isClosed_eq τ.continuous continuous_neg
  rcases isClopen_iff.mp hcl with h | h
  · exact (hτ x).resolve_left fun h' => (Set.eq_empty_iff_forall_notMem.mp h x) h'
  · exfalso
    apply hg
    apply loopDeckHom_injective cov e₀
    rw [map_one]
    exact Subtype.ext (Homeomorph.ext fun x => (Set.eq_univ_iff_forall.mp h x))

/-- Non-instance, separating the π₁-level action: for any covering `q : S² → P` identifying
exactly the antipodal pairs (so `P = ℝP²` and `q` is its universal cover), a nontrivial
`α ∈ π₁(P, y₀) ≅ ℤ/2` sends the class of `𝟙 : S² → S²` to the class of the antipodal map.
Catches an action pulled back along the trivial homomorphism, a trivial identification
and a trivial deck action: under each, `α • [𝟙] = [𝟙]`, and `[𝟙] ≠ [-·]` in
`[S², S²] ≅ ℤ` (degrees `1` and `-1`), unlike the circle, whose `[X, ℝ]` is a point.
`SimplyConnectedSpace` of `S²`, absent from Mathlib, is an instance argument (the action needs it
to be formed); local path-connectedness of `S²` comes from Mathlib's charted space on the sphere.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem antipodalCover_smul_id [SimplyConnectedSpace twoSphere] {P : Type}
    [TopologicalSpace P] {q : twoSphere → P} (cov : IsCoveringMap q)
    (hq : ∀ x y, q x = q y ↔ y = x ∨ y = -x) {y₀ : P} (e₀ : q ⁻¹' {y₀})
    (g : FundamentalGroup.Concat P y₀) (hg : g ≠ 1) :
    letI := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) twoSphere
    letI := cov.loopPostcompAction e₀ twoSphere
    g • (hU).map (𝟙 (TopCat.of twoSphere)) = (hU).map (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩) := by
  let _ := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) twoSphere
  refine ((hU).map_comp (𝟙 (TopCat.of twoSphere))
    (TopCat.ofHom (((cov.loopDeckHom e₀ g : deckTransformations q) : twoSphere ≃ₜ twoSphere) :
      C(twoSphere, twoSphere)))).symm.trans (congrArg (hU).map ?_)
  ext x : 2
  exact congrArg Subtype.val (antipodalCover_deck_apply cov hq e₀ g hg x)

/-- Catches three faulty definitions: under
each, `α • [-·] = [-·]`, and `[-·] ≠ [𝟙]` in `[S², S²]`.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem antipodalCover_smul_neg [SimplyConnectedSpace twoSphere] {P : Type}
    [TopologicalSpace P] {q : twoSphere → P} (cov : IsCoveringMap q)
    (hq : ∀ x y, q x = q y ↔ y = x ∨ y = -x) {y₀ : P} (e₀ : q ⁻¹' {y₀})
    (g : FundamentalGroup.Concat P y₀) (hg : g ≠ 1) :
    letI := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) twoSphere
    letI := cov.loopPostcompAction e₀ twoSphere
    g • (hU).map (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩) = (hU).map (𝟙 (TopCat.of twoSphere)) := by
  let _ := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) twoSphere
  refine ((hU).map_comp (TopCat.ofHom ⟨Neg.neg, continuous_neg⟩)
    (TopCat.ofHom (((cov.loopDeckHom e₀ g : deckTransformations q) : twoSphere ≃ₜ twoSphere) :
      C(twoSphere, twoSphere)))).symm.trans (congrArg (hU).map ?_)
  ext x : 2
  exact congrArg Subtype.val ((antipodalCover_deck_apply cov hq e₀ g hg (-x)).trans (neg_neg x))

/-- The trivial two-sheeted covering `Bool → Unit`. -/
abbrev boolCover : Bool → Unit := fun _ => ()

/-- The deck transformation exchanging the two sheets. -/
def swapDeck : deckTransformations boolCover :=
  ⟨{ toFun := not, invFun := not, left_inv := Bool.not_not, right_inv := Bool.not_not
     continuous_toFun := continuous_of_discreteTopology
     continuous_invFun := continuous_of_discreteTopology }, rfl⟩

/-- The class in `[pt, Bool]` of the constant map at `b`. -/
abbrev constClass (b : Bool) : (hU).obj (TopCat.of Unit) ⟶ (hU).obj (TopCat.of Bool) :=
  (hU).map (TopCat.ofHom (ContinuousMap.const Unit b))

/-- The constant maps at `true` and `false` are not homotopic (`Bool` is discrete). -/
theorem constClass_ne : constClass true ≠ constClass false := by
  intro h
  have h2 := congrArg (Quot.lift (fun f : TopCat.of Unit ⟶ TopCat.of Bool => f.hom ()) ?_) h
  · exact Bool.noConfusion (h2 : true = false)
  · rintro _ _ ⟨a, b, f, m₁, m₂, g, ⟨H⟩⟩
    change g.hom (m₁.hom (f.hom ())) = g.hom (m₂.hom (f.hom ()))
    have hc : Continuous fun t : unitInterval => (g.hom (H (t, f.hom ())) : Bool) :=
      g.hom.continuous.comp (H.continuous.comp (Continuous.prodMk_left (f.hom ())))
    simpa only [ContinuousMap.Homotopy.apply_zero, ContinuousMap.Homotopy.apply_one] using
      PreconnectedSpace.constant (Y := Bool) inferInstance hc (x := 0) (y := 1)

/-- Agreement: a deck transformation acts on the class of a constant map by moving the point,
`τ • [const b] = [const τ(b)]`. Catches an action that ignores `τ`.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem swapDeck_smul_constClass :
    letI := deckTransformations.postcompAction boolCover Unit
    swapDeck • constClass true = constClass false :=
  ((hU).map_comp (TopCat.ofHom (ContinuousMap.const Unit true))
    (TopCat.ofHom ((swapDeck : Bool ≃ₜ Bool) : C(Bool, Bool)))).symm

/-- Non-instance: the sheet swap does not fix the class of the constant map at `true`, so the
deck group acts nontrivially on `[pt, Bool]`. Catches the trivial action.
Catalogue: ht-con-action-of-pi-1-y-y0-on-x-y-by-post-composition-with-deck-tra. -/
theorem swapDeck_smul_ne :
    letI := deckTransformations.postcompAction boolCover Unit
    swapDeck • constClass true ≠ constClass true :=
  fun h => constClass_ne (h.symm.trans swapDeck_smul_constClass)

end DeckAction.Sanity
