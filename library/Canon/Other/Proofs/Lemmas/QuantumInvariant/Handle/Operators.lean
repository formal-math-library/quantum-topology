import Canon.Other.Proofs.Lemmas.QuantumInvariant.ForgetPuncture
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.TorusPair
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedBoundary
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSlopes
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandleWord
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.TwistPowers
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Operators of a punctured torus in the standard surface

The two standard curves of a punctured torus embedded in the standard surface give on each
eigenspace of the loop round the puncture a pair with the relations of the punctured torus. When
the torus is the first handle, the word of twists in the handles acts on the operators of the two
curves by turns of that pair, so an operator that comes from the punctured surface is moved by all
its powers once the turns move every such pair.

## Main definitions

* `Canon.Skein.Torus.eigenspaceAction`: the three curves on an eigenspace of the peripheral loop.

## Main results

* `Canon.Skein.Torus.isTorusPair_eigenspaceAction`: they are a pair of the punctured torus;
* `Canon.QuantumRep.exists_moves_of_handleWord`: the powers of the word move an operator.
-/

noncomputable section

open scoped Manifold ContDiff
open Function Set

namespace Canon

namespace TwistMonodromy

variable {B C : Type*} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] {A : ℂˣ}

/-- Homomorphisms of algebras keep the deformed bracket. -/
theorem map_torusBracket (f : B →ₐ[ℂ] C) (a b : B) :
    f (torusBracket A a b) = torusBracket A (f a) (f b) := by
  simp [torusBracket]

/-- Homomorphisms of algebras keep the loop round the puncture. -/
theorem map_torusBoundary (f : B →ₐ[ℂ] C) (a b : B) :
    f (torusBoundary A a b) = torusBoundary A (f a) (f b) := by
  simp [torusBoundary, map_torusBracket]

/-- The images of a pair with the commutator relations form a pair of the punctured torus where the
loop round the puncture is scalar. -/
theorem isTorusPair_map (f : B →ₐ[ℂ] C) {a b : B} {μ : ℂ}
    (h₁ : torusBracket A b (torusBracket A a b) = a)
    (h₂ : torusBracket A (torusBracket A a b) a = b)
    (he : f (torusBoundary A a b) = μ • 1) : IsTorusPair A μ (f a) (f b) where
  bracket_second := by rw [← map_torusBracket, ← map_torusBracket, h₁]
  bracket_first := by rw [← map_torusBracket, ← map_torusBracket, h₂]
  boundary_eq := by rw [← map_torusBoundary, he]

/-- Homomorphisms of algebras commute with the turn along the first curve. -/
theorem semiconj_turnFirst (f : B →ₐ[ℂ] C) :
    Semiconj (Prod.map f f) (turnFirst A) (turnFirst A) := fun p => by
  simp [turnFirst, map_torusBracket]

/-- Homomorphisms of algebras commute with the turn along the second curve. -/
theorem semiconj_turnSecond (f : B →ₐ[ℂ] C) :
    Semiconj (Prod.map f f) (turnSecond A) (turnSecond A) := fun p => by
  simp [turnSecond, map_torusBracket]

end TwistMonodromy

open TwistMonodromy

namespace Skein.Torus

variable {A : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The subalgebra of the three curves on an eigenspace of the loop round the puncture, which
commutes with it. -/
def eigenspaceAction (Φ : SkeinAlgebra puncturedOrientation ℂ A →ₐ[ℂ] Module.End ℂ V) (μ : ℂ) :
    threeCurveSubalgebra (R := ℂ) A →ₐ[ℂ]
      Module.End ℂ (Module.End.eigenspace (Φ (puncturedClass A boundaryLoop)) μ) where
  toFun x := (Φ x).restrict
    (Module.End.mapsTo_genEigenspace_of_comm ((boundaryLoop_commute_of_mem A x.2).map Φ) μ 1)
  map_one' := by ext w; simp
  map_mul' x y := by ext w; simp; rfl
  map_zero' := by ext w; simp
  map_add' x y := by ext w; simp; rfl
  commutes' c := by ext w; simp [Module.algebraMap_end_apply]

/-- The action on the eigenspace is that on the space. -/
@[simp]
theorem coe_eigenspaceAction (Φ : SkeinAlgebra puncturedOrientation ℂ A →ₐ[ℂ] Module.End ℂ V)
    (μ : ℂ) (x : threeCurveSubalgebra (R := ℂ) A)
    (w : Module.End.eigenspace (Φ (puncturedClass A boundaryLoop)) μ) :
    (eigenspaceAction Φ μ x w : V) = Φ x w :=
  rfl

variable (A) in
/-- The first two curves in the subalgebra of the three. -/
def curvePair : threeCurveSubalgebra (R := ℂ) A × threeCurveSubalgebra (R := ℂ) A :=
  (⟨_, (puncturedClass_mem_threeCurveSubalgebra A).1⟩,
    ⟨_, (puncturedClass_mem_threeCurveSubalgebra A).2.1⟩)

/-- The bracket of the first two curves is the third. -/
theorem torusBracket_puncturedClass (hA : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0) :
    torusBracket A (puncturedClass A x₁) (puncturedClass A x₂) = puncturedClass A x₃ := by
  rw [torusBracket, (commutator_relations (R := ℂ) A).1, inv_smul_smul₀ hA]

/-- The loop round the puncture in terms of the first two curves. -/
theorem torusBoundary_puncturedClass (hA : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0) :
    torusBoundary A (puncturedClass A x₁) (puncturedClass A x₂) =
      puncturedClass A boundaryLoop := by
  have h := longRelation (R := ℂ) A
  rw [torusBoundary, torusBracket_puncturedClass hA]
  linear_combination (norm := module) -h

/-- On an eigenspace of the loop round the puncture the first two curves have the relations of
the punctured torus. -/
theorem isTorusPair_eigenspaceAction (hA : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0)
    (Φ : SkeinAlgebra puncturedOrientation ℂ A →ₐ[ℂ] Module.End ℂ V) (μ : ℂ) :
    IsTorusPair A μ (eigenspaceAction Φ μ (curvePair A).1)
      (eigenspaceAction Φ μ (curvePair A).2) := by
  have h₁ : (threeCurveSubalgebra (R := ℂ) A).val (curvePair A).1 = puncturedClass A x₁ := rfl
  have h₂ : (threeCurveSubalgebra (R := ℂ) A).val (curvePair A).2 = puncturedClass A x₂ := rfl
  have hval : ∀ x y, (threeCurveSubalgebra (R := ℂ) A).val x =
      (threeCurveSubalgebra (R := ℂ) A).val y → x = y := fun _ _ h => Subtype.ext h
  have hd : (threeCurveSubalgebra (R := ℂ) A).val
      (torusBoundary A (curvePair A).1 (curvePair A).2) =
      puncturedClass A boundaryLoop := by
    rw [map_torusBoundary, h₁, h₂, torusBoundary_puncturedClass hA]
  refine isTorusPair_map _ (hval _ _ ?_) (hval _ _ ?_) ?_
  · rw [map_torusBracket, map_torusBracket, h₁, h₂, torusBracket_puncturedClass hA, torusBracket,
      (commutator_relations (R := ℂ) A).2.1, inv_smul_smul₀ hA]
  · rw [map_torusBracket, map_torusBracket, h₁, h₂, torusBracket_puncturedClass hA, torusBracket,
      (commutator_relations (R := ℂ) A).2.2, inv_smul_smul₀ hA]
  · ext w
    rw [coe_eigenspaceAction, ← Subalgebra.coe_val, hd]
    exact Module.End.mem_eigenspace_iff.1 w.2

/-- If an endomorphism turns the operators of the first two curves by a word and its `N`-th power
fixes their actions, then the `N`-th power of the word fixes their actions on the eigenspace. -/
theorem iterate_eigenspaceAction_eq {B : Type*} [Ring B] [Algebra ℂ B]
    (E : SkeinAlgebra puncturedOrientation ℂ A →ₐ[ℂ] B) (ρ : B →ₐ[ℂ] Module.End ℂ V) (μ : ℂ)
    (F : B →ₐ[ℂ] B)
    {Wc : threeCurveSubalgebra (R := ℂ) A × threeCurveSubalgebra (R := ℂ) A →
      threeCurveSubalgebra (R := ℂ) A × threeCurveSubalgebra (R := ℂ) A}
    {W : B × B → B × B} {WU}
    (hE : Semiconj (Prod.map (E.comp (threeCurveSubalgebra (R := ℂ) A).val)
      (E.comp (threeCurveSubalgebra (R := ℂ) A).val)) Wc W)
    (hU : Semiconj (Prod.map (eigenspaceAction (ρ.comp E) μ) (eigenspaceAction (ρ.comp E) μ)) Wc WU)
    (hF : Function.Commute (Prod.map F F) W)
    (hFp : Prod.map F F (E (puncturedClass A x₁), E (puncturedClass A x₂)) =
      W (E (puncturedClass A x₁), E (puncturedClass A x₂)))
    {N : ℕ} (hfix : ∀ z, ρ (F^[N] (E z)) = ρ (E z)) :
    WU^[N] (eigenspaceAction (ρ.comp E) μ (curvePair A).1,
        eigenspaceAction (ρ.comp E) μ (curvePair A).2) =
      (eigenspaceAction (ρ.comp E) μ (curvePair A).1,
        eigenspaceAction (ρ.comp E) μ (curvePair A).2) := by
  have hι : Prod.map (E.comp (threeCurveSubalgebra (R := ℂ) A).val)
      (E.comp (threeCurveSubalgebra (R := ℂ) A).val) (curvePair A) =
      (E (puncturedClass A x₁), E (puncturedClass A x₂)) := Prod.ext rfl rfl
  have hNW := (hF.iterate_eq_of_map_eq N hFp).trans
    ((congrArg W^[N] hι.symm).trans ((hE.iterate_right N) (curvePair A)).symm)
  rw [Prod.map_iterate] at hNW
  have key : ∀ {c d : threeCurveSubalgebra (R := ℂ) A}, ρ (E c) = ρ (E d) →
      eigenspaceAction (ρ.comp E) μ c = eigenspaceAction (ρ.comp E) μ d := fun {c d} h =>
    LinearMap.ext fun u => Subtype.ext (LinearMap.congr_fun h (u : _))
  have hWc := (hU.iterate_right N) (curvePair A)
  refine Eq.trans hWc.symm (Prod.ext (key ?_) (key ?_))
  · exact (congrArg (fun q : B × B => ρ q.1) hNW).symm.trans (hfix _)
  · exact (congrArg (fun q : B × B => ρ q.2) hNW).symm.trans (hfix _)

/-- An endomorphism that turns the operators of the first two curves by a word of the two twists
and has an `N`-th power fixing their actions gives a power of that word that fixes their actions on
the eigenspace. -/
theorem iterate_turns_eigenspaceAction_eq {B : Type*} [Ring B] [Algebra ℂ B]
    (E : SkeinAlgebra puncturedOrientation ℂ A →ₐ[ℂ] B) (ρ : B →ₐ[ℂ] Module.End ℂ V) (μ : ℂ)
    (F : B →ₐ[ℂ] B) (n : ℕ) {N : ℕ} (hfix : ∀ z, ρ (F^[N] (E z)) = ρ (E z))
    (hFp : Prod.map F F (E (puncturedClass A x₁), E (puncturedClass A x₂)) =
        ((turnSecond A)^[n] ∘ (turnFirst A)^[n])
          (E (puncturedClass A x₁), E (puncturedClass A x₂)) ∨
      Prod.map F F (E (puncturedClass A x₁), E (puncturedClass A x₂)) =
        ((turnFirst A)^[n] ∘ (turnSecond A)^[n])
          (E (puncturedClass A x₁), E (puncturedClass A x₂))) :
    ((turnSecond A)^[n] ∘ (turnFirst A)^[n])^[N] (eigenspaceAction (ρ.comp E) μ (curvePair A).1,
        eigenspaceAction (ρ.comp E) μ (curvePair A).2) =
      (eigenspaceAction (ρ.comp E) μ (curvePair A).1,
        eigenspaceAction (ρ.comp E) μ (curvePair A).2) ∨
    ((turnFirst A)^[n] ∘ (turnSecond A)^[n])^[N] (eigenspaceAction (ρ.comp E) μ (curvePair A).1,
        eigenspaceAction (ρ.comp E) μ (curvePair A).2) =
      (eigenspaceAction (ρ.comp E) μ (curvePair A).1,
        eigenspaceAction (ρ.comp E) μ (curvePair A).2) := by
  refine hFp.imp (fun h => ?_) fun h => ?_
  · exact iterate_eigenspaceAction_eq E ρ μ F
      (((semiconj_turnSecond _).iterate_right n).comp_right
        ((semiconj_turnFirst _).iterate_right n))
      (((semiconj_turnSecond _).iterate_right n).comp_right
        ((semiconj_turnFirst _).iterate_right n))
      (((semiconj_turnSecond F).iterate_right n).comp_right
        ((semiconj_turnFirst F).iterate_right n)) h hfix
  · exact iterate_eigenspaceAction_eq E ρ μ F
      (((semiconj_turnFirst _).iterate_right n).comp_right
        ((semiconj_turnSecond _).iterate_right n))
      (((semiconj_turnFirst _).iterate_right n).comp_right
        ((semiconj_turnSecond _).iterate_right n))
      (((semiconj_turnFirst F).iterate_right n).comp_right
        ((semiconj_turnSecond F).iterate_right n)) h hfix

end Skein.Torus

namespace QuantumRep

open HandlebodyProfile RegularFunction StandardSurface Skein.Torus

variable {g : ℕ}

/-- The map of skein algebras induced by a diffeomorphism of the standard surface that is the
identity near the base point. -/
def diffeoMap (A : ℂˣ) (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
    (h : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) φ) :
    SkeinAlgebra (StandardCollar.orientation g) ℂ A →ₐ[ℂ]
      SkeinAlgebra (StandardCollar.orientation g) ℂ A :=
  SkeinAlgebra.inducedMap ℂ A φ.contMDiff φ.injective h

/-- A diffeomorphism that is an iterate of another induces the iterate. -/
theorem diffeoMap_eq_iterate {A : ℂˣ} {φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g} (h) :
    ∀ (n : ℕ) {ψ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g} (hψ) (_ : ⇑ψ = φ^[n])
      (x : SkeinAlgebra (StandardCollar.orientation g) ℂ A),
      diffeoMap A ψ hψ x = (diffeoMap A φ h)^[n] x := by
  intro n
  suffices H : ∃ (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (φ^[n])) (hi : Injective (φ^[n]))
      (ho : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g)
        (φ^[n])), ∀ x, SkeinAlgebra.inducedMap ℂ A hs hi ho x = (diffeoMap A φ h)^[n] x by
    intro ψ hψ e x
    obtain ⟨hs, hi, ho, H⟩ := H
    rw [← H x]
    simp only [diffeoMap, e]
  induction n with
  | zero => exact ⟨contMDiff_id, injective_id, isOrientationPreserving_id _,
      SkeinAlgebra.map_id_apply⟩
  | succ n ih =>
    obtain ⟨hs, hi, ho, H⟩ := ih
    rw [iterate_succ' (⇑φ) n]
    refine ⟨φ.contMDiff.comp hs, φ.injective.comp hi,
      h.comp ho (φ.contMDiff.mdifferentiable (by simp)) (hs.mdifferentiable (by simp)), fun x => ?_⟩
    rw [SkeinAlgebra.map_comp_apply φ.contMDiff φ.injective h hs hi ho, H, iterate_succ_apply']
    rfl

variable {A : ℂˣ} {e : punctured → Surface g}

/-- The word of twists in the handles moves a pair of skeins by turns, if the twists in the first
handle do so and those in the others fix it. -/
theorem map_handleWord_eq_iterate (hg : 0 < g) (k : ℕ → ℤ) {n : ℕ} (hk : 2 * k 0 = n)
    {p : SkeinAlgebra (StandardCollar.orientation g) ℂ A ×
      SkeinAlgebra (StandardCollar.orientation g) ℂ A}
    (hfix : ∀ j (hj : j < g), j ≠ 0 → ∀ n h,
      Prod.map (diffeoMap A (handleTwists g hj n) h) (diffeoMap A (handleTwists g hj n) h) p = p)
    {W₁ W₂ : SkeinAlgebra (StandardCollar.orientation g) ℂ A ×
      SkeinAlgebra (StandardCollar.orientation g) ℂ A →
      SkeinAlgebra (StandardCollar.orientation g) ℂ A ×
      SkeinAlgebra (StandardCollar.orientation g) ℂ A}
    (hW₁ : ∀ f : SkeinAlgebra (StandardCollar.orientation g) ℂ A →ₐ[ℂ]
      SkeinAlgebra (StandardCollar.orientation g) ℂ A, Function.Commute (Prod.map f f) W₁)
    (hW₂ : ∀ f : SkeinAlgebra (StandardCollar.orientation g) ℂ A →ₐ[ℂ]
      SkeinAlgebra (StandardCollar.orientation g) ℂ A, Function.Commute (Prod.map f f) W₂)
    (h₁ : ∀ h, Prod.map (diffeoMap A (twist g Nat.zero_lt_one hg 1) h)
      (diffeoMap A (twist g Nat.zero_lt_one hg 1) h) p = W₁ p)
    (h₂ : ∀ h, Prod.map (diffeoMap A (arcTwist g false hg (-1)) h)
      (diffeoMap A (arcTwist g false hg (-1)) h) p = W₂ p) :
    ∀ l, 0 < l → l ≤ g →
      Prod.map (diffeoMap A (handleWord g k l) (isOrientationPreserving_handleWord _ k l))
        (diffeoMap A (handleWord g k l) (isOrientationPreserving_handleWord _ k l)) p =
      W₂^[n] (W₁^[n] p) := by
  intro l hl hlg
  induction l, hl using Nat.le_induction with
  | base =>
    have hT := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g)
      (twist g Nat.zero_lt_one hg 1) (twist_eventuallyEq_id _ _ _)
    have hU := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g)
      (arcTwist g false hg (-1)) (arcTwist_eventuallyEq_id _ _)
    have ha := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g)
      (arcTwist g false hg (-(n : ℤ))) (arcTwist_eventuallyEq_id _ _)
    have hb := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g)
      (twist g Nat.zero_lt_one hg (n : ℤ)) (twist_eventuallyEq_id _ _ _)
    have hword : ⇑(handleWord g k (0 + 1)) =
        ⇑(twist g Nat.zero_lt_one hg (n : ℤ)) ∘ ⇑(arcTwist g false hg (-(n : ℤ))) := by
      rw [handleWord, dif_pos hg, hk]
      rfl
    have hfun : ∀ x, diffeoMap A (handleWord g k (0 + 1))
        (isOrientationPreserving_handleWord _ k (0 + 1)) x =
        (diffeoMap A _ hT)^[n] ((diffeoMap A _ hU)^[n] x) := fun x => by
      rw [← diffeoMap_eq_iterate hU n ha (arcTwist_neg_natCast hg n),
        ← diffeoMap_eq_iterate hT n hb (twist_natCast _ hg n)]
      simp only [diffeoMap]
      rw [← SkeinAlgebra.map_comp_apply]
      simp only [hword]
    rw [show Prod.map _ _ p = (Prod.map (diffeoMap A _ hT) (diffeoMap A _ hT))^[n]
        ((Prod.map (diffeoMap A _ hU) (diffeoMap A _ hU))^[n] p) by
          simp only [Prod.map_iterate]; exact Prod.ext (hfun _) (hfun _),
      (hW₂ _).iterate_eq_of_map_eq n (h₂ hU), ((hW₂ _).iterate_iterate n n).eq,
      (hW₁ _).iterate_eq_of_map_eq n (h₁ hT)]
  | succ l hl ih =>
    have hl' : l < g := hlg
    have hH := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g)
      (handleTwists g hl' (2 * k l)) (handleTwists_eventuallyEq_id _ _)
    have hword : ⇑(handleWord g k (l + 1)) =
        ⇑(handleTwists g hl' (2 * k l)) ∘ ⇑(handleWord g k l) := by
      rw [handleWord, dif_pos hl']
      rfl
    have hstep : ∀ x, diffeoMap A (handleWord g k (l + 1))
        (isOrientationPreserving_handleWord _ k (l + 1)) x = diffeoMap A _ hH
          (diffeoMap A (handleWord g k l) (isOrientationPreserving_handleWord _ k l) x) :=
      fun x => by
      simp only [diffeoMap]
      rw [← SkeinAlgebra.map_comp_apply]
      simp only [hword]
    rw [show Prod.map _ _ p = Prod.map (diffeoMap A _ hH) (diffeoMap A _ hH) (Prod.map
        (diffeoMap A (handleWord g k l) (isOrientationPreserving_handleWord _ k l))
        (diffeoMap A (handleWord g k l) (isOrientationPreserving_handleWord _ k l)) p) from
        Prod.ext (hstep _) (hstep _),
      ih hl'.le, ((hW₂ _).iterate_right n).eq, ((hW₁ _).iterate_right n).eq,
      hfix l hl' (by omega)]

/-- A diffeomorphism fixing an embedded surface fixes the skeins in it. -/
theorem diffeoMap_inducedMap {φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g} (h)
    (he : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving puncturedOrientation (StandardCollar.orientation g) e)
    (hφ : ∀ z, φ (e z) = e z) (x : SkeinAlgebra puncturedOrientation ℂ A) :
    diffeoMap A φ h (SkeinAlgebra.inducedMap ℂ A he hei heo x) =
      SkeinAlgebra.inducedMap ℂ A he hei heo x := by
  rw [diffeoMap, ← SkeinAlgebra.map_map]
  simp only [show ⇑φ ∘ e = e from funext hφ]

/-- The powers of the class of a diffeomorphism carry the operator of a skein to that of its
image. -/
theorem quantumRepresentation_pow_mk
    (f : markedDiffeomorphismGroup (StandardCollar.orientation g) (∅ : Set (Surface g)))
    {φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g} (hf : ⇑(f : Surface g ≃ₜ Surface g) = φ) (h) (m : ℕ)
    (x : SkeinAlgebra (StandardCollar.orientation g) ℂ A) :
    (quantumRepresentation (StandardCollar.orientation g) ℂ A (MappingClassGroup.mk _ ∅ f) ^ m)
      (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ ((diffeoMap A φ h)^[m] x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, quantumRepresentation_mk_apply, iterate_succ_apply']
    simp only [diffeoMap, hf]

/-- Skeins of the standard surface with one operator act alike on the states of its handlebody. -/
theorem bhmvRepresentation_eq_of_mk_eq {x y : SkeinAlgebra (StandardCollar.orientation g) ℂ A}
    (h : Ideal.Quotient.mk (nullSkeinIdeal (StandardCollar.orientation g) ℂ A) x =
      Ideal.Quotient.mk _ y) :
    bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) x =
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) y := by
  have h0 := (mem_nullSkeinIdeal _ ℂ A).1 (Ideal.Quotient.eq.1 h) (StandardCollar.surface g) [g]
    _ (StandardCollar.isBoundaryCollar g) id contMDiff_id injective_id
    (isOrientationPreserving_id _)
  erw [SkeinAlgebra.map_id_apply, map_sub] at h0
  exact sub_eq_zero.1 h0

/-- The operators of an embedded surface that misses the marked points come from the punctured
surface. -/
theorem mem_range_fillOperator
    (he : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving puncturedOrientation (StandardCollar.orientation g) e)
    {P : Finset (Surface g)} (hP : ∀ z, e z ∉ P)
    (x : SkeinAlgebra puncturedOrientation ℂ A) :
    Ideal.Quotient.mk _ (SkeinAlgebra.inducedMap ℂ A he hei heo x) ∈
      range (fillOperator (StandardCollar.orientation g) ℂ A (P := P)) := by
  let e' : punctured → puncturedOpens P := fun z => ⟨e z, hP z⟩
  have he' : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ e' :=
    (ContMDiff.subtypeVal_comp_iff (puncturedOpens P) _).1 he
  have hei' : Injective e' := fun a b h => hei (congrArg Subtype.val h)
  have heo' : IsOrientationPreserving puncturedOrientation
      ((StandardCollar.orientation g).restrict (puncturedOpens P)) e' := fun z => by
    have hv : PreservesOrientationAt ((StandardCollar.orientation g).restrict (puncturedOpens P))
        (StandardCollar.orientation g) (Subtype.val : puncturedOpens P → Surface g) (e' z) :=
      (StandardCollar.orientation g).isOrientationPreserving_restrict (puncturedOpens P) (e' z)
    exact hv.of_comp_left (show PreservesOrientationAt puncturedOrientation
        (StandardCollar.orientation g) ((Subtype.val : puncturedOpens P → Surface g) ∘ e') z
          from heo z)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (he'.mdifferentiableAt (by simp))
  exact ⟨Ideal.Quotient.mk _ (SkeinAlgebra.inducedMap ℂ A he' hei' heo' x),
    congrArg (Ideal.Quotient.mk _) (SkeinAlgebra.map_map (contMDiff_subtype_val (n := ∞))
      Subtype.val_injective ((StandardCollar.orientation g).isOrientationPreserving_restrict _)
      he' hei' heo' x).symm⟩

/-- A power of the word of twists in the handles moves the operator of one of the two curves of a
torus round the first handle, once the turns move every pair of the torus at the colours of a
common eigenvector. -/
theorem exists_moves_of_handleWord (hg : 0 < g) (hA : (A : ℂ) ^ 2 - (↑A⁻¹ : ℂ) ^ 2 ≠ 0)
    (he : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving puncturedOrientation (StandardCollar.orientation g) e)
    (hrange : ∀ z, incl (e z) 1 < 2)
    (hother : ∀ j (hj : j < g), j ≠ 0 → ∀ n, ∀ z, handleTwists g hj n (e z) = e z)
    (k : ℕ → ℤ) {n : ℕ} (hk : 2 * k 0 = n)
    {p : SkeinAlgebra (StandardCollar.orientation g) ℂ A ×
      SkeinAlgebra (StandardCollar.orientation g) ℂ A}
    (hp : p = (SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A x₁),
      SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A x₂)))
    (htwist :
      (∀ h h', Prod.map (diffeoMap A (twist g Nat.zero_lt_one hg 1) h)
          (diffeoMap A (twist g Nat.zero_lt_one hg 1) h) p = turnFirst A p ∧
        Prod.map (diffeoMap A (arcTwist g false hg (-1)) h')
          (diffeoMap A (arcTwist g false hg (-1)) h') p = turnSecond A p) ∨
      ∀ h h', Prod.map (diffeoMap A (twist g Nat.zero_lt_one hg 1) h)
          (diffeoMap A (twist g Nat.zero_lt_one hg 1) h) p = turnSecond A p ∧
        Prod.map (diffeoMap A (arcTwist g false hg (-1)) h')
          (diffeoMap A (arcTwist g false hg (-1)) h') p = turnFirst A p)
    {μ lam : ℂ} {v : bhmvStateSpace ℂ A [g]} (hv : v ≠ 0)
    (hμ : bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
      (SkeinAlgebra.inducedMap ℂ A he hei heo (puncturedClass A boundaryLoop)) v = μ • v)
    (hlam : bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) p.1 v = lam • v ∨
      bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) p.2 v = lam • v)
    (hmove : ∀ (U : Submodule ℂ (bhmvStateSpace ℂ A [g])) (a b : Module.End ℂ U) (w : U),
      (∀ u, (a u : bhmvStateSpace ℂ A [g]) =
        bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) p.1 u) →
      (∀ u, (b u : bhmvStateSpace ℂ A [g]) =
        bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g) p.2 u) →
      IsTorusPair A μ a b → w ≠ 0 → (a w = lam • w ∨ b w = lam • w) → ∀ N, 0 < N →
        ((turnFirst A)^[n] ∘ (turnSecond A)^[n])^[N] (a, b) ≠ (a, b) ∧
          ((turnSecond A)^[n] ∘ (turnFirst A)^[n])^[N] (a, b) ≠ (a, b))
    (P : Finset (Surface g)) (hP : ∀ q ∈ P, 2 ≤ incl q 1)
    (f : markedDiffeomorphismGroup (StandardCollar.orientation g) (∅ : Set (Surface g)))
    (hf : ⇑(f : Surface g ≃ₜ Surface g) = handleWord g k g) (N : ℕ) (hN : 0 < N) :
    ∃ x ∈ range (fillOperator (StandardCollar.orientation g) ℂ A (P := P)),
      (quantumRepresentation (StandardCollar.orientation g) ℂ A
        (MappingClassGroup.mk _ ∅ f) ^ N) x ≠ x := by
  let E := SkeinAlgebra.inducedMap ℂ A he hei heo
  let F := diffeoMap A (handleWord g k g) (isOrientationPreserving_handleWord _ k g)
  let ρ := bhmvRepresentation ℂ A (StandardCollar.isBoundaryCollar g)
  by_contra hall
  push Not at hall
  have hfixed : ∀ z, ρ (F^[N] (E z)) = ρ (E z) := fun z =>
    bhmvRepresentation_eq_of_mk_eq ((quantumRepresentation_pow_mk f hf _ N (E z)).symm.trans
      (hall _ (mem_range_fillOperator he hei heo
        (fun y hy => absurd (hP _ hy) (not_le.2 (hrange y))) z)))
  -- the pair on the eigenspace
  have hw : (⟨v, Module.End.mem_eigenspace_iff.2 hμ⟩ :
      Module.End.eigenspace ((ρ.comp E) (puncturedClass A boundaryLoop)) μ) ≠ 0 :=
    fun h => hv (congrArg Subtype.val h)
  subst hp
  have hpair := hmove _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (isTorusPair_eigenspaceAction hA (ρ.comp E) μ) hw
    (hlam.imp (fun h => Subtype.ext h) fun h => Subtype.ext h) N hN
  have hfix : ∀ j (hj : j < g), j ≠ 0 → ∀ m h,
      Prod.map (diffeoMap A (handleTwists g hj m) h) (diffeoMap A (handleTwists g hj m) h)
          (E (puncturedClass A x₁), E (puncturedClass A x₂)) =
        (E (puncturedClass A x₁), E (puncturedClass A x₂)) := fun j hj hj0 m h =>
    Prod.ext (diffeoMap_inducedMap h he hei heo (hother j hj hj0 m) _)
      (diffeoMap_inducedMap h he hei heo (hother j hj hj0 m) _)
  have hT := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g)
    (twist g Nat.zero_lt_one hg 1) (twist_eventuallyEq_id _ _ _)
  have hU := isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation g)
    (arcTwist g false hg (-1)) (arcTwist_eventuallyEq_id _ _)
  refine (iterate_turns_eigenspaceAction_eq E ρ μ F n hfixed ?_).elim hpair.2 hpair.1
  exact htwist.imp
    (fun ht => map_handleWord_eq_iterate hg k hk hfix semiconj_turnFirst semiconj_turnSecond
      (fun h => (ht h hU).1) (fun h => (ht hT h).2) g hg le_rfl)
    fun ht => map_handleWord_eq_iterate hg k hk hfix semiconj_turnSecond semiconj_turnFirst
      (fun h => (ht h hU).1) (fun h => (ht hT h).2) g hg le_rfl

end QuantumRep

end Canon

end
