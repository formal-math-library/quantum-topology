/-
The sides of a set on which deck transformations end, and twists of crossing lines.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Axes
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Ends of deck transformations and twists

Two deck transformations end on one side of a set if all points moved by high powers of one are
joined off the set to those moved by the same powers of the other.  This does not depend on points
and is carried along by homeomorphisms which intertwine the transformations, so lines over
homotopic curves cannot be told apart by it.  The position of an end among the translates of a
set by a transformation `γ` is the last translate that it is not behind, and the twist of an
element against the set is the difference of the positions of its two ends.

## Main definitions

* `NormalSurfaces.Conjugacy.SameEnds`, `NormalSurfaces.Conjugacy.Crosses`.
* `NormalSurfaces.Conjugacy.endPos`, `NormalSurfaces.Conjugacy.lineTwist`.

## Main results

* `NormalSurfaces.Conjugacy.sameEnds_map`: invariance.
* `NormalSurfaces.Conjugacy.IsSide.exists_eventually`: an element ends on one side of a line.
* `NormalSurfaces.Conjugacy.IsSide.sameEnds_iff`: comparison by sides.
-/

noncomputable section

open Set Function Filter Topology Canon
open scoped Manifold ContDiff Pointwise

namespace NormalSurfaces.Conjugacy

variable {F : Type} {E : Type} [TopologicalSpace E] {p : E → F}

/-! ### Translates of lines -/

namespace Line

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Deck transformations move lines. -/
instance : SMul (deckTransformations p) (Line p) where
  smul h L :=
    { curve := L.curve
      lift := ⟨fun t => h • L.lift t, h.1.continuous.comp L.lift.continuous⟩
      elt := h * L.elt * h⁻¹
      proj := fun t => (h.2 _).trans (L.proj t)
      add_one := fun t => by
        show h • L.lift (t + 1) = (h * L.elt * h⁻¹) • h • L.lift t
        rw [L.add_one, smul_smul, smul_smul, inv_mul_cancel_right] }

theorem smul_curve (h : deckTransformations p) (L : Line p) : (h • L).curve = L.curve :=
  rfl

theorem smul_elt (h : deckTransformations p) (L : Line p) : (h • L).elt = h * L.elt * h⁻¹ :=
  rfl

theorem smul_range (h : deckTransformations p) (L : Line p) : (h • L).range = h • L.range :=
  (Set.range_comp (fun u => h • u) L.lift)

/-- A whole number of periods is a power of the transformation. -/
theorem lift_add_int (L : Line p) (t : ℝ) (n : ℤ) : L.lift (t + n) = L.elt ^ n • L.lift t :=
  deckTransformations_apply_add_int L.elt L.add_one t n

/-- The powers of the transformation keep the line. -/
theorem zpow_smul_range (L : Line p) (n : ℤ) : L.elt ^ n • L.range = L.range := by
  refine Set.Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t + n, L.lift_add_int t n⟩
  · obtain ⟨t, rfl⟩ := hu
    exact ⟨_, ⟨t - n, rfl⟩, by
      show L.elt ^ n • L.lift (t - n) = L.lift t
      rw [← L.lift_add_int, sub_add_cancel]⟩

end Line

/-! ### Ends -/

/-- The transformations end on one side of the set. -/
def SameEnds (S : Set E) (g k : deckTransformations p) : Prop :=
  ∀ u v : E, ∀ᶠ n : ℕ in atTop, JoinedIn Sᶜ (g ^ n • u) (k ^ n • v)

/-- The two ends of the transformation are on different sides of the set. -/
def Crosses (S : Set E) (g : deckTransformations p) : Prop :=
  SameEnds S g g ∧ SameEnds S g⁻¹ g⁻¹ ∧ ¬ SameEnds S g g⁻¹

/-- The position of the end of `g` among the translates of `S`: the last one it is not behind. -/
def endPos (γ : deckTransformations p) (S : Set E) (g : deckTransformations p) : ℤ :=
  Classical.epsilon fun k => ∀ m : ℤ, ¬ SameEnds (γ ^ m • S) g γ⁻¹ ↔ m ≤ k

/-- The twist of `g` against `S` along `γ`. -/
def lineTwist (γ : deckTransformations p) (S : Set E) (g : deckTransformations p) : ℤ :=
  endPos γ S g - endPos γ S g⁻¹

variable {S : Set E} {g h k : deckTransformations p}

theorem SameEnds.symm (hs : SameEnds S g k) : SameEnds S k g := fun u v =>
  (hs v u).mono fun _ hn => hn.symm

theorem SameEnds.trans (hs : SameEnds S g h) (hs' : SameEnds S h k) : SameEnds S g k :=
  fun u v => ((hs u u).and (hs' u v)).mono fun _ hn => hn.1.trans hn.2

theorem SameEnds.refl_left (hs : SameEnds S g k) : SameEnds S g g :=
  hs.trans hs.symm

/-- An end is off the set far out. -/
theorem SameEnds.eventually_notMem (hs : SameEnds S g k) (u : E) :
    ∀ᶠ n : ℕ in atTop, g ^ n • u ∉ S :=
  (hs u u).mono fun _ hn => hn.source_mem

/-- **Invariance.**  A homeomorphism which intertwines the transformations keeps ends. -/
theorem sameEnds_map (Ψ : E ≃ₜ E) (ψ : deckTransformations p →* deckTransformations p)
    (hψ : ∀ (g : deckTransformations p) u, Ψ (g • u) = ψ g • Ψ u) :
    SameEnds (Ψ '' S) (ψ g) (ψ k) ↔ SameEnds S g k := by
  have key : ∀ x y, JoinedIn (Ψ '' S)ᶜ (Ψ x) (Ψ y) ↔ JoinedIn Sᶜ x y := fun x y => by
    constructor <;> rintro ⟨α, hα⟩
    · refine ⟨(α.map Ψ.symm.continuous).cast (Ψ.symm_apply_apply x).symm
        (Ψ.symm_apply_apply y).symm, fun t ht => hα t ⟨_, ht, ?_⟩⟩
      exact Ψ.apply_symm_apply _
    · exact ⟨α.map Ψ.continuous, fun t ⟨z, hz, e⟩ => hα t (Ψ.injective e ▸ hz)⟩
  have heq : ∀ (g : deckTransformations p) (n : ℕ) u, ψ g ^ n • Ψ u = Ψ (g ^ n • u) :=
    fun g n u => by rw [hψ, map_pow]
  refine ⟨fun hs u v => (hs (Ψ u) (Ψ v)).mono fun n hn => ?_,
    fun hs u v => (hs (Ψ.symm u) (Ψ.symm v)).mono fun n hn => ?_⟩
  · rwa [heq, heq, key] at hn
  · rw [← key, ← heq, ← heq] at hn
    simpa using hn

/-- Translation conjugates. -/
theorem sameEnds_smul (h : deckTransformations p) :
    SameEnds (h • S) g k ↔ SameEnds S (h⁻¹ * g * h) (h⁻¹ * k * h) := by
  have h1 := sameEnds_map (S := S) (g := h⁻¹ * g * h) (k := h⁻¹ * k * h) h.1
    (MulAut.conj h).toMonoidHom fun x u => by
      show h • x • u = (h * x * h⁻¹) • h • u
      rw [smul_smul, smul_smul, inv_mul_cancel_right]
  rw [show ⇑h.1 '' S = h • S from rfl] at h1
  simpa [mul_assoc] using h1

/-- The position is determined by the translates in front. -/
theorem endPos_eq {γ : deckTransformations p} {n : ℤ}
    (hn : ∀ m : ℤ, ¬ SameEnds (γ ^ m • S) g γ⁻¹ ↔ m ≤ n) : endPos γ S g = n := by
  have hex : ∃ k, ∀ m : ℤ, ¬ SameEnds (γ ^ m • S) g γ⁻¹ ↔ m ≤ k := ⟨n, hn⟩
  exact le_antisymm ((hn _).1 ((Classical.epsilon_spec hex _).2 le_rfl))
    ((Classical.epsilon_spec hex _).1 ((hn _).2 le_rfl))

/-- Sets which no ends tell apart have the same positions. -/
theorem endPos_congr {S' : Set E} (hS : ∀ g k : deckTransformations p,
    SameEnds S g k ↔ SameEnds S' g k)
    (γ : deckTransformations p) (g : deckTransformations p) :
    endPos γ S g = endPos γ S' g := by
  simp only [endPos, sameEnds_smul, hS]

/-- Sets which no ends tell apart have the same twists. -/
theorem lineTwist_congr {S' : Set E} (hS : ∀ g k : deckTransformations p,
    SameEnds S g k ↔ SameEnds S' g k)
    (γ : deckTransformations p) (g : deckTransformations p) :
    lineTwist γ S g = lineTwist γ S' g := by
  rw [lineTwist, lineTwist, endPos_congr hS, endPos_congr hS]

/-- An intertwining automorphism keeps positions. -/
theorem endPos_map (Ψ : E ≃ₜ E) (ψ : deckTransformations p →* deckTransformations p)
    (hψ : ∀ (g : deckTransformations p) u, Ψ (g • u) = ψ g • Ψ u) (γ : deckTransformations p) :
    endPos (ψ γ) (Ψ '' S) (ψ g) = endPos γ S g := by
  have heq : ∀ m : ℤ, ψ γ ^ m • Ψ '' S = Ψ '' (γ ^ m • S) := fun m => by
    simp only [← Set.image_smul, Set.image_image, hψ, map_zpow]
  simp only [endPos, heq, ← map_inv, sameEnds_map Ψ ψ hψ]

/-- An intertwining automorphism keeps twists. -/
theorem lineTwist_map (Ψ : E ≃ₜ E) (ψ : deckTransformations p →* deckTransformations p)
    (hψ : ∀ (g : deckTransformations p) u, Ψ (g • u) = ψ g • Ψ u) (γ : deckTransformations p) :
    lineTwist (ψ γ) (Ψ '' S) (ψ g) = lineTwist γ S g := by
  rw [lineTwist, lineTwist, endPos_map Ψ ψ hψ, ← map_inv, endPos_map Ψ ψ hψ]

/-- Exchanging the two ends changes the sign of the twist. -/
theorem lineTwist_inv (γ : deckTransformations p) (S : Set E) (g : deckTransformations p) :
    lineTwist γ S g⁻¹ = -lineTwist γ S g := by
  rw [lineTwist, lineTwist, inv_inv, neg_sub]

/-! ### Ends and sides of a line -/

variable [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {A : C(ℝ, E)}
  {σ : E → Bool}

/-- **An element which keeps the line under no power ends on one side of it.** -/
theorem IsSide.exists_eventually (hσ : IsSide p A σ)
    (hg : ∀ j : ℤ, j ≠ 0 → g ^ j • A 0 ∉ range A)
    (hkeep : ∀ (d : deckTransformations p), ∀ u ∈ range A, d • u ∈ range A →
      d • A 0 ∈ range A) :
    ∃ b, ∀ u, ∀ᶠ n : ℕ in atTop, g ^ n • u ∉ range A ∧ σ (g ^ n • u) = b := by
  -- at most one power takes a point into the line
  have hoff : ∀ u, ∀ᶠ n : ℕ in atTop, g ^ n • u ∉ range A := fun u => by
    by_cases h : ∃ n : ℕ, g ^ n • u ∈ range A
    · obtain ⟨n, hn⟩ := h
      filter_upwards [eventually_gt_atTop n] with m hm hmem
      refine hg ((m : ℤ) - n) (by omega) (hkeep _ _ hn ?_)
      rwa [← zpow_natCast g n, smul_smul, ← zpow_add, sub_add_cancel, zpow_natCast]
    · exact Eventually.of_forall fun n hn => h ⟨n, hn⟩
  -- far out consecutive places agree
  have hstep : ∀ u v, ∀ᶠ n : ℕ in atTop, σ (g ^ n • u) = σ (g ^ n • v) := fun u v => by
    have hfin : {n : ℕ | σ (g ^ (n : ℤ) • u) ≠ σ (g ^ (n : ℤ) • v)}.Finite :=
      (hσ.far g hg u v).preimage Nat.cast_injective.injOn
    filter_upwards [hfin.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
      with n hn
    simpa using hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hstep (g • A 0) (A 0))
  refine ⟨σ (g ^ N • A 0), fun u => ?_⟩
  filter_upwards [hoff u, hstep u (A 0), eventually_ge_atTop N] with n hn₁ hn₂ hn₃
  refine ⟨hn₁, hn₂.trans ?_⟩
  induction n, hn₃ using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [pow_succ, mul_smul, hN m hm]
    exact Nat.le_induction (P := fun j _ => σ (g ^ j • A 0) = σ (g ^ N • A 0)) rfl
      (fun j hj hj' => by rw [pow_succ, mul_smul, hN j hj, hj']) m hm

/-- Ends are compared by their sides. -/
theorem IsSide.sameEnds_iff (hσ : IsSide p A σ) {b b' : Bool}
    (hb : ∀ u, ∀ᶠ n : ℕ in atTop, g ^ n • u ∉ range A ∧ σ (g ^ n • u) = b)
    (hb' : ∀ u, ∀ᶠ n : ℕ in atTop, k ^ n • u ∉ range A ∧ σ (k ^ n • u) = b') :
    SameEnds (range A) g k ↔ b = b' := by
  refine ⟨fun hs => ?_, fun hbb u v => ?_⟩
  · obtain ⟨n, ⟨α, hα⟩, hn, hn'⟩ := ((hs (A 0) (A 0)).and ((hb (A 0)).and (hb' (A 0)))).exists
    rw [← hn.2, ← hn'.2]
    exact hσ.const (isPreconnected_range α.continuous)
      (disjoint_left.2 fun z ⟨r, hr⟩ => hr ▸ hα r) ⟨0, α.source⟩ ⟨1, α.target⟩
  · filter_upwards [hb u, hb' v] with n hn hn'
    exact hσ.joinedIn hn.1 hn'.1 (by rw [hn.2, hn'.2, hbb])

end NormalSurfaces.Conjugacy

end
