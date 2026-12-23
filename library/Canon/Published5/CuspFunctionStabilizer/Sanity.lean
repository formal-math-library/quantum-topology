/-
Tests for the mapping classes that preserve a function of the punctures.
-/
import Canon.Lemmas.Published5.PunctureExchange
import Canon.Lemmas.Published5.PunctureFunction
import Canon.Lemmas.QuantumTeichmuller.Projective.MappingClasses
import Canon.Published5.CuspFunctionStabilizer

/-!
# Tests for the mapping classes that preserve a function of the punctures

* A diffeomorphism that tends to the puncture `φ(q)` at the puncture `q` has its class in the
  subgroup of `lam` exactly when `lam (φ q) = lam q` for every puncture `q`; in particular the
  representative makes no difference.
* On the universal cover: the lifts of the diffeomorphism preserve the function of the cusps.
* All classes preserve a constant function, and those that preserve an injective one are the classes
  that fix every puncture.
* The sphere with the punctures `0`, `1`, `∞`: the class of `z ↦ 1 - z` preserves a function exactly
  when its values at `0` and `1` agree.
-/

noncomputable section

open FareySet Filter Topology Teichmuller Teichmuller.DecoratedSpace
open scoped Manifold ContDiff

namespace Published5.CuspFunctionStabilizerTests

section General

variable {S Sbar X Y : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {j : S → Sbar} {g n : ℕ}
  (hS : Surface.IsPuncturedSurface j g n) {lam : Puncture j → X}

/-- Property: the class of a diffeomorphism preserves the function exactly when the permutation of
the punctures does. -/
theorem mk_mem_iff (φ : Surface.diffeoGroup o (∅ : Set S)) :
    (QuotientGroup.mk φ : Surface.Mod o ∅) ∈ cuspFunctionStabilizer hS o lam ↔
      ∀ q : Puncture j, lam (punctureMap j (φ : S ≃ₜ S) q) = lam q :=
  mk_mem_cuspFunctionStabilizer_iff hS φ

/-- Property: every class preserves a constant function. -/
theorem cuspFunctionStabilizer_of_const (h : ∀ P Q, lam P = lam Q) :
    cuspFunctionStabilizer hS o lam = ⊤ :=
  cuspFunctionStabilizer_eq_top hS h

/-- Property: a class preserves two functions exactly when it preserves the pair of them. -/
theorem cuspFunctionStabilizer_prodMk {mu : Puncture j → Y} :
    cuspFunctionStabilizer hS o (fun P => (lam P, mu P)) =
      cuspFunctionStabilizer hS o lam ⊓ cuspFunctionStabilizer hS o mu := by
  ext x
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Subgroup.mem_inf, mk_mem_iff hS, mk_mem_iff hS, mk_mem_iff hS, ← forall_and]
  exact forall_congr' fun _ => Prod.ext_iff

/-- Property: the classes that preserve an injective function are those that fix every puncture. -/
theorem mk_mem_iff_of_injective (hinj : Function.Injective lam)
    (φ : Surface.diffeoGroup o (∅ : Set S)) :
    (QuotientGroup.mk φ : Surface.Mod o ∅) ∈ cuspFunctionStabilizer hS o lam ↔
      ∀ q : Puncture j, punctureMap j (φ : S ≃ₜ S) q = q :=
  (mk_mem_iff hS φ).trans (forall_congr' fun _ => hinj.eq_iff)

/-- Property: on the universal cover.  Let `μ` be the function on the cusps of the Farey set whose
value at a cusp is that of `lam` at the puncture below.  A class preserves `lam` exactly when every
lift of every diffeomorphism in the class preserves `μ`. -/
theorem mem_iff_forall_lift {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
    (T : IdealTriangulation G p cusp ι) (ho : InducesOrientation o p cusp) {μ : C → X}
    (hμ : ∀ c (P : Puncture j), Tendsto (fun e => j (p e)) (cusp c) (𝓝 P.1) → μ c = lam P)
    {x : Surface.Mod o (∅ : Set S)} :
    x ∈ cuspFunctionStabilizer hS o lam ↔
      ∀ (φ : Surface.diffeoGroup o (∅ : Set S)) (Φ : Equiv.Perm C),
        (QuotientGroup.mk φ : Surface.Mod o ∅) = x → IsSymmetryOver p cusp (φ : S ≃ₜ S) Φ →
          ∀ c, μ (Φ c) = μ c :=
  T.mem_cuspFunctionStabilizer hS ho hμ

end General

section Sphere

open Surface.TwicePuncturedPlane

/-- Example: on the sphere with the punctures `0`, `1` and `∞` the class of `z ↦ 1 - z` preserves a
function of the punctures exactly when its values at `0` and `1` agree. -/
theorem mk_exchange_mem_iff {X : Type*} {lam : Puncture toSphere → X} :
    (QuotientGroup.mk ⟨exchange, exchange_mem⟩ : Surface.Mod orientation ∅) ∈
      cuspFunctionStabilizer isPuncturedSurface_toSphere orientation lam ↔
        lam zero = lam one := by
  rw [mk_mem_iff isPuncturedSurface_toSphere]
  have h0 : punctureMap toSphere exchange zero = one := punctureMap_exchange (by simp [zero, one])
  have h1 : punctureMap toSphere exchange one = zero := punctureMap_exchange (by simp [zero, one])
  refine ⟨fun h => ?_, fun h q => ?_⟩
  · have h2 := h one
    rwa [h1] at h2
  · have hq : q.1 ∈ (Set.range toSphere)ᶜ := q.2
    rw [compl_range_toSphere] at hq
    rcases hq with hq | hq | hq
    · rw [show q = zero from Subtype.ext hq, h0]
      exact h.symm
    · rw [show q = one from Subtype.ext hq, h1]
      exact h
    · have hq : q.1 = OnePoint.infty := hq
      rw [punctureMap_exchange (q := q) (q' := q) (by rw [hq]; rfl)]

end Sphere

end Published5.CuspFunctionStabilizerTests

end
