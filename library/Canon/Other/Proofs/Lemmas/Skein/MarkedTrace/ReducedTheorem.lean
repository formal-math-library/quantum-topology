import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ClosedPart
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ReducedChain
import Canon.Other.Proofs.Lemmas.Skein.MarkedBasis.ReducedDisc
import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.ExtraMarks
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.NormalClasses
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.ParallelVanishing
import Canon.Other.Proofs.Lemmas.Skein.MarkedTrace.ReturningArc
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CrossingDetermines
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.CuttingChange
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Realisation.Normal
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Unmarked
import Canon.Other.Proofs.Lemmas.Skein.Triangulation.EarFree

/-!
# Reduced skein algebras are finitely generated Ore domains

A closed surface gives the skein algebra of its interior. Any other surface is, after marking each
boundary circle, a disc, whose reduced algebra is the ground ring, or has a triangulation without
ears, whose trace has the tops of normal links at their signed exponents.

## Main results

* `Canon.MarkedSurface.mk_eq_of_isNormalWithColour`: normal links of one colouring agree.
* `Canon.MarkedSurface.HasTraceTops`: what is asked of the trace of a triangulation.
* `Canon.MarkedSurface.finiteType_and_ore_reduced_of_traceTops`
* `Canon.MarkedSurface.finiteType_and_ore_reduced_of_inputs`
-/

noncomputable section

open scoped Manifold nonZeroDivisors
open Canon.Skein TopologicalSpace Metric

namespace Canon.MarkedSurface

open TriangleGluing

universe u

/-- Where every boundary circle has a marked point, normal links of one colouring agree. -/
theorem mk_eq_of_isNormalWithColour {S : MarkedSurface} (hS : S.IsPuncturedBordered)
    {T : IdealTriangulation S} {R : Type*} [CommRing R] {A : Rˣ} {α α' : StatedTangle S.punctured}
    (h : S.IsLink α) (h' : S.IsLink α') {c : Fin T.numFaces × Fin 3 → ℕ}
    (hp : α.toTangle.IsPositivelyOrdered) (hp' : α'.toTangle.IsPositivelyOrdered)
    (hn : T.IsNormalWithColour α.toTangle c) (hn' : T.IsNormalWithColour α'.toTangle c) :
    MarkedSkeinAlgebra.mk R A α h = MarkedSkeinAlgebra.mk R A α' h' := by
  obtain ⟨G, Tp, π, β, htri, hG, hβ⟩ := hn.exists_isNormal
  obtain ⟨G', Tp', π', β', htri', hG', hβ'⟩ := hn'.exists_isNormal
  obtain ⟨β'', hβ''⟩ := hβ'.exists_isNormal_of_isCompatible htri' hG' htri hG
  have hiso := isIsotopic_plus (hβ.isIsotopic_of_crossingCount_eq htri hG hS.2 hβ'' hp hp'
    (funext (hn.crossingCount_eq hn')))
  have e : ∀ {γ : StatedTangle S.punctured}, S.IsLink γ → γ = ⟨γ.toTangle, fun _ => 1⟩ := by
    rintro ⟨U, σ⟩ hγ
    obtain rfl : σ = fun _ => 1 := funext hγ.1
    rfl
  exact MarkedSkeinAlgebra.mk_eq_of_isIsotopic h h' ((e h).symm ▸ (e h').symm ▸ hiso)

/-- A trace of the links of a triangulated surface, read through the stated skein algebra, has on
normal links nonnegative first coordinates, no flat exponent where there is a chain, and the tops
at the crossing numbers and, among flat exponents, at the signed exponents. -/
structure HasTraceTops (S : MarkedSurface) (T : IdealTriangulation S) {R K : Type u} [CommRing R]
    [Field K] (A : Rˣ) (φ : R →+* K) {ω : Kˣ}
    (f : S.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω) : Prop where
  map_smul : ∀ (r : R) a, f (r • a) = φ r • f a
  eq_zero : ∀ α h, StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α =
    (0 : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹) → f (MarkedSkeinAlgebra.mk R A α h) = 0
  isFirstNonneg : ∀ α h c, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
    ∀ y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
      (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → T.gluing.IsFirstNonneg y
  not_isFlat : ∀ α h c, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
    T.gluing.HasBoundaryChain c → ∀ y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
      (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → ¬T.gluing.IsFlat y
  top : ∀ α h c, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
    (∃ u : Rˣ, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h))
          (T.gluing.edgeSum fun k => (c k : ℤ)) ^ 2 = φ u) ∧
      ∀ y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 →
        y ≤ T.gluing.edgeSum fun k => (c k : ℤ)
  signedTop : ∀ α h c H, α.toTangle.IsPositivelyOrdered → T.IsNormalWithColour α.toTangle c →
    T.gluing.IsHug c H →
    (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h)) (T.gluing.signedExponent c H) ≠ 0 ∧
      ∀ y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr
        (f (MarkedSkeinAlgebra.mk R A α h)) y ≠ 0 → T.gluing.IsFlat y →
        y ≤ T.gluing.signedExponent c H

/-- On a triangulation without ears a trace with these tops makes every retract of the reduced
algebra a finitely generated Ore domain, where every boundary circle has a marked point. -/
theorem finiteType_and_ore_reduced_of_traceTops (S : MarkedSurface) (hS : S.BoundaryMarked)
    (hSp : S.IsPuncturedBordered) (T : IdealTriangulation S) (hG : T.gluing.HasNoEar)
    {R K : Type u} [CommRing R] [Field K]
    {A : Rˣ} {φ : R →+* K} {ω : Kˣ} (hφ : Function.Injective φ)
    (hω : ω ^ (-2 : ℤ) = Units.map (φ : R →* K) A)
    (f : S.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω)
    (hf : S.HasTraceTops T A φ f)
    {B : Type*} [Ring B] [Algebra R B]
    (incl : B →ₐ[R] S.ReducedSkeinAlgebra R A) (proj : S.ReducedSkeinAlgebra R A →ₐ[R] B)
    (hproj : proj.comp incl = AlgHom.id R B) :
    Algebra.FiniteType R B ∧ IsDomain B ∧ Nonempty (OreLocalization.OreSet B⁰) ∧
      Nonempty (OreLocalization.OreSet Bᵐᵒᵖ⁰) := by
  have hback : ∀ α h, HasReturningArc α → f (MarkedSkeinAlgebra.mk R A α h) = 0 :=
    fun α h hα => hf.eq_zero α h (hα.stated_mk_eq_zero h)
  have hnn : ∀ a y, (BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr (f a) y ≠ 0 →
      T.gluing.IsFirstNonneg y := by
    intro a
    obtain ⟨a', ha', hfa, -⟩ := exists_mem_span_normal T φ f hf.map_smul hback a
    rw [← hfa]
    clear hfa
    induction ha' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, h, c, hp, hn, rfl⟩ := hx
      exact hf.isFirstNonneg α h c hp hn
    | zero => simp
    | add x x' _ _ hx hx' =>
      intro y hy
      rw [map_add, map_add, Finsupp.add_apply] at hy
      rcases ne_or_eq ((BasedQuantumTorus.basis ω T.gluing.skewAdjacency).repr (f x) y) 0
        with h | h
      exacts [hx y h, hx' y (by rwa [h, zero_add] at hy)]
    | smul r x _ hx =>
      intro y hy
      rw [hf.map_smul, map_smul, Finsupp.smul_apply] at hy
      exact hx y (right_ne_zero_of_smul hy)
  exact S.finiteType_and_ore_reduced_of_normal T hG hφ hω f hf.map_smul hnn
    (fun α h hα _ => not_isFlat_of_hasBoundaryParallelArc (h := h) hG f hf.map_smul hback
      hf.not_isFlat hα)
    hf.top hf.signedTop (fun c hc => T.exists_isLink_isNormalWithColour c hc)
    (fun _ _ h h' _ hp hp' hn hn' => mk_eq_of_isNormalWithColour hSp h h' hp hp' hn hn')
    (exists_mem_span_normal T φ f hf.map_smul hback)
    (fun _ h _ hp hn hc => toReduced_mk_eq_zero_of_hasBoundaryChain h hn hS hp hc)
    incl proj hproj

/-- **The reduced skein algebra is a finitely generated Ore domain**, from the trace on
triangulations without ears. -/
theorem finiteType_and_ore_reduced_of_inputs (S : MarkedSurface) [ConnectedSpace S.carrier]
    (hS : S.BoundaryMarked) (R : Type u) [CommRing R] [IsDomain R] (A : Rˣ)
    (htrace : ∀ (S' : MarkedSurface) (T : IdealTriangulation S'), ConnectedSpace S'.carrier →
      S'.BoundaryMarked → T.gluing.HasNoEar → ∀ (K : Type u) [Field K] (φ : R →+* K) (ω : Kˣ),
        Function.Injective φ → ω ^ (-2 : ℤ) = Units.map (φ : R →* K) A →
        ∃ f : S'.MarkedSkeinAlgebra R A →+* T.gluing.ChekhovFockAlgebra ω,
          S'.HasTraceTops T A φ f) :
    Algebra.FiniteType R (S.ReducedSkeinAlgebra R A) ∧ IsDomain (S.ReducedSkeinAlgebra R A) ∧
      Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)⁰) ∧
      Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)ᵐᵒᵖ⁰) := by
  rcases S.boundary.eq_empty_or_nonempty with hb | hb
  · exact S.finiteType_and_ore_of_boundary_eq_empty hb R A
  obtain ⟨S', hc, hS', hS'b, incl, proj, hproj⟩ :=
    S.exists_punctured_bordered_retraction hS (.inr hb) R A
  have hring : Nonempty (S'.carrier ≃ₜ closedBall (0 : ℂ) 1) →
      Algebra.FiniteType R (S.ReducedSkeinAlgebra R A) ∧ IsDomain (S.ReducedSkeinAlgebra R A) ∧
        Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)⁰) ∧
        Nonempty (OreLocalization.OreSet (S.ReducedSkeinAlgebra R A)ᵐᵒᵖ⁰) := fun hd => by
    let e : R ≃ₐ[R] S.ReducedSkeinAlgebra R A := AlgEquiv.ofBijective (Algebra.ofId R _)
      ⟨injective_algebraMap_reducedSkeinAlgebra S R A, fun b => by
        obtain ⟨r, hr⟩ :=
          (bijective_algebraMap_reducedSkeinAlgebra_of_disc R A hd hS'b).surjective (incl b)
        refine ⟨r, ?_⟩
        rw [Algebra.ofId_apply, ← proj.commutes r, hr, ← AlgHom.comp_apply, hproj]
        rfl⟩
    have hR : Algebra.FiniteType R R := inferInstance
    exact ⟨hR.equiv e, e.symm.toMulEquiv.isDomain _,
      e.toRingEquiv.nonempty_oreSet ⟨inferInstance⟩,
      (RingEquiv.op e.toRingEquiv).nonempty_oreSet ⟨inferInstance⟩⟩
  rcases hS'.exists_hasNoEar_or_disc hS'b with ⟨T, hG⟩ | hd
  · obtain ⟨K, _, φ, ω, hφ, hω⟩ := exists_sq_eq_inv A
    obtain ⟨f, hf⟩ := htrace S' T hc hS'b hG K φ ω hφ hω
    exact S'.finiteType_and_ore_reduced_of_traceTops hS'b hS' T hG hφ hω f hf
      incl proj hproj
  · exact hring hd

end Canon.MarkedSurface

end
