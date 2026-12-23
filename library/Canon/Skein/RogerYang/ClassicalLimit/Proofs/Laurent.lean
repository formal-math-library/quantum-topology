/-
The classical limit of the skein algebra of arcs and links: the classical limit is a Poisson map.
-/
import Canon.Skein.RogerYang.ClassicalLimit.Proofs
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.Specialisation
import Canon.Lemmas.FurtherTheory.RogerYang.Projection
import Mathlib.Algebra.Polynomial.Div

/-!
# The classical limit is a Poisson map

Evaluation at `q ^ (1/2) = 1` is onto with kernel the multiples of `s - 1`, so the quotient of
the skein algebra by `s - 1` is the classical limit.

## Main result

* `Skein.RogerYang.classicalLimit_isPoissonMap_proved`.
-/

open scoped Manifold ContDiff
open Teichmuller

noncomputable section

universe u

namespace Skein.RogerYang

/-- Evaluation of Laurent polynomials at `1` is onto with kernel the multiples of `T - 1`. -/
theorem eval₂_one_surjective_and_dvd :
    Function.Surjective (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) ∧
      ∀ p, LaurentPolynomial.eval₂ (RingHom.id ℂ) 1 p = 0 →
        LaurentPolynomial.T 1 - 1 ∣ p := by
  refine ⟨fun c => ⟨LaurentPolynomial.C c, LaurentPolynomial.eval₂_C _ _ c⟩, fun p hp => ?_⟩
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have h1 : q.IsRoot 1 := by
    have h := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) hq
    rw [map_mul, hp, zero_mul, LaurentPolynomial.eval₂_toLaurent] at h
    exact h
  obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.2 h1
  refine ⟨Polynomial.toLaurent q' * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
  have hp' : p = Polynomial.toLaurent q * LaurentPolynomial.T (-(n : ℤ)) := by
    rw [hq, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      mul_one]
  rw [hp', hq', map_mul, map_sub, Polynomial.toLaurent_X, map_one, map_one, mul_assoc]

/-- **The classical limit is a Poisson map.**

Route: as in Roger–Yang, the generalized traces are multiplicative
(`Skein.RogerYang.Classical.exists_linkValue`) and Mondello's bracket is compared on the edges of a
triangulation (`Skein.RogerYang.Poisson.mondelloBracket_eq_of_isSmooth`). Departures: the values
come from lifts to the hyperbolic plane with spinors
(`Skein.RogerYang.linkValues_of_isPuncturedSurface`), in place of the length identities of the
source (cosine laws of Guo and Luo, Penner's Ptolemy relation and the formula of Wolpert's type for
the brackets of lengths), the constant is `1 / 32` for the parameter `q ^ (1/2) - 1`, and
injectivity of the classical map comes from the independence of reduced links
(`Skein.RogerYang.independent_values_of_isPuncturedSurface`), which with their spanning
(`Skein.RogerYang.Span.span_reduced_of_isPuncturedSurface`) also gives the absence of torsion by
`q ^ (1/2) - 1` (`Skein.RogerYang.Quantum.exists_quantisation_of_values`), so that commutators can
be divided by it. To pass from edges to all elements, the source resolves crossings until a curve
times enough edges is a polynomial in the edges. Here the values are rational functions of the
lambda lengths (`Skein.RogerYang.isRationalValue_of_span`), and injectivity, which the source only
conjectures, carries this back to the algebra (`Skein.RogerYang.exists_isGenerated_den`). That
horocycle lengths are central for the bracket, which the source takes from Mondello's description of
its kernel, is not used: they too are rational functions of the lambda lengths
(`Skein.RogerYang.isRationalValue_horocycleLength`). -/
theorem classicalLimit_isPoissonMap_proved :
    ∃ c : ℝ, c ≠ 0 ∧
    ∀ (Sbar : Type u) [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
      [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
      (U : TopologicalSpace.Opens Sbar) (g n : ℕ),
      Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n → 1 ≤ n → 2 < 2 * g + n →
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (s : (AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ))ˣ)
      (u : V → (AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ))ˣ)
      (u₁ : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ),
      s.val = AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1) →
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
      (∀ v, (u₁ v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra (LaurentPolynomial ℂ) (V →₀ ℤ)
    let R₁ := AddMonoidAlgebra ℂ (V →₀ ℤ)
    let spec : R →+* R₁ :=
      AddMonoidAlgebra.mapRingHom _ (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1)
    let C := ClassicalLimit o R₁ u₁
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : SkeinModule o R s u ≃ₗ[R] A),
      (∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
        e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β)) ∧
      e (SkeinModule.mk o R s u (Link.empty V)) = 1 ∧
      (∀ a b : A, ∃ z, a * b - b * a = (s.val - 1) • z) ∧
    ∃ hc : ∀ a b : C, a * b = b * a,
    letI : CommRing C := { (inferInstance : Ring C) with mul_comm := hc }
    ∃ (π : A →+* C) (B : PoissonAlgebra R₁ C),
      (∃ (hs₁ : spec s.val = 1) (hu : ∀ v, spec (u v).val = (u₁ v).val),
        ∀ a, π (e a) = ClassicalLimit.projection o spec hs₁ hu a) ∧
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∃ b, a = (s.val - 1) • b) ∧
      (∀ a b z, a * b - b * a = (s.val - 1) • z → B.bracket (π a) (π b) = π z) ∧
    letI : Algebra ℂ C := ((algebraMap R₁ C).comp (algebraMap ℂ R₁)).toAlgebra
    let P : (C →ₐ[ℂ] DecoratedSpace ι → ℂ) → Prop := fun Φ =>
      (∀ (v : V) x,
        Φ (algebraMap R₁ C (u₁ v).val) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      ∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        IsEssentialParam L k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w
    ∃ Φ, P Φ ∧ (∀ Φ', P Φ' → Φ' = Φ) ∧
      (∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w) ∧
      ∀ oU : Manifold.Orientation (𝓡 2) U, oU.Preserves o ι →
      ∀ (F E : Type) [Fintype F] [Fintype E] [DecidableEq E]
        (T : Surface.IdealTriangulation U F E), T.IsSmooth (𝓡 2) oU →
      let coord : DecoratedSpace ι → E → ℝ := fun x e =>
        Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)
      ∀ (a b : C) (Ga Gb : (E → ℝ) → ℂ),
        ContDiffOn ℝ ∞ Ga {y | ∀ e, 0 < y e} → ContDiffOn ℝ ∞ Gb {y | ∀ e, 0 < y e} →
        (∀ x, Φ a x = Ga (coord x)) → (∀ x, Φ b x = Gb (coord x)) →
        ∀ x, mondelloBracket T (coord x) Ga Gb = (c : ℂ) * Φ (B.bracket a b) x := by
  obtain ⟨c, hc, hold⟩ := exists_classicalQuotient_poissonMap.{u}
  refine ⟨c, hc, ?_⟩
  intro Sbar _ _ _ _ o U g n hU hn hgn ι V s u u₁ hs hu hu₁ R R₁ spec C
  obtain ⟨A, _, _, e, hmul, hone, hdiv, htf, C', _, _, π, B, hπ, hπk, hB, Φ, hP, huniq, hall,
    hpois⟩ := hold Sbar o U g n hU hn hgn s u hs hu
  obtain ⟨hsurj, hker⟩ := mapRingHom_surjective_and_dvd (G := V →₀ ℤ)
    (LaurentPolynomial.eval₂ (RingHom.id ℂ) 1) eval₂_one_surjective_and_dvd.1
    eval₂_one_surjective_and_dvd.2
  have h1 : spec s.val = 1 := by
    rw [hs]
    show AddMonoidAlgebra.mapRingHom _ _ _ = 1
    rw [AddMonoidAlgebra.mapRingHom_single, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one,
      ← AddMonoidAlgebra.one_def]
  have e1 : s.val - 1 = (AddMonoidAlgebra.single 0 (LaurentPolynomial.T 1 - 1) : R) := by
    rw [AddMonoidAlgebra.single_sub, hs, AddMonoidAlgebra.one_def]
  have hspecu : ∀ v, spec (u v).val = (u₁ v).val := fun v => by
    rw [hu, hu₁]
    show AddMonoidAlgebra.mapRingHom _ _ _ = _
    rw [AddMonoidAlgebra.mapRingHom_single, map_one]
  obtain ⟨hcomm, σ, π₁, B₁, hπ₁L, hπ₁, hπ₁k, hπ₁a, hB₁, hσπ₀, hσa, hσB⟩ :=
    exists_classicalLimit_of_quotient (u₁ := u₁) spec hsurj h1 hspecu
      (t := s.val - 1) (by rw [map_sub, h1, map_one, sub_self])
      (fun r hr => e1 ▸ hker r hr) e hmul hone π B hπ hπk hB
  have hproj : ∀ a, π₁ (e a) = ClassicalLimit.projection o spec h1 hspecu a :=
    FurtherTheory.RogerYang.eq_projection o spec h1 hspecu (fun a => π₁ (e a))
      (fun a b => by rw [map_add e, map_add π₁])
      (fun r a => by rw [map_smul, Algebra.smul_def, map_mul, hπ₁a, ← Algebra.smul_def])
      hπ₁L
  refine ⟨A, _, _, e, hmul, hone, hdiv, hcomm, π₁, B₁, ⟨h1, hspecu, hproj⟩, hπ₁, hπ₁k, hB₁, ?_⟩
  intro P
  have hσπ : ∀ L, σ.symm (ClassicalLimit.mk o R₁ u₁ L) = π (e (SkeinModule.mk o R s u L)) :=
    fun L => by rw [← hπ₁L, ← hσπ₀, σ.symm_apply_apply]
  let _ : Algebra ℂ C' := ((algebraMap R C').comp (algebraMap ℂ R)).toAlgebra
  let _ : CommRing C := { (inferInstance : Ring C) with mul_comm := hcomm }
  let _ : Algebra ℂ C := ((algebraMap R₁ C).comp (algebraMap ℂ R₁)).toAlgebra
  have hspecC : ∀ z : ℂ, spec (algebraMap ℂ R z) = algebraMap ℂ R₁ z := fun z => by
    show AddMonoidAlgebra.mapRingHom _ _ (AddMonoidAlgebra.single 0 (LaurentPolynomial.C z)) = _
    rw [AddMonoidAlgebra.mapRingHom_single, LaurentPolynomial.eval₂_C]
    rfl
  have hσz : ∀ z : ℂ, σ.symm (algebraMap R₁ C (algebraMap ℂ R₁ z)) =
      algebraMap R C' (algebraMap ℂ R z) := fun z => by
    rw [← hspecC, ← hσa, σ.symm_apply_apply]
  let Φ₁ : C →ₐ[ℂ] DecoratedSpace ι → ℂ :=
    { toRingHom := Φ.toRingHom.comp σ.symm.toRingHom
      commutes' := fun z => by
        show Φ (σ.symm (algebraMap R₁ C (algebraMap ℂ R₁ z))) = _
        rw [hσz]
        exact Φ.commutes z }
  have hΦ₁ : ∀ a, Φ₁ a = Φ (σ.symm a) := fun _ => rfl
  have hu₁' : ∀ v, σ.symm (algebraMap R₁ C (u₁ v).val) = algebraMap R C' (u v).val := fun v => by
    rw [← hspecu v, ← hσa, σ.symm_apply_apply]
  refine ⟨Φ₁, ⟨fun v x => ?_, fun a => hP.2.1 _, fun L p q k w h x => ?_⟩, fun Φ' hΦ' => ?_,
    fun L p q k w h x => ?_, ?_⟩
  · rw [hΦ₁, hu₁', hP.1]
  · rw [hΦ₁, hπ₁L, hσπ]
    exact hP.2.2 L p q k w h x
  · let Φ₂ : C' →ₐ[ℂ] DecoratedSpace ι → ℂ :=
      { toRingHom := Φ'.toRingHom.comp σ.toRingHom
        commutes' := fun z => by
          show Φ' (σ (algebraMap R C' (algebraMap ℂ R z))) = _
          rw [hσa, hspecC]
          exact Φ'.commutes z }
    have hΦ₂ : Φ₂ = Φ := huniq Φ₂ ⟨fun v x => by
        show Φ' (σ _) x = _
        rw [hσa, hspecu, hΦ'.1], fun a => hΦ'.2.1 _, fun L p q k w h x => by
        show Φ' (σ _) x = _
        rw [hσπ₀]
        exact hΦ'.2.2 L p q k w h x⟩
    refine AlgHom.ext fun a => ?_
    rw [hΦ₁, ← hΦ₂]
    exact congrArg Φ' (σ.apply_symm_apply a).symm
  · rw [hΦ₁, hπ₁L, hσπ]
    exact hall L p q k w h x
  · intro oU hoU F E _ _ _ T hT coord a b Ga Gb hGa hGb ha hb x
    have hab : σ.symm (B₁.bracket a b) = B.bracket (σ.symm a) (σ.symm b) := σ.injective <| by
      rw [hσB, σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply]
    rw [hΦ₁, hab]
    exact hpois oU hoU F E T hT (σ.symm a) (σ.symm b) Ga Gb hGa hGb ha hb x

end Skein.RogerYang
