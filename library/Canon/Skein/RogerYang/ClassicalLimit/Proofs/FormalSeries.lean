/-
The classical limit of the skein algebra of arcs and links: quantisation.
-/
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.Quantisation
import Canon.Skein.RogerYang.ClassicalLimit.Proofs.Specialisation
import Canon.Lemmas.FurtherTheory.RogerYang.Projection
import Canon.Lemmas.FurtherNotions.AdicTwist.Free
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# The skein algebra quantises decorated Teichmüller space

Setting `h = 0` is onto with kernel the multiples of `h`, so the quotient of the skein algebra
over formal power series by `h` is the classical limit.

## Main result

* `Skein.RogerYang.deformationQuantises_decoratedTeichmuller_proved`.
-/

open scoped Manifold ContDiff
open Teichmuller FurtherNotions

noncomputable section

universe u

namespace Skein.RogerYang

/-- **The skein algebra quantises decorated Teichmüller space.**

Route: the source takes the quantisation of the classical limit and the Poisson map from Roger and
Yang (their Theorem 1.2) and proves that the map is injective by the cluster algebra of the surface.
Here reduced links span (`Span.span_reduced_of_isPuncturedSurface`) and their classical values are
independent (`independent_values_of_isPuncturedSurface`), so the map is injective without cluster
algebras.  The classical map kills torsion (`map_eq_zero_of_pow_single_smul_eq_zero`) as the even
part has none (`Quantum.eq_zero_of_smul_evenProjection`), being embedded in the skein algebra of the
punctured surface with the loops around punctures set equal to `q + q⁻¹`; descent along powers of
`h` then gives freeness (`Quantum.exists_quantisation_of_values`).  The bracket is read on the edges
of a triangulation (`Poisson.mondelloBracket_eq_of_isSmooth`), and the quotient by `h` is identified
with the classical limit (`exists_classicalLimit_of_quotient`) as `h ↦ 0` on the coefficients is
onto with kernel the multiples of `h`; free algebras are separated (`isHausdorff_of_free`). -/
theorem deformationQuantises_decoratedTeichmuller_proved (Sbar : Type u) [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) (U : TopologicalSpace.Opens Sbar) (g n : ℕ)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (s : (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
      (u : V → (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
      (u₁ : V → (AddMonoidAlgebra ℂ (V →₀ ℤ))ˣ),
      s.val = AddMonoidAlgebra.single 0 (PowerSeries.rescale (1 / 8 : ℂ) (PowerSeries.exp ℂ)) →
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
      (∀ v, (u₁ v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ)
    let h : R := AddMonoidAlgebra.single 0 PowerSeries.X
    let R₁ := AddMonoidAlgebra ℂ (V →₀ ℤ)
    let spec : R →+* R₁ := AddMonoidAlgebra.mapRingHom _ PowerSeries.constantCoeff
    let C := ClassicalLimit o R₁ u₁
    Module.Free R (SkeinModule o R s u) ∧ (∀ x : SkeinModule o R s u, h • x = 0 → x = 0) ∧
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : SkeinModule o R s u ≃ₗ[R] A),
      (∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
        e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β)) ∧
      e (SkeinModule.mk o R s u (Link.empty V)) = 1 ∧
      (∀ a b : A, ∃ z, a * b - b * a = h • z) ∧
    ∃ hc : ∀ a b : C, a * b = b * a,
    letI : CommRing C := { (inferInstance : Ring C) with mul_comm := hc }
    ∃ (π : A →+* C) (B : PoissonAlgebra R₁ C),
      (∃ (hs₁ : spec s.val = 1) (hu : ∀ v, spec (u v).val = (u₁ v).val),
        ∀ a, π (e a) = ClassicalLimit.projection o spec hs₁ hu a) ∧
      B.IsClassicalLimit spec π h ∧
    letI : Algebra ℂ C := ((algebraMap R₁ C).comp (algebraMap ℂ R₁)).toAlgebra
    ∃ Φ : C →ₐ[ℂ] DecoratedSpace ι → ℂ, Function.Injective Φ ∧
      (∀ (v : V) x,
        Φ (algebraMap R₁ C (u₁ v).val) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
      (∀ a, DecoratedSpace.IsSmooth (Φ a)) ∧
      (∀ (L : Link V) (p q : ℕ) (k : Fin p → ℝ × ℝ → Sbar × ℝ) (w : Fin q → ℝ × ℝ → Sbar × ℝ),
        L.IsCrossingless k w →
        ∀ x, Φ (π (e (SkeinModule.mk o R s u L))) x = classicalValue x k w) ∧
      ∀ oU : Manifold.Orientation (𝓡 2) U, oU.Preserves o ι →
      ∀ (F E : Type) [Fintype F] [Fintype E] [DecidableEq E]
        (T : Surface.IdealTriangulation U F E), T.IsSmooth (𝓡 2) oU →
      ∀ (a b : C) (Ga Gb : (E → ℝ) → ℂ),
        ContDiffOn ℝ ∞ Ga {y | ∀ e, 0 < y e} → ContDiffOn ℝ ∞ Gb {y | ∀ e, 0 < y e} →
        (∀ x, Φ a x = Ga fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) →
        (∀ x, Φ b x = Gb fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) →
        ∀ x, 4 * mondelloBracket T
            (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) Ga Gb =
          Φ (B.bracket a b) x := by
  intro ι V s u u₁ hs hu hu₁ R h R₁ spec C
  obtain ⟨hfree, htf, A, _, _, e, hmul, hone, hdiv, C', _, _, π, B, hπ, hπk, hB, Φ, hΦi, hv, hsm,
      hall, hpois⟩ :=
    exists_quantisation_quotient_poissonMap Sbar o U g n hU hn hgn s u hs hu
  obtain ⟨hsurj, hker⟩ := mapRingHom_surjective_and_dvd (G := V →₀ ℤ) (t := PowerSeries.X)
    PowerSeries.constantCoeff (fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C (R := ℂ) c⟩)
    fun p hp => PowerSeries.X_dvd_iff.2 hp
  have hsp : ∀ v f, spec (.single v f) = .single v (PowerSeries.constantCoeff f) :=
    AddMonoidAlgebra.mapRingHom_single _
  have hspecu : ∀ v, spec (u v).val = (u₁ v).val := fun v => by rw [hu, hu₁, hsp, map_one]
  have h1 : spec s.val = 1 := by
    simp only [hs, hsp, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_exp, Nat.factorial_zero, Nat.cast_one, div_one, map_one]
    rfl
  have ht : spec h = 0 := by rw [hsp, PowerSeries.constantCoeff_X, AddMonoidAlgebra.single_zero]
  obtain ⟨hcomm, σ, π₁, B₁, hπ₁L, hπ₁, hπ₁k, hπ₁a, hB₁, hσπ₀, hσa, hσB⟩ :=
    exists_classicalLimit_of_quotient (u₁ := u₁) spec hsurj h1 hspecu (t := h) ht hker e hmul hone π
      B hπ hπk hB
  have : Module.Free R A := Module.Free.of_equiv e
  have : IsHausdorff (Ideal.span {h}) R := by
    have := IsHausdorff.of_isDomain _
      (Ideal.span_singleton_eq_top.not.2 (PowerSeries.X_prime (R := ℂ)).not_isUnit)
    have := AdicTwist.isHausdorff_of_free (Ideal.span {(PowerSeries.X : PowerSeries ℂ)}) R
    rwa [← IsHausdorff.map_algebraMap_iff (S := R), Ideal.map_span, Set.image_singleton] at this
  have hproj : ∀ a, π₁ (e a) = ClassicalLimit.projection o spec h1 hspecu a :=
    FurtherTheory.RogerYang.eq_projection o spec h1 hspecu (fun a => π₁ (e a))
      (fun a b => by rw [map_add e, map_add π₁])
      (fun r a => by rw [map_smul, Algebra.smul_def, map_mul, hπ₁a, ← Algebra.smul_def])
      hπ₁L
  refine ⟨hfree, htf, A, _, _, e, hmul, hone, hdiv, hcomm, π₁, B₁, ⟨h1, hspecu, hproj⟩,
    ⟨hπ₁, hπ₁k, hπ₁a, (e.isSMulRegular_congr h).1 (.of_right_eq_zero_of_smul htf),
      AdicTwist.isHausdorff_of_free _ A, hB₁⟩, ?_⟩
  have hσπ : ∀ L, σ.symm (ClassicalLimit.mk o R₁ u₁ L) = π (e (SkeinModule.mk o R s u L)) :=
    fun L => by rw [← hπ₁L, ← hσπ₀, σ.symm_apply_apply]
  let _ : Algebra ℂ C' := ((algebraMap R C').comp (algebraMap ℂ R)).toAlgebra
  let _ : CommRing C := { (inferInstance : Ring C) with mul_comm := hcomm }
  let _ : Algebra ℂ C := ((algebraMap R₁ C).comp (algebraMap ℂ R₁)).toAlgebra
  have hspecC : ∀ z : ℂ, spec (algebraMap ℂ R z) = algebraMap ℂ R₁ z := fun z => by
    show AddMonoidAlgebra.mapRingHom _ _ (AddMonoidAlgebra.single 0 (PowerSeries.C z)) = _
    rw [AddMonoidAlgebra.mapRingHom_single, PowerSeries.constantCoeff_C]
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
  refine ⟨Φ₁, hΦi.comp σ.symm.injective, fun v x => ?_, fun a => hsm _,
    fun L p q k w hL x => ?_, ?_⟩
  · rw [hΦ₁, ← hspecu v, ← hσa, σ.symm_apply_apply, hv]
  · rw [hΦ₁, hπ₁L, hσπ]
    exact hall L p q k w hL x
  · intro oU hoU F E _ _ _ T hT a b Ga Gb hGa hGb ha hb x
    have hab : σ.symm (B₁.bracket a b) = B.bracket (σ.symm a) (σ.symm b) := σ.injective <| by
      rw [hσB, σ.apply_symm_apply, σ.apply_symm_apply, σ.apply_symm_apply]
    rw [hΦ₁, hab]
    exact hpois oU hoU F E T hT (σ.symm a) (σ.symm b) Ga Gb hGa hGb ha hb x

end Skein.RogerYang
