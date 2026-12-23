/-
The skein algebra quantises decorated Teichmüller space: proof.
-/
import Canon.Skein.RogerYang.ClassicalLimit.Proofs
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Quantisation of decorated Teichmüller space

## Main results

* `Skein.RogerYang.exists_quantisation_quotient_poissonMap`.
-/

open scoped Manifold ContDiff
open Teichmuller Set

noncomputable section

universe u

namespace Skein.RogerYang

/-- The skein algebra over formal power series is free, and a commutative quotient by `h` has a
Poisson bracket from commutators and an injective Poisson map to the functions on decorated
Teichmüller space. -/
theorem exists_quantisation_quotient_poissonMap (Sbar : Type u) [TopologicalSpace Sbar]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (o : Manifold.Orientation (𝓡 2) Sbar) (U : TopologicalSpace.Opens Sbar) (g n : ℕ)
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n) :
    let ι : U → Sbar := Subtype.val
    let V : Set Sbar := (Set.range ι)ᶜ
    ∀ (s : (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ)
      (u : V → (AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ))ˣ),
      s.val = AddMonoidAlgebra.single 0 (PowerSeries.rescale (1 / 8 : ℂ) (PowerSeries.exp ℂ)) →
      (∀ v, (u v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1) →
    let R := AddMonoidAlgebra (PowerSeries ℂ) (V →₀ ℤ)
    let h : R := AddMonoidAlgebra.single 0 PowerSeries.X
    Module.Free R (SkeinModule o R s u) ∧ (∀ x : SkeinModule o R s u, h • x = 0 → x = 0) ∧
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra R A) (e : SkeinModule o R s u ≃ₗ[R] A),
      (∀ α β : Link V, e (SkeinModule.mk o R s u (α.stack β)) =
        e (SkeinModule.mk o R s u α) * e (SkeinModule.mk o R s u β)) ∧
      e (SkeinModule.mk o R s u (Link.empty V)) = 1 ∧
      (∀ a b : A, ∃ z, a * b - b * a = h • z) ∧
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (π : A →ₐ[R] C) (B : PoissonAlgebra R C),
      Function.Surjective π ∧ (∀ a, π a = 0 ↔ ∃ b, a = h • b) ∧
      (∀ a b z, a * b - b * a = h • z → B.bracket (π a) (π b) = π z) ∧
    letI : Algebra ℂ C := ((algebraMap R C).comp (algebraMap ℂ R)).toAlgebra
    ∃ Φ : C →ₐ[ℂ] DecoratedSpace ι → ℂ, Function.Injective Φ ∧
      (∀ (v : V) x,
        Φ (algebraMap R C (u v).val) x = ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ)) ∧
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
  intro ι V s u hs hu R h
  obtain ⟨mul, ⟨hmul, hassoc, hunit, -⟩, -⟩ :=
    existsUnique_stacking_product_proved o (V := V) hU.2.2.1 R s u
  obtain ⟨ε, hε, ht, hdec⟩ := Quantum.exists_powerSeriesCharacter
  have ht0 : (PowerSeries.X : PowerSeries ℂ) ≠ 0 := PowerSeries.X_ne_zero
  obtain ⟨hfree, htf, hdiv, mulC, br, h1, h2, h3, h4, h5, h6, h7, h8, Φ, hΦi, hz, hv, hm, hone,
      hsm, hval⟩ :=
    Quantum.exists_quantisation_of_values (o := o) hU ε hs (hε _) hu PowerSeries.X_irreducible ht
      hdec (linkValues_of_isPuncturedSurface o hU hn)
      (Span.span_reduced_of_isPuncturedSurface o R s u hU)
      (independent_values_of_isPuncturedSurface o hU hn hgn) mul hmul hassoc (fun x => (hunit x).1)
      (map_eq_zero_of_pow_single_smul_eq_zero hU hgn ε ht0 mul hmul)
  obtain ⟨A, _, _, e₁, C, _, _, f, π, B, he, he1, hf, hf1, hπ, hB, hdiv', hπs, hπk, hπb⟩ :=
    LinearMap.exists_poissonQuotient (t := h) mul (SkeinModule.mk o R s u (Link.empty V)) hassoc
      hunit hdiv mulC br h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨hfree, htf, A, _, _, e₁, fun α β => by rw [← hmul, he], he1, hdiv', C, _, _, π, B, hπs,
    hπk, hπb, ?_⟩
  let _ : Algebra ℂ C := ((algebraMap R C).comp (algebraMap ℂ R)).toAlgebra
  have hsymm : ∀ (r : R), f.symm (algebraMap R C r) =
      r • (LinearMap.range (h • (LinearMap.id : SkeinModule o R s u →ₗ[R] _))).mkQ
        (SkeinModule.mk o R s u (Link.empty V)) := fun r => by
    rw [← mul_one (algebraMap R C r), ← hf1, ← Algebra.smul_def, ← map_smul, f.symm_apply_apply]
  let Φ₂ : C →ₐ[ℂ] DecoratedSpace ι → ℂ :=
    { toFun := fun a => Φ (f.symm a)
      map_one' := by rw [← hf1, f.symm_apply_apply, hone]
      map_mul' := fun a b => by
        rw [show a * b = f (mulC (f.symm a) (f.symm b)) by simp [hf], f.symm_apply_apply, hm]
      map_zero' := by simp
      map_add' := fun a b => by simp
      commutes' := fun z => funext fun x => by
        show Φ (f.symm (algebraMap R C (algebraMap ℂ R z))) x = z
        rw [hsymm, hz, hone]
        simp }
  refine ⟨Φ₂, hΦi.comp f.symm.injective, fun v x => ?_, fun a => hsm _,
    fun L p q k w hL x => ?_, ?_⟩
  · show Φ (f.symm (algebraMap R C (u v).val)) x = _
    rw [hsymm, hv, hone]
    simp
  · show Φ (f.symm (π (e₁ _))) x = _
    rw [hπ, f.symm_apply_apply]
    exact hval L p q k w hL x
  intro oU hoU F E _ _ _ T hT a b Ga Gb _ _ hGa hGb x
  show _ = Φ (f.symm (B.bracket a b)) x
  rw [show B.bracket a b = f (br (f.symm a) (f.symm b)) by rw [← hB]; simp, f.symm_apply_apply]
  obtain ⟨r, hr, hεr⟩ := Poisson.exists_powerSeriesQuotient hs
  have hspan : Submodule.span R (SkeinModule.mk o R s u '' {L | ∃ (p q : ℕ)
      (c : Fin p → ℝ × ℝ → Sbar × ℝ) (a : Fin q → ℝ × ℝ → Sbar × ℝ),
      L.IsCrossingless c a ∧ IsEssentialParam L c a}) = ⊤ :=
    Quantum.span_essential_of_span_reduced (Span.span_reduced_of_isPuncturedSurface o R s u hU)
  rw [Poisson.mondelloBracket_eq_of_isSmooth (o := o) (c := 1 / 4) hU ε (t := PowerSeries.X) hs
    (hε _) hu hdec hspan (Submodule.mkQ_surjective _) ?_ mul hmul h2 hr h3 h5 h6 h8 hΦi hz hv hm
    hone hsm (fun L p q c w h => hval L p q c w h)
    (hasArcDeterminants_of_isPuncturedSurface hU hn ε hs (hε _) hu hdec hspan Φ hz hv
      fun L p q c w h _ => hval L p q c w h)
    hoU T hT (by rw [hεr ε ht]; norm_num) hGa hGb x]
  · ring
  · intro a
    induction a using Submodule.Quotient.induction_on with
    | _ a => exact (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩

end Skein.RogerYang
