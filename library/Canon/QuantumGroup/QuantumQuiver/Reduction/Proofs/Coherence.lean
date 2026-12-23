/-
The sections of the sheaf of algebras on a basic open set are finite over its functions.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.SectionFractions
import Canon.QuantumGroup.QuantumQuiver.Reduction.Proofs.SemiInvariants
import Canon.Lemmas.ShortProofs.QuiverFinite.SemiInvariantGenerators

/-!
# Coherence on the basic open sets

Every section on `D(f)` is one fraction, and finitely many fractions generate all of them over
the degree zero part of `S[f⁻¹]` acting by the structure map.

## Main results

* `ShortProofs.QuiverReduction.exists_isFraction_eq`: every section is a fraction.
* `ShortProofs.QuiverReduction.exists_sections_generators`: the generators.
* `ShortProofs.QuiverReduction.moduleFinite_sections`: finiteness.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReduction

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  [Fintype Q.I₀] {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ}
  (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (ξ : Q.I₀ → ℂˣ) {θ : Q.I₀ → ℤ}

/-- The powers of a classical semi-invariant map to semi-invariants. -/
theorem frobeniusImage_pow_mem {m : ℕ} (f : classicalSemi (d := d) ξ ℓ θ m) (j : ℕ) :
    frobeniusImage hℓ hℓ1 hq ξ θ f ^ j ∈ quantumSemi hℓ hℓ1 hq ξ θ (m * j) := by
  rw [← map_pow]
  exact frobeniusEmbedding_mem_semiInvariants' hℓ hℓ1 hq
    (QuiverSections.pow_semiInvariant _ θ _ f.2 j)

omit [Fintype Q.I₀] in
/-- Semi-invariants of one weight are closed under sums. -/
theorem add_mem_quantumSemi {n : ℕ} {a b : DetLocalizedQuantumQuiverAlgebra q Q d}
    (ha : a ∈ quantumSemi hℓ hℓ1 hq ξ θ n) (hb : b ∈ quantumSemi hℓ hℓ1 hq ξ θ n) :
    a + b ∈ quantumSemi hℓ hℓ1 hq ξ θ n := by
  obtain ⟨a', ha', hea⟩ := ha.1
  obtain ⟨b', hb', heb⟩ := hb.1
  refine ⟨⟨a' + b', Submodule.add_mem _ ha' hb', ?_⟩,
    fun v => ⟨fun μ => ?_, fun p k hk => ⟨?_, ?_⟩⟩⟩
  · convert add_mem hea heb using 1
    abel
  · convert add_mem ((ha.2 v).1 μ) ((hb.2 v).1 μ) using 1
    rw [map_add]
    abel
  · rw [map_add]; exact add_mem ((ha.2 v).2 p k hk).1 ((hb.2 v).2 p k hk).1
  · rw [map_add]; exact add_mem ((ha.2 v).2 p k hk).2 ((hb.2 v).2 p k hk).2

variable (hcen : ∀ z, frobeniusEmbedding Q d hℓ hℓ1 hq z ∈ Subalgebra.center ℂ
    (DetLocalizedQuantumQuiverAlgebra q Q d))

omit [Fintype Q.I₀] in
include hcen in
/-- The sum of two fractions. -/
theorem isFraction_add {m : ℕ} {f : classicalSemi (d := d) ξ ℓ θ m}
    {s t : FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f}
    {r r' : DetLocalizedQuantumQuiverAlgebra q Q d} {k k' : ℕ} (hs : s.IsFraction r k)
    (ht : t.IsFraction r' k') :
    (s + t).IsFraction
      (frobeniusImage hℓ hℓ1 hq ξ θ f ^ k' * r + frobeniusImage hℓ hℓ1 hq ξ θ f ^ k * r')
      (k + k') := by
  set a := frobeniusImage hℓ hℓ1 hq ξ θ f
  have ha : ∀ j x, x * a ^ j = a ^ j * x := fun j x =>
    (Commute.pow_right (Subalgebra.mem_center_iff.1 (hcen _) x) j).eq
  change (s.toEnd _ + t.toEnd _) = _
  rw [hs, ht, fractionClass_eq, fractionClass_eq, fractionClass_eq, ← ha k' r, ← ha k r',
    ← frac_add]
  rfl

include hcen in
/-- **Every section is one fraction.** -/
theorem exists_isFraction_eq {m : ℕ} (f : classicalSemi (d := d) ξ ℓ θ m)
    (s : FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f) :
    ∃ k, ∃ r ∈ quantumSemi hℓ hℓ1 hq ξ θ (m * k), s.IsFraction r k := by
  obtain ⟨s, hs⟩ := s
  induction hs using Algebra.adjoin_induction with
  | mem ψ hψ =>
    obtain ⟨k, r, hr, e⟩ := hψ
    exact ⟨k, r, hr, e⟩
  | algebraMap c =>
    refine ⟨0, frobeniusEmbedding Q d hℓ hℓ1 hq (algebraMap ℂ _ c), ?_, ?_⟩
    · exact frobeniusEmbedding_mem_semiInvariants' hℓ hℓ1 hq
        (GlModuleAlgebra.algebraMap_semiInvariant _ _ θ c)
    · change (algebraMap ℂ (Module.End (CentralLocalization (frobeniusImage hℓ hℓ1 hq ξ θ f))
        (CentralLocalization (frobeniusImage hℓ hℓ1 hq ξ θ f) ⧸
          localizedIdeal (frobeniusImage hℓ hℓ1 hq ξ θ f) (reductionIdeal q ξ))) c)
            (Submodule.Quotient.mk 1) = _
      rw [Module.algebraMap_end_apply]
      rw [AlgHom.commutes, fractionClass_eq, frac_zero, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one]
      rfl
  | add x y hx hy ihx ihy =>
    obtain ⟨k, r, hr, e⟩ := ihx
    obtain ⟨k', r', hr', e'⟩ := ihy
    refine ⟨k + k', _, add_mem_quantumSemi hℓ hℓ1 hq ξ ?_ ?_,
      isFraction_add hℓ hℓ1 hq ξ hcen (s := ⟨x, hx⟩) (t := ⟨y, hy⟩) e e'⟩
    · rw [show m * (k + k') = m * k' + m * k by ring]
      exact mul_mem_semiInvariants (frobeniusImage_pow_mem hℓ hℓ1 hq ξ f k') hr
    · rw [mul_add]
      exact mul_mem_semiInvariants (frobeniusImage_pow_mem hℓ hℓ1 hq ξ f k) hr'
  | mul x y hx hy ihx ihy =>
    obtain ⟨k, r, hr, e⟩ := ihx
    obtain ⟨k', r', hr', e'⟩ := ihy
    refine ⟨k + k', r * r', ?_, isFraction_mul hℓ hℓ1 hq ξ (s := ⟨x, hx⟩) (t := ⟨y, hy⟩) e e'⟩
    rw [mul_add]
    exact mul_mem_semiInvariants hr hr'

omit [Fintype Q.I₀] in
/-- A finite sum of fractions with one denominator. -/
theorem sum_isFraction {m : ℕ} {f : classicalSemi (d := d) ξ ℓ θ m} {ι : Type*} (T : Finset ι)
    {s : ι → FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f}
    {r : ι → DetLocalizedQuantumQuiverAlgebra q Q d} {k : ℕ}
    (h : ∀ i ∈ T, (s i).IsFraction (r i) k) : (∑ i ∈ T, s i).IsFraction (∑ i ∈ T, r i) k := by
  classical
  induction T using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    change (0 : Module.End _ _) _ = _
    rw [fractionClass_eq, frac_eq, map_zero, zero_mul, Submodule.Quotient.mk_zero]
    rfl
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (s a).toEnd _ + (∑ i ∈ T, s i).toEnd _ = _
    rw [h a (Finset.mem_insert_self a T), ih fun i hi => h i (Finset.mem_insert_of_mem hi),
      fractionClass_eq, fractionClass_eq, fractionClass_eq, frac_eq, frac_eq, frac_eq, map_add,
      add_mul]
    rfl

include hcen in
/-- **Finitely many sections generate all over the degree zero part of `S[f⁻¹]`.** -/
theorem exists_sections_generators {m : ℕ} (f : classicalSemi (d := d) ξ ℓ θ m) :
    ∃ (ι : Type) (_ : Fintype ι)
      (s : ι → FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f),
      ∀ t, ∃ c : ι → (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f,
        ∀ φ, IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ → t = ∑ i, φ (c i) * s i := by
  obtain ⟨ι, _, K, r, N, hN, hr, hgen⟩ := QuiverFinite.exists_semiInvariant_generators hℓ hℓ1 hq
    (fun w => isQuantumFrobenius_quantumFrobenius_gl (d w) hℓ hℓ1 hq)
    (fun z a => (Subalgebra.mem_center_iff.1 (hcen z) a).symm) f
  choose s hs using fun i => exists_isFraction hℓ hℓ1 hq ξ f (hr i)
  refine ⟨ι, inferInstance, s, fun t => ?_⟩
  obtain ⟨k, n, hn, hnt⟩ := exists_isFraction_eq hℓ hℓ1 hq ξ hcen f t
  obtain ⟨b, hb, hbn⟩ := hgen k n hn
  let fbar := Ideal.Quotient.mk (reductionFibre ℓ ξ) (f : FramedCoordinateRing ℂ Q d)
  let w : ι → Localization.Away fbar := fun i =>
    IsLocalization.mk' _ (Ideal.Quotient.mk (reductionFibre ℓ ξ) (b i))
      (⟨fbar ^ (k + N - K i), _, rfl⟩ : Submonoid.powers fbar)
  have hw : ∀ i, w i * algebraMap _ (Localization.Away fbar) fbar ^ (k + N - K i) =
      algebraMap _ _ (Ideal.Quotient.mk (reductionFibre ℓ ξ) (b i)) := fun i => by
    rw [← map_pow]
    exact IsLocalization.mk'_spec _ _ _
  refine ⟨fun i => ⟨w i, Algebra.subset_adjoin ⟨k + N - K i, b i, hb i, hw i⟩⟩, fun φ hφ => ?_⟩
  have hprod := sum_isFraction hℓ hℓ1 hq ξ Finset.univ (k := k + N) (s := fun i => φ _ * s i)
    (r := fun i => frobeniusEmbedding Q d hℓ hℓ1 hq (b i) * r i) fun i _ => by
      have e := isFraction_mul hℓ hℓ1 hq ξ (hφ (k + N - K i) (b i)
        ⟨w i, Algebra.subset_adjoin ⟨k + N - K i, b i, hb i, hw i⟩⟩ (hb i) (hw i)) (hs i)
      rwa [Nat.sub_add_cancel (show K i ≤ k + N by have := hN i; omega)] at e
  refine sections_ext hℓ hℓ1 hq ξ (hnt.trans (Eq.trans ?_ hprod.symm))
  rw [fractionClass_eq, fractionClass_eq, ← frac_mul_pow _ n k N, Submodule.Quotient.eq,
    frac_eq, frac_eq, ← sub_mul, ← map_sub, commute_invLoc _ _ |>.pow_left (k + N) |>.symm.eq]
  refine Submodule.smul_mem _ _ (toLoc_mem_localizedIdeal _ ?_)
  convert neg_mem hbn using 1
  rw [neg_sub, Subalgebra.mem_center_iff.1 (hcen _) n |> fun h =>
    (Commute.pow_right h N).eq]

include hcen in
/-- **The sections on `D(f)` are a finite module over the degree zero part of `S[f⁻¹]`**, by
the structure map. -/
theorem moduleFinite_sections {m : ℕ} (f : classicalSemi (d := d) ξ ℓ θ m)
    (φ : (FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f →ₐ[ℂ]
      FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f)
    (hφ : IsFrobeniusSectionsMap hℓ hℓ1 hq ξ f φ)
    (hc : ∀ s r, φ.toRingHom s * r = r * φ.toRingHom s) :
    letI := φ.toRingHom.toAlgebra' hc
    Module.Finite ((FramedCoordinateRing.action Q d).sections (reductionFibre ℓ ξ) θ f)
      (FrobeniusSections (d := d) hℓ hℓ1 hq ξ θ f) := by
  let := φ.toRingHom.toAlgebra' hc
  obtain ⟨ι, _, s, hs⟩ := exists_sections_generators hℓ hℓ1 hq ξ hcen f
  classical
  refine ⟨⟨Finset.univ.image s, eq_top_iff.2 fun t _ => ?_⟩⟩
  obtain ⟨c, hc'⟩ := hs t
  rw [hc' φ hφ]
  exact sum_mem fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span (by simp))

end ShortProofs.QuiverReduction

end
