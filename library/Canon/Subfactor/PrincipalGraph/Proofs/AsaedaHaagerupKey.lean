import Canon.Lemmas.PrincipalGraph.PerronVectors
import Canon.Lemmas.Subfactor.AsaedaHaagerupKeyLemma
import Canon.Subfactor.PrincipalGraph.Proofs.HaagerupKey

/-!
# The key lemma for the Asaeda–Haagerup subfactor, for von Neumann algebras

Let `N ≤ M` be von Neumann algebras on a Hilbert space, `N` a factor, with a trace of `M`, the
expectation of `M` onto `N` that preserves it and a finite quasi-basis with index
`∑ b b⋆ = (5 + √17) / 2`. That `M` is a factor is not assumed.

* `Subfactor.isFactorB_and_isPrincipalGraph_asaedaHaagerup`: if a linear monoidal category with
  finite-dimensional spaces of morphisms and a non-degenerate trace maps fully and faithfully to
  the bimodules over `N`, with an object `m` over the bimodule `M` and an object `s` with
  `s ⊗ s ≅ 𝟙` such that the spaces of morphisms between the tensor words in `m` and `s` have
  the dimensions of `CategoryTheory.AsaedaHaagerupCount.Bounds`, then `M` is a factor and the
  principal graphs of `N` in `M` are the two graphs of the Asaeda–Haagerup pair.
-/

open CategoryTheory MonoidalCategory Limits

universe v' u' u

namespace Subfactor

open CategoryTheory.AsaedaHaagerupCount

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The key lemma for the Asaeda–Haagerup subfactor.** Let `N ≤ M` be von Neumann algebras,
`N` a factor, with a trace `τ` of `M`, the expectation `E₀` of `M` onto `N` that preserves it,
and a finite quasi-basis `b₀` of `M` for `E₀` with `∑ b b⋆ = (5 + √17) / 2`. Let `Φ` be a linear
monoidal full faithful functor to the bimodules over the algebra of `N` from a linear monoidal
category `D` with finite-dimensional spaces of morphisms and a non-degenerate trace on its
endomorphisms, in which an object `m` goes to the bimodule `M`, an object `s` has `s ⊗ s ≅ 𝟙`
and the numbers `Bounds ℂ m s` hold. Then `M` is a factor, and the principal graph and the dual
principal graph of `N` in `M` are the two graphs of the Asaeda–Haagerup pair. -/
theorem isFactorB_and_isPrincipalGraph_asaedaHaagerup (N M : VonNeumannAlgebra H)
    (hNf : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    {E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE₀ : IsExpectation N M E₀)
    (hτE : ∀ x ∈ M, τ (E₀ x) = τ x) {n : ℕ} {b₀ : Fin n → H →L[ℂ] H}
    (hb₀ : IsQuasiBasis M E₀ b₀)
    (hbr₀ : ∑ j, b₀ j * star (b₀ j) =
      (((5 + Real.sqrt 17) / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H))
    {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    (Φ : D ⥤ BimodCatB ℂ ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    [Φ.Monoidal] [Φ.Additive] [Φ.Linear ℂ] [Φ.Full] [Φ.Faithful]
    (hfin : ∀ X Y : D, Module.Finite ℂ (X ⟶ Y))
    (trD : ∀ X : D, (X ⟶ X) →ₗ[ℂ] ℂ)
    (htrD : ∀ (X Y : D) (f : X ⟶ Y) (g : Y ⟶ X), trD X (f ≫ g) = trD Y (g ≫ f))
    (hnd : ∀ (X Y : D) (f : X ⟶ Y), f ≠ 0 → ∃ g : Y ⟶ X, trD X (f ≫ g) ≠ 0)
    (m s : D)
    (hm : Nonempty (Φ.obj m ≅
      inclusionBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)))
    (hss : Nonempty (s ⊗ s ≅ 𝟙_ D)) (hB : Bounds ℂ m s) :
    M.IsFactorB ∧
      IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.asaedaHaagerup ∧
      IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.asaedaHaagerupDual := by
  have hr0 : ((5 + Real.sqrt 17) / 2 : ℝ) ≠ 0 := by
    have := Real.sqrt_nonneg 17
    positivity
  obtain ⟨E, b, bs, tr, hEN, hEl, hEr, hb, hbs, hbr, htr, htrE, htr1, hX⟩ :=
    exists_tracial_data_of_isQuasiBasis N M hNf hτ hE₀ hτE hb₀ hbr₀ hr0
  obtain ⟨hNN, hNT, hTN, hTT⟩ :=
    TensorPowerSucc.isSchurSemisimple_of_forall_isRankedSemisimple hEN b bs hb hbs
      (Complex.ofReal_ne_zero.2 hr0) hbr hX
  have hH : Nontrivial H := nontrivial_of_isTrace hτ
  have hM : Nontrivial ↥M.toSubalgebra :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := H →L[ℂ] H) (congrArg Subtype.val h)⟩⟩
  have hNM : N ≤ M := hE₀.le
  have hc : ∀ z : ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra),
      (∀ a : ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra), a * z = z * a) →
        ∃ c : ℂ, z = c • (1 : ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) := by
    intro z hz
    have hzN : ((z : ↥M.toSubalgebra) : H →L[ℂ] H) ∈ N := z.2
    obtain ⟨c, hc⟩ := hNf _ hzN (VonNeumannAlgebra.mem_commutant_iff.2 fun g hg => by
      have h := hz ⟨⟨g, hNM hg⟩, hg⟩
      exact congrArg (fun w : ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) =>
        ((w : ↥M.toSubalgebra) : H →L[ℂ] H)) h)
    exact ⟨c, Subtype.ext (Subtype.ext hc)⟩
  obtain ⟨hrel, hP, hD⟩ := isPrincipalGraph_asaedaHaagerup_of_functor hEN hEl hEr b bs hb hbs
    hNN hNT hTN hTT hc PointedGraph.asaedaHaagerup_mu_sq hbr tr htr htrE htr1 hX Φ hfin trD htrD hnd m s hm
    hss hB
  refine ⟨fun z hzM hzM' => ?_, hP, hD⟩
  obtain ⟨c, hc⟩ := hrel ⟨z, hzM⟩ fun a _ => Subtype.ext
    (VonNeumannAlgebra.mem_commutant_iff.1 hzM' _ a.2)
  exact ⟨c, congrArg Subtype.val hc⟩

end Subfactor
