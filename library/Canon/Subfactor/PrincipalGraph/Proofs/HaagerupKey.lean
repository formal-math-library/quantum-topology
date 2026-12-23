import Canon.Lemmas.Subfactor.HaagerupKeyLemma
import Canon.Subfactor.Witnesses.AlgebraicData
import Canon.Subfactor.Witnesses.TensorPowerModel
import Canon.Subfactor.Witnesses.SchurSemisimple

/-!
# The key lemma for the Haagerup subfactor, for von Neumann algebras

Let `N ≤ M` be von Neumann algebras on a Hilbert space, `N` a factor, with a trace of `M`, the
expectation of `M` onto `N` that preserves it and a finite quasi-basis whose index `∑ b b⋆` is a
non-zero scalar. That `M` is a factor is not assumed.

* `Subfactor.exists_tracial_data_of_isQuasiBasis`: the expectation, the quasi-basis and the
  trace as maps and elements of the algebra `M`, with the dual basis identities on both sides
  and the ranks of the simple sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M`.
* `Subfactor.exists_algebraic_data_of_isQuasiBasis`: the expectation and the quasi-basis as a
  map and elements of the algebra `M`, with the dual basis identities on both sides, and the
  semisimplicity of the tensor powers `M ⊗_N ⋯ ⊗_N M` as bimodules over `N` or `M` on either
  side.
* `Subfactor.isFactorB_and_isPrincipalGraph_haagerup`: if moreover two bimodules `S`, `Y` over
  `N` satisfy the fusion rules of the Haagerup subfactor with the bimodule `M`, then `M` is a
  factor and the principal graphs of `N` in `M` are the two graphs of the Haagerup pair.
-/

open CategoryTheory MonoidalCategory Limits

universe u

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The algebraic data with its trace and the ranks of the tensor powers, from a trace of `M`,
the expectation onto the factor `N` that preserves it and a finite quasi-basis with scalar index
`r`: the expectation `E`, the quasi-basis `b` with its adjoints `bs` and the trace `tr` as maps
and elements of the algebra `M`, with the dual basis identities on both sides,
`∑ j, b j * bs j = r`, `tr ∘ E = tr`, `tr 1 = 1`, and every tensor power `M ⊗_N ⋯ ⊗_N M` a
semisimple bimodule over `N` whose simple sub-bimodules have positive ranks; `M` need not be a
factor. -/
theorem exists_tracial_data_of_isQuasiBasis (N M : VonNeumannAlgebra H) (hNf : N.IsFactorB)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) {E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE₀ : IsExpectation N M E₀) (hτE : ∀ x ∈ M, τ (E₀ x) = τ x) {n : ℕ}
    {b₀ : Fin n → H →L[ℂ] H} (hb₀ : IsQuasiBasis M E₀ b₀) {r : ℝ}
    (hbr₀ : ∑ j, b₀ j * star (b₀ j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0) :
    ∃ (E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra) (b bs : Fin n → ↥M.toSubalgebra)
      (tr : ↥M.toSubalgebra →ₗ[ℂ] ℂ),
      (∀ x, E x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
      (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (a * x) = a * E x) ∧
      (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (x * a) = E x * a) ∧
      (∀ x, ∑ j, b j * E (bs j * x) = x) ∧ (∀ x, ∑ j, E (x * b j) * bs j = x) ∧
      ∑ j, b j * bs j = (r : ℂ) • (1 : ↥M.toSubalgebra) ∧
      (∀ x y, tr (x * y) = tr (y * x)) ∧ (∀ x, tr (E x) = tr x) ∧ tr 1 = 1 ∧
      ∀ k : ℕ, IsRankedSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) le_rfl
        (TensorPowerSucc.traceRestrict (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) tr)
        (TensorPowerSucc (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k) := by
  have hbM : ∀ j, b₀ j ∈ M := hb₀.1
  have hstar : ∀ x ∈ M, E₀ (star x) = star (E₀ x) := fun x hx => hE₀.map_star hx
  have hEM : ∀ x : ↥M.toSubalgebra, E₀ x ∈ M.toSubalgebra := fun x => hE₀.map_mem' x.2
  let E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra :=
    { toFun := fun x => ⟨E₀ x, hEM x⟩
      map_add' := fun x y => Subtype.ext (hE₀.map_add x.2 y.2)
      map_smul' := fun c x => Subtype.ext (hE₀.map_smul c x.2) }
  let b : Fin n → ↥M.toSubalgebra := fun j => ⟨b₀ j, hbM j⟩
  let bs : Fin n → ↥M.toSubalgebra :=
    fun j => ⟨star (b₀ j), (star_mem (hbM j) : star (b₀ j) ∈ M)⟩
  let tr : ↥M.toSubalgebra →ₗ[ℂ] ℂ :=
    { toFun := fun x => τ x
      map_add' := fun x y => hτ.map_add x.2 y.2
      map_smul' := fun c x => hτ.map_smul c x.2 }
  have hEN : ∀ x, E x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra :=
    fun x => hE₀.map_mem x.2
  have hEl : ∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x,
      E (a * x) = a * E x := fun a ha x => Subtype.ext (hE₀.map_mul_left ha x.2)
  have hEr : ∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x,
      E (x * a) = E x * a := fun a ha x => Subtype.ext (hE₀.map_mul_right x.2 ha)
  have hb : ∀ x, ∑ j, b j * E (bs j * x) = x := fun x => by
    apply Subtype.ext
    simpa [E, b, bs] using hb₀.2 x x.2
  have hbs : ∀ x, ∑ j, E (x * b j) * bs j = x := fun x => by
    apply Subtype.ext
    have h1 := hb₀.2 (star (x : H →L[ℂ] H)) (star_mem x.2)
    have h2 := congrArg star h1
    rw [star_sum, star_star] at h2
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, LinearMap.coe_mk,
      AddHom.coe_mk, E, b, bs]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
    rw [star_mul, ← hstar _ (mul_mem (star_mem (hbM j)) (star_mem x.2)), star_mul, star_star,
      star_star]
  have hbr : ∑ j, b j * bs j = (r : ℂ) • (1 : ↥M.toSubalgebra) := by
    apply Subtype.ext
    simpa [b, bs] using hbr₀
  exact ⟨E, b, bs, tr, hEN, hEl, hEr, hb, hbs, hbr, fun x y => hτ.2.2.1 x x.2 y y.2,
    fun x => hτE x x.2, hτ.2.1, fun k =>
      isRankedSemisimple_tensorPowerSucc (ψ := M.toSubalgebra.val)
        (N' := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) hNf hτ hE₀ hτE hb₀ hbr₀ hr
        Subtype.val_injective (fun _ => Iff.rfl) (fun x hx => ⟨⟨x, hE₀.le hx⟩, rfl⟩)
        hEr hEN b bs hb (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) tr (fun _ => rfl) k⟩

/-- The algebraic data and the semisimplicity of the tensor powers, from a trace of `M`, the
expectation onto the factor `N` that preserves it and a finite quasi-basis with scalar index;
`M` need not be a factor. -/
theorem exists_algebraic_data_of_isQuasiBasis (N M : VonNeumannAlgebra H) (hNf : N.IsFactorB)
    {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ) {E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE₀ : IsExpectation N M E₀) (hτE : ∀ x ∈ M, τ (E₀ x) = τ x) {n : ℕ}
    {b₀ : Fin n → H →L[ℂ] H} (hb₀ : IsQuasiBasis M E₀ b₀) {r : ℝ}
    (hbr₀ : ∑ j, b₀ j * star (b₀ j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0) :
    ∃ (E : ↥M.toSubalgebra →ₗ[ℂ] ↥M.toSubalgebra) (b bs : Fin n → ↥M.toSubalgebra),
      (∀ x, E x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
      (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (a * x) = a * E x) ∧
      (∀ a ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra, ∀ x, E (x * a) = E x * a) ∧
      (∀ x, ∑ j, b j * E (bs j * x) = x) ∧ (∀ x, ∑ j, E (x * b j) * bs j = x) ∧
      TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
      TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊤ ∧
      TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊤
        (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ∧
      TensorPowerSucc.IsSchurSemisimple (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        ⊤ ⊤ := by
  obtain ⟨E, b, bs, tr, hEN, hEl, hEr, hb, hbs, hbr, -, -, -, hX⟩ :=
    exists_tracial_data_of_isQuasiBasis N M hNf hτ hE₀ hτE hb₀ hbr₀ hr
  exact ⟨E, b, bs, hEN, hEl, hEr, hb, hbs,
    TensorPowerSucc.isSchurSemisimple_of_forall_isRankedSemisimple hEN b bs hb hbs
      (Complex.ofReal_ne_zero.2 hr) hbr hX⟩

/-- **The key lemma for the Haagerup subfactor.** Let `N ≤ M` be von Neumann algebras, `N` a
factor, with a trace `τ` of `M`, the expectation `E₀` of `M` onto `N` that preserves it, and a
finite quasi-basis `b₀` of `M` for `E₀` with `∑ b b⋆` a non-zero scalar. Let `S` and `Y` be
bimodules over `N` with `M ≅ N ⊞ Y`, `S ⊗ S ⊗ S ≅ N`, `S ⊗ Y ≅ Y ⊗ S ⊗ S`,
`Y ⊗ Y ≅ N ⊞ Y ⊞ S ⊗ Y ⊞ S ⊗ S ⊗ Y` and `S ≇ N` (all as bimodules over the algebra of `N`,
tensor products over `N`). Then `M` is a factor, and the principal graph and the dual principal
graph of `N` in `M` are the two graphs of the Haagerup pair. -/
theorem isFactorB_and_isPrincipalGraph_haagerup (N M : VonNeumannAlgebra H)
    (hNf : N.IsFactorB) {τ : (H →L[ℂ] H) → ℂ} (hτ : M.IsTrace τ)
    {E₀ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE₀ : IsExpectation N M E₀)
    (hτE : ∀ x ∈ M, τ (E₀ x) = τ x) {n : ℕ} {b₀ : Fin n → H →L[ℂ] H}
    (hb₀ : IsQuasiBasis M E₀ b₀) {r : ℝ}
    (hbr₀ : ∑ j, b₀ j * star (b₀ j) = (r : ℂ) • (1 : H →L[ℂ] H)) (hr : r ≠ 0)
    (S Y : BimodCatB ℂ ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))
    (h1 : Nonempty (inclusionBimodule (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ≅
      𝟙_ (BimodCatB ℂ ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) ⊞ Y))
    (h2 : Nonempty (S ⊗ (S ⊗ S) ≅
      𝟙_ (BimodCatB ℂ ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra))))
    (h3 : Nonempty (S ⊗ Y ≅ Y ⊗ (S ⊗ S)))
    (h4 : Nonempty (Y ⊗ Y ≅
      (𝟙_ (BimodCatB ℂ ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) ⊞ Y) ⊞
        ((S ⊗ Y) ⊞ ((S ⊗ S) ⊗ Y))))
    (h5 : IsEmpty (S ≅ 𝟙_ (BimodCatB ℂ ↥(Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)))) :
    M.IsFactorB ∧
      IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.haagerup ∧
      IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
        PointedGraph.haagerupDual := by
  obtain ⟨E, b, bs, hEN, hEl, hEr, hb, hbs, hNN, hNT, hTN, hTT⟩ :=
    exists_algebraic_data_of_isQuasiBasis N M hNf hτ hE₀ hτE hb₀ hbr₀ hr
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
  obtain ⟨hrel, hP, hD⟩ := isPrincipalGraph_haagerup_of_fusion hEN hEl hEr b bs hb hbs hNN hNT
    hTN hTT hc S Y h1 h2 h3 h4 h5
  refine ⟨fun z hzM hzM' => ?_, hP, hD⟩
  obtain ⟨c, hc⟩ := hrel ⟨z, hzM⟩ fun a _ => Subtype.ext
    (VonNeumannAlgebra.mem_commutant_iff.1 hzM' _ a.2)
  exact ⟨c, congrArg Subtype.val hc⟩

end Subfactor
