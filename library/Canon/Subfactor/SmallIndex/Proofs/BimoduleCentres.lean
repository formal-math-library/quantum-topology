import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.Invariance
import Canon.Lemmas.SmallIndexSubfactors.BoxCentres.TensorPowers
import Canon.Lemmas.SmallIndexSubfactors.Foundations.TowerGraphs
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.BaseLevel
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.LevelAction
import Canon.Subfactor.Witnesses.AlgebraicData

/-!
# Centres of the boxes and vertices of the two graphs

The boxes `A 0 (2 k)` and `A 1 (2 k + 1)` of a standard invariant are the algebras of maps of
tensor powers as `N`-`N` and as `M`-`M` bimodules. So the centre of the first has at least as many
dimensions as the principal graph has vertices at the end of walks of length `2 k`, and that of
the second at most as many as the dual principal graph has `M`-`M` vertices.

## Main results

* `SmallIndexSubfactors.card_le_finrank_center_alg`
* `SmallIndexSubfactors.finrank_center_alg_one_le`
-/

open scoped TensorProduct

universe u v x

namespace SmallIndexSubfactors

open Subfactor

variable {𝔄 : Type x} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {G : CommutingSquareLattice 𝔄}
  {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- A box of the standard invariant is the relative commutant in a Jones tower. -/
theorem nonempty_algEquiv_relativeCommutant (hG : IsStandardInvariant N M G)
    (hJ : IsJonesTower N M T e tr) (i j : ℕ) :
    Nonempty (G.alg i j ≃ₐ[ℂ] relativeCommutant (T i) (T j)) := by
  obtain ⟨ψ, hψ, halg, -⟩ := exists_starAlgHom_of_standardInvariant hG hJ
  let f : G.alg i j →ₐ[ℂ] relativeCommutant (T i) (T j) :=
    (ψ.toAlgHom.comp (G.alg i j).subtype.toAlgHom).codRestrict
      (relativeCommutant (T i) (T j)).toSubalgebra
      fun x => halg i j ▸ StarSubalgebra.mem_map.2 ⟨x, x.2, rfl⟩
  refine ⟨AlgEquiv.ofBijective f ⟨fun a b h => Subtype.ext (hψ (congrArg Subtype.val h)),
    fun y => ?_⟩⟩
  have hy : (y : B) ∈ (G.alg i j).map ψ := (halg i j).symm ▸ y.2
  obtain ⟨x, hx, hxy⟩ := StarSubalgebra.mem_map.1 hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- A box of the standard invariant is the algebra of maps of a bimodule. -/
theorem nonempty_algEquiv_end (hG : IsStandardInvariant N M G) (hJ : IsJonesTower N M T e tr)
    {a c r n : ℕ} (hn : a + r = n + 1) (ha : a ≤ 1) (hc : c ≤ 1) {P Q : Subalgebra ℂ (T 1)}
    (hP : ∀ x : T 1, x ∈ P ↔ (x : B) ∈ T c) (hQ : ∀ x : T 1, x ∈ Q ↔ (x : B) ∈ T a) :
    Nonempty (G.alg c (a + 2 * r) ≃ₐ[ℂ]
      Module.End (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (TensorPowerSucc (baseLevel T) n)) := by
  obtain ⟨f⟩ := nonempty_algEquiv_relativeCommutant hG hJ c (a + 2 * r)
  obtain ⟨Φ, -⟩ := exists_levelEquiv hJ hn ha hc hP hQ
  exact ⟨f.trans Φ⟩

/-- **Vertices of the principal graph bound the centre of an even box from below.** -/
theorem card_le_finrank_center_alg (hG : IsStandardInvariant N M G) {V : Type v}
    {Γ : PointedGraph V} (hΓ : N.IsPrincipalGraph M Γ) {n m : ℕ} (f : Fin m → V)
    (hf : Function.Injective f) (hwalk : ∀ i, Γ.walkCount (2 * n + 2) (f i) ≠ 0) :
    m ≤ Module.finrank ℂ (Subalgebra.center ℂ (G.alg 0 (2 * (n + 1)))) := by
  classical
  obtain ⟨B, _, _, _, _, T, e, tr, hJ, -⟩ := id hG.2
  obtain ⟨hN, hM, hNM, hidx, -⟩ := id hΓ
  obtain ⟨-, X, hL, hbase⟩ := (isPrincipalGraph_iff_baseLevel hJ Γ).1 hΓ
  obtain ⟨hPN, hPM, -, -⟩ := isSchurSemisimple_baseLevel hJ
  -- the expectation and its bases, carried to the bottom of the tower
  obtain ⟨-, -, k, -, r, -, -, -, -, -, -, E, b, bs, -, -, -, -, -, hEN, hEl, hEr, hb, hbs, -⟩ :=
    exists_algebraic_data N M hN hM hNM hidx
  obtain ⟨-, -, -, -, -, -, -, -, -, ι, hι, -⟩ := id hJ
  let φ : ↥M.toSubalgebra ≃ₐ[ℂ] T 1 := ι.toAlgEquiv
  let N₀ := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra
  have hφ : ∀ x, φ x ∈ baseLevel T ↔ x ∈ N₀ := fun x => hι x
  have hφs : ∀ y : T 1, y ∈ baseLevel T → φ.symm y ∈ N₀ := fun y hy =>
    (hφ _).1 (by rwa [φ.apply_symm_apply])
  let E' : T 1 →ₗ[ℂ] T 1 := φ.toLinearMap ∘ₗ E ∘ₗ φ.symm.toLinearMap
  have hE : ∀ y, E' y = φ (E (φ.symm y)) := fun y => rfl
  obtain ⟨Φ⟩ := nonempty_algEquiv_end hG hJ (a := 0) (c := 0) (r := n + 1) (n := n)
    (P := baseLevel T) (Q := baseLevel T) (Nat.zero_add _) zero_le_one zero_le_one
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  have := G.alg_finite 0 (0 + 2 * (n + 1))
  have : Module.Finite ℂ (Module.End (↥(baseLevel T) ⊗[ℂ] (↥(baseLevel T))ᵐᵒᵖ)
      (TensorPowerSucc (baseLevel T) n)) := Module.Finite.equiv Φ.toLinearEquiv
  have h := card_le_finrank_center_bimodule (N := baseLevel T) (E := E')
    (fun a ha y => by rw [hE, hE, map_mul, hEl _ (hφs a ha), map_mul, φ.apply_symm_apply])
    (fun a ha y => by rw [hE, hE, map_mul, hEr _ (hφs a ha), map_mul, φ.apply_symm_apply])
    (fun y => (hφ _).2 (hEN _)) (φ ∘ b) (φ ∘ bs)
    (fun y => by
      conv_rhs => rw [← φ.apply_symm_apply y, ← hb (φ.symm y), map_sum]
      simp only [hE, Function.comp_apply, map_mul, φ.symm_apply_apply])
    (fun y => by
      conv_rhs => rw [← φ.apply_symm_apply y, ← hbs (φ.symm y), map_sum]
      simp only [hE, Function.comp_apply, map_mul, φ.symm_apply_apply])
    hPN hPM hL hbase n f hf hwalk
  rwa [← finrank_center_congr Φ, Nat.zero_add] at h

/-- **`M`-`M` vertices of the dual principal graph bound the centre of a box from above.** -/
theorem finrank_center_alg_one_le (hG : IsStandardInvariant N M G) {V : Type v}
    {Γ : PointedGraph V} (hΓ : N.IsDualPrincipalGraph M Γ) (n : ℕ) (s : Finset V)
    (hs : ∀ v ∉ s, ∃ k, Odd k ∧ Γ.walkCount k v ≠ 0) :
    Module.finrank ℂ (Subalgebra.center ℂ (G.alg 1 (1 + 2 * n))) ≤ s.card := by
  classical
  obtain ⟨B, _, _, _, _, T, e, tr, hJ, -⟩ := id hG.2
  obtain ⟨-, X, hL, hbase⟩ := (isDualPrincipalGraph_iff_baseLevel hJ Γ).1 hΓ
  obtain ⟨-, -, -, hPQ⟩ := isSchurSemisimple_baseLevel hJ
  obtain ⟨Φ⟩ := nonempty_algEquiv_end hG hJ (a := 1) (c := 1) (r := n) (n := n) (P := ⊤) (Q := ⊤)
    (Nat.add_comm 1 n) le_rfl le_rfl (fun x => iff_of_true trivial x.2)
    fun x => iff_of_true trivial x.2
  rw [finrank_center_congr Φ]
  exact finrank_center_bimodule_le hPQ hL hbase n s hs

end SmallIndexSubfactors
