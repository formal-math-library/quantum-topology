/-
Quotients PSL(N, q) of mapping class groups from dense representations.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Generation
import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.MasbaumReid.DenseRepresentation
import Canon.Lemmas.Surface.StandardHalfTurnClass
import Canon.Surface.MasbaumReid.Proofs.Dimension
import Canon.Surface.Wajnryb.Proofs.HomeoConjugation
import Canon.Surface.Wajnryb.Proofs.Perfect
import Canon.WRT.SkeinHermitianForm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quotients `PSL(N, q)` of mapping class groups

A mapping class group of genus at least three with dense projective unitary representations in
unbounded dimensions has the quotients of the theorem of Masbaum and Reid.

## Main results

* `Surface.MasbaumReid.exists_infinite_surjective_of_dense`: the reduction to density.
* `Surface.MasbaumReid.exists_orthonormal_basis`: coordinates for a positive form.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Surface.MasbaumReid

/-- A positive Hermitian form on a finite-dimensional space has an orthonormal basis. -/
theorem exists_orthonormal_basis {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (B : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ) (hherm : ∀ v w, B w v = starRingEnd ℂ (B v w))
    (hpos : ∀ v, v ≠ 0 → 0 < (B v v).re) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V,
      ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  let c : InnerProductSpace.Core ℂ V :=
    { inner := fun x y => B y x
      conj_inner_symm := fun x y => (hherm x y).symm
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · exact (hpos x hx).le
      add_left := fun x y z => map_add (B z) x y
      smul_left := fun x y r => (B y).map_smulₛₗ r x
      definite := fun x hx => by
        by_contra hne
        have := hpos x hne
        rw [hx] at this
        simp at this }
  let : NormedAddCommGroup V := c.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  refine ⟨(stdOrthonormalBasis ℂ V).toBasis, fun i j => ?_⟩
  have h := orthonormal_iff_ite.1 (stdOrthonormalBasis ℂ V).orthonormal j i
  simp only [OrthonormalBasis.coe_toBasis]
  exact h.trans (if_congr eq_comm rfl rfl)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- The mapping class groups of a closed oriented surface are finitely generated. -/
theorem fg_mod (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    Group.FG (Mod Sg.orientation (∅ : Set S)) := by
  classical
  obtain ⟨c, hc, htw⟩ := Sg.exists_humphriesSystem hg
  let τ : ℕ → Mod Sg.orientation (∅ : Set S) := fun i =>
    if hi : i ∈ humphriesIndices g then (htw i hi).choose else 1
  have hτ : ∀ i ∈ humphriesIndices g, IsDehnTwist Sg.orientation ∅ (c i) (τ i) := fun i hi => by
    simp only [τ, dif_pos hi]
    exact (htw i hi).choose_spec
  exact Group.fg_iff.2 ⟨_, DehnLickorish.closure_twists_eq_top Sg hg hc hτ,
    (humphriesIndices g).finite_toSet.image τ⟩

/-- **The reduction to density.**  Dense projective unitary representations of the standard
surface in unbounded dimensions give the quotients for every surface of that genus. -/
theorem exists_infinite_surjective_of_dense (hg : 3 ≤ g) (Sg : ClosedOriented S g)
    (h : ∀ M : ℕ, ∃ (n : ℕ) (ρ : Mod (Hyperelliptic.standardClosedOriented g).orientation
        (∅ : Set (standard g)) →*
          Matrix.unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ)),
      M ≤ n ∧ DenseRange ρ) :
    ∃ 𝒩 : Set ℕ, 𝒩.Infinite ∧ ∀ N ∈ 𝒩, 2 ≤ N ∧
      {q : ℕ | q.Prime ∧
        ∃ f : HomeoMod Sg.orientation (∅ : Set S) →*
          Matrix.ProjectiveSpecialLinearGroup (Fin N) (ZMod q),
            Function.Surjective f}.Infinite := by
  let S₀ := Hyperelliptic.standardClosedOriented g
  obtain ⟨D, hD⟩ := Sg.exists_diffeomorph_preserves S₀
  have hpD : Sg.orientation.HomeomorphPreserves S₀.orientation D.toHomeomorph :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => D.mdifferentiable (by simp) x) fun x _ => hD x
  let e : HomeoMod Sg.orientation (∅ : Set S) ≃* Mod S₀.orientation (∅ : Set (standard g)) :=
    (homeoModEquiv hpD).trans
      (MulEquiv.ofBijective (toHomeoMod S₀.orientation) (S₀.bijective_toHomeoMod (by omega))).symm
  refine ⟨{N | 2 ≤ N ∧ _}, Set.infinite_of_forall_exists_gt fun M => ?_, fun N hN => hN⟩
  obtain ⟨n, ρ, hn, hρ⟩ := h (M + 2)
  refine ⟨n, ⟨by omega, ?_⟩, by omega⟩
  refine (_root_.MasbaumReid.infinite_setOf_surjective_psl (by omega) ρ
    (S₀.commutator_mod_eq_top hg) (fg_mod S₀ (by omega)) hρ).mono ?_
  rintro q ⟨hq, f, hf⟩
  exact ⟨hq, f.comp e.toMonoidHom, hf.comp e.surjective⟩

/-- **The quotients from density at every prime level.** -/
theorem exists_infinite_surjective_of_denseLevels (hg : 3 ≤ g) (Sg : ClosedOriented S g)
    (h : ∀ r : ℕ, r.Prime → 5 ≤ r → ∃ (A : ℂˣ)
        (s : WRT.HeegaardSplitting (Hyperelliptic.standardClosedOriented g).orientation g)
        (B : WRT.BHMVSpace s ℂ A →ₗ[ℂ] WRT.BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      IsPrimitiveRoot A (2 * r) ∧ WRT.IsBHMVHermitianForm s r A B ∧
        (∀ v, v ≠ 0 → 0 < (B v v).re) ∧ Module.Finite ℂ (WRT.BHMVSpace s ℂ A) ∧
        ∀ (n : ℕ) (b : Module.Basis (Fin n) ℂ (WRT.BHMVSpace s ℂ A)),
          (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
          ∃ ρ : Mod (Hyperelliptic.standardClosedOriented g).orientation (∅ : Set (standard g)) →*
              Matrix.unitaryGroup (Fin n) ℂ ⧸ Subgroup.center (Matrix.unitaryGroup (Fin n) ℂ),
            DenseRange ρ) :
    ∃ 𝒩 : Set ℕ, 𝒩.Infinite ∧ ∀ N ∈ 𝒩, 2 ≤ N ∧
      {q : ℕ | q.Prime ∧
        ∃ f : HomeoMod Sg.orientation (∅ : Set S) →*
          Matrix.ProjectiveSpecialLinearGroup (Fin N) (ZMod q),
            Function.Surjective f}.Infinite := by
  refine exists_infinite_surjective_of_dense hg Sg fun M => ?_
  obtain ⟨r, hMr, hr⟩ := Nat.exists_infinite_primes (2 * M + 5)
  obtain ⟨A, s, B, hA, hB, hpos, hfin, hρ⟩ := h r hr (by omega)
  obtain ⟨b, hb⟩ := exists_orthonormal_basis B hB.2.1 hpos
  obtain ⟨ρ, hdense⟩ := hρ _ b hb
  obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := hr.odd_of_ne_two (by omega)
  have := (Hyperelliptic.standardClosedOriented g).isOfType.compactSpace
  refine ⟨_, ρ, ?_, hdense⟩
  exact le_trans (by omega) (s.le_finrank_bhmvSpace (by omega) (by omega)
    (IsPrimitiveRoot.coe_units_iff.2 hA))

end Surface.MasbaumReid

end
