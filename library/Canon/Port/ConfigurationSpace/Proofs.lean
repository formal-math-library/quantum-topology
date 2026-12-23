import Canon.Lemmas.ConfigurationSpace.Manifold.PlaneLike
import Canon.Lemmas.ConfigurationSpace.Manifold.Punctured
import Canon.Lemmas.ConfigurationSpace.PlaneMonodromy
import Canon.Port.ConfigurationSpace.Statements
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Fibrations and coverings of configuration spaces: proofs

The manifold is given by local homeomorphisms with open sets of `ℝᵏ`, which make an atlas; the
bundles then come from point motions, the covering from the free action of the permutations, and
asphericity from the tower of forgetful bundles of the plane.
-/

open Function Set

namespace Canon.Port

universe u

/-- The Fadell–Neuwirth bundles and the section.

Route: the bundles are `ConfigurationSpace.isFiberBundle_forget_compl` and
`ConfigurationSpace.isFiberBundle_point_compl`, built from local families of homeomorphisms that
move the remembered points; the section is `ConfigurationSpace.exists_section`, which spreads the
other points on a ray in a chart at a removed point. -/
theorem fadellNeuwirth_fibration_proved {M : Type u} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] {k : ℕ} (hk : 2 ≤ k)
    (hM : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin k)), IsOpen V ∧ Nonempty (U ≃ₜ V))
    {m n r : ℕ} (hr : r ≤ n) (q : Fin m → M) (hq : Injective q) :
    (∀ A : Set M, A ⊆ (range q)ᶜ → A.Finite → A.ncard = r →
      Bundle.IsFiberBundle (TopCat.configurationSpace (Fin (n - r)) ↥(range q ∪ A)ᶜ)
        (fun p : TopCat.configurationSpace (Fin n) ↥(range q)ᶜ =>
          (⟨p.1 ∘ Fin.castLE hr, p.2.comp (Fin.castLE_injective hr)⟩ :
            TopCat.configurationSpace (Fin r) ↥(range q)ᶜ))) ∧
      ∀ hn : 1 < n,
        (∀ a : ↥(range q)ᶜ,
          Bundle.IsFiberBundle (TopCat.configurationSpace (Fin (n - 1)) ↥(range q ∪ {a.1})ᶜ)
            (fun p : TopCat.configurationSpace (Fin n) ↥(range q)ᶜ =>
              p.1 ⟨0, Decidable.byContradiction fun a =>
                fadellNeuwirth_fibration._proof_1 (k := k) (r := r) hn a⟩)) ∧
        (1 ≤ m → ∃ s : ↥(range q)ᶜ → TopCat.configurationSpace (Fin n) ↥(range q)ᶜ,
          Continuous s ∧ ∀ x, (s x).1 ⟨0, Decidable.byContradiction fun a =>
              fadellNeuwirth_fibration._proof_1 (k := k) (r := r) hn a⟩ = x) := by
  obtain ⟨cs⟩ := ConfigurationSpace.exists_chartedSpace_of_local_homeomorph hM
  let := cs
  have hE : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [finrank_euclideanSpace_fin]
    exact hk
  refine ⟨fun A hA hAf hAr => ?_, fun hn => ⟨fun a => ?_, fun hm => ?_⟩⟩
  · have : Finite A := hAf
    let σ : Fin r ≃ A := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hAr]) |>.symm
    let a₀ : TopCat.configurationSpace (Fin r) ↥(range q)ᶜ :=
      ⟨fun i => ⟨σ i, hA (σ i).2⟩, fun i j h =>
        σ.injective (Subtype.ext (congrArg (fun z : ↥(range q)ᶜ => z.1) h))⟩
    have hrange : (range fun i => (a₀.1 i : M)) = A :=
      Set.ext fun x => ⟨fun ⟨i, hi⟩ => hi ▸ (σ i).2, fun hx => ⟨σ.symm ⟨x, hx⟩, by
        show (σ (σ.symm ⟨x, hx⟩)).1 = x
        rw [σ.apply_symm_apply]⟩⟩
    rw [← hrange]
    exact ConfigurationSpace.isFiberBundle_forget_compl (E := EuclideanSpace ℝ (Fin k)) hE
      (finite_range q) (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hr)))
      (fun w i => congrArg w.1 (Fin.ext (by simp))) a₀
  · let e : PUnit.{1} ⊕ Fin (n - 1) ≃ Fin n :=
      ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl _)).trans finSumFinEquiv).trans
        (finCongr (Nat.add_sub_cancel' hn.le))
    have he : e (Sum.inl PUnit.unit) = ⟨0, by omega⟩ := Fin.ext (by simp [e])
    rw [← he]
    exact ConfigurationSpace.isFiberBundle_point_compl (E := EuclideanSpace ℝ (Fin k)) hE
      (finite_range q) e a
  · have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (zero_lt_one.trans hE)
    exact ConfigurationSpace.exists_section (E := EuclideanSpace ℝ (Fin k)) (finite_range q)
      (mem_range_self ⟨0, hm⟩) _

/-- The covering of the unordered by the ordered configurations.

Route: the free action of the permutations makes the covering
(`UnorderedConfigurationSpace.isCoveringMap_mk`); the source is path connected
(`ConfigurationSpace.pathConnectedSpace`); deck transformations, fibres and the permutation of a
loop are `existsUnique_deck`, `card_fibre` and `Braid.exists_planeMonodromy`; injectivity on
fundamental groups is unique lifting of path homotopies. -/
theorem pureBraid_covering_proved {n : ℕ} (hn : 1 ≤ n) :
    let π : C(TopCat.configurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ) :=
      ⟨fun w => Quot.mk _ w, continuous_quot_mk⟩
    let act : Equiv.Perm (Fin n) → TopCat.configurationSpace (Fin n) ℂ →
        TopCat.configurationSpace (Fin n) ℂ :=
      fun g x => ⟨x.1 ∘ ⇑g⁻¹, x.2.comp g⁻¹.injective⟩
    (IsCoveringMap π ∧ ConnectedSpace (TopCat.configurationSpace (Fin n) ℂ)) ∧
      ((∀ g x, π (act g x) = π x) ∧ (∀ x y, π x = π y → ∃ g, act g x = y) ∧
        ∀ h : TopCat.configurationSpace (Fin n) ℂ ≃ₜ TopCat.configurationSpace (Fin n) ℂ,
          (∀ x, π (h x) = π x) → ∃! g, ∀ x, h x = act g x) ∧
      (∀ b, Nat.card ↥(π ⁻¹' {b}) = n.factorial) ∧
      (Injective (FundamentalGroup.map π (Braid.orderedBase n)) ∧
        (FundamentalGroup.map π (Braid.orderedBase n)).range.index = n.factorial) ∧
      ∃ φ : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n) →*
          Equiv.Perm (Fin n),
        Surjective φ ∧
        (∀ j : Fin (n - 1),
          φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Braid.halfTwistLoop j))) =
            Equiv.swap
              ⟨j, Decidable.byContradiction fun a => pureBraid_covering._proof_1 hn j a⟩
              ⟨j + 1, Decidable.byContradiction fun a => pureBraid_covering._proof_2 hn j a⟩) ∧
        φ.ker = (FundamentalGroup.map π (Braid.orderedBase n)).range ∧
        ∀ (γ : Path (Braid.planeBase n) (Braid.planeBase n))
          (y : TopCat.configurationSpace (Fin n) ℂ) (δ : Path (Braid.orderedBase n) y),
          (∀ t, π (δ t) = γ t) → ∀ k, y.1 k = (Braid.orderedBase n).1
            (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) k) := by
  intro π act
  have := ConfigurationSpace.pathConnectedSpace n
  have : PathConnectedSpace (TopCat.configurationSpace (Fin n) ℂ) := this
  obtain ⟨φ, hsurj, hswap, hker, hend, hindex⟩ := Braid.exists_planeMonodromy n
  have cov : IsCoveringMap π := UnorderedConfigurationSpace.isCoveringMap_mk
  refine ⟨⟨cov, inferInstance⟩,
    ⟨fun g x => UnorderedConfigurationSpace.mk_permute g⁻¹ x, fun x y hxy => ?_, fun h hh => ?_⟩,
    fun b => ?_, ⟨cov.injective_path_homotopic_map _ _, hindex⟩, φ, hsurj, hswap, hker,
    fun γ y δ hδ k => ?_⟩
  · obtain ⟨σ, hσ⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1 hxy
    exact ⟨σ⁻¹, Subtype.ext (by show x.1 ∘ ⇑(σ⁻¹)⁻¹ = y.1; rw [inv_inv, hσ])⟩
  · obtain ⟨g, hg, huniq⟩ :=
      UnorderedConfigurationSpace.existsUnique_deck h.continuous fun w => hh w
    refine ⟨g⁻¹, fun x => (hg x).trans (Subtype.ext ?_), fun g' hg' => ?_⟩
    · show x.1 ∘ ⇑g = x.1 ∘ ⇑(g⁻¹)⁻¹
      rw [inv_inv]
    · rw [← huniq g'⁻¹ fun w => hg' w, inv_inv]
  · exact (UnorderedConfigurationSpace.card_fibre (ι := Fin n) (M := ℂ) b).trans
      (by rw [Fintype.card_fin])
  · refine (congrArg (fun z : TopCat.configurationSpace (Fin n) ℂ => z.1 k) δ.target).symm.trans
      (congrFun (hend γ δ.toContinuousMap δ.source hδ) k)

/-- The higher homotopy groups of ordered configurations of a plane are trivial.

Route: transport along the homeomorphism to `ℂ` and the long exact sequences of the forgetful
bundles, as in `ConfigurationSpace.subsingleton_homotopyGroup_of_planeLike`. -/
theorem orderedConfiguration_aspherical_proved {M : Type u} [TopologicalSpace M]
    (hM : Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 2))) {n i : ℕ} (hn : 1 ≤ n) (hi : 2 ≤ i)
    (x : TopCat.configurationSpace (Fin n) M) :
    Subsingleton (HomotopyGroup (Fin i) (TopCat.configurationSpace (Fin n) M) x) := by
  obtain ⟨e⟩ := hM
  have : Nontrivial (Fin i) := Fin.nontrivial_iff_two_le.2 hi
  exact ConfigurationSpace.subsingleton_homotopyGroup_of_planeLike
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.trans e.symm) (Fin i) n x

end Canon.Port
