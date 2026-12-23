import Canon.Published.QuantumLattice.RegionAction
import Canon.Quantum.Lattice.OnSite.Sanity

/-!
# Tests for on-site actions on the algebras of regions

* The on-site action on the algebra of a region exists and is unique.
* It is the restriction of the on-site action `Quantum.Lattice.IsQuasiLocalAlgebra.IsOnSiteAction` on
  the whole quasi-local algebra, at the sites of any set that contains the region.
* The trivial representation acts trivially.
* The flip of the qubits negates `σ^z` at the site `0` on every region that contains this site, so
  the trivial action is not the one of the flip.
-/

namespace Published.QuantumLattice.RegionActionSanity

open Quantum.Lattice Quantum.Lattice.OnSiteSanity

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {G : Type*} [Group G]
  {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Δ Γ : Set V}
  {τ : G →* (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ)} {β : G → A ≃⋆ₐ[ℂ] A}

/-- An automorphism of the algebra of a region is continuous. -/
theorem continuous_regionAut (e : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ) : Continuous e :=
  have : IsClosed (hι.regionAlgebra Γ : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  (StarAlgEquiv.isometry e).continuous

/-- Two homomorphisms on the algebra of a region that are continuous and agree on the operators of
the finite volumes inside the region are equal. -/
theorem regionHom_ext {φ ψ : hι.regionAlgebra Γ →⋆ₐ[ℂ] A} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ (X : Finset V) (a : VolumeOp (fun _ => n) X) (x : hι.regionAlgebra Γ), (X : Set V) ⊆ Γ →
      (x : A) = ι X a → φ x = ψ x) (x : hι.regionAlgebra Γ) : φ x = ψ x := by
  have hle : hι.regionAlgebra Γ ≤ (StarAlgHom.equalizer φ ψ).map (hι.regionAlgebra Γ).subtype := by
    refine regionAlgebra_le hι ?_ fun X hX a =>
      ⟨⟨ι X a, apply_mem_regionAlgebra hι hX a⟩, h X a _ hX rfl, rfl⟩
    exact (StarSubalgebra.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isClosedMap _
      (isClosed_eq hφ hψ)
  obtain ⟨y, hy, hyx⟩ := hle x.2
  rw [← Subtype.ext hyx]
  exact hy

/-- The on-site action on the algebra of a region is the restriction of the on-site action on the
whole quasi-local algebra at the sites of a set that contains the region. -/
theorem isRegionAction_iff (hβ : hι.IsOnSiteAction U Δ β) (hΓ : Γ ⊆ Δ) :
    IsRegionAction hι U Γ τ ↔ ∀ g x, (τ g x : A) = β g x := by
  classical
  have hval (g : G) (X : Finset V) (a : VolumeOp (fun _ => n) X) (hX : (X : Set V) ⊆ Γ) :
      β g (ι X a) = ι X (productOp (fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ)) * a *
        star (productOp fun _ : X => (U g : Matrix (Fin n) (Fin n) ℂ))) := by
    rw [hβ g X a]
    simp only [hΓ (hX (Subtype.mem _)), if_true]
  constructor
  · intro h g
    refine regionHom_ext (φ := (hι.regionAlgebra Γ).subtype.comp
        (τ g : hι.regionAlgebra Γ →⋆ₐ[ℂ] hι.regionAlgebra Γ))
      (ψ := (β g : A →⋆ₐ[ℂ] A).comp (hι.regionAlgebra Γ).subtype)
      (continuous_subtype_val.comp (continuous_regionAut (τ g)))
      ((continuous_aut (β g)).comp continuous_subtype_val) fun X a x hX hx => ?_
    exact (h g X a x hX hx).trans ((hval g X a hX).symm.trans (congrArg (β g) hx.symm))
  · intro h g X a x hX hx
    rw [h, hx, hval g X a hX]

/-- An on-site action on the whole quasi-local algebra restricts to the algebra of every region. -/
theorem exists_restriction (hβ : hι.IsOnSiteAction U Δ β) (Γ : Set V) :
    ∃ τ : G →* (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ), ∀ g x, (τ g x : A) = β g x := by
  have h1 (a : A) : β 1 a = a :=
    EquivLike.injective (β 1) ((action_mul hβ 1 1 a).symm.trans (by rw [one_mul]))
  have key (g : G) : ∃ e : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ,
      ∀ x, (e x : A) = β g x := by
    let φ : hι.regionAlgebra Γ →⋆ₐ[ℂ] hι.regionAlgebra Γ :=
      ((β g : A →⋆ₐ[ℂ] A).comp (hι.regionAlgebra Γ).subtype).codRestrict _
        fun x => action_mapsTo hβ g Γ x.2
    refine ⟨StarAlgEquiv.ofBijective φ ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x => rfl⟩
    · exact Subtype.ext (EquivLike.injective (β g) (congrArg Subtype.val hxy))
    · refine ⟨⟨β g⁻¹ y, action_mapsTo hβ g⁻¹ Γ y.2⟩, Subtype.ext ?_⟩
      exact (action_mul hβ g g⁻¹ y).symm.trans (by rw [mul_inv_cancel, h1])
  choose e he using key
  refine ⟨MonoidHom.mk' e fun g k => StarAlgEquiv.ext fun x => Subtype.ext ?_, he⟩
  rw [he, action_mul hβ, ← he, ← he]
  rfl

/-- There is exactly one on-site action on the algebra of a region. -/
theorem existsUnique_isRegionAction (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (Γ : Set V) :
    ∃! τ : G →* (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ), IsRegionAction hι U Γ τ := by
  obtain ⟨β, hβ⟩ := exists_action hι U Γ
  obtain ⟨τ, hτ⟩ := exists_restriction hβ Γ
  refine ⟨τ, (isRegionAction_iff hβ subset_rfl).2 hτ, fun τ' h => MonoidHom.ext fun g =>
    StarAlgEquiv.ext fun x => Subtype.ext ?_⟩
  rw [(isRegionAction_iff hβ subset_rfl).1 h, hτ]

/-- The trivial representation acts trivially. -/
theorem isRegionAction_one : IsRegionAction hι (1 : G →* Matrix.unitaryGroup (Fin n) ℂ) Γ 1 :=
  (isRegionAction_iff action_trivial subset_rfl).2 fun _ _ => rfl

/-- The flip of all sites of the qubit chain negates `σ^z` at the site `0` on the algebra of every
region that contains this site. -/
theorem isRegionAction_flip {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (U : ℤˣ →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : (U (-1) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0]) {Γ : Set ℤ} (hΓ : 0 ∈ Γ)
    {τ : ℤˣ →* (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ)} (hτ : IsRegionAction hι U Γ τ)
    (z : hι.regionAlgebra Γ) (hz : (z : A) = ι {0} (one1 !![1, 0; 0, -1])) : τ (-1) z = -z := by
  obtain ⟨β, hβ, hb⟩ := exists_flip hι U hU
  refine Subtype.ext ((hτ (-1) {0} _ z (by simpa using hΓ) hz).trans ?_)
  rw [NegMemClass.coe_neg, hz, ← hb, hβ (-1) {0}]
  have hx : ∀ x : ({0} : Finset ℤ), (x : ℤ) ∈ (({0} : Finset ℤ) : Set ℤ) := fun x => x.2
  simp only [hx, if_true]

/-- The trivial action is not the on-site action of the flip. -/
theorem not_isRegionAction_one {A : Type*} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) (U : ℤˣ →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : (U (-1) : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0]) {Γ : Set ℤ} (hΓ : 0 ∈ Γ) :
    ¬ IsRegionAction hι U Γ 1 := by
  intro h
  have hz := isRegionAction_flip hι U hU hΓ h
    ⟨_, apply_mem_regionAlgebra hι (by simpa using hΓ) (one1 !![1, 0; 0, -1])⟩ rfl
  have h0 : (2 : ℂ) • ι {0} (one1 !![1, 0; 0, -1]) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 (congrArg Subtype.val hz)
  have h1 : one1 !![1, 0; 0, -1] = 0 := hι.injective {0}
    (((smul_eq_zero.1 h0).resolve_left two_ne_zero).trans (map_zero _).symm)
  have h2 := one1_apply !![1, 0; 0, -1] 0 0
  rw [h1, map_zero] at h2
  simp at h2

end Published.QuantumLattice.RegionActionSanity
