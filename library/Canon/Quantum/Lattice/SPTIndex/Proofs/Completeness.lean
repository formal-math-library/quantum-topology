/-
Proof that the index of symmetric split states on spin chains is a complete invariant.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.ConjugationLimit
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Main
import Canon.Lemmas.Quantum.Lattice.ComplementaryIndex
import Canon.Lemmas.Quantum.Lattice.EquivariantChain
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.RepresentationTheory.SameClass
import Canon.Quantum.Lattice.SPTIndex.Statements

/-!
# The index of symmetric split states on spin chains: proof of completeness

States with the same index are related on each half chain by equivariant homogeneity; the two
automorphisms and the two representations are glued along the two half chains. Conversely
asymptotically inner fixed automorphisms commute with the symmetry and keep the index.
-/

open groupCohomology Filter Topology
open scoped InnerProductSpace

universe u

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {G : Type} [Group G] [Finite G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {U : G →* Matrix.unitaryGroup (Fin n) ℂ}
  {β : G → A ≃⋆ₐ[ℂ] A} {Γ : Set ℤ} {ω ω₀ ω₁ : A →ₗ[ℂ] ℂ}

omit [Group G] [Finite G] in
/-- The identity is asymptotically inner in the fixed points. -/
private theorem isAsymptoticallyInnerFixed_refl :
    hι.IsAsymptoticallyInnerFixed Γ β (StarAlgEquiv.refl ℂ (hι.regionAlgebra Γ)) :=
  ⟨fun _ => 1, continuousOn_const, rfl,
    fun _ _ => ⟨one_mem _, one_mem _, fun g => map_one _⟩, fun a => by simp⟩

omit [Group G] [Finite G] in
/-- An asymptotically inner fixed automorphism commutes with the symmetry. -/
private theorem apply_of_isAsymptoticallyInnerFixed
    {Ξ : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ}
    (hΞ : hι.IsAsymptoticallyInnerFixed Γ β Ξ) (g : G) (a b : hι.regionAlgebra Γ)
    (hab : (b : A) = β g a) : (Ξ b : A) = β g (Ξ a) := by
  obtain ⟨w, -, -, hw, hlim⟩ := hΞ
  have hc : Continuous (β g) := AddMonoidHomClass.continuous_of_bound (β g) 1 fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le (β g : A →⋆ₐ[ℂ] A) a
  refine tendsto_nhds_unique (hlim b) (((hc.tendsto _).comp (hlim a)).congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Function.comp_apply, map_mul, map_star, (hw t ht).2.2 g, hab]

omit [Finite G] in
/-- The implementers of the index carry over to a state quasi-equivalent to the first composed
with an automorphism acting on the region by an asymptotically inner fixed one. -/
theorem isSymmetryIndex_of_areQuasiEquivalent (hω₀ : CStarAlgebra.IsPureState ω₀)
    (hω₁ : CStarAlgebra.IsPureState ω₁) (hs₀ : hι.IsSplit Γ ω₀) (hs₁ : hι.IsSplit Γ ω₁)
    {ΞR : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ} {Ξ : A ≃⋆ₐ[ℂ] A}
    (hΞR : hι.IsAsymptoticallyInnerFixed Γ β ΞR)
    (hΞ : ∀ a : hι.regionAlgebra Γ, Ξ a = (ΞR a : A))
    (heq : LinearMap.AreQuasiEquivalent ω₁ (ω₀.comp Ξ.toAlgEquiv.toLinearMap))
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (hκ : hι.IsSymmetryIndex Γ β ω₀ κ) :
    hι.IsSymmetryIndex Γ β ω₁ κ := by
  obtain ⟨H₁, _, _, _, π₁, Ω₁, L, _, _, _, σ, Θ, hπ₁, hσ, he⟩ := heq
  obtain ⟨H₀, _, _, _, π₀, Ω₀, hπ₀⟩ := IsSplit.exists_isGNSTriple_of_isState hω₀.1
  obtain ⟨L₀, _, _, _, σ₀, Θ₀, K, _, _, _, ρ, w, hσ₀, hρ, hρσ₀, hw, hwκ⟩ := hκ
  obtain ⟨L₁, _, _, _, σ₁, Θ₁, hσ₁⟩ := StarAlgHom.exists_isGNSTriple_of_vector
    (π₁.comp (hι.regionAlgebra Γ).subtype) Ω₁ (hι.restrictRegion Γ ω₁)
    fun b => hπ₁.inner_apply (b : A)
  obtain ⟨F, hF⟩ := ((hω₀.isIrreducibleRep hπ₀).comp_starAlgEquiv Ξ).exists_starAlgEquiv
    (hω₁.isIrreducibleRep hπ₁) (((hπ₀.comp_starAlgEquiv Ξ).isQuasiEquivalent hσ).trans he.symm)
  have hres : ((π₀.comp (Ξ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Γ).subtype).IsQuasiEquivalent
      (π₁.comp (hι.regionAlgebra Γ).subtype) :=
    StarAlgHom.isQuasiEquivalent_of_starAlgEquiv F fun b => hF b
  have hcomp : (π₀.comp (hι.regionAlgebra Γ).subtype).comp
      (ΞR : hι.regionAlgebra Γ →⋆ₐ[ℂ] hι.regionAlgebra Γ) =
      (π₀.comp (Ξ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Γ).subtype :=
    StarAlgHom.ext fun a => congrArg π₀ (hΞ a).symm
  refine ⟨L₁, inferInstance, inferInstance, inferInstance, σ₁, Θ₁, K, inferInstance,
    inferInstance, inferInstance, ρ.comp (ΞR : hι.regionAlgebra Γ →⋆ₐ[ℂ] hι.regionAlgebra Γ), w,
    hσ₁, hρ.comp_starAlgEquiv ΞR, ?_, fun g a b hab => ?_, hwκ⟩
  · have h1 := (hρσ₀.trans
      (IsSplit.isQuasiEquivalent_restrict hs₀ hω₀ hπ₀ hσ₀).symm).comp_starAlgEquiv ΞR
    rw [hcomp] at h1
    exact (h1.trans hres).trans (IsSplit.isQuasiEquivalent_restrict hs₁ hω₁ hπ₁ hσ₁)
  · exact hw g (ΞR a) (ΞR b) (apply_of_isAsymptoticallyInnerFixed hΞR g a b hab)

/-- States with one index on an enumerated region have, in irreducible representations
quasi-equivalent to the restrictions of their GNS representations, vector functionals related by
an asymptotically inner fixed automorphism. -/
private theorem exists_homogeneous (hn : 2 ≤ n) (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hβ : hι.IsOnSiteAction U Set.univ β)
    (hU : ∀ g : G, g ≠ 1 → ∀ z : ℂ,
      (U g : Matrix (Fin n) (Fin n) ℂ) ≠ z • (1 : Matrix (Fin n) (Fin n) ℂ))
    (e : ℕ ↪ ℤ) (he : Set.range e = Γ)
    (hω₀ : CStarAlgebra.IsPureState ω₀) (hω₁ : CStarAlgebra.IsPureState ω₁)
    (hs₀ : hι.IsSplit Γ ω₀) (hs₁ : hι.IsSplit Γ ω₁)
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (hκ₀ : hι.IsSymmetryIndex Γ β ω₀ κ)
    (hκ₁ : hι.IsSymmetryIndex Γ β ω₁ κ)
    {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    {π₀ : A →⋆ₐ[ℂ] (H₀ →L[ℂ] H₀)} {Ω₀ : H₀} (hπ₀ : π₀.IsGNSTriple ω₀ Ω₀)
    {H₁ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {π₁ : A →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} {Ω₁ : H₁} (hπ₁ : π₁.IsGNSTriple ω₁ Ω₁) :
    ∃ (Ξ : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ) (w : ℝ → unitary A),
      Continuous (fun t => (w t : A)) ∧ w 0 = 1 ∧ (∀ t, (w t : A) ∈ hι.regionAlgebra Γ) ∧
      (∀ t g, β g (w t) = w t) ∧
      (∀ a : hι.regionAlgebra Γ,
        Tendsto (fun t => (w t : A) * a * star (w t : A)) atTop (𝓝 (Ξ a : A))) ∧
      ∃ (K₀ : Type u) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀)
        (_ : CompleteSpace K₀) (ρ₀ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀))
        (K₁ : Type u) (_ : NormedAddCommGroup K₁) (_ : InnerProductSpace ℂ K₁)
        (_ : CompleteSpace K₁) (ρ₁ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K₁ →L[ℂ] K₁)) (k₀ : K₀) (k₁ : K₁),
        ρ₀.IsIrreducibleRep ∧
        ρ₀.IsQuasiEquivalent (π₀.comp (hι.regionAlgebra Γ).subtype) ∧
        ρ₁.IsIrreducibleRep ∧
        ρ₁.IsQuasiEquivalent (π₁.comp (hι.regionAlgebra Γ).subtype) ∧
        k₀ ≠ 0 ∧ ∀ a, ⟪k₀, ρ₀ (Ξ a) k₀⟫_ℂ = ⟪k₁, ρ₁ a k₁⟫_ℂ := by
  let _ := hι.regionCStarAlgebra Γ
  obtain ⟨L₀, _, _, _, σ₀, Θ₀, K₀, _, _, _, ρ₀, u₀, hσ₀, hρ₀, hρσ₀, hu₀, hu₀κ⟩ := hκ₀
  obtain ⟨L₁, _, _, _, σ₁, Θ₁, K₁, _, _, _, ρ₁, u₁, hσ₁, hρ₁, hρσ₁, hu₁, hu₁κ⟩ := hκ₁
  obtain ⟨c, v₁, hv₁, hc₀, hc₁⟩ := hu₀κ.exists_same_cocycle hu₁κ
  have h₀ : CStarAlgebra.IsCovariantPair (hβ.restrictAut Γ) (fun g h => (c g h : ℂ)) ρ₀ u₀ :=
    ⟨fun g b => hu₀ g b _ rfl, hc₀, fun g h => Circle.norm_coe _⟩
  have h₁ : CStarAlgebra.IsCovariantPair (hβ.restrictAut Γ) (fun g h => (c g h : ℂ)) ρ₁ v₁ := by
    refine ⟨fun g b => ?_, hc₁, fun g h => Circle.norm_coe _⟩
    obtain ⟨z, hz⟩ := hv₁ g
    rw [hu₁ g b _ rfl, hz, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      RCLike.star_def, Complex.mul_conj', Circle.norm_coe]
    simp
  have := hρ₀.1
  have := hρ₁.1
  obtain ⟨Ξ, w, hwc, hw0, hwu, hwβ, hlim, k₀, k₁, hk₁, hk⟩ :=
    (isEquivariantMatrixChain_prefix hn hι hβ hU e he).exists_asymptoticallyInner_homogeneous
      h₀ h₁ hρ₀ hρ₁ (hι.injective_of_nontrivial ρ₀) (hι.injective_of_nontrivial ρ₁)
  refine ⟨Ξ, fun t => ⟨(w t : A), Unitary.map_mem (hι.regionAlgebra Γ).subtype (hwu t)⟩,
    (continuous_subtype_val.comp hwc : Continuous (Subtype.val ∘ w)),
    Subtype.ext (show (w 0 : A) = 1 from congrArg Subtype.val hw0), fun t => (w t).2,
    fun t g => congrArg Subtype.val (hwβ t g),
    fun a => (continuous_subtype_val.tendsto _).comp (hlim a),
    K₀, inferInstance, inferInstance, inferInstance, ρ₀, K₁, inferInstance, inferInstance,
    inferInstance, ρ₁, k₀, k₁, hρ₀,
    hρσ₀.trans (IsSplit.isQuasiEquivalent_restrict hs₀ hω₀ hπ₀ hσ₀).symm, hρ₁,
    hρσ₁.trans (IsSplit.isQuasiEquivalent_restrict hs₁ hω₁ hπ₁ hσ₁).symm, fun h0 => ?_, hk⟩
  exact hk₁ (by simpa [h0] using (hk 1).symm)

/-- States with one index on a region are related by asymptotically inner fixed automorphisms of
the region and of its complement, both enumerated. -/
private theorem exists_automorphisms_of_isSymmetryIndex (hn : 2 ≤ n)
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (hβ : hι.IsOnSiteAction U Set.univ β)
    (hU : ∀ g : G, g ≠ 1 → ∀ z : ℂ,
      (U g : Matrix (Fin n) (Fin n) ℂ) ≠ z • (1 : Matrix (Fin n) (Fin n) ℂ))
    {Γ' : Set ℤ} (hΓ : Γᶜ = Γ') (e e' : ℕ ↪ ℤ) (he : Set.range e = Γ) (he' : Set.range e' = Γ')
    (hω₀ : CStarAlgebra.IsPureState ω₀) (hω₁ : CStarAlgebra.IsPureState ω₁)
    (hinv₀ : ∀ g a, ω₀ (β g a) = ω₀ a) (hinv₁ : ∀ g a, ω₁ (β g a) = ω₁ a)
    (hs₀ : hι.IsSplit Γ ω₀) (hs₁ : hι.IsSplit Γ ω₁)
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (hκ₀ : hι.IsSymmetryIndex Γ β ω₀ κ)
    (hκ₁ : hι.IsSymmetryIndex Γ β ω₁ κ) :
    ∃ (ΞL : hι.regionAlgebra Γ' ≃⋆ₐ[ℂ] hι.regionAlgebra Γ')
      (ΞR : hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ) (Ξ : A ≃⋆ₐ[ℂ] A),
      hι.IsAsymptoticallyInnerFixed Γ' β ΞL ∧ hι.IsAsymptoticallyInnerFixed Γ β ΞR ∧
      (∀ a : hι.regionAlgebra Γ', Ξ a = (ΞL a : A)) ∧
      (∀ a : hι.regionAlgebra Γ, Ξ a = (ΞR a : A)) ∧
      LinearMap.AreQuasiEquivalent ω₁ (ω₀.comp Ξ.toAlgEquiv.toLinearMap) := by
  subst hΓ
  have him : ∀ Δ g, β g '' (hι.regionAlgebra Δ : Set A) = hι.regionAlgebra Δ :=
    fun Δ g => hβ.image_regionAlgebra g Δ
  obtain ⟨κ', hκ₀', -⟩ := existsUnique_isSymmetryIndex (him Γᶜ)
    (fun g h a _ => hβ.apply_apply g h a) hω₀ hinv₀ hs₀.compl
  obtain ⟨κ'', hκ₁', -⟩ := existsUnique_isSymmetryIndex (him Γᶜ)
    (fun g h a _ => hβ.apply_apply g h a) hω₁ hinv₁ hs₁.compl
  obtain rfl : κ'' = κ' :=
    (hκ₁.eq_neg_of_compl hω₁ hinv₁ hs₁ hβ.apply_apply (him Γ) (him Γᶜ) hκ₁').trans
      (hκ₀.eq_neg_of_compl hω₀ hinv₀ hs₀ hβ.apply_apply (him Γ) (him Γᶜ) hκ₀').symm
  obtain ⟨H₀, _, _, _, π₀, Ω₀, hπ₀⟩ := IsSplit.exists_isGNSTriple_of_isState hω₀.1
  obtain ⟨H₁, _, _, _, π₁, Ω₁, hπ₁⟩ := IsSplit.exists_isGNSTriple_of_isState hω₁.1
  obtain ⟨ΞR, wR, hRc, hR0, hRm, hRβ, hRlim, K₀, _, _, _, ρ₀, K₁, _, _, _, ρ₁, k₀, k₁, hρ₀, heρ₀,
    hρ₁, heρ₁, hk₀, hk⟩ :=
    exists_homogeneous hn hι hβ hU e he hω₀ hω₁ hs₀ hs₁ hκ₀ hκ₁ hπ₀ hπ₁
  obtain ⟨ΞL, wL, hLc, hL0, hLm, hLβ, hLlim, M₀, _, _, _, τ₀, M₁, _, _, _, τ₁, m₀, m₁, hτ₀, heτ₀,
    hτ₁, heτ₁, hm₀, hm⟩ :=
    exists_homogeneous hn hι hβ hU e' he' hω₀ hω₁ hs₀.compl hs₁.compl hκ₀' hκ₁' hπ₀ hπ₁
  -- the automorphism of the whole algebra
  let w : ℝ → unitary A := fun t => wR t * wL t
  have hstar : ∀ (Δ : Set ℤ) {x : A}, x ∈ hι.regionAlgebra Δ → star x ∈ hι.regionAlgebra Δ :=
    fun Δ x hx => star_mem hx
  have hwR : ∀ a : hι.regionAlgebra Γ,
      Tendsto (fun t => (w t : A) * a * star (w t : A)) atTop (𝓝 (ΞR a : A)) := fun a => by
    refine (hRlim a).congr fun t => ?_
    have h1 : Commute (wL t : A) a :=
      hι.commute_of_mem_regionAlgebra disjoint_compl_left (hLm t) a.2
    simp only [w, Submonoid.coe_mul, star_mul]
    rw [mul_assoc (wR t : A) (wL t : A), h1.eq]
    simp only [mul_assoc]
    rw [← mul_assoc (wL t : A) (star (wL t : A)), Unitary.mul_star_self_of_mem (wL t).2, one_mul]
  have hwL : ∀ a : hι.regionAlgebra Γᶜ,
      Tendsto (fun t => (w t : A) * a * star (w t : A)) atTop (𝓝 (ΞL a : A)) := fun a => by
    refine (hLlim a).congr fun t => ?_
    have h1 : Commute (wR t : A) (wL t) :=
      hι.commute_of_mem_regionAlgebra disjoint_compl_right (hRm t) (hLm t)
    have h2 : Commute (wR t : A) ((wL t : A) * a * star (wL t : A)) :=
      hι.commute_of_mem_regionAlgebra disjoint_compl_right (hRm t)
        (mul_mem (mul_mem (hLm t) a.2) (hstar _ (hLm t)))
    simp only [w, Submonoid.coe_mul, star_mul]
    rw [show (wR t : A) * (wL t : A) * a * (star (wL t : A) * star (wR t : A)) =
      (wR t : A) * ((wL t : A) * a * star (wL t : A)) * star (wR t : A) by simp only [mul_assoc],
      h2.eq, mul_assoc _ (wR t : A), Unitary.mul_star_self_of_mem (wR t).2, mul_one]
  obtain ⟨Ξ, hΞ⟩ := CStarAlgebra.exists_starAlgEquiv_of_tendsto_conj (l := atTop) w
    ((hι.regionAlgebra Γ : Set A) ∪ hι.regionAlgebra Γᶜ)
    (fun C hC h => hι.eq_top_of_regionAlgebra_le hC (fun x hx => h (Or.inl hx))
      fun x hx => h (Or.inr hx))
    (by rintro x (hx | hx)
        · exact ⟨_, hwR ⟨x, hx⟩⟩
        · exact ⟨_, hwL ⟨x, hx⟩⟩)
    (by rintro y (hy | hy)
        · exact ⟨ΞR.symm ⟨y, hy⟩, by simpa using hwR (ΞR.symm ⟨y, hy⟩)⟩
        · exact ⟨ΞL.symm ⟨y, hy⟩, by simpa using hwL (ΞL.symm ⟨y, hy⟩)⟩)
  have hΞR : ∀ a : hι.regionAlgebra Γ, Ξ a = (ΞR a : A) :=
    fun a => tendsto_nhds_unique (hΞ a) (hwR a)
  have hΞL : ∀ a : hι.regionAlgebra Γᶜ, Ξ a = (ΞL a : A) :=
    fun a => tendsto_nhds_unique (hΞ a) (hwL a)
  refine ⟨ΞL, ΞR, Ξ,
    ⟨fun t => (wL t : A), hLc.continuousOn, congrArg Subtype.val hL0,
      fun t _ => ⟨hLm t, (wL t).2, hLβ t⟩, hLlim⟩,
    ⟨fun t => (wR t : A), hRc.continuousOn, congrArg Subtype.val hR0,
      fun t _ => ⟨hRm t, (wR t).2, hRβ t⟩, hRlim⟩, hΞL, hΞR, ?_⟩
  -- the two representations
  have hcR : (π₀.comp (hι.regionAlgebra Γ).subtype).comp
      (ΞR : hι.regionAlgebra Γ →⋆ₐ[ℂ] hι.regionAlgebra Γ) =
      (π₀.comp (Ξ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Γ).subtype :=
    StarAlgHom.ext fun a => congrArg π₀ (hΞR a).symm
  have hcL : (π₀.comp (hι.regionAlgebra Γᶜ).subtype).comp
      (ΞL : hι.regionAlgebra Γᶜ →⋆ₐ[ℂ] hι.regionAlgebra Γᶜ) =
      (π₀.comp (Ξ : A →⋆ₐ[ℂ] A)).comp (hι.regionAlgebra Γᶜ).subtype :=
    StarAlgHom.ext fun a => congrArg π₀ (hΞL a).symm
  have hRe := heρ₀.comp_starAlgEquiv ΞR
  have hLe := heτ₀.comp_starAlgEquiv ΞL
  rw [hcR] at hRe
  rw [hcL] at hLe
  refine ⟨H₁, inferInstance, inferInstance, inferInstance, π₁, Ω₁, H₀, inferInstance, inferInstance,
    inferInstance, π₀.comp (Ξ : A →⋆ₐ[ℂ] A), Ω₀, hπ₁, hπ₀.comp_starAlgEquiv Ξ,
    StarAlgHom.IsQuasiEquivalent.symm ?_⟩
  exact isQuasiEquivalent_of_regions ((hω₀.isIrreducibleRep hπ₀).comp_starAlgEquiv Ξ)
    (hρ₀.comp_starAlgEquiv ΞR) hRe (hτ₀.comp_starAlgEquiv ΞL) hLe (hω₁.isIrreducibleRep hπ₁)
    hρ₁ heρ₁ hτ₁ heτ₁ hk₀ hk hm₀ hm

omit [Group G] [Finite G] in
/-- On a chain with one level per site all states are equal. -/
private theorem eq_of_one {κ : ∀ X : Finset ℤ, VolumeOp (fun _ => 1) X →⋆ₐ[ℂ] A}
    (hκ : IsQuasiLocalAlgebra (fun _ => 1) κ)
    (h₀ : CStarAlgebra.IsState ω₀) (h₁ : CStarAlgebra.IsState ω₁) : ω₀ = ω₁ := by
  obtain ⟨L₀, _, _, _, π₀, Ω₀, hπ₀⟩ := IsSplit.exists_isGNSTriple_of_isState h₀
  obtain ⟨L₁, _, _, _, π₁, Ω₁, hπ₁⟩ := IsSplit.exists_isGNSTriple_of_isState h₁
  refine LinearMap.ext fun x => ?_
  have hc : ∀ {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
      (f : A →⋆ₐ[ℂ] (L →L[ℂ] L)) (z : L), Continuous fun x => ⟪z, f x z⟫_ℂ := fun f z =>
    continuous_const.inner ((ContinuousLinearMap.apply ℂ _ z).continuous.comp
      (AddMonoidHomClass.continuous_of_bound f 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le f a))
  rw [← hπ₀.inner_apply, ← hπ₁.inner_apply]
  refine closure_minimal ?_ (isClosed_eq (hc π₀ Ω₀) (hc π₁ Ω₁)) (hκ.dense x)
  refine Set.iUnion_subset fun X => ?_
  rintro _ ⟨a, rfl⟩
  show ⟪Ω₀, π₀ (κ X a) Ω₀⟫_ℂ = ⟪Ω₁, π₁ (κ X a) Ω₁⟫_ℂ
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, a = c • 1 := ⟨opMatrix a default default, by
    conv_lhs => rw [eq_sum_opMatrix_smul_matrixUnit a]
    rw [← sum_matrixUnit_self (d := fun _ => 1) X, Fintype.sum_unique, Fintype.sum_unique,
      Fintype.sum_unique]⟩
  rw [map_smul, map_one, hπ₀.inner_apply, hπ₁.inner_apply, map_smul, map_smul, h₀.apply_one,
    h₁.apply_one]

/-- **The index is a complete invariant.**

Route: a pure split state gives a factor of type I on the half chain (Matsui, Proposition 2.2;
Takesaki, Theorem V.1.31) by `IsSplit.isTypeI_generatedVonNeumannAlgebra`, hence exactly one index
(`existsUnique_isSymmetryIndex`). Both proofs reduce the equivalence to a homogeneity of pure states
on the half chains with paths of fixed unitaries, after Powers, Bratteli and Kishimoto–Ozawa–Sakai;
here it is `CStarAlgebra.IsEquivariantMatrixChain.exists_asymptoticallyInner_homogeneous`, and
`isEquivariantMatrixChain_prefix` supplies the chains, its almost invariant-free projections using
that no `U g`, `g ≠ 1`, is scalar. The left index is opposite to the right one
(`IsSymmetryIndex.eq_neg_of_compl`), by multiplying the two implementers in the GNS representation
in place of a tensor decomposition of it; the two sides are glued by
`CStarAlgebra.exists_starAlgEquiv_of_tendsto_conj` and `isQuasiEquivalent_of_regions`. Conversely,
asymptotically inner fixed automorphisms commute with the symmetry, so the implementers carry over.
Departures: no twisted crossed products, so neither their simplicity (Elliott, Theorem 3.2) nor the
decomposition of projective representations (Simon) is used; the lemmas of Futamura, Kataoka and
Kishimoto and of Kishimoto, Ozawa and Sakai are replaced by intertwining the covariant
representations along a chain of matrix algebras with Kadison transitivity
(`StarAlgHom.IsIrreducibleRep.exists_isSelfAdjoint_apply_eq`). -/
theorem isSymmetryIndex_eq_iff_quasiEquivalent_proved (hn : 1 ≤ n)
    (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (U : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (hU : ∀ g : G, g ≠ 1 → ∀ z : ℂ,
      (U g : Matrix (Fin n) (Fin n) ℂ) ≠ z • (1 : Matrix (Fin n) (Fin n) ℂ)) :
    (∃! β, hι.IsOnSiteAction U Set.univ β) ∧
    ∀ β, hι.IsOnSiteAction U Set.univ β →
    (∀ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω → (∀ g a, ω (β g a) = ω a) →
      hι.IsSplit (Set.Ici 0) ω →
      (∃! κ, hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H)
        (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ρ : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (K →L[ℂ] K)),
        π.IsGNSTriple (hι.restrictRegion (Set.Ici 0) ω) Ω → ρ.IsIrreducibleRep →
        ρ.IsQuasiEquivalent π →
        (∃ w, hι.Implements (Set.Ici 0) β ρ w) ∧
        (∀ w w', hι.Implements (Set.Ici 0) β ρ w → hι.Implements (Set.Ici 0) β ρ w' →
          ∀ g, ∃ z : Circle, (w' g : K →L[ℂ] K) = (z : ℂ) • (w g : K →L[ℂ] K)) ∧
        ∀ w, hι.Implements (Set.Ici 0) β ρ w →
          ∃ κ, Representation.HasProjectiveClass w κ ∧ hι.IsSymmetryIndex (Set.Ici 0) β ω κ) ∧
    ∀ ω₀ ω₁ : A →ₗ[ℂ] ℂ, CStarAlgebra.IsPureState ω₀ → CStarAlgebra.IsPureState ω₁ →
      (∀ g a, ω₀ (β g a) = ω₀ a) → (∀ g a, ω₁ (β g a) = ω₁ a) →
      hι.IsSplit (Set.Ici 0) ω₀ → hι.IsSplit (Set.Ici 0) ω₁ →
      ((∃ κ, hι.IsSymmetryIndex (Set.Ici 0) β ω₀ κ ∧ hι.IsSymmetryIndex (Set.Ici 0) β ω₁ κ) ↔
        ∃ (ΞL : hι.regionAlgebra (Set.Iio 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Set.Iio 0))
          (ΞR : hι.regionAlgebra (Set.Ici 0) ≃⋆ₐ[ℂ] hι.regionAlgebra (Set.Ici 0))
          (Ξ : A ≃⋆ₐ[ℂ] A),
          hι.IsAsymptoticallyInnerFixed (Set.Iio 0) β ΞL ∧
          hι.IsAsymptoticallyInnerFixed (Set.Ici 0) β ΞR ∧
          (∀ a : hι.regionAlgebra (Set.Iio 0), Ξ a = (ΞL a : A)) ∧
          (∀ a : hι.regionAlgebra (Set.Ici 0), Ξ a = (ΞR a : A)) ∧
          LinearMap.AreQuasiEquivalent ω₁ (ω₀.comp Ξ.toAlgEquiv.toLinearMap)) := by
  refine ⟨hι.existsUnique_isOnSiteAction U Set.univ, fun β hβ => ?_⟩
  have him : ∀ Δ g, β g '' (hι.regionAlgebra Δ : Set A) = hι.regionAlgebra Δ :=
    fun Δ g => hβ.image_regionAlgebra g Δ
  refine ⟨fun ω hω hinv hs => ⟨existsUnique_isSymmetryIndex (him _)
      (fun g h a _ => hβ.apply_apply g h a) hω hinv hs, fun H _ _ _ π Ω K _ _ _ ρ hπ hρ he =>
      ⟨exists_implements (him _) hinv hπ hρ he,
        fun w w' hw hw' g => Implements.exists_circle_smul (him _) hρ hw hw' g, fun w hw => by
          have := hρ.1
          obtain ⟨κ, hκ⟩ := Representation.HasProjectiveClass.exists_class w fun g h =>
            Implements.exists_circle_smul_mul (him _) (fun g h a _ => hβ.apply_apply g h a) hρ hw
              g h
          exact ⟨κ, hκ, H, inferInstance, inferInstance, inferInstance, π, Ω, K, inferInstance,
            inferInstance, inferInstance, ρ, w, hπ, hρ, he, hw, hκ⟩⟩⟩,
    fun ω₀ ω₁ hω₀ hω₁ hinv₀ hinv₁ hs₀ hs₁ => ⟨?_, ?_⟩⟩
  · rintro ⟨κ, hκ₀, hκ₁⟩
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      obtain ⟨H₀, _, _, _, π₀, Ω₀, hπ₀⟩ := IsSplit.exists_isGNSTriple_of_isState hω₀.1
      refine ⟨StarAlgEquiv.refl ℂ _, StarAlgEquiv.refl ℂ _, StarAlgEquiv.refl ℂ A,
        isAsymptoticallyInnerFixed_refl, isAsymptoticallyInnerFixed_refl, fun a => rfl,
        fun a => rfl, ?_⟩
      rw [show ω₀.comp (StarAlgEquiv.refl ℂ A).toAlgEquiv.toLinearMap = ω₀ from rfl,
        ← eq_of_one hι hω₀.1 hω₁.1]
      exact ⟨H₀, inferInstance, inferInstance, inferInstance, π₀, Ω₀, H₀, inferInstance,
        inferInstance, inferInstance, π₀, Ω₀, hπ₀, hπ₀, hπ₀.isQuasiEquivalent hπ₀⟩
    exact exists_automorphisms_of_isSymmetryIndex hn2 hι hβ hU Set.compl_Ici
      ⟨fun m => (m : ℤ), Nat.cast_injective⟩ ⟨fun m => -((m : ℤ) + 1), fun a b h => by
        simp only [neg_inj, add_left_inj, Nat.cast_inj] at h
        exact h⟩
      (Set.ext fun x => ⟨by rintro ⟨m, rfl⟩; exact Int.natCast_nonneg m,
        fun hx => ⟨x.toNat, Int.toNat_of_nonneg hx⟩⟩)
      (Set.ext fun x => ⟨by rintro ⟨m, rfl⟩; show -((m : ℤ) + 1) < 0; omega, fun hx =>
        ⟨(-x - 1).toNat, show -(((-x - 1).toNat : ℤ) + 1) = x by rw [Set.mem_Iio] at hx; omega⟩⟩)
      hω₀ hω₁ hinv₀ hinv₁ hs₀ hs₁ hκ₀ hκ₁
  · rintro ⟨ΞL, ΞR, Ξ, -, hR, -, hΞR, heq⟩
    obtain ⟨κ, hκ, -⟩ := existsUnique_isSymmetryIndex (him _)
      (fun g h a _ => hβ.apply_apply g h a) hω₀ hinv₀ hs₀
    exact ⟨κ, hκ, isSymmetryIndex_of_areQuasiEquivalent hω₀ hω₁ hs₀ hs₁ hR hΞR heq hκ⟩

end Quantum.Lattice.IsQuasiLocalAlgebra
