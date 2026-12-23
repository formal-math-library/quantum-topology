import Canon.Lemmas.Analysis.CStarAlgebra.Implementers
import Canon.Lemmas.GroupCohomology.CircleThree
import Canon.Lemmas.LatticeDynamics.Propagator
import Canon.Lemmas.Links.QuantumLattice.AutOn
import Canon.Lemmas.Links.QuantumLattice.CubicState
import Canon.Lemmas.Links.QuantumLattice.FarSites
import Canon.Lemmas.Links.QuantumLattice.PlanarIndex
import Canon.Lemmas.Links.QuantumLattice.ProductState
import Canon.Lemmas.Quantum.Lattice.SplitStructure
import Canon.Lemmas.Quantum.Lattice.TwoDim.Blocks
import Canon.Published.QuantumLattice.PlanarIndex

/-!
# Tests of the third cohomology index of planar quantum spin systems

Pure product states belong to the class of the states `ω₀ ∘ α`, all of which are pure. A symmetry
of the upper half plane compares with itself by trivial automorphisms of the cone, but the identity
does not compare with it. A state has at most one index, and it has one if automorphisms near the
symmetry of the upper half plane keep it. A product state of vectors that the symmetry fixes up to
phases has index zero, and there is a state of qubits with a nonzero index.
-/

namespace Published.QuantumLattice.PlanarIndexSanity

open Quantum.Lattice groupCohomology Matrix
open scoped ComplexOrder

universe u

section State

variable {A : Type u} [CStarAlgebra A] {d : (Fin 2 → ℤ) → ℕ}
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι}
  {ω : A →ₗ[ℂ] ℂ}

/-- The identity decomposes trivially. -/
theorem isHalfPlaneDecomposition_one (hι : IsQuasiLocalAlgebra d ι) (θ : ℝ) :
    IsHalfPlaneDecomposition hι θ 1 1 1 1 :=
  ⟨isAutOn_one _ _, isAutOn_one _ _, isAutOn_one _ _, 1, by ext; simp⟩

/-- Pure product states belong to the class. -/
theorem isQAutState_of_isPureProductState {ξ : ∀ x, EuclideanSpace ℂ (Fin (d x))}
    (h : IsPureProductState hι ξ ω) : IsQAutState hι ω :=
  ⟨ξ, ω, 1, h, fun θ _ => ⟨1, 1, 1, isHalfPlaneDecomposition_one hι θ⟩, fun _ => rfl⟩

/-- All states of the class are pure. -/
theorem isPureState (h : IsQAutState hι ω) : CStarAlgebra.IsPureState ω := by
  obtain ⟨ξ, ω₀, α, h₀, -, h⟩ := h
  refine ⟨⟨fun a => ?_, ?_⟩, fun φ hφ ψ hψ hs => ?_⟩
  · rw [h, map_mul, map_star]
    exact h₀.isState.apply_star_mul_self_nonneg _
  · rw [h, map_one, h₀.isState.apply_one]
  · have hcomp : ∀ {χ : A →ₗ[ℂ] ℂ}, CStarAlgebra.IsState χ →
        CStarAlgebra.IsState (χ.comp α.symm.toAlgEquiv.toLinearMap) := fun {χ} hχ => ⟨fun a => by
          show 0 ≤ χ (α.symm (star a * a))
          rw [map_mul, map_star]
          exact hχ.apply_star_mul_self_nonneg _, by
          show χ (α.symm 1) = 1
          rw [map_one, hχ.apply_one]⟩
    obtain ⟨s, t, hs, ht, hst, he⟩ := hs
    have := h₀.isPureState.2 (hcomp hφ) (hcomp hψ) ⟨s, t, hs, ht, hst, LinearMap.ext fun a => by
      have := LinearMap.congr_fun he (α.symm a)
      rw [h, α.apply_symm_apply] at this
      exact this⟩
    refine LinearMap.ext fun a => ?_
    rw [h, ← this]
    exact congrArg φ (α.symm_apply_apply a).symm

/-- The class is closed under inner automorphisms. -/
theorem isQAutState_comp_conj (h : IsQAutState hι ω) (v : unitary A) :
    IsQAutState hι (ω.comp (Unitary.conjStarAlgAut ℂ A v).toAlgEquiv.toLinearMap) := by
  obtain ⟨ξ, ω₀, α, h₀, hα, h⟩ := h
  refine ⟨ξ, ω₀, α * Unitary.conjStarAlgAut ℂ A v, h₀, fun θ hθ => ?_, fun a => h _⟩
  obtain ⟨αL, αR, Θ, hL, hR, hΘ, w, hw⟩ := hα θ hθ
  let v' : unitary A := ⟨α v, Unitary.map_mem α v.2⟩
  have e : α * Unitary.conjStarAlgAut ℂ A v = Unitary.conjStarAlgAut ℂ A v' * α :=
    StarAlgEquiv.ext fun a => by
      simp only [StarAlgEquiv.mul_apply, Unitary.conjStarAlgAut_apply, map_mul, map_star, v']
  refine ⟨αL, αR, Θ, hL, hR, hΘ, v' * w, ?_⟩
  rw [e, map_mul, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc _ _ Θ, ← mul_assoc _ _ Θ, ← hw]

end State

section Factorization

variable {G : Type} [Group G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {U : G →* Matrix.unitaryGroup (Fin n) ℂ}
  {βU : G → A ≃⋆ₐ[ℂ] A}

/-- The symmetry of the upper half plane compares with itself by trivial automorphisms of the
cone. -/
theorem isConeFactorization_self (hβ : hι.IsOnSiteAction U (halfPlane 1 true) βU) (θ : ℝ) :
    IsConeFactorization hι U θ βU βU 1 1 :=
  ⟨hβ, fun _ => isAutOn_one _ _, fun _ => isAutOn_one _ _, fun g => ⟨1, by simp⟩⟩

/-- The identity does not differ from a nontrivial symmetry by automorphisms near the boundary of
the upper half plane. -/
theorem not_isConeFactorization_one {g : G} {a : Matrix.unitaryGroup (Fin n) ℂ}
    (ha : U g * a * (U g)⁻¹ ≠ a) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (βU ηL ηR : G → A ≃⋆ₐ[ℂ] A) : ¬ IsConeFactorization hι U θ βU 1 ηL ηR := by
  intro h
  obtain ⟨v, hv⟩ := h.exists_eq g
  set b := U g * a * (U g)⁻¹ with hb
  obtain ⟨i, j, hij⟩ : ∃ i j, (a : Matrix (Fin n) (Fin n) ℂ) i j ≠ b i j := by
    by_contra hc
    push Not at hc
    exact ha (Subtype.ext (Matrix.ext fun i j => (hc i j).symm))
  have hpos := norm_pos_iff.2 (sub_ne_zero.2 hij)
  obtain ⟨X, hX⟩ := exists_finset_norm_commutator_le hι (v : A) (half_pos hpos)
  have hinj : Function.Injective fun m : ℕ => (![0, (m : ℤ) + 1] : Fin 2 → ℤ) := fun m k h => by
    simpa using congrFun h 1
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset X
  set p : Fin 2 → ℤ := ![0, (m : ℤ) + 1] with hp
  let e : Matrix (Fin n) (Fin n) ℂ → A := fun c => ι {p} (productOp fun _ => c)
  have hout : ∀ s, (({p} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) ⊆
      (planarCone θ ∩ halfPlane 0 s)ᶜ := by
    intro s q hq hq'
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hq
    subst hq
    have h1 := hq'.1
    simp only [planarCone, Set.mem_ofPred_eq, hp] at h1
    have h2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h3 : (0 : ℝ) < |(m : ℝ) + 1| := abs_pos.2 (by positivity)
    simp at h1
    exact (mul_pos h3 h2).not_ge h1
  have h1 : βU g (e a) = e b := by
    show βU g (ι {p} _) = _
    rw [h.isOnSiteAction, star_productOp, productOp_mul, productOp_mul]
    refine congrArg (ι {p}) (congrArg productOp (funext fun x => ?_))
    have hx : (x : Fin 2 → ℤ) = p := Finset.mem_singleton.1 x.2
    have hxU : (x : Fin 2 → ℤ) ∈ halfPlane 1 true := by
      rw [hx]
      simp [halfPlane, hp]
      positivity
    rw [if_pos hxU, hb]
    rfl
  have h2 : ∀ s, ∀ η : A ≃⋆ₐ[ℂ] A, hι.IsAutOn (planarCone θ ∩ halfPlane 0 s) η → η (e b) = e b :=
    fun s η hη => hη.2 _ (hι.apply_mem_regionAlgebra (hout s) _)
  have h3 : e a * v = v * e b := by
    have h4 := DFunLike.congr_fun hv (e a)
    simp only [StarAlgEquiv.mul_apply, h1, h2 _ _ (h.right g), h2 _ _ (h.left g),
      Unitary.conjStarAlgAut_apply] at h4
    have h5 : e a = v * e b * star (v : A) := h4
    rw [h5, mul_assoc, Unitary.star_mul_self_of_mem v.2, mul_one]
  have h4 := hX {p} (Finset.disjoint_singleton_right.2 hm)
    (productOp fun _ => (b : Matrix (Fin n) (Fin n) ℂ))
  have h5 : ‖productOp (d := fun _ => n)
      (fun _ : ({p} : Finset (Fin 2 → ℤ)) => (b : Matrix (Fin n) (Fin n) ℂ))‖ ≤ 1 := by
    refine LatticeDynamics.norm_le_one_of_star_mul_self ?_
    rw [star_productOp, productOp_mul]
    simp only [Matrix.mem_unitaryGroup_iff'.1 b.2, productOp_one]
  have h6 := norm_opMatrix_le (productOp (d := fun _ => n)
      (fun _ : ({p} : Finset (Fin 2 → ℤ)) => (a : Matrix (Fin n) (Fin n) ℂ)) -
    productOp fun _ => (b : Matrix (Fin n) (Fin n) ℂ)) (fun _ => i) (fun _ => j)
  have h7 : opMatrix (productOp (d := fun _ => n)
      (fun _ : ({p} : Finset (Fin 2 → ℤ)) => (a : Matrix (Fin n) (Fin n) ℂ)) -
    productOp fun _ => (b : Matrix (Fin n) (Fin n) ℂ)) (fun _ => i) (fun _ => j) =
      (a : Matrix (Fin n) (Fin n) ℂ) i j - (b : Matrix (Fin n) (Fin n) ℂ) i j := by
    rw [show ∀ S T : VolumeOp (fun _ => n) ({p} : Finset (Fin 2 → ℤ)),
      opMatrix (S - T) = opMatrix S - opMatrix T from map_sub _, Matrix.sub_apply,
      opMatrix_productOp, opMatrix_productOp]
    simp
  rw [h7, ← NonUnitalStarAlgHom.norm_map (ι {p}) (hι.injective _), map_sub,
    ← CStarRing.norm_mul_coe_unitary _ v, sub_mul] at h6
  change _ ≤ ‖e a * v - e b * v‖ at h6
  rw [h3] at h6
  have h8 := h6.trans (h4.trans (mul_le_mul_of_nonneg_left h5 (half_pos hpos).le))
  linarith

end Factorization

section Index

variable {G : Type} [Group G] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {ω : A →ₗ[ℂ] ℂ}
  {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {ξ : (Fin 2 → ℤ) → EuclideanSpace ℂ (Fin n)}

/-- The symmetry of the upper half plane in a choice of data is an action of the group. -/
theorem indexChoice_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π₀ : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (D : IndexChoice hι U ω π₀) (g h : G) :
    D.βU (g * h) = D.βU g * D.βU h :=
  StarAlgEquiv.ext fun a => (D.isConeFactorization.isOnSiteAction.apply_apply g h a).symm

/-- **A product state of vectors that the symmetry fixes up to phases has index zero.** -/
theorem isPlanarIndex_zero (h : IsPureProductState hι ξ ω)
    (hU : ∀ g x, ∃ z : Circle,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U g : Matrix (Fin n) (Fin n) ℂ) (ξ x) = (z : ℂ) • ξ x) :
    IsPlanarIndex hι U ω 0 := by
  obtain ⟨βU, hβU, -⟩ := hι.existsUnique_isOnSiteAction U (halfPlane 1 true)
  obtain ⟨βRU, hβRU, -⟩ := hι.existsUnique_isOnSiteAction U (halfPlane 0 true ∩ halfPlane 1 true)
  obtain ⟨H, _, _, _, π₀, Ω, hπ⟩ :=
    IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState h.isState
  have hinv := h.apply_onSite hβU hU
  choose W hW _ using fun g => hπ.existsUnique_implementer (βU g) (hinv g)
  have hθ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, π₀, {
    βU := βU
    βRU := βRU
    isOnSiteAction_βRU := hβRU
    ω₀ := ω
    isPureProductState := ⟨ξ, h⟩
    isGNSTriple := ⟨Ω, hπ⟩
    α := 1
    isQAut := fun θ _ => ⟨1, 1, 1, isHalfPlaneDecomposition_one hι θ⟩
    apply_α := fun _ => rfl
    θ := Real.pi / 4
    θ_mem := hθ
    β' := βU
    apply_β' := hinv
    ηL := 1
    ηR := 1
    isConeFactorization := isConeFactorization_self hβU _
    αL := 1
    αR := 1
    Θ := 1
    isHalfPlaneDecomposition := isHalfPlaneDecomposition_one hι _
    W := W
    conj_W := fun g a => by simpa using hπ.conj_apply (hW g) a
    u := 1
    conj_u := fun g h a => by simp }, 1, fun g h k => ?_, ?_⟩
  · simp
  · exact ⟨d_circleThree_eq_zero fun _ _ _ _ => by simp, π_cocyclesMk_zero _⟩

/-- **A state has at most one index.** -/
theorem isPlanarIndex_unique {x y : groupCohomology (Rep.trivial ℤ G (Additive Circle)) 3}
    (hx : IsPlanarIndex hι U ω x) (hy : IsPlanarIndex hι U ω y) : x = y :=
  hx.eq hy

/-- **A state has an index** if automorphisms keep it that are near the symmetry of the upper half
plane. -/
theorem exists_isPlanarIndex (hω : IsQAutState hι ω) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {βU β' ηL ηR : G → A ≃⋆ₐ[ℂ] A} (hβ' : ∀ g a, ω (β' g a) = ω a)
    (hη : IsConeFactorization hι U θ βU β' ηL ηR) : ∃ x, IsPlanarIndex hι U ω x :=
  hω.exists_isPlanarIndex hθ hβ' hη

open CubicState in
/-- **There is a state of qubits with a nonzero index**: the symmetry of the group with two elements
exchanges the two levels of every qubit. -/
theorem exists_isPlanarIndex_ne_zero {A : Type u} [CStarAlgebra A]
    {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ (U : Multiplicative (ZMod 2) →* Matrix.unitaryGroup (Fin 2) ℂ) (ω : A →ₗ[ℂ] ℂ)
      (x : groupCohomology (Rep.trivial ℤ (Multiplicative (ZMod 2)) (Additive Circle)) 3),
      IsPlanarIndex hι U ω x ∧ x ≠ 0 := by
  obtain ⟨βU, hU, -⟩ := hι.existsUnique_isOnSiteAction flipHom (halfPlane 1 true)
  obtain ⟨βRU, hRU, -⟩ :=
    hι.existsUnique_isOnSiteAction flipHom (halfPlane 0 true ∩ halfPlane 1 true)
  obtain ⟨ξ, ω₀, h₀, hinv⟩ := exists_isPureProductState hι
  obtain ⟨H, _, _, _, π₀, Ω, hπ⟩ :=
    IsQuasiLocalAlgebra.IsSplit.exists_isGNSTriple_of_isState h₀.isState
  obtain ⟨α, hα⟩ := (isTame fun p => dependsOn_cut (S := fun p => 0 ≤ p 1) fun _ =>
    dependsOn_cube p).exists_isPhaseAut hι
  choose ηL hL using fun g : Multiplicative (ZMod 2) =>
    (isTame_edge (fun p => p 1 = 0 ∧ p 0 ≤ -2) g.toAdd).exists_isPhaseAut hι
  choose ηR hR using fun g : Multiplicative (ZMod 2) =>
    (isTame_edge (fun p => p 1 = 0 ∧ 0 ≤ p 0) g.toAdd).exists_isPhaseAut hι
  have hθ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  obtain ⟨αL, αR, Θ, hdec⟩ := isQAut hα _ hθ
  obtain ⟨W, u, hW, hu, hc⟩ := exists_implementers hα hU hRU hL hR hdec fun g => by
    obtain ⟨V, hV, -⟩ := hπ.existsUnique_implementer (βU g) (hinv _ _ hU g)
    exact ⟨V, fun a => (hπ.conj_apply hV a).symm⟩
  have hd := d_circleThree_eq_zero isMulCocycle₃_signCocycle
  refine ⟨flipHom, ω₀.comp α.toAlgEquiv.toLinearMap, _, ⟨H, _, _, _, π₀, {
    βU := βU
    βRU := βRU
    isOnSiteAction_βRU := hRU
    ω₀ := ω₀
    isPureProductState := ⟨ξ, h₀⟩
    isGNSTriple := ⟨Ω, hπ⟩
    α := α
    isQAut := isQAut hα
    apply_α := fun _ => rfl
    θ := Real.pi / 4
    θ_mem := hθ
    β' := fun g => α⁻¹ * βU g * α
    apply_β' := fun g a => ?_
    ηL := ηL
    ηR := ηR
    isConeFactorization := ⟨hU, fun g => isAutOn_left hθ (hL g), fun g => isAutOn_right hθ (hR g),
      exists_factor hα hU hL hR⟩
    αL := αL
    αR := αR
    Θ := Θ
    isHalfPlaneDecomposition := hdec
    W := W
    conj_W := fun g a => (hW g a).symm
    u := u
    conj_u := fun g h a => (hu g h a).symm }, _, hc, hd, rfl⟩, π_signCocycle_ne_zero hd⟩
  show ω₀ (α (α.symm (βU g (α a)))) = ω₀ (α a)
  rw [α.apply_symm_apply, hinv _ _ hU]

end Index

end Published.QuantumLattice.PlanarIndexSanity
