import Canon.Other.Proofs.Lemmas.LinearAlgebra.CharpolyExact
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Localization

/-!
# Duality of twisted homology over an algebra with a nondegenerate functional

Let `R` be an algebra of finite dimension over a field `F` and `ε : R → F` a functional whose
kernel contains no nonzero ideal. Evaluation followed by `ε` identifies twisted cohomology with
the dual space of twisted homology. If the germs of cochains of an open set `W` of a compact
Hausdorff space are acyclic at each point outside it, every class is that of a cocycle locally
zero outside `W`, so duality by capping becomes a perfect pairing between the homology of `W`
modulo `B` and that of `W` with the inverse twist.

## Main results

* `Canon.EdgeTwist.exists_dualityEquiv`
* `Canon.EdgeTwist.exists_homologyEquiv_mapRing`
* `Canon.EdgeTwist.subsingleton_homology_of_pairHomology`
* `Canon.EdgeTwist.finite_and_associated_charpoly_pairHomology`
-/

noncomputable section

open Finsupp Set Module Polynomial
open scoped LaurentPolynomial

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {F : Type} [Field F]
  [Algebra F R] {ε : R →ₗ[F] F} {k j : ℕ}

/-- Every functional on an algebra of finite dimension is a nondegenerate one composed with a
multiplication. -/
lemma exists_forall_eq_mul [Module.Finite F R] (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    (g : R →ₗ[F] F) : ∃ r, ∀ a, ε (a * r) = g a := by
  let Φ : R →ₗ[F] Dual F R :=
    { toFun := fun r ↦ ε ∘ₗ LinearMap.mulRight F r
      map_add' := fun r s ↦ LinearMap.ext fun a ↦ by simp [mul_add]
      map_smul' := fun c r ↦ LinearMap.ext fun a ↦ by simp }
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun r hr ↦ by
    by_contra h
    obtain ⟨a, ha⟩ := hε r h
    exact ha (mul_comm r a ▸ LinearMap.congr_fun hr a)
  obtain ⟨r, hr⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hΦ g
  exact ⟨r, fun a ↦ LinearMap.congr_fun hr a⟩

/-- Cochains with the same values under a nondegenerate functional are equal. -/
lemma eq_of_forall_linearCombination_eq (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    {φ ψ : SingularSimplex X k → R}
    (h : ∀ c, ε (linearCombination R φ c) = ε (linearCombination R ψ c)) : φ = ψ := by
  refine funext fun σ ↦ sub_eq_zero.1 (by_contra fun hne ↦ ?_)
  obtain ⟨r, hr⟩ := hε _ hne
  have h' := h (single σ r)
  simp only [linearCombination_single, smul_eq_mul] at h'
  exact hr (by rw [mul_comm, mul_sub, map_sub, h', sub_self])

/-- Every functional on twisted chains is that of a cochain. -/
lemma exists_forall_linearCombination_eq [Module.Finite F R]
    (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0) (f : TwistedChains X R k →ₗ[F] F) :
    ∃ φ : SingularSimplex X k → R, ∀ c, ε (linearCombination R φ c) = f c := by
  choose φ hφ using fun σ ↦ exists_forall_eq_mul hε (f ∘ₗ Finsupp.lsingle σ)
  refine ⟨φ, fun c ↦ ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a => rw [linearCombination_single, smul_eq_mul, hφ]; rfl

namespace EdgeTwist

section Evaluation

variable (θ : EdgeTwist X R)

lemma linearCombination_boundary_eq_zero {φ : SingularSimplex X k → R}
    (hφ : θ.coboundary k φ = 0) (w : TwistedChains X R (k + 1)) :
    linearCombination R φ (θ.boundary k w) = 0 := by
  rw [linearCombination_boundary, hφ, linearCombination_apply]
  simp

/-- The evaluation of cocycles on homology classes. -/
def cocycleEval (k : ℕ) :
    LinearMap.ker (θ.coboundary k) →ₗ[R] θ.Homology Set.univ k →ₗ[R] R where
  toFun φ := Submodule.liftQ _
    (linearCombination R φ.1 ∘ₗ
      (relCycles θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) k).subtype) (by
      intro z hz
      have hz' : relClass θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) k z = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hz
      obtain ⟨w, -, hw⟩ := relClass_eq_zero.1 hz'
      rw [Submodule.mem_bot, sub_eq_zero] at hw
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, hw,
        θ.linearCombination_boundary_eq_zero φ.2])
  map_add' φ ψ := LinearMap.ext fun a ↦ by
    obtain ⟨z, rfl⟩ := relClass_surjective a
    exact LinearMap.congr_fun ((bilinearCombination R R).map_add φ.1 ψ.1) z.1
  map_smul' r φ := LinearMap.ext fun a ↦ by
    obtain ⟨z, rfl⟩ := relClass_surjective a
    exact LinearMap.congr_fun ((bilinearCombination R R).map_smul r φ.1) z.1

/-- The values on classes of the coboundary of a cochain vanish. -/
lemma linearCombination_coboundary_eq_zero (ψ : SingularSimplex X k → R)
    {z : TwistedChains X R (k + 1)}
    (hz : z ∈ relCycles θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) (k + 1)) :
    linearCombination R (θ.coboundary k ψ) z = 0 := by
  rw [← linearCombination_boundary, (Submodule.mem_bot R).1 hz.2, map_zero]

/-- Every functional on homology is the evaluation of a cocycle followed by the nondegenerate
functional. -/
lemma exists_cocycleEval_eq [Module.Finite F R] (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    (g : Dual F (θ.Homology Set.univ k)) :
    ∃ φ, ∀ a, ε (θ.cocycleEval k φ a) = g a := by
  set Z := relCycles θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) k
  let g' : Z.restrictScalars F →ₗ[F] F :=
    g ∘ₗ (relClass θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) k).restrictScalars F
  obtain ⟨f, hf⟩ := g'.exists_extend
  obtain ⟨φ, hφ⟩ := exists_forall_linearCombination_eq hε f
  have hZ : ∀ z : Z, ε (linearCombination R φ z.1) =
      g (relClass θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) k z) := fun z ↦ by
    rw [hφ]; exact LinearMap.congr_fun hf z
  have hd : θ.coboundary k φ = 0 := eq_of_forall_linearCombination_eq hε fun c ↦ by
    have hc : θ.boundary k c ∈ Z := by
      cases k with
      | zero => exact twistedWithin_univ (R := R).ge trivial
      | succ m => exact ⟨twistedWithin_univ (R := R).ge trivial,
          (Submodule.mem_bot R).2 (θ.boundary_boundary c)⟩
    rw [← linearCombination_boundary, hZ ⟨_, hc⟩,
      relClass_eq_zero.2 ⟨c, twistedWithin_univ (R := R).ge trivial, by simp⟩, map_zero,
      linearCombination_apply]
    simp
  refine ⟨⟨φ, hd⟩, fun a ↦ ?_⟩
  obtain ⟨z, rfl⟩ := relClass_surjective a
  exact hZ z

/-- A zero-cocycle that the functional evaluates to zero on all classes vanishes. -/
lemma eq_zero_of_cocycleEval (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    {φ : LinearMap.ker (θ.coboundary 0)} (h : ∀ a, ε (θ.cocycleEval 0 φ a) = 0) : φ = 0 :=
  Subtype.ext (eq_of_forall_linearCombination_eq hε fun c ↦
    (h (relClass θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) 0
      ⟨c, twistedWithin_univ (R := R).ge trivial⟩)).trans (by simp))

/-- A cocycle of positive degree that the functional evaluates to zero on all classes is a
coboundary. -/
lemma exists_coboundary_eq_of_cocycleEval [Module.Finite F R]
    (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0) {φ : LinearMap.ker (θ.coboundary (k + 1))}
    (h : ∀ a, ε (θ.cocycleEval (k + 1) φ a) = 0) : ∃ ψ, θ.coboundary k ψ = φ.1 := by
  have hf : ε ∘ₗ (linearCombination R φ.1).restrictScalars F ∈
      LinearMap.range ((θ.boundary k).restrictScalars F).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro z hz
    exact h (relClass θ.boundary (twistedWithin R Set.univ) (fun _ ↦ ⊥) (k + 1)
      ⟨z, twistedWithin_univ (R := R).ge trivial, (Submodule.mem_bot R).2 hz⟩)
  obtain ⟨f, hf⟩ := hf
  obtain ⟨ψ, hψ⟩ := exists_forall_linearCombination_eq hε f
  refine ⟨ψ, eq_of_forall_linearCombination_eq hε fun c ↦ ?_⟩
  rw [← linearCombination_boundary, hψ]
  exact LinearMap.congr_fun hf c

end Evaluation

variable {W B : Set X} {n : ℕ} (θ : EdgeTwist W R) {μ : TwistedChains X R (n + 1)}

/-- The evaluation of the supported classes on homology with the inverse twist. -/
def supportedEval (k : ℕ) :
    θ.SupportedCohomology k →ₗ[R] θ.inv.Homology Set.univ k →ₗ[R] R :=
  Submodule.liftQ _
    (θ.inv.cocycleEval k ∘ₗ Submodule.inclusion
      (show θ.supportedCocycles k ≤ LinearMap.ker (θ.inv.coboundary k) from inf_le_right)) (by
    rintro ⟨φ, hφ⟩ hmem
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨z, rfl⟩ := relClass_surjective a
    show linearCombination R φ z.1 = 0
    obtain _ | k := k
    · obtain rfl : φ = 0 := hmem
      simp
    · obtain ⟨ψ, -, hψ⟩ := hmem
      rw [show φ = θ.inv.coboundary k ψ from hψ.symm]
      exact θ.inv.linearCombination_coboundary_eq_zero ψ z.2)

/-- The evaluation followed by the functional, as a map to the dual space. -/
def dualityPairing (ε : R →ₗ[F] F) (k : ℕ) :
    θ.SupportedCohomology k →ₗ[F] Dual F (θ.inv.Homology Set.univ k) where
  toFun φ := ε ∘ₗ (θ.supportedEval k φ).restrictScalars F
  map_add' φ ψ := LinearMap.ext fun a ↦ by
    show ε (θ.supportedEval k (φ + ψ) a) =
      ε (θ.supportedEval k φ a) + ε (θ.supportedEval k ψ a)
    rw [map_add, LinearMap.add_apply, map_add]
  map_smul' c φ := LinearMap.ext fun a ↦ by
    show ε (θ.supportedEval k (c • φ) a) = c • ε (θ.supportedEval k φ a)
    rw [← algebraMap_smul R c φ, map_smul, LinearMap.smul_apply, algebraMap_smul, map_smul]

section Duality

variable [CompactSpace X] [T2Space X] (hW : IsOpen W)
  (hgerm : ∀ x ∈ Wᶜ, ∀ k, IsGermAcyclic ⟨Subtype.val, continuous_subtype_val⟩ θ.inv
    (zeroWithin R ∅) {x} k)
include hW hgerm

/-- The germs at the complement of `W` are acyclic. -/
lemma isGermAcyclic_compl (k : ℕ) :
    IsGermAcyclic ⟨Subtype.val, continuous_subtype_val⟩ θ.inv (zeroWithin R ∅) Wᶜ k :=
  isGermAcyclic_of_forall_singleton (isCochainSystem_zeroWithin _ ∅)
    hW.isClosed_compl.isCompact k fun m _ x hx ↦ hgerm x hx m

/-- When the germs outside `W` are acyclic the supported classes are the dual space of homology
with the inverse twist. -/
theorem dualityPairing_bijective [Module.Finite F R] (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    (k : ℕ) : Function.Bijective (θ.dualityPairing ε k) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    show φ ∈ θ.supportedCoboundaries k
    obtain _ | k := k
    · exact congrArg Subtype.val (θ.inv.eq_zero_of_cocycleEval hε (φ := ⟨φ, hφ.2⟩)
        fun a ↦ LinearMap.congr_fun hx a)
    obtain ⟨ψ, hψ⟩ := θ.inv.exists_coboundary_eq_of_cocycleEval hε (φ := ⟨φ, hφ.2⟩)
      fun a ↦ LinearMap.congr_fun hx a
    obtain rfl : θ.inv.coboundary k ψ = φ := hψ
    have hnull := θ.isGermAcyclic_compl hW hgerm k ψ (zeroWithin_empty (R := R).ge trivial) hφ.1
    obtain _ | k := k
    · exact ⟨ψ, hnull, rfl⟩
    · obtain ⟨ω, -, hω⟩ := hnull
      exact ⟨_, hω, by rw [map_sub, coboundary_coboundary, sub_zero]⟩
  · intro g
    obtain ⟨⟨φ, hφ⟩, hg⟩ := θ.inv.exists_cocycleEval_eq hε g
    rw [LinearMap.mem_ker] at hφ
    have hnull := θ.isGermAcyclic_compl hW hgerm k φ (zeroWithin_empty (R := R).ge trivial)
      (hφ ▸ zero_mem _)
    obtain _ | k := k
    · exact ⟨Submodule.Quotient.mk ⟨φ, hnull, hφ⟩, LinearMap.ext hg⟩
    · obtain ⟨ω, -, hω⟩ := hnull
      refine ⟨Submodule.Quotient.mk ⟨φ - θ.inv.coboundary k ω, hω,
        LinearMap.mem_ker.2 (by rw [map_sub, coboundary_coboundary, hφ, sub_zero])⟩,
        LinearMap.ext fun a ↦ ?_⟩
      obtain ⟨z, rfl⟩ := relClass_surjective a
      rw [← hg]
      show ε (bilinearCombination R R (φ - θ.inv.coboundary k ω) z.1) = ε
        (linearCombination R φ z.1)
      rw [map_sub, LinearMap.sub_apply, bilinearCombination_apply, bilinearCombination_apply,
        θ.inv.linearCombination_coboundary_eq_zero ω z.2, sub_zero]

variable (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)

/-- Duality: the homology of `W` modulo `B` is the dual space of the homology of the inverse
twist in the complementary degree, compatibly with the multiplications. -/
theorem exists_dualityEquiv [Module.Finite F R] (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    (hac : (θ.capTheory μ hW hμ).IsAcyclicOn Set.univ) (h : k + j = n + 1) :
    ∃ e : θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j ≃ₗ[F]
        Dual F (θ.inv.Homology Set.univ k),
      ∀ (r : R) x z, e (r • x) z = e x (r • z) := by
  let c := LinearEquiv.ofBijective (θ.capHomology hW hμ h) (θ.capHomology_bijective hW hμ hac h)
  refine ⟨(c.symm.restrictScalars F).trans
    (LinearEquiv.ofBijective _ (θ.dualityPairing_bijective hW hgerm hε k)), fun r x z ↦ ?_⟩
  show ε (θ.supportedEval k (c.symm (r • x)) z) = ε (θ.supportedEval k (c.symm x) (r • z))
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact congrArg ε ((θ.supportedEval k (c.symm x)).map_smul r z).symm

end Duality

/-- An isomorphism of algebras carries twisted homology along. -/
theorem exists_homologyEquiv_mapRing {R' : Type} [CommRing R'] [Algebra F R']
    {η : EdgeTwist X R} {η' : EdgeTwist X R'} (σ : R ≃ₐ[F] R') (h : η.mapRing ↑σ = η')
    (A : Set X) (k : ℕ) :
    ∃ f : η.Homology A k ≃ₗ[F] η'.Homology A k, ∀ r z, f (r • z) = σ r • f z := by
  subst h
  let ψ : R →+* R' := ↑σ
  let g : η.Homology A k →ₛₗ[ψ] (η.mapRing ψ).Homology A k :=
    relMap (mapCoeffs ψ) (fun _ _ hz ↦ mapCoeffs_mem_within ψ hz)
      (fun _ _ hz ↦ by rw [(Submodule.mem_bot R).1 hz, map_zero]; exact zero_mem _)
      (boundary_mapCoeffs η ψ) k
  have hinv : ∀ {m} (y : TwistedChains X R' m), mapCoeffs ψ m (mapCoeffs ↑σ.symm m y) = y :=
    fun y ↦ Finsupp.ext fun τ ↦ σ.apply_symm_apply (y τ)
  have hg : Function.Bijective g := relMap_bijective (mapCoeffs ψ) _ _ _
    (fun _ _ hz ↦ η.boundary_mem_within hz)
    (fun _ _ hz ↦ by rw [(Submodule.mem_bot R').1 hz, map_zero]; exact zero_mem _)
    (fun m y hy ↦ ⟨mapCoeffs ↑σ.symm m y, mapCoeffs_mem_within _ hy, by simp [hinv]⟩)
    (fun m x _ hx ↦ (Submodule.mem_bot R).2 (Finsupp.ext fun τ ↦ σ.injective (by
      show σ (x τ) = σ 0
      rw [map_zero]
      exact DFunLike.congr_fun ((Submodule.mem_bot R').1 hx) τ))) k
  refine ⟨LinearEquiv.ofBijective
    { toFun := g
      map_add' := map_add g
      map_smul' := fun c z ↦ by
        rw [← algebraMap_smul R c z, map_smulₛₗ, show ψ (algebraMap F R c) = algebraMap F R' c
          from σ.commutes c, algebraMap_smul, RingHom.id_apply] } hg, fun r z ↦ ?_⟩
  exact g.map_smulₛₗ r z

/-- Duality with an automorphism carrying the twist to its inverse: when the homology modulo `B`
is trivial, so is that of `W` in the complementary degree. -/
theorem subsingleton_homology_of_pairHomology [CompactSpace X] [T2Space X] (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
    (hgerm : ∀ x ∈ Wᶜ, ∀ k, IsGermAcyclic ⟨Subtype.val, continuous_subtype_val⟩ θ.inv
      (zeroWithin R ∅) {x} k)
    [Module.Finite F R] (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    (hac : (θ.capTheory μ hW hμ).IsAcyclicOn Set.univ) (h : k + j = n + 1)
    (σ : R ≃ₐ[F] R) (hσ : θ.mapRing ↑σ = θ.inv)
    [Subsingleton (θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j)] :
    Subsingleton (θ.Homology Set.univ k) := by
  obtain ⟨e, -⟩ := θ.exists_dualityEquiv hW hgerm hμ hε hac h
  obtain ⟨f, -⟩ := exists_homologyEquiv_mapRing σ hσ Set.univ k
  refine subsingleton_of_forall_eq 0 fun z ↦ f.injective ?_
  rw [map_zero]
  refine (Module.forall_dual_apply_eq_zero_iff F _).1 fun g ↦ ?_
  obtain ⟨y, rfl⟩ := e.surjective g
  rw [Subsingleton.elim y 0, map_zero, LinearMap.zero_apply]

/-- Duality with an involution carrying the twist to its inverse: for a unit that the involution
inverts, the polynomial on the homology modulo `B` is, up to units, the polynomial on the
homology of `W` in the complementary degree with the variable inverted. -/
theorem finite_and_associated_charpoly_pairHomology [CompactSpace X] [T2Space X] (hW : IsOpen W)
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)
    (hgerm : ∀ x ∈ Wᶜ, ∀ k, IsGermAcyclic ⟨Subtype.val, continuous_subtype_val⟩ θ.inv
      (zeroWithin R ∅) {x} k)
    [Module.Finite F R] (hε : ∀ a, a ≠ 0 → ∃ r, ε (a * r) ≠ 0)
    (hac : (θ.capTheory μ hW hμ).IsAcyclicOn Set.univ) (h : k + j = n + 1)
    (σ : R ≃ₐ[F] R) (hσ : θ.mapRing ↑σ = θ.inv) (u : Rˣ) (hu : σ u = ↑u⁻¹)
    [Module.Finite F (θ.Homology Set.univ k)] :
    ∃ hfin : Module.Finite F (θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j),
      Associated
        (toLaurent (@LinearMap.charpoly F _ _ _ _ _ hfin
          (Algebra.lsmul F F (θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j) (u : R))))
        (LaurentPolynomial.invert (toLaurent
          (Algebra.lsmul F F (θ.Homology Set.univ k) (u : R)).charpoly)) := by
  obtain ⟨e, he⟩ := θ.exists_dualityEquiv hW hgerm hμ hε hac h
  obtain ⟨f, hf⟩ := exists_homologyEquiv_mapRing σ hσ Set.univ k
  have : Module.Finite F (θ.inv.Homology Set.univ k) := Module.Finite.equiv f
  have hfin : Module.Finite F (θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j) :=
    Module.Finite.equiv e.symm
  refine ⟨hfin, ?_⟩
  let φ : θ.Homology Set.univ k ≃ₗ[F] θ.Homology Set.univ k :=
    { Algebra.lsmul F F (θ.Homology Set.univ k) (u : R) with
      invFun := fun z ↦ (↑u⁻¹ : R) • z
      left_inv := fun z ↦ by simp [smul_smul]
      right_inv := fun z ↦ by simp [smul_smul] }
  have hσu : σ (↑u⁻¹ : R) = u := by
    refine (Units.mul_right_inj u⁻¹).1 ?_
    rw [Units.inv_mul]
    nth_rw 1 [← hu]
    rw [← map_mul, Units.mul_inv, map_one]
  have h₁ : e.conj (Algebra.lsmul F F (θ.PairHomology Set.univ (Subtype.val ⁻¹' B) j) (u : R)) =
      (Algebra.lsmul F F (θ.inv.Homology Set.univ k) (u : R)).dualMap := by
    refine LinearMap.ext fun g ↦ LinearMap.ext fun z ↦ ?_
    simpa [LinearEquiv.conj_apply] using he u (e.symm g) z
  have h₂ : f.conj φ.symm.toLinearMap =
      Algebra.lsmul F F (θ.inv.Homology Set.univ k) (u : R) := by
    refine LinearMap.ext fun z ↦ ?_
    show f ((↑u⁻¹ : R) • f.symm z) = (u : R) • z
    rw [hf, hσu, LinearEquiv.apply_symm_apply]
  rw [← e.charpoly_conj, h₁, charpoly_dualMap, ← h₂, f.charpoly_conj]
  exact associated_charpoly_symm φ

end EdgeTwist

end Canon
