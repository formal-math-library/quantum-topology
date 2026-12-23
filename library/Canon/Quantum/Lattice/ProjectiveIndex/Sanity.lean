import Canon.Quantum.Lattice.ProjectiveIndex
import Canon.Lemmas.Quantum.Lattice.BellPair
import Canon.Lemmas.Quantum.Lattice.ComplementaryIndex
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers
import Canon.Lemmas.Quantum.Lattice.ProductState
import Canon.Lemmas.Quantum.Lattice.QutritSite
import Canon.Lemmas.Quantum.Lattice.RegionSymmetry
import Canon.RepresentationTheory.ProjectiveUnitary.Sanity

/-!
# Tests for projective classes, implementers and the index

* A class exists exactly for projective unitary families, with a normalised cocycle when
  `u 1 = 1`; homomorphisms have class zero, phases
  change nothing, and the Pauli matrices of the Klein four group have a class other than zero.
* For a symmetry preserving the region implementing is intertwining with the restricted
  automorphisms; implementers exist, are unique up to phases and all give the index; complementary
  regions have opposite indices; on a qutrit the class of order three is told from its inverse.
* The identity implements the trivial symmetry and not the flip of all sites in the representation
  of the all-zero state.
* The all-zero state has index zero for every symmetry fixing the first basis vector, and so not
  the class of the Pauli matrices.
-/

namespace Quantum.Lattice.ProjectiveIndexSanity

open groupCohomology Representation
open scoped InnerProductSpace ComplexOrder

universe u

section cohomology

variable {G : Type} [Group G] {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]

/-- A class exists exactly when the family is projective. -/
theorem exists_class_iff [Nontrivial R] (v : G → unitary R) :
    (∃ κ, HasProjectiveClass v κ) ↔ IsProjectiveUnitary v :=
  ⟨fun ⟨_, h⟩ g k =>
    let ⟨_, hc, _⟩ := hasProjectiveClass_iff.1 h
    ⟨_, hc g k⟩,
    HasProjectiveClass.exists_class v⟩

/-- A homomorphism has class zero. -/
theorem class_monoidHom (f : G →* unitary R) :
    HasProjectiveClass (fun g => f g) (0 : H2 (Rep.trivial ℤ G (Additive Circle))) := by
  refine hasProjectiveClass_iff.2 ⟨0, fun g h => ?_, map_zero _⟩
  show (f g : R) * f h = ((1 : Circle) : ℂ) • (f (g * h) : R)
  simp

/-- Multiplying by phases keeps the class, and there is one class only. -/
theorem class_phases [Nontrivial R] {v : G → unitary R} (z : G → Circle) {v' : G → unitary R}
    (hz : ∀ g, (v' g : R) = (z g : ℂ) • (v g : R))
    {κ κ' : H2 (Rep.trivial ℤ G (Additive Circle))} (h : HasProjectiveClass v κ)
    (h' : HasProjectiveClass v' κ') : κ = κ' :=
  HasProjectiveClass.eq_of_smul h h' fun g => ⟨z g, hz g⟩

/-- The Pauli matrices have a class other than zero. -/
theorem class_pauli : ∃ κ : H2 (Rep.trivial ℤ (Multiplicative (ZMod 2 × ZMod 2)) (Additive Circle)),
    κ ≠ 0 ∧ HasProjectiveClass
      (fun g => (⟨ProjectiveUnitarySanity.pauli g, ProjectiveUnitarySanity.pauli_mem g⟩ :
        unitary (Matrix (Fin 2) (Fin 2) ℂ))) κ := by
  obtain ⟨κ, hκ⟩ := HasProjectiveClass.exists_class _ ProjectiveUnitarySanity.pauli_projective.1
  refine ⟨κ, fun h0 => ?_, hκ⟩
  obtain ⟨c, hc, rfl⟩ := hasProjectiveClass_iff.1 hκ
  obtain ⟨f, hf⟩ := (H2π_eq_zero_iff c).1 h0
  have hsymm : ∀ g h, c (g, h) = c (h, g) := fun g h => by
    rw [← congrFun hf (g, h), ← congrFun hf (h, g)]
    show f h - f (g * h) + f g = f g - f (h * g) + f h
    rw [mul_comm g h]
    abel
  have h1 := hc (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
  rw [hsymm, mul_comm (Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))),
    ← hc (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))] at h1
  have := congrFun₂ h1 0 1
  simp [ProjectiveUnitarySanity.pauli, Matrix.mul_apply, Fin.sum_univ_two] at this
  norm_num at this

/-- A family with `u 1 = 1` has a class exactly by being a projective unitary representation of a
normalised 2-cocycle of that class. -/
theorem class_iff_of_map_one [Nontrivial R] {u : G → unitary R} (h1 : u 1 = 1)
    (κ : H2 (Rep.trivial ℤ G (Additive Circle))) :
    HasProjectiveClass u κ ↔ ∃ (σ : G → G → Circle)
      (hσ : ∀ g h k, σ g h * σ (g * h) k = σ h k * σ g (h * k)),
      (∀ g, σ g 1 = 1 ∧ σ 1 g = 1) ∧
        (∀ g h, (u g : R) * u h = (σ g h : ℂ) • (u (g * h) : R)) ∧
        H2π _ (circleCocycle σ hσ) = κ := by
  constructor
  · rintro ⟨σ, hσ, z, hn, hu, hκ⟩
    have e := hu 1 1
    simp only [mul_one, h1, OneMemClass.coe_one, smul_mul_smul_comm, (hn 1).1, Circle.coe_one,
      one_smul] at e
    have hz : z = 1 := mul_left_cancel (a := z)
      (circle_eq_of_smul_eq (u := (1 : unitary R))
        (by simpa only [OneMemClass.coe_one, Circle.coe_mul, mul_one] using e))
    subst hz
    exact ⟨σ, hσ, hn, fun g h => by simpa only [Circle.coe_one, one_smul] using hu g h, hκ⟩
  · rintro ⟨σ, hσ, hn, hu, hκ⟩
    exact ⟨σ, hσ, 1, hn, fun g h => by simpa only [Circle.coe_one, one_smul] using hu g h, hκ⟩

/-- After one rephasing the unit of the group is sent to the unit, as in a projective unitary
representation. -/
theorem class_map_one {u : G → unitary R} {κ : H2 (Rep.trivial ℤ G (Additive Circle))}
    (h : HasProjectiveClass u κ) : ∃ z : Circle, (z : ℂ) • (u 1 : R) = 1 := by
  obtain ⟨σ, hσ, z, hn, hu, -⟩ := h
  refine ⟨z, ?_⟩
  have e := hu 1 1
  rw [mul_one, (hn 1).1, Circle.coe_one, one_smul] at e
  have hm : star ((z : ℂ) • (u 1 : R)) * ((z : ℂ) • (u 1 : R)) = 1 := by
    rw [star_smul, smul_mul_smul_comm, Unitary.coe_star_mul_self, Complex.star_def,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  rw [← one_mul ((z : ℂ) • (u 1 : R)), ← hm, mul_assoc, e]

/-- Rephasing each element keeps the class, also at the identity. -/
theorem class_rephase [Nontrivial R] {v : G → unitary R} (z : G → Circle) {v' : G → unitary R}
    (hz : ∀ g, (v' g : R) = (z g : ℂ) • (v g : R))
    {κ : H2 (Rep.trivial ℤ G (Additive Circle))} (h : HasProjectiveClass v κ) :
    HasProjectiveClass v' κ := by
  have hv : IsProjectiveUnitary v := (exists_class_iff v).1 ⟨κ, h⟩
  obtain ⟨κ', hκ'⟩ := HasProjectiveClass.exists_class v' fun g k => by
    obtain ⟨c, hc⟩ := hv g k
    refine ⟨z g * z k * c / z (g * k), ?_⟩
    rw [hz, hz, hz, smul_mul_smul_comm, hc, smul_smul, smul_smul, ← Circle.coe_mul,
      ← Circle.coe_mul, ← Circle.coe_mul, div_mul_cancel]
  rwa [h.eq_of_smul hκ' fun g => ⟨z g, hz g⟩]

/-- Clock and shift have the class of their phases: the sign convention is `u g u h = c (g, h) u (g h)`. -/
theorem class_clockShift :
    HasProjectiveClass (clockShift 3)
      (H2π (Rep.trivial ℤ (Multiplicative (ZMod 3 × ZMod 3)) (Additive Circle))
        (clockShiftCocycle 3)) :=
  hasProjectiveClass_iff.2 ⟨_, clockShift_mul 3, rfl⟩

/-- The class of the phases of the Pauli matrices is not zero. -/
theorem class_clockShift_ne_zero :
    H2π (Rep.trivial ℤ (Multiplicative (ZMod 2 × ZMod 2)) (Additive Circle))
      (clockShiftCocycle 2) ≠ 0 :=
  clockShiftClass_ne_zero 2 le_rfl

end cohomology

section implementers

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {G : Type*}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The identity implements the trivial symmetry. -/
theorem implements_trivial (Γ : Set V) (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    hι.Implements Γ (fun _ : G => StarAlgEquiv.refl ℂ A) ρ (fun _ => 1) := by
  intro g a b hab
  rw [show b = a from Subtype.ext hab]
  simp

/-- An inner symmetry by unitaries of the region is implemented by their images. -/
theorem implements_inner (Γ : Set V) (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)) (w : G → unitary A)
    (hw : ∀ g, (w g : A) ∈ hι.regionAlgebra Γ) (u : G → unitary (K →L[ℂ] K))
    (hu : ∀ g, (u g : K →L[ℂ] K) = ρ ⟨w g, hw g⟩) :
    hι.Implements Γ (fun g => Unitary.conjStarAlgAut ℂ A (w g)) ρ u := by
  intro g a b hab
  rw [show b = ⟨w g, hw g⟩ * a * star ⟨(w g : A), hw g⟩ from
    Subtype.ext (hab.trans (Unitary.conjStarAlgAut_apply _ _)), map_mul, map_mul, map_star, hu]

/-- For a symmetry that maps the algebra of the region onto itself implementing is the source's
relation: the representation after the restricted automorphism is the conjugated representation. -/
theorem implements_iff_restrict (Γ : Set V) (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (β : G → A ≃⋆ₐ[ℂ] A) (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ) :
    ∃ f : G → (hι.regionAlgebra Γ ≃⋆ₐ[ℂ] hι.regionAlgebra Γ),
      (∀ g a, (f g a : A) = β g a) ∧ ∀ u : G → unitary (K →L[ℂ] K),
        hι.Implements Γ β ρ u ↔ ∀ g, ρ.comp (f g).toStarAlgHom =
          (Unitary.conjStarAlgAut ℂ (K →L[ℂ] K) (u g)).toStarAlgHom.comp ρ :=
  IsQuasiLocalAlgebra.exists_restriction_implements_iff hβ

/-- Implementers times phases implement. -/
theorem implements_rephase (Γ : Set V) (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K))
    (β : G → A ≃⋆ₐ[ℂ] A) {u u' : G → unitary (K →L[ℂ] K)} (h : hι.Implements Γ β ρ u)
    (z : G → Circle) (hz : ∀ g, (u' g : K →L[ℂ] K) = (z g : ℂ) • (u g : K →L[ℂ] K)) :
    hι.Implements Γ β ρ u' :=
  h.circle_smul z hz

end implementers

section choices

variable {V : Type} [DecidableEq V] {d : V → ℕ} {A : Type} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι) {G : Type} [Group G]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- On an irreducible representation quasi-equivalent to a GNS representation of the restriction
of an invariant state the symmetry has implementers, each unique up to a phase; multiplied by any
phases they still give the index. -/
theorem index_rephase {Γ : Set V} {β : G → A ≃⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra Γ, β g (β h a) = β (g * h) a)
    (hinv : ∀ g a, ω (β g a) = ω a) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : hι.regionAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    (hπ : π.IsGNSTriple (hι.restrictRegion Γ ω) Ω)
    {ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)} (hρ : ρ.IsIrreducibleRep)
    (he : ρ.IsQuasiEquivalent π) :
    (∃ w, hι.Implements Γ β ρ w) ∧
      ∀ w w' : G → unitary (K →L[ℂ] K), hι.Implements Γ β ρ w → hι.Implements Γ β ρ w' →
        (∀ g, ∃ z : Circle, (w' g : K →L[ℂ] K) = (z : ℂ) • (w g : K →L[ℂ] K)) ∧
          ∃ κ, HasProjectiveClass w κ ∧ HasProjectiveClass w' κ ∧
            hι.IsSymmetryIndex Γ β ω κ := by
  refine ⟨IsQuasiLocalAlgebra.exists_implements hβ hinv hπ hρ he, fun w w' hw hw' => ?_⟩
  have hu := fun g => IsQuasiLocalAlgebra.Implements.exists_circle_smul hβ hρ hw hw' g
  have := hρ.1
  obtain ⟨κ, hκ⟩ := HasProjectiveClass.exists_class w fun g h =>
    IsQuasiLocalAlgebra.Implements.exists_circle_smul_mul hβ hgrp hρ hw g h
  choose z hz using hu
  exact ⟨fun g => ⟨z g, hz g⟩, κ, hκ, class_rephase z hz hκ,
    H, inferInstance, inferInstance, inferInstance, π, Ω, K, inferInstance, inferInstance,
    inferInstance, ρ, w, hπ, hρ, he, hw, hκ⟩

/-- The indices of a pure invariant split state on complementary regions are opposite. -/
theorem index_compl {Γ : Set V} {β : G → A ≃⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsPureState ω) (hinv : ∀ g a, ω (β g a) = ω a) (hs : hι.IsSplit Γ ω)
    (hgrp : ∀ g h a, β g (β h a) = β (g * h) a)
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    (hβ' : ∀ g, β g '' (hι.regionAlgebra Γᶜ : Set A) = hι.regionAlgebra Γᶜ)
    {κ κ' : H2 (Rep.trivial ℤ G (Additive Circle))} (hκ : hι.IsSymmetryIndex Γ β ω κ)
    (hκ' : hι.IsSymmetryIndex Γᶜ β ω κ') : κ' = -κ :=
  hκ.eq_neg_of_compl hω hinv hs hgrp hβ hβ' hκ'

end choices

section chain

variable {A : Type} [CStarAlgebra A] {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}

/-- In the representation of the all-zero state the identity does not implement the flip. -/
theorem not_implements_flip (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ (β : Unit → A ≃⋆ₐ[ℂ] A) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (π : hι.regionAlgebra (Set.Ici 0) →⋆ₐ[ℂ] (H →L[ℂ] H)),
      ¬ hι.Implements (Set.Ici 0) β π (fun _ => 1) := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  have hflip : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  obtain ⟨β, hβ⟩ := hι.exists_siteAut (fun _ => ⟨_, hflip⟩)
  obtain ⟨H, _, _, _, π, Ω, -, hΩ⟩ := hω.isState.exists_gns
  refine ⟨fun _ => β, H, inferInstance, inferInstance, inferInstance,
    π.comp (hι.regionAlgebra (Set.Ici 0)).subtype, fun h => ?_⟩
  have hm : ∀ a : VolumeOp (fun _ => 2) ({0} : Finset ℤ),
      ι {0} a ∈ hι.regionAlgebra (Set.Ici 0) := fun a => hι.apply_mem_regionAlgebra (by simp) a
  have := h () ⟨_, hm (vacuumProj 2 {0})⟩ ⟨_, hm _⟩ (hβ {0} (vacuumProj 2 {0})).symm
  simp only [StarAlgHom.comp_apply, StarSubalgebra.coe_subtype, OneMemClass.coe_one, star_one,
    one_mul, mul_one] at this
  have h2 := congrArg (fun T => ⟪Ω, T Ω⟫_ℂ) this
  simp only [← hΩ, hω.apply_proj, hω.apply_local] at h2
  rw [vacuumProj, star_productOp, productOp_mul, productOp_mul, opMatrix_productOp] at h2
  simp [Matrix.mul_apply, Matrix.star_apply, Matrix.single, Matrix.vecHead,
    Matrix.vecTail] at h2

/-- The restriction of the all-zero state to a region is pure. -/
theorem restrict_vacuum_pure {V : Type*} [DecidableEq V] {A : Type u} [CStarAlgebra A]
    {ι : ∀ X : Finset V, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra (fun _ => 2) ι)
    {ω : A →ₗ[ℂ] ℂ} (hω : IsVacuum ι ω) (Γ : Set V) :
    letI : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
    letI : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
    CStarAlgebra.IsPureState (hι.restrictRegion Γ ω) := by
  have := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  refine ⟨⟨fun a => hω.isState.apply_star_mul_self_nonneg (a : A), hω.isState.apply_one⟩,
    fun φ hφ ψ hψ ⟨s, t, hs, ht, hst, he⟩ => ?_⟩
  have hp : ∀ (X : Finset V) (hX : (X : Set V) ⊆ Γ),
      IsStarProjection (⟨_, hι.apply_mem_regionAlgebra hX (vacuumProj 2 X)⟩ :
        hι.regionAlgebra Γ) := fun X _ =>
    have h := (isStarProjection_vacuumProj (n := 2) X).map (ι X)
    ⟨Subtype.ext h.isIdempotentElem.eq, Subtype.ext h.isSelfAdjoint.star_eq⟩
  have h1 : ∀ (X : Finset V) (hX : (X : Set V) ⊆ Γ),
      φ ⟨_, hι.apply_mem_regionAlgebra hX (vacuumProj 2 X)⟩ = 1 := fun X hX => by
    set p : hι.regionAlgebra Γ := ⟨_, hι.apply_mem_regionAlgebra hX (vacuumProj 2 X)⟩
    have key : ∀ χ : hι.regionAlgebra Γ →ₗ[ℂ] ℂ, CStarAlgebra.IsState χ →
        0 ≤ 1 - (χ p).re ∧ (χ p).im = 0 := by
      intro χ hχ
      have h1 := Complex.nonneg_iff.1 (hχ.apply_star_mul_self_nonneg (1 - p))
      rw [(hp X hX).one_sub.isSelfAdjoint.star_eq, (hp X hX).one_sub.isIdempotentElem.eq, map_sub,
        hχ.apply_one] at h1
      simp at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have e : s * (φ p).re + t * (ψ p).re = 1 := by
      have := congrArg Complex.re (LinearMap.congr_fun he p)
      rw [show hι.restrictRegion Γ ω p = 1 from hω.apply_proj X] at this
      simpa [Complex.real_smul] using this
    obtain ⟨k1, k2⟩ := key φ hφ
    obtain ⟨k3, -⟩ := key ψ hψ
    refine Complex.ext ?_ (by simpa using k2)
    simp only [Complex.one_re]
    nlinarith
  have hloc : ∀ (X : Finset V) (hX : (X : Set V) ⊆ Γ) (x : VolumeOp (fun _ => 2) X),
      φ ⟨_, hι.apply_mem_regionAlgebra hX x⟩ = ω (ι X x) := fun X hX x => by
    have c := fun y => hφ.apply_compress (hp X hX) (h1 X hX) y
    rw [← (c _).1, ← (c (_ * _)).2]
    have e : (⟨_, hι.apply_mem_regionAlgebra hX (vacuumProj 2 X)⟩ : hι.regionAlgebra Γ) *
        ⟨_, hι.apply_mem_regionAlgebra hX x⟩ *
        ⟨_, hι.apply_mem_regionAlgebra hX (vacuumProj 2 X)⟩ =
        opMatrix x (fun _ => 0) (fun _ => 0) •
          ⟨_, hι.apply_mem_regionAlgebra hX (vacuumProj 2 X)⟩ := Subtype.ext <| by
      show ι X _ * ι X x * ι X _ = _ • ι X (vacuumProj 2 X)
      rw [← map_mul, ← map_mul, vacuumProj_mul_mul, map_smul]
    rw [e, map_smul, h1 X hX, smul_eq_mul, mul_one, hω.apply_local]
  have hcφ : Continuous φ :=
    AddMonoidHomClass.continuous_of_bound φ 1 fun a => by simpa using hφ.norm_apply_le a
  have hcω : Continuous (hι.restrictRegion Γ ω) :=
    (IsVacuum.continuous_of_isState hω.isState).comp continuous_subtype_val
  refine LinearMap.coe_injective (Continuous.ext_on
    (s := {a | ∃ (X : Finset V) (x : VolumeOp (fun _ => 2) X), (X : Set V) ⊆ Γ ∧ ι X x = a.1})
    (fun a => Metric.mem_closure_iff.2 fun ε hε => ?_) hcφ hcω ?_)
  · obtain ⟨X, x, hX, hx⟩ := hι.exists_norm_sub_apply_lt a.2 hε
    exact ⟨⟨_, hι.apply_mem_regionAlgebra hX x⟩, ⟨X, x, hX, rfl⟩,
      by rwa [Subtype.dist_eq, dist_eq_norm]⟩
  · rintro ⟨a, ha⟩ ⟨X, x, hX, rfl⟩
    exact hloc X hX x

/-- The all-zero state has index zero for every symmetry that fixes the first basis vector, and
no other. -/
theorem index_vacuum (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) {G : Type} [Group G]
    (U : G →* Matrix.unitaryGroup (Fin 2) ℂ)
    (hU : ∀ g, (U g : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single 0 0 1 *
      star (U g : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.single 0 0 1)
    {β : G → A ≃⋆ₐ[ℂ] A} (hβ : hι.IsOnSiteAction U Set.univ β) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsVacuum ι ω) :
    hι.IsSymmetryIndex (Set.Ici 0) β ω 0 ∧
      ∀ κ, hι.IsSymmetryIndex (Set.Ici 0) β ω κ → κ = 0 := by
  have himg := fun g => hβ.image_regionAlgebra g (Set.Ici 0)
  have hgrp : ∀ g h, ∀ a ∈ hι.regionAlgebra (Set.Ici (0 : ℤ)), β g (β h a) = β (g * h) a :=
    fun g h a _ => hβ.apply_apply g h a
  have hinv := hω.invariant hβ hU
  suffices h0 : hι.IsSymmetryIndex (Set.Ici 0) β ω 0 from
    ⟨h0, fun κ hκ => (IsQuasiLocalAlgebra.existsUnique_isSymmetryIndex himg hgrp
      (hω.isPureState hι) hinv (hω.isSplit hι _)).unique hκ h0⟩
  have hcl : IsClosed (hι.regionAlgebra (Set.Ici 0) : Set A) := hι.isClosed_regionAlgebra _
  let _ : CStarAlgebra (hι.regionAlgebra (Set.Ici 0)) :=
    StarSubalgebra.cstarAlgebra (hι.regionAlgebra (Set.Ici 0))
  have hpure := restrict_vacuum_pure hι hω (Set.Ici (0 : ℤ))
  obtain ⟨H, _, _, _, π₀, Ω₀, -, hΩ₀⟩ := hpure.1.exists_gns
  obtain ⟨L, _, _, _, π, Ω, hπ⟩ :=
    StarAlgHom.exists_isGNSTriple_of_vector π₀ Ω₀ _ fun a => (hΩ₀ a).symm
  choose f hf using fun g =>
    IsQuasiLocalAlgebra.exists_restrictAut (hι.regionAlgebra (Set.Ici 0)) (β g) (himg g)
  have hφ : ∀ g a, hι.restrictRegion (Set.Ici 0) ω (f g a) = hι.restrictRegion (Set.Ici 0) ω a :=
    fun g a => by
      show ω (f g a : A) = ω (a : A)
      rw [hf, hinv]
  choose W hW hWu using fun g => hπ.existsUnique_implementer (f g) (hφ g)
  have hmul : ∀ g h, W (g * h) = W g * W h := fun g h => (hWu _ _ fun a => by
    rw [Submonoid.coe_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hW, hW,
      show f (g * h) a = f g (f h a) from Subtype.ext (by rw [hf, hf, hf, hgrp g h a a.2])]).symm
  refine ⟨L, inferInstance, inferInstance, inferInstance, π, Ω, L, inferInstance, inferInstance,
    inferInstance, π, W, hπ, hpure.isIrreducibleRep hπ, ⟨StarAlgEquiv.refl _ _, fun _ _ h => h⟩,
    fun g a b hab => ?_, class_monoidHom (MonoidHom.mk' W hmul)⟩
  rw [show b = f g a from Subtype.ext (hab.trans (hf g a).symm), hπ.conj_apply (hW g) a]

/-- The all-zero state does not have the class of the Pauli matrices as index. -/
theorem index_vacuum_ne_pauli (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ (β : Multiplicative (ZMod 2 × ZMod 2) → A ≃⋆ₐ[ℂ] A) (ω : A →ₗ[ℂ] ℂ)
      (κ : H2 (Rep.trivial ℤ (Multiplicative (ZMod 2 × ZMod 2)) (Additive Circle))),
      hι.IsSymmetryIndex (Set.Ici 0) β ω 0 ∧ ¬ hι.IsSymmetryIndex (Set.Ici 0) β ω κ := by
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  obtain ⟨β, hβ, -⟩ := hι.existsUnique_isOnSiteAction
    (1 : Multiplicative (ZMod 2 × ZMod 2) →* Matrix.unitaryGroup (Fin 2) ℂ) Set.univ
  obtain ⟨κ, hκ, -⟩ := class_pauli
  obtain ⟨h0, huniq⟩ := index_vacuum hι _ (fun g => by simp) hβ hω
  exact ⟨β, ω, κ, h0, fun h => hκ (huniq κ h)⟩

end chain

section pair

open BellPair

/-- Two qubits in the Bell state have for the Pauli symmetry and one of the sites exactly one
index, the class of the phases of the Pauli matrices, which is not zero. -/
theorem index_bellPair :
    BellPair.isQuasiLocalAlgebra.IsSymmetryIndex {true} flip state
        (H2π (Rep.trivial ℤ (Multiplicative (ZMod 2 × ZMod 2)) (Additive Circle))
          (clockShiftCocycle 2)) ∧
      ∀ κ, BellPair.isQuasiLocalAlgebra.IsSymmetryIndex {true} flip state κ →
        κ = H2π (Rep.trivial ℤ (Multiplicative (ZMod 2 × ZMod 2)) (Additive Circle))
          (clockShiftCocycle 2) := by
  classical
  let S := BellPair.isQuasiLocalAlgebra.regionAlgebra {true}
  let π : S →⋆ₐ[ℂ] Pair := S.subtype
  have hπ : π.IsGNSTriple (BellPair.isQuasiLocalAlgebra.restrictRegion {true} state) vec :=
    ⟨fun b => rfl, fun v => by
      obtain ⟨a, ha⟩ := cyclic v
      exact subset_closure ⟨⟨_, mem_regionAlgebra_iff.2 ⟨a, rfl⟩⟩, ha⟩⟩
  let j : VolumeOp (fun _ : Bool => 2) {true} →⋆ₐ[ℂ] S :=
    (embed {true}).codRestrict S fun a => mem_regionAlgebra_iff.2 ⟨a, rfl⟩
  have hj : Function.Bijective j :=
    ⟨fun a b h => BellPair.isQuasiLocalAlgebra.injective _ (congrArg Subtype.val h),
      fun ⟨x, hx⟩ => by
        obtain ⟨a, ha⟩ := mem_regionAlgebra_iff.1 hx
        exact ⟨a, Subtype.ext ha⟩⟩
  let ρ : S →⋆ₐ[ℂ] VolumeOp (fun _ : Bool => 2) {true} :=
    (StarAlgEquiv.ofBijective j hj).symm.toStarAlgHom
  have hρj : ∀ a, ρ (j a) = a := fun a => (StarAlgEquiv.ofBijective j hj).symm_apply_apply a
  have hjρ : ∀ b : S, embed {true} (ρ b) = (b : Pair) := fun b =>
    congrArg Subtype.val ((StarAlgEquiv.ofBijective j hj).apply_symm_apply b)
  have hirr : ρ.IsIrreducibleRep := by
    refine ⟨⟨0, EuclideanSpace.single (fun _ => 0) 1, fun h => by
      simpa using congrArg (fun v => v fun _ => (0 : Fin 2)) h⟩, fun T _ hT => or_iff_not_imp_left.2
        fun hne => Submodule.eq_top_iff'.2 fun y => ?_⟩
    obtain ⟨x, hx, hx0⟩ := T.exists_mem_ne_zero_of_ne_bot hne
    have key := hT (j ((innerSL ℂ x).smulRight y)) x hx
    rw [hρj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] at key
    exact (T.smul_mem_iff (by simpa using hx0)).1 key
  have hgen : ∀ x, x ∈ ρ.generatedVonNeumannAlgebra := fun x => by
    rw [← hρj x]
    exact ρ.apply_mem_generatedVonNeumannAlgebra _
  have hmem : ∀ a, embed {true} a ∈ π.generatedVonNeumannAlgebra := fun a =>
    π.apply_mem_generatedVonNeumannAlgebra (j a)
  have he : ρ.IsQuasiEquivalent π := by
    let f : ρ.generatedVonNeumannAlgebra.toStarSubalgebra →⋆ₐ[ℂ]
        π.generatedVonNeumannAlgebra.toStarSubalgebra :=
      ((embed {true}).comp ρ.generatedVonNeumannAlgebra.toStarSubalgebra.subtype).codRestrict _
        fun a => hmem _
    refine ⟨StarAlgEquiv.ofBijective f ⟨fun a b h => Subtype.ext
      (BellPair.isQuasiLocalAlgebra.injective _ (congrArg Subtype.val h)), fun ⟨y, hy⟩ => ?_⟩,
      fun b x hx => ?_⟩
    · obtain ⟨a, ha⟩ := exists_of_commute fun c => by
        have hc : ∀ z ∈ Set.range π, z * embed {false} c = embed {false} c * z ∧
            star z * embed {false} c = embed {false} c * star z := by
          rintro _ ⟨b, rfl⟩
          have hb : ∀ b : S, Commute (b : Pair) (embed {false} c) := fun b =>
            BellPair.isQuasiLocalAlgebra.commute_of_mem_regionAlgebra
              (Γ' := {false}) (by simp) b.2
              (BellPair.isQuasiLocalAlgebra.apply_mem_regionAlgebra (by simp) c)
          exact ⟨hb b, by rw [← map_star]; exact hb (star b)⟩
        exact (((StarSubalgebra.mem_centralizer_iff ℂ).1 hy) _
          ((StarSubalgebra.mem_centralizer_iff ℂ).2 hc)).1.symm
      exact ⟨⟨a, hgen a⟩, Subtype.ext ha⟩
    · show embed {true} (x : VolumeOp (fun _ : Bool => 2) {true}) = π b
      rw [hx]
      exact hjρ b
  have himp : BellPair.isQuasiLocalAlgebra.Implements {true} flip ρ (pauli {true}) := by
    intro g a b hab
    refine BellPair.isQuasiLocalAlgebra.injective {true} ?_
    rw [← flip_embed, hjρ, hjρ, hab]
  have hcl : HasProjectiveClass (pauli {true})
      (H2π (Rep.trivial ℤ (Multiplicative (ZMod 2 × ZMod 2)) (Additive Circle))
        (clockShiftCocycle 2)) :=
    hasProjectiveClass_iff.2 ⟨_, fun g h => (pauli_mul {true} g h).trans (by
      rw [show ({true} : Finset Bool).card = 1 from rfl, pow_one]; rfl), rfl⟩
  refine ⟨⟨_, inferInstance, inferInstance, inferInstance, π, vec, _, inferInstance, inferInstance,
    inferInstance, ρ, pauli {true}, hπ, hirr, he, himp, hcl⟩, ?_⟩
  rintro κ ⟨H', _, _, _, π', Ω', K', _, _, _, ρ', w', hπ', hρ', he', hw', hκ'⟩
  exact IsQuasiLocalAlgebra.eq_of_hasProjectiveClass flip_image hπ' hρ' he' hw' hκ' hπ hirr he himp hcl

end pair

section qutrit

open QutritSite

/-- On one qutrit the class of clock and shift, of order three, is the index, and its inverse is
not: the orientation of the cocycle is that of `u g * u h = σ g h • u (g * h)`. -/
theorem index_qutrit :
    QutritSite.isQuasiLocalAlgebra.IsSymmetryIndex Set.univ symmetry QutritSite.state
        (H2π (Rep.trivial ℤ (Multiplicative (ZMod 3 × ZMod 3)) (Additive Circle))
          (clockShiftCocycle 3)) ∧
      ¬ QutritSite.isQuasiLocalAlgebra.IsSymmetryIndex Set.univ symmetry QutritSite.state
        (-H2π (Rep.trivial ℤ (Multiplicative (ZMod 3 × ZMod 3)) (Additive Circle))
          (clockShiftCocycle 3)) := by
  have hπ : rep.IsGNSTriple (QutritSite.isQuasiLocalAlgebra.restrictRegion Set.univ QutritSite.state)
      QutritSite.vec :=
    ⟨fun b => rfl, fun v => by
      obtain ⟨a, ha⟩ := QutritSite.cyclic v
      exact subset_closure ⟨⟨a, mem_regionAlgebra a⟩, ha⟩⟩
  have he : rep.IsQuasiEquivalent rep := ⟨StarAlgEquiv.refl _ _, fun _ _ h => h⟩
  have hcl : HasProjectiveClass QutritSite.clockShift
      (H2π (Rep.trivial ℤ (Multiplicative (ZMod 3 × ZMod 3)) (Additive Circle))
        (clockShiftCocycle 3)) :=
    hasProjectiveClass_iff.2 ⟨_, QutritSite.clockShift_mul, rfl⟩
  refine ⟨⟨_, inferInstance, inferInstance, inferInstance, rep, QutritSite.vec, _, inferInstance,
    inferInstance, inferInstance, rep, QutritSite.clockShift, hπ, isIrreducibleRep, he,
    rep_symmetry, hcl⟩, ?_⟩
  rintro ⟨H', _, _, _, π', Ω', K', _, _, _, ρ', w', hπ', hρ', he', hw', hκ'⟩
  have h := IsQuasiLocalAlgebra.eq_of_hasProjectiveClass symmetry_image hπ isIrreducibleRep he
    rep_symmetry hcl hπ' hρ' he' hw' hκ'
  rw [eq_neg_iff_add_eq_zero, ← map_add] at h
  obtain ⟨f, hf⟩ := (H2π_eq_zero_iff _).1 h
  let g : Multiplicative (ZMod 3 × ZMod 3) := Multiplicative.ofAdd (0, 1)
  let k : Multiplicative (ZMod 3 × ZMod 3) := Multiplicative.ofAdd (1, 0)
  have e : (clockShiftPhase 3 g k * clockShiftPhase 3 g k : Circle) =
      clockShiftPhase 3 k g * clockShiftPhase 3 k g := by
    refine Additive.ofMul.injective ?_
    show (clockShiftCocycle 3 + clockShiftCocycle 3 : _) (g, k) =
      (clockShiftCocycle 3 + clockShiftCocycle 3 : _) (k, g)
    rw [← congrFun hf (g, k), ← congrFun hf (k, g)]
    show f k - f (g * k) + f g = f g - f (k * g) + f k
    rw [mul_comm g k]
    abel
  simp only [clockShiftPhase, g, k, ← AddChar.map_add_eq_mul] at e
  exact absurd (ZMod.injective_toCircle e) (by decide)

end qutrit

end Quantum.Lattice.ProjectiveIndexSanity
