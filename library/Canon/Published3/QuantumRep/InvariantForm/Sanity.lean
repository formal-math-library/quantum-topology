/-
Tests for the invariant Hermitian forms on the state space of a surface.
-/
import Canon.Published3.QuantumRep.InvariantForm
import Canon.WRT.SkeinHermitianForm.Sanity
import Canon.Lemmas.Export.TQFT.CliffordTorus
import Canon.Lemmas.Links3.QuantumRep.SphereForm
import Canon.Lemmas.WRT.SkeinLines

/-!
# Tests for `Published3.QuantumRep.IsInvariantForm`

The law for all skeins, with the conjugation of the coefficients; stable complements; uniqueness up
to a real factor where the operators give all endomorphisms. The Hermitian form of the theory is
invariant. Examples: the sphere, the torus at a tenth root of unity, every surface at a sixth root
of unity. The form zero is none.
-/

namespace Published3.QuantumRep

open scoped Manifold ContDiff
open Skein _root_.QuantumRep _root_.WRT _root_.WRT.HeegaardSplitting

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g} {A : ℂˣ}
  {B B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- The square norm `B(v, v)` of every vector is real. -/
theorem IsInvariantForm.im_self (hB : IsInvariantForm s A B) (v : BHMVSpace s ℂ A) :
    (B v v).im = 0 :=
  Complex.conj_eq_iff_im.1 (hB.1 v v).symm

/-- The form zero is not invariant, since the vector of the empty link is not zero. -/
theorem not_isInvariantForm_zero : ¬ IsInvariantForm s A 0 := fun h =>
  s.mk_mk_empty_ne_zero ℂ A (h.2.1.1 _ fun _ => rfl)

/-- Real multiples of an invariant form are invariant. -/
theorem IsInvariantForm.smul (hB : IsInvariantForm s A B) {c : ℝ} (hc : c ≠ 0) :
    IsInvariantForm s A ((c : ℂ) • B) := by
  refine ⟨fun v w => ?_, ⟨fun v hv => hB.2.1.1 v fun w => ?_, fun w hw => hB.2.1.2 w fun v => ?_⟩,
    fun L L' h v w => ?_⟩
  · simp [hB.1 v w]
  · simpa [hc] using hv w
  · simpa [hc] using hw v
  · simp [hB.2.2 L L' h v w]

/-- Multiples by `i` are not. -/
theorem IsInvariantForm.not_smul_I (hB : IsInvariantForm s A B) :
    ¬ IsInvariantForm s A (Complex.I • B) := fun h => by
  refine not_isInvariantForm_zero ((LinearMap.ext₂ fun v w => ?_ : B = 0) ▸ hB)
  have h1 := h.1 v w
  simp only [LinearMap.smul_apply, smul_eq_mul, map_mul, Complex.conj_I, hB.1 v w] at h1
  have h2 : starRingEnd ℂ (B v w) = 0 := by
    have h3 : (2 * Complex.I) * starRingEnd ℂ (B v w) = 0 := by linear_combination h1
    simpa using h3
  simpa using h2

private theorem apply_mirrorConj [T2Space F]
    (hadj : ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) → ∀ v w,
        B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
          B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w))
    (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (x : SkeinModule (thickenedOrientation oF) ℂ A) (v w : BHMVSpace s ℂ A) :
    B (skeinOperator s ℂ A x v) w = B v (skeinOperator s ℂ A (mirrorConj oF hA x) w) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  induction x using SkeinModule.induction_on with
  | hmk L =>
    rw [mirrorConj_mk oF hA (SkeinAlgebra.coe_map_heightMirror oF L)]
    exact hadj L _ (SkeinAlgebra.coe_map_heightMirror oF L) v w
  | hadd x y hx hy =>
    simp only [← hρ, map_add, LinearMap.add_apply] at hx hy ⊢
    rw [hx, hy]
  | hsmul r x hx =>
    simp only [← hρ, map_smul, map_smulₛₗ, LinearMap.smul_apply, starRingEnd_self_apply] at hx ⊢
    rw [hx]

/-- **All skeins.** At a parameter of absolute value one, the operators of a skein `x` and of its
image under the mirror map with conjugation of the coefficients are adjoint. -/
theorem IsInvariantForm.apply_mirrorConj [T2Space F] (hB : IsInvariantForm s A B)
    (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ))
    (x : SkeinModule (thickenedOrientation oF) ℂ A) (v w : BHMVSpace s ℂ A) :
    B (skeinOperator s ℂ A x v) w = B v (skeinOperator s ℂ A (mirrorConj oF hA x) w) :=
  QuantumRep.apply_mirrorConj hB.2.2 hA x v w

/-- The vectors orthogonal to a subspace that is stable under the operators of links form a stable
subspace. -/
theorem IsInvariantForm.apply_eq_zero [T2Space F] (hB : IsInvariantForm s A B)
    {W : Submodule ℂ (BHMVSpace s ℂ A)}
    (hW : ∀ L, ∀ w ∈ W, skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) w ∈ W)
    {v : BHMVSpace s ℂ A} (hv : ∀ w ∈ W, B v w = 0)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) {w : BHMVSpace s ℂ A} (hw : w ∈ W) :
    B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w = 0 := by
  rw [hB.2.2 L _ (SkeinAlgebra.coe_map_heightMirror oF L)]
  exact hv _ (hW _ w hw)

section Irreducible

variable (hsurj : ∀ X : Module.End ℂ (BHMVSpace s ℂ A), ∃ x, skeinOperator s ℂ A x = X)
include hsurj

/-- Where the operators of skeins are all the endomorphisms, a Hermitian form other than zero is
invariant as soon as mirror images are adjoint: it cannot be degenerate. -/
theorem isInvariantForm_of_ne_zero [T2Space F] (h0 : B ≠ 0)
    (hherm : ∀ v w, B w v = starRingEnd ℂ (B v w))
    (hadj : ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) → ∀ v w,
        B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
          B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w)) :
    IsInvariantForm s A B := by
  have hleft : B.SeparatingLeft := fun v hv => by
    by_contra hne
    refine h0 (LinearMap.ext₂ fun u w => ?_)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hne
    obtain ⟨x, hx⟩ := hsurj (f.smulRight u)
    have key : B (skeinOperator s ℂ A x v) w = 0 := by
      obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
      clear hx
      induction x using SkeinModule.induction_on with
      | hmk L => rw [hadj L _ (SkeinAlgebra.coe_map_heightMirror oF L), hv]
      | hadd x y hx hy =>
        simp only [← hρ, map_add, LinearMap.add_apply] at hx hy ⊢
        rw [hx, hy, add_zero]
      | hsmul r x hx =>
        simp only [← hρ, map_smul, LinearMap.smul_apply] at hx ⊢
        rw [hx, smul_zero]
    rwa [hx, LinearMap.smulRight_apply, hf, one_smul] at key
  refine ⟨hherm, ⟨hleft, fun w hw => hleft w fun v => ?_⟩, hadj⟩
  rw [hherm v w, hw, map_zero]

/-- **The Hermitian form of the theory** at an odd index is invariant, where the first handlebody
has meridians and the operators of skeins are all the endomorphisms. -/
theorem isInvariantForm_of_isBHMVHermitianForm [T2Space F] {p : ℕ}
    (hB : IsBHMVHermitianForm s p A B) (h0 : B ≠ 0) (hex : ∃ γ, s.IsMeridianSystem γ) :
    IsInvariantForm s A B := by
  refine isInvariantForm_of_ne_zero hsurj h0 hB.2.1 (hB.adjoint hex fun w => ?_)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ (s.mk_mk_empty_ne_zero ℂ A)
  obtain ⟨x, hx⟩ := hsurj (f.smulRight w)
  refine ⟨x, ?_⟩
  rw [hx, LinearMap.smulRight_apply]
  exact (congrArg (· • w) hf).trans (one_smul ℂ w)

/-- Where the operators of skeins are all the endomorphisms, an invariant form is determined up to
a real factor. -/
theorem IsInvariantForm.exists_eq_smul [T2Space F] (hB : IsInvariantForm s A B)
    (hB' : IsInvariantForm s A B') (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    ∃ c : ℝ, B' = (c : ℂ) • B := by
  -- a vector whose square norm is not zero
  obtain ⟨e, he⟩ : ∃ e, B e e ≠ 0 := by
    by_contra! h
    refine not_isInvariantForm_zero ((LinearMap.ext₂ fun v w => ?_ : B = 0) ▸ hB)
    have h1 := h (v + w)
    have h2 := h (v + Complex.I • w)
    simp only [map_add, LinearMap.add_apply, map_smul, map_smulₛₗ, LinearMap.smul_apply, h,
      smul_eq_mul, Complex.conj_I, mul_zero, zero_add, add_zero] at h1 h2
    have h3 : Complex.I * (2 * B v w) = 0 := by linear_combination Complex.I * h1 - h2
    simpa using h3
  -- the orthogonal projection onto its line
  obtain ⟨x, hx⟩ := hsurj (((B e e)⁻¹ • B.flip e).smulRight e)
  have hP : ∀ v, skeinOperator s ℂ A x v = ((B e e)⁻¹ * B v e) • e := fun v => by
    rw [hx]; rfl
  have hreal : starRingEnd ℂ (B e e) = B e e := (hB.1 e e).symm
  have hP' : ∀ v, skeinOperator s ℂ A (mirrorConj oF hA x) v = skeinOperator s ℂ A x v := by
    intro w
    rw [← sub_eq_zero]
    refine hB.2.1.1 _ fun v => ?_
    rw [hB.1 v, map_sub, ← hB.apply_mirrorConj hA, hP, hP]
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, map_inv₀, hreal,
      map_sub, starRingEnd_self_apply]
    rw [hB.1 w e, starRingEnd_self_apply]
    ring
  have hc : ∀ v, B' v e = (B e e)⁻¹ * B' e e * B v e := fun v => by
    have h := hB'.apply_mirrorConj hA x v e
    rw [hP', hP, hP, inv_mul_cancel₀ he, one_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [← h]
    ring
  obtain ⟨c, hce⟩ : ∃ c : ℝ, (B e e)⁻¹ * B' e e = c := by
    refine ⟨((B e e)⁻¹ * B' e e).re, (Complex.conj_eq_iff_re.1 ?_).symm⟩
    rw [map_mul, map_inv₀, hreal, ← hB'.1 e e]
  refine ⟨c, LinearMap.ext₂ fun v w => ?_⟩
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ
    (x := e) (by rintro rfl; simp at he)
  obtain ⟨y, hy⟩ := hsurj (f.smulRight w)
  have hw : skeinOperator s ℂ A y e = w := by
    rw [hy, LinearMap.smulRight_apply, hf, one_smul]
  have hyv : ∀ C : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ,
      IsInvariantForm s A C →
        C v w = starRingEnd ℂ (C e (skeinOperator s ℂ A (mirrorConj oF hA y) v)) := fun C hC => by
    rw [← hC.apply_mirrorConj hA, hw, ← hC.1]
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hyv _ hB, hyv _ hB', ← hB.1, ← hB'.1, hc, hce,
    smul_eq_mul]

end Irreducible

/-- At a root of `A² = A - 1`, a primitive sixth root of unity, every surface has a positive
definite invariant form. -/
theorem exists_isInvariantForm_of_sixth (s : HeegaardSplitting oF g) (hA : (A : ℂ) ^ 2 = A - 1) :
    ∃ B, IsInvariantForm s A B ∧ ∀ v, v ≠ 0 → 0 < (B v v).re := by
  obtain ⟨B, h1, h2, -, h4⟩ := s.exists_form_of_line (s.eq_smul_of_sixth hA) (fun _ => 1)
    (fun L => by rw [s.skeinOperator_eq_one_of_sixth hA, one_smul]) (fun _ _ _ => map_one _) 1
  have h5 : ∀ v, B v v = 0 → v = 0 := fun v hv => by
    by_contra hne
    simpa [hv] using h4 one_pos v hne
  exact ⟨B, ⟨h1, ⟨fun v hv => h5 v (hv v), fun v hv => h5 v (hv v)⟩, h2⟩, h4 one_pos⟩

end General

section Examples

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **The sphere.** At every parameter of absolute value one the state space of the sphere has an
invariant form in which the empty link has the norm one. -/
theorem exists_isInvariantForm_sphere {A : ℂˣ} (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    ∃ (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
      (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      IsInvariantForm s A B ∧ B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = 1 := by
  obtain ⟨s, B, h1, h2, h3, h4⟩ := exists_adjoint_form_sphere hA
  exact ⟨s, B, ⟨h1, h2, h3⟩, h4⟩

/-- **The torus.** At a primitive tenth root of unity the form of the theory is invariant for a
splitting along the Clifford torus, and the empty solid torus and the one with its core are
orthonormal. -/
theorem exists_isInvariantForm_torus {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * 5)) :
    ∃ (s : HeegaardSplitting Surface.torusOrientation 1)
      (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ),
      IsBHMVHermitianForm s 5 A B ∧ IsInvariantForm s A B ∧
      B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = 1 ∧
      B (BHMVSpace.ofLink s ℂ A ∅) (skeinOperator s ℂ A
        (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0)) (BHMVSpace.ofLink s ℂ A ∅)) = 0 ∧
      B (skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
          (BHMVSpace.ofLink s ℂ A ∅))
        (skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
          (BHMVSpace.ofLink s ℂ A ∅)) = 1 := by
  obtain ⟨s, hl, hu, hb⟩ := Clifford.exists_heegaardSplitting
  obtain ⟨B, hB, h0⟩ := Clifford.exists_isBHMVHermitianForm_five s hl hb hA
  refine ⟨s, B, hB, ?_⟩
  set e := BHMVSpace.ofLink s ℂ A ∅
  set C := skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
  set M := skeinOperator s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 0 1))
  have hγ := SkeinHermitianFormSanity.isMeridianSystem_torusCurve hu hb
  have hMe : M e = (-((A : ℂ) ^ 2) - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • e := by
    refine (Clifford.skeinOperator_meridian_mk_empty s hl hb A).trans ?_
    rw [← neg_smul]
    congr 1
    ring
  have hCC : C (C e) = e + C e := Clifford.longitude_longitude_five s hl hb hA
  have h1 : B e e = 1 := by
    have h := hB.norm_empty hγ (fun _ => hMe)
      (by exact_mod_cast SkeinHermitianFormSanity.colouredStabilizer_five hA)
    simpa using h
  have hadj := hB.adjoint ⟨_, hγ⟩ fun w => by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) w
    obtain ⟨x, rfl⟩ := Clifford.exists_collarAction_empty_eq s hl hb A u
    exact ⟨x, rfl⟩
  have hC' : ∀ v w, B (C v) w = B v (C w) := fun v w => by
    have h := apply_mirrorConj hadj hB.conj_parameter
      (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0)) v w
    rwa [mirrorConj_curveClass] at h
  have h2 : B (C e) (C e) = 1 := by rw [hC', hCC, map_add, h1, h0, add_zero]
  refine ⟨⟨hB.2.1, ?_, hadj⟩, h1, h0, h2⟩
  have hspan : Submodule.span ℂ {e, C e} = ⊤ := by
    have he' : e ∈ Submodule.span ℂ {e, C e} := Submodule.subset_span (Or.inl rfl)
    have hCe : C e ∈ Submodule.span ℂ {e, C e} := Submodule.subset_span (Or.inr rfl)
    refine Export.CliffordTorus.eq_top_of_invariant s hl hb (fun h => ?_) he' (fun w hw => ?_)
      fun w hw => ?_
    · exact (IsPrimitiveRoot.coe_units_iff.2 hA).pow_ne_one_of_pos_of_lt four_ne_zero
        (by norm_num) h
    · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
      rw [map_add, map_smul, map_smul]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hMe ▸ Submodule.smul_mem _ _ he'))
        (Submodule.smul_mem _ _ ?_)
      exact (Clifford.skeinOperator_meridian_longitude_mk_empty s hl hb A) ▸
        Submodule.neg_mem _ (Submodule.smul_mem _ _ hCe)
    · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hw
      rw [map_add, map_smul, map_smul]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hCe)
        (Submodule.smul_mem _ _ (hCC ▸ Submodule.add_mem _ he' hCe))
  have hleft : B.SeparatingLeft := fun v hv => by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hspan ▸ Submodule.mem_top : v ∈ _)
    have h3 := hv e
    have h4 := hv (C e)
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply] at h3 h4
    rw [h1, hC', h0] at h3
    rw [h0, h2] at h4
    have ha : a = 0 := by simpa using h3
    have hb : b = 0 := by simpa using h4
    rw [ha, hb, zero_smul, zero_smul, add_zero]
  exact ⟨hleft, fun w hw => hleft w fun v => by rw [hB.2.1 v w, hw, map_zero]⟩

end Examples

end Published3.QuantumRep
