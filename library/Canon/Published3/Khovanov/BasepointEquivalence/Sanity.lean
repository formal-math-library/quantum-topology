/-
Tests for equivalences of Khovanov complexes with marked points.
-/
import Canon.Khovanov.BasepointAction.Sanity
import Canon.Lemmas.Links3.Khovanov.ChainEquivalence
import Canon.Published3.Khovanov.BasepointEquivalence

/-!
# Tests for equivalences of Khovanov complexes with marked points

* The identity is an equivalence for the same points; equivalences can be inverted and composed.
* A chain map is a chain homotopy equivalence exactly when it is an isomorphism on the homology.
* For corresponding families of marked points an equivalence induces an isomorphism of the Khovanov
  homologies as modules over the algebra of the points.
* Example: the round circle and the diagram of the unknot with one crossing, with a point on either
  arc.
* Non-example: two points of an unlink on different components and two points on the same component.
-/

namespace Published3.Khovanov.BasepointEquivalenceSanity

open Diagram Diagram.Example KhovanovB

variable (R : Type) [CommRing R] (D : PD)

/-- The identity is an equivalence for the same marked points. -/
theorem isBasepointEquivalence_id : IsBasepointEquivalence R (D := D) Eq LinearMap.id := by
  refine ⟨⟨rfl, LinearMap.id, 0, 0, rfl, ?_, ?_⟩, ?_⟩
  · simp [Module.End.one_eq_id]
  · simp [Module.End.one_eq_id]
  · rintro a _ rfl z -
    simp

variable {R D} {D' D'' : PD}

/-- A chain map sends boundaries to boundaries. -/
theorem map_mem_range {e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)}
    (he : e ∘ₗ differential R D = differential R D' ∘ₗ e) {z : EnhancedState D → R}
    (hz : z ∈ LinearMap.range (differential R D)) : e z ∈ LinearMap.range (differential R D') := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨e w, (LinearMap.congr_fun he w).symm⟩

/-- A chain map sends cycles to cycles. -/
theorem map_mem_ker {e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)}
    (he : e ∘ₗ differential R D = differential R D' ∘ₗ e) {z : EnhancedState D → R}
    (hz : z ∈ LinearMap.ker (differential R D)) : e z ∈ LinearMap.ker (differential R D') := by
  rw [LinearMap.mem_ker] at hz ⊢
  rw [← LinearMap.comp_apply, ← he, LinearMap.comp_apply, hz, map_zero]

/-- Multiplication by `x` is a chain map. -/
theorem basepointMap_comp (a : D.Edge) :
    basepointMap R D a ∘ₗ differential R D = differential R D ∘ₗ basepointMap R D a :=
  LinearMap.ext fun f => (differential_basepointMap R D a f).symm

/-- Chain maps that are homotopic to the identity move cycles by boundaries. -/
theorem sub_mem_range {f h : Module.End R (EnhancedState D → R)}
    (hf : f - 1 = differential R D ∘ₗ h + h ∘ₗ differential R D) {z : EnhancedState D → R}
    (hz : z ∈ LinearMap.ker (differential R D)) :
    f z - z ∈ LinearMap.range (differential R D) := by
  refine ⟨h z, ?_⟩
  have h1 := LinearMap.congr_fun hf z
  rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.mem_ker.1 hz, map_zero, add_zero] at h1
  exact h1.symm

variable {r : D.Edge → D'.Edge → Prop} {e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R)}

/-- Equivalences can be inverted. -/
theorem exists_isBasepointEquivalence_symm (h : IsBasepointEquivalence R r e) :
    ∃ e', IsBasepointEquivalence R (fun b a => r a b) e' := by
  obtain ⟨⟨he, e', k, k', he', hk, hk'⟩, hr⟩ := h
  refine ⟨e', ⟨he', e, k', k, he, hk', hk⟩, fun b a hab z hz => ?_⟩
  have hz' := map_mem_ker he' hz
  have h1 := map_mem_range he' (map_mem_range (basepointMap_comp b) (sub_mem_range hk' hz))
  have h2 := map_mem_range he' (hr a b hab _ hz')
  have h3 := sub_mem_range hk (map_mem_ker (basepointMap_comp a) hz')
  have h4 := sub_mem (sub_mem h3 h2) h1
  convert h4 using 1
  simp only [LinearMap.comp_apply, map_sub]
  abel

/-- Two points that are related to one point act in the same way on the homology. -/
theorem sub_mem_range_of_related (h : IsBasepointEquivalence R r e) (a a' : D.Edge) (b : D'.Edge)
    (ha : r a b) (ha' : r a' b) (z : EnhancedState D → R)
    (hz : z ∈ LinearMap.ker (differential R D)) :
    basepointMap R D a z - basepointMap R D a' z ∈ LinearMap.range (differential R D) := by
  obtain ⟨⟨he, e', k, k', he', hk, hk'⟩, hr⟩ := h
  have h1 := map_mem_range he' (sub_mem (hr a b ha z hz) (hr a' b ha' z hz))
  have h2 := sub_mem_range hk (map_mem_ker (basepointMap_comp a) hz)
  have h3 := sub_mem_range hk (map_mem_ker (basepointMap_comp a') hz)
  convert add_mem (sub_mem h1 h2) h3 using 1
  simp only [LinearMap.comp_apply, map_sub]
  abel

/-- Equivalences can be composed. -/
theorem isBasepointEquivalence_comp {s : D'.Edge → D''.Edge → Prop}
    {f : (EnhancedState D' → R) →ₗ[R] (EnhancedState D'' → R)}
    (h : IsBasepointEquivalence R r e) (h' : IsBasepointEquivalence R s f) :
    IsBasepointEquivalence R (fun a c => ∃ b, r a b ∧ s b c) (f ∘ₗ e) := by
  obtain ⟨⟨he, e', k, k', he', hk, hk'⟩, hr⟩ := h
  obtain ⟨⟨hf, f', l, l', hf', hl, hl'⟩, hs⟩ := h'
  refine ⟨⟨?_, e' ∘ₗ f', k + e' ∘ₗ l ∘ₗ e, l' + f ∘ₗ k' ∘ₗ f', ?_, ?_, ?_⟩, ?_⟩
  · rw [LinearMap.comp_assoc, he, ← LinearMap.comp_assoc, hf, LinearMap.comp_assoc]
  · rw [LinearMap.comp_assoc, hf', ← LinearMap.comp_assoc, he', LinearMap.comp_assoc]
  · refine LinearMap.ext fun z => ?_
    have h1 := congrArg e' (LinearMap.congr_fun hl (e z))
    have h2 := LinearMap.congr_fun he' (l (e z))
    have h3 := LinearMap.congr_fun he z
    have h4 := LinearMap.congr_fun hk z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add,
      Module.End.one_apply] at h1 h2 h3 h4 ⊢
    rw [h3, ← h2, ← sub_add_sub_cancel _ (e' (e z)) z, h1, h4]
    abel
  · refine LinearMap.ext fun z => ?_
    have h1 := congrArg f (LinearMap.congr_fun hk' (f' z))
    have h2 := LinearMap.congr_fun hf (k' (f' z))
    have h3 := LinearMap.congr_fun hf' z
    have h4 := LinearMap.congr_fun hl' z
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply, map_sub, map_add,
      Module.End.one_apply] at h1 h2 h3 h4 ⊢
    rw [h3, ← h2, ← sub_add_sub_cancel _ (f (f' z)) z, h1, h4]
    abel
  · rintro a c ⟨b, hab, hbc⟩ z hz
    have h1 := map_mem_range hf (hr a b hab z hz)
    have h2 := hs b c hbc _ (map_mem_ker he hz)
    convert add_mem h1 h2 using 1
    simp only [LinearMap.comp_apply, map_sub]
    abel

/-- Two cycles have the same class when they differ by a boundary. -/
theorem mk_eq_mk_iff (z w : LinearMap.ker (differential R D)) :
    TotalHomology.mk R D z = TotalHomology.mk R D w ↔
      z.1 - w.1 ∈ LinearMap.range (differential R D) :=
  Submodule.Quotient.eq _

/-- The map of total homologies of a chain map. -/
def homologyMap (e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
    (he : e ∘ₗ differential R D = differential R D' ∘ₗ e) :
    TotalHomology R D →ₗ[R] TotalHomology R D' :=
  Submodule.mapQ _ _ (e.restrict fun _ => map_mem_ker he) fun _ => map_mem_range he

/-- A chain map is a chain homotopy equivalence exactly when it induces an isomorphism of the
homologies. -/
theorem isChainEquivalence_iff (e : (EnhancedState D → R) →ₗ[R] (EnhancedState D' → R))
    (he : e ∘ₗ differential R D = differential R D' ∘ₗ e) :
    IsChainEquivalence R e ↔ Function.Bijective (homologyMap e he) := by
  constructor
  · rintro ⟨-, e', k, k', he', hk, hk'⟩
    refine Function.bijective_iff_has_inverse.2 ⟨homologyMap e' he', fun c => ?_, fun c => ?_⟩
    · obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D c
      exact (mk_eq_mk_iff _ _).2 (sub_mem_range hk z.2)
    · obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D' c
      exact (mk_eq_mk_iff _ _).2 (sub_mem_range hk' z.2)
  · rintro ⟨hi, hs⟩
    refine isChainEquivalence_of_homology e he (fun z hz hez => ?_) fun z' hz' => ?_
    · have h := hi (a₁ := TotalHomology.mk R D ⟨z, hz⟩) (a₂ := TotalHomology.mk R D 0)
        ((mk_eq_mk_iff _ _).2 (by simpa using hez))
      simpa using (mk_eq_mk_iff _ _).1 h
    · obtain ⟨c, hc⟩ := hs (TotalHomology.mk R D' ⟨z', hz'⟩)
      obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D c
      exact ⟨z, z.2, (mk_eq_mk_iff _ _).1 hc.symm⟩

/-- **Equivalences induce isomorphisms of the Khovanov modules.**  For corresponding families of
marked points, the isomorphism is linear over the algebra of the points. -/
theorem exists_linearEquiv {ι : Type} (h : IsBasepointEquivalence R r e) (p : ι → D.Edge)
    (q : ι → D'.Edge) (hpq : ∀ i, r (p i) (q i)) :
    letI := basepointModule R D p
    letI := basepointModule R D' q
    ∃ φ : TotalHomology R D ≃ₗ[BasepointAlgebra R ι] TotalHomology R D',
      ∀ c, φ c = homologyMap e h.1.1 c := by
  let := basepointModule R D p
  let := basepointModule R D' q
  obtain ⟨⟨he, e', k, k', he', hk, hk'⟩, hr⟩ := h
  have hX (a : D.Edge) (b : D'.Edge) (hab : r a b) (c : TotalHomology R D) :
      homologyMap e he (basepointAction R D a c) = basepointAction R D' b (homologyMap e he c) := by
    obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D c
    exact (mk_eq_mk_iff _ _).2 (hr a b hab z z.2)
  have hS (f : MvPolynomial ι R) (c : TotalHomology R D) :
      homologyMap e he (basepointHom R D p f c) = basepointHom R D' q f (homologyMap e he c) := by
    induction f using MvPolynomial.induction_on generalizing c with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      exact map_smul _ a c
    | add f g hf hg =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hf, basepointHom_X,
        basepointHom_X, hX _ _ (hpq i)]
  refine ⟨⟨⟨⟨homologyMap e he, map_add _⟩, fun f c => ?_⟩, homologyMap e' he', fun c => ?_,
    fun c => ?_⟩, fun _ => rfl⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    exact hS f c
  · obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D c
    exact (mk_eq_mk_iff _ _).2 (sub_mem_range hk z.2)
  · obtain ⟨z, rfl⟩ := TotalHomology.mk_surjective R D' c
    exact (mk_eq_mk_iff _ _).2 (sub_mem_range hk' z.2)

/-- The generators `1` and `x` of the round circle. -/
def circleGen (b : Bool) : EnhancedState unknot :=
  ⟨fun _ => false, fun _ => b⟩

/-- The generators of the diagram with one crossing: `a ⊗ b` on the two circles of the smoothing
`0`. -/
def pairGen (a b : Bool) : EnhancedState kink :=
  ⟨fun _ => false,
    fun C => if C = kink.dartCircle (fun _ => false) ((0 : Fin 1), (0 : ZMod 4)) then a else b⟩

/-- The generators `1` and `x` of the smoothing `1` of the diagram with one crossing. -/
def oneGen (a : Bool) : EnhancedState kink :=
  ⟨fun _ => true, fun _ => a⟩

/-- The map `1 ↦ 1 ⊗ x + x ⊗ 1`, `x ↦ x ⊗ x` from the chains of the round circle. -/
def toKink : (EnhancedState unknot → ZMod 2) →ₗ[ZMod 2] (EnhancedState kink → ZMod 2) :=
  (LinearMap.proj (circleGen false)).smulRight
      (Pi.single (pairGen false true) 1 + Pi.single (pairGen true false) 1) +
    (LinearMap.proj (circleGen true)).smulRight (Pi.single (pairGen true true) 1)

/-- The map `1 ⊗ x ↦ 1`, `x ⊗ x ↦ x` to the chains of the round circle, zero on other generators. -/
def fromKink : (EnhancedState kink → ZMod 2) →ₗ[ZMod 2] (EnhancedState unknot → ZMod 2) :=
  (LinearMap.proj (pairGen false true)).smulRight (Pi.single (circleGen false) 1) +
    (LinearMap.proj (pairGen true true)).smulRight (Pi.single (circleGen true) 1)

/-- The homotopy `1 ↦ 1 ⊗ 1`, `x ↦ x ⊗ 1` from the smoothing `1` to the smoothing `0`. -/
def kinkHomotopy : Module.End (ZMod 2) (EnhancedState kink → ZMod 2) :=
  (LinearMap.proj (oneGen false)).smulRight (Pi.single (pairGen false false) 1) +
    (LinearMap.proj (oneGen true)).smulRight (Pi.single (pairGen true false) 1)

/-- The map from the round circle to the diagram of the unknot with one crossing is an equivalence,
with a marked point on either arc of the second. -/
theorem isBasepointEquivalence_toKink :
    IsBasepointEquivalence (ZMod 2) (D := unknot) (D' := kink) (fun _ _ => True) toKink := by
  refine ⟨⟨?_, fromKink, 0, kinkHomotopy, ?_, ?_, ?_⟩, fun a b _ z _ => ?_⟩
  · refine (Pi.basisFun (ZMod 2) (EnhancedState unknot)).ext fun x => funext fun y => ?_
    simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.comp_apply, toKink,
      LinearMap.smulRight_apply, LinearMap.proj_apply, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, HomologySanity.differential_single, Pi.single_apply]
    revert x y
    decide +kernel
  · refine (Pi.basisFun (ZMod 2) (EnhancedState kink)).ext fun x => funext fun y => ?_
    simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.comp_apply, fromKink,
      LinearMap.smulRight_apply, LinearMap.proj_apply, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, HomologySanity.differential_single, Pi.single_apply]
    revert x y
    decide +kernel
  · refine (Pi.basisFun (ZMod 2) (EnhancedState unknot)).ext fun x => funext fun y => ?_
    simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      toKink, fromKink, LinearMap.smulRight_apply, LinearMap.proj_apply, map_add, map_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      Module.End.one_apply, LinearMap.zero_apply, map_zero, Pi.zero_apply]
    revert x y
    decide +kernel
  · refine (Pi.basisFun (ZMod 2) (EnhancedState kink)).ext fun x => funext fun y => ?_
    simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      toKink, fromKink, kinkHomotopy, LinearMap.smulRight_apply, LinearMap.proj_apply, map_add,
      map_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      HomologySanity.differential_single, Pi.single_apply, Module.End.one_apply]
    revert x y
    decide +kernel
  · have key : toKink ∘ₗ basepointMap (ZMod 2) unknot a =
        basepointMap (ZMod 2) kink b ∘ₗ toKink := by
      refine (Pi.basisFun (ZMod 2) (EnhancedState unknot)).ext fun x => funext fun y => ?_
      simp only [Pi.basisFun_apply, LinearMap.add_apply, LinearMap.comp_apply, toKink,
        LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        basepointMap_apply, Pi.single_apply]
      revert a b x y
      decide +kernel
    rw [← LinearMap.comp_apply, key, LinearMap.comp_apply, sub_self]
    exact Submodule.zero_mem _

/-- No equivalence takes two points on different components of an unlink to one point. -/
theorem not_isBasepointEquivalence_unlink (p : (unlink 2).Edge)
    (e : (EnhancedState (unlink 2) → ZMod 2) →ₗ[ZMod 2] (EnhancedState (unlink 2) → ZMod 2)) :
    ¬ IsBasepointEquivalence (ZMod 2) (fun _ b => b = p) e := by
  intro h
  have hd := BasepointActionSanity.differential_unlink (ZMod 2) 2
  obtain ⟨w, hw⟩ := sub_mem_range_of_related h (BasepointActionSanity.loopPoints 2 0)
    (BasepointActionSanity.loopPoints 2 1) p rfl rfl (fun _ => 1) (by rw [hd]; rfl)
  have h2 := congrFun hw ⟨fun _ => false, fun C => C == (unlink 2).circleOf (fun _ => false)
    (BasepointActionSanity.loopPoints 2 0)⟩
  rw [hd, LinearMap.zero_apply, Pi.zero_apply, Pi.sub_apply, basepointMap_apply,
    basepointMap_apply] at h2
  revert h2
  decide +kernel

end Published3.Khovanov.BasepointEquivalenceSanity
