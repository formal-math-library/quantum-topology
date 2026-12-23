import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SurgeryCores

/-!
# The cores of a surgery gluing

The tubes of an integral surgery gluing, their parameters reflected so that both systems are
positive, are surgery cores whose diffeomorphism is the gluing map itself: nothing is removed from
space beyond the link, and from the manifold only the image of the point at infinity.

## Main results

* `Canon.Link.IsSurgeryGluing.cores`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Link.IsSurgeryGluing

open SolidTorus (coverManifoldOrientation)
open SphereThree (northPole)
open IsOpenTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Open tubes around a link are a tube system in space. -/
theorem _root_.Canon.Link.IsOpenTubeFamily.isTubeSystem (h : L.IsOpenTubeFamily τ) :
    IsTubeSystem τ where
  isLocalDiffeomorph i p := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (h.smooth i).contMDiff.contMDiffOn (mem_univ p) ?_
    rw [mfderiv_eq_fderiv]
    exact h.deriv_bijective i p
  periodic := h.periodic
  eq_imp := h.eq_imp

/-- The new solid tori of a gluing are a tube system. -/
theorem isTubeSystem_solid (g : L.IsSurgeryGluing o τ ψ σ) : IsTubeSystem σ where
  isLocalDiffeomorph i p := g.solid_localDiffeomorph i p
  periodic := g.solid_periodic
  eq_imp i j p q e := by
    rw [← onSolidTorus_tubeCover (g.solid_periodic i) p,
      ← onSolidTorus_tubeCover (g.solid_periodic j) q] at e
    obtain ⟨rfl, h₁, h₂⟩ := g.onSolidTorus_injective (a := (tubeCover p).1)
      (a' := (tubeCover q).1) (z := (tubeCover p).2) (z' := (tubeCover q).2) e
    obtain ⟨hz, k, hk⟩ := exists_int_of_tubeCover_eq (Prod.ext h₁ h₂ : tubeCover p = tubeCover q)
    exact ⟨rfl, hz, k, hk⟩

open Classical in
/-- The reflection of the parameters that makes a tube in space positive. -/
def positiveReflection (τ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  if ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) τ p then
    ContinuousLinearEquiv.refl ℝ _ else coreReflection

open Classical in
/-- The reflection of the parameters that makes the new solid torus beside that tube positive. -/
def solidReflection (τ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  if ∀ p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) τ p then
    discReflection else ContinuousLinearEquiv.refl ℝ _

lemma positiveReflection_eq (τ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) :
    positiveReflection τ = ContinuousLinearEquiv.refl ℝ _ ∨
      positiveReflection τ = coreReflection := by
  unfold positiveReflection
  split_ifs <;> simp

lemma solidReflection_eq (τ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) :
    solidReflection τ = ContinuousLinearEquiv.refl ℝ _ ∨
      solidReflection τ = discReflection := by
  unfold solidReflection
  split_ifs <;> simp

lemma isTubeSystem_positive (h : L.IsOpenTubeFamily τ) :
    IsTubeSystem fun i => τ i ∘ positiveReflection (τ i) :=
  h.isTubeSystem.comp_reflection _ fun _ => (positiveReflection_eq _).imp id .inl

lemma isTubeSystem_positive_solid (g : L.IsSurgeryGluing o τ ψ σ) :
    IsTubeSystem fun i => σ i ∘ solidReflection (τ i) :=
  g.isTubeSystem_solid.comp_reflection _ fun _ => (solidReflection_eq _).imp id .inr

/-- A reflected tube in space is positive. -/
lemma preservesOrientationAt_positive (h : L.IsOpenTubeFamily τ) (i : Fin L.numComponents)
    (p : ℝ × ℂ) : PreservesOrientationAt coverManifoldOrientation (standardOrientation 3)
      (τ i ∘ positiveReflection (τ i)) p := by
  unfold positiveReflection
  split_ifs with hs
  · simpa using hs p
  · have hneg :=
      (h.isTubeSystem.positive_or_negative (standardOrientation 3) i).resolve_left hs
    have h' := preservesOrientationAt_neg_neg_iff.2 (hneg (coreReflection p))
    rw [neg_neg] at h'
    exact h'.comp (preservesOrientationAt_neg_cover det_coreReflection_neg p)
      ((h.isTubeSystem.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
      (coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt

/-- The reflected tubes exchange as the surgery cores do. -/
lemma gluing_positive (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents) (t u : ℝ)
    {r : ℝ} (hr : 0 < r) :
    (σ i ∘ solidReflection (τ i)) (t, r * conj (unitPoint u)) =
      ψ (toSphereThree ((τ i ∘ positiveReflection (τ i)) (u, r * unitPoint t))) := by
  unfold positiveReflection solidReflection
  split_ifs
  · simpa [map_mul, Complex.conj_ofReal] using g.gluing i t u r hr
  · rw [show conj (unitPoint u) = unitPoint (-u) by
      rw [unitPoint, unitPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg]]
    simpa using g.gluing i t (-u) r hr

/-- The cores of the reflected tubes are the link. -/
lemma cores_image (h : L.IsOpenTubeFamily τ) :
    (⋃ i, range fun z : Circle => onSolidTorus (τ i ∘ positiveReflection (τ i)) (z, 0)) =
      L.image := by
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    rcases positiveReflection_eq (τ i) with e | e <;> simp [onSolidTorus, e, h.core]
  · rintro _ ⟨t, rfl⟩
    refine ⟨(tubeCover ((positiveReflection (τ i) (t, 0)).1, (0 : ℂ))).1, ?_⟩
    refine (onSolidTorus_tubeCover (fun s z => (isTubeSystem_positive h).periodic i s z)
      ((positiveReflection (τ i) (t, 0)).1, 0)).trans ?_
    rcases positiveReflection_eq (τ i) with e | e <;> simp [e, h.core]

/-- A reflected new solid torus is positive. -/
lemma preservesOrientationAt_positive_solid [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ)
    (i : Fin L.numComponents) (p : ℝ × ℂ) :
    PreservesOrientationAt coverManifoldOrientation o (σ i ∘ solidReflection (τ i)) p := by
  have hτ := isTubeSystem_positive g.tubes
  have hσ := g.isTubeSystem_positive_solid
  have hσ' : IsTubeSystem fun i => σ i ∘ solidReflection (τ i) ∘ discReflection :=
    hσ.comp_reflection (fun _ => discReflection) fun _ => .inr (.inr rfl)
  have hto := CircleSurgery.isLocalDiffeomorphAt_toSphereThree
  have hS : IsTubeSystem fun i => toSphereThree ∘ τ i ∘ positiveReflection (τ i) :=
    { isLocalDiffeomorph := fun i p => (hτ.isLocalDiffeomorph i p).comp _ _ (hto _)
      periodic := fun i t z => congrArg toSphereThree (hτ.periodic i t z)
      eq_imp := fun i j p q e => hτ.eq_imp i j p q (toSphereThree_injective e) }
  have hcore : tubeCores (fun i => toSphereThree ∘ τ i ∘ positiveReflection (τ i)) =
      L.sphereImage := by
    refine (iUnion_congr fun i => ?_).trans (image_iUnion (f := toSphereThree)
      (s := fun i => range (L.curve i))).symm
    rw [← range_comp]
    have e : ∀ t, (toSphereThree ∘ τ i ∘ positiveReflection (τ i)) (t, 0) =
        toSphereThree (L.curve i (positiveReflection (τ i) (t, 0)).1) := fun t => by
      rcases positiveReflection_eq (τ i) with h | h <;> simp [h, g.tubes.core]
    simp only [e]
    rcases positiveReflection_eq (τ i) with h | h <;> simp only [h]
    · rfl
    · exact neg_surjective.range_comp (toSphereThree ∘ L.curve i)
  have hcoreσ : tubeCores (fun i => σ i ∘ solidReflection (τ i) ∘ discReflection) =
      ⋃ i, range fun t => σ i (t, 0) := iUnion_congr fun i => by
    rcases solidReflection_eq (τ i) with h | h <;> simp [h]
  have hG : IsSurgeryExchange (ManifoldOrientation.sphere 3) o
      (fun i => toSphereThree ∘ τ i ∘ positiveReflection (τ i))
      (fun i => σ i ∘ solidReflection (τ i) ∘ discReflection) ψ :=
    { source_tubes := hS
      target_tubes := hσ'
      isLocalDiffeomorphAt := hcore ▸ g.exterior_localDiffeomorph
      injOn := hcore ▸ g.exterior_injective
      image_compl := by
        rw [hcore, hcoreσ]
        ext y
        simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists]
        refine ⟨fun hy i t e => g.core_notMem i t (e ▸ hy), fun hy => ?_⟩
        exact (g.cover y).resolve_right fun ⟨i, t, e⟩ => hy i t e
      preservesOrientation := fun x hx =>
        g.preservesOrientationAt_exterior (hcore ▸ hx) L.isClosed_sphereImage
      exchange := fun i t u r hr => by
        simpa [map_mul, Complex.conj_ofReal] using g.gluing_positive i t u hr }
  have hneg := hG.negative_of_positive (i := i)
    (fun q => (preservesOrientationAt_toSphereThree _).comp
      (preservesOrientationAt_positive g.tubes i q) ((hto _).mdifferentiableAt (by simp))
      ((hτ.isLocalDiffeomorph i q).mdifferentiableAt (by simp))) (discReflection p)
  have h' := preservesOrientationAt_neg_neg_iff.2 hneg
  rw [neg_neg] at h'
  have h'' := h'.comp (preservesOrientationAt_neg_cover det_discReflection_neg p)
    ((hσ'.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
    (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  refine h''.congr (.of_forall fun z => ?_)
  simp [Prod.mk.eta]

/-- The gluing map carries space off the link onto the manifold off the new cores and the image
of the point at infinity. -/
lemma image_exterior (g : L.IsSurgeryGluing o τ ψ σ) :
    (fun x => ψ (toSphereThree x)) '' ((⋃ i, range fun z : Circle =>
        onSolidTorus (τ i ∘ positiveReflection (τ i)) (z, 0)) ∪
          ((∅ : Finset (EuclideanSpace ℝ (Fin 3))) : Set _))ᶜ =
      ((⋃ i, range fun z : Circle => onSolidTorus (σ i ∘ solidReflection (τ i)) (z, 0)) ∪
        (({ψ northPole} : Finset M) : Set M))ᶜ := by
  have hσ : ∀ i (t : ℝ), ∃ z : Circle,
      onSolidTorus (σ i ∘ solidReflection (τ i)) (z, 0) = σ i (t, 0) := fun i t =>
    ⟨(tubeCover (t, (0 : ℂ))).1, (onSolidTorus_tubeCover
      (fun s z => g.isTubeSystem_positive_solid.periodic i s z) (t, 0)).trans (by
        rcases solidReflection_eq (τ i) with e | e <;> simp [e])⟩
  rw [Finset.coe_empty, union_empty, cores_image g.tubes, Finset.coe_singleton]
  ext y
  simp only [mem_image, mem_compl_iff, mem_union, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : toSphereThree x ∉ L.sphereImage := fun h =>
      hx (toSphereThree_injective.mem_set_image.1 h)
    refine ⟨fun h => ?_, fun h => toSphereThree_ne_northPole x (g.exterior_injective hx'
      L.northPole_notMem_sphereImage h)⟩
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    refine g.core_notMem i (Complex.arg z / (2 * Real.pi)) ⟨_, hx', ?_⟩
    rw [← hz]
    rcases solidReflection_eq (τ i) with e | e <;> simp [onSolidTorus, e]
  · rintro ⟨hy, hN⟩
    obtain ⟨q, hq, rfl⟩ := (g.cover y).resolve_right fun ⟨i, t, e⟩ => hy (mem_iUnion.2
      ⟨i, (hσ i t).imp fun _ h => h.trans e⟩)
    have hqN : q ≠ northPole := fun h => hN (by rw [h])
    have e := toSphereThree_ofSphereThree hqN
    exact ⟨ofSphereThree q, fun h => hq (e ▸ mem_image_of_mem _ h), by rw [e]⟩

/-- The cores of a surgery gluing. -/
def cores [T2Space M] (g : L.IsSurgeryGluing o τ ψ σ) : Skein.SurgeryCores o where
  n := L.numComponents
  P := {ψ northPole}
  Q := ∅
  τ i := onSolidTorus (σ i ∘ solidReflection (τ i))
  T i := onSolidTorus (τ i ∘ positiveReflection (τ i))
  e x := ψ (toSphereThree x)
  isLocalDiffeomorph_τ := g.isTubeSystem_positive_solid.isLocalDiffeomorph_onSolidTorus
  injective_τ := g.isTubeSystem_positive_solid.injective_onSolidTorus
  isOrientationPreserving_τ i :=
    g.isTubeSystem_positive_solid.isOrientationPreserving_onSolidTorus
      (g.preservesOrientationAt_positive_solid i)
  disjoint_τ i j hij := disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ =>
    hij (g.isTubeSystem_positive_solid.eq_imp i j _ _ (ha.trans hb.symm)).1
  notMem_P i p := by
    rw [Finset.mem_singleton]
    intro h
    by_cases hp : p.2 = 0
    · refine g.core_notMem i ((solidReflection (τ i)) (Complex.arg p.1 / (2 * Real.pi), 0)).1
        ⟨northPole, L.northPole_notMem_sphereImage, ?_⟩
      rw [← h, onSolidTorus, hp]
      rcases solidReflection_eq (τ i) with e | e <;> simp [e]
    · obtain ⟨r, u, hr, e⟩ := exists_eq_mul_unitPoint
        (show conj p.2 ≠ 0 from (map_ne_zero _).2 hp)
      have e' : p.2 = r * conj (unitPoint u) := by
        rw [← Complex.conj_conj p.2, e, map_mul, Complex.conj_ofReal]
      rw [onSolidTorus, e', g.gluing_positive i _ u hr] at h
      refine toSphereThree_ne_northPole _ (g.exterior_injective ?_
        L.northPole_notMem_sphereImage h)
      rintro ⟨x, hx, hxe⟩
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hx
      have h2 := ((isTubeSystem_positive g.tubes).eq_imp i j
        (u, r * unitPoint (Complex.arg p.1 / (2 * Real.pi)))
        (positiveReflection (τ j) (s, 0)) ?_).2.1
      · rcases positiveReflection_eq (τ j) with e | e <;>
          simp [e, hr.ne', unitPoint] at h2
      · refine (toSphereThree_injective hxe).symm.trans (hs.symm.trans ?_)
        rcases positiveReflection_eq (τ j) with e | e <;> simp [e, g.tubes.core]
  isLocalDiffeomorph_T := (isTubeSystem_positive g.tubes).isLocalDiffeomorph_onSolidTorus
  injective_T := (isTubeSystem_positive g.tubes).injective_onSolidTorus
  isOrientationPreserving_T i :=
    (isTubeSystem_positive g.tubes).isOrientationPreserving_onSolidTorus
      (preservesOrientationAt_positive g.tubes i)
  disjoint_T i j hij := disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ =>
    hij ((isTubeSystem_positive g.tubes).eq_imp i j _ _ (ha.trans hb.symm)).1
  notMem_Q _ _ := Finset.notMem_empty _
  isLocalDiffeomorphAt_e x hx := by
    have hx' : toSphereThree x ∉ L.sphereImage := fun h => hx (.inl (by
      rwa [cores_image g.tubes, ← toSphereThree_injective.mem_set_image]))
    exact (CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).comp _ _
      (g.exterior_localDiffeomorph _ hx')
  preservesOrientationAt_e x hx := by
    have hx' : toSphereThree x ∉ L.sphereImage := fun h => hx (.inl (by
      rwa [cores_image g.tubes, ← toSphereThree_injective.mem_set_image]))
    exact PreservesOrientationAt.comp (g := ψ) (f := toSphereThree)
      (g.preservesOrientationAt_exterior hx' L.isClosed_sphereImage)
      (preservesOrientationAt_toSphereThree x)
      ((g.exterior_localDiffeomorph _ hx').mdifferentiableAt (by simp))
      ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp))
  injOn_e a ha b hb h := toSphereThree_injective (g.exterior_injective
    (fun h => ha (.inl (by rwa [cores_image g.tubes, ← toSphereThree_injective.mem_set_image])))
    (fun h => hb (.inl (by rwa [cores_image g.tubes, ← toSphereThree_injective.mem_set_image])))
    h)
  image_e := g.image_exterior
  exchange i z w r hr := by
    have h := g.gluing_positive i (Complex.arg w / (2 * Real.pi))
      (Complex.arg z / (2 * Real.pi)) hr
    rw [unitPoint_arg, unitPoint_arg] at h
    exact h.symm

end Canon.Link.IsSurgeryGluing

end
