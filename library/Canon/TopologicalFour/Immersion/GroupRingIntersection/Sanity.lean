import Canon.TopologicalFour.Immersion.GroupRingIntersection
import Canon.TopologicalFour.Immersion.SelfIntersection
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.TopologicalFour.Immersion.CylinderKink
import Canon.Lemmas.TwistedAlexander.Circle
import Canon.Surface.Torus
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the intersection numbers in the group ring

* The paths chosen in the two simply connected sources do not matter.
* A change of a whisker by a loop multiplies the intersection number by its class on one side;
  exchanging the two maps inverts the classes.
* One common point gives the sign times its class; disjoint maps give `0`.
* The augmentation is the integral intersection number; that of the symmetrised self-intersection
  number is the sum that `selfIntersectionNumber` halves; an injective map has `0`.
* An example on the circle: a point and an arc through it, with a whisker once around, meet in
  the class of that whisker backwards, with sign `1` or `-1`, not in the trivial class.
* An example in the thickened circle: the kinked plane has self-intersection `s g + s g⁻¹` with
  `g` nontrivial and `s` a sign.
-/

noncomputable section

namespace TopologicalFour.GroupRingIntersectionTests

open scoped Manifold
open CategoryTheory

section General

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A] [SimplyConnectedSpace A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B] [SimplyConnectedSpace B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
  (oM : Manifold.Orientation IM M) {x : M} (f : C(A, M)) (g : C(B, M)) {a₀ : A} {b₀ : B}
  (w : Path x (f a₀)) (v : Path x (g b₀))

/-- Any paths in the two sources give the same class. -/
theorem crossingLoop_eq {a : A} {b : B} (h : f a = g b) (γ : Path a₀ a) (δ : Path b₀ b) :
    crossingLoop f g w v h = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((w.trans (γ.map f.continuous)).trans
        (((δ.map g.continuous).symm.trans v.symm).cast h rfl))) := by
  simp only [crossingLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_cast,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath a₀ a) γ),
    Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath b₀ b) δ)]

theorem cast_trans_left {X : Type*} [TopologicalSpace X] {y y' z z' : X}
    (p : Path.Homotopic.Quotient y z) (q : Path.Homotopic.Quotient z z') (h : y' = y) :
    (p.trans q).cast h rfl = (p.cast h rfl).trans q := by
  subst h
  simp

/-- Going round the loop `c` before the first whisker multiplies every class by that of `c`,
which is run first. -/
theorem crossingLoop_trans_left {a : A} {b : B} (h : f a = g b) (c : Path x x) :
    crossingLoop f g (c.trans w) v h = crossingLoop f g w v h *
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) := by
  rw [FundamentalGroup.mul_def]
  simp only [crossingLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- Going round the loop `c` before the second whisker multiplies every class by the inverse of
that of `c`, which is run last. -/
theorem crossingLoop_trans_right {a : A} {b : B} (h : f a = g b) (c : Path x x) :
    crossingLoop f g w (c.trans v) h =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))⁻¹ * crossingLoop f g w v h := by
  rw [FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp only [crossingLoop, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_symm, cast_trans_left,
    Path.Homotopic.Quotient.trans_assoc]

theorem symm_trans_cast {X : Type*} [TopologicalSpace X] {y z : X} {p : X} (h : y = z)
    (P : Path p y) (R : Path p z) :
    (Path.Homotopic.Quotient.mk (P.trans (R.symm.cast h rfl))).symm =
      Path.Homotopic.Quotient.mk (R.trans (P.symm.cast h.symm rfl)) := by
  subst h
  rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  simp

/-- Exchanging the two maps inverts the classes. -/
theorem crossingLoop_swap {a : A} {b : B} (h : f a = g b) :
    crossingLoop g f v w h.symm = (crossingLoop f g w v h)⁻¹ := by
  rw [FundamentalGroup.inv_def]
  have e := symm_trans_cast h (w.trans ((PathConnectedSpace.somePath a₀ a).map f.continuous))
    (v.trans ((PathConnectedSpace.somePath b₀ b).map g.continuous))
  rw [Path.trans_symm, Path.trans_symm] at e
  exact e.symm

/-- Only pairs of points with the same image count. -/
theorem groupRingIntersection_eq_zero (h : ∀ a b, f a ≠ g b) :
    groupRingIntersection oA oB oM f g w v = 0 := by
  simp [groupRingIntersection, h]

/-- One common point gives the sign of the pair times its class. -/
theorem groupRingIntersection_eq_single {a : A} {b : B} (h : f a = g b)
    (hu : ∀ a' b', f a' = g b' → a' = a ∧ b' = b) :
    groupRingIntersection oA oB oM f g w v =
      MonoidAlgebra.single (crossingLoop f g w v h)
        (Manifold.intersectionSign oA oB oM f g a b) := by
  rw [groupRingIntersection, finsum_eq_single _ (a, b), dif_pos h]
  rintro ⟨a', b'⟩ hne
  rw [dif_neg]
  intro h'
  obtain ⟨rfl, rfl⟩ := hu a' b' h'
  exact hne rfl

open scoped Classical in
/-- The augmentation is the integral intersection number. -/
theorem augmentation_groupRingIntersection
    (hfin : {p : A × B | Manifold.intersectionSign oA oB oM f g p.1 p.2 ≠ 0}.Finite) :
    MonoidAlgebra.lift ℤ ℤ (FundamentalGroup M x) 1 (groupRingIntersection oA oB oM f g w v) =
      Manifold.intersectionNumber oA oB oM f g := by
  unfold groupRingIntersection Manifold.intersectionNumber
  refine ((MonoidAlgebra.lift ℤ ℤ (FundamentalGroup M x) 1).toLinearMap.toAddMonoidHom.map_finsum
    ?_).trans (finsum_congr fun p => ?_)
  swap
  · change MonoidAlgebra.lift ℤ ℤ (FundamentalGroup M x) 1 _ = _
    by_cases h : f p.1 = g p.2
    · simp [h]
    · simp [h, Manifold.intersectionSign_of_ne h]
  · refine hfin.subset fun p hp => ?_
    by_cases h : f p.1 = g p.2
    · intro h0
      simp [h, h0] at hp
    · simp [h] at hp

open scoped Classical in
/-- The augmentation of the symmetrised self-intersection number is the sum over the ordered
pairs of different points. -/
theorem augmentation_groupRingSelfIntersection
    (hfin : {p : {p : A × A // p.1 ≠ p.2} |
      Manifold.intersectionSign oA oA oM f f p.1.1 p.1.2 ≠ 0}.Finite) :
    MonoidAlgebra.lift ℤ ℤ (FundamentalGroup M x) 1 (groupRingSelfIntersection oA oM f w) =
      ∑ᶠ p : {p : A × A // p.1 ≠ p.2},
        Manifold.intersectionSign oA oA oM f f p.1.1 p.1.2 := by
  unfold groupRingSelfIntersection
  refine ((MonoidAlgebra.lift ℤ ℤ (FundamentalGroup M x) 1).toLinearMap.toAddMonoidHom.map_finsum
    ?_).trans (finsum_congr fun p => ?_)
  swap
  · change MonoidAlgebra.lift ℤ ℤ (FundamentalGroup M x) 1 _ = _
    by_cases h : f p.1.1 = f p.1.2
    · simp [h]
    · simp [h, Manifold.intersectionSign_of_ne h]
  · refine hfin.subset fun p hp => ?_
    by_cases h : f p.1.1 = f p.1.2
    · intro h0
      simp [h, h0] at hp
    · simp [h] at hp

/-- An injective map has no self-intersection. -/
theorem groupRingSelfIntersection_eq_zero (h : Function.Injective f) :
    groupRingSelfIntersection oA oM f w = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun p => dif_neg fun e => p.2 (h e)

open scoped Classical in
/-- One double point gives its class with the sign of one order of the sheets and the inverse
class with that of the other order. -/
theorem groupRingSelfIntersection_pair {a b : A} (hab : a ≠ b) (h : f a = f b)
    (hu : ∀ a' b', a' ≠ b' → f a' = f b' → (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) :
    groupRingSelfIntersection oA oM f w =
      MonoidAlgebra.single (crossingLoop f f w w h)
          (Manifold.intersectionSign oA oA oM f f a b) +
        MonoidAlgebra.single (crossingLoop f f w w h)⁻¹
          (Manifold.intersectionSign oA oA oM f f b a) := by
  have hne : (⟨(a, b), hab⟩ : {p : A × A // p.1 ≠ p.2}) ≠ ⟨(b, a), hab.symm⟩ := fun e =>
    hab (congrArg (fun p : {p : A × A // p.1 ≠ p.2} => p.1.1) e)
  rw [groupRingSelfIntersection, finsum_eq_sum_of_support_subset _
    (s := {(⟨(a, b), hab⟩ : {p : A × A // p.1 ≠ p.2}), ⟨(b, a), hab.symm⟩}) ?_,
    Finset.sum_pair hne, dif_pos h, dif_pos h.symm, crossingLoop_swap f f w w h]
  rintro ⟨⟨a', b'⟩, hp⟩ hs
  have h' : f a' = f b' := by_contra fun e => hs (dif_neg e)
  rcases hu a' b' hp h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

open scoped Classical in
/-- For a source of even dimension the two orders of the sheets have the same sign, so one double
point gives `σ g + σ g⁻¹`. -/
theorem groupRingSelfIntersection_pair_of_even [FiniteDimensional ℝ EM]
    (hd : Even (Module.finrank ℝ EA)) {a b : A} (hab : a ≠ b) (h : f a = f b)
    (hu : ∀ a' b', a' ≠ b' → f a' = f b' → (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) :
    groupRingSelfIntersection oA oM f w =
      MonoidAlgebra.single (crossingLoop f f w w h)
          (Manifold.intersectionSign oA oA oM f f a b) +
        MonoidAlgebra.single (crossingLoop f f w w h)⁻¹
          (Manifold.intersectionSign oA oA oM f f a b) := by
  rw [groupRingSelfIntersection_pair oA oM f w hab h hu,
    Manifold.intersectionSign_swap oA oA oM f f a b, (hd.mul_right _).neg_one_pow, one_mul]

end General

section Surface

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A] [SimplyConnectedSpace A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M]

/-- For a surface in a 4-manifold the augmentation is twice the self-intersection number of
`TopologicalFour.selfIntersectionNumber`, as that number is half of it. -/
theorem augmentation_eq_selfIntersectionNumber (oA : Manifold.Orientation I A)
    (oM : Manifold.Orientation (𝓡∂ 4) M) {x : M} (f : C(A, M)) {a₀ : A} (w : Path x (f a₀))
    (hfin : {p : {p : A × A // p.1 ≠ p.2} |
      Manifold.intersectionSign oA oA oM f f p.1.1 p.1.2 ≠ 0}.Finite) :
    MonoidAlgebra.lift ℤ ℤ (FundamentalGroup M x) 1 (groupRingSelfIntersection oA oM f w) / 2 =
      selfIntersectionNumber oA oM f := by
  rw [augmentation_groupRingSelfIntersection oA oM f w hfin]
  rfl

end Surface

section Circle

attribute [local instance] finrank_real_complex_fact'

/-- The point `1` of the circle, as a map of a point. -/
def pointMap : C(EuclideanSpace ℝ (Fin 0), Circle) := ContinuousMap.const _ 1

/-- An arc of the circle through `1`. -/
def arcMap : C(ℝ, Circle) := ⟨fun t => Circle.exp (Real.arctan t), by fun_prop⟩

/-- The point meets the arc only at its middle. -/
theorem pointMap_eq_arcMap {a : EuclideanSpace ℝ (Fin 0)} {t : ℝ}
    (h : pointMap a = arcMap t) : a = 0 ∧ t = 0 := by
  refine ⟨Subsingleton.elim _ _, ?_⟩
  change (1 : Circle) = Circle.exp (Real.arctan t) at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h.symm
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      nlinarith [Real.pi_pos]
  rw [hm0, Int.cast_zero, zero_mul] at hm
  exact Real.arctan_eq_zero_iff.1 hm

/-- The differential of the arc at its middle is bijective together with that of the point. -/
theorem bijective_sumDeriv :
    Function.Bijective (Manifold.sumDeriv (𝓡 0) 𝓘(ℝ, ℝ) (𝓡 1) pointMap arcMap 0 0) := by
  have hne : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) arcMap 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h0
    have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) arcMap 0 :=
      ((contMDiff_circleExp (m := 1)).comp
        (Real.contDiff_arctan (n := 1)).contMDiff).mdifferentiableAt one_ne_zero
    have hv : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (arcMap 0) :=
      (contMDiff_coe_sphere (E := ℂ) (m := 1) (n := 1)).mdifferentiableAt one_ne_zero
    have hcomp := mfderiv_comp (0 : ℝ) hv hc
    rw [mfderiv_eq_fderiv] at hcomp
    have hder : HasDerivAt (fun t : ℝ => Complex.exp ((Real.arctan t : ℂ) * Complex.I))
        Complex.I 0 := by
      simpa using (((Real.hasDerivAt_arctan 0).ofReal_comp).mul_const Complex.I).cexp
    have h1 : fderiv ℝ ((fun z : Circle => (z : ℂ)) ∘ arcMap) (0 : ℝ) (1 : ℝ) = Complex.I := by
      rw [show ((fun z : Circle => (z : ℂ)) ∘ arcMap) =
        fun t : ℝ => Complex.exp ((Real.arctan t : ℂ) * Complex.I) from rfl]
      exact congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hder.hasFDerivAt.fderiv |>.trans (by simp)
    have h2 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) hcomp
    exact Complex.I_ne_zero (h1.symm.trans (h2.trans ((congrArg
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (arcMap 0)) h0).trans (map_zero _))))
  have hinj : Function.Injective (Manifold.sumDeriv (𝓡 0) 𝓘(ℝ, ℝ) (𝓡 1) pointMap arcMap 0 0) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, r⟩ h
    obtain rfl : u = 0 := Subsingleton.elim _ _
    rw [Manifold.sumDeriv_apply] at h
    by_contra hr
    apply hne
    have hr0 : r ≠ 0 := fun e => hr (by rw [e]; rfl)
    erw [map_zero, zero_add, ← mul_one r, ← smul_eq_mul, map_smul, smul_eq_zero] at h
    exact h.resolve_left hr0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩

/-- **An example off the trivial class**: with the whisker of the arc running `c` round the
circle, the point and the arc meet in `c` backwards, with sign `1` or `-1`. -/
theorem groupRingIntersection_circle
    (oA : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)))
    (oB : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ) (oM : Manifold.Orientation (𝓡 1) Circle)
    (c : Path (1 : Circle) 1) (h0 : (1 : Circle) = arcMap 0) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      groupRingIntersection oA oB oM pointMap arcMap (a₀ := 0) (b₀ := 0)
          (Path.refl _) (c.cast rfl h0.symm) =
        MonoidAlgebra.single (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))⁻¹ s := by
  have h : pointMap 0 = arcMap 0 := h0
  refine ⟨Manifold.intersectionSign oA oB oM pointMap arcMap 0 0, ?_, ?_⟩
  · rcases Manifold.intersectionSign_mem oA oB oM pointMap arcMap 0 0 with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e (Manifold.intersectionSign_ne_zero_iff.2 ⟨h, bijective_sumDeriv⟩)
  · rw [groupRingIntersection_eq_single _ _ _ _ _ _ _ h fun a b e => pointMap_eq_arcMap e,
      crossingLoop_eq pointMap arcMap _ _ h (Path.refl _) (Path.refl _), FundamentalGroup.inv_def]
    congr 1
    have e₁ : ((Path.refl (0 : EuclideanSpace ℝ (Fin 0))).map pointMap.continuous) =
        Path.refl (pointMap 0) := Path.ext rfl
    have e₂ : ((Path.refl (0 : ℝ)).map arcMap.continuous).symm = Path.refl (arcMap 0) :=
      Path.ext rfl
    have e₃ : (c.cast rfl h0.symm).symm.cast h rfl = c.symm := Path.ext rfl
    rw [e₁, e₂]
    refine Path.Homotopic.Quotient.eq.2 ?_
    have k₀ : Path.Homotopic
        ((Path.refl (arcMap 0)).trans (c.cast rfl h0.symm).symm)
        (c.cast rfl h0.symm).symm := Path.Homotopic.refl_trans _
    have k₁ : Path.Homotopic
        (((Path.refl (arcMap 0)).trans (c.cast rfl h0.symm).symm).cast h rfl) c.symm := e₃ ▸ k₀
    exact ((Path.Homotopic.refl_trans _).hcomp k₁).trans (Path.Homotopic.refl_trans _)

end Circle

section Kink

/-- **A surface in a 4-manifold with nontrivial self-intersection**: the kinked plane in the
thickened circle has one double point, of nontrivial class. -/
theorem groupRingSelfIntersection_cylinderKink
    (oA : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    (oM : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (Circle × (ℝ × ℝ × ℝ))) :
    ∃ g : FundamentalGroup (Circle × (ℝ × ℝ × ℝ)) (CylinderKink.map (1, 0)), g ≠ 1 ∧
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        groupRingSelfIntersection oA oM CylinderKink.map (Path.refl _) =
          MonoidAlgebra.single g s + MonoidAlgebra.single g⁻¹ s := by
  have hab : ((1, 0) : ℝ × ℝ) ≠ (-1, 0) := by norm_num
  refine ⟨crossingLoop _ _ (Path.refl _) (Path.refl _) CylinderKink.map_eq, ?_,
    Manifold.intersectionSign oA oA oM CylinderKink.map CylinderKink.map (1, 0) (-1, 0), ?_, ?_⟩
  · exact fun e => CylinderKink.not_homotopic_refl_crossing _ _ (Path.Homotopic.Quotient.eq.1 e)
  · rcases Manifold.intersectionSign_mem oA oA oM CylinderKink.map CylinderKink.map (1, 0) (-1, 0)
      with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd e (Manifold.intersectionSign_ne_zero_iff.2
        ⟨CylinderKink.map_eq, CylinderKink.bijective_sumDeriv⟩)
  · exact groupRingSelfIntersection_pair_of_even oA oM CylinderKink.map _ ⟨1, by simp⟩ hab
      CylinderKink.map_eq fun a b hne h => CylinderKink.eq_or hne h

/-- The plane and the thickened circle are orientable. -/
theorem nonempty_orientation_cylinderKink :
    Nonempty (Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∧
      Nonempty (Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (Circle × (ℝ × ℝ × ℝ))) :=
  ⟨⟨Manifold.Orientation.ofModel _ (Module.finBasis ℝ _).orientation⟩,
    ⟨Surface.circleOrientation.prod
      (Manifold.Orientation.ofModel _ (Module.finBasis ℝ _).orientation)⟩⟩

end Kink

end TopologicalFour.GroupRingIntersectionTests

end
