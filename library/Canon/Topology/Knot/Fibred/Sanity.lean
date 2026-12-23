/-
Tests of fibred knots of the 3-sphere, given as maps of the circle with a tube.
-/
import Canon.Topology.Knot.Fibred
import Canon.Models.UnknotFibration
import Canon.Knot.Standard
import Canon.Knot.Torus
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.CircleMap
import Canon.Lemmas.Knot.FibredClassical
import Canon.Lemmas.Knot.OpenBookFibration
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.TrefoilFibration
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Topology.CircleBundleSequence
import Canon.Lemmas.Topology.ClassicalManifoldBundle

/-!
# Tests of `SphereKnot.IsFibred`

A knot is given here as a map `f` of the circle into the unit sphere of `ℝ⁴`; it is fibred when
it has a tube (`KnotTube f`) and the complement of its image is a bundle over the circle with
fibre a connected surface.

* The other formulation: a knot that is fibred by Seifert surfaces (`Knot.IsFibred`, for smooth
  periodic curves) is fibred in the present sense, whatever map of the circle traces it.
* Examples: the unknot, the torus knot `T(3, 2)` and the two trefoils of `ℝ³`, seen in the
  sphere; the great circle of the unit sphere of `ℂ²`, with a tube and a bundle written out by
  hand.
* Non-examples: a constant map, and the circle run twice (its image is the unknot, whose
  complement does fibre, but the map is no embedding).
* Properties: a fibred knot is an embedded circle; the notion depends only on the image, and is
  carried along by homeomorphisms of the sphere; the fundamental groups of the fibre, of the
  complement and of the circle form a short exact sequence; the dimension two of the fibre is
  forced, and the fibre is never compact.

No tame knot is shown here to fail the bundle condition: for that the fundamental group of an
arbitrary surface fibre would have to be known.  The knots that are not fibred by Seifert
surfaces are tested with `Knot.IsFibred`.
-/

namespace SphereKnot

open Set Metric Topology Bundle
open scoped Manifold ContDiff

section Tube

variable {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Property: a fibred knot is a topological embedding of the circle, the core of its tube.
Catches a definition without the tube, or with a tube that is not tied to the map. -/
theorem IsFibred.isEmbedding (h : IsFibred f) : IsEmbedding f := by
  obtain ⟨⟨T⟩, -⟩ := h
  have hf : f = T.toFun ∘ fun z : Circle =>
      (z, (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1)) :=
    funext fun z => (T.toFun_zero z).symm
  rw [hf]
  exact T.isEmbedding.comp (isEmbedding_prodMkLeft _)

/-- Non-example: a constant map of the circle is not a fibred knot, since it is not injective. -/
theorem not_isFibred_const (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsFibred (fun _ : Circle => x) := fun h => by
  have h1 : Circle.exp Real.pi = Circle.exp 0 := h.isEmbedding.injective rfl
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- The complement of the image of the unknot run twice, `z ↦ K (2 arg z)`, is a bundle over the
circle with fibre a connected surface: the image is the unknot. -/
theorem _root_.ComplementaryLemmas.exists_isFiberBundle_unknot_twice :
    ∃ (F : Type) (_ : TopologicalSpace F)
      (p : ↥(Set.range fun z : Circle =>
        Knot.unknot.toSphere 0 (2 * Complex.arg (z : ℂ)))ᶜ → Circle),
      Topology.IsManifoldWithBoundary 2 F ∧ ConnectedSpace F ∧ IsFiberBundle F p :=
  Knot.OpenBook.isFibred_unknot_toSphere.exists_isFiberBundle
    (Knot.range_two_mul_arg Knot.unknot.toSphere)

/-- Non-example: the unknot run twice, `z ↦ K (2 arg z)`, is not a fibred knot: the map takes the
same value at `1` and at `-1`.  The bundle condition holds
(`ComplementaryLemmas.exists_isFiberBundle_unknot_twice`); the tube is what fails. -/
theorem not_isFibred_unknot_twice :
    ¬ IsFibred (fun z : Circle => Knot.unknot.toSphere 0 (2 * Complex.arg (z : ℂ))) := fun h => by
  have hper := Knot.unknot.toSphere.periodic 0
  have h0 : Knot.unknot.toSphere 0 (2 * Complex.arg (Circle.exp Real.pi : ℂ)) =
      Knot.unknot.toSphere 0 (2 * Complex.arg (Circle.exp 0 : ℂ)) := by
    rw [Knot.apply_two_mul_arg_exp hper, Knot.apply_two_mul_arg_exp hper, mul_zero]
    have h3 := hper 0
    rwa [zero_add] at h3
  have h1 : Circle.exp Real.pi = Circle.exp 0 := h.isEmbedding.injective h0
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Complex.exp_pi_mul_I] at h2
  norm_num at h2

end Tube

section Link

/-- Link of the two formulations: a knot of the 3-sphere that is fibred by Seifert surfaces
(`Knot.IsFibred`, for a smooth periodic curve `K`) is fibred in the present sense, for every map
`f` of the circle with `f (e^{it}) = K t`.  The tube is a tubular neighbourhood of the smooth
knot; the fibre is a fibre of the fibration, a connected surface without boundary. -/
theorem isFibred_of_knot_isFibred
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : Knot.IsFibred K)
    {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ∀ t : ℝ, f (Circle.exp t) = K 0 t) : IsFibred f := by
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨ν, hν, hν0⟩ := T.exists_isEmbedding_solidTorus
  refine ⟨⟨⟨ν, hν, fun z => ?_⟩⟩,
    h.exists_isFiberBundle (Knot.range_eq_carrier_of_forall_exp hf)⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [hν0, hf]

/-- The same for the map `z ↦ K (arg z)` of the circle. -/
theorem isFibred_arg_of_knot_isFibred
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : Knot.IsFibred K) :
    IsFibred (fun z : Circle => K 0 (Complex.arg (z : ℂ))) :=
  isFibred_of_knot_isFibred h fun t => Knot.apply_arg_exp (K.periodic 0) t

end Link

section Examples

/-- Example: the unknot of the 3-sphere, the great circle `t ↦ (cos t, sin t, 0, 0)` traced by
`z ↦ K (arg z)`, is fibred: the fibre is an open disc, a page of the open book without its
binding. -/
theorem isFibred_unknot :
    IsFibred (fun z : Circle => Knot.unknot.toSphere 0 (Complex.arg (z : ℂ))) :=
  isFibred_arg_of_knot_isFibred Knot.OpenBook.isFibred_unknot_toSphere

/-- Example: the torus knot `T(3, 2)` of the 3-sphere, a trefoil, is fibred, by the Milnor map
of `Z₁³ - Z₂²`; the sources state that all torus knots are. -/
theorem isFibred_torusKnot_three_two (h : Int.gcd 3 2 = 1) :
    IsFibred (fun z : Circle => Knot.torusKnot 3 2 h 0 (Complex.arg (z : ℂ))) :=
  isFibred_arg_of_knot_isFibred (Knot.TrefoilFibre.isFibred_torusKnot_three_two h)

/-- Example: the right-handed trefoil of `ℝ³`, seen in the 3-sphere, is fibred. -/
theorem isFibred_rightTrefoil :
    IsFibred (fun z : Circle => Knot.rightTrefoil.toSphere 0 (Complex.arg (z : ℂ))) :=
  isFibred_arg_of_knot_isFibred ((Knot.isFibred_iff_of_isotopic_sphere
    (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))).2
    (Knot.TrefoilFibre.isFibred_torusKnot_three_two (by decide)))

/-- Example: the left-handed trefoil of `ℝ³`, the mirror image of the right-handed one, seen in
the 3-sphere, is fibred. -/
theorem isFibred_leftTrefoil :
    IsFibred (fun z : Circle => Knot.leftTrefoil.toSphere 0 (Complex.arg (z : ℂ))) :=
  isFibred_arg_of_knot_isFibred ((Knot.isFibred_mirror_toSphere_iff Knot.leftTrefoil).1
    ((Knot.isFibred_iff_of_isotopic_sphere
      (Knot.TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide))).2
      (Knot.TrefoilFibre.isFibred_torusKnot_three_two (by decide))))

/-- Example (not proved here): the great circle `z ↦ (z, 0)` of the unit sphere of `ℂ²` is fibred.  A tube
is `(z, w) ↦ (√(1 - |w|²/4) z, w/2)`, and the map `(u, w) ↦ w / |w|` on the complement is a
bundle with fibre the open unit disc. -/
theorem isFibred_greatCircle : IsFibred UnknotFibration.unknot := by
  have hle : ∀ w : closedBall (0 : ℂ) 1, ‖(w : ℂ) / 2‖ ^ 2 ≤ 1 / 4 := fun w => by
    have h1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
    rw [norm_div, Complex.norm_ofNat]
    nlinarith [norm_nonneg (w : ℂ)]
  have hcont : Continuous fun x : Circle × closedBall (0 : ℂ) 1 =>
      UnknotFibration.c2 (((Real.sqrt (1 - ‖(x.2 : ℂ) / 2‖ ^ 2) : ℝ) : ℂ) * (x.1 : ℂ))
        ((x.2 : ℂ) / 2) := by
    have h2 : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ) / 2 := by fun_prop
    have h1 : Continuous fun x : Circle × closedBall (0 : ℂ) 1 => (x.1 : ℂ) := by fun_prop
    exact UnknotFibration.continuous_c2.comp
      (((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_const.sub (h2.norm.pow 2)))).mul h1).prodMk h2)
  refine ⟨⟨⟨fun x => ⟨UnknotFibration.c2
      (((Real.sqrt (1 - ‖(x.2 : ℂ) / 2‖ ^ 2) : ℝ) : ℂ) * (x.1 : ℂ)) ((x.2 : ℂ) / 2),
      UnknotFibration.mem_sphere_c2 ?_⟩, ?_, fun z => ?_⟩⟩,
    ball (0 : ℂ) 1, inferInstance, UnknotFibration.unknotProj,
    UnknotFibration.isManifoldWithBoundary_unitDisc, ?_, UnknotFibration.isFiberBundle_unknotProj⟩
  · rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by linarith [hle x.2])]
    ring
  · refine (Continuous.isClosedEmbedding (Continuous.subtype_mk hcont _) ?_).isEmbedding
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    obtain ⟨h1, h2⟩ := UnknotFibration.c2_injective (congrArg Subtype.val h)
    have hw : w = w' := Subtype.ext (by
      have h3 : (w : ℂ) / 2 = (w' : ℂ) / 2 := h2
      linear_combination 2 * h3)
    subst hw
    have hne : ((Real.sqrt (1 - ‖(w : ℂ) / 2‖ ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith [hle w]))
    have hz : z = z' := Circle.ext (mul_left_cancel₀ hne h1)
    rw [hz]
  · apply Subtype.ext
    show UnknotFibration.c2 _ _ = UnknotFibration.c2 (z : ℂ) 0
    simp
  · exact isConnected_iff_connectedSpace.1
      ((convex_ball (0 : ℂ) 1).isConnected (nonempty_ball.2 one_pos))

end Examples

section Properties

variable {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Property (the short exact sequence of the sources): for a fibred knot with fibre `F` there
are an injective homomorphism from the fundamental group of `F` to that of the complement and a
surjective homomorphism from the latter to the integers, the fundamental group of the circle,
whose kernel is the image of the former: `1 → π₁(F) → π₁(S³ ∖ K) → ℤ → 1`. -/
theorem IsFibred.exists_exact_sequence (h : IsFibred f) :
    ∃ (F : Type) (_ : TopologicalSpace F) (x : F) (y : ↥(Set.range f)ᶜ)
      (i : FundamentalGroup F x →* FundamentalGroup ↥(Set.range f)ᶜ y)
      (φ : FundamentalGroup ↥(Set.range f)ᶜ y →* Multiplicative ℤ),
      Topology.IsManifoldWithBoundary 2 F ∧ Function.Injective i ∧ φ.ker = i.range ∧
        Function.Surjective φ := by
  obtain ⟨-, F, tF, p, hF, hconn, hp⟩ := h
  have hpc : PathConnectedSpace F := hF.pathConnectedSpace
  obtain ⟨x⟩ := hpc.nonempty
  obtain ⟨y, i, φ, hi, hker, hφ⟩ := Bundle.exists_exact_sequence_of_trivialization hp x
  exact ⟨F, tF, x, y, i, φ, hF, hi, hker, hφ⟩

/-- Property: the dimension of the fibre is forced.  If the complement of a knot with a tube is a
bundle over the circle whose fibre is a manifold of dimension `n`, then `n = 2`: the complement
is an open subset of the 3-sphere.  Catches a definition with a fibre of another dimension. -/
theorem eq_two_of_isFiberBundle_of_knotTube (T : KnotTube f) {n : ℕ} {F : Type}
    [TopologicalSpace F] (hF : Topology.IsManifoldWithBoundary n F)
    {p : ↥(Set.range f)ᶜ → Circle} (hp : Bundle.IsFiberBundle F p) : n = 2 := by
  have hf : f = T.toFun ∘ fun z : Circle =>
      (z, (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1)) :=
    funext fun z => (T.toFun_zero z).symm
  have hcont : Continuous f := by
    rw [hf]
    exact T.isEmbedding.continuous.comp (by fun_prop)
  obtain ⟨e, -⟩ := hp 1
  have hne : Nonempty F := ⟨(e (T.torus (1, 1))).2⟩
  have h := hF.add_one_eq_of_isFiberBundle_compl (m := 3) (isCompact_range hcont).isClosed hp
  omega

/-- Property: the fibre of a fibred knot is never compact.  If the complement of a knot with a
tube is a bundle over the circle with fibre `F`, then `F` is not compact: the complement is not.
Catches a definition that takes the compact fibre of the knot exterior for the fibre of the
complement. -/
theorem not_compactSpace_of_isFiberBundle_of_knotTube (T : KnotTube f) {F : Type}
    [TopologicalSpace F] {p : ↥(Set.range f)ᶜ → Circle} (hp : Bundle.IsFiberBundle F p) :
    ¬ CompactSpace F := by
  have hf : f = T.toFun ∘ fun z : Circle =>
      (z, (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1)) :=
    funext fun z => (T.toFun_zero z).symm
  have hcont : Continuous f := by
    rw [hf]
    exact T.isEmbedding.continuous.comp (by fun_prop)
  have hS : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact Bundle.Trivialization.not_compactSpace_of_forall_compl (isCompact_range hcont)
    (Set.range_nonempty f) ⟨_, (T.torus (1, 1)).2⟩ hp

/-- Property: being fibred depends only on the image of the knot.  If `f` is fibred and `g` is
an embedding of the circle with the same image, then `g` is fibred: the parametrisation, and
with it the orientation of the knot, is immaterial. -/
theorem IsFibred.of_range_eq (h : IsFibred f)
    {g : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hg : IsEmbedding g)
    (hr : Set.range g = Set.range f) : IsFibred g := by
  have hfe := h.isEmbedding
  obtain ⟨⟨T⟩, F, tF, p, hF, hconn, hp⟩ := h
  let φ : Circle ≃ₜ Circle :=
    (hg.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hfe.toHomeomorph.symm
  have hφ : ∀ z, f (φ z) = g z := fun z => by
    have h1 : hfe.toHomeomorph (φ z) = Homeomorph.setCongr hr (hg.toHomeomorph z) :=
      hfe.toHomeomorph.apply_symm_apply _
    exact congrArg Subtype.val h1
  let ψ : ↥(Set.range g)ᶜ ≃ₜ ↥(Set.range f)ᶜ := Homeomorph.setCongr (congrArg compl hr)
  refine ⟨⟨⟨T.toFun ∘ Prod.map φ id,
    T.isEmbedding.comp (φ.prodCongr (Homeomorph.refl _)).isEmbedding, fun z => ?_⟩⟩,
    F, tF, p ∘ ψ, hF, hconn, fun z => ?_⟩
  · exact (T.toFun_zero (φ z)).trans (hφ z)
  · obtain ⟨e, he⟩ := hp z
    exact ⟨e.compHomeomorph ψ, he⟩

/-- Property: a fibred knot stays fibred when the circle is reparametrised by a homeomorphism,
for instance when it is run backwards. -/
theorem IsFibred.comp_homeomorph (h : IsFibred f) (φ : Circle ≃ₜ Circle) : IsFibred (f ∘ φ) :=
  h.of_range_eq (h.isEmbedding.comp φ.isEmbedding) (by
    rw [Set.range_comp, φ.surjective.range_eq, Set.image_univ])

/-- Property: the image of a fibred knot under a homeomorphism of the 3-sphere, for instance
under a reflection, is a fibred knot. -/
theorem IsFibred.homeomorph_comp (h : IsFibred f)
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsFibred (Φ ∘ f) := by
  obtain ⟨⟨T⟩, F, tF, p, hF, hconn, hp⟩ := h
  have hmem : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x ∈ (Set.range (Φ ∘ f))ᶜ ↔ Φ.symm x ∈ (Set.range f)ᶜ := fun x => by
    rw [Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, (Φ.symm_apply_apply _).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, by rw [Function.comp_apply, hz, Φ.apply_symm_apply]⟩
  let ψ : ↥(Set.range (Φ ∘ f))ᶜ ≃ₜ ↥(Set.range f)ᶜ := Φ.symm.subtype hmem
  refine ⟨⟨⟨Φ ∘ T.toFun, Φ.isEmbedding.comp T.isEmbedding, fun z => ?_⟩⟩,
    F, tF, p ∘ ψ, hF, hconn, fun z => ?_⟩
  · exact congrArg Φ (T.toFun_zero z)
  · obtain ⟨e, he⟩ := hp z
    exact ⟨e.compHomeomorph ψ, he⟩

end Properties

end SphereKnot
