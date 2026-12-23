import Canon.Lemmas.Links2.BHMV.BallCollar
import Canon.Lemmas.Links2.BHMV.LinkOperator
import Canon.Lemmas.Skein.ChartBall
import Canon.Published2.BHMV.LinkOperator

/-!
# Tests for the operators of framed links on the state space of standard handlebodies

Along a collar of the boundary every framed link of the thickened surface has exactly one operator,
and these operators form a representation of the skein algebra of the surface: the empty link acts
by the identity, a stack of links by the composite, a trivial knot by `-A² - A⁻²`.  For the ball,
which has such a collar, every framed link acts by a scalar.  The empty surface does not bound the
ball.
-/

namespace Published2.BHMV.LinkOperatorSanity

open Set Function Export Skein Collar
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {oF : Manifold.Orientation I F} {genera : List ℕ}
  {e : F × ℝ → standardHandlebodies genera} {R : Type*} [CommRing R] {A : Rˣ}
  {L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} {T T' : Module.End R (StandardStateSpace genera R A)}

/-- Along a collar of the boundary every framed link has exactly one operator. -/
theorem existsUnique (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ∃! T : Module.End R (StandardStateSpace genera R A), IsLinkOperator oF e L T :=
  existsUnique_isLinkOperator h R A L

/-- **The representation of the skein algebra.**  Along a collar of the boundary the operators of
framed links are the values of one homomorphism of algebras, so they satisfy the Kauffman bracket
relations. -/
theorem exists_algHom [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) :
    ∃ ρ : SkeinAlgebra oF R A →ₐ[R] Module.End R (StandardStateSpace genera R A),
      ∀ L, IsLinkOperator oF e L (ρ (SkeinModule.mk (thickenedOrientation oF) R A L)) := by
  obtain ⟨ρ, hρ⟩ := exists_algHom_skeinAction h R A
  refine ⟨ρ, fun L => (isLinkOperator_iff h).2 fun u => ?_⟩
  rw [hρ, skeinAction_skeinVector]

/-- The empty link acts by the identity, and no other endomorphism is its operator. -/
theorem isLinkOperator_empty_iff [T2Space F]
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation genera) e) :
    IsLinkOperator oF e ∅ T ↔ T = 1 := by
  have h1 : IsLinkOperator oF e ∅ (1 : Module.End R (StandardStateSpace genera R A)) :=
    (isLinkOperator_iff h).2 fun u => by
      rw [← SkeinAlgebra.one_def, map_one]
      rfl
  exact ⟨fun hT => (existsUnique_isLinkOperator h R A ∅).unique hT h1, fun hT => hT ▸ h1⟩

/-- A framed link `L` stacked above `L'` acts by the operator of `L'` followed by that of `L`. -/
theorem isLinkOperator_stack [T2Space F] (hT : IsLinkOperator oF e L T)
    (hT' : IsLinkOperator oF e L' T') : IsLinkOperator oF e (L.stack L') (T * T') := by
  refine (isLinkOperator_iff hT.1).2 fun u => ?_
  rw [← SkeinAlgebra.mk_mul_mk, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    (isLinkOperator_iff hT.1).1 hT' u, (isLinkOperator_iff hT.1).1 hT]

/-- Adding a trivial framed knot multiplies the operator by `-A² - A⁻²`. -/
theorem isLinkOperator_trivialUnion [T2Space F] (hT : IsLinkOperator oF e L T)
    (hL : IsTrivialUnion (thickenedOrientation oF) L L') :
    IsLinkOperator oF e L' (-((A : R) ^ 2 + (A⁻¹ : Rˣ) ^ 2) • T) := by
  refine (isLinkOperator_iff hT.1).2 fun u => ?_
  rw [SkeinModule.mk_trivialUnion _ R A hL, LinearMap.smul_apply, (isLinkOperator_iff hT.1).1 hT u,
    map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_neg, map_smul, neg_smul,
    sq, sq]

/-- The vector of the handlebodies goes to that of the framed link in the collar. -/
theorem apply_vacuum (hT : IsLinkOperator oF e L T) :
    T (StandardStateSpace.ofLink R A ∅) = StandardStateSpace.ofLink R A (L.map e) := by
  have := t2Space_of_isBoundaryCollar hT.1
  refine ((isLinkOperator_iff hT.1).1 hT _).trans ?_
  rw [hT.1.1.collarAction_mk_empty R A,
    SkeinModule.map_mk hT.1.1.1.contMDiff hT.1.1.2.1 hT.1.1.2.2.1]
  rfl

/-- Isotopic framed links have the same operators. -/
theorem isLinkOperator_congr [T2Space F] (hT : IsLinkOperator oF e L T) (hL : L.IsotopicB L') :
    IsLinkOperator oF e L' T :=
  (isLinkOperator_iff hT.1).2 fun u => by
    rw [(isLinkOperator_iff hT.1).1 hT u, SkeinModule.mk_eq_of_isotopic _ R A hL]

/-! ### The ball -/

/-- Test helper: the skein module of the standard ball is spanned by the class of the empty link. -/
theorem exists_smul_mk_empty (u : SkeinModule (standardHandlebodiesOrientation [0]) R A) :
    ∃ c : R, u = c • SkeinModule.mk (standardHandlebodiesOrientation [0]) R A ∅ := by
  refine SkeinModule.induction_on (standardHandlebodiesOrientation [0]) R A
    (p := fun u => ∃ c : R, u = c • SkeinModule.mk (standardHandlebodiesOrientation [0]) R A ∅) u
    (fun K => ?_) (fun x y hx hy => ?_) fun r x hx => ?_
  · have hr : range ballDiffeomorph = univ := ballDiffeomorph.surjective.range_eq
    exact SkeinModule.exists_smul_mk_of_leftInverse (standardHandlebodies [0]) R A
      ballDiffeomorph.contMDiff (g := ballDiffeomorph.symm)
      (fun q => ballDiffeomorph.symm.contMDiff.mdifferentiable (by simp) _)
      ballDiffeomorph.symm_apply_apply
      (by rw [hr, inter_univ]; exact K.isCompact_coe.isClosed)
      (by rw [hr, sdiff_univ, FramedLink.coe_empty])
  · obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, (add_smul ..).symm⟩
  · obtain ⟨c, rfl⟩ := hx
    exact ⟨r * c, (mul_smul ..).symm⟩

/-- **The ball.**  On the line of the sphere that bounds the standard ball, a framed link of the
thickened sphere acts by its Kauffman bracket as a framed link of space. -/
theorem isLinkOperator_ball {e : F × ℝ → standardHandlebodies [0]}
    (h : IsBoundaryCollar oF (standardHandlebodiesOrientation [0]) e)
    (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    IsLinkOperator oF e L ((FramedLink.bracket A (L.map fun p => (e p : EuclideanSpace ℝ (Fin 3))) :
      R) • (1 : Module.End R (StandardStateSpace [0] R A))) := by
  obtain ⟨T, hT, -⟩ := existsUnique_isLinkOperator h R A L
  convert hT using 1
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := skeinVector_surjective [0] R A v
  obtain ⟨d, rfl⟩ := exists_smul_mk_empty u
  obtain ⟨c, hc⟩ := exists_smul_mk_empty (R := R) (A := A)
    (SkeinModule.mk (standardHandlebodiesOrientation [0]) R A (L.map e))
  have hj : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : standardHandlebodies [0] → _) :=
    contMDiff_subtype_val
  have hjo : (standardHandlebodiesOrientation [0]).Preserves (Manifold.Orientation.euclidean 3)
      Subtype.val := (Manifold.Orientation.euclidean 3).restrictOpens_preserves _
  have hej : ((L.map e : FramedLink (𝓡 3) (standardHandlebodies [0])).map Subtype.val :
      FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
        L.map fun p => (e p : EuclideanSpace ℝ (Fin 3)) :=
    FramedLink.map_map (FramedLink.coe_map h.1.1.contMDiff h.1.2.1 h.1.2.2.1 L) _
  have hc' := congrArg (SkeinModule.map (standardHandlebodiesOrientation [0])
    (Manifold.Orientation.euclidean 3) R A Subtype.val) hc
  rw [map_smul, SkeinModule.map_mk hj Subtype.val_injective hjo,
    SkeinModule.map_mk hj Subtype.val_injective hjo, FramedLink.map_empty, hej] at hc'
  have hc'' := congrArg (SkeinModule.bracketEquiv A) hc'
  rw [map_smul, SkeinModule.bracketEquiv_mk, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty,
    smul_eq_mul, mul_one] at hc''
  have hvac := apply_vacuum hT
  rw [← skeinVector_mk, ← skeinVector_mk, hc, map_smul] at hvac
  rw [map_smul, map_smul, map_smul, hvac, hc'', LinearMap.smul_apply, Module.End.one_apply]

/-- **An example.**  A 2-sphere has a collar in the standard ball, and along it every framed link of
the thickened sphere has an operator, a scalar; here over the rationals at `A = 2`. -/
theorem exists_isLinkOperator_sphere :
    ∃ (oF : Manifold.Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → standardHandlebodies [0]),
      ∀ L, ∃ c : ℚ, IsLinkOperator oF e L
        (c • (1 : Module.End ℚ (StandardStateSpace [0] ℚ (Units.mk0 2 two_ne_zero)))) := by
  obtain ⟨oF, e, h⟩ := exists_isBoundaryCollar_ball
  exact ⟨oF, e, fun L => ⟨_, isLinkOperator_ball h L⟩⟩

/-- **Something that fails.**  The zero endomorphism is not the operator of the empty link. -/
theorem not_isLinkOperator_zero [T2Space F] [Nontrivial R] :
    ¬ IsLinkOperator oF e ∅ (0 : Module.End R (StandardStateSpace genera R A)) := by
  intro h
  have h1 := (isLinkOperator_empty_iff h.1).1 h
  have h2 := LinearMap.congr_fun h1 (StandardStateSpace.ofLink R A ∅)
  exact ofLink_empty_ne_zero genera R A h2.symm

/-- **Something that fails.**  The empty surface does not bound handlebodies: no endomorphism is the
operator of a framed link along a map of the empty space. -/
theorem not_isLinkOperator_of_isEmpty [IsEmpty F] (hg : genera ≠ []) :
    ¬ IsLinkOperator oF e L T := by
  intro h
  have hK := h.1.2
  rw [eq_empty_of_isEmpty {p : F × ℝ | 0 < p.2}, image_empty, compl_empty] at hK
  have hK' : IsCompact (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3))) := by
    have := hK.image continuous_subtype_val
    rwa [image_univ, Subtype.range_coe] at this
  have hne : (standardHandlebodies genera : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
    refine ⟨!₂[0, 0, 1 / 2], mem_standardHandlebodies_iff.2
      ⟨⟨0, List.length_pos_iff.2 hg⟩, fun i => ?_⟩⟩
    rcases i with i | j
    · fin_cases i
      · show (0 : ℝ) < 1 / 2 - 2 * (0 : ℕ)
        norm_num
      · show (0 : ℝ) < 2 * (0 : ℕ) + 1 - 1 / 2
        norm_num
      · refine sub_pos.2 (lt_of_eq_of_lt (b := (0 : ℝ)) ?_ (by positivity))
        show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 0
        norm_num
    · show 0 < ((0 : ℝ) - 3 * ((j : ℕ) + 1)) ^ 2 + (0 : ℝ) ^ 2 - 1
      have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
      nlinarith
  have huniv := IsClopen.eq_univ ⟨hK'.isClosed, (standardHandlebodies genera).isOpen⟩ hne
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3)) (huniv ▸ hK')

end Published2.BHMV.LinkOperatorSanity
