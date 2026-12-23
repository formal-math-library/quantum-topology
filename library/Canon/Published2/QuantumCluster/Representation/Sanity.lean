import Canon.Lemmas.Cluster.FeedExamples
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MonomialIntertwiner
import Canon.Lemmas.Links2.QuantumCluster.DoubleSystem
import Canon.Lemmas.Links2.QuantumCluster.Line
import Canon.Lemmas.Links2.QuantumCluster.MutatedFeed
import Canon.Lemmas.Links2.QuantumCluster.Representation
import Canon.Published2.QuantumCluster.Radical
import Canon.Published2.QuantumCluster.Representation
import Canon.QuantumTeichmuller.MappingClassOperator

/-!
# Tests for the representations and intertwiners of quantum cluster varieties

* The commutation relations; for the form zero the representations are the characters on a line.
* Every central character has a representation, unique up to unitary equivalence.
* The canonical representation of the quantum double on `L²(ℝ ^ I)` is a representation of the form
  of the double.
* Every mutation has an intertwiner, which is unitary and unique up to a phase, and only the
  representations of the mutated feed have one.
* The intertwiner of the canonical representation of the quantum double is one.
* For the feeds of ideal triangulations these are the representations of the triangulations and the
  flip intertwiners.
-/

namespace Published2.QuantumCluster.RepresentationSanity

open Cluster MeasureTheory

section Representation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {H H' : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  [CompleteSpace H'] {ω : LinearMap.BilinForm ℝ V} {ħ : ℝ} {lam : LinearMap.ker ω →ₗ[ℝ] ℝ}
  {W : V → H →L[ℂ] H} {W' : V → H' →L[ℂ] H'}

/-- **Commutation relations.** The operators of two vectors commute up to `exp (-2πiħ ω(u, v))`. -/
theorem commutation (hW : IsHeisenbergRepresentation ω ħ lam W) (u v : V) :
    W u * W v = Complex.exp ((-(2 * Real.pi * ħ * ω u v) : ℝ) * Complex.I) • (W v * W u) := by
  rw [hW.weylSystem.mul_comm_smul]
  congr 4

/-- **Form zero.** A representation for the form zero has dimension one. -/
theorem finrank_of_form_zero {lam : LinearMap.ker (0 : LinearMap.BilinForm ℝ V) →ₗ[ℝ] ℝ}
    (hW : IsHeisenbergRepresentation 0 ħ lam W) : Module.finrank ℂ H = 1 := by
  have := hW.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h := hW.irreducible (ℂ ∙ x) (Submodule.closed_of_finiteDimensional _) fun v y hy => by
    rw [hW.map_radical ⟨v, LinearMap.mem_ker.2 rfl⟩]
    exact Submodule.smul_mem _ _ hy
  have h1 := h.resolve_left fun h => hx (Submodule.span_singleton_eq_bot.1 h)
  exact finrank_eq_one_iff_of_nonzero' x hx |>.2 fun w =>
    Submodule.mem_span_singleton.1 (h1 ▸ Submodule.mem_top)

/-- **Characters.** For the form zero the character `v ↦ exp (i lam v)` is a representation on the
complex line. -/
theorem isHeisenbergRepresentation_character (θ : V →ₗ[ℝ] ℝ) (ħ : ℝ) :
    IsHeisenbergRepresentation (0 : LinearMap.BilinForm ℝ V) ħ (θ ∘ₗ Submodule.subtype _)
      fun v => Complex.exp ((θ v : ℝ) * Complex.I) • (1 : ℂ →L[ℂ] ℂ) := by
  refine isHeisenbergRepresentation_iff.2 ⟨inferInstance, ⟨fun v => by simp, by simp, fun u v => ?_,
    fun v x => ?_, fun v x => ?_⟩, fun K _ _ => ?_, fun z => rfl⟩
  · rw [smul_mul_smul_comm, one_mul, ← Complex.exp_add]
    simp [add_mul]
  · rw [smul_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rfl
  · simp only [map_smul, smul_apply]
    fun_prop
  · exact eq_bot_or_eq_top K

end Representation

section Mutation

variable {I : Type*} [Fintype I] [DecidableEq I] {f : RationalFeed I} {k : I} {ħ : ℝ}
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

section X

variable {lam : LinearMap.ker (latticeForm ℝ f) →ₗ[ℝ] ℝ} {W : (I → ℝ) → H →L[ℂ] H}
  {W' : (I → ℝ) → H' →L[ℂ] H'} {K K₂ : H' →L[ℂ] H}

/-- **The mutated feed.** Only representations of the mutated feed have an intertwiner, with the
central character that corresponds to the one of the feed. -/
theorem isHeisenbergRepresentation_of_isMutationIntertwiner
    (hW : IsHeisenbergRepresentation (latticeForm ℝ f) ħ lam W)
    (hK : IsMutationIntertwiner k hW W' K) :
    IsHeisenbergRepresentation (latticeForm ℝ (RationalFeed.ClusterTransformation.mutation f k)) ħ
      (lam ∘ₗ (radicalEquiv ℝ f k).toLinearMap) W' := by
  obtain ⟨K', hK', -⟩ := hK
  exact hW.of_intertwines (LinearEquiv.ofInvolutive _ (monomialMap_involutive f.ε k))
    (latticeForm_monomialMap f k) (fun _ _ => rfl) K' hK'

/-- **Existence.** There is an intertwiner between every representation of the mutated feed and
every one of the feed whose central characters correspond. -/
theorem exists_isMutationIntertwiner (hħ : ħ ≠ 0)
    (hW : IsHeisenbergRepresentation (latticeForm ℝ f) ħ lam W)
    (hW' : IsHeisenbergRepresentation
      (latticeForm ℝ (RationalFeed.ClusterTransformation.mutation f k)) ħ
      (lam ∘ₗ (radicalEquiv ℝ f k).toLinearMap) W') : ∃ K, IsMutationIntertwiner k hW W' K := by
  have h := hW.of_intertwines (lam' := lam ∘ₗ (radicalEquiv ℝ f k).toLinearMap)
    (LinearEquiv.ofInvolutive _ (monomialMap_involutive f.ε k)) (latticeForm_monomialMap f k)
    (fun _ _ => rfl) (.refl ℂ H) (W' := fun v => W (monomialMap ℝ f.ε k v)) fun _ _ => rfl
  obtain ⟨K', hK'⟩ := hW'.exists_equiv hħ h
  exact ⟨_, K', hK', rfl⟩

/-- **Uniqueness.** Two intertwiners differ by a phase. -/
theorem exists_eq_smul_of_isMutationIntertwiner
    (hW : IsHeisenbergRepresentation (latticeForm ℝ f) ħ lam W)
    (hK : IsMutationIntertwiner k hW W' K) (hK₂ : IsMutationIntertwiner k hW W' K₂) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ K₂ = z • K := by
  have hW' := isHeisenbergRepresentation_of_isMutationIntertwiner hW hK
  obtain ⟨T, hT, rfl⟩ := hK
  obtain ⟨T₂, hT₂, rfl⟩ := hK₂
  obtain ⟨z, hz, h⟩ := hW'.exists_eq_smul (W' := fun v => W (monomialMap ℝ f.ε k v)) hT hT₂
  refine ⟨z, hz, ContinuousLinearMap.ext fun x => ?_⟩
  change UnitaryGroup.functionalCalculus _ _ (T₂ x) = _
  rw [h, map_smul]
  rfl

omit [CompleteSpace H'] in
/-- **Unitarity.** An intertwiner is unitary. -/
theorem exists_eq_of_isMutationIntertwiner (hħ : 0 < ħ)
    (hW : IsHeisenbergRepresentation (latticeForm ℝ f) ħ lam W)
    (hK : IsMutationIntertwiner k hW W' K) : ∃ U : H' ≃ₗᵢ[ℂ] H, ∀ x, K x = U x := by
  obtain ⟨T, -, rfl⟩ := hK
  have hu : UnitaryGroup.functionalCalculus (hW.unitaryGroup (Pi.single k 1))
      (Complex.fockGoncharovPhiLine (ħ / f.d k)) ∈ unitary (H →L[ℂ] H) := by
    rw [UnitaryGroup.functionalCalculus_eq_calculus]
    exact UnitaryGroup.calculus_mem_unitary _
      (QuantumTeichmuller.norm_fockGoncharovPhiLine (f.div_multiplier_pos hħ k))
  exact ⟨T.trans (Unitary.linearIsometryEquiv ⟨_, hu⟩), fun _ => rfl⟩

omit [CompleteSpace H'] in
/-- **The direction of the mutation.** An intertwiner carries the generator `x' k` of the mutated
feed to `-x k`. -/
theorem isMutationIntertwiner_apply_single
    (hW : IsHeisenbergRepresentation (latticeForm ℝ f) ħ lam W)
    (hK : IsMutationIntertwiner k hW W' K) (t : ℝ) (x : H') :
    K (W' (t • Pi.single k 1) x) = W (-(t • Pi.single k 1)) (K x) := by
  obtain ⟨T, hT, rfl⟩ := hK
  have h : monomialMap ℝ f.ε k (t • Pi.single k 1) = -t • Pi.single k 1 := by
    rw [map_smul, monomialMap_single, mutatedBasis, if_pos rfl, smul_neg, neg_smul]
  have hc := (Commute.all (Complex.fockGoncharovPhiLine (ħ / f.d k)) (TrigPoly.char (-t))).map
    (hW.unitaryGroup (Pi.single k 1)).functionalCalculus
  rw [UnitaryGroup.functionalCalculus_eq_calculus, UnitaryGroup.calculus_char] at hc
  rw [← neg_smul]
  change (hW.unitaryGroup (Pi.single k 1)).functionalCalculus _ (T (W' _ x)) =
    W _ ((hW.unitaryGroup (Pi.single k 1)).functionalCalculus _ (T x))
  rw [hT, h, UnitaryGroup.functionalCalculus_eq_calculus]
  exact DFunLike.congr_fun hc.eq (T x)

end X

section Double

variable {lam : LinearMap.ker (doubleForm ℝ f) →ₗ[ℝ] ℝ} {W : (I → ℝ) × (I → ℝ) → H →L[ℂ] H}
  {W' : (I → ℝ) × (I → ℝ) → H' →L[ℂ] H'} {K K₂ : H' →L[ℂ] H}

/-- **The canonical representation** of the quantum double on `L²(ℝ ^ I)`, in which `x p` acts by
`πiħ / d p ∂/∂a p - ∑ ε p q a q` and `b p` by `2 a p`. -/
theorem isHeisenbergRepresentation_doubleSystem (f : RationalFeed I) (hħ : 0 < ħ) :
    IsHeisenbergRepresentation (doubleForm ℝ f) ħ 0 (f.doubleSystem ħ) := by
  refine isHeisenbergRepresentation_iff.2 ⟨Schrodinger.nontrivial_L2_pi I,
    weylSystem_doubleSystem f ħ, irreducible_doubleSystem f hħ, fun z => ?_⟩
  have hz : (z : (I → ℝ) × (I → ℝ)) = 0 := (Submodule.eq_bot_iff _).1 (ker_doubleForm f) _ z.2
  rw [hz, (weylSystem_doubleSystem f ħ).map_zero]
  simp

/-- **The intertwiner of the canonical representation** of the double is an intertwiner of the
mutation. -/
theorem isDoubleMutationIntertwiner_mutationIntertwiner (f : RationalFeed I) (hħ : 0 < ħ) (k : I) :
    IsDoubleMutationIntertwiner k (isHeisenbergRepresentation_doubleSystem f hħ)
      ((RationalFeed.ClusterTransformation.mutation f k).doubleSystem ħ)
      (f.mutationIntertwiner ħ k (Equiv.refl I)) := by
  obtain ⟨P, hP, hP'⟩ := exists_mutationPullback f ħ k
  refine ⟨P, hP', ?_⟩
  rw [RationalFeed.mutationIntertwiner, f.dilogFactor_eq, hP]
  simp only [UnitaryGroup.functionalCalculus_eq_calculus]
  rfl

/-- **Existence.** Every representation of the double has an intertwiner with every representation
of the double of the mutated feed. -/
theorem exists_isDoubleMutationIntertwiner (hħ : ħ ≠ 0)
    (hW : IsHeisenbergRepresentation (doubleForm ℝ f) ħ lam W)
    {lam' : LinearMap.ker (doubleForm ℝ (RationalFeed.ClusterTransformation.mutation f k)) →ₗ[ℝ] ℝ}
    (hW' : IsHeisenbergRepresentation
      (doubleForm ℝ (RationalFeed.ClusterTransformation.mutation f k)) ħ lam' W') :
    ∃ K, IsDoubleMutationIntertwiner k hW W' K := by
  have h := hW.of_intertwines (lam' := lam')
    (LinearEquiv.ofInvolutive _ (doubleMonomialMap_involutive f k)) (doubleForm_doubleMonomialMap f k)
    (fun z hz => ?_) (.refl ℂ H) (W' := fun v => W (doubleMonomialMap ℝ f.ε k v)) fun _ _ => rfl
  · obtain ⟨K', hK'⟩ := hW'.exists_equiv hħ h
    exact ⟨_, K', hK', rfl⟩
  · have h0 : z = 0 := Subtype.ext ((Submodule.eq_bot_iff _).1 (ker_doubleForm _) _ z.2)
    subst h0
    rw [map_zero]
    exact (congrArg lam (Subtype.ext (map_zero _))).trans (map_zero lam)

/-- **Uniqueness.** Two intertwiners for the double differ by a phase, and only representations of
the double of the mutated feed have one. -/
theorem exists_eq_smul_of_isDoubleMutationIntertwiner
    (hW : IsHeisenbergRepresentation (doubleForm ℝ f) ħ lam W)
    (hK : IsDoubleMutationIntertwiner k hW W' K) :
    IsHeisenbergRepresentation (doubleForm ℝ (RationalFeed.ClusterTransformation.mutation f k)) ħ 0
      W' ∧ ∀ K₂, IsDoubleMutationIntertwiner k hW W' K₂ → ∃ z : ℂ, ‖z‖ = 1 ∧ K₂ = z • K := by
  obtain ⟨T, hT, rfl⟩ := hK
  have hW' : IsHeisenbergRepresentation
      (doubleForm ℝ (RationalFeed.ClusterTransformation.mutation f k)) ħ 0 W' :=
    hW.of_intertwines (LinearEquiv.ofInvolutive _ (doubleMonomialMap_involutive f k))
      (doubleForm_doubleMonomialMap f k) (fun z hz => by
        have h0 := (Submodule.eq_bot_iff _).1 (ker_doubleForm f) _ hz
        exact (congrArg lam (Subtype.ext h0)).trans (map_zero lam)) T hT
  refine ⟨hW', ?_⟩
  rintro _ ⟨T₂, hT₂, rfl⟩
  obtain ⟨z, hz, h⟩ := hW'.exists_eq_smul (W' := fun v => W (doubleMonomialMap ℝ f.ε k v)) hT hT₂
  refine ⟨z, hz, ContinuousLinearMap.ext fun x => ?_⟩
  change UnitaryGroup.functionalCalculus _ _ (UnitaryGroup.functionalCalculus _ _ (T₂ x)) = _
  rw [h, map_smul, map_smul]
  rfl

end Double

end Mutation

section TypeB2

/-! The feed of type `B₂` with `ε 0 1 = 1`, `ε 1 0 = -2` and the multipliers `2`, `1`. -/

/-- **Type `B₂`.** With `x 0 = y` and `x 1 = 2πħ/i d/dy` one has a representation on `L²(ℝ)`. -/
theorem isHeisenbergRepresentation_typeB2 :
    IsHeisenbergRepresentation (latticeForm ℝ RationalFeed.typeB2) 1 0
      (lineOperator (2 * Real.pi)) := by
  have h : (2 * Real.pi * 1) • latticeForm ℝ RationalFeed.typeB2 =
      Matrix.toBilin' !![0, 2 * Real.pi; -(2 * Real.pi), 0] := by
    refine LinearMap.ext₂ fun u v => ?_
    simp [latticeForm_apply, Fin.sum_univ_two, RationalFeed.typeB2, Matrix.toBilin'_apply]
    ring
  refine isHeisenbergRepresentation_iff.2 ⟨Schrodinger.nontrivial_L2_pi _, ?_,
    irreducible_lineOperator (by positivity), fun z => ?_⟩
  · rw [h]
    exact weylSystem_lineOperator _
  · have hz : (z : Fin 2 → ℝ) = 0 := by
      have h0 := DFunLike.congr_fun (LinearMap.mem_ker.1 z.2) (Pi.single 0 1)
      have h1 := DFunLike.congr_fun (LinearMap.mem_ker.1 z.2) (Pi.single 1 1)
      rw [latticeForm_apply] at h0 h1
      ext i
      fin_cases i <;> simp_all [Fin.sum_univ_two, RationalFeed.typeB2]
    rw [hz, (weylSystem_lineOperator _).map_zero]
    simp

/-- **A line.** The identity operators of a line are no representation for type `B₂`. -/
theorem not_isHeisenbergRepresentation_one :
    ¬IsHeisenbergRepresentation (latticeForm ℝ RationalFeed.typeB2) 1 0 fun _ => (1 : ℂ →L[ℂ] ℂ) := by
  intro h
  have h1 := DFunLike.congr_fun (commutation h ![1, 0] ![0, 1 / 2]) 1
  have hω : latticeForm ℝ RationalFeed.typeB2 ![1, 0] ![0, 1 / 2] = 1 / 2 := by
    simp [latticeForm_apply, Fin.sum_univ_two, RationalFeed.typeB2]
  have h2 := congrArg Complex.re h1
  rw [hω] at h2
  simp only [mul_one, one_apply_eq_self, smul_apply, smul_eq_mul, Complex.exp_ofReal_mul_I_re] at h2
  rw [show -(2 * Real.pi * (1 / 2)) = -Real.pi by ring, Real.cos_neg, Real.cos_pi] at h2
  norm_num at h2

/-- **Type `B₂`.** The operator `K f (y) = Φ^(1/2) (y) f (-y)` is an intertwiner of the mutation in
the direction `0`, of multiplier `2`, to this representation from the one of the mutated feed with
`x' 0 = y` and `x' 1 = -2π/i d/dy`. -/
theorem isMutationIntertwiner_typeB2 : ∃ K : Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1),
    (∀ f, (K f : (Fin 1 → ℝ) → ℂ) =ᵐ[volume] fun y =>
      Complex.fockGoncharovPhiLine (1 / 2) (y 0) * f (-y)) ∧
      IsMutationIntertwiner 0 isHeisenbergRepresentation_typeB2 (lineOperator (-(2 * Real.pi)))
        K := by
  obtain ⟨R, hR, hR'⟩ := exists_reflection
  refine ⟨_, fun f => ?_, R, fun v f => ?_, rfl⟩
  · filter_upwards [coeFn_functionalCalculus_lineOperator
      (isHeisenbergRepresentation_typeB2.unitaryGroup _)
      (Complex.fockGoncharovPhiLine (1 / (RationalFeed.typeB2.d 0 : ℚ))) (R f), hR f] with y h1 h2
    refine h1.trans ?_
    rw [h2]
    simp [RationalFeed.typeB2]
  · rw [hR']
    have hv : monomialMap ℝ RationalFeed.typeB2.ε 0 v = ![-v 0, v 1] := by
      ext i
      fin_cases i <;> simp [monomialMap, Fintype.linearCombination_apply, Fin.sum_univ_two,
        mutatedBasis, RationalFeed.typeB2]
    rw [hv]
    simp [lineOperator]

end TypeB2

section Triangulation

open FareySet FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {T T' : IdealTriangulation G p cusp ι} {ħ : ℝ} {l : C → ℝ} {W : (ι → ℝ) → H →L[ℂ] H}
  {W' : (ι → ℝ) → H' →L[ℂ] H'}

/-- The form of the feed of a triangulation with the factor `2πħ`. -/
theorem smul_latticeForm_surfaceFeed (T : IdealTriangulation G p cusp ι) (ħ : ℝ) :
    (2 * Real.pi * ħ) • latticeForm ℝ T.surfaceFeed.toRationalFeed =
      QuantumTeichmuller.xForm ħ T.signedAdjacency fun _ => 1 := by
  rw [smul_latticeForm]
  exact congrArg _ (funext fun _ => Rat.cast_one)

/-- **Ideal triangulations.** Without self-folded triangles the representations of a triangulation
are those of its feed, and the central character is given by its values at the punctures and marked
points, on the combinations of their vectors of numbers of ends that lie in the radical. -/
theorem isHeisenbergRepresentation_surfaceFeed (hT : T.IsNondegenerate) (hħ : ħ ≠ 0) :
    T.IsHeisenbergRepresentation ħ l W ↔
      ∃ lam : LinearMap.ker (latticeForm ℝ T.surfaceFeed.toRationalFeed) →ₗ[ℝ] ℝ,
        IsHeisenbergRepresentation (latticeForm ℝ T.surfaceFeed.toRationalFeed) ħ lam W ∧
          ∀ (s : Finset C) (r : C → ℝ)
            (h : (fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) ∈
              LinearMap.ker (latticeForm ℝ T.surfaceFeed.toRationalFeed)),
            lam ⟨fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ), h⟩ = ∑ c ∈ s, r c * l c := by
  have := T.isFareyAction
  have hr : ∀ v, v ∈ LinearMap.ker (latticeForm ℝ T.surfaceFeed.toRationalFeed) ↔
      v ∈ QuantumTeichmuller.formRadical T.signedAdjacency := fun v => by
    have hc : 2 * Real.pi * ħ ≠ 0 := by positivity
    rw [← QuantumTeichmuller.forall_xForm_eq_zero_iff hħ, ← smul_latticeForm_surfaceFeed,
      LinearMap.mem_ker, LinearMap.ext_iff]
    simp only [LinearMap.smul_apply, smul_eq_zero, hc, false_or, LinearMap.zero_apply]
  constructor
  · intro hW
    obtain ⟨θ, hθ⟩ := hW.exists_character
    have h := hW.isCharacterSystem hT hθ
    refine ⟨θ ∘ₗ Submodule.subtype _, isHeisenbergRepresentation_iff.2 ⟨h.nontrivial, ?_,
      h.irreducible, fun z => h.character z ((hr z).1 z.2)⟩, fun s r _ =>
        (map_sum_cuspEndCount hθ s r :)⟩
    rw [smul_latticeForm_surfaceFeed]
    exact h.weyl
  · rintro ⟨lam, hW, hl⟩
    refine ⟨hW.nontrivial, hW.weylSystem.norm_map, fun u v => ?_, hW.weylSystem.continuous_apply,
      fun s r h0 => ?_, hW.irreducible, by simp⟩
    · rw [hW.map_mul, latticeForm_apply]
      congr 5
      refine congrArg _ (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_)
      have h : (T.surfaceFeed.ε e f : ℚ) / T.surfaceFeed.d f = T.adjacency e f :=
        (div_one _).trans (congrArg _ (hT.signedAdjacency_apply e f))
      rw [h, map_intCast]
      ring
    · have h : (fun e => ∑ c ∈ s, r c * (T.cuspEndCount c e : ℝ)) ∈
          LinearMap.ker (latticeForm ℝ T.surfaceFeed.toRationalFeed) :=
        (hr _).2 <| QuantumTeichmuller.mem_formRadical.2 fun f => by
          simp only [hT.signedAdjacency_apply]
          exact h0 f
      have h1 := hW.map_radical ⟨_, h⟩
      rw [hl s r h] at h1
      exact h1

omit [CompleteSpace H'] in
/-- **Flips.** The flip intertwiners of triangulations without self-folded triangles are the
intertwiners of the mutations of their feeds. -/
theorem isMutationIntertwiner_iff_flipIntertwiner (hT : T.IsNondegenerate)
    (hT' : T'.IsNondegenerate) (_hħ : ħ ≠ 0) {k : ι} (hk : T.IsFlip T' k)
    (hW : T.IsHeisenbergRepresentation ħ l W) (hW' : T'.IsHeisenbergRepresentation ħ l W')
    {lam : LinearMap.ker (latticeForm ℝ T.surfaceFeed.toRationalFeed) →ₗ[ℝ] ℝ}
    (h : IsHeisenbergRepresentation (latticeForm ℝ T.surfaceFeed.toRationalFeed) ħ lam W)
    (K : H' →L[ℂ] H) : IsMutationIntertwiner k h W' K ↔
      ∃ (K' : H' ≃ₗᵢ[ℂ] H) (hK : T.IsMonomialIntertwiner k W W' K'),
        K = flipIntertwiner hW k hk hW' hK := by
  have := T.isFareyAction
  obtain ⟨θ, hθ⟩ := hW.exists_character
  obtain ⟨θ', hθ'⟩ := hW'.exists_character
  have hiff := isMonomialIntertwiner_iff hT (hW.isCharacterSystem hT hθ)
    (hW'.isCharacterSystem hT' hθ') hk
  have hd : ħ / (T.surfaceFeed.d k : ℝ) = ħ := by
    rw [show T.surfaceFeed.d k = 1 from rfl, Rat.cast_one, div_one]
  simp only [IsMutationIntertwiner, hd]
  exact exists_congr fun K' => ⟨fun h => ⟨(hiff K').2 h.1, h.2⟩, fun ⟨hK, h⟩ => ⟨(hiff K').1 hK, h⟩⟩

end Triangulation

end Published2.QuantumCluster.RepresentationSanity
