import Canon.RepresentationTheory.CompactLie.Orthogonal
import Canon.AlgebraicTopology.KTheory.Equivariant.Bundle.Sanity
import Mathlib.RepresentationTheory.Invariants
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RepresentationTheory.Character

open CategoryTheory
open scoped InnerProductSpace Manifold ContDiff ComplexConjugate

noncomputable section

namespace OrthogonalRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The trivial representation of `G` on a finite-dimensional inner product space. -/
def trivialOn (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    OrthogonalRepresentation G V where
  toRepresentation := Representation.trivial ℝ G V
  inner_map _ _ _ := by simp only [Representation.trivial_apply]
  continuous_apply v := by simp only [Representation.trivial_apply]; exact continuous_const

/-- Instance: the circle group `SO(2) ≅ U(1)`, a compact Lie group, rotating the Euclidean plane
`ℂ ≅ ℝ²` by multiplication, `z • w = z w`; a faithful two-dimensional orthogonal representation.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
def circleRotation : OrthogonalRepresentation Circle ℂ where
  toRepresentation := Representation.ofDistribMulAction ℝ Circle ℂ
  inner_map g v w := by
    simp only [Representation.ofDistribMulAction_apply_apply, Circle.smul_def, smul_eq_mul,
      Complex.inner, map_mul]
    have h : (g : ℂ) * conj (g : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    calc ((g : ℂ) * w * (conj (g : ℂ) * conj v)).re
        = ((g : ℂ) * conj (g : ℂ) * (w * conj v)).re := by ring_nf
      _ = (w * conj v).re := by rw [h, one_mul]
  continuous_apply v := by
    simp only [Representation.ofDistribMulAction_apply_apply, Circle.smul_def, smul_eq_mul]
    exact continuous_subtype_val.mul continuous_const

/-- Instance: the circle acts by complex multiplication.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
theorem circleRotation_apply (g : Circle) (w : ℂ) :
    circleRotation.toRepresentation g w = (g : ℂ) * w := rfl

/-- Instance: the rotation representation is non-trivial, the quarter turn `exp(iπ/2)` sends `1`
to `i`.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
theorem circleRotation_quarter_turn :
    circleRotation.toRepresentation (Circle.exp (Real.pi / 2)) 1 = Complex.I := by
  rw [circleRotation_apply, mul_one, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add]

/-- The trivial representation of `G` on `ℝ` (`ρ : G → O(1)` constant at the identity) is
a representation of `G`.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
theorem exists_trivial_real :
    ∃ ρ : OrthogonalRepresentation G ℝ, ∀ (g : G) (v : ℝ), ρ.toRepresentation g v = v :=
  ⟨trivialOn ℝ, fun _ _ => rfl⟩

/-- Characterisation, `O(1) = {±1}`: a representation of `G` on the line acts by `±1`.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
theorem apply_one_eq_one_or_neg_one (ρ : OrthogonalRepresentation G ℝ) (g : G) :
    ρ.toRepresentation g 1 = 1 ∨ ρ.toRepresentation g 1 = -1 := by
  have h := ρ.inner_map g 1 1
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, norm_one,
    one_pow, sq] at h
  exact mul_self_eq_one_iff.1 h

/-- The group of order two with the indiscrete topology. -/
def IndiscreteC2 : Type := Multiplicative (ZMod 2)

instance : Group IndiscreteC2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : TopologicalSpace IndiscreteC2 := ⊤

/-- The generator of `IndiscreteC2`. -/
def IndiscreteC2.gen : IndiscreteC2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- Non-instance: the sign character of the group of order two is not continuous for the
indiscrete topology, so it is not a representation.
Catalogue: ht-def-representation-of-a-compact-lie-group. -/
theorem not_exists_sign_indiscreteC2 :
    ¬ ∃ ρ : OrthogonalRepresentation IndiscreteC2 ℝ,
      ρ.toRepresentation IndiscreteC2.gen 1 = -1 := by
  rintro ⟨ρ, hρ⟩
  have ho : IsOpen ((fun g => ρ.toRepresentation g 1) ⁻¹' Set.Iio 0) :=
    (ρ.continuous_apply 1).isOpen_preimage _ isOpen_Iio
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · have hm : IndiscreteC2.gen ∈ (fun g => ρ.toRepresentation g 1) ⁻¹' Set.Iio 0 := by
      show ρ.toRepresentation IndiscreteC2.gen 1 < 0
      rw [hρ]
      norm_num
    rw [h] at hm
    exact hm
  · have hm : (1 : IndiscreteC2) ∈ (fun g => ρ.toRepresentation g 1) ⁻¹' Set.Iio 0 := by
      rw [h]
      trivial
    have h1 : ρ.toRepresentation 1 1 < 0 := hm
    simp only [map_one, Module.End.one_apply] at h1
    linarith

omit [TopologicalSpace G] in
/-- Every representation on the line `ℝ` is irreducible. -/
theorem isIrreducible_real (ρ : Representation ℝ G ℝ) : ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℝ ℝ)
    (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top σ := (eq_bot_or_eq_top σ.toSubmodule).imp
    (fun h => Subrepresentation.ext (x := σ) (y := ⊥) h)
    (fun h => Subrepresentation.ext (x := σ) (y := ⊤) h)

omit [TopologicalSpace G] in
/-- An irreducible representation lives on a non-zero space. -/
theorem nontrivial_of_isIrreducible {U : Type*} [AddCommGroup U] [Module ℝ U]
    (σ : Representation ℝ G U) (hσ : σ.IsIrreducible) : Nontrivial U := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have : Subsingleton (Submodule ℝ U) := by rwa [Submodule.subsingleton_iff]
  obtain ⟨a, b, hab⟩ := hσ.exists_pair_ne
  exact hab (Subrepresentation.ext (Subsingleton.elim _ _))

/-- `dim hom_G(U, V) = dim U · dim V` when `G` acts trivially on `U` and on `V`. -/
theorem finrankHom_of_trivial {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (σ : OrthogonalRepresentation G U) (ρ : OrthogonalRepresentation G V)
    (hσ : ∀ g, σ.toRepresentation g = 1) (hρ : ∀ g, ρ.toRepresentation g = 1) :
    finrankHom σ ρ = Module.finrank ℝ U * Module.finrank ℝ V := by
  have htop : Representation.invariants
      (Representation.linHom σ.toRepresentation ρ.toRepresentation) = ⊤ := by
    refine eq_top_iff.2 fun f _ => (Representation.mem_invariants _ f).2 fun g => ?_
    ext x
    simp only [Representation.linHom_apply, hρ, hσ, LinearMap.coe_comp, Function.comp_apply,
      Module.End.one_apply]
  rw [finrankHom, ← (Representation.invariantsEquivIntertwiningMap (ρ := σ.toRepresentation)
    (σ := ρ.toRepresentation)).finrank_eq, htop, finrank_top, Module.finrank_linearMap]

/-- Non-instance (degenerate case): HHR's order is irreflexive, `V ≮ V`.
Catalogue: ht-def-partial-order-on-g-representations. -/
theorem not_precedes_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : OrthogonalRepresentation G V) : ¬ ρ.Precedes ρ := by
  rintro ⟨-, h⟩
  have := h ℝ (trivialOn ℝ) (isIrreducible_real _)
  omega

/-- Non-instance: for the trivial group, `ℝ ≮ ℝ²` (`1 < 2 - 1` fails).
Catalogue: ht-def-partial-order-on-g-representations. -/
theorem not_precedes_real_euclideanSpace_two :
    ¬ (trivialOn (G := Unit) ℝ).Precedes (trivialOn (G := Unit) (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨-, h⟩
  have := h ℝ (trivialOn ℝ) (isIrreducible_real _)
  rw [finrankHom_of_trivial _ _ (fun _ => rfl) (fun _ => rfl),
    finrankHom_of_trivial _ _ (fun _ => rfl) (fun _ => rfl), Module.finrank_self,
    finrank_euclideanSpace_fin] at this
  omega

/-- Instance: for the trivial group, `ℝ < ℝ³`: every irreducible `U` has
`dim U < 3 dim U - 1`.
Catalogue: ht-def-partial-order-on-g-representations. -/
theorem precedes_real_euclideanSpace_three :
    (trivialOn (G := Unit) ℝ).Precedes (trivialOn (G := Unit) (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨inferInstance, ?_⟩
  intro U _ _ _ σ hσ
  have hU : Nontrivial U := nontrivial_of_isIrreducible σ.toRepresentation hσ
  have hσ1 : ∀ g, σ.toRepresentation g = 1 := fun g => by
    rw [Subsingleton.elim g 1, map_one]
  rw [finrankHom_of_trivial _ _ hσ1 (fun _ => rfl), finrankHom_of_trivial _ _ hσ1 (fun _ => rfl),
    Module.finrank_self, finrank_euclideanSpace_fin]
  have := Module.finrank_pos (R := ℝ) (M := U)
  omega

/-- Non-instance (degenerate case): the zero representation is below nothing (HHR require
`V₁ ≠ 0`), here `0 ≮ ℝ³` for the trivial group.
Catalogue: ht-def-partial-order-on-g-representations. -/
theorem not_precedes_zero :
    ¬ (trivialOn (G := Unit) (EuclideanSpace ℝ (Fin 0))).Precedes
      (trivialOn (G := Unit) (EuclideanSpace ℝ (Fin 3))) := by
  rintro ⟨h, -⟩
  have := Module.finrank_pos (R := ℝ) (M := EuclideanSpace ℝ (Fin 0))
  rw [finrank_euclideanSpace_fin] at this
  exact lt_irrefl 0 this

/-- The group of order two with the discrete topology. -/
def DiscreteC2 : Type := Multiplicative (ZMod 2)

instance : Group DiscreteC2 := inferInstanceAs (Group (Multiplicative (ZMod 2)))

instance : DecidableEq DiscreteC2 := inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))

instance : TopologicalSpace DiscreteC2 := ⊥

instance : DiscreteTopology DiscreteC2 := ⟨rfl⟩

instance : Fintype DiscreteC2 := inferInstanceAs (Fintype (Multiplicative (ZMod 2)))

/-- The generator of `DiscreteC2`. -/
def DiscreteC2.gen : DiscreteC2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- `DiscreteC2 = {1, gen}`. -/
theorem DiscreteC2.eq_one_or_eq_gen (g : DiscreteC2) : g = 1 ∨ g = DiscreteC2.gen :=
  (by decide : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1) g

/-- The sign representation of `DiscreteC2` on the line `ℝ`, the generator acting by
`-1`. -/
def signC2 : OrthogonalRepresentation DiscreteC2 ℝ where
  toRepresentation :=
    { toFun := fun g => if g = 1 then 1 else -1
      map_one' := if_pos rfl
      map_mul' := fun g h => by
        have hne : DiscreteC2.gen ≠ 1 := by decide
        have hgg : DiscreteC2.gen * DiscreteC2.gen = 1 := by decide
        rcases g.eq_one_or_eq_gen with rfl | rfl <;> rcases h.eq_one_or_eq_gen with rfl | rfl <;>
          simp only [hne, hgg, mul_one, one_mul, if_true, if_false, neg_mul_neg] }
  inner_map g v w := by
    rcases g.eq_one_or_eq_gen with rfl | rfl
    · rfl
    · have hne : DiscreteC2.gen ≠ 1 := by decide
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, hne, if_false, LinearMap.neg_apply,
        Module.End.one_apply, inner_neg_neg]
  continuous_apply _ := continuous_of_discreteTopology

/-- The generator acts on the sign line by `-1`. -/
theorem signC2_gen_apply (v : ℝ) : signC2.toRepresentation DiscreteC2.gen v = -v := by
  have hne : DiscreteC2.gen ≠ 1 := by decide
  change (if DiscreteC2.gen = 1 then (1 : Module.End ℝ ℝ) else -1) v = -v
  rw [if_neg hne]
  rfl

/-- Non-instance (a non-trivial irreducible): for the discrete group of order two acting trivially,
`ℝ ≮ ℝ³`. The sign line is irreducible and does not occur in `ℝ³`, so `dim hom_G(sign, ℝ³) = 0`
and `dim hom_G(sign, ℝ) + 1 < 0` fails.
Catalogue: ht-def-partial-order-on-g-representations. -/
theorem not_precedes_real_euclideanSpace_three_discreteC2 :
    ¬ (trivialOn (G := DiscreteC2) ℝ).Precedes
      (trivialOn (G := DiscreteC2) (EuclideanSpace ℝ (Fin 3))) := by
  rintro ⟨-, h⟩
  have hlt := h ℝ signC2 (isIrreducible_real _)
  have hz : ∀ (f : signC2.toRepresentation.IntertwiningMap
      (trivialOn (G := DiscreteC2) (EuclideanSpace ℝ (Fin 3))).toRepresentation) (x : ℝ),
      f x = 0 := fun f x => by
    have hf : -f x = f x := by
      rw [← map_neg, ← signC2_gen_apply]
      exact Representation.IntertwiningMap.isIntertwining _ _ f DiscreteC2.gen x
    have h2 : (2 : ℝ) • f x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hf]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have : Subsingleton (signC2.toRepresentation.IntertwiningMap
      (trivialOn (G := DiscreteC2) (EuclideanSpace ℝ (Fin 3))).toRepresentation) :=
    ⟨fun f f' => Representation.IntertwiningMap.ext (LinearMap.ext fun x => by
      rw [Representation.IntertwiningMap.toLinearMap_apply,
        Representation.IntertwiningMap.toLinearMap_apply, hz f x, hz f' x])⟩
  have h0 : finrankHom signC2 (trivialOn (G := DiscreteC2) (EuclideanSpace ℝ (Fin 3))) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [h0] at hlt
  omega

end OrthogonalRepresentation

section Adjoint

/-- `ℝ` charts the group `Multiplicative ℝ`. -/
instance : ChartedSpace ℝ (Multiplicative ℝ) := inferInstanceAs (ChartedSpace ℝ ℝ)

instance : IsManifold 𝓘(ℝ, ℝ) 1 (Multiplicative ℝ) :=
  inferInstanceAs (IsManifold 𝓘(ℝ, ℝ) 1 ℝ)

/-- Negation, an automorphism of the group `Multiplicative ℝ`. -/
def negAut : MulAut (Multiplicative ℝ) := AddEquiv.toMultiplicative (AddEquiv.neg ℝ)

/-- `ℤˣ = {±1}` acting on `Multiplicative ℝ`, `-1` by negation. -/
def signAction : ℤˣ →* MulAut (Multiplicative ℝ) where
  toFun u := if u = 1 then 1 else negAut
  map_one' := if_pos rfl
  map_mul' u v := by
    have hn : negAut * negAut = 1 := MulEquiv.ext fun x => neg_neg (Multiplicative.toAdd x)
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp only [mul_one, one_mul, mul_neg, neg_neg, hn, hne, ↓reduceIte]

/-- Each `signAction u` (the identity or negation) is differentiable at the identity. -/
theorem signAction_mdifferentiableAt (u : ℤˣ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (signAction u) 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact mdifferentiableAt_id
  · have h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => -x) 0 :=
      (differentiableAt_id.neg).mdifferentiableAt
    exact h

/-- Instance: differentiating at the identity the action of `ℤˣ` on `Multiplicative ℝ` in which
`-1` acts by negation gives the sign representation, `-1 ↦ -id` on the tangent line.
Catalogue: ht-def-adjoint-representation-ad-n-g-of-a-normal-subgroup. -/
theorem tangentRepresentation_signAction_neg_one (v : TangentSpace 𝓘(ℝ, ℝ) (1 : Multiplicative ℝ)) :
    MulAut.tangentRepresentation 𝓘(ℝ, ℝ) signAction signAction_mdifferentiableAt (-1) v = -v := by
  have h3 : ∀ w : ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => -x) 0 w = -w := fun w => by
    rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L w) ((hasFDerivAt_id (0 : ℝ)).neg).fderiv
  have h2 : signAction (-1) = negAut :=
    show (if (-1 : ℤˣ) = 1 then 1 else negAut) = negAut from if_neg (by decide)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (signAction (-1)) 1 v = -v
  rw [h2]
  exact h3 v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [Group G] [TopologicalSpace G]

/-- Characterisation: `Ad(N; G)(g)` is the derivative at `e` of the conjugation `n ↦ g n g⁻¹`.
Catalogue: ht-def-adjoint-representation-ad-n-g-of-a-normal-subgroup. -/
theorem Subgroup.adjointRepresentation_apply (N : Subgroup G) [hN : N.Normal] [ChartedSpace H N]
    [LieGroup I ∞ N] (hd : ∀ g : G, MDifferentiableAt I I (MulAut.conjNormal g : N → N) 1)
    (g : G) (v : TangentSpace I (1 : N)) :
    N.adjointRepresentation I hd g v =
      mfderiv I I (fun n : N => (⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩ : N)) 1 v := by
  have hc : (MulAut.conjNormal g : N → N) = fun n : N => (⟨g * n * g⁻¹, hN.conj_mem n n.2 g⟩ : N) :=
    funext fun n => Subtype.ext (MulAut.conjNormal_apply g n)
  change mfderiv I I (MulAut.conjNormal g : N → N) 1 v = _
  rw [hc]

end Adjoint

section AdjointTestB

open Filter Topology in
/-- The inclusion of an open subset has derivative the identity in the restricted charts. -/
theorem TopologicalSpace.Opens.hasMFDerivAt_subtype_val {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (U : TopologicalSpace.Opens M) (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h := TopologicalSpace.Opens.chartAt_subtype_val_symm_eventuallyEq U (H := H) (x := x)
  have ht : Tendsto I.symm (𝓝[Set.range I] (I (chartAt H x.val x.val)))
      (𝓝 (chartAt H x.val x.val)) :=
    (I.symm_map_nhdsWithin_range _).le
  have h2 := (h.comp_tendsto ht).fun_comp (extChartAt I x.val)
  refine (hasMFDerivAt_id (I := I) x.val).2.congr_of_eventuallyEq h2.symm ?_
  exact (h2.self_of_nhdsWithin (Set.mem_range_self _)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)

/-- Test (`N = G`): with the charts of `⊤` restricted from `G` as an open subset, `Ad(G; G)` is
the adjoint representation `g ↦ d(c_g)_e` of the Lie group `G` on `T_e G`, the derivative at `e`
of the conjugation action `MulAut.conj`.
Catalogue: ht-def-adjoint-representation-ad-n-g-of-a-normal-subgroup. -/
theorem Subgroup.adjointRepresentation_top {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G] :
    letI : ChartedSpace H (⊤ : Subgroup G) :=
      inferInstanceAs (ChartedSpace H (⊤ : TopologicalSpace.Opens G))
    ∀ [LieGroup I ∞ (⊤ : Subgroup G)]
      (hN : ∀ g : G, MDifferentiableAt I I
        (MulAut.conjNormal g : (⊤ : Subgroup G) → (⊤ : Subgroup G)) 1)
      (hc : ∀ g : G, MDifferentiableAt I I (MulAut.conj g : G → G) 1) (g : G) (v : E),
      (⊤ : Subgroup G).adjointRepresentation I hN g v =
        MulAut.tangentRepresentation I MulAut.conj hc g v := by
  intro _ hN hc g v
  let _ : ChartedSpace H (⊤ : Subgroup G) :=
    inferInstanceAs (ChartedSpace H (⊤ : TopologicalSpace.Opens G))
  have hι : ∀ x : (⊤ : Subgroup G), HasMFDerivAt I I (Subtype.val : (⊤ : Subgroup G) → G) x
      (ContinuousLinearMap.id ℝ E) := fun x =>
    TopologicalSpace.Opens.hasMFDerivAt_subtype_val I (⊤ : TopologicalSpace.Opens G) x
  have e : Subtype.val ∘ (MulAut.conjNormal g : (⊤ : Subgroup G) → (⊤ : Subgroup G)) =
      (MulAut.conj g : G → G) ∘ Subtype.val :=
    funext fun n => MulAut.conjNormal_apply g n
  change mfderiv I I (MulAut.conjNormal g : (⊤ : Subgroup G) → (⊤ : Subgroup G)) 1 v =
    mfderiv I I (MulAut.conj g : G → G) 1 v
  have h1 : @Eq E (mfderiv I I (MulAut.conjNormal g : (⊤ : Subgroup G) → (⊤ : Subgroup G)) 1 v)
      (mfderiv I I (Subtype.val ∘
        (MulAut.conjNormal g : (⊤ : Subgroup G) → (⊤ : Subgroup G))) 1 v) := by
    rw [mfderiv_comp _ (hι _).mdifferentiableAt (hN g), (hι _).mfderiv]
    rfl
  have h2 : @Eq E (mfderiv I I ((MulAut.conj g : G → G) ∘
        (Subtype.val : (⊤ : Subgroup G) → G)) 1 v)
      (mfderiv I I (MulAut.conj g : G → G) 1 v) := by
    rw [mfderiv_comp (1 : (⊤ : Subgroup G)) (hc g) (hι _).mdifferentiableAt, (hι _).mfderiv]
    rfl
  rw [e] at h1
  exact h1.trans h2

/-- Degenerate case: for abelian `G` every conjugation is the identity, so `Ad(N; G) g = 1`.
Catalogue: ht-def-adjoint-representation-ad-n-g-of-a-normal-subgroup. -/
theorem Subgroup.adjointRepresentation_eq_one_of_comm {G : Type*} [CommGroup G]
    [TopologicalSpace G] (N : Subgroup G) [ChartedSpace H N] [LieGroup I ∞ N]
    (hN : ∀ g : G, MDifferentiableAt I I (MulAut.conjNormal g : N → N) 1) (g : G) :
    N.adjointRepresentation I hN g = 1 := by
  have h : ⇑(MulAut.conjNormal g : MulAut N) = id := funext fun n =>
    Subtype.ext (by rw [MulAut.conjNormal_apply, mul_comm, inv_mul_cancel_left]; rfl)
  refine LinearMap.ext fun v => ?_
  change (mfderiv I I (⇑(MulAut.conjNormal g : MulAut N)) 1) v = v
  rw [h, mfderiv_id]
  rfl

end AdjointTestB

section Regular

/-- Characterisation: `ρ_G` is the class of a `|G|`-dimensional representation.
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
theorem RepresentationRing.regular_eq_mk_finrank (G : Type) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Fintype G] :
    ∃ V : ContinuousFDRep G, RepresentationRing.regular G =
      QuotientAddGroup.mk (FreeAbelianGroup.of V) ∧ Module.finrank ℂ V.obj = Fintype.card G :=
  ⟨ContinuousFDRep.leftRegular G, rfl, by
    show Module.finrank ℂ (MonoidAlgebra ℂ G) = _
    rw [(MonoidAlgebra.coeffLinearEquiv ℂ).finrank_eq, Module.finrank_finsupp_self]⟩

/-- Degenerate case: for the trivial group `ρ_1 = 1`, the class of the trivial line.
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
theorem RepresentationRing.regular_unit : RepresentationRing.regular Unit = 1 := by
  rw [RepresentationRing.one_eq_mk_unit]
  refine RepresentationRing.mk_eq_of_iso (ObjectProperty.isoMk _ (Action.mkIso ?_ ?_))
  · exact ((MonoidAlgebra.coeffLinearEquiv ℂ).trans
      (Finsupp.uniqueLinearEquiv ℂ ℂ ())).toFGModuleCatIso
  · intro g
    obtain rfl : g = 1 := Subsingleton.elim _ _
    simp only [Action.ρ_one, Category.id_comp, Category.comp_id]

/-- Degenerate case: for the trivial group the ideal `(ℂG)` is all of `R(1)`.
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
theorem RepresentationRing.regularIdeal_unit : RepresentationRing.regularIdeal Unit = ⊤ := by
  rw [RepresentationRing.regularIdeal, RepresentationRing.regular_unit, Ideal.span_singleton_one]

/-- Characterisation: `G` acts on `ℂ[G]` by left translation, `g · δ_1 = δ_g` (false for `ℂ[G]`
with the trivial action at every `g ≠ 1`).
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
theorem ContinuousFDRep.leftRegular_single_one (G : Type) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] (g : G) :
    (ContinuousFDRep.leftRegular G).obj.ρ g (MonoidAlgebra.single 1 1) =
      MonoidAlgebra.single g 1 := by
  change Representation.leftRegular ℂ G g (MonoidAlgebra.single 1 1) = _
  simp only [Representation.leftRegular, Representation.ofMulAction_single, smul_eq_mul, mul_one]

namespace RepresentationRing.RegularSanity

open MonoidalCategory

variable (G : Type) [Group G] [TopologicalSpace G]

/-- The underlying complex vector space of an object of `Rep_G`. -/
abbrev underlying : ContinuousFDRep G ⥤ ModuleCat ℂ :=
  ObjectProperty.ι _ ⋙ Action.forget (FGModuleCat ℂ) G ⋙ ObjectProperty.ι _

instance (X : ContinuousFDRep G) : Module.Finite ℂ ((underlying G).obj X) :=
  X.obj.V.property

/-- Dimension is additive on `⊕`. -/
theorem finrank_biprod (X Y : ContinuousFDRep G) :
    Module.finrank ℂ ((underlying G).obj (X ⊞ Y)) =
      Module.finrank ℂ ((underlying G).obj X) + Module.finrank ℂ ((underlying G).obj Y) := by
  have := Limits.preservesBinaryBiproducts_of_preservesBiproducts (underlying G)
  rw [((underlying G).mapBiprod X Y ≪≫ ModuleCat.biprodIsoProd _ _).toLinearEquiv.finrank_eq]
  exact Module.finrank_prod

/-- The augmentation (complex dimension) `R(G) →+ ℤ`. -/
def aug : RepresentationRing G →+ ℤ :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift fun X => (Module.finrank ℂ ((underlying G).obj X) : ℤ)) (by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨X, X₁, X₂, ⟨e⟩, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
      rw [((underlying G).mapIso e).toLinearEquiv.finrank_eq, finrank_biprod]
      push_cast
      ring)

/-- The augmentation of a class is its dimension. -/
theorem aug_mk (X : ContinuousFDRep G) :
    aug G (QuotientAddGroup.mk (FreeAbelianGroup.of X)) =
      Module.finrank ℂ ((underlying G).obj X) := by
  simp only [aug, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]

/-- Dimension is multiplicative on `⊗`. -/
theorem finrank_tensor (X Y : ContinuousFDRep G) :
    Module.finrank ℂ ((underlying G).obj (X ⊗ Y)) =
      Module.finrank ℂ ((underlying G).obj X) * Module.finrank ℂ ((underlying G).obj Y) := by
  change Module.finrank ℂ (TensorProduct ℂ ((underlying G).obj X) ((underlying G).obj Y)) = _
  exact Module.finrank_tensorProduct

/-- The augmentation of `1 = [𝟙]` is `1`. -/
theorem aug_one : aug G 1 = 1 := by
  rw [RepresentationRing.one_eq_mk_unit, aug_mk]
  change ((Module.finrank ℂ ℂ : ℕ) : ℤ) = 1
  rw [Module.finrank_self, Nat.cast_one]

/-- `aug (x · [X]) = aug x · dim X`. -/
theorem aug_mul_mk (X : ContinuousFDRep G) (x : RepresentationRing G) :
    aug G (x * QuotientAddGroup.mk (FreeAbelianGroup.of X)) =
      aug G x * Module.finrank ℂ ((underlying G).obj X) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp only [QuotientAddGroup.mk_zero, zero_mul, map_zero]
    | of Y =>
      rw [RepresentationRing.mk_mul_mk, aug_mk, aug_mk, finrank_tensor, Nat.cast_mul]
    | neg Y ih =>
      rw [QuotientAddGroup.mk_neg, neg_mul, map_neg, map_neg, ih, neg_mul]
    | add y z hy hz =>
      rw [QuotientAddGroup.mk_add, add_mul, map_add, map_add, hy, hz, add_mul]

/-- The action of `g` on an object of `Rep_G`, as an endomorphism in `ModuleCat ℂ`. -/
abbrev actionAt (g : G) (X : ContinuousFDRep G) : (underlying G).obj X ⟶ (underlying G).obj X :=
  (ObjectProperty.ι _).map (Action.ρ X.obj g)

/-- The character of an object of `Rep_G` is the trace of `actionAt`. -/
theorem character_eq_trace (g : G) (X : ContinuousFDRep G) :
    FDRep.character X.obj g = LinearMap.trace ℂ _ (actionAt G g X).hom := rfl

/-- Morphisms of `Rep_G` commute with `actionAt`. -/
theorem actionAt_comp (g : G) {X Y : ContinuousFDRep G} (f : X ⟶ Y) :
    actionAt G g X ≫ (underlying G).map f = (underlying G).map f ≫ actionAt G g Y := by
  have := congrArg (ObjectProperty.ι _).map (f.hom.comm g)
  rw [Functor.map_comp, Functor.map_comp] at this
  exact this

/-- The character is additive on `⊕`. -/
theorem character_biprod (X Y : ContinuousFDRep G) (g : G) :
    FDRep.character (X ⊞ Y).obj g = FDRep.character X.obj g + FDRep.character Y.obj g := by
  have hid : ∀ {A B : ContinuousFDRep G} (i : A ⟶ B) (p : B ⟶ A), i ≫ p = 𝟙 A →
      LinearMap.trace ℂ _ (actionAt G g B ≫ (underlying G).map p ≫ (underlying G).map i).hom =
        LinearMap.trace ℂ _ (actionAt G g A).hom := fun i p h => by
    rw [← Category.assoc, ModuleCat.hom_comp, LinearMap.trace_comp_comm', ← ModuleCat.hom_comp,
      ← Category.assoc, ← actionAt_comp, Category.assoc, ← Functor.map_comp, h,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [character_eq_trace, character_eq_trace, character_eq_trace,
    ← Category.comp_id (actionAt G g (X ⊞ Y)), ← CategoryTheory.Functor.map_id,
    ← Limits.biprod.total, Functor.map_add, Preadditive.comp_add, ModuleCat.hom_add, map_add,
    Functor.map_comp, Functor.map_comp, hid _ _ Limits.biprod.inl_fst,
    hid _ _ Limits.biprod.inr_snd]

/-- The trace character `χ(g)` at `g`, as an additive map `R(G) →+ ℂ`. -/
def charAt (g : G) : RepresentationRing G →+ ℂ :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun X => FDRep.character X.obj g) (by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨X, X₁, X₂, ⟨e⟩, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, FreeAbelianGroup.lift_apply_of]
    rw [show FDRep.character X.obj g = FDRep.character (X₁ ⊞ X₂).obj g from
      congrFun (FDRep.char_iso ((ObjectProperty.ι _).mapIso e)) g, character_biprod]
    ring)

/-- The trace character of a class is the character of the representation. -/
theorem charAt_mk (g : G) (X : ContinuousFDRep G) :
    charAt G g (QuotientAddGroup.mk (FreeAbelianGroup.of X)) = FDRep.character X.obj g := by
  simp only [charAt, QuotientAddGroup.lift_mk, FreeAbelianGroup.lift_apply_of]

/-- The trace character of `1 = [𝟙]` is `1`. -/
theorem charAt_one (g : G) : charAt G g 1 = 1 := by
  rw [RepresentationRing.one_eq_mk_unit, charAt_mk]
  change LinearMap.trace ℂ ℂ LinearMap.id = 1
  rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

end RepresentationRing.RegularSanity

open OrthogonalRepresentation RepresentationRing.RegularSanity in
/-- Non-instance: for the group of order two the ideal `(ℂG)` is proper, `1 ∉ (ρ_{C₂})`, since
every element of it has augmentation divisible by `|C₂| = 2` (false for the ideal `⊤`).
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
theorem RepresentationRing.one_not_mem_regularIdeal_discreteC2 :
    (1 : RepresentationRing DiscreteC2) ∉ RepresentationRing.regularIdeal DiscreteC2 := by
  intro h
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 h
  have h2 : Module.finrank ℂ ((underlying DiscreteC2).obj (ContinuousFDRep.leftRegular DiscreteC2))
      = 2 := by
    change Module.finrank ℂ (MonoidAlgebra ℂ DiscreteC2) = 2
    rw [(MonoidAlgebra.coeffLinearEquiv ℂ).finrank_eq, Module.finrank_finsupp_self]
    rfl
  have := congrArg (aug DiscreteC2) hx
  rw [RepresentationRing.regular, aug_mul_mk, h2, aug_one] at this
  omega

open OrthogonalRepresentation RepresentationRing.RegularSanity in
/-- Non-instance: for the group of order two, `ρ_{C₂} ≠ 1 + 1 = 2 · [trivial line]` in `R(C₂)`,
although both have augmentation `2`: the trace character at the generator is `0` on `ρ_{C₂}`
(left translation has no fixed basis vector) and `2` on `1 + 1` (false for `ℂ[G]` with the
trivial action, whose class is `|G| · 1`).
Catalogue: ht-con-regular-representation-element-cg-in-r-g. -/
theorem RepresentationRing.regular_discreteC2_ne_one_add_one :
    RepresentationRing.regular DiscreteC2 ≠ 1 + 1 := by
  have h0 : charAt DiscreteC2 DiscreteC2.gen (RepresentationRing.regular DiscreteC2) = 0 := by
    rw [RepresentationRing.regular, charAt_mk]
    change LinearMap.trace ℂ (MonoidAlgebra ℂ DiscreteC2)
      (Representation.leftRegular ℂ DiscreteC2 DiscreteC2.gen) = 0
    rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis DiscreteC2 ℂ), Matrix.trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply]
    simp only [Representation.leftRegular, Representation.ofMulAction_single, smul_eq_mul,
      MonoidAlgebra.basis, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single]
    rw [Finsupp.single_apply, if_neg]
    intro h
    exact (by decide : DiscreteC2.gen ≠ 1) (mul_right_cancel (h.trans (one_mul i).symm))
  intro h
  have := congrArg (charAt DiscreteC2 DiscreteC2.gen) h
  rw [h0, map_add, charAt_one] at this
  norm_num at this

end Regular
