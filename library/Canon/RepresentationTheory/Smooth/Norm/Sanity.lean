import Canon.RepresentationTheory.Smooth.Norm
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TensorProduct Polynomial

namespace SmoothNormSanity

section Action

variable {B : AlgebraicGeometry.Scheme.{u}} {G X : Over B} [GrpObj G] [ModObj G X]

/-- Every action over the base `B` preserves the fibres of the structure map `X → B`.
Catalogue: nt-def-group-acting-on-a-scheme-over-a-base-fiber-preserving-action. -/
theorem isFiberPreserving_toUnit : ModObj.IsFiberPreserving (G := G) (toUnit X) :=
  toUnit_unique _ _

/-- Over `X` itself (`p = id`) only the trivial action `(g, x) ↦ x` preserves fibres.
Catalogue: nt-def-group-acting-on-a-scheme-over-a-base-fiber-preserving-action. -/
theorem isFiberPreserving_id_iff :
    ModObj.IsFiberPreserving (G := G) (𝟙 X) ↔ ModObj.smul (M := G) (X := X) = snd G X := by
  simp only [ModObj.IsFiberPreserving, Category.comp_id]

/-- `G × X → X ×_Y X` is `(g, x) ↦ (gx, x)`: first component the action, second the projection.
Catalogue: nt-def-group-acting-on-a-scheme-over-a-base-fiber-preserving-action. -/
theorem actionGraph_fst_snd {Y : Over B} (p : X ⟶ Y) (h : ModObj.IsFiberPreserving (G := G) p) :
    ModObj.actionGraph p h ≫ pullback.fst _ _ = (ModObj.smul (M := G) (X := X)).left ∧
      ModObj.actionGraph p h ≫ pullback.snd _ _ = (snd G X).left :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

end Action

section Kottwitz

variable {F A : Type*} [NormedField F] [CommRing A] [Algebra F A]

/-- `N_Y(x) = 0` iff `x ∈ Y(F)`, i.e. `x` kills `I(Y)`.
Catalogue: nt-def-norm-n-y-measuring-distance-to-a-closed-subscheme. -/
theorem reducedClosedSubschemeGens_norm_eq_zero_iff (Y : ReducedClosedSubschemeGens A)
    (x : A →ₐ[F] F) : Y.norm x = 0 ↔ Ideal.span (Y.gens : Set A) ≤ RingHom.ker x := by
  rw [ReducedClosedSubschemeGens.norm, NNReal.coe_eq_zero, ← nonpos_iff_eq_zero,
    Finset.sup_le_iff, Ideal.span_le]
  simp [Set.subset_def, RingHom.mem_ker]

/-- The unit ideal of `ℝ[X]` (`Y = ∅`), presented by `X, X - 1`. -/
def unitIdealGens : ReducedClosedSubschemeGens ℝ[X] where
  gens := {X, X - 1}
  isRadical := by
    have h1 : (X : ℝ[X]) ∈ Ideal.span (({X, X - 1} : Finset ℝ[X]) : Set ℝ[X]) :=
      Ideal.subset_span (by simp)
    have h2 : (X - 1 : ℝ[X]) ∈ Ideal.span (({X, X - 1} : Finset ℝ[X]) : Set ℝ[X]) :=
      Ideal.subset_span (by simp)
    have h : Ideal.span (({X, X - 1} : Finset ℝ[X]) : Set ℝ[X]) = ⊤ :=
      (Ideal.eq_top_iff_one _).mpr (by simpa using Ideal.sub_mem _ h1 h2)
    rw [h]
    exact le_top

/-- The reduced closed point `Y = {0} ⊂ 𝔸¹_ℝ = Spec ℝ[X]`, `I(Y) = (X)`: prime, hence radical;
`N_Y(x) = |x|`. See more: clay-harmonic-analysis-trace-formula, §19.1 (a closed subscheme of an
affine variety).
Catalogue: nt-def-norm-n-y-measuring-distance-to-a-closed-subscheme. -/
def originPointGens : ReducedClosedSubschemeGens ℝ[X] where
  gens := {X}
  isRadical := by
    rw [Finset.coe_singleton]
    exact ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X).isRadical

/-- `N_Y(3) = max(|3|, |3 - 1|) = 3` for `Y = ∅ ⊆ 𝔸¹_ℝ` cut out by `X, X - 1`.
Catalogue: nt-def-norm-n-y-measuring-distance-to-a-closed-subscheme. -/
theorem unitIdealGens_norm_three : unitIdealGens.norm (aeval (3 : ℝ)) = 3 := by
  have h1 : ‖aeval (3 : ℝ) (X : ℝ[X])‖₊ = 3 := by apply NNReal.eq; norm_num [Real.norm_eq_abs]
  have h2 : ‖aeval (3 : ℝ) (X - 1 : ℝ[X])‖₊ = 2 := by
    apply NNReal.eq; norm_num [Real.norm_eq_abs]
  show ((({X, X - 1} : Finset ℝ[X]).sup fun f => ‖aeval (3 : ℝ) f‖₊ : NNReal) : ℝ) = 3
  rw [Finset.sup_insert, Finset.sup_singleton, h1, h2, sup_eq_left.mpr (by norm_num)]
  norm_num

/-- `N_{x₀}(x) = 0` iff `x = x₀`.
Catalogue: nt-def-the-norm-n-x0-at-a-rational-point-built-from-algebra-generat. -/
theorem vanishingAlgebraGenerators_norm_eq_zero_iff {x₀ : A →ₐ[F] F}
    (g : VanishingAlgebraGenerators x₀) (x : A →ₐ[F] F) : g.norm x = 0 ↔ x = x₀ := by
  have key : g.norm x = 0 ↔ ∀ f ∈ g.gens, x f = 0 := by
    rw [VanishingAlgebraGenerators.norm, NNReal.coe_eq_zero, ← nonpos_iff_eq_zero,
      Finset.sup_le_iff]
    simp
  rw [key]
  constructor
  · intro h
    exact AlgHom.ext_of_adjoin_eq_top g.adjoin_eq_top fun f hf => by
      rw [h f hf, g.map_eq_zero f hf]
  · rintro rfl
    exact g.map_eq_zero

/-- `X, X²` generate `ℝ[X]` and vanish at `0`. -/
def originGens : VanishingAlgebraGenerators (aeval (0 : ℝ) : ℝ[X] →ₐ[ℝ] ℝ) where
  gens := {X, X ^ 2}
  adjoin_eq_top := by
    rw [eq_top_iff, ← Polynomial.adjoin_X]
    exact Algebra.adjoin_mono (by simp)
  map_eq_zero := by simp

/-- The rational point `x₀ = 2` of `𝔸¹_ℝ = Spec ℝ[X]` with the algebra generator `X - 2`, which
vanishes there; `N_{x₀}(x) = |x - 2|`. See more: clay-harmonic-analysis-trace-formula, §19.2.
Catalogue: nt-def-the-norm-n-x0-at-a-rational-point-built-from-algebra-generat. -/
def pointTwoGens : VanishingAlgebraGenerators (aeval (2 : ℝ) : ℝ[X] →ₐ[ℝ] ℝ) where
  gens := {X - C 2}
  adjoin_eq_top := by
    rw [eq_top_iff, ← Polynomial.adjoin_X, Algebra.adjoin_le_iff, Finset.coe_singleton,
      Set.singleton_subset_iff]
    have h : (X : ℝ[X]) = (X - C 2) + algebraMap ℝ ℝ[X] 2 := by simp
    rw [SetLike.mem_coe, h]
    exact Subalgebra.add_mem _ (Algebra.subset_adjoin (by simp)) (Subalgebra.algebraMap_mem _ _)
  map_eq_zero := by simp

/-- `N_0(2) = max(|2|, |2²|) = 4` on `𝔸¹_ℝ` with the generators `X, X²`.
Catalogue: nt-def-the-norm-n-x0-at-a-rational-point-built-from-algebra-generat. -/
theorem originGens_norm_two : originGens.norm (aeval (2 : ℝ)) = 4 := by
  have h1 : ‖aeval (2 : ℝ) (X : ℝ[X])‖₊ = 2 := by apply NNReal.eq; norm_num [Real.norm_eq_abs]
  have h2 : ‖aeval (2 : ℝ) (X ^ 2 : ℝ[X])‖₊ = 4 := by
    apply NNReal.eq; norm_num [Real.norm_eq_abs]
  show ((({X, X ^ 2} : Finset ℝ[X]).sup fun f => ‖aeval (2 : ℝ) f‖₊ : NNReal) : ℝ) = 4
  rw [Finset.sup_insert, Finset.sup_singleton, h1, h2, sup_eq_right.mpr (by norm_num)]
  norm_num

end Kottwitz

section Cartan

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base} {G : Type*} [Group G] (D : RootPairing.CartanDecomposition b G)
  (Q : P.WeylInvariantInnerProduct)

theorem coweight_eq {g : G} {ν : N} (hν : b.IsDominantCocharacter ν)
    (hg : g ∈ DoubleCoset.doubleCoset (D.uniformizerPow (.ofAdd ν)) D.K D.K) :
    D.coweight g = ν :=
  (D.existsUnique g).unique (D.existsUnique g).exists.choose_spec ⟨hν, hg⟩

theorem mem_doubleCoset_mul_mul {k k' g x : G} (hk : k ∈ D.K) (hk' : k' ∈ D.K)
    (hg : g ∈ DoubleCoset.doubleCoset x D.K D.K) :
    k * g * k' ∈ DoubleCoset.doubleCoset x D.K D.K := by
  obtain ⟨a, ha, c, hc, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨k * a, D.K.mul_mem hk ha, c * k', D.K.mul_mem hc hk', by simp only [mul_assoc]⟩

/-- `‖k‖_G = exp 0 = 1` for `k ∈ K` (its coweight is `0`).
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
theorem cartan_norm_of_mem {k : G} (hk : k ∈ D.K) : D.norm Q k = 1 := by
  have h0 : b.IsDominantCocharacter (0 : N) := by
    intro i _
    simp
  have h : D.coweight k = 0 :=
    coweight_eq D h0 (DoubleCoset.mem_doubleCoset.mpr ⟨k, hk, 1, D.K.one_mem, by simp⟩)
  unfold RootPairing.CartanDecomposition.norm
  rw [h]
  simp

/-- `‖π^ν‖_G = exp ‖ν‖_E` for dominant `ν`.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
theorem cartan_norm_uniformizerPow {ν : N} (hν : b.IsDominantCocharacter ν) :
    D.norm Q (D.uniformizerPow (.ofAdd ν)) = Real.exp √(Q.form (1 ⊗ₜ ν) (1 ⊗ₜ ν)) := by
  unfold RootPairing.CartanDecomposition.norm
  rw [coweight_eq D hν (DoubleCoset.mem_doubleCoset_self _ _ _)]

/-- `‖g‖_G ≥ 1`.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
theorem one_le_cartan_norm (g : G) : 1 ≤ D.norm Q g :=
  Real.one_le_exp (Real.sqrt_nonneg _)

/-- `‖·‖_G` is bi-`K`-invariant: `‖k g k'‖_G = ‖g‖_G`.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
theorem cartan_norm_mul_mul {k k' : G} (hk : k ∈ D.K) (hk' : k' ∈ D.K) (g : G) :
    D.norm Q (k * g * k') = D.norm Q g := by
  obtain ⟨hν, hg⟩ := (D.existsUnique g).exists.choose_spec
  have h : D.coweight (k * g * k') = D.coweight g :=
    coweight_eq D hν (mem_doubleCoset_mul_mul D hk hk' hg)
  unfold RootPairing.CartanDecomposition.norm
  rw [h]

/-- `‖π^{s_i^∨ ν}‖_G = ‖π^ν‖_G`: the Weyl representative of `s_i` lies in `K`.
Catalogue: nt-def-abstract-cartan-decomposition-norm-on-a-split-p-adic-group. -/
theorem cartan_norm_uniformizerPow_coreflection (i : ι) (ν : N) :
    D.norm Q (D.uniformizerPow (.ofAdd (P.coreflection i ν))) =
      D.norm Q (D.uniformizerPow (.ofAdd ν)) := by
  obtain ⟨k, hk, h⟩ := D.weylRepresentative i
  rw [← h ν, cartan_norm_mul_mul D Q hk (D.K.inv_mem hk)]

/-- For `M = 1`, `‖1g‖_{1\G} = ‖g‖_G`.
Catalogue: nt-def-the-quotient-norm-on-m-g-via-an-infimum-over-m. -/
theorem quotientNorm_bot (g : G) :
    D.quotientNorm Q ⊥ (Quotient.mk (QuotientGroup.rightRel ⊥) g) = D.norm Q g := by
  show ⨅ m : (⊥ : Subgroup G), D.norm Q (m * g) = D.norm Q g
  have h : ∀ m : (⊥ : Subgroup G), (m : G) = 1 := fun m => Subgroup.mem_bot.mp m.2
  simp [h]

/-- For `M = G`, `G\G` is a point and `‖·‖_{G\G} = 1`.
Catalogue: nt-def-the-quotient-norm-on-m-g-via-an-infimum-over-m. -/
theorem quotientNorm_top (g : G) :
    D.quotientNorm Q ⊤ (Quotient.mk (QuotientGroup.rightRel ⊤) g) = 1 := by
  show ⨅ m : (⊤ : Subgroup G), D.norm Q (m * g) = 1
  apply le_antisymm
  · refine (ciInf_le ⟨1, ?_⟩ ⟨g⁻¹, Subgroup.mem_top _⟩).trans_eq ?_
    · rintro _ ⟨m, rfl⟩
      exact one_le_cartan_norm D Q _
    · simp [cartan_norm_of_mem D Q D.K.one_mem]
  · exact le_ciInf fun m => one_le_cartan_norm D Q _

/-- `‖Mg‖_{M\G} ≤ ‖g‖_G`.
Catalogue: nt-def-the-quotient-norm-on-m-g-via-an-infimum-over-m. -/
theorem quotientNorm_le (H : Subgroup G) (g : G) :
    D.quotientNorm Q H (Quotient.mk (QuotientGroup.rightRel H) g) ≤ D.norm Q g := by
  show ⨅ m : H, D.norm Q (m * g) ≤ D.norm Q g
  refine (ciInf_le ⟨1, ?_⟩ 1).trans_eq (by simp)
  rintro _ ⟨m, rfl⟩
  exact one_le_cartan_norm D Q _

end Cartan

section Unipotent

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {Ψ : Set ι} {F U : Type*} [NormedField F] [Group U] (c : P.UnipotentRootCoordinates Ψ F U)

include c in
theorem bddAbove_range_norm (f : P.unipotentRadicalRootSet Ψ → F) :
    BddAbove (Set.range fun α => ‖f α‖) :=
  haveI := c.finite_rootSet
  (Set.finite_range _).bddAbove

/-- `|u_α| ≤ N_{e_U}(u)` for every `α ∈ R_U`.
Catalogue: nt-def-the-coordinate-function-n-eu-on-a-unipotent-radical-via-root. -/
theorem norm_coord_le_normAtOne (u : U) (α : P.unipotentRadicalRootSet Ψ) :
    ‖c.coord u α‖ ≤ c.normAtOne u :=
  le_ciSup (f := fun β : P.unipotentRadicalRootSet Ψ => ‖c.coord u β‖)
    (bddAbove_range_norm c _) α

/-- `N_{e_U}(u) = 0` iff all `u_α = 0`, i.e. `u = e_U`.
Catalogue: nt-def-the-coordinate-function-n-eu-on-a-unipotent-radical-via-root. -/
theorem normAtOne_eq_zero_iff (u : U) : c.normAtOne u = 0 ↔ u = 1 := by
  constructor
  · intro h
    apply c.coord.injective
    rw [c.coord_one]
    funext α
    exact norm_eq_zero.mp
      (le_antisymm ((norm_coord_le_normAtOne c u α).trans_eq h) (norm_nonneg _))
  · rintro rfl
    simp [RootPairing.UnipotentRootCoordinates.normAtOne, c.coord_one]

/-- Degenerate: with `R_U = ∅` (`U` trivial), `N_{e_U}(u) = 0`.
Catalogue: nt-def-the-coordinate-function-n-eu-on-a-unipotent-radical-via-root. -/
theorem normAtOne_of_isEmpty [IsEmpty (P.unipotentRadicalRootSet Ψ)] (u : U) :
    c.normAtOne u = 0 :=
  Real.iSup_of_isEmpty _

/-- `N_{e_U}(x_α(t)) = |t|` on the root subgroup `U_α`.
Catalogue: nt-def-the-coordinate-function-n-eu-on-a-unipotent-radical-via-root. -/
theorem normAtOne_rootHom (α : P.unipotentRadicalRootSet Ψ) (t : F) :
    c.normAtOne (c.rootHom α (.ofAdd t)) = ‖t‖ := by
  refine le_antisymm (Real.iSup_le (fun β => ?_) (norm_nonneg _)) ?_
  · by_cases h : β = α
    · rw [h, c.coord_rootHom_self]
    · rw [c.coord_rootHom_ne α β t h, norm_zero]
      exact norm_nonneg _
  · have := norm_coord_le_normAtOne c (c.rootHom α (.ofAdd t)) α
    rwa [c.coord_rootHom_self] at this

/-- (19.4.2): `N_{e_U}(a u a⁻¹) ≤ sup_α |α(a)| · N_{e_U}(u)` for `a ∈ A(F)`.
Catalogue: nt-def-the-coordinate-function-n-eu-on-a-unipotent-radical-via-root. -/
theorem normAtOne_torusAct_le (a : Multiplicative M →* Fˣ) (u : U) :
    c.normAtOne (c.torusAct a u) ≤
      (⨆ α : P.unipotentRadicalRootSet Ψ, ‖(a (.ofAdd (P.root α)) : F)‖) * c.normAtOne u := by
  have h0 : 0 ≤ ⨆ α : P.unipotentRadicalRootSet Ψ, ‖(a (.ofAdd (P.root α)) : F)‖ :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun α => ?_)
    (mul_nonneg h0 (Real.iSup_nonneg fun _ => norm_nonneg _))
  rw [c.coord_torusAct, norm_mul]
  exact mul_le_mul
    (le_ciSup (f := fun β : P.unipotentRadicalRootSet Ψ => ‖(a (.ofAdd (P.root β)) : F)‖)
      (haveI := c.finite_rootSet; (Set.finite_range _).bddAbove) α)
    (norm_coord_le_normAtOne c u α) (norm_nonneg _) h0

end Unipotent

section Bounded

/-- For the trivial group, bounded modulo conjugation is bounded (`Bornology.inCompact`).
Catalogue: nt-def-bounded-modulo-conjugation. -/
theorem isBoundedModuloConjugation_bot_iff {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] (V : Set X) :
    MulAction.IsBoundedModuloConjugation (⊥ : Subgroup G) V ↔
      @Bornology.IsBounded X (Bornology.inCompact X) V := by
  rw [Bornology.inCompact.isBounded_iff]
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun v hv => ?_⟩
    obtain ⟨g, hg⟩ := h v hv
    have : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
    simpa [this] using hg
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun v hv => ⟨1, by simpa using h hv⟩⟩

/-- `ℝ` is bounded modulo `ℝˣ` (every `v` is conjugate into `{0, 1}`).
Catalogue: nt-def-bounded-modulo-conjugation. -/
theorem univ_isBoundedModuloConjugation_units :
    MulAction.IsBoundedModuloConjugation ℝˣ (Set.univ : Set ℝ) := by
  refine ⟨{0, 1}, (Set.toFinite _).isCompact, fun v _ => ?_⟩
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv]⟩
  · exact ⟨(Units.mk0 v hv)⁻¹, by simp [Units.smul_def, hv]⟩

/-- `ℝ` is not bounded modulo the trivial group.
Catalogue: nt-def-bounded-modulo-conjugation. -/
theorem not_univ_isBoundedModuloConjugation_bot :
    ¬ MulAction.IsBoundedModuloConjugation (⊥ : Subgroup ℝˣ) (Set.univ : Set ℝ) := by
  rw [isBoundedModuloConjugation_bot_iff, Bornology.inCompact.isBounded_iff]
  rintro ⟨C, hC, h⟩
  exact noncompact_univ ℝ (Set.univ_subset_iff.mp h ▸ hC)

/-- A continuous map into a metric space is locally bounded.
Catalogue: nt-def-locally-bounded-function. -/
theorem isLocallyBounded_of_continuous {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Continuous f) : f.IsLocallyBounded := fun x =>
  ⟨f ⁻¹' Metric.ball (f x) 1, hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos),
    Metric.isBounded_ball.subset (Set.image_preimage_subset _ _)⟩

/-- `x ↦ x⁻¹` on `ℝ` (`0⁻¹ = 0`) is not locally bounded: it is unbounded near `0`.
Catalogue: nt-def-locally-bounded-function. -/
theorem not_isLocallyBounded_inv : ¬ Function.IsLocallyBounded (fun x : ℝ => x⁻¹) := by
  intro h
  obtain ⟨U, hU, hb⟩ := h 0
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have h1 : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), y ∈ U := mem_nhdsWithin_of_mem_nhds hU
  have h2 : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), C < y⁻¹ :=
    tendsto_inv_nhdsGT_zero.eventually_gt_atTop C
  obtain ⟨y, hyU, hy⟩ := (h1.and h2).exists
  have := hC _ ⟨y, hyU, rfl⟩
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self y⁻¹]

end Bounded

section SL2

open Matrix
open scoped MatrixGroups

section RootDatum

/-- The roots `±α` of `SL₂` in `X^*(A) = Dual ℤ ℤ`: `α = 2` (`t ↦ t²`). -/
def rootSL2 : Bool ↪ Module.Dual ℤ ℤ :=
  ⟨fun b => if b then (2 : ℤ) • LinearMap.id else (-2 : ℤ) • LinearMap.id, by
    intro a b h
    have := LinearMap.congr_fun h 1
    cases a <;> cases b <;> first | rfl | (simp at this)⟩

/-- The coroots `±α^∨` of `SL₂` in `X_*(A) = ℤ`: `α^∨ = 1` (`t ↦ diag(t, t⁻¹)`). -/
def corootSL2 : Bool ↪ ℤ :=
  ⟨fun b => if b then 1 else -1, by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

/-- The root datum of `SL₂` over `ℤ`: weights `Dual ℤ ℤ`, coweights `ℤ`, pairing evaluation. -/
def sl2 : RootPairing Bool ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := rootSL2
  coroot := corootSL2
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> rfl

@[simp] theorem sl2_root (b : Bool) :
    sl2.root b = if b then (2 : ℤ) • LinearMap.id else (-2 : ℤ) • LinearMap.id := rfl

@[simp] theorem sl2_coroot (b : Bool) : sl2.coroot b = if b then 1 else -1 := rfl

@[simp] theorem sl2_toLinearMap : sl2.toLinearMap = LinearMap.id := rfl

/-- The base `{α}` of the `SL₂` root datum (the upper-triangular Borel). -/
def sl2Base : sl2.Base where
  support := {true}
  linearIndepOn_root := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    intro h
    have := LinearMap.congr_fun h 1
    simp at this
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]
    simp
  root_mem_or_neg_mem i := by
    cases i
    · right
      have e : -sl2.root false = sl2.root true := by ext; simp
      rw [e]
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp))
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))
  coroot_mem_or_neg_mem i := by
    cases i
    · right
      have e : -sl2.coroot false = sl2.coroot true := by simp
      rw [e]
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp))
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))

/-- `ν ∈ X_*(A) = ℤ` is dominant iff `⟨α, ν⟩ = 2ν ≥ 0`, i.e. `ν ≥ 0`. -/
theorem sl2Base_isDominantCocharacter_iff (ν : ℤ) :
    sl2Base.IsDominantCocharacter ν ↔ 0 ≤ ν := by
  show (∀ i ∈ ({true} : Finset Bool), 0 ≤ sl2.flip.toLinearMap ν (sl2.flip.coroot i)) ↔ 0 ≤ ν
  simp only [Finset.mem_singleton, forall_eq]
  show 0 ≤ (sl2.root true) ν ↔ 0 ≤ ν
  simp

/-- The coreflection `s_α^∨` of `SL₂` is `ν ↦ -ν` on `X_*(A) = ℤ`. -/
theorem sl2_coreflection (i : Bool) : (sl2.coreflection i).toLinearMap = -LinearMap.id := by
  apply LinearMap.ext_ring
  rw [LinearEquiv.coe_toLinearMap, RootPairing.coreflection_apply]
  cases i <;> simp [RootPairing.root']

end RootDatum

section Form

/-- `(x, y) ↦ xy` on `a = ℝ ⊗[ℤ] ℤ ≅ ℝ`. -/
def sl2Form : LinearMap.BilinForm ℝ (ℝ ⊗[ℤ] ℤ) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap
    (TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ).toLinearMap

/-- The Weyl-invariant inner product on `a = ℝ ⊗ X_*(A)` of `SL₂`: `(1 ⊗ ν, 1 ⊗ μ) = νμ`,
symmetric, positive definite and invariant under `s_α^∨ = -1`.
See more: clay-harmonic-analysis-trace-formula, §18.11, unnumbered (the split group `SL₂`). -/
def sl2WeylForm : sl2.WeylInvariantInnerProduct where
  form := sl2Form
  symm x y := by simp [sl2Form, mul_comm]
  pos x hx := by
    have : TensorProduct.AlgebraTensorModule.rid ℤ ℝ ℝ x ≠ 0 := by
      simpa using hx
    simpa [sl2Form] using mul_self_pos.mpr this
  coreflection i x y := by
    simp [sl2_coreflection, LinearMap.baseChange_neg, LinearMap.baseChange_id]

end Form

section Unipotent

variable (p : ℕ) [Fact p.Prime]

/-- `[[1, x], [0, 1]] ∈ SL₂(ℚ_p)`. -/
def upper (x : ℚ_[p]) : SL(2, ℚ_[p]) := ⟨!![1, x; 0, 1], by simp [det_fin_two]⟩

@[simp] theorem coe_upper (x : ℚ_[p]) :
    ((upper p x : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![1, x; 0, 1] := rfl

/-- The unipotent radical `U(ℚ_p) = {[[1, x], [0, 1]]}` of the upper Borel of `SL₂`. -/
def unipotentUpper : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | g 0 0 = 1 ∧ g 1 0 = 0 ∧ g 1 1 = 1}
  mul_mem' {a b} ha hb := by
    obtain ⟨ha0, ha1, ha2⟩ := ha
    obtain ⟨hb0, hb1, hb2⟩ := hb
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two, ha0, ha1, ha2, hb0, hb1, hb2]
  one_mem' := by simp
  inv_mem' {a} ha := by
    obtain ⟨ha0, ha1, ha2⟩ := ha
    refine ⟨?_, ?_, ?_⟩ <;> simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, ha0, ha1, ha2]

theorem true_mem_unipotentRadicalRootSet : true ∈ sl2.unipotentRadicalRootSet {true} := by
  refine ⟨rfl, fun h => ?_⟩
  have : sl2.reflectionPerm true true ∈ ({true} : Set Bool) := h.2
  simp [sl2] at this

theorem upper_mem_unipotentUpper (x : ℚ_[p]) : upper p x ∈ unipotentUpper p :=
  show _ ∧ _ ∧ _ by simp [upper]

theorem upper_add (x y : ℚ_[p]) : upper p (x + y) = upper p x * upper p y := by
  ext i j
  simp only [coe_upper, SpecialLinearGroup.coe_mul, mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The root subgroup `x_α : t ↦ [[1, t], [0, 1]]` of `U`. -/
def upperHom : Multiplicative ℚ_[p] →* unipotentUpper p where
  toFun t := ⟨upper p t.toAdd, upper_mem_unipotentUpper p _⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper]
  map_mul' s t := Subtype.ext (upper_add p _ _)

theorem eq_true_of_mem_unipotentRadicalRootSet (α : sl2.unipotentRadicalRootSet {true}) :
    α = ⟨true, true_mem_unipotentRadicalRootSet⟩ :=
  Subtype.ext (Set.sdiff_subset α.2 : (α : Bool) ∈ ({true} : Set Bool))

end Unipotent

section Cartan

variable (p : ℕ) [Fact p.Prime]

/-- All entries of `A` have norm `≤ r`. -/
def EntriesLE (A : Matrix (Fin 2) (Fin 2) ℚ_[p]) (r : ℝ) : Prop := ∀ i j, ‖A i j‖ ≤ r

theorem entriesLE_mul {A B : Matrix (Fin 2) (Fin 2) ℚ_[p]} {r s : ℝ} (hA : EntriesLE p A r)
    (hB : EntriesLE p B s) (hr : 0 ≤ r) : EntriesLE p (A * B) (r * s) := by
  intro i j
  rw [mul_apply, Fin.sum_univ_two]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) hr

/-- `K = SL₂(ℤ_p)`: the elements of `SL₂(ℚ_p)` with integral entries. -/
def intSL2 : Subgroup SL(2, ℚ_[p]) where
  carrier := {g | EntriesLE p (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1}
  mul_mem' {a b} ha hb := by
    have h := entriesLE_mul p ha hb zero_le_one
    rw [mul_one] at h
    exact h
  one_mem' i j := by
    rw [SpecialLinearGroup.coe_one, one_apply]
    split_ifs <;> simp
  inv_mem' {a} ha i j := by
    rw [SpecialLinearGroup.coe_inv, adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simpa using ha _ _

theorem mem_intSL2 {g : SL(2, ℚ_[p])} : g ∈ intSL2 p ↔ ∀ i j, ‖g i j‖ ≤ 1 := Iff.rfl

theorem entriesLE_of_mem_doubleCoset {g x : SL(2, ℚ_[p])} {r : ℝ} (hr : 0 ≤ r)
    (hg : g ∈ DoubleCoset.doubleCoset x (intSL2 p) (intSL2 p))
    (hx : EntriesLE p (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) r) :
    EntriesLE p (g : Matrix (Fin 2) (Fin 2) ℚ_[p]) r := by
  obtain ⟨k, hk, k', hk', rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  have h := entriesLE_mul p (entriesLE_mul p hk hx zero_le_one) hk' (by positivity)
  simpa [SpecialLinearGroup.coe_mul] using h

theorem mem_doubleCoset_symm {g x : SL(2, ℚ_[p])}
    (hg : g ∈ DoubleCoset.doubleCoset x (intSL2 p) (intSL2 p)) :
    x ∈ DoubleCoset.doubleCoset g (intSL2 p) (intSL2 p) := by
  obtain ⟨k, hk, k', hk', rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨k⁻¹, (intSL2 p).inv_mem hk, k'⁻¹, (intSL2 p).inv_mem hk', by group⟩

/-- `diag(t, t⁻¹) ∈ SL₂(ℚ_p)`. -/
def diag2 (t : ℚ_[p]ˣ) : SL(2, ℚ_[p]) :=
  ⟨!![(t : ℚ_[p]), 0; 0, (t : ℚ_[p])⁻¹], by simp [det_fin_two]⟩

@[simp] theorem coe_diag2 (t : ℚ_[p]ˣ) :
    ((diag2 p t : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      !![(t : ℚ_[p]), 0; 0, (t : ℚ_[p])⁻¹] := rfl

/-- `t ↦ diag(t, t⁻¹)`, the cocharacter `α^∨ : 𝔾_m → A ⊂ SL₂` on `ℚ_p`-points. -/
def diagHom : ℚ_[p]ˣ →* SL(2, ℚ_[p]) where
  toFun := diag2 p
  map_one' := by
    ext i j
    simp only [coe_diag2, SpecialLinearGroup.coe_one]
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    ext i j
    simp only [coe_diag2, SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, mul_comm]

@[simp] theorem diagHom_apply (t : ℚ_[p]ˣ) :
    ((diagHom p t : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      !![(t : ℚ_[p]), 0; 0, (t : ℚ_[p])⁻¹] := rfl

/-- The uniformiser `p` of `ℚ_p` as a unit. -/
def piUnit : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

/-- `ν ↦ π^ν = ν(p) = diag(p^ν, p^{-ν})`. -/
def uniformizerPow : Multiplicative ℤ →* SL(2, ℚ_[p]) :=
  (diagHom p).comp (zpowersHom ℚ_[p]ˣ (piUnit p))

theorem uniformizerPow_apply (ν : ℤ) :
    ((uniformizerPow p (.ofAdd ν) : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      !![(p : ℚ_[p]) ^ ν, 0; 0, ((p : ℚ_[p]) ^ ν)⁻¹] := by
  show ((diagHom p (piUnit p ^ ν) : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = _
  rw [diagHom_apply, Units.val_zpow_eq_zpow_val, piUnit, Units.val_mk0]

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem norm_p_zpow (ν : ℤ) : ‖(p : ℚ_[p]) ^ ν‖ = (p : ℝ) ^ (-ν) := by
  rw [norm_zpow, Padic.norm_p, _root_.inv_zpow, _root_.zpow_neg]

theorem entriesLE_uniformizerPow {ν : ℤ} (hν : 0 ≤ ν) :
    EntriesLE p ((uniformizerPow p (.ofAdd ν) : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p])
      ((p : ℝ) ^ ν) := by
  have h1 := one_lt_p p
  have hle : (p : ℝ) ^ (-ν) ≤ (p : ℝ) ^ ν := (zpow_le_zpow_iff_right₀ h1).mpr (by omega)
  have hpos : (0 : ℝ) ≤ (p : ℝ) ^ ν := by positivity
  intro i j
  rw [uniformizerPow_apply]
  fin_cases i <;> fin_cases j
  · show ‖(p : ℚ_[p]) ^ ν‖ ≤ _
    rw [norm_p_zpow]
    exact hle
  · show ‖(0 : ℚ_[p])‖ ≤ _
    simpa using hpos
  · show ‖(0 : ℚ_[p])‖ ≤ _
    simpa using hpos
  · show ‖((p : ℚ_[p]) ^ ν)⁻¹‖ ≤ _
    rw [norm_inv, norm_p_zpow, ← _root_.zpow_neg, neg_neg]

theorem le_of_entriesLE_uniformizerPow {ν : ℤ} {r : ℝ}
    (h : EntriesLE p ((uniformizerPow p (.ofAdd ν) : SL(2, ℚ_[p])) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]) r) : (p : ℝ) ^ ν ≤ r := by
  have h11 := h 1 1
  rw [uniformizerPow_apply] at h11
  change ‖((p : ℚ_[p]) ^ ν)⁻¹‖ ≤ r at h11
  rwa [norm_inv, norm_p_zpow, ← _root_.zpow_neg, neg_neg] at h11

theorem eq_of_mem_doubleCoset {g : SL(2, ℚ_[p])} {ν μ : ℤ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ)
    (hgν : g ∈ DoubleCoset.doubleCoset (uniformizerPow p (.ofAdd ν)) (intSL2 p) (intSL2 p))
    (hgμ : g ∈ DoubleCoset.doubleCoset (uniformizerPow p (.ofAdd μ)) (intSL2 p) (intSL2 p)) :
    ν = μ := by
  have hνμ : uniformizerPow p (.ofAdd ν) ∈
      DoubleCoset.doubleCoset (uniformizerPow p (.ofAdd μ)) (intSL2 p) (intSL2 p) := by
    rw [← DoubleCoset.doubleCoset_eq_of_mem hgμ]
    exact mem_doubleCoset_symm p hgν
  have hμν := mem_doubleCoset_symm p hνμ
  have h1 := one_lt_p p
  have a := le_of_entriesLE_uniformizerPow p
    (entriesLE_of_mem_doubleCoset p (by positivity) hνμ (entriesLE_uniformizerPow p hμ))
  have b := le_of_entriesLE_uniformizerPow p
    (entriesLE_of_mem_doubleCoset p (by positivity) hμν (entriesLE_uniformizerPow p hν))
  exact le_antisymm ((zpow_le_zpow_iff_right₀ h1).mp a) ((zpow_le_zpow_iff_right₀ h1).mp b)

/-- `[[1, 0], [x, 1]] ∈ SL₂(ℚ_p)`. -/
def lower (x : ℚ_[p]) : SL(2, ℚ_[p]) := ⟨!![1, 0; x, 1], by simp [det_fin_two]⟩

@[simp] theorem coe_lower (x : ℚ_[p]) :
    ((lower p x : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![1, 0; x, 1] := rfl

theorem upper_mem {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : upper p x ∈ intSL2 p := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hx]

theorem lower_mem {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : lower p x ∈ intSL2 p := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hx]

/-- The Weyl element `[[0, 1], [-1, 0]] ∈ K`. -/
def weylSL2 : SL(2, ℚ_[p]) := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩

@[simp] theorem coe_weylSL2 :
    ((weylSL2 p : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![0, 1; -1, 0] := rfl

theorem weylSL2_mem : weylSL2 p ∈ intSL2 p := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Reduction: if the `(1, 1)` entry of `h` has the largest norm, `h ∈ K π^ν K` with `ν ≥ 0`
(`[[1, -b/d], [0, 1]] h [[1, 0], [-c/d, 1]] = diag(d⁻¹, d)`). -/
theorem exists_mem_doubleCoset_of_max {h : SL(2, ℚ_[p])} (hmax : ∀ i j, ‖h i j‖ ≤ ‖h 1 1‖) :
    ∃ ν : ℤ, 0 ≤ ν ∧
      h ∈ DoubleCoset.doubleCoset (uniformizerPow p (.ofAdd ν)) (intSL2 p) (intSL2 p) := by
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    have := h.2
    rwa [det_fin_two] at this
  set d := h 1 1 with hd
  have hd1 : 1 ≤ ‖d‖ := by
    by_contra hlt
    rw [not_le] at hlt
    have e : ‖h 0 0 * d - h 0 1 * h 1 0‖ ≤ max (‖h 0 0‖ * ‖d‖) (‖h 0 1‖ * ‖h 1 0‖) := by
      rw [sub_eq_add_neg]
      refine (Padic.nonarchimedean _ _).trans ?_
      rw [norm_neg, norm_mul, norm_mul]
    rw [hdet] at e
    have hd0 : 0 ≤ ‖d‖ := norm_nonneg _
    have : max (‖h 0 0‖ * ‖d‖) (‖h 0 1‖ * ‖h 1 0‖) ≤ ‖d‖ * ‖d‖ :=
      max_le (mul_le_mul (hmax 0 0) le_rfl (norm_nonneg _) hd0)
        (mul_le_mul (hmax 0 1) (hmax 1 0) (norm_nonneg _) hd0)
    rw [norm_one] at e
    nlinarith
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hd1
    linarith
  set ν : ℤ := -d.valuation with hν
  have hnd : ‖d‖ = (p : ℝ) ^ ν := Padic.norm_eq_zpow_neg_valuation hd0
  have h1 := one_lt_p p
  have hν0 : 0 ≤ ν := by
    have : (p : ℝ) ^ (0 : ℤ) ≤ (p : ℝ) ^ ν := by rw [zpow_zero, ← hnd]; exact hd1
    exact (zpow_le_zpow_iff_right₀ h1).mp this
  have hpν : (p : ℚ_[p]) ^ ν ≠ 0 :=
    zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  set u : ℚ_[p] := d * (p : ℚ_[p]) ^ ν with hu
  have hu0 : u ≠ 0 := mul_ne_zero hd0 hpν
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_mul, hnd, norm_p_zpow, ← zpow_add₀ (by positivity), add_neg_cancel, zpow_zero]
  have hbd : ‖-(h 0 1) / d‖ ≤ 1 := by
    rw [norm_div, norm_neg, div_le_one (by positivity)]
    exact hmax 0 1
  have hcd : ‖-(h 1 0) / d‖ ≤ 1 := by
    rw [norm_div, norm_neg, div_le_one (by positivity)]
    exact hmax 1 0
  have hT : diagHom p (Units.mk0 u⁻¹ (inv_ne_zero hu0)) ∈ intSL2 p := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hnu]
  have key : upper p (-(h 0 1) / d) * h * lower p (-(h 1 0) / d) =
      diagHom p (Units.mk0 u⁻¹ (inv_ne_zero hu0)) * uniformizerPow p (.ofAdd ν) := by
    ext i j
    simp only [SpecialLinearGroup.coe_mul, uniformizerPow_apply, diagHom_apply, coe_upper,
      coe_lower, Units.val_mk0, inv_inv]
    rw [Matrix.eta_fin_two (h : Matrix (Fin 2) (Fin 2) ℚ_[p])]
    simp only [mul_fin_two]
    fin_cases i <;> fin_cases j <;> simp [← hd, hu]
    · rw [show ((p : ℚ_[p]) ^ ν)⁻¹ * d⁻¹ * (p : ℚ_[p]) ^ ν = d⁻¹ by field_simp]
      field_simp
      linear_combination hdet
    all_goals field_simp
    all_goals ring
  refine ⟨ν, hν0, DoubleCoset.mem_doubleCoset.mpr ⟨(upper p (-(h 0 1) / d))⁻¹ *
      diagHom p (Units.mk0 u⁻¹ (inv_ne_zero hu0)), (intSL2 p).mul_mem
      ((intSL2 p).inv_mem (upper_mem p hbd)) hT, (lower p (-(h 1 0) / d))⁻¹,
      (intSL2 p).inv_mem (lower_mem p hcd), ?_⟩⟩
  rw [mul_assoc _ _ (uniformizerPow p _), ← key]
  group

theorem exists_mem_doubleCoset (g : SL(2, ℚ_[p])) :
    ∃ ν : ℤ, 0 ≤ ν ∧
      g ∈ DoubleCoset.doubleCoset (uniformizerPow p (.ofAdd ν)) (intSL2 p) (intSL2 p) := by
  have hmove : ∃ k ∈ intSL2 p, ∃ k' ∈ intSL2 p,
      ∀ i j, ‖(k * g * k') i j‖ ≤ ‖(k * g * k') 1 1‖ := by
    obtain ⟨⟨i, j⟩, hm⟩ := Finite.exists_max (fun x : Fin 2 × Fin 2 => ‖g x.1 x.2‖)
    have hm' : ∀ a b, ‖g a b‖ ≤ ‖g i j‖ := fun a b => hm (a, b)
    have hg := Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℚ_[p])
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · refine ⟨weylSL2 p, weylSL2_mem p, weylSL2 p, weylSL2_mem p, fun a b => ?_⟩
      simp only [SpecialLinearGroup.coe_mul, coe_weylSL2]
      rw [hg]
      simp only [mul_fin_two]
      fin_cases a <;> fin_cases b <;> simp <;> exact hm' _ _
    · refine ⟨weylSL2 p, weylSL2_mem p, 1, (intSL2 p).one_mem, fun a b => ?_⟩
      simp only [SpecialLinearGroup.coe_mul, coe_weylSL2, mul_one]
      rw [hg]
      simp only [mul_fin_two]
      fin_cases a <;> fin_cases b <;> simp <;> exact hm' _ _
    · refine ⟨1, (intSL2 p).one_mem, weylSL2 p, weylSL2_mem p, fun a b => ?_⟩
      simp only [SpecialLinearGroup.coe_mul, coe_weylSL2, one_mul]
      rw [hg]
      simp only [mul_fin_two]
      fin_cases a <;> fin_cases b <;> simp <;> exact hm' _ _
    · exact ⟨1, (intSL2 p).one_mem, 1, (intSL2 p).one_mem, fun a b => by simpa using hm' a b⟩
  obtain ⟨k, hk, k', hk', hmax⟩ := hmove
  obtain ⟨ν, hν, hh⟩ := exists_mem_doubleCoset_of_max p hmax
  refine ⟨ν, hν, ?_⟩
  rw [← DoubleCoset.doubleCoset_eq_of_mem hh]
  exact mem_doubleCoset_symm p (DoubleCoset.mem_doubleCoset.mpr ⟨k, hk, k', hk', rfl⟩)

/-- The Cartan decomposition of the split group `SL₂` over `ℚ_p`: `K = SL₂(ℤ_p)`,
`π^ν = diag(p^ν, p^{-ν})`, and `SL₂(ℚ_p) = ⊔_{ν ≥ 0} K π^ν K`, `ν` the unique dominant
coweight (`p^ν` is the largest norm of an entry).
See more: clay-harmonic-analysis-trace-formula, §18.11, unnumbered (`G = SL₂`, `F = ℚ_p`). -/
def sl2CartanDecomposition : RootPairing.CartanDecomposition sl2Base SL(2, ℚ_[p]) where
  K := intSL2 p
  uniformizerPow := uniformizerPow p
  existsUnique g := by
    obtain ⟨ν, hν, hg⟩ := exists_mem_doubleCoset p g
    refine ⟨ν, ⟨(sl2Base_isDominantCocharacter_iff ν).mpr hν, hg⟩, fun μ hμ => ?_⟩
    exact eq_of_mem_doubleCoset p ((sl2Base_isDominantCocharacter_iff μ).mp hμ.1) hν hμ.2 hg
  weylRepresentative i := ⟨weylSL2 p, weylSL2_mem p, fun ν => by
    have hc : sl2.coreflection i ν = -ν := by
      simpa using LinearMap.congr_fun (sl2_coreflection i) ν
    rw [hc]
    ext a b
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, uniformizerPow_apply,
      coe_weylSL2, adjugate_fin_two, mul_fin_two]
    fin_cases a <;> fin_cases b <;> simp [_root_.zpow_neg]⟩

end Cartan

section UnipotentTorus

variable (p : ℕ) [Fact p.Prime]

/-- `diag(t, t⁻¹) [[a, b], [c, d]] diag(t, t⁻¹)⁻¹ = [[a, t² b], [t⁻² c, d]]`. -/
theorem diagHom_conj (t : ℚ_[p]ˣ) (g : SL(2, ℚ_[p])) :
    ((diagHom p t * g * (diagHom p t)⁻¹ : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) =
      !![g 0 0, (t : ℚ_[p]) * t * g 0 1; (t : ℚ_[p])⁻¹ * (t : ℚ_[p])⁻¹ * g 1 0, g 1 1] := by
  have ht : (t : ℚ_[p]) ≠ 0 := t.ne_zero
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    diagHom_apply, adjugate_fin_two, Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℚ_[p])]
  ext i j
  simp only [mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

theorem diagHom_mem_normalizer (t : ℚ_[p]ˣ) :
    diagHom p t ∈ Subgroup.normalizer (unipotentUpper p : Set SL(2, ℚ_[p])) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  have e := diagHom_conj p t h
  have h00 := congrFun (congrFun e 0) 0
  have h10 := congrFun (congrFun e 1) 0
  have h11 := congrFun (congrFun e 1) 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one] at h00 h10 h11
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [h00, h10, h11]
  simp [t.ne_zero]

/-- `a ∈ A(ℚ_p) = Hom(X^*(A), ℚ_p^×)`, `t = a(ϖ)` for the generator `ϖ` of `X^*(A) = Dual ℤ ℤ`,
acting on `U` by conjugation by `diag(t, t⁻¹)`. -/
def torusActSL2 : (Multiplicative (Module.Dual ℤ ℤ) →* ℚ_[p]ˣ) →* MulAut (unipotentUpper p) :=
  (unipotentUpper p).normalizerMonoidHom.comp
    (((diagHom p).codRestrict _ (diagHom_mem_normalizer p)).comp
      (MonoidHom.eval (.ofAdd LinearMap.id)))

/-- `(a u a⁻¹)_α = t² u_α = a(α) u_α` (`α = 2ϖ`, so `a(α) = t²`). -/
theorem torusActSL2_apply_coe (a : Multiplicative (Module.Dual ℤ ℤ) →* ℚ_[p]ˣ)
    (u : unipotentUpper p) :
    ((torusActSL2 p a u : unipotentUpper p) : SL(2, ℚ_[p])) 0 1 =
      (a (.ofAdd (sl2.root true)) : ℚ_[p]) * (u : SL(2, ℚ_[p])) 0 1 := by
  have hα : (Multiplicative.ofAdd (sl2.root true)) =
      (Multiplicative.ofAdd (LinearMap.id : Module.Dual ℤ ℤ)) ^ (2 : ℤ) := by
    rw [sl2_root, if_pos rfl, ofAdd_zsmul]
  rw [hα, map_zpow, Units.val_zpow_eq_zpow_val, zpow_two]
  change ((diagHom p (a (.ofAdd LinearMap.id)) * (u : SL(2, ℚ_[p])) *
    (diagHom p (a (.ofAdd LinearMap.id)))⁻¹ : SL(2, ℚ_[p])) : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 = _
  rw [diagHom_conj]
  simp

/-- The root coordinate on the unipotent radical of the Borel `B ⊂ SL₂` over `ℚ_p` (`Ψ = {α}`,
`R_U = {α}`, `x_α : G_a ≅ U_α` by `x ↦ [[1, x], [0, 1]]`): `[[1, x], [0, 1]] ↦ (x)`, `e_U ↦ 0`;
`a ∈ A(ℚ_p)` acts by conjugation by `diag(t, t⁻¹)`, `t = a(ϖ)`, so `a(α) = t²`.
See more: clay-harmonic-analysis-trace-formula, §19.4 (19.4.1)-(19.4.2) (`G = SL₂`, `P = B`). -/
def sl2UpperRootCoordinates :
    sl2.UnipotentRootCoordinates {true} ℚ_[p] (unipotentUpper p) where
  coord :=
    { toFun := fun u _ => (u : SL(2, ℚ_[p])) 0 1
      invFun := fun f => ⟨upper p (f ⟨true, true_mem_unipotentRadicalRootSet⟩),
        show _ ∧ _ ∧ _ by simp [upper]⟩
      left_inv := fun u => by
        obtain ⟨⟨g, hg⟩, h0, h1, h2⟩ := u
        change g 0 0 = 1 at h0
        change g 1 0 = 0 at h1
        change g 1 1 = 1 at h2
        apply Subtype.ext
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp_all [upper]
      right_inv := fun f => by
        funext α
        rw [eq_true_of_mem_unipotentRadicalRootSet α]
        simp [upper] }
  coord_one := by
    funext α
    simp
  finite_rootSet := inferInstance
  rootHom _ := upperHom p
  coord_rootHom_self _ t := by simp [upperHom, upper]
  coord_rootHom_ne α β _ h := (h ((eq_true_of_mem_unipotentRadicalRootSet β).trans
    (eq_true_of_mem_unipotentRadicalRootSet α).symm)).elim
  torusAct := torusActSL2 p
  coord_torusAct a u α := by
    rw [eq_true_of_mem_unipotentRadicalRootSet α]
    exact torusActSL2_apply_coe p a u
  exists_list_prod := ⟨[⟨true, true_mem_unipotentRadicalRootSet⟩], List.nodup_singleton _,
    fun α => by
      rw [eq_true_of_mem_unipotentRadicalRootSet α]
      exact List.mem_singleton_self _,
    fun f => by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl⟩

end UnipotentTorus

section Models

/-- The Cartan decomposition of `SL₂(ℚ₃)`: `K = SL₂(ℤ₃)`, `π^ν = diag(3^ν, 3^{-ν})`,
`SL₂(ℚ₃) = ⊔_{ν ≥ 0} K π^ν K`.
See more: clay-harmonic-analysis-trace-formula, §18.11, unnumbered (`G = SL₂`, `F = ℚ₃`). -/
def sl2CartanQ3 : RootPairing.CartanDecomposition sl2Base SL(2, ℚ_[3]) :=
  sl2CartanDecomposition 3

/-- The root coordinate `[[1, x], [0, 1]] ↦ x` on the unipotent radical of the upper Borel of
`SL₂` over `ℚ₃` (`Ψ = {α}`, `R_U = {α}`), with the root subgroup `x_α(t) = [[1, t], [0, 1]]` and
`a ∈ A(ℚ₃)` acting by conjugation by `diag(t, t⁻¹)`, `a(α) = t²`.
See more: clay-harmonic-analysis-trace-formula, §19.4 (19.4.1)-(19.4.2) (`G = SL₂`, `P = B`). -/
def sl2UpperCoordsQ3 :
    sl2.UnipotentRootCoordinates {true} ℚ_[3] (unipotentUpper 3) :=
  sl2UpperRootCoordinates 3

end Models

end SL2

end SmoothNormSanity
