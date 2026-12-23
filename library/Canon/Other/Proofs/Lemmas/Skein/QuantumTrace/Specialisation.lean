import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.CoefficientMap
import Canon.Other.Proofs.Lemmas.Skein.Coefficients.GenericParameter
import Mathlib.Topology.Algebra.Group.Defs

/-!
# Specialisation of a generic trace

An algebra map from a skein algebra with parameter `T ^ (-2)` over `ℂ[T, T⁻¹]` to balanced elements
of a quantum torus gives one at every non-zero complex number, and the image of each link is a
combination of balanced monomials with coefficients continuous in that number.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.QuantumTrace

open LaurentPolynomial BasedQuantumTorus SkeinAlgebra

/-- The evaluation of complex Laurent polynomials at `q`. -/
abbrev evalAt (q : ℂˣ) : ℂ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) q

/-- Evaluation carries powers of `T` to powers of `q`. -/
lemma map_evalAt_zpow (q : ℂˣ) (n : ℤ) :
    Units.map (evalAt q : ℂ[T;T⁻¹] →* ℂ) (genericParameter ^ n) = q ^ n := by
  rw [map_zpow, map_eval₂_genericParameter]

/-- The value of a Laurent polynomial is continuous on the non-zero numbers. -/
lemma continuous_evalAt (p : ℂ[T;T⁻¹]) : Continuous fun q : ℂˣ => evalAt q p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | C_mul_T n c =>
    simp only [map_mul, evalAt, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      RingHom.id_apply]
    exact continuous_const.mul (Units.continuous_val.comp (continuous_zpow n))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {Edge Face : Type*} [Fintype Edge]
  {G : TriangleGluing Edge Face}
  (Φ : (SkeinAlgebra o ℂ[T;T⁻¹] (genericParameter ^ (-2 : ℤ)))ᵐᵒᵖ →ₐ[ℂ[T;T⁻¹]]
    G.balancedAlgebra (genericParameter : ℂ[T;T⁻¹]ˣ))

/-- A generic trace has a specialisation at every non-zero number. -/
theorem exists_specialisation (q : ℂˣ) :
    ∃ f : (SkeinAlgebra o ℂ (q ^ (-2 : ℤ)))ᵐᵒᵖ →ₐ[ℂ] G.balancedAlgebra q,
      ∀ L, (f (.op (SkeinAlgebra.mk o ℂ _ L)) : G.ChekhovFockAlgebra q) =
        coeffMap (evalAt q) (map_eval₂_genericParameter _ q)
          (Φ (.op (SkeinAlgebra.mk o _ _ L)) : G.ChekhovFockAlgebra genericParameter) := by
  let c := G.balancedCoeffMap (evalAt q) (map_eval₂_genericParameter _ q)
  let val : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) → G.balancedAlgebra q :=
    fun L => c (Φ (.op (SkeinAlgebra.mk o _ _ L)))
  have hc : ∀ (r : ℂ[T;T⁻¹]) x, c (r • x) = evalAt q r • c x := fun r x =>
    Subtype.ext (coeffMap_smul _ _ r _)
  have hA : ((q ^ (-2 : ℤ) : ℂˣ) : ℂ) =
      evalAt q ((genericParameter ^ (-2 : ℤ) : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
    rw [← map_evalAt_zpow]; rfl
  have hA' : (((q ^ (-2 : ℤ))⁻¹ : ℂˣ) : ℂ) =
      evalAt q (((genericParameter ^ (-2 : ℤ))⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) := by
    rw [← map_evalAt_zpow, ← map_inv]; rfl
  let g : SkeinAlgebra o ℂ[T;T⁻¹] (genericParameter ^ (-2 : ℤ)) → G.balancedAlgebra q :=
    fun x => c (Φ (.op x))
  have hgadd : ∀ x y, g (x + y) = g x + g y := fun x y => by
    show c (Φ (MulOpposite.op x + MulOpposite.op y)) = _
    rw [map_add, map_add]
  have hgsmul : ∀ (r : ℂ[T;T⁻¹]) x, g (r • x) = evalAt q r • g x := fun r x => by
    show c (Φ (r • MulOpposite.op x)) = _
    rw [map_smul, hc]
  let f : SkeinAlgebra o ℂ (q ^ (-2 : ℤ)) →ₗ[ℂ] G.balancedAlgebra q :=
    SkeinModule.lift val
      (fun L L' hL => by simp only [val, mk_eq_of_isIsotopic o _ _ (.rel _ _ hL)])
      (fun L LA LB hL => by
        have e := SkeinModule.mk_kauffmanTriple (R := ℂ[T;T⁻¹])
          (A := genericParameter ^ (-2 : ℤ)) hL
        change (SkeinAlgebra.mk o _ _ L : SkeinAlgebra o _ _) = _ • SkeinAlgebra.mk o _ _ LA +
          _ • SkeinAlgebra.mk o _ _ LB at e
        refine ((congrArg g e).trans ((hgadd _ _).trans
          (congrArg₂ (· + ·) (hgsmul _ _) (hgsmul _ _)))).trans ?_
        rw [← hA, ← hA'])
      (fun L L' hL => by
        have e := SkeinModule.mk_trivialCircleExtension (R := ℂ[T;T⁻¹])
          (A := genericParameter ^ (-2 : ℤ)) hL
        change (SkeinAlgebra.mk o _ _ L' : SkeinAlgebra o _ _) =
          _ • SkeinAlgebra.mk o _ _ L at e
        refine ((congrArg g e).trans (hgsmul _ _)).trans ?_
        rw [map_neg, map_add, map_pow, map_pow, ← hA, ← hA'])
  have hf : ∀ L, f (SkeinAlgebra.mk o ℂ _ L) = val L := SkeinModule.lift_mk _ _ _ _
  have hone : f 1 = 1 := (hf _).trans (by
    show c (Φ (MulOpposite.op (1 : SkeinAlgebra o _ _))) = 1
    rw [MulOpposite.op_one, map_one, map_one])
  have hmul : ∀ x y, f (x * y) = f y * f x := fun x y => by
    induction x using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [add_mul, map_add, ha, hb, map_add, mul_add]
    | hmk r L =>
    induction y using SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, add_mul]
    | hmk s K =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, hf]
      rw [show (SkeinAlgebra.mk o ℂ _ L * SkeinAlgebra.mk o ℂ _ K : SkeinAlgebra o ℂ _) =
          SkeinAlgebra.mk o ℂ _ (L.stack K) from mulHom_mk o ℂ _ L K, hf,
        show val (L.stack K) = val K * val L from by
          simp only [val, ← map_mul, ← MulOpposite.op_mul]
          rw [show (SkeinAlgebra.mk o _ _ L * SkeinAlgebra.mk o _ _ K :
            SkeinAlgebra o ℂ[T;T⁻¹] (genericParameter ^ (-2 : ℤ))) = _ from mulHom_mk o _ _ L K],
        smul_comm]
  refine ⟨AlgHom.ofLinearMap (f.comp (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap) hone
    fun x y => hmul y.unop x.unop, fun L => ?_⟩
  exact congrArg Subtype.val (hf L)

/-- Each coefficient of a balanced element sits at a balanced exponent. -/
lemma isBalanced_of_mem_support {R : Type*} [CommRing R] {q : Rˣ} {x : G.ChekhovFockAlgebra q}
    (hx : x ∈ G.balancedAlgebra q) {a : Edge → ℤ}
    (ha : a ∈ ((basis q G.skewAdjacency).repr x).support) : G.IsBalanced a := by
  classical
  by_contra hb
  refine Finsupp.mem_support_iff.1 ha ?_
  clear ha
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨b, hb', rfl⟩ := hy
    rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_apply,
      if_neg fun e : b = a => hb (e ▸ hb')]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul r y _ hy => simp [hy]

/-- The specialised values have finitely many coefficients, all continuous. -/
theorem exists_continuous_coefficients (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    ∃ (s : Finset (Edge → ℤ)) (c : (Edge → ℤ) → ℂˣ → ℂ),
      (∀ a ∈ s, G.IsBalanced a ∧ Continuous (c a)) ∧ ∀ q : ℂˣ,
        coeffMap (evalAt q) (map_eval₂_genericParameter _ q)
            (Φ (.op (SkeinAlgebra.mk o _ _ L)) : G.ChekhovFockAlgebra genericParameter) =
          ∑ a ∈ s, c a q • monomial q G.skewAdjacency a := by
  let x : G.ChekhovFockAlgebra genericParameter := Φ (.op (SkeinAlgebra.mk o _ _ L))
  let b := basis (genericParameter : ℂ[T;T⁻¹]ˣ) G.skewAdjacency
  refine ⟨(b.repr x).support, fun a q => evalAt q (b.repr x a), fun a ha =>
    ⟨isBalanced_of_mem_support (Φ (.op (SkeinAlgebra.mk o _ _ L))).2 ha, continuous_evalAt _⟩,
    fun q => ?_⟩
  show coeffMap (evalAt q) (map_eval₂_genericParameter _ q) x = _
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [coeffMap_smul, basis_apply, coeffMap_monomial]

end Canon.QuantumTrace

end
