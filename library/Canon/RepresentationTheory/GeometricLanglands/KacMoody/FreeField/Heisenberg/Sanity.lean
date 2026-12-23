import Canon.RepresentationTheory.GeometricLanglands.KacMoody.FreeField.Heisenberg
import Canon.Lemmas.ComplementaryLemmas.CommutativeModes
import Canon.Lemmas.ComplementaryLemmas.JetLocalAlgebra
import Canon.Lemmas.ComplementaryLemmas.LocalAlgebraExists
import Mathlib.Topology.Algebra.Algebra.Equiv

/-!
# Local algebras of commutative vertex algebras

* The vertex algebra of a commutative algebra `A` with a derivation `T` has `A` itself as a local
  algebra: the series `e^{wT} a` on the disc. So has every quotient of `A`.
* If `T` is locally nilpotent, `A` is the local algebra `A((x))`, for example for `ℚ[X]` with `d/dX`.
  A proper quotient of `A` never is.
* The functions of a power series have the functions of a Laurent series as their local algebra.
* The expansion at infinity of the polynomials in `1/(w - 1)` gives no local algebra at the origin.
-/

noncomputable section

universe u v

namespace ComplementaryLemmas.LocalAlgebra

open CommutativeModes Filter

/-- In a discrete algebra almost all nonnegative modes of an element vanish. -/
theorem eventually_mode_eq_zero {R V U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {A : VertexAlgebra R V} [Ring U] [Algebra R U] [UniformSpace U] [IsUniformAddGroup U]
    [IsTopologicalRing U] [IsLinearTopology U U] [CompleteSpace U] [T2Space U] [DiscreteTopology U]
    (L : A.LocalAlgebra U) (a : V) : ∀ᶠ n in atTop, L.mode a n = 0 := by
  simpa [nhds_discrete] using L.tendsto_mode a

/-- The local algebra `V((x))` exists for every vertex algebra. -/
theorem exists_localAlgebra {R V : Type u} [CommRing R] [AddCommGroup V] [Module R V]
    (A : VertexAlgebra R V) : ∃ (U : Type u) (_ : Ring U) (_ : Algebra R U) (_ : UniformSpace U)
    (_ : IsUniformAddGroup U) (_ : IsTopologicalRing U) (_ : IsLinearTopology U U)
    (_ : CompleteSpace U) (_ : T2Space U) (L : A.LocalAlgebra U), L.IsInitial :=
  exists_isInitial A

/-- The local algebra `V((x))` is unique up to an isomorphism that keeps the modes. -/
theorem exists_equiv {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {A : VertexAlgebra R V}
    {U U' : Type u} [Ring U] [Algebra R U] [UniformSpace U] [IsUniformAddGroup U]
    [IsTopologicalRing U] [IsLinearTopology U U] [CompleteSpace U] [T2Space U] [Ring U']
    [Algebra R U'] [UniformSpace U'] [IsUniformAddGroup U'] [IsTopologicalRing U']
    [IsLinearTopology U' U'] [CompleteSpace U'] [T2Space U'] {L : A.LocalAlgebra U}
    {L' : A.LocalAlgebra U'} (h : L.IsInitial) (h' : L'.IsInitial) :
    ∃ e : U ≃A[R] U', ∀ (a : V) (n : ℤ), e (L.mode a n) = L'.mode a n := by
  obtain ⟨f, hf, -⟩ := h U' L'
  obtain ⟨g, hg, -⟩ := h' U L
  have hgf : g.comp f = .id R U := (h U L).unique
    (fun a n => (congrArg g (hf a n)).trans (hg a n)) fun _ _ => rfl
  have hfg : f.comp g = .id R U' := (h' U' L').unique
    (fun a n => (congrArg f (hg a n)).trans (hf a n)) fun _ _ => rfl
  exact ⟨{ f with
    invFun := g
    left_inv := DFunLike.congr_fun hgf
    right_inv := DFunLike.congr_fun hfg
    continuous_toFun := f.cont
    continuous_invFun := g.cont }, hf⟩

section Disc

variable {k : Type u} {A : Type v} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A]
  (T : Derivation k A A)

/-- The functions on the disc as a local algebra of the vertex algebra of `A` and `T`: the modes of
`a` are the coefficients of `e^{wT} a`. -/
def disc : T.vertexAlgebra.LocalAlgebra (DiscreteRing A) where
  mode := discMode T
  tendsto_mode a := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with n hn
    exact (discMode_of_nonneg T a hn).symm
  mode_vacuum := discMode_vacuum T
  mode_translation := discMode_translation T
  lie_mode := lie_mode T _
  mode_normalOrder a b n := mode_normalOrder T _ a b n (hasSum_discMode T a b n)
  dense x := by
    refine subset_closure (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨x, -1, ?_⟩))
    exact discMode_neg_one T x

/-- The images of the modes on the disc under a surjective algebra map `φ : A → B` form a local algebra
as well. -/
def quotient {B : Type v} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (hφ : Function.Surjective φ) :
    T.vertexAlgebra.LocalAlgebra (DiscreteRing B) where
  mode := ((DiscreteRing.map φ).toLinearMap.compLeft ℤ).comp (discMode T)
  tendsto_mode a := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with n hn
    exact ((congrArg φ (discMode_of_nonneg T a hn)).trans (map_zero φ)).symm
  mode_vacuum n := by
    refine (congrArg φ (discMode_vacuum T n)).trans ?_
    split_ifs
    · exact map_one φ
    · exact map_zero φ
  mode_translation a n := (congrArg φ (discMode_translation T a n)).trans (map_zsmul φ _ _)
  lie_mode := lie_mode T _
  mode_normalOrder a b n := by
    refine mode_normalOrder T _ a b n ?_
    refine ((hasSum_discMode T a b n).map (DiscreteRing.map φ)
      continuous_of_discreteTopology).congr_fun fun i => ?_
    exact (map_mul φ _ _).symm
  dense x := by
    obtain ⟨a, rfl⟩ := hφ x
    refine subset_closure (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨a, -1, ?_⟩))
    exact congrArg φ (discMode_neg_one T a)

/-- A proper quotient of `A` is not the local algebra `A((x))`. -/
theorem injective_of_isInitial_quotient {B : Type v} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (hφ : Function.Surjective φ) (h : (quotient T φ hφ).IsInitial) : Function.Injective φ := by
  obtain ⟨g, hg, -⟩ := h (DiscreteRing A) (disc T)
  have hg (a : A) : g (φ a) = a := by
    refine (congrArg (fun x => g (φ x)) (discMode_neg_one T a).symm).trans ((hg a (-1)).trans ?_)
    exact discMode_neg_one T a
  exact Function.LeftInverse.injective hg

/-- The local algebra of a nonzero commutative vertex algebra is not zero. -/
theorem nontrivial_of_isInitial [Nontrivial A] {U : Type v} [Ring U] [Algebra k U] [UniformSpace U]
    [IsUniformAddGroup U] [IsTopologicalRing U] [IsLinearTopology U U] [CompleteSpace U] [T2Space U]
    {L : T.vertexAlgebra.LocalAlgebra U} (h : L.IsInitial) : Nontrivial U := by
  obtain ⟨f, -⟩ := h (DiscreteRing A) (disc T)
  have : Nontrivial (DiscreteRing A) := ‹Nontrivial A›
  exact f.toRingHom.domain_nontrivial

variable {T} {U : Type*} [Ring U] [Algebra k U] [UniformSpace U] [IsUniformAddGroup U]
  [IsTopologicalRing U] [IsLinearTopology U U] [CompleteSpace U] [T2Space U]
  (L : T.vertexAlgebra.LocalAlgebra U)

include L

/-- If a power of `T` kills `a`, the nonnegative modes of `a` vanish in every local algebra. -/
theorem mode_eq_zero_of_iterate {m : ℕ} {a : A} (h : (T^[m]) a = 0) (n : ℕ) : L.mode a n = 0 := by
  induction m generalizing a n with
  | zero =>
    have h : a = 0 := h
    rw [h, map_zero, Pi.zero_apply]
  | succ m ih =>
    have h2 := (L.mode_translation a (n + 1)).symm.trans (ih (a := T a) h (n + 1))
    rw [add_sub_cancel_right] at h2
    exact eq_zero_of_zsmul_eq_zero k (by omega) h2

/-- The modes of `Tʲ a` and of `a`. -/
theorem mode_iterate (a : A) (j : ℕ) :
    L.mode ((T^[j]) a) (-1) = (j.factorial : ℤ) • L.mode a (-j - 1) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have h2 : L.mode (T a) (-j - 1) = -(-j - 1 : ℤ) • L.mode a (-j - 1 - 1) :=
      L.mode_translation a (-j - 1)
    rw [Function.iterate_succ_apply, ih, h2, smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]
    congr 2 <;> push_cast <;> ring_nf

/-- If `T` is locally nilpotent, the modes `a_{(-1)}` in a local algebra are multiplicative. -/
theorem mode_neg_one_mul (hT : ∀ a, ∃ m, (T^[m]) a = 0) (a b : A) :
    L.mode (a * b) (-1) = L.mode a (-1) * L.mode b (-1) := by
  have h0 (a : A) (n : ℕ) : L.mode a n = 0 := mode_eq_zero_of_iterate L (hT a).choose_spec n
  have h := L.mode_normalOrder a b (-1)
  rw [ncoeff_neg_one] at h
  refine (h.unique (hasSum_single 0 fun j hj => ?_)).trans ?_
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [h0 a, mul_zero, add_zero, show (-1 : ℤ) + (i.succ : ℕ) = i by push_cast; ring, h0 b, mul_zero]
  · rw [h0 a, mul_zero, add_zero, Nat.cast_zero, sub_zero, add_zero]

end Disc

/-- If `T` is locally nilpotent, `A` is the local algebra `A((x))` of its vertex algebra. -/
theorem isInitial_disc {k : Type u} {A : Type v} [CommRing k] [Algebra ℚ k] [CommRing A]
    [Algebra k A] (T : Derivation k A A) (hT : ∀ a, ∃ m, (T^[m]) a = 0) : (disc T).IsInitial := by
  intro U _ _ _ _ _ _ _ _ L
  let f : DiscreteRing A →A[k] U :=
    { AlgHom.ofLinearMap ((LinearMap.proj (-1 : ℤ)).comp L.mode : A →ₗ[k] U)
        ((L.mode_vacuum (-1)).trans (if_pos rfl)) (mode_neg_one_mul L hT) with
      cont := continuous_of_discreteTopology }
  have hf (a : A) : f a = L.mode a (-1) := rfl
  refine ⟨f, fun a n => ?_, fun g hg => ContinuousAlgHom.ext fun a => ?_⟩
  · rcases le_or_gt 0 n with hn | hn
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      refine (congrArg f (discMode_of_nonneg T a hn)).trans ((map_zero f).trans ?_)
      exact (mode_eq_zero_of_iterate L (hT a).choose_spec n).symm
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = -(j : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      refine (congrArg f (discMode_neg T a j)).trans ((map_smul f _ _).trans ?_)
      rw [hf, mode_iterate, ← Int.cast_natCast (R := ℚ)]
      exact inv_smul_zsmul k (by exact_mod_cast j.factorial_ne_zero) _
  · exact (congrArg g (discMode_neg_one T a).symm).trans (hg a (-1))

/-- The polynomials with the derivation `d/dX` are the local algebra of their vertex algebra. -/
theorem isInitial_polynomial :
    (disc (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))).IsInitial :=
  isInitial_disc _ fun p => ⟨p.natDegree + 1, Polynomial.iterate_derivative_eq_zero (by omega)⟩

/-- The expansions `p(w)` of the polynomials at the origin form a local algebra on `ℚ`, but not the
local algebra of the vertex algebra of the polynomials. -/
theorem not_isInitial_point :
    ¬ (quotient (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ))
      (Polynomial.aeval (0 : ℚ)) fun c => ⟨.C c, Polynomial.aeval_C ..⟩).IsInitial := fun h => by
  have h1 := injective_of_isInitial_quotient _ _ _ h (a₁ := .X) (a₂ := 0) (by simp)
  exact Polynomial.X_ne_zero h1

/-- The functions of a Laurent series `Σ uₖ wᵏ` are the local algebra of the functions of a power
series (Beilinson–Drinfeld, 3.7.6).  Catches local algebras at the origin whose modes do not tend to
zero: the functions of a Laurent series do not map to them. -/
theorem exists_jet_isInitial :
    ∃ L : JetModes.jetDerivation.vertexAlgebra.LocalAlgebra JetModes.PuncturedJets,
      L.mode = JetModes.mode ∧ L.IsInitial :=
  ⟨JetLocalAlgebra.jetLocalAlgebra, rfl, JetLocalAlgebra.isInitial_jetLocalAlgebra⟩

/-- The expansion of the polynomials in `u = 1/(w - 1)` at infinity is no local algebra at the origin:
all nonnegative modes of `u` are `1`. -/
theorem mode_ne_infinityMode (L : inverseDerivation.vertexAlgebra.LocalAlgebra (DiscreteRing ℚ)) :
    L.mode ≠ infinityMode := fun h => by
  obtain ⟨n, hn, h0⟩ := ((eventually_mode_eq_zero L .X).and (eventually_ge_atTop 0)).exists
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [h, infinityMode_X] at hn
  exact one_ne_zero (α := ℚ) hn

end ComplementaryLemmas.LocalAlgebra

end
