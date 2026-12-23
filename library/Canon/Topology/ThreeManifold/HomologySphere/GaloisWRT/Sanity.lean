import Canon.Topology.ThreeManifold.HomologySphere.GaloisWRT
import Mathlib.LinearAlgebra.Matrix.Cartan

open scoped Manifold ContDiff

open PowerSeries

noncomputable section

namespace GaloisWRTSanity

/-- The empty link, admissible, presenting `S³`. -/
def emptyAdm : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible} :=
  ⟨FramedLink.empty _,
    ⟨0, ⟨fun k => Empty.elim k, fun j => Empty.elim j⟩, fun j => Empty.elim j,
      fun k => Empty.elim k⟩⟩

/-- The root of unity `-1 ∈ Z`. -/
def minusOne : CommGroup.torsion ℂˣ := ⟨-1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩⟩

theorem orderOf_minusOne : orderOf ((minusOne : CommGroup.torsion ℂˣ) : ℂˣ) = 2 :=
  orderOf_eq_prime (by simp [minusOne]) fun h => by
    have := congrArg Units.val h
    norm_num [minusOne] at this

/-- A root of unity of order `n`, `exp(2πi/n)`. -/
def rootOfOrder (n : ℕ) (hn : n ≠ 0) : CommGroup.torsion ℂˣ :=
  ⟨((Complex.isPrimitiveRoot_exp n hn).isUnit hn).unit,
    isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero hn, Units.ext (by
      simpa using (Complex.isPrimitiveRoot_exp n hn).pow_eq_one)⟩⟩

theorem orderOf_rootOfOrder (n : ℕ) (hn : n ≠ 0) :
    orderOf ((rootOfOrder n hn : CommGroup.torsion ℂˣ) : ℂˣ) = n :=
  ((IsPrimitiveRoot.coe_units_iff).1 (by
    simpa [rootOfOrder] using Complex.isPrimitiveRoot_exp n hn)).eq_orderOf.symm

/-- Characterisation: on `Z_g` the continuation is the `g` WRT invariant itself. -/
theorem extendedWRT_eq_of_eq_some
    {τ : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible} → CommGroup.torsion ℂˣ → Option ℂ}
    (J : UnifiedLieWRTInvariant τ) (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (ξ : CommGroup.torsion ℂˣ) (z : ℂ) (h : τ L ξ = some z) : J.extendedWRT L ξ = z :=
  J.eval_eq L ξ z h

/-- A unified invariant `J_M = q` for an invariant defined nowhere (`Z_g = ∅`). -/
def qInvariant : UnifiedLieWRTInvariant (fun _ _ => none) where
  toFun _ := Polynomial.toCyclotomicCompletion ℤ Polynomial.X
  eval_eq _ _ _ h := by simp at h

/-- Off `Z_g` the continuation is `ev_ξ(J_M)`: with `Z_g = ∅` and `J_M = q` it is `ξ ↦ ξ`. -/
theorem extendedWRT_qInvariant (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (ξ : CommGroup.torsion ℂˣ) : qInvariant.extendedWRT L ξ = ((ξ : ℂˣ) : ℂ) := by
  show ((Polynomial.aeval (⟨((ξ : ℂˣ) : ℂ), Algebra.self_mem_adjoin_singleton ℤ _⟩ :
    Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)}) Polynomial.X : Algebra.adjoin ℤ {((ξ : ℂˣ) : ℂ)}) : ℂ) = _
  rw [Polynomial.aeval_X]

/-- For `g = sl₂` (`det = 2`) the root of unity `-1` (order 2) fails Ohtsuki's condition. -/
theorem minusOne_not_mem_coprimeDet_sl2 :
    minusOne ∉ CartanMatrix.coprimeDetRootsOfUnity (CartanMatrix.A 1) := by
  show ¬ (orderOf ((minusOne : CommGroup.torsion ℂˣ) : ℂˣ)).Coprime (CartanMatrix.A 1).det.natAbs
  rw [orderOf_minusOne, CartanMatrix.A_one, Matrix.det_fin_one_of]
  simp [Nat.coprime_self]

/-- Roots of unity of prime order `p > |det A|` satisfy Ohtsuki's condition. -/
theorem mem_coprimeDet_of_prime {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}
    (hA : A.det ≠ 0) {p : ℕ} (hp : p.Prime) (hpA : A.det.natAbs < p) {ζ : CommGroup.torsion ℂˣ}
    (hζ : orderOf (ζ : ℂˣ) = p) : ζ ∈ CartanMatrix.coprimeDetRootsOfUnity A := by
  show (orderOf (ζ : ℂˣ)).Coprime _
  rw [hζ]
  exact (Nat.Prime.coprime_iff_not_dvd hp).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 hA) hpA)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
  {A : Matrix ι ι ℤ} {N : ℕ}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
  {A : Matrix ι ι ℤ} {N : ℕ}

end GaloisWRTSanity

namespace GaloisWRTSanity

open CategoryTheory Simplicial

/-- The augmentation (sum of coefficients) of the boundary of a singular 1-chain is
zero. -/
theorem augmentation_singularBoundary_zero (X : TopCat) (c : X.SingularChain 1) :
    Finsupp.linearCombination ℤ (fun _ : (TopCat.toSSet.obj X) _⦋0⦌ => (1 : ℤ))
      (X.singularBoundary 0 c) = 0 := by
  rw [← LinearMap.comp_apply]
  have h : (Finsupp.linearCombination ℤ (fun _ : (TopCat.toSSet.obj X) _⦋0⦌ => (1 : ℤ))).comp
      (X.singularBoundary 0) = 0 := by
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp [TopCat.singularBoundary, Fin.sum_univ_two]
  rw [h, LinearMap.zero_apply]

/-- In a path-connected space any two singular 0-simplices are the two faces of one
singular 1-simplex, a path between the two points read on the standard 1-simplex. -/
theorem exists_singularOneSimplex (X : TopCat) [PathConnectedSpace X]
    (x y : (TopCat.toSSet.obj X) _⦋0⦌) :
    ∃ τ : (TopCat.toSSet.obj X) _⦋1⦌,
      (TopCat.toSSet.obj X).δ 0 τ = y ∧ (TopCat.toSSet.obj X).δ 1 τ = x := by
  let e0 := X.toSSetObjEquiv (Opposite.op ⦋0⦌)
  let p : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
  let γ := PathConnectedSpace.somePath (e0 x p) (e0 y p)
  let f : C(stdSimplex ℝ (Fin 2), X) :=
    (γ : C(unitInterval, X)).comp (stdSimplexHomeomorphUnitInterval : C(_, unitInterval))
  refine ⟨(X.toSSetObjEquiv _).symm f, ?_, ?_⟩
  · apply e0.injective
    ext q
    rw [Subsingleton.elim q p]
    show f (stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) p) = _
    rw [stdSimplex.map_vertex]
    show γ (stdSimplexHomeomorphUnitInterval ⟨_, single_mem_stdSimplex _ 1⟩) = _
    rw [stdSimplexHomeomorphUnitInterval_one, Path.target]
  · apply e0.injective
    ext q
    rw [Subsingleton.elim q p]
    show f (stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) p) = _
    rw [stdSimplex.map_vertex]
    show γ (stdSimplexHomeomorphUnitInterval ⟨_, single_mem_stdSimplex _ 0⟩) = _
    rw [stdSimplexHomeomorphUnitInterval_zero, Path.source]

/-- In a path-connected space the boundaries of singular 1-chains are exactly the
0-chains of augmentation zero. -/
theorem range_singularBoundary_zero_of_pathConnected (X : TopCat) [PathConnectedSpace X] :
    LinearMap.range (X.singularBoundary 0) =
      LinearMap.ker (Finsupp.linearCombination ℤ
        fun _ : (TopCat.toSSet.obj X) _⦋0⦌ => (1 : ℤ)) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact augmentation_singularBoundary_zero X c
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    rcases isEmpty_or_nonempty ((TopCat.toSSet.obj X) _⦋0⦌) with h | ⟨⟨x₀⟩⟩
    · rw [Subsingleton.elim c 0]
      exact Submodule.zero_mem _
    choose τ hτ0 hτ1 using fun σ => exists_singularOneSimplex X x₀ σ
    have key : ∀ d : X.SingularChain 0, X.singularBoundary 0 (Finsupp.mapDomain τ d) =
        d - Finsupp.single x₀ (Finsupp.linearCombination ℤ
          (fun _ : (TopCat.toSSet.obj X) _⦋0⦌ => (1 : ℤ)) d) := by
      intro d
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [Finsupp.mapDomain_add, map_add, ha, hb, map_add, Finsupp.single_add]
        abel
      | single σ a =>
        rw [Finsupp.mapDomain_single]
        simp [TopCat.singularBoundary, Fin.sum_univ_two, hτ0, hτ1, sub_eq_add_neg]
    refine ⟨Finsupp.mapDomain τ c, ?_⟩
    rw [key, hc, Finsupp.single_zero, sub_zero]

end GaloisWRTSanity
