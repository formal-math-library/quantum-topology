/-
The universal R-matrix from the coproduct of an element of the quantum Weyl group.
-/
import Canon.Lemmas.QuantumGroup.HalfTwist.Completion
import Canon.Lemmas.QuantumGroup.HalfTwist.ReducedWord

/-!
# The universal R-matrix and the longest element of the Weyl group

The quantum Weyl group has an element `T_(w₀)` that belongs to the longest element `w₀` of the Weyl
group. It gives an element `X` of the completion of the quantum group with
`R = (X⁻¹ ⊗ X⁻¹) Δ(X)`, where `R` is the universal R-matrix.
-/

open scoped TensorProduct

namespace QuantumGroup.Uq

/-- **The universal R-matrix from the longest element of the Weyl group.** Over `ℂ(t)`, with
`q = t ^ (2 D)`, where `D` is the determinant of the Cartan matrix:

* exactly one element `J` of the completion multiplies the vectors of every weight `μ` by
  `q ^ ((μ, μ) / 2 + (μ, ρ))`;
* the product of Lusztig's operators `T_i = T''_{i,1}` along a reduced word of the longest element
  `w₀` of the Weyl group is the same element `T_(w₀)` for every such word;
* the element `X = J T_(w₀)` is invertible and `Δ(X) = (X ⊗ X) R`, that is
  `R = (X⁻¹ ⊗ X⁻¹) Δ(X)`, for the universal R-matrix `R` of `U_q(𝔤)`.

This is Theorem 3.11 of Snyder and Tingley's paper on the half-twist. Its formula for `T_i` has the
powers of `q` of `T''_{i,-1}`, but the properties of `X` in its Lemma 3.10 are those for `T''_{i,1}`
(`HalfTwist.reversesGenerators_operator`, `HalfTwist.operator_mul_operator`), as is the theorem.

Route: on `V_λ ⊗ V_μ` both `Δ(X)` and `(X ⊗ X) R` carry the coproducts of `E_i` and `F_i` to those
of `-F_(τ i)` and `-E_(τ i)`, where `w₀ α_i = -α_(τ i)`, and they agree on the tensors `v ⊗ w` with
`v` of highest weight, which determines them (`HalfTwist.eq_map_comp_universalRMatrix`). The sources
of the paper multiply the R-matrices of the simple roots along a reduced word of `w₀` instead. -/
theorem longestElement_coproduct {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) (t : (RatFunc ℂ)ˣ)
    (ht : (t : RatFunc ℂ) = RatFunc.X)
    (T : I → Completion (RatFunc ℂ) ((t ^ 2) ^ C.index) C)
    (hT : ∀ (i : I) (x : {x : I → ℤ // C.IsDominant x}),
      T i x = lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)
        (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x)) i) :
    ∃ J Tw₀ : Completion (RatFunc ℂ) ((t ^ 2) ^ C.index) C,
      (∀ J' : Completion (RatFunc ℂ) ((t ^ 2) ^ C.index) C, J' = J ↔
        ∀ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ),
          ∀ v ∈ weightSpace ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)
            (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x)) (C.weight μ),
          J' x v = ((t ^ (C.scaledWeightForm μ μ + 2 * C.scaledWeightForm μ C.rho) :
            (RatFunc ℂ)ˣ) : RatFunc ℂ) • v) ∧
      (∀ w, C.IsLongestWord w → (w.map T).prod = Tw₀) ∧
      IsUnit (J * Tw₀) ∧
      ∀ w : {w : List I // C.IsLongestWord w},
        IsCoproduct (J * Tw₀) fun x y => TensorProduct.map ((J * Tw₀) x) ((J * Tw₀) y) ∘ₗ
          FurtherNotions.universalRMatrix C (t ^ 2) _ _ w := by
  have htr : Transcendental ℚ (((t ^ 2) ^ C.index : (RatFunc ℂ)ˣ) : RatFunc ℂ) := by
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hC.det_cartan_pos.le
    have hn0 : 0 < n := by
      have := hC.det_cartan_pos
      omega
    rw [CartanDatum.index, hn, zpow_natCast, ← pow_mul, Units.val_pow_eq_pow_val, ht]
    refine Transcendental.pow ?_ (by positivity)
    rw [transcendental_iff]
    intro p hp
    refine (Polynomial.map_eq_zero_iff (algebraMap ℚ ℂ).injective).mp
      (transcendental_iff.mp RatFunc.transcendental_X _ ?_)
    rw [Polynomial.aeval_def] at hp ⊢
    rw [Polynomial.eval₂_map, ← hp]
    congr 1
    exact RingHom.ext_rat _ _
  obtain ⟨σ, hσ⟩ := exists_ringHom_map_X htr
  have hq := pow_ne_one_of_map_X hσ
  have hsup (x : {x : I → ℤ // C.IsDominant x}) :=
    iSup_weightSpace_eq_top_of_isTypeOne (isTypeOne_simpleModule (k := RatFunc ℂ)
      (q := (t ^ 2) ^ C.index) (C := C) x.1)
  have hfin (x : {x : I → ℤ // C.IsDominant x}) :=
    finiteDimensional_simpleModule (k := RatFunc ℂ) (q := (t ^ 2) ^ C.index) hC hq x.2
  let J : Completion (RatFunc ℂ) ((t ^ 2) ^ C.index) C := fun x => HalfTwist.diagonal C t
    (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x))
  have hJ (x : {x : I → ℤ // C.IsDominant x}) (μ : I → ℤ) {v} (hv) : J x v = _ :=
    HalfTwist.diagonal_apply (v := v) (x := μ) hq (hsup x) hv
  have hprod (w : List I) (x : {x : I → ℤ // C.IsDominant x}) : (w.map T).prod x =
      (w.map (lusztigT ((t ^ 2) ^ C.index) (RootDatum.rootLattice C)
        (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x)))).prod := by
    refine (map_list_prod (Pi.evalMonoidHom
      (fun x : {x : I → ℤ // C.IsDominant x} => Module.End (RatFunc ℂ)
        (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x))) x) _).trans ?_
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => hT i x)
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have hw (w : List I) (hw : C.IsLongestWord w) : (w.map T).prod = (w₀.map T).prod := by
    funext x
    rw [hprod, hprod]
    exact prod_lusztigT_eq_of_isReducedWord hC htr (hsup x) hw.1 hw₀.1
      (CartanDatum.IsLongestWord.wordProd_eq C hw hw₀)
  have hX (w : List I) (h : C.IsLongestWord w) : J * (w₀.map T).prod =
      fun x : {x : I → ℤ // C.IsDominant x} => HalfTwist.operator C t
        (SimpleModule ((t ^ 2) ^ C.index) (RootDatum.rootLattice C) (C.weight x)) w := by
    rw [← hw w h]
    exact funext fun x => congrArg (J x * ·) (hprod w x)
  refine ⟨J, (w₀.map T).prod, fun J' => ⟨?_, fun hJ' => funext fun x => LinearMap.ext fun v => ?_⟩,
    hw, ?_, fun w => ?_⟩
  · rintro rfl x μ v hv
    exact hJ x μ hv
  · refine Submodule.iSup_induction _ (motive := fun v => J' x v = J x v)
      (iSup_weightSpace_weight_eq_top hq (hsup x) ▸ Submodule.mem_top : v ∈ _)
      (fun μ v hv => (hJ' x μ v hv).trans (hJ x μ hv).symm) (by simp) fun u v hu hv => by
        rw [map_add, map_add, hu, hv]
  · rw [hX w₀ hw₀]
    exact Pi.isUnit_iff.2 (HalfTwist.isUnit_and_isCoproduct_operator hC htr ⟨w₀, hw₀⟩).1
  · rw [hX w w.2]
    exact (HalfTwist.isUnit_and_isCoproduct_operator hC htr w).2

end QuantumGroup.Uq
