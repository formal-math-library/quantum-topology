/-
The normalised state sum of the unknot and Kashaev's invariant.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Transport.Positivity
import Canon.Lemmas.SpineCalculus.DoubledSphereOrientation
import Canon.Lemmas.SpineCalculus.Dilogarithm.Orthogonality
import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots
import Canon.Lemmas.SpineCalculus.MoveVec
import Canon.Lemmas.SpineCalculus.QHExamples.SquareLink
import Canon.Lemmas.TopManifold.DoubleOrientation
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.YangBaxter.OneTangle
import Canon.Lemmas.ColoredJones.BraidPresentation
import Canon.Bridge.Proofs.KnotPolynomial.Kashaev

/-!
# The state sum of the unknot

The doubled tetrahedron with a square of edges as link is carried by a piecewise linear
homeomorphism of the 3-sphere to a D-triangulation whose link is a round unknot.  Its normalised
state sum is `N⁻²`, whereas Kashaev's invariant of the unknot is `1`: the invariant of a knot is
`N²` times the normalised state sum, and not the normalised state sum itself.

## Main results

* `SpineCalculus.exists_dTriangulation_unknot_stateSum`: the unknot has a D-triangulation with
  trivial character and state sum `1 / N²`, for each orientation.
* `SpineCalculus.exists_knot_stateSum_ne_kashaev`: no root of unity makes this the invariant of
  Kashaev.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic AlgebraicTopology
open scoped Manifold Classical

namespace SpineCalculus

open DoubledSphere Dilogarithm

/-- The doubled tetrahedron has four vertices. -/
theorem card_vertex_doubled : Nat.card DoubledSphere.tri.Vertex = 4 := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a : Fin 4 => (Quot.mk _ ⟨(false, a), id⟩ : DoubledSphere.tri.Vertex))
    ⟨fun a b h => ?_, ?_⟩).symm).trans (Nat.card_fin 4)
  · exact QuotInvariant.apply_eq_of_mk_eq (f := fun x => x.1.2)
      (fun x y ⟨_, _, _, hy⟩ => (congrArg Prod.snd hy).symm) h
  · rintro ⟨⟨⟨t, a⟩, hta⟩⟩
    refine ⟨a, ?_⟩
    obtain ⟨c, hc⟩ : ∃ c : Fin 4, c ≠ a := exists_ne a
    cases t
    exacts [rfl, Quot.sound ⟨c, rfl, hc.symm, rfl⟩]

/-- For each orientation the two tetrahedra have opposite signs. -/
theorem isPositive_doubled_iff (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) :
    IsPositive (DoubledSphere.dTriangulation x₀) μ true ↔
      ¬ IsPositive (DoubledSphere.dTriangulation x₀) μ false := by
  have hs : ∀ t, (DoubledSphere.dTriangulation x₀).simplex t = cell t := fun t =>
    ContinuousMap.ext fun x =>
      (point_tri t _).trans (congrArg (toSphere t) (stdSimplex.map_id_apply x))
  have key : ∀ (p : S3) (s r : C(stdSimplex ℝ (Fin 4), S3)), p = south →
      relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 s =
        relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 r →
      (relativeHomology.ofSimplex ℤ univ ({p}ᶜ : Set S3) (subset_univ _) 3 s = (μ.toFun p).val ↔
        relativeHomology.ofSimplex ℤ univ ({south}ᶜ : Set S3) (subset_univ _) 3 r =
          (μ.toFun south).val) := by
    rintro p s r rfl h
    rw [h]
  have ht : IsPositive (DoubledSphere.dTriangulation x₀) μ true ↔ AgreesAtSouth μ :=
    key _ _ frameSimplex
      ((congrArg (fun s : C(stdSimplex ℝ (Fin 4), S3) => s stdSimplex.barycenter) (hs true)).trans
        toSphere_true_barycenter)
      ((congrArg _ (hs true)).trans ofSimplex_cell_true)
  have key' : ∀ s, s = cell false →
      (relativeHomology.ofSimplex ℤ univ ({s stdSimplex.barycenter}ᶜ : Set S3) (subset_univ _) 3 s =
        (μ.toFun (s stdSimplex.barycenter)).val ↔ ¬ AgreesAtSouth μ) := by
    rintro s rfl
    exact cell_false_eq_iff μ
  rw [ht, show IsPositive (DoubledSphere.dTriangulation x₀) μ false ↔ _ from key' _ (hs false),
    not_not]

/-- A sum over the states of four faces as four sums. -/
theorem sum_faceStates {N : ℕ} [NeZero N] (f : ZMod N → ZMod N → ZMod N → ZMod N → ℂ) :
    ∑ σ : Fin 4 → ZMod N, f (σ 3) (σ 1) (σ 2) (σ 0) = ∑ α, ∑ β, ∑ γ, ∑ δ, f α β γ δ := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun σ => (((σ 3, σ 1), σ 2), σ 0)) ⟨fun σ τ h => ?_, fun p => ?_⟩
    _ _ fun σ => rfl
  · simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i <;> simp [h]
  · exact ⟨![p.2, p.1.1.2, p.1.2, p.1.1.1], rfl⟩

/-- Two charged tetrahedra of opposite signs with equal roots and the charges `0, 0` contract to
the identity. -/
theorem sum_symDilog_mul_eq_one {N : ℕ} [NeZero N] (hN : Odd N) {D D' : ChargedTetrahedron}
    {q : D.Roots N} {q' : D'.Roots N} {u u' : Fin 3 → rootsOfUnity N ℂ}
    (h : D.index = 1 ↔ ¬ D'.index = 1) (hroot : q'.turn u' = q.turn u)
    (hc : D.edgeCharge 0 = 0 ∧ D.edgeCharge 1 = 0)
    (hc' : D'.edgeCharge 0 = 0 ∧ D'.edgeCharge 1 = 0)
    (α β : ZMod N) :
    ∑ γ, ∑ δ, symDilog N D q α β γ δ u * symDilog N D' q' α β γ δ u' = 1 := by
  have hne := q.turn_ne_zero u
  have hzero := turn_pow_sum q u
  simp only [symDilog_eq, hroot, hc.1, hc.2, hc'.1, hc'.2]
  by_cases hP : D.index = 1
  · simpa using dilogEntry_orthogonal_upper (c₀ := 0) (c₁ := 0) hN hzero (hne 0) (hne 1) (hne 2)
      hP (h.1 hP) α β α β
  · refine (Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun δ _ => mul_comm _ _).trans ?_
    simpa using dilogEntry_orthogonal_upper (c₀ := 0) (c₁ := 0) hN hzero (hne 0) (hne 1) (hne 2)
      (not_not.1 (mt h.2 hP)) hP α β α β

/-- The state sum of the doubled tetrahedron is `1 / N²`. -/
theorem stateSum_doubled (x₀ : S3) (μ : TopManifold.ROrientation ℤ 3 S3) {N : ℕ} [NeZero N]
    (hN : Odd N) : stateSum (dTriangulation x₀) N μ = 1 / (N : ℂ) ^ 2 := by
  have hprod : ∀ [Fintype (dTriangulation x₀).tri.Tet] (g : (dTriangulation x₀).tri.Tet → ℂ),
      ∏ t, g t = g true * g false := by
    intro I g
    obtain rfl : I = (inferInstanceAs (Fintype Bool)) := Subsingleton.elim _ _
    exact Fintype.prod_bool g
  have hstates : ∀ [Fintype ((dTriangulation x₀).tri.Face → ZMod N)] (g : (Fin 4 → ZMod N) → ℂ),
      ∑ σ : (dTriangulation x₀).tri.Face → ZMod N, g σ = ∑ σ : Fin 4 → ZMod N, g σ := by
    intro I g
    obtain rfl : I = (inferInstanceAs (Fintype (Fin 4 → ZMod N))) := Subsingleton.elim _ _
    rfl
  have hface : ∀ t k, (dTriangulation x₀).oppositeFace t k = k := by
    intro t k
    cases t <;> fin_cases k <;> rfl
  unfold stateSum
  simp only [hprod, hface]
  rw [show Nat.card (dTriangulation x₀).tri.Vertex = 4 from card_vertex_doubled]
  set D := (dTriangulation x₀).chargedTetrahedron μ
  set q := (dTriangulation x₀).roots N μ
  set u := (dTriangulation x₀).turn N μ
  have hpos : (D true).index = 1 ↔ ¬ (D false).index = 1 :=
    ((dTriangulation x₀).index_chargedTetrahedron_eq_one_iff μ true).trans
      ((isPositive_doubled_iff x₀ μ).trans
        (not_congr ((dTriangulation x₀).index_chargedTetrahedron_eq_one_iff μ false)).symm)
  have hroot : (q false).turn (u false) = (q true).turn (u true) :=
    ((dTriangulation x₀).turn_roots N μ false).trans <|
      (funext fun i => rfl : numeratorRoot (dTriangulation x₀) N false =
        numeratorRoot (dTriangulation x₀) N true).trans
      ((dTriangulation x₀).turn_roots N μ true).symm
  have hc : ∀ t, (D t).edgeCharge 0 = 0 ∧ (D t).edgeCharge 1 = 0 := fun _ => ⟨rfl, rfl⟩
  refine (congrArg _ ((hstates fun σ =>
    symDilog N (D true) (q true) (σ 3) (σ 1) (σ 2) (σ 0) (u true) *
      symDilog N (D false) (q false) (σ 3) (σ 1) (σ 2) (σ 0) (u false)).trans
    (sum_faceStates fun α β γ δ => symDilog N (D true) (q true) α β γ δ (u true) *
      symDilog N (D false) (q false) α β γ δ (u false)))).trans ?_
  simp only [sum_symDilog_mul_eq_one hN hpos hroot (hc true) (hc false),
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  field_simp

/-- For each orientation the round unknot has a D-triangulation with trivial character whose
normalised state sum is `1 / N²`. -/
theorem exists_dTriangulation_unknot_stateSum (μ : TopManifold.ROrientation ℤ 3 S3) (x₀ : S3)
    (N : ℕ) [NeZero N] (hN : Odd N) :
    ∃ T : DTriangulation S3 Knot.unknot.toSphere.carrier
        (1 : FundamentalGroup S3 x₀ →* PSL2), stateSum T N μ = 1 / (N : ℂ) ^ 2 := by
  let h := squareHomeomorph
  obtain ⟨ν, hν⟩ := TopManifold.ROrientation.exists_map_eq h h.isOpenEmbedding μ
  have hL : h '' link = Knot.unknot.toSphere.carrier :=
    image_link_squareHomeomorph.trans carrier_toSphere_unknot_eq.symm
  let η := Path.Homotopic.Quotient.refl (h.symm x₀)
  have hρ : ∀ ℓ, (1 : FundamentalGroup S3 x₀ →* PSL2) (FundamentalGroup.fromPath ℓ) =
      1 * (1 : FundamentalGroup S3 (h.symm x₀) →* PSL2)
        (FundamentalGroup.fromPath (pullbackLoop h η ℓ)) * 1⁻¹ := fun ℓ => by simp
  exact ⟨imageDTriangulation (DoubledSphere.dTriangulation (h.symm x₀)) h hL η 1 hρ,
    (stateSum_imageDTriangulation _ h hL η 1 hρ hν N).trans (stateSum_doubled _ ν hN)⟩

/-- Kashaev's invariant of the round unknot is `1`. -/
theorem ofLink_unknot_eq_one {N : ℕ} [NeZero N] :
    Kashaev.ofLink Knot.unknot.toSphere N = 1 := by
  rw [Kashaev.ofLink_eq_invariant ColoredJones.isClosure_mk_nil_unknot
    (Knot.Link.IsotopicB.refl _) N, Kashaev.invariant, YangBaxter.oneTangle_one_nil,
    YangBaxter.wordExponent_nil, neg_zero, zpow_zero, one_mul, Matrix.trace_one, Fintype.card_fin]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne N))

/-- **The equality needs the factor `N²`.** For odd `N ≥ 3` and each orientation there are a knot
in the 3-sphere and a D-triangulation with trivial character whose normalised state sum is
Kashaev's invariant times no `N`-th root of unity. -/
theorem exists_knot_stateSum_ne_kashaev (μ : TopManifold.ROrientation ℤ 3 S3) (x₀ : S3) (N : ℕ)
    [NeZero N] (hN : Odd N) (hN3 : 3 ≤ N) :
    ∃ (K : Knot.Link (𝓡 3) S3 1)
      (T : DTriangulation S3 K.carrier (1 : FundamentalGroup S3 x₀ →* PSL2)),
        ¬ ∃ ξ : ℂ, ξ ^ N = 1 ∧ stateSum T N μ = ξ * Kashaev.ofLink K N := by
  obtain ⟨T, hT⟩ := exists_dTriangulation_unknot_stateSum μ x₀ N hN
  refine ⟨Knot.unknot.toSphere, T, fun ⟨ξ, hξ, h⟩ => ?_⟩
  rw [hT, ofLink_unknot_eq_one, mul_one] at h
  have h1 : ‖ξ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hξ (by omega)
  rw [← h, norm_div, norm_one, norm_pow, Complex.norm_natCast, div_eq_iff (by positivity),
    one_mul] at h1
  have h9 : (3 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by gcongr; exact_mod_cast hN3
  norm_num at h9
  linarith

end SpineCalculus

end
