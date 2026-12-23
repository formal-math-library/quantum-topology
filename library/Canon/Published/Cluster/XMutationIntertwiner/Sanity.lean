/-
Tests for the mutation intertwiners of quantum cluster X-varieties.
-/
import Canon.Published.Cluster.MonomialOperator
import Canon.Published.Cluster.XMutationIntertwiner
import Canon.Lemmas.Cluster.QuantumIntertwiner.Inverse
import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.QuantumTeichmuller.Projective.Transfer
import Canon.Lemmas.StateIntegral.Inversion
import Canon.QuantumTeichmuller.MappingClassOperator
import Mathlib

/-!
# Tests for the mutation intertwiners of quantum cluster X-varieties

* The representations are the Weyl systems of the form `2πħ ∑ u_p v_q ε_pq / d_q`, and their
  generators have the commutators of the source. The operators `πi ħ_p ∂/∂a_p - ∑ ε_pq a_q` on
  `L²(A⁺)` are a representation, and there are irreducible ones with any central character. The
  characters `exp (i ∑ a_p v_p)` are representations when `ε = 0` and fail to be when `ε ≠ 0`.
* The monomial images of the generators have the commutators of the mutated feed. Between
  irreducible representations with corresponding central characters there is an intertwiner of the
  monomial part, unique up to a phase.
* The mutation intertwiner is unitary and carries `x'_k` to `-x_k`. It is the number `Φ^(ħ_k)(a_k)`
  on characters. A mutation followed by the mutation back gives a phase.
* On `L²(A⁺)` it differs from the intertwiner of the quantum double by the dilogarithm of `x̃_k`,
  and for the feeds of triangulated surfaces it is the intertwiner of a diagonal exchange.
-/

noncomputable section

namespace Published.Cluster

namespace XMutationIntertwinerSanity

open _root_.Cluster QuantumTeichmuller WeylSystem MeasureTheory Filter
open Complex (fockGoncharovPhiLine)

universe u

variable {I J : Type u} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {f : RationalFeed I} {f' : RationalFeed J} {ħ : ℝ} {W : (I → ℝ) → H →L[ℂ] H}
  {W' : (J → ℝ) → H' →L[ℂ] H'} {k : I} {μ : I ≃ J}

/-- The form `2πħ ∑ u_p v_q ε_pq / d_q` of a feed. -/
theorem xForm_eq_sum (f : RationalFeed I) (ħ : ℝ) (u v : I → ℝ) :
    xForm ħ f.ε (fun q => (f.d q : ℝ)) u v =
      2 * (Real.pi * ħ * ∑ p, ∑ q, u p * v q * (f.ε p q / f.d q)) := by
  simp only [xForm, Matrix.toBilin'_apply, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- The form of a feed is alternating. -/
theorem xForm_self (f : RationalFeed I) (ħ : ℝ) (u : I → ℝ) :
    xForm ħ f.ε (fun q => (f.d q : ℝ)) u u = 0 := by
  have h : ∑ p, ∑ q, u p * u q * ((f.ε p q : ℝ) / f.d q) =
      -∑ p, ∑ q, u p * u q * ((f.ε p q : ℝ) / f.d q) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : (f.ε q p : ℝ) / f.d p = -((f.ε p q : ℝ) / f.d q) := by exact_mod_cast f.skew q p
    rw [this]
    ring
  rw [xForm_eq_sum]
  linear_combination (Real.pi * ħ) * h

/-- Property. The representations are the Weyl systems of the form `2πħ ∑ u_p v_q ε_pq / d_q`. -/
theorem isHeisenbergRepresentation_iff (hħ : 0 < ħ) :
    IsHeisenbergRepresentation f ħ W ↔ WeylSystem (xForm ħ f.ε fun q => (f.d q : ℝ)) W := by
  have hexp : ∀ u v : I → ℝ, -(xForm ħ f.ε (fun q => (f.d q : ℝ)) u v) / 2 =
      -(Real.pi * ħ * ∑ p, ∑ q, u p * v q * ((f.ε p q : ℝ) / f.d q)) := fun u v => by
    rw [xForm_eq_sum]
    ring
  refine ⟨fun h => ⟨xForm_self f ħ, h.map_zero, fun u v => ?_, h.norm_map, fun u x =>
    (h.continuous x).comp (continuous_id.smul continuous_const)⟩, fun h => ⟨hħ, h.norm_map,
      fun u v => ?_, WeylSystem.continuous_apply h⟩⟩
  · rw [h.map_mul, hexp]
  · rw [h.map_mul, hexp]

/-- The linear map that takes the generators of the mutated feed to their monomial images. -/
def monomialLin (f : RationalFeed I) (k : I) (μ : I ≃ J) : (J → ℝ) →ₗ[ℝ] I → ℝ :=
  Fintype.linearCombination ℝ fun j => monomialImage f k (μ.symm j)

theorem monomialLin_single (i : I) :
    monomialLin f k μ (Pi.single (μ i) 1) = monomialImage f k i := by
  simp [monomialLin]

/-- Property. The monomial images of the generators have the commutators of the generators of the
mutated feed. -/
theorem xForm_monomialImage (hμ : f.IsMutation f' k μ) (i j : I) :
    xForm ħ f.ε (fun q => (f.d q : ℝ)) (monomialImage f k i) (monomialImage f k j) =
      xForm ħ f'.ε (fun q => (f'.d q : ℝ)) (Pi.single (μ i) 1) (Pi.single (μ j) 1) := by
  obtain ⟨hd, h1, h2, h3⟩ := hμ
  have hval : ∀ a b : I, xForm ħ f.ε (fun q => (f.d q : ℝ)) (Pi.single a 1) (Pi.single b 1) =
      2 * Real.pi * ħ * f.ε a b / f.d b := fun a b => xForm_apply ħ f.ε _ a b
  have hval' : ∀ a b : J, xForm ħ f'.ε (fun q => (f'.d q : ℝ)) (Pi.single a 1) (Pi.single b 1) =
      2 * Real.pi * ħ * f'.ε a b / f'.d b := fun a b => xForm_apply ħ f'.ε _ a b
  have hkk := f.exchange_self k
  have hdk : ∀ a, (0 : ℝ) < f.d a := fun a => by exact_mod_cast f.d_pos a
  have hsk : ∀ a b, (f.ε a b : ℝ) / f.d b = -((f.ε b a : ℝ) / f.d a) := fun a b => by
    exact_mod_cast f.skew a b
  rw [hval', hd]
  unfold monomialImage
  by_cases hi : i = k
  · subst hi
    rw [if_pos rfl, h1 i j (Or.inl rfl)]
    by_cases hj : j = i
    · subst hj
      simp [hval, hkk]
    · simp only [if_neg hj, map_add, map_smul, map_neg, LinearMap.neg_apply, hval, hkk]
      simp
      ring
  by_cases hj : j = k
  · subst hj
    rw [if_pos rfl, if_neg hi, h1 i j (Or.inr rfl)]
    simp [hval, hkk]
    ring
  simp only [if_neg hi, if_neg hj, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    hval, hkk, smul_eq_mul]
  have e : (f'.ε (μ i) (μ j) : ℝ) =
      f.ε i j + max (f.ε i k : ℝ) 0 * f.ε k j + f.ε i k * max (-(f.ε k j : ℝ)) 0 := by
    rcases le_or_gt (f.ε i k * f.ε k j) 0 with h | h
    · rw [h2 i j hi hj h]
      have h' : (f.ε i k : ℝ) * f.ε k j ≤ 0 := by exact_mod_cast h
      rcases le_total (f.ε i k : ℝ) 0 with ha | ha <;> rcases le_total (f.ε k j : ℝ) 0 with hb | hb
      · have : (f.ε i k : ℝ) * f.ε k j = 0 := le_antisymm h' (mul_nonneg_of_nonpos_of_nonpos ha hb)
        rw [max_eq_right ha, max_eq_left (by linarith)]
        linarith
      · rw [max_eq_right ha, max_eq_right (by linarith)]
        ring
      · rw [max_eq_left ha, max_eq_left (by linarith)]
        ring
      · have : (f.ε i k : ℝ) * f.ε k j = 0 := le_antisymm h' (mul_nonneg ha hb)
        rw [max_eq_left ha, max_eq_right (by linarith)]
        linarith
    · rw [h3 i j hi hj h]
      push_cast
      have h' : 0 < (f.ε i k : ℝ) * f.ε k j := by exact_mod_cast h
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h' with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [max_eq_left ha.le, max_eq_right (by linarith), abs_of_pos ha]
        ring
      · rw [max_eq_right ha.le, max_eq_left (by linarith), abs_of_neg ha]
        ring
  rw [e]
  have hjk := hsk j k
  have hmax : max (f.ε j k : ℝ) 0 / f.d k = max (-(f.ε k j : ℝ)) 0 / f.d j := by
    rw [← max_div_div_right (hdk k).le, ← max_div_div_right (hdk j).le, hjk, zero_div, zero_div,
      neg_div]
  push_cast
  simp only [mul_zero, zero_div, add_zero]
  have hmul : ∀ x : ℝ, x * (2 * Real.pi * ħ * f.ε i k / f.d k) =
      2 * Real.pi * ħ * f.ε i k * (x / f.d k) := fun x => by ring
  rw [hmul, hmax]
  ring

/-- The monomial map carries the form of the mutated feed to that of the feed. -/
theorem xForm_monomialLin (hμ : f.IsMutation f' k μ) (u v : J → ℝ) :
    xForm ħ f.ε (fun q => (f.d q : ℝ)) (monomialLin f k μ u) (monomialLin f k μ v) =
      xForm ħ f'.ε (fun q => (f'.d q : ℝ)) u v := by
  suffices h : (xForm ħ f.ε fun q => (f.d q : ℝ)).compl₁₂ (monomialLin f k μ) (monomialLin f k μ) =
      xForm ħ f'.ε fun q => (f'.d q : ℝ) from LinearMap.congr_fun₂ h u v
  refine (Pi.basisFun ℝ J).ext fun p => (Pi.basisFun ℝ J).ext fun q => ?_
  obtain ⟨i, rfl⟩ := μ.surjective p
  obtain ⟨j, rfl⟩ := μ.surjective q
  simpa [monomialLin_single] using xForm_monomialImage hμ i j

/-- The monomial map is onto. -/
theorem monomialLin_surjective (f : RationalFeed I) (k : I) (μ : I ≃ J) :
    Function.Surjective (monomialLin f k μ) := by
  have hk : monomialLin f k μ (-Pi.single (μ k) 1) = Pi.single k 1 := by
    rw [map_neg, monomialLin_single, monomialImage, if_pos rfl, neg_neg]
  refine LinearMap.range_eq_top.1 (top_unique ?_)
  rw [← (Pi.basisFun ℝ I).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [Pi.basisFun_apply]
  rcases eq_or_ne i k with rfl | hi
  · exact ⟨_, hk⟩
  · refine ⟨Pi.single (μ i) 1 - ((max (f.ε i k) 0 : ℤ) : ℝ) • -Pi.single (μ k) 1, ?_⟩
    rw [map_sub, map_smul, hk, monomialLin_single, monomialImage, if_neg hi, add_sub_cancel_right]

/-- Property. An intertwiner of the monomial part intertwines all operators of the two
representations. -/
theorem isMonomialIntertwiner_iff (hμ : f.IsMutation f' k μ) (hW : IsHeisenbergRepresentation f ħ W)
    (hW' : IsHeisenbergRepresentation f' ħ W') (K' : H' ≃ₗᵢ[ℂ] H) :
    IsMonomialIntertwiner f k μ W W' K' ↔
      ∀ v x, K' (W' v x) = W (monomialLin f k μ v) (K' x) := by
  have h1 := (isHeisenbergRepresentation_iff hW.hbar_pos).1 hW
  have h2 := (isHeisenbergRepresentation_iff hW.hbar_pos).1 hW'
  refine ⟨fun h v => ?_, fun h i t x => by rw [h, map_smul, monomialLin_single]⟩
  have hv : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Finset.sum_induction _ (fun v => ∀ x, K' (W' v x) = W (monomialLin f k μ v) (K' x))
    ?_ ?_ ?_
  · intro a b ha hb x
    rw [h2.apply_add, _root_.map_add (monomialLin f k μ), h1.apply_add, xForm_monomialLin hμ,
      _root_.map_smul, ha, hb]
  · intro x
    simp [hW.map_zero, hW'.map_zero]
  · intro j _ x
    obtain ⟨i, rfl⟩ := μ.surjective j
    rw [_root_.map_smul, monomialLin_single]
    exact h i _ x

/-- Property. Between irreducible representations with corresponding central characters the
monomial part has an intertwiner, which is unique up to a phase. -/
theorem exists_isMonomialIntertwiner [Nontrivial H] [Nontrivial H'] (hμ : f.IsMutation f' k μ)
    (hW : IsHeisenbergRepresentation f ħ W) (hW' : IsHeisenbergRepresentation f' ħ W')
    (hirr : WeylSystem.Irreducible W) (hirr' : WeylSystem.Irreducible W')
    (hchar : ∀ z : J → ℝ, (∀ v, xForm ħ f'.ε (fun q => (f'.d q : ℝ)) z v = 0) →
      ∃ c : ℂ, W' z = c • 1 ∧ W (monomialLin f k μ z) = c • 1) :
    ∃ K' : H' ≃ₗᵢ[ℂ] H, IsMonomialIntertwiner f k μ W W' K' ∧
      ∀ K₂ : H' ≃ₗᵢ[ℂ] H, IsMonomialIntertwiner f k μ W W' K₂ →
        ∃ z : Circle, ∀ x, K₂ x = (z : ℂ) • K' x := by
  have h1 := (isHeisenbergRepresentation_iff hW.hbar_pos).1 hW
  have h2 := (isHeisenbergRepresentation_iff hW.hbar_pos).1 hW'
  have hV : WeylSystem (xForm ħ f'.ε fun q => (f'.d q : ℝ)) fun v => W (monomialLin f k μ v) :=
    { alt := h2.alt
      map_zero := by rw [_root_.map_zero, hW.map_zero]
      map_mul := fun u v => by rw [h1.map_mul, xForm_monomialLin hμ, _root_.map_add]
      norm_map := fun u x => hW.norm_map _ x
      continuous := fun u x => by
        simpa only [map_smul] using h1.continuous (monomialLin f k μ u) x }
  obtain ⟨K', hK'⟩ := WeylSystem.exists_intertwiner h2 hV hirr' (fun K hK hinv =>
    hirr K hK fun v x hx => by
      obtain ⟨u, rfl⟩ := monomialLin_surjective f k μ v
      exact hinv u x hx) hchar
  refine ⟨K', (isMonomialIntertwiner_iff hμ hW hW' K').2 hK', fun K₂ h₂ => ?_⟩
  obtain ⟨z, hz, h⟩ := exists_eq_smul_of_intertwiners h2 hirr' K' K₂
    (W' := fun v => W (monomialLin f k μ v)) hK' ((isMonomialIntertwiner_iff hμ hW hW' K₂).1 h₂)
  exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, h⟩

/-- Example. For every linear functional `θ` there is an irreducible representation on a space of
square-integrable functions in which the central vectors `z` act by `exp (i θ(z))`. -/
theorem exists_irreducible_representation (f : RationalFeed I) (hħ : 0 < ħ)
    (θ : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ (m : ℕ) (V : (I → ℝ) → Lp ℂ 2 (volume : Measure (Fin m → ℝ)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (Fin m → ℝ))),
      IsHeisenbergRepresentation f ħ V ∧ WeylSystem.Irreducible V ∧
        ∀ z, (∀ v, xForm ħ f.ε (fun q => (f.d q : ℝ)) z v = 0) →
          V z = Complex.exp ((θ z : ℝ) * Complex.I) • 1 := by
  obtain ⟨m, V, -, hV, hirr, hθ⟩ := WeylSystem.exists_irreducible (xForm_self f ħ) θ
  exact ⟨m, V, (isHeisenbergRepresentation_iff hħ).2 hV, hirr, hθ⟩

/-- Property. The generators have the commutators `[x_p, x_q] = 2πiħ ε_pq / d_q`, which is
`exp (i s x_p) exp (i t x_q) = exp (-2πiħ s t ε_pq / d_q) exp (i t x_q) exp (i s x_p)`. -/
theorem commutation (hW : IsHeisenbergRepresentation f ħ W) (p q : I) (s t : ℝ) :
    W (s • Pi.single p 1) * W (t • Pi.single q 1) =
      Complex.exp ((-(2 * Real.pi * ħ * (f.ε p q / f.d q) * s * t) : ℝ) * Complex.I) •
        (W (t • Pi.single q 1) * W (s • Pi.single p 1)) := by
  have hskew : (f.ε q p : ℝ) / f.d p = -((f.ε p q : ℝ) / f.d q) := by exact_mod_cast f.skew q p
  have hsum : ∀ (a b : I) (x y : ℝ), ∑ i, ∑ j, (x • Pi.single a (1 : ℝ) : I → ℝ) i *
      (y • Pi.single b (1 : ℝ) : I → ℝ) j * ((f.ε i j : ℝ) / f.d j) =
        x * y * (f.ε a b / f.d b) := fun a b x y => by
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b] <;> simp +contextual
  rw [hW.map_mul, hW.map_mul, hsum, hsum, hskew, smul_smul, ← Complex.exp_add, add_comm]
  congr 2
  push_cast
  ring

/-- Example. The canonical representation of a feed on `L²(A⁺)`. -/
theorem canonical_isHeisenbergRepresentation (f : RationalFeed I) (hħ : 0 < ħ) :
    IsHeisenbergRepresentation f ħ fun v => f.doubleSystem ħ (v, 0) := by
  have hW := f.weylSystem_doubleSystem ħ
  refine (isHeisenbergRepresentation_iff hħ).2 ⟨xForm_self f ħ, hW.map_zero, fun u v => ?_,
    fun v => hW.norm_map _, fun u x => ?_⟩
  · rw [hW.map_mul, Prod.mk_add_mk, add_zero]
    simp [doubleForm]
  · simpa using hW.continuous (u, 0) x

/-- The generators of the canonical representation are `πi ħ_p ∂/∂a_p - ∑ ε_pq a_q`. -/
theorem canonical_single (f : RationalFeed I) (ħ : ℝ) (p : I) (t : ℝ) :
    f.doubleSystem ħ (t • Pi.single p 1, 0) = f.xGroup ħ p t := by
  simp [f.xGroup_eq, doubleX, xFrame]

/-- The monomial images are the images of the standard frame under the mutation of frames. -/
theorem monomialImage_eq (f : RationalFeed I) (k i : I) :
    monomialImage f k i = frameMutation f.ε k xFrame i := by
  unfold monomialImage frameMutation
  split_ifs
  · rfl
  · rw [← Int.cast_smul_eq_zsmul ℝ]
    rfl

/-- Example. On the canonical representations the pull-back along the monomial part of the mutation
is an intertwiner of the monomial part. -/
theorem canonical_isMonomialIntertwiner (hμ : f.IsMutation f' k μ) (ħ : ℝ) :
    IsMonomialIntertwiner f k μ (fun v => f.doubleSystem ħ (v, 0))
      (fun v => f'.doubleSystem ħ (v, 0)) (monomialOperator f k μ) := by
  intro i t x
  change f.mutationPullback k μ (f'.doubleSystem ħ (t • Pi.single (μ i) 1, 0) x) =
    f.doubleSystem ħ (t • monomialImage f k i, 0) (f.mutationPullback k μ x)
  have hP : ∀ y, f.mutationPullback k μ y =
      f.mutationPullback k (Equiv.refl I) (relabelling μ y) := fun y => by
    simp [RationalFeed.mutationPullback, relabelling_refl]
  have h1 := RationalFeed.relabelling_doubleSystem μ hμ.exchange_eq hμ.1 ħ
    (t • Pi.single (μ i) 1, 0) x
  have h2 : ((t • Pi.single (μ i) (1 : ℝ) : J → ℝ) ∘ μ, (0 : J → ℝ) ∘ μ) = t • doubleX i := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [doubleX, xFrame, Pi.single_apply]
  have h3 : doubleMap f.ε k (t • doubleX i) = (t • monomialImage f k i, 0) := by
    rw [map_smul, doubleMap_doubleX, monomialImage_eq]
    exact (congrArg (t • ·) (map_frameMutation (LinearMap.inl ℝ (I → ℝ) (I → ℝ)) f.ε k xFrame
      i).symm).trans (map_smul _ _ _).symm
  rw [hP, h1, h2, hP, ← h3]
  exact f.intertwines_mutationPullback ħ k (t • doubleX i) (relabelling μ x)

/-- Value. On the canonical representations the mutation intertwiner of the quantum double is the
mutation intertwiner followed by the inverse dilogarithm of `x̃_k`. -/
theorem mutationIntertwiner_eq (hμ : f.IsMutation f' k μ) (hħ : 0 < ħ) :
    f.mutationIntertwiner ħ k μ =
      (f.unitaryGroup_oppositeXGroup ħ k).functionalCalculus
          (star (fockGoncharovPhiLine (ħ / f.d k))) ∘L
        xMutationIntertwiner hμ (canonical_isHeisenbergRepresentation f hħ)
          (canonical_isHeisenbergRepresentation f' hħ) (canonical_isMonomialIntertwiner hμ ħ) := by
  have h1 : ((canonical_isHeisenbergRepresentation f hħ).unitaryGroup k).functionalCalculus =
      (f.unitaryGroup_xGroup ħ k).functionalCalculus := by
    generalize f.unitaryGroup_xGroup ħ k = hU
    revert hU
    rw [← funext (canonical_single f ħ k)]
    exact fun hU => rfl
  rw [xMutationIntertwiner, h1, RationalFeed.mutationIntertwiner, RationalFeed.dilogFactor,
    (f.commute_functionalCalculus ħ k k _ _).eq.symm]
  rfl

/-- The one-dimensional operators `exp (i ∑ a_p v_p)`. -/
def character (a v : I → ℝ) : ℂ →L[ℂ] ℂ :=
  Complex.exp ((∑ p, a p * v p : ℝ) * Complex.I) • 1

theorem character_single (a : I → ℝ) (p : I) (t : ℝ) :
    character a (t • Pi.single p 1) = Complex.exp ((t * a p : ℝ) * Complex.I) • 1 := by
  simp [character, Pi.single_apply, mul_comm]

/-- Example and failure. The operators `exp (i ∑ a_p v_p)` on a line form a representation exactly
when the exchange matrix is zero. -/
theorem character_isHeisenbergRepresentation_iff (hħ : 0 < ħ) (a : I → ℝ) :
    IsHeisenbergRepresentation f ħ (character a) ↔ ∀ p q, f.ε p q = 0 := by
  refine ⟨fun h p q => ?_, fun h => ⟨hħ, fun v x => ?_, fun u v => ?_, fun x => ?_⟩⟩
  · by_contra hne
    have hd := f.multiplier_pos q
    have hε : (f.ε p q : ℝ) ≠ 0 := by exact_mod_cast hne
    have e := DFunLike.congr_fun (commutation h p q 1 (f.d q / (2 * ħ * f.ε p q))) (1 : ℂ)
    rw [character_single, character_single,
      show -(2 * Real.pi * ħ * (f.ε p q / f.d q) * 1 * (f.d q / (2 * ħ * f.ε p q))) = -Real.pi by
        field_simp, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (Complex.exp _),
      Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I] at e
    have hne : Complex.exp ((f.d q / (2 * ħ * f.ε p q) * a q : ℝ) * Complex.I) *
        Complex.exp ((1 * a p : ℝ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    refine hne ?_
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul, mul_one] at e
    linear_combination (1 / 2) * e
  · rw [character, smul_apply, one_apply_eq_self, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · simp only [character, h, Int.cast_zero, zero_div, mul_zero, Finset.sum_const_zero, neg_zero,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, smul_mul_smul_comm, mul_one,
      ← Complex.exp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add, add_mul]
  · simp only [character, smul_apply, one_apply_eq_self, smul_eq_mul]
    fun_prop

/-- Value. The identity of `ℂ` intertwines along the monomial part exactly the characters `a` and
`b` with `b_(μ k) = -a_k` and `b_(μ i) = a_i + [ε_ik]₊ a_k` for `i ≠ k`. -/
theorem character_isMonomialIntertwiner_iff (a : I → ℝ) (b : J → ℝ) :
    IsMonomialIntertwiner f k μ (character a) (character b) (LinearIsometryEquiv.refl ℂ ℂ) ↔
      b (μ k) = -a k ∧ ∀ i, i ≠ k → b (μ i) = a i + max (f.ε i k) 0 * a k := by
  have himg : ∀ i (t : ℝ), character a (t • monomialImage f k i) = Complex.exp
      ((t * if i = k then -a k else a i + max (f.ε i k) 0 * a k : ℝ) * Complex.I) • 1 := by
    intro i t
    unfold monomialImage character
    congr 4
    split_ifs
    · simp [Pi.single_apply, mul_comm]
    · simp [Pi.single_apply, mul_add, Finset.sum_add_distrib]
      ring
  have key : ∀ x y : ℝ, (∀ t : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) =
      Complex.exp ((t * y : ℝ) * Complex.I)) → x = y := fun x y e => by
    by_contra hne
    have hd : x - y ≠ 0 := sub_ne_zero.2 hne
    have e1 : Complex.exp ((Real.pi / (x - y) * x - Real.pi / (x - y) * y : ℝ) * Complex.I) =
        1 := by
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
    rw [← mul_sub, div_mul_cancel₀ _ hd, Complex.exp_pi_mul_I] at e1
    norm_num at e1
  have hiff : IsMonomialIntertwiner f k μ (character a) (character b)
      (LinearIsometryEquiv.refl ℂ ℂ) ↔
        ∀ i, b (μ i) = if i = k then -a k else a i + max (f.ε i k) 0 * a k := by
    refine ⟨fun h i => key _ _ fun t => ?_, fun h i t x => ?_⟩
    · simpa [character_single, himg] using h i t 1
    · rw [character_single, himg, h]
      rfl
  rw [hiff]
  exact ⟨fun h => ⟨by simpa using h k, fun i hi => by simpa [hi] using h i⟩, fun h i => by
    split_ifs with hi
    · rw [hi, h.1]
    · exact h.2 i hi⟩

/-- Value. Where the generator `x_k` is the number `c` the mutation intertwiner is the number
`Φ^(ħ_k)(c)`, with `ħ_k = ħ / d_k`, times the intertwiner of the monomial part. -/
theorem xMutationIntertwiner_apply (hμ : f.IsMutation f' k μ)
    (hW : IsHeisenbergRepresentation f ħ W) (hW' : IsHeisenbergRepresentation f' ħ W')
    {K' : H' ≃ₗᵢ[ℂ] H} (hK' : IsMonomialIntertwiner f k μ W W' K') {c : ℝ}
    (hc : ∀ t : ℝ, W (t • Pi.single k 1) = Complex.exp ((t * c : ℝ) * Complex.I) • 1) (x : H') :
    xMutationIntertwiner hμ hW hW' hK' x = fockGoncharovPhiLine (ħ / f.d k) c • K' x := by
  set hU := hW.unitaryGroup k with hUdef
  rw [xMutationIntertwiner, ContinuousLinearMap.comp_apply, ← hUdef,
    UnitaryGroup.functionalCalculus_eq_calculus]
  obtain ⟨⟨B, hB⟩, hf⟩ :=
    (TrigPoly.exists_tendsto (fockGoncharovPhiLine (ħ / f.d k))).choose_spec
  have hP : ∀ (P : AddMonoidAlgebra ℂ ℝ) (y : H), hU.trigOp P y = TrigPoly.eval P c • y :=
    fun P y => by
      induction P using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add P Q hP hQ => simp [hP, hQ, add_smul]
      | single t w => simp [UnitaryGroup.trigOp_single, TrigPoly.eval_single, hc, smul_smul]
  refine tendsto_nhds_unique (hU.tendsto_trigOp hB hf (K' x)) ?_
  simp only [hP]
  exact (hf c).smul_const (K' x)

/-- Value. For a vertex of multiplier `2` and `ħ = 2` the dilogarithm has the parameter `ħ / 2 = 1`:
on the trivial representations the mutation intertwiner is the number `Φ¹(0) = exp (-πi / 12)`. -/
theorem xMutationIntertwiner_trivial {f : RationalFeed (Fin 1)} (hd : f.d 0 = 2)
    (hμ : f.IsMutation f 0 (Equiv.refl _))
    (hW : IsHeisenbergRepresentation f 2 fun _ => (1 : ℂ →L[ℂ] ℂ))
    (hK' : IsMonomialIntertwiner f 0 (Equiv.refl _) (fun _ => (1 : ℂ →L[ℂ] ℂ))
      (fun _ => (1 : ℂ →L[ℂ] ℂ)) (LinearIsometryEquiv.refl ℂ ℂ)) :
    xMutationIntertwiner hμ hW hW hK' 1 = Complex.exp (-(Real.pi / 12 * Complex.I)) := by
  have h2 : (2 : ℝ) / (f.d 0 : ℚ) = 1 := by norm_num [hd]
  have h0 : fockGoncharovPhiLine 1 0 = star (Complex.faddeevPhi 1 0) := by
    simp [fockGoncharovPhiLine, Complex.faddeevPhiLine]
  rw [xMutationIntertwiner_apply hμ hW hW hK' (c := 0) fun t => by simp, h2,
    LinearIsometryEquiv.coe_refl, id_eq, smul_eq_mul, mul_one, h0,
    StateIntegral.faddeevPhi_zero one_pos, Complex.star_def, ← Complex.exp_conj,
    show (Real.pi : ℂ) * Complex.I * (((1 : ℝ) : ℂ) ^ 2 + (((1 : ℝ) : ℂ) ^ 2)⁻¹) / 24 =
      ((Real.pi / 12 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    _root_.map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- Example and failure. A feed with one vertex has a representation on a line exactly for
`ħ > 0`. -/
theorem exists_isHeisenbergRepresentation_iff (f : RationalFeed (Fin 1)) (ħ : ℝ) :
    (∃ W : (Fin 1 → ℝ) → ℂ →L[ℂ] ℂ, IsHeisenbergRepresentation f ħ W) ↔ 0 < ħ :=
  ⟨fun ⟨_, h⟩ => h.hbar_pos, fun hħ => ⟨character 0,
    (character_isHeisenbergRepresentation_iff hħ 0).2 fun p q => by
      rw [Subsingleton.elim q p, f.exchange_self]⟩⟩

/-- Example. For two vertices with `ε_01 = 1` and the mutation in the direction `1`, where `x_0` is
`0` and `x_1` is `1`, the number `x'_0` is `x_0 + x_1 = 1` and `x'_1` is `-1`. -/
theorem isMonomialIntertwiner_pair (f : RationalFeed (Fin 2)) (hf : f.ε 0 1 = 1) :
    IsMonomialIntertwiner f 1 (Equiv.refl _)
      (fun v => Complex.exp ((v 1 : ℝ) * Complex.I) • (1 : ℂ →L[ℂ] ℂ))
      (fun v => Complex.exp ((v 0 - v 1 : ℝ) * Complex.I) • (1 : ℂ →L[ℂ] ℂ))
      (LinearIsometryEquiv.refl ℂ ℂ) := by
  intro i t x
  fin_cases i <;> simp [monomialImage, hf]

/-- Property. The mutation intertwiner is a unitary operator, and it carries the generator `x'_k`
to `-x_k`. -/
theorem isometry_and_map_generator (hμ : f.IsMutation f' k μ)
    (hW : IsHeisenbergRepresentation f ħ W) (hW' : IsHeisenbergRepresentation f' ħ W')
    {K' : H' ≃ₗᵢ[ℂ] H}
    (hK' : IsMonomialIntertwiner f k μ W W' K') :
    (∀ x, ‖xMutationIntertwiner hμ hW hW' hK' x‖ = ‖x‖) ∧
      Function.Surjective (xMutationIntertwiner hμ hW hW' hK') ∧
        ∀ (t : ℝ) (x : H'), xMutationIntertwiner hμ hW hW' hK' (W' (t • Pi.single (μ k) 1) x) =
          W (-t • Pi.single k 1) (xMutationIntertwiner hμ hW hW' hK' x) := by
  set hU := hW.unitaryGroup k
  set φ := fockGoncharovPhiLine (ħ / f.d k)
  have hK : ∀ x, xMutationIntertwiner hμ hW hW' hK' x = hU.calculus φ (K' x) := fun x => by
    rw [xMutationIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
    rfl
  have hu := hU.calculus_mem_unitary (f := φ)
    (norm_fockGoncharovPhiLine (f.div_multiplier_pos hW.hbar_pos k))
  refine ⟨fun x => ?_, fun y => ?_, fun t x => ?_⟩
  · rw [hK, ContinuousLinearMap.norm_map_of_mem_unitary hu, K'.norm_map]
  · refine ⟨K'.symm (star (hU.calculus φ) y), ?_⟩
    rw [hK, K'.apply_symm_apply, ← mul_apply_eq_comp, Unitary.mul_star_self_of_mem hu,
      one_apply_eq_self]
  · rw [hK, hK, hK', monomialImage, if_pos rfl, smul_neg, ← neg_smul]
    have hc : Commute (W (-t • Pi.single k 1)) (hU.calculus φ) := by
      refine hU.commute_calculus (fun s => ?_) φ
      have h1 := hU.map_add (-t) s
      have h2 := hU.map_add s (-t)
      rw [add_comm] at h2
      exact h1.symm.trans h2
    exact (DFunLike.congr_fun hc.eq (K' x)).symm

/-- With the identity of the index sets an intertwiner of the monomial part intertwines along the
monomial map. -/
theorem intertwines {g : RationalFeed I} {V : (I → ℝ) → H' →L[ℂ] H'}
    (hμ : f.IsMutation g k (Equiv.refl I)) (hW : IsHeisenbergRepresentation f ħ W)
    (hV : IsHeisenbergRepresentation g ħ V) {K' : H' ≃ₗᵢ[ℂ] H}
    (hK' : IsMonomialIntertwiner f k (Equiv.refl I) W V K') :
    Intertwines V W (monomialMap f.ε k) (K'.toContinuousLinearEquiv : H' →L[ℂ] H) := fun v x => by
  have h : monomialLin f k (Equiv.refl I) = monomialMap f.ε k :=
    (Pi.basisFun ℝ I).ext fun i => by
      rw [Pi.basisFun_apply]
      exact (monomialLin_single i).trans
        ((monomialImage_eq f k i).trans (monomialMap_xFrame f.ε k i).symm)
  rw [← h]
  exact (isMonomialIntertwiner_iff hμ hW hV K').1 hK' v x

/-- Property. A mutation followed by the mutation back gives a number of modulus one, if the
representation is irreducible. -/
theorem exists_comp_eq_smul [Nontrivial H] {g : RationalFeed I} {V : (I → ℝ) → H' →L[ℂ] H'}
    (hμ : f.IsMutation g k (Equiv.refl I)) (hμ' : g.IsMutation f k (Equiv.refl I))
    (hW : IsHeisenbergRepresentation f ħ W) (hirr : WeylSystem.Irreducible W)
    (hV : IsHeisenbergRepresentation g ħ V) {K₁ : H' ≃ₗᵢ[ℂ] H} {K₂ : H ≃ₗᵢ[ℂ] H'}
    (h₁ : IsMonomialIntertwiner f k (Equiv.refl I) W V K₁)
    (h₂ : IsMonomialIntertwiner g k (Equiv.refl I) V W K₂) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ x,
      xMutationIntertwiner hμ hW hV h₁ (xMutationIntertwiner hμ' hV hW h₂ x) = a • x := by
  have hW0 := (isHeisenbergRepresentation_iff hW.hbar_pos).1 hW
  have hV0 := (isHeisenbergRepresentation_iff hW.hbar_pos).1 hV
  obtain ⟨c, P, hP, hc⟩ := IsXMutationOperator.exists_signed (W' := W) hW.hbar_pos
    g.multiplier_pos g.skew_real hV0 (t := -1) (T := xMutationIntertwiner hμ' hV hW h₂)
    ⟨1, _, intertwines hμ' hV hW h₂, by
      rw [one_smul, xMutationIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus]
      rfl⟩ (Or.inr rfl)
  have hd : g.d k = f.d k := hμ.1 k
  rw [hd] at hc
  set φ := fockGoncharovPhiLine (ħ / f.d k) with hφ
  have hφ1 : ∀ x, ‖φ x‖ = 1 := norm_fockGoncharovPhiLine (f.div_multiplier_pos hW.hbar_pos k)
  have hK := intertwines hμ hW hV h₁
  have hflip : ∀ y, K₁ ((hV0.group (xFrame k)).calculus (signedDilog φ (-1)) y) =
      (hW0.group (xFrame k)).calculus (star φ) (K₁ y) := fun y => by
    have e := hK.calculus_apply hW0 hV0 (xFrame k) (signedDilog φ (-1)) y
    rw [monomialMap_xFrame, frameMutation_self, calculus_signedDilog hW0 φ (Or.inr rfl)] at e
    simpa using e
  have hid : monomialMap f.ε k ∘ₗ monomialMap ((-1 : ℤ) • g.ε) k = LinearMap.id := by
    refine (Pi.basisFun ℝ I).ext fun l => ?_
    rw [Pi.basisFun_apply, ← xFrame.eq_def, LinearMap.comp_apply, monomialMap_xFrame,
      map_frameMutation]
    have hl : g.ε l k = -f.ε l k := hμ.2.1 l k (Or.inr rfl)
    rcases eq_or_ne l k with rfl | hlk
    · simp
    · simp [frameMutation_of_ne _ hlk, hl]
  obtain ⟨a, ha⟩ := exists_eq_smul_one_of_commute hW0 hirr
    (T := (K₁.toContinuousLinearEquiv : H' →L[ℂ] H) ∘L P) fun v => by
      ext x
      have := hK.comp hP v x
      rw [hid] at this
      exact this
  have key : ∀ x, xMutationIntertwiner hμ hW hV h₁ (xMutationIntertwiner hμ' hV hW h₂ x) =
      (c * a) • x := fun x => by
    have e := DFunLike.congr_fun ha x
    have hu := Unitary.mul_star_self_of_mem ((hW0.group (xFrame k)).calculus_mem_unitary hφ1)
    have e' : (K₁ : H' → H) (P x) = a • x := e
    rw [hc, xMutationIntertwiner, UnitaryGroup.functionalCalculus_eq_calculus, smul_apply,
      _root_.map_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mul_smul]
    congr 1
    simp only [generatorProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    refine (congrArg _ (hflip (P x))).trans ?_
    rw [e', map_star]
    exact (DFunLike.congr_fun hu (a • x))
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨c * a, ?_, key⟩
  have e := congrArg (‖·‖) (key x)
  simp only [(isometry_and_map_generator hμ hW hV h₁).1,
    (isometry_and_map_generator hμ' hV hW h₂).1, norm_smul] at e
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 hx)).1 e.symm

section Surface

open FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {T T' : IdealTriangulation G p cusp I} {lam : C → ℝ}
  {V : (I → ℝ) → H →L[ℂ] H} {V' : (I → ℝ) → H' →L[ℂ] H'}

omit [DecidableEq I] in
/-- The irreducible representations of a triangulation are representations for its feed. -/
theorem surface_isHeisenbergRepresentation (hħ : 0 < ħ) (hT : T.IsNondegenerate)
    (hV : T.IsHeisenbergRepresentation ħ lam V) :
    IsHeisenbergRepresentation T.surfaceFeed.toRationalFeed ħ V := by
  refine ⟨hħ, hV.norm_map, fun u v => ?_, hV.continuous⟩
  rw [hV.map_mul]
  simp [IdealTriangulation.surfaceFeed, hT.signedAdjacency_apply]

/-- Example. For the feeds of ideal triangulations related by a diagonal exchange the mutation
intertwiner is the intertwiner of the exchange. -/
theorem surface_xMutationIntertwiner (hħ : 0 < ħ) (hT : T.IsNondegenerate)
    (hT' : T'.IsNondegenerate) (hV : T.IsHeisenbergRepresentation ħ lam V)
    (hV' : T'.IsHeisenbergRepresentation ħ lam V') (hk : T.IsFlip T' k) {K' : H' ≃ₗᵢ[ℂ] H}
    (hK' : T.IsMonomialIntertwiner k V V' K') :
    ∃ h : IsMonomialIntertwiner T.surfaceFeed.toRationalFeed k (Equiv.refl I) V V' K',
      xMutationIntertwiner hk.isMutation_surfaceFeed (surface_isHeisenbergRepresentation hħ hT hV)
        (surface_isHeisenbergRepresentation hħ hT' hV') h =
          IdealTriangulation.flipIntertwiner hV k hk hV' hK' := by
  have himg : ∀ i, monomialImage T.surfaceFeed.toRationalFeed k i = T.monomialImage k i := by
    intro i
    simp [monomialImage, IdealTriangulation.monomialImage, IdealTriangulation.surfaceFeed,
      hT.signedAdjacency_apply]
  refine ⟨fun i t x => ?_, ?_⟩
  · rw [himg]
    exact hK' i t x
  · have hd : ħ / (T.surfaceFeed.toRationalFeed.d k : ℚ) = ħ := by
      simp [IdealTriangulation.surfaceFeed]
    unfold xMutationIntertwiner
    rw [hd]
    rfl

end Surface

end XMutationIntertwinerSanity

end Published.Cluster

end
