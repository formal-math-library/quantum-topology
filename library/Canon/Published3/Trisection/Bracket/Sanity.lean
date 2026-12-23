/-
Tests for involutory Hopf triplets and the trisection bracket of three systems of curves.
-/
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Links3.Hopf.CounitTriplet
import Canon.Lemmas.Links3.Surface.TorusLines
import Canon.Lemmas.Links3.Trisection.ScalarValue
import Canon.Published3.Trisection.Bracket

/-!
# Tests for involutory triplets and the trisection bracket

* Triplets: those of commutative Hopf algebras are involutory, and the cotraces of an involutory
  triplet are two-sided integrals; Sweedler's algebra is in no involutory triplet, although the
  counits make it part of a triplet.
* The bracket is unique.  For the curves of a trisection diagram it is that of the diagram.
* Values: for one-dimensional algebras it is `1`; without crossings it is the product of the
  dimensions over the curves; two curves that cross once pair their cotraces.
* Non-examples: curves of two systems that touch, and curves of one system that cross.
-/

namespace Published3.TrisectionBracketSanity

section

open Set TorusLines Coalgebra HopfAlgebra
open scoped Manifold ContDiff Real

universe u

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring B] [HopfAlgebra k B] [Ring C]
  [HopfAlgebra k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k} {R : C →ₗ[k] A →ₗ[k] k}

/-- Example. A Hopf triplet of commutative Hopf algebras is involutory. -/
theorem isInvolutoryTriplet_of_comm {A B C : Type*} [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] [CommRing C] [HopfAlgebra k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (h : Hopf.IsTriplet P Q R) : IsInvolutoryTriplet P Q R :=
  ⟨h, Hopf.isInvolutory_of_comm, Hopf.isInvolutory_of_comm, Hopf.isInvolutory_of_comm⟩

/-- Property. The cotraces of an involutory triplet are left and right integrals, and the antipodes
fix them. -/
theorem cotraces {k A B C : Type u} [Field k] [CharZero k] [Ring A] [HopfAlgebra k A]
    [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
    [HopfAlgebra k C] [FiniteDimensional k C] {P : A →ₗ[k] B →ₗ[k] k} {Q : B →ₗ[k] C →ₗ[k] k}
    {R : C →ₗ[k] A →ₗ[k] k} (h : IsInvolutoryTriplet P Q R) :
    (Hopf.IsLeftIntegral k (cotrace k A) ∧ Hopf.IsRightIntegral k (cotrace k A) ∧
        antipode k (cotrace k A) = cotrace k A) ∧
      (Hopf.IsLeftIntegral k (cotrace k B) ∧ Hopf.IsRightIntegral k (cotrace k B) ∧
        antipode k (cotrace k B) = cotrace k B) ∧
      Hopf.IsLeftIntegral k (cotrace k C) ∧ Hopf.IsRightIntegral k (cotrace k C) ∧
        antipode k (cotrace k C) = cotrace k C := by
  have hA := HandleCalculus.isCotrace_regularElement h.isInvolutory_fst
  have hB := HandleCalculus.isCotrace_regularElement h.isInvolutory_snd
  have hC := HandleCalculus.isCotrace_regularElement h.isInvolutory_trd
  exact ⟨⟨hA.left, hA.right, hA.antipode_eq⟩, ⟨hB.left, hB.right, hB.antipode_eq⟩,
    hC.left, hC.right, hC.antipode_eq⟩

/-- Non-example. Sweedler's Hopf algebra over a ring where `2 ≠ 0` is not involutory. -/
theorem sweedler_not_isInvolutory : ¬ Hopf.IsInvolutory ℚ (Hopf.Sweedler ℚ) := fun h => by
  have h1 := congrArg Hopf.Sweedler.coeffX (h Hopf.Sweedler.x)
  simp at h1
  norm_num at h1

/-- Non-example. The counits make Sweedler's Hopf algebra and two copies of the field a Hopf
triplet, in any order.  It is not involutory. -/
theorem sweedler :
    ¬ IsInvolutoryTriplet (Hopf.counitPairing ℚ (Hopf.Sweedler ℚ) ℚ) (Hopf.counitPairing ℚ ℚ ℚ)
        (Hopf.counitPairing ℚ ℚ (Hopf.Sweedler ℚ)) ∧
      ¬ IsInvolutoryTriplet (Hopf.counitPairing ℚ ℚ (Hopf.Sweedler ℚ))
        (Hopf.counitPairing ℚ (Hopf.Sweedler ℚ) ℚ) (Hopf.counitPairing ℚ ℚ ℚ) ∧
      ¬ IsInvolutoryTriplet (Hopf.counitPairing ℚ ℚ ℚ) (Hopf.counitPairing ℚ ℚ (Hopf.Sweedler ℚ))
        (Hopf.counitPairing ℚ (Hopf.Sweedler ℚ) ℚ) :=
  ⟨fun h => sweedler_not_isInvolutory h.2, fun h => sweedler_not_isInvolutory h.3,
    fun h => sweedler_not_isInvolutory h.4⟩

/-- Non-example. Twice the multiplication of the field is no pairing of a triplet. -/
theorem twice : ¬ IsInvolutoryTriplet ((2 : ℚ) • LinearMap.mul ℚ ℚ) (LinearMap.mul ℚ ℚ)
    (LinearMap.mul ℚ ℚ) := fun h => by
  have := h.isTriplet.isDoubletPairing_fst.one_left (1 : ℚ)
  simp at this

variable [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k C] {S : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {gA gB gC : ℕ} {o : Manifold.Orientation (𝓡 2) S} {α : Fin gA → Circle → S}
  {β : Fin gB → Circle → S} {κ : Fin gC → Circle → S} {z w : k}

/-- Value. Curves have at most one bracket. -/
theorem unique (h : IsTrisectionBracket P Q R o α β κ z)
    (h' : IsTrisectionBracket P Q R o α β κ w) : z = w := by
  obtain ⟨-, -, -, _, _, _, L, hL, rfl⟩ := h
  obtain ⟨-, -, -, _, _, _, L', hL', rfl⟩ := h'
  exact HandleCalculus.TripleCode.value_eq_of_isCodeOf hL' hL P Q R _ _ _

/-- Value. The bracket of the three systems of curves of a trisection diagram is the trisection
bracket of its datum. -/
theorem diagram {T : Trisection.Diagram} {D : Trisection.Code T.genus} (h : Trisection.IsCode T D) :
    IsTrisectionBracket P Q R T.surface.orientation (T.curve 0) (T.curve 1) (T.curve 2) z ↔
      z = D.bracket P Q R := by
  have hm : ∀ c, IsMulticurve ∞ (𝓡 2) (T.curve c) := fun c => by
    refine ⟨fun i => ?_, fun i i' hi => ?_⟩
    · first
        | exact T.isSmoothEmbedding c i
        | exact T.1.5 c i
        | exact T.1.6 c i
        | exact T.1.7 c i
        | exact T.1.8 c i
        | exact (T.1.5 c i).1
        | exact (T.1.6 c i).1
        | exact (T.1.7 c i).1
        | exact (T.1.8 c i).1
        | exact (T.1.5 c).1 i
        | exact (T.1.6 c).1 i
        | exact (T.1.7 c).1 i
        | exact (T.1.8 c).1 i
    obtain ⟨j, H₁, H₂, hj, -, hd⟩ := T.isTrisectionDiagram c
    have := hd.lower_disjoint hi
    simp only [range_comp] at this
    exact (disjoint_image_iff hj.injective).1 this
  have hb : IsTrisectionBracket P Q R T.surface.orientation (T.curve 0) (T.curve 1) (T.curve 2)
      (D.bracket P Q R) :=
    ⟨hm 0, hm 1, hm 2, _, _, _, _, HandleCalculus.TripleCode.isCodeOf_ofCode_iff.2 h, rfl⟩
  exact ⟨fun h => unique h hb, fun h => h ▸ hb⟩

/-- Value. For the triplet of one-dimensional algebras all curves have the bracket `1`. -/
theorem scalar (h : IsTrisectionBracket (LinearMap.mul k k) (LinearMap.mul k k) (LinearMap.mul k k)
    o α β κ z) : z = 1 := by
  obtain ⟨-, -, -, _, _, _, L, hL, rfl⟩ := h
  have := HandleCalculus.TripleCode.value_scalar hL.1 1 1 1 1 1 (1 : k)
  simp only [one_smul, one_pow, mul_one] at this
  simpa only [cotrace, HandleCalculus.TripleCode.regularElement_self] using this

/-- The counit of the cotrace is the dimension. -/
theorem counit_cotrace : counit (R := k) (cotrace k A) = (Module.finrank k A : k) := by
  refine (Hopf.apply_regularElement (counit : A →ₗ[k] k)).trans ?_
  rw [Hopf.evalLeft_counit, LinearMap.trace_id]

/-- Value. If no two curves of different systems meet, each curve contributes the dimension of the
algebra of its system. -/
theorem unlinked (hα : IsMulticurve ∞ (𝓡 2) α) (hβ : IsMulticurve ∞ (𝓡 2) β)
    (hκ : IsMulticurve ∞ (𝓡 2) κ) (hαβ : ∀ i j, Disjoint (range (α i)) (range (β j)))
    (hβκ : ∀ i j, Disjoint (range (β i)) (range (κ j)))
    (hκα : ∀ i j, Disjoint (range (κ i)) (range (α j))) :
    IsTrisectionBracket P Q R o α β κ ((Module.finrank k A : k) ^ gA *
      (Module.finrank k B : k) ^ gB * (Module.finrank k C : k) ^ gC) := by
  refine ⟨hα, hβ, hκ, _, _, _, _, HandleCalculus.TripleCode.isCodeOf_unlinked hαβ hβκ hκα, ?_⟩
  rw [HandleCalculus.TripleCode.value_unlinked, counit_cotrace, counit_cotrace, counit_cotrace]

omit [IsManifold (𝓡 2) ∞ S] in
/-- Single curves form a system. -/
theorem isMulticurve_single {γ : Fin 1 → Circle → S}
    (h : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (γ 0)) : IsMulticurve ∞ (𝓡 2) γ :=
  ⟨fun i => Subsingleton.elim 0 i ▸ h, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- Value. Two curves of the first two systems that cross once in the positive sense pair their
cotraces: the closed geodesics of slopes `0` and `∞` on the torus. -/
theorem torus : IsTrisectionBracket P Q R (Manifold.FlatTorus.orientation 2)
    (fun _ : Fin 1 => line 0 1 0) (fun _ : Fin 1 => line 0 0 1) (fun i : Fin 0 => i.elim0)
    (P (cotrace k A) (cotrace k B)) := by
  have h0 : (0 : ℝ) ∈ Ico 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos⟩
  have he : line 0 1 0 (Circle.exp 0) = line 0 0 1 (Circle.exp 0) :=
    line_exp_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩
  refine ⟨isMulticurve_single (isSmoothEmbedding_line isCoprime_one_left),
    isMulticurve_single (isSmoothEmbedding_line isCoprime_one_right),
    ⟨fun i => i.elim0, fun i => i.elim0⟩, 1, 0, 0,
    ⟨fun _ => [Sum.inl 0], fun _ => [Sum.inl 0], fun i => i.elim0, fun _ => 1, fun i => i.elim0,
      fun i => i.elim0⟩,
    ⟨⟨by simp [Fin.forall_fin_one], by simp [Fin.forall_fin_one], by simp⟩, fun _ => 0, fun _ => 0,
      fun _ => 0,
      ⟨fun _ => h0, fun _ => List.pairwise_singleton _ _⟩,
      ⟨fun _ => h0, fun _ => List.pairwise_singleton _ _⟩, ⟨fun _ => h0, fun i => i.elim0⟩,
      fun i j => ⟨fun _ _ _ _ _ => isCrossing_line he (by simp), fun _ _ s hs t ht h => ?_⟩,
      fun _ j => j.elim0, fun i => i.elim0⟩, ?_⟩
  · have hp : ∀ {x : ℝ} {m : ℤ}, x ∈ Ico 0 (2 * π) → x = m * (2 * π) → 0 = x := fun hx hm =>
      (Trisection.TorusCurves.exp_eq_one_of_mem hx (Circle.exp_eq_one.2 ⟨_, hm⟩)).symm
    obtain ⟨⟨m, hm⟩, n, hn⟩ := line_exp_eq_iff.1 h
    have hpi := Real.pi_pos
    simp at hm hn
    refine ⟨0, by simp, by simp, hp (m := m) hs ?_, hp (m := -n) ht ?_⟩
    · rw [← hm]
      field_simp
    · push_cast
      field_simp at hn ⊢
      linarith
  · simp only [HandleCalculus.TripleCode.value, HandleCalculus.curvesValue, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, Sum.elim_inl, Fin.prod_univ_one]
    rw [← (Equiv.funUnique (Fin 1) (Fin (Module.finrank k A))).symm.sum_comp]
    have h := congrArg (fun x => P x (cotrace k B)) ((Module.finBasis k A).sum_repr (cotrace k A))
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
    simp [Trisection.Code.signMap, h]

/-- Non-example. Curves of different systems that touch have no bracket. -/
theorem not_tangent {κ : Fin gC → Circle → Manifold.FlatTorus 2} :
    ¬ IsTrisectionBracket P Q R (Manifold.FlatTorus.orientation 2)
      (Trisection.TorusCurves.curves Trisection.TorusCurves.tangent π 0)
      (Trisection.TorusCurves.curves Trisection.TorusCurves.tangent π 1) κ z := by
  rintro ⟨-, -, -, _, _, _, L, ⟨-, pA, pB, -, -, -, -, hab, -⟩, -⟩
  have h0 : (0 : ℝ) ∈ Ico 0 (2 * π) := ⟨le_rfl, Real.two_pi_pos⟩
  have he := (Trisection.TorusCurves.curves_eq_iff Trisection.TorusCurves.tangent π 0 0
    (Circle.exp 0) (Circle.exp 0)).1.2 ⟨Circle.exp_zero, Circle.exp_zero⟩
  obtain ⟨x, hx, hx', h1, h2⟩ := (hab 0 0).2 0 0 0 h0 0 h0 he
  have hc := (hab 0 0).1 0 0 x hx hx'
  rw [h1, h2] at hc
  obtain ⟨e, h⟩ := Trisection.TorusCurves.exists_basis
    (Trisection.TorusCurves.curves Trisection.TorusCurves.tangent π 0 0 (Circle.exp 0))
  have hv : Trisection.velocity
        (Trisection.TorusCurves.curves Trisection.TorusCurves.tangent π 1 0) 0 =
      Trisection.velocity
        (Trisection.TorusCurves.curves Trisection.TorusCurves.tangent π 0 0) 0 := by
    refine (Trisection.TorusCurves.mfderiv_curves _ _ 1 0 0).trans
      (Eq.trans ?_ (Trisection.TorusCurves.mfderiv_curves _ _ 0 0 0).symm)
    simp [Trisection.TorusCurves.vel, Trisection.TorusCurves.dir, Trisection.TorusCurves.angles,
      Trisection.TorusCurves.tangent, Real.deriv_sin]
    rfl
  have hd := hc.2 e h
  rw [hv, AlternatingMap.map_eq_zero_of_eq e.det _
    (i := (finCongr finrank_euclideanSpace_fin).symm 0)
    (j := (finCongr finrank_euclideanSpace_fin).symm 1) (by simp) (by simp), mul_zero] at hd
  exact hd.false

/-- Non-example. Curves of one system that cross have no bracket. -/
theorem not_crossing {β : Fin gB → Circle → Manifold.FlatTorus 2}
    {κ : Fin gC → Circle → Manifold.FlatTorus 2} :
    ¬ IsTrisectionBracket P Q R (Manifold.FlatTorus.orientation 2) ![line 0 1 0, line 0 0 1]
      β κ z :=
  fun h => disjoint_left.1 (h.1.2 (i := 0) (j := 1) (by decide)) ⟨Circle.exp 0, rfl⟩
    ⟨Circle.exp 0, line_exp_eq_iff.2 ⟨⟨0, by simp⟩, 0, by simp⟩⟩

end

end Published3.TrisectionBracketSanity
