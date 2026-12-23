/-
Tests for the left side of a curve in an oriented surface.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Manifold.FrameBundle
import Canon.Manifold.Orientation.Euclidean
import Canon.Published2.CurveSide
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for the left side of a curve

* The criterion by a determinant, in a positive basis of the tangent plane.
* In the plane: the value for every curve, and the counterclockwise circle, whose left side is the
  inner one.
* Non-examples: the multiples of the velocity; the negative of a vector that points to the left.
* At a point where the velocity does not vanish every tangent vector points to the left, or to the
  right, or is a multiple of the velocity.
* Reversing the orientation of the surface or the direction of the curve exchanges left and right;
  other changes of the parameter do not matter.
* A map that preserves orientation carries the left side to the left side.
* Links with the positive frames of the oriented frame bundle and with the sign of a crossing.
-/

namespace Published2.CurveSideSanity

open CurveSide Module
open scoped Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- Property. With respect to a positive basis of the tangent plane, a vector points to the left
exactly when the determinant of the velocity and the vector is positive. -/
theorem pointsLeft_iff_det (o : Manifold.Orientation I S) (γ : ℝ → S) (t : ℝ)
    (v : TangentSpace I (γ t)) (h : 2 = finrank ℝ E) (e : Basis (Fin 2) ℝ (TangentSpace I (γ t)))
    (he : (e.reindex (finCongr h)).orientation = o.toFun (γ t)) :
    PointsLeft o γ t v ↔ 0 < e.det ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ), v] := by
  constructor
  · rintro ⟨_, b, hb, h0, h1⟩
    have h2 : e.orientation = b.orientation := by
      have := hb.trans he.symm
      rw [Basis.orientation_reindex, Basis.orientation_reindex] at this
      exact ((_root_.Orientation.reindex ℝ _ (finCongr h)).injective this).symm
    rw [Basis.orientation_eq_iff_det_pos] at h2
    have h3 : (![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ), v] : Fin 2 → TangentSpace I (γ t)) = b := by
      funext i
      fin_cases i
      · exact h0.symm
      · exact h1.symm
    rw [h3]
    exact h2
  · intro hd
    obtain ⟨hl, hs⟩ := (Module.Basis.is_basis_iff_det e).2 (isUnit_iff_ne_zero.2 hd.ne')
    refine ⟨h, Basis.mk hl hs.ge, ?_, ?_, ?_⟩
    · rw [← he, Basis.orientation_reindex, Basis.orientation_reindex]
      congr 1
      refine ((Basis.orientation_eq_iff_det_pos e _).2 ?_).symm
      rw [Basis.coe_mk]
      exact hd
    · rw [Basis.mk_apply]; rfl
    · rw [Basis.mk_apply]; rfl

/-- The determinant of a pair of vectors in the coordinates of a basis. -/
theorem det_pair {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin 2) ℝ V) (u v : V) :
    e.det ![u, v] = e.repr u 0 * e.repr v 1 - e.repr v 0 * e.repr u 1 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]

/-- The determinant of a pair of vectors is linear in the first one. -/
theorem det_smul_left {V : Type*} [AddCommGroup V] [Module ℝ V] (e : Basis (Fin 2) ℝ V) (c : ℝ)
    (u v : V) : e.det ![c • u, v] = c * e.det ![u, v] := by
  rw [det_pair, det_pair, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- Every orientation of a surface is given at a point by a basis of the tangent plane. -/
theorem exists_positive_basis (o : Manifold.Orientation I S) (x : S) (h : 2 = finrank ℝ E) :
    ∃ e : Basis (Fin 2) ℝ (TangentSpace I x), (e.reindex (finCongr h)).orientation = o.toFun x := by
  have hE : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  have hT : FiniteDimensional ℝ (TangentSpace I x) := hE
  have hr : Fintype.card (Fin 2) = finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    exact h
  refine ⟨_root_.Orientation.someBasis
    (_root_.Orientation.reindex ℝ _ (finCongr h.symm) (o.toFun x)) hr, ?_⟩
  rw [Basis.orientation_reindex, _root_.Orientation.someBasis_orientation]
  exact (_root_.Orientation.reindex ℝ (TangentSpace I x) (finCongr h)).apply_symm_apply _

theorem PointsLeft.neg {o : Manifold.Orientation I S} {γ : ℝ → S} {t : ℝ}
    {v : TangentSpace I (γ t)} (h : PointsLeft o γ t v) : PointsLeft (-o) γ t (-v) := by
  obtain ⟨h, b, hb, h0, h1⟩ := h
  refine ⟨h, b.unitsSMul (Function.update 1 1 (-1)), ?_, ?_, ?_⟩
  · rw [Basis.orientation_reindex, Basis.orientation_neg_single, _root_.Orientation.reindex_neg,
      ← Basis.orientation_reindex, hb]
    rfl
  · rw [Basis.unitsSMul_apply, Function.update_of_ne (by decide), Pi.one_apply, one_smul, h0]
  · rw [Basis.unitsSMul_apply, Function.update_self, h1, Units.neg_smul, one_smul]

/-- Property. For the opposite orientation of the surface left and right are exchanged. -/
theorem pointsLeft_neg_iff (o : Manifold.Orientation I S) (γ : ℝ → S) (t : ℝ)
    (v : TangentSpace I (γ t)) : PointsLeft (-o) γ t v ↔ PointsLeft o γ t (-v) := by
  constructor
  · intro h
    have := PointsLeft.neg h
    rwa [Manifold.Orientation.neg_neg] at this
  · intro h
    have := PointsLeft.neg h
    rwa [neg_neg] at this

/-- Non-example. A direction along the curve, forwards or backwards, does not point to the left, and
neither does the zero vector. -/
theorem not_pointsLeft_smul_velocity (o : Manifold.Orientation I S) (γ : ℝ → S) (t c : ℝ) :
    ¬ PointsLeft o γ t (c • mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
  rintro ⟨h, b, -, h0, h1⟩
  have h2 := congrArg (fun w => b.repr w 1) (h1.trans (congrArg (c • ·) h0.symm))
  simp at h2

/-- Property. A vector and its negative do not both point to the left. -/
theorem PointsLeft.not_neg {o : Manifold.Orientation I S} {γ : ℝ → S} {t : ℝ}
    {v : TangentSpace I (γ t)} (hv : PointsLeft o γ t v) : ¬ PointsLeft o γ t (-v) := by
  have hE := hv.1
  obtain ⟨e, he⟩ := exists_positive_basis o (γ t) hE
  intro h
  rw [pointsLeft_iff_det o γ t _ hE e he, det_pair] at hv h
  simp only [map_neg, Finsupp.neg_apply] at h
  linarith

/-- Property. At a point where the velocity of a curve in an oriented surface does not vanish, every
tangent vector points to the left, or its negative does, or it is a multiple of the velocity. -/
theorem pointsLeft_or (o : Manifold.Orientation I S) (γ : ℝ → S) (t : ℝ) (h : finrank ℝ E = 2)
    (hγ : mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ≠ 0) (v : TangentSpace I (γ t)) :
    PointsLeft o γ t v ∨ PointsLeft o γ t (-v) ∨
      ∃ c : ℝ, v = c • mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  obtain ⟨e, he⟩ := exists_positive_basis o (γ t) h.symm
  rw [pointsLeft_iff_det o γ t _ h.symm e he, pointsLeft_iff_det o γ t _ h.symm e he]
  rcases lt_trichotomy 0 (e.det ![mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ), v]) with h1 | h1 | h1
  · exact Or.inl h1
  · refine Or.inr (Or.inr ?_)
    rw [det_pair] at h1
    by_cases h0 : e.repr (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) 0 = 0
    · have h2 : e.repr (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) 1 ≠ 0 := by
        intro h2
        refine hγ (e.ext_elem fun i => ?_)
        fin_cases i
        · simpa using h0
        · simpa using h2
      refine ⟨e.repr v 1 / e.repr (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) 1, e.ext_elem fun i => ?_⟩
      fin_cases i
      · have h3 : e.repr v 0 = 0 := by simpa [h0, h2] using h1
        simp [h0, h3]
      · simp [h2]
    · refine ⟨e.repr v 0 / e.repr (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) 0, e.ext_elem fun i => ?_⟩
      fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
        field_simp
        linarith
  · refine Or.inr (Or.inl ?_)
    rw [det_pair] at h1 ⊢
    simp only [map_neg, Finsupp.neg_apply]
    linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' 1 S']

/-- A linear isomorphism of planes carries an orientation given by a basis to the orientation given
by the image of the basis. -/
theorem orientation_reindex_map_iff {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (A : V ≃ₗ[ℝ] W) {n m : ℕ} (h : 2 = n) (h' : 2 = m) (hnm : n = m)
    (b : Basis (Fin 2) ℝ V) (x : _root_.Orientation ℝ V (Fin n)) :
    ((b.map A).reindex (finCongr h')).orientation =
        _root_.Orientation.reindex ℝ W (finCongr hnm) (_root_.Orientation.map (Fin n) A x) ↔
      (b.reindex (finCongr h)).orientation = x := by
  subst h
  subst h'
  rw [Basis.orientation_reindex, Basis.orientation_reindex, Basis.orientation_map]
  simp

/-- Property. A map of surfaces that preserves orientation at a point of a curve carries the vectors
that point to the left of the curve to those that point to the left of its image. -/
theorem pointsLeft_comp_iff {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}
    {f : S → S'} {γ : ℝ → S} {t : ℝ} (hf : MDifferentiableAt I I' f (γ t))
    (ho : o.PreservesAt o' f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (v : TangentSpace I (γ t)) :
    PointsLeft o' (f ∘ γ) t (mfderiv I I' f (γ t) v) ↔ PointsLeft o γ t v := by
  obtain ⟨A, hA, hA'⟩ := ho
  have hd : mfderiv 𝓘(ℝ, ℝ) I' (f ∘ γ) t (1 : ℝ) = A (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
    rw [hA, mfderiv_comp t hf hγ]
    rfl
  constructor
  · rintro ⟨h, b, hb, h0, h1⟩
    have h2 : 2 = finrank ℝ E := h.trans A.finrank_eq.symm
    have h3 : (b.map A.symm).map A = b :=
      Basis.eq_of_apply_eq fun i => A.apply_symm_apply (b i)
    refine ⟨h2, b.map A.symm, (orientation_reindex_map_iff A h2 h A.finrank_eq _ _).1
      (Eq.trans ?_ hA'.symm), ?_, ?_⟩
    · rw [h3]
      exact hb
    · rw [Basis.map_apply, h0, hd]
      exact A.symm_apply_apply _
    · rw [Basis.map_apply, h1, ← hA]
      exact A.symm_apply_apply _
  · rintro ⟨h, b, hb, h0, h1⟩
    have h2 : 2 = finrank ℝ E' := h.trans A.finrank_eq
    refine ⟨h2, b.map A, ((orientation_reindex_map_iff A h h2 A.finrank_eq b _).2 hb).trans hA', ?_, ?_⟩
    · rw [Basis.map_apply, h0]
      exact hd.symm
    · rw [Basis.map_apply, h1, hA]

omit [IsManifold I 1 S] in
/-- The velocity of a curve with changed parameter. -/
theorem mfderiv_comp_one {γ : ℝ → S} {φ : ℝ → ℝ} {t c : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)) (hφ : HasDerivAt φ c t) :
    mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (1 : ℝ) := by
  have h1 := hγ.hasMFDerivAt.comp t hφ.hasFDerivAt.hasMFDerivAt
  rw [h1.mfderiv]
  refine Eq.trans ?_ (map_smul (mfderiv 𝓘(ℝ, ℝ) I γ (φ t)) c (1 : ℝ))
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) I γ (φ t))
    ((ContinuousLinearMap.toSpanSingleton_apply_one ℝ c).trans (mul_one c).symm)

/-- Property. Only the direction of a curve matters: a change of the parameter with positive
derivative keeps the left side. -/
theorem pointsLeft_comp_of_pos {o : Manifold.Orientation I S} {γ : ℝ → S} {φ : ℝ → ℝ} {t c : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)) (hφ : HasDerivAt φ c t) (hc : 0 < c)
    (v : TangentSpace I (γ (φ t))) : PointsLeft o (γ ∘ φ) t v ↔ PointsLeft o γ (φ t) v := by
  by_cases h : 2 = finrank ℝ E
  · obtain ⟨e, he⟩ := exists_positive_basis o (γ (φ t)) h
    rw [pointsLeft_iff_det o γ (φ t) v h e he]
    refine (pointsLeft_iff_det o (γ ∘ φ) t v h e he).trans ?_
    rw [mfderiv_comp_one hγ hφ]
    exact (iff_of_eq (congrArg (0 < ·) (det_smul_left e c _ v))).trans (mul_pos_iff_of_pos_left hc)
  · exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h'.1 h⟩

/-- Property. A change of the parameter with negative derivative exchanges left and right. -/
theorem pointsLeft_comp_of_neg {o : Manifold.Orientation I S} {γ : ℝ → S} {φ : ℝ → ℝ} {t c : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)) (hφ : HasDerivAt φ c t) (hc : c < 0)
    (v : TangentSpace I (γ (φ t))) : PointsLeft o (γ ∘ φ) t v ↔ PointsLeft o γ (φ t) (-v) := by
  by_cases h : 2 = finrank ℝ E
  · obtain ⟨e, he⟩ := exists_positive_basis o (γ (φ t)) h
    rw [pointsLeft_iff_det o γ (φ t) (-v) h e he]
    refine (pointsLeft_iff_det o (γ ∘ φ) t v h e he).trans ?_
    rw [mfderiv_comp_one hγ hφ]
    refine (iff_of_eq (congrArg (0 < ·) ((det_smul_left e c _ v).trans ?_))).trans
      (mul_pos_iff_of_pos_left (neg_pos.2 hc))
    rw [det_pair, det_pair, map_neg, Finsupp.neg_apply, Finsupp.neg_apply]
    ring
  · exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h'.1 h⟩

/-- Link. In a surface a vector points to the left exactly when the velocity of the curve and the
vector form a positively oriented frame in the sense of the oriented frame bundle. -/
theorem pointsLeft_iff_isOrientedFrame (o : Manifold.Orientation I S) (γ : ℝ → S) (t : ℝ)
    (v : TangentSpace I (γ t)) (h : finrank ℝ E = 2) :
    PointsLeft o γ t v ↔ Manifold.IsOrientedFrame o (γ t, fun i =>
      if (i : ℕ) = 0 then ⟨γ t, mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)⟩ else ⟨γ t, v⟩) := by
  constructor
  · rintro ⟨h, b, hb, h0, h1⟩
    refine ⟨b.reindex (finCongr h), hb, fun i => ?_⟩
    obtain ⟨j, rfl⟩ := (finCongr h).surjective i
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    fin_cases j
    · exact congrArg (Bundle.TotalSpace.mk (γ t)) h0.symm
    · exact congrArg (Bundle.TotalSpace.mk (γ t)) h1.symm
  · rintro ⟨b, hb, hv⟩
    refine ⟨h.symm, b.reindex (finCongr h), ?_, ?_, ?_⟩
    · rw [← hb]
      congr 1
      exact Basis.eq_of_apply_eq fun i => by simp
    · rw [Basis.reindex_apply]
      exact congrArg (fun p : TangentBundle I S => (show E from p.2)) (hv (finCongr h.symm 0)).symm
    · rw [Basis.reindex_apply]
      exact congrArg (fun p : TangentBundle I S => (show E from p.2)) (hv (finCongr h.symm 1)).symm

/-- The orientation of the real line by the direction of increasing numbers. -/
noncomputable def realLine : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation

/-- Link. Two curves cross with sign `1` exactly when the second one points to the left of the first
one at the crossing. -/
theorem intersectionSign_eq_one_iff [FiniteDimensional ℝ E] (o : Manifold.Orientation I S)
    (h2 : finrank ℝ E = 2) (γ δ : ℝ → S) (t s : ℝ) (h : γ t = δ s) :
    Manifold.intersectionSign realLine realLine o γ δ t s = 1 ↔
      PointsLeft o γ t (show E from mfderiv 𝓘(ℝ, ℝ) I δ s (1 : ℝ)) := by
  set L : ℝ × ℝ →ₗ[ℝ] E := Manifold.sumDeriv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) I γ δ t s with hL
  have hL0 : L (1, 0) = (show E from mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
    rw [hL]
    exact (congrArg _ (map_zero (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I δ s))).trans (add_zero _)
  have hL1 : L (0, 1) = (show E from mfderiv 𝓘(ℝ, ℝ) I δ s (1 : ℝ)) := by
    rw [hL]
    exact (congrArg (· + _) (map_zero (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ) I γ t))).trans
      (zero_add _)
  have hr : 2 = finrank ℝ (ℝ × ℝ) := by simp
  by_cases hb : Function.Bijective L
  · have key := (orientation_reindex_map_iff (LinearEquiv.ofBijective L hb) hr h2.symm
      (LinearEquiv.ofBijective L hb).finrank_eq (Basis.finTwoProd ℝ) _).2
      (_root_.Orientation.prod_singleton_orientation (R := ℝ)).symm
    have hs : Manifold.intersectionSign realLine realLine o γ δ t s = 1 ↔
        (((Basis.finTwoProd ℝ).map (LinearEquiv.ofBijective L hb)).reindex
          (finCongr h2.symm)).orientation = (show _ from o.toFun (γ t)) := by
      rw [key]
      unfold Manifold.intersectionSign
      rw [dif_pos ⟨h, hb⟩]
      split_ifs with h3
      · exact ⟨fun _ => h3, fun _ => rfl⟩
      · exact ⟨fun h4 => absurd h4 (by decide), fun h4 => absurd h4 h3⟩
    have hb0 : ((Basis.finTwoProd ℝ).map (LinearEquiv.ofBijective L hb)) 0 = L (1, 0) := by
      rw [Basis.map_apply, Basis.finTwoProd_zero]
      rfl
    have hb1 : ((Basis.finTwoProd ℝ).map (LinearEquiv.ofBijective L hb)) 1 = L (0, 1) := by
      rw [Basis.map_apply, Basis.finTwoProd_one]
      rfl
    rw [hs]
    constructor
    · intro h3
      exact ⟨h2.symm, (Basis.finTwoProd ℝ).map (LinearEquiv.ofBijective L hb), h3,
        hb0.trans hL0, hb1.trans hL1⟩
    · rintro ⟨h3, b, h4, h5, h6⟩
      have h7 : (Basis.finTwoProd ℝ).map (LinearEquiv.ofBijective L hb) = b := by
        refine Basis.eq_of_apply_eq fun i => ?_
        fin_cases i
        · exact (hb0.trans hL0).trans h5.symm
        · exact (hb1.trans hL1).trans h6.symm
      rw [h7]
      exact h4
  · rw [Manifold.intersectionSign_of_not_bijective hb]
    refine ⟨fun h3 => absurd h3 (by decide), fun ⟨_, b, _, h5, h6⟩ => absurd ?_ hb⟩
    let b' : Basis (Fin 2) ℝ E := b
    have h7 : L = ((Basis.finTwoProd ℝ).equiv b' (Equiv.refl _) : ℝ × ℝ →ₗ[ℝ] E) := by
      refine (Basis.finTwoProd ℝ).ext fun i => ?_
      rw [LinearEquiv.coe_coe, Basis.equiv_apply]
      fin_cases i
      · exact (congrArg L (Basis.finTwoProd_zero ℝ)).trans (hL0.trans h5.symm)
      · exact (congrArg L (Basis.finTwoProd_one ℝ)).trans (hL1.trans h6.symm)
    rw [h7]
    exact LinearEquiv.bijective _

end General

/-- Value. In the plane with its standard orientation the vector `v` points to the left of the curve
`γ` at time `t` exactly when the determinant of `γ'(t)` and `v` is positive. -/
theorem pointsLeft_plane_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    PointsLeft (Manifold.Orientation.euclidean 2) γ t v ↔
      0 < deriv γ t 0 * v 1 - v 0 * deriv γ t 1 := by
  refine (pointsLeft_iff_det (Manifold.Orientation.euclidean 2) γ t v
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Basis.orientation_reindex _ _)).trans ?_
  rw [mfderiv_eq_fderiv]
  exact (det_pair (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (deriv γ t) v).symm ▸ Iff.rfl

/-- Example. Along the counterclockwise unit circle the vectors that point to the left are those
that point into the disc: they have negative inner product with the outer normal. -/
theorem pointsLeft_circle_iff (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    PointsLeft (Manifold.Orientation.euclidean 2) (fun s => !₂[Real.cos s, Real.sin s]) t v ↔
      v 0 * Real.cos t + v 1 * Real.sin t < 0 := by
  have h : HasDerivAt (fun s : ℝ => (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)))
      !₂[-Real.sin t, Real.cos t] t := by
    have hd : HasDerivAt (fun s => ![Real.cos s, Real.sin s]) ![-Real.sin t, Real.cos t] t :=
      hasDerivAt_pi.2 fun i => by
        fin_cases i
        exacts [Real.hasDerivAt_cos t, Real.hasDerivAt_sin t]
    exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd
  rw [pointsLeft_plane_iff, h.deriv]
  constructor <;> intro h <;> simp at h ⊢ <;> linarith

end Published2.CurveSideSanity
