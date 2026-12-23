/-
Tests for stable points of the framed representation space.
-/
import Canon.QuantumGroup.QuantumQuiver.Stability
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Tests for `θ`-stability

For an arrow between lines and `θ = (1, -1)` a point is stable exactly when the arrow is not
zero, for `θ = (-1, 1)` exactly when the reverse is not zero, and such points exist; a loop on a
line is always stable at `θ = 0` and never at `θ ≠ 0`; the zero representation and a sum of two
lines are not stable; a loop on a plane is stable at `θ = 0` when it is simple, and for every
quiver stable at `θ = 0` means simple.  Two arrows from a line to a plane, onto its two axes, are
stable at `θ = (2, -1)`, where `θ · d = 0` although the weights do not add up to zero.  Two arrows
that carry a plane to a line are not stable at `θ = (2, -3)`, where only the dimensions show it.
-/

noncomputable section

namespace QuantumGroup.StabilitySanity

open SourceTargetQuiver

/-- A subspace of a line is zero or everything. -/
theorem line_subspace (U : Submodule ℂ (Fin 1 → ℂ)) : U = ⊥ ∨ U = ⊤ := by
  have h := Submodule.finrank_le U
  rw [Module.finrank_fin_fun] at h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · exact Or.inl (Submodule.finrank_eq_zero.1 h)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (by rw [h, Module.finrank_fin_fun]))

/-- For `θ = (1, -1)` an arrow between lines is stable exactly when it is not zero. -/
theorem arrow_stable_iff (x : FramedCoordinateRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ) :
    FramedCoordinateRing.IsStablePoint (![1, -1] : Fin 2 → ℤ) x ↔
      x (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0) ≠ 0 := by
  constructor
  · rintro ⟨-, -, h⟩ h0
    have h' := h (fun v => if v = (0 : Fin 2) then ⊤ else ⊥) ?_ ⟨(0 : Fin 2), by simp⟩
      ⟨(1 : Fin 2), by simp⟩
    · simp [Fin.sum_univ_two] at h'
    · rintro (a | a) u hu <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
      · simp only [Sum.elim_inl, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
          Submodule.mem_bot]
        funext j
        obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
        simp [Matrix.vecMul, dotProduct, h0]
      · simp
  · intro h0
    refine ⟨by simp [Fin.sum_univ_two], ⟨(0 : Fin 2), one_ne_zero⟩, fun U hU hb ht => ?_⟩
    have hx : U (0 : Fin 2) = ⊤ → U (1 : Fin 2) = ⊤ := fun hs => by
      rcases line_subspace (U (1 : Fin 2)) with h1 | h1
      · exfalso
        have h2 := hU (.inl (0 : Fin 1)) (fun _ => 1) (by simp [hs])
        simp only [Sum.elim_inl] at h2
        rw [h1, Submodule.mem_bot] at h2
        have h3 := congrFun h2 (0 : Fin 1)
        simp [Matrix.vecMul, dotProduct, h0] at h3
      · exact h1
    rcases line_subspace (U (0 : Fin 2)) with h | h <;>
      rcases line_subspace (U (1 : Fin 2)) with h' | h'
    · obtain ⟨v, hv⟩ := hb
      fin_cases v
      · exact absurd h hv
      · exact absurd h' hv
    · have e0 : Module.finrank ℂ (U (0 : Fin 2)) = 0 := Submodule.finrank_eq_zero.2 h
      have e1 : Module.finrank ℂ (U (1 : Fin 2)) = 1 := by
        rw [h', finrank_top, Module.finrank_fin_fun]
      simp [Fin.sum_univ_two, e0, e1]
    · exact absurd ((hx h).symm.trans h') top_ne_bot
    · obtain ⟨v, hv⟩ := ht
      fin_cases v
      · exact absurd h hv
      · exact absurd h' hv

/-- For `θ = (-1, 1)` an arrow between lines is stable only when its reverse is not zero. -/
theorem arrow_opposite (x : FramedCoordinateRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ) :
    FramedCoordinateRing.IsStablePoint (![-1, 1] : Fin 2 → ℤ) x →
      x (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) ≠ 0 := by
  rintro ⟨-, -, h⟩ h0
  have h' := h (fun v => if v = (1 : Fin 2) then ⊤ else ⊥) ?_ ⟨(1 : Fin 2), by simp⟩
    ⟨(0 : Fin 2), by simp⟩
  · simp [Fin.sum_univ_two] at h'
  · rintro (a | a) u hu <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
    · simp
    · simp only [Sum.elim_inr, zero_ne_one, ↓reduceIte, Submodule.mem_bot]
      funext j
      obtain rfl : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j 0
      simp [Matrix.vecMul, dotProduct, h0]

/-- For `θ = (-1, 1)` an arrow between lines whose reverse is not zero is stable: the
subrepresentations are those of the doubled quiver. -/
theorem arrow_opposite_stable (x : FramedCoordinateRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ)
    (h0 : x (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) ≠ 0) :
    FramedCoordinateRing.IsStablePoint (![-1, 1] : Fin 2 → ℤ) x := by
  refine ⟨by simp [Fin.sum_univ_two], ⟨(0 : Fin 2), one_ne_zero⟩, fun U hU hb ht => ?_⟩
  have hx : U (1 : Fin 2) = ⊤ → U (0 : Fin 2) = ⊤ := fun hs => by
    rcases line_subspace (U (0 : Fin 2)) with h1 | h1
    · exfalso
      have h2 := hU (.inr (0 : Fin 1)) (fun _ => 1) (by simp [hs])
      simp only [Sum.elim_inr] at h2
      rw [h1, Submodule.mem_bot] at h2
      have h3 := congrFun h2 (0 : Fin 1)
      simp [Matrix.vecMul, dotProduct, h0] at h3
    · exact h1
  rcases line_subspace (U (0 : Fin 2)) with h | h <;>
    rcases line_subspace (U (1 : Fin 2)) with h' | h'
  · obtain ⟨v, hv⟩ := hb
    fin_cases v
    · exact absurd h hv
    · exact absurd h' hv
  · exact absurd ((hx h').symm.trans h) top_ne_bot
  · have e0 : Module.finrank ℂ (U (1 : Fin 2)) = 0 := Submodule.finrank_eq_zero.2 h'
    have e1 : Module.finrank ℂ (U (0 : Fin 2)) = 1 := by
      rw [h, finrank_top, Module.finrank_fin_fun]
    simp [Fin.sum_univ_two, e0, e1]
  · obtain ⟨v, hv⟩ := ht
    fin_cases v
    · exact absurd h hv
    · exact absurd h' hv

/-- The point `x = a`, `∂ = b` of an arrow between lines, for `1 + a b ≠ 0`. -/
theorem exists_arrow_point (a b : ℂ) (h : 1 + a * b ≠ 0) :
    ∃ x : FramedCoordinateRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ,
      x (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inl 0) 0 0) = a ∧
        x (FramedCoordinateRing.gen ℂ oneArrow (fun _ => 1) (.inr 0) 0 0) = b := by
  let f : MvPolynomial (oneArrow.Entry fun _ => 1) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval fun g => Sum.elim (fun _ => a) (fun _ => b) g.1
  have hu : IsUnit (f (framedDeterminant ℂ oneArrow fun _ => 1)) := by
    have hne : ¬ oneArrow.s 0 = oneArrow.t 0 := by simp
    simp [f, framedDeterminant, sourceFactor, targetFactor, Matrix.det_fin_one, Matrix.mul_apply,
      mul_comm b a, h]
  have hlift : ∀ y : Submonoid.powers (framedDeterminant ℂ oneArrow fun _ => 1), IsUnit (f y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact hu.pow n
  let L := Localization.Away (framedDeterminant ℂ oneArrow fun _ => 1)
  let ψ : L →ₐ[ℂ] ℂ := IsLocalization.liftAlgHom hlift
  have hψ : ∀ p, ψ (algebraMap _ L p) = f p := fun p => IsLocalization.lift_eq _ _
  refine ⟨ψ, (hψ _).trans ?_, (hψ _).trans ?_⟩ <;> simp [f]

/-- There are stable points for `θ = (-1, 1)`: reverse arrow one, arrow zero. -/
theorem exists_stable_opposite :
    ∃ x : FramedCoordinateRing ℂ oneArrow (fun _ => 1) →ₐ[ℂ] ℂ,
      FramedCoordinateRing.IsStablePoint (![-1, 1] : Fin 2 → ℤ) x := by
  obtain ⟨x, -, hb⟩ := exists_arrow_point 0 1 (by simp)
  exact ⟨x, arrow_opposite_stable x (by simp [hb])⟩

/-- A loop on a line is stable at `θ = 0`, and at no other `θ`. -/
theorem loop_stable_iff (θ : Fin 1 → ℤ)
    (x : FramedCoordinateRing ℂ oneLoop (fun _ => 1) →ₐ[ℂ] ℂ) :
    FramedCoordinateRing.IsStablePoint θ x ↔ θ 0 = 0 := by
  constructor
  · rintro ⟨h, -, -⟩
    simpa using h
  · intro h
    refine ⟨by simp [h], ⟨(0 : Fin 1), one_ne_zero⟩, fun U _ hb ht => ?_⟩
    obtain ⟨v, hv⟩ := hb
    obtain ⟨w, hw⟩ := ht
    obtain rfl : v = w := @Subsingleton.elim (Fin 1) _ v w
    rcases line_subspace (U v) with h | h
    · exact absurd h hv
    · exact absurd h hw

/-- The zero-dimensional representation is not stable. -/
theorem zero_not_stable (x : FramedCoordinateRing ℂ oneLoop (fun _ => 0) →ₐ[ℂ] ℂ) :
    ¬ FramedCoordinateRing.IsStablePoint (0 : Fin 1 → ℤ) x := by
  rintro ⟨-, ⟨v, hv⟩, -⟩
  exact hv rfl

/-- For `θ = 0` stable means simple: a loop on a plane given by an exchange and a diagonal matrix
with two eigenvalues is stable, two diagonal matrices are not. -/
theorem loop_plane_stable (x : FramedCoordinateRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ)
    (hD : (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inr 0)).map x =
      (Matrix.diagonal ![(1 : ℂ), 2] : Matrix (Fin 2) (Fin 2) ℂ)) :
    ((FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)).map x =
        (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) →
      FramedCoordinateRing.IsStablePoint (0 : Fin 1 → ℤ) x) ∧
    ((FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)).map x =
        (Matrix.diagonal ![(3 : ℂ), 4] : Matrix (Fin 2) (Fin 2) ℂ) →
      ¬ FramedCoordinateRing.IsStablePoint (0 : Fin 1 → ℤ) x) := by
  refine ⟨fun hA => ⟨by simp, ⟨(0 : Fin 1), two_ne_zero⟩, fun U hU hb ht => ?_⟩,
    fun hA hs => ?_⟩
  · obtain ⟨v, hv⟩ := hb
    obtain rfl : v = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ v 0
    obtain ⟨w, hw⟩ := ht
    obtain rfl : w = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ w 0
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hv
    have hswap : ∀ w ∈ U (0 : Fin 1), (![w 1, w 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) := fun w hw => by
      have h : _ ∈ U (0 : Fin 1) := hU (.inl 0) w hw
      rw [hA] at h
      convert h using 1
      funext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hsc : ∀ w ∈ U (0 : Fin 1), (![w 0, 2 * w 1] : Fin 2 → ℂ) ∈ U (0 : Fin 1) :=
        fun w hw => by
      have h : _ ∈ U (0 : Fin 1) := hU (.inr 0) w hw
      rw [hD] at h
      convert h using 1
      funext j; fin_cases j <;> simp [Matrix.vecMul_diagonal, mul_comm]
    have h2 : ∀ w ∈ U (0 : Fin 1), (![0, w 1] : Fin 2 → ℂ) ∈ U (0 : Fin 1) ∧
        (![w 0, 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) := fun w hw => by
      refine ⟨?_, ?_⟩
      · convert sub_mem (hsc w hw) hw using 1
        funext j; fin_cases j <;> simp [two_mul]
      · convert sub_mem (add_mem hw hw) (hsc w hw) using 1
        funext j; fin_cases j <;> simp [two_mul]
    have he : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ (![c, 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) ∨ u i = 0 := fun i => by
      by_cases hi : u i = 0
      · exact ⟨1, Or.inr hi⟩
      · refine ⟨u i, Or.inl ⟨hi, ?_⟩⟩
        fin_cases i
        · exact (h2 u hu).2
        · exact (h2 _ (hswap u hu)).2
    have h0 : (![1, 0] : Fin 2 → ℂ) ∈ U (0 : Fin 1) := by
      by_cases hi : u 0 = 0
      · obtain ⟨c, hc⟩ := he 1
        have h1 : u 1 ≠ 0 := fun h1 => hu0 (funext fun j => by fin_cases j <;> assumption)
        obtain ⟨hc0, hc⟩ := hc.resolve_right h1
        convert (U (0 : Fin 1)).smul_mem c⁻¹ hc using 1
        funext j; fin_cases j <;> simp [hc0]
      · obtain ⟨c, hc⟩ := he 0
        obtain ⟨hc0, hc⟩ := hc.resolve_right hi
        convert (U (0 : Fin 1)).smul_mem c⁻¹ hc using 1
        funext j; fin_cases j <;> simp [hc0]
    refine absurd (eq_top_iff.2 fun w _ => ?_) hw
    convert add_mem ((U (0 : Fin 1)).smul_mem (w 0) h0)
      ((U (0 : Fin 1)).smul_mem (w 1) (hswap _ h0)) using 1
    funext j; fin_cases j <;> simp
  · let e : Fin 2 → ℂ := ![1, 0]
    have h := hs.2.2 (fun _ => Submodule.span ℂ {e}) ?_
      ⟨(0 : Fin 1), Submodule.span_singleton_eq_bot.not.2 fun he =>
        one_ne_zero (congrFun he 0)⟩ ⟨(0 : Fin 1), fun ht => ?_⟩
    · simp at h
    · intro a u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [Matrix.smul_vecMul]
      refine Submodule.smul_mem _ c ?_
      rcases a with a | a <;> obtain rfl : a = (0 : Fin 1) := Subsingleton.elim _ _
      · rw [hA]
        refine Submodule.mem_span_singleton.2 ⟨3, ?_⟩
        funext j; fin_cases j <;> simp [e, Matrix.vecMul_diagonal]
      · rw [hD]
        refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
        funext j; fin_cases j <;> simp [e, Matrix.vecMul_diagonal]
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (ht ▸ Submodule.mem_top : (![0, 1] : Fin 2 → ℂ) ∈ Submodule.span ℂ {e})
      simpa [e] using congrFun hc 1

/-- Both points exist, so for a loop on a plane and `θ = 0` some points are stable and some are
not. -/
theorem exists_loop_plane :
    (∃ x : FramedCoordinateRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
      FramedCoordinateRing.IsStablePoint (0 : Fin 1 → ℤ) x) ∧
    ∃ x : FramedCoordinateRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
      ¬ FramedCoordinateRing.IsStablePoint (0 : Fin 1 → ℤ) x := by
  have key : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.det ≠ 0 →
      ∃ x : FramedCoordinateRing ℂ oneLoop (fun _ => 2) →ₐ[ℂ] ℂ,
        (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inl 0)).map x = A ∧
          (FramedCoordinateRing.gen ℂ oneLoop (fun _ => 2) (.inr 0)).map x =
            Matrix.diagonal ![1, 2] := by
    intro A hA
    let G : oneLoop.MatrixFamily (fun _ => 2) ℂ :=
      Sum.rec (fun _ => A) (fun _ => Matrix.diagonal ![1, 2])
    let f : MvPolynomial (oneLoop.Entry fun _ => 2) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval fun g => G g.1 g.2.1 g.2.2
    have hu : IsUnit (f (framedDeterminant ℂ oneLoop fun _ => 2)) := by
      simp [f, G, framedDeterminant, sourceFactor, targetFactor, Matrix.det_fin_two]
      rwa [Matrix.det_fin_two] at hA
    let L := Localization.Away (framedDeterminant ℂ oneLoop fun _ => 2)
    let ψ : L →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (S := L) _ (f := f) hu
    have hψ : ∀ p, ψ (algebraMap _ L p) = f p := fun p => IsLocalization.lift_eq _ _
    refine ⟨ψ, ?_, ?_⟩ <;> ext i j <;> refine (hψ _).trans ?_ <;> simp [f, G]
  obtain ⟨x, hA, hD⟩ := key !![0, 1; 1, 0] (by simp [Matrix.det_fin_two])
  obtain ⟨y, hA', hD'⟩ := key (Matrix.diagonal ![3, 4]) (by simp [Matrix.det_diagonal])
  exact ⟨⟨x, (loop_plane_stable x hD).1 hA⟩, y, (loop_plane_stable y hD').2 hA'⟩

/-- Two lines without arrows are not stable. -/
theorem sum_not_stable
    (x : FramedCoordinateRing ℂ ⟨Fin 2, PEmpty, PEmpty.elim, PEmpty.elim⟩ (fun _ => 1) →ₐ[ℂ] ℂ) :
    ¬ FramedCoordinateRing.IsStablePoint (0 : Fin 2 → ℤ) x := by
  rintro ⟨-, -, h⟩
  have h' := h (fun v => if v = (0 : Fin 2) then ⊤ else ⊥)
    (fun a => by rcases a with a | a <;> exact a.elim) ⟨(0 : Fin 2), by simp⟩
    ⟨(1 : Fin 2), by simp⟩
  simp at h'

/-- At `θ = 0` the stable points are the simple representations of the doubled quiver. -/
theorem stable_zero_iff {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
    {d : Q.I₀ → ℕ} (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    FramedCoordinateRing.IsStablePoint (0 : Q.I₀ → ℤ) x ↔ (∃ v, d v ≠ 0) ∧
      ∀ U : ∀ v, Submodule ℂ (Fin (d v) → ℂ),
        (∀ a, ∀ u ∈ U (Q.doubledSource a),
          Matrix.vecMul u ((FramedCoordinateRing.gen ℂ Q d a).map x) ∈ U (Q.doubledTarget a)) →
        (∀ v, U v = ⊥) ∨ ∀ v, U v = ⊤ := by
  constructor
  · rintro ⟨-, hd, h⟩
    refine ⟨hd, fun U hU => ?_⟩
    by_contra hc
    rw [not_or, not_forall, not_forall] at hc
    simpa using h U hU hc.1 hc.2
  · rintro ⟨hd, h⟩
    refine ⟨by simp, hd, fun U hU hb ht => ?_⟩
    rcases h U hU with h' | h'
    · exact absurd (h' hb.choose) hb.choose_spec
    · exact absurd (h' ht.choose) ht.choose_spec

/-- A representation of a quiver without loops is a point, with the reverse arrows zero. -/
theorem exists_point_of_representation {Q : SourceTargetQuiver} [DecidableEq Q.I₀] [Fintype Q.I₁]
    {d : Q.I₀ → ℕ} (hQ : ∀ e, Q.s e ≠ Q.t e)
    (A : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) ℂ) :
    ∃ x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ, ∀ e,
      (FramedCoordinateRing.gen ℂ Q d (.inl e)).map x = A e ∧
        (FramedCoordinateRing.gen ℂ Q d (.inr e)).map x = 0 := by
  let G : Q.MatrixFamily d ℂ := Sum.rec A fun _ => 0
  let f : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval fun g => G g.1 g.2.1 g.2.2
  have one : ∀ (a b : ℕ) (X : Matrix (Fin a) (Fin b) (MvPolynomial (Q.Entry d) ℂ))
      (D : Matrix (Fin b) (Fin a) (MvPolynomial (Q.Entry d) ℂ)), (∀ i j, f (D i j) = 0) →
      (f.mapMatrix (1 + (1 : ℂ) • (X * D))).det = 1 ∧
        (f.mapMatrix (1 + (1 : ℂ) • (D * X))).det = 1 := fun a b X D hD => by
    have h₁ : f.mapMatrix (X * D) = 0 := Matrix.ext fun i j => by
      simp [Matrix.mul_apply, hD]
    have h₂ : f.mapMatrix (D * X) = 0 := Matrix.ext fun i j => by
      simp [Matrix.mul_apply, hD]
    rw [one_smul, one_smul, map_add, map_add, h₁, h₂]
    simp
  have hf : f (framedDeterminant ℂ Q d) = 1 := by
    simp only [framedDeterminant, map_prod, map_mul, AlgHom.map_det]
    refine Finset.prod_eq_one fun e _ => ?_
    simp only [sourceFactor, targetFactor, dif_neg (hQ e)]
    exact (congrArg₂ (· * ·) (one _ _ _ _ fun _ _ => MvPolynomial.aeval_X _ _).1
      (one _ _ _ _ fun _ _ => MvPolynomial.aeval_X _ _).2).trans (mul_one 1)
  let L := Localization.Away (framedDeterminant ℂ Q d)
  let ψ : L →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom (S := L) _ (f := f) (hf ▸ isUnit_one)
  have hψ : ∀ p, ψ (algebraMap _ L p) = f p := fun p => IsLocalization.lift_eq _ _
  exact ⟨ψ, fun e => ⟨Matrix.ext fun i j => (hψ _).trans (MvPolynomial.aeval_X _ _),
    Matrix.ext fun i j => (hψ _).trans (MvPolynomial.aeval_X _ _)⟩⟩

/-- The Kronecker quiver: two arrows from one vertex to another. -/
abbrev kronecker : SourceTargetQuiver := ⟨Fin 2, Fin 2, fun _ => 0, fun _ => 1⟩

/-- The dimension vector counts in `θ · d = 0`: for the Kronecker quiver, `d = (1, 2)` and
`θ = (2, -1)` the representation whose arrows carry the line onto the two axes of the plane is
stable. -/
theorem exists_stable_kronecker :
    ∃ x : FramedCoordinateRing ℂ kronecker ![1, 2] →ₐ[ℂ] ℂ,
      FramedCoordinateRing.IsStablePoint (![2, -1] : Fin 2 → ℤ) x := by
  obtain ⟨x, hx⟩ := exists_point_of_representation (Q := kronecker) (d := ![1, 2])
    (fun _ => zero_ne_one) fun e => Matrix.of fun _ j => Pi.single (M := fun _ => ℂ) e 1 j
  refine ⟨x, by simp [Fin.sum_univ_two], ⟨(0 : Fin 2), one_ne_zero⟩, fun U hU hb ht => ?_⟩
  have he : U (0 : Fin 2) = ⊤ → U (1 : Fin 2) = ⊤ := fun h0 => by
    have h1 : ∀ e : Fin 2, (Pi.single e 1 : Fin 2 → ℂ) ∈ U (1 : Fin 2) := fun e => by
      have h : Matrix.vecMul (fun _ => 1) _ ∈ U (1 : Fin 2) := hU (.inl e) (fun _ => 1) (by
        show (fun _ => 1) ∈ U (0 : Fin 2)
        rw [h0]
        trivial)
      rw [(hx e).1] at h
      refine (congrArg (· ∈ U (1 : Fin 2)) (funext fun j => ?_)).mp h
      show ∑ _ : Fin 1, (1 : ℂ) * Pi.single (M := fun _ => ℂ) e 1 j = _
      rw [Fin.sum_univ_one, one_mul]
    refine eq_top_iff.2 fun w _ => ?_
    refine (congrArg (· ∈ U (1 : Fin 2)) (funext fun j => ?_)).mp
      (add_mem ((U (1 : Fin 2)).smul_mem (w (0 : Fin 2)) (h1 0))
        ((U (1 : Fin 2)).smul_mem (w (1 : Fin 2)) (h1 1)))
    revert j
    show ∀ j : Fin 2, w (0 : Fin 2) * (Pi.single 0 1 : Fin 2 → ℂ) j +
      w (1 : Fin 2) * (Pi.single 1 1 : Fin 2 → ℂ) j = w j
    exact Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  rcases line_subspace (U (0 : Fin 2)) with h0 | h0
  · have h1 : U (1 : Fin 2) ≠ ⊥ := by
      obtain ⟨v, hv⟩ := hb
      revert v
      exact Fin.forall_fin_two.2 ⟨fun h => absurd h0 h, id⟩
    have h1' : 0 < Module.finrank ℂ (U (1 : Fin 2)) := Nat.pos_of_ne_zero fun h =>
      h1 (Submodule.finrank_eq_zero.1 h)
    have e0 : Module.finrank ℂ (U (0 : Fin 2)) = 0 := Submodule.finrank_eq_zero.2 h0
    show ∑ v : Fin 2, (![2, -1] : Fin 2 → ℤ) v * (Module.finrank ℂ (U v) : ℤ) < 0
    rw [Fin.sum_univ_two, e0]
    simpa using h1'
  · obtain ⟨v, hv⟩ := ht
    revert v
    exact Fin.forall_fin_two.2 ⟨fun h => absurd h0 h, fun h => absurd (he h0) h⟩

/-- The dimensions of the subspaces count: for the Kronecker quiver, `d = (3, 2)` and `θ = (2, -3)`
the representation with the arrows `u ↦ (u₀, u₂)` and `u ↦ (u₁, 0)` is not stable, as both carry the
plane `u₂ = 0` to the first axis and `2 · 2 - 3 · 1 > 0`. -/
theorem not_stable_kronecker (x : FramedCoordinateRing ℂ kronecker ![3, 2] →ₐ[ℂ] ℂ)
    (h0 : (FramedCoordinateRing.gen ℂ kronecker ![3, 2] (.inl 0)).map x =
      (!![1, 0; 0, 0; 0, 1] : Matrix (Fin 3) (Fin 2) ℂ))
    (h1 : (FramedCoordinateRing.gen ℂ kronecker ![3, 2] (.inl 1)).map x =
      (!![0, 0; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℂ))
    (h : ∀ e, (FramedCoordinateRing.gen ℂ kronecker ![3, 2] (.inr e)).map x = 0) :
    ¬ FramedCoordinateRing.IsStablePoint (![2, -3] : Fin 2 → ℤ) x := by
  rintro ⟨-, -, hs⟩
  -- the vectors whose last entry is zero
  let K : ∀ n, Submodule ℂ (Fin (n + 1) → ℂ) := fun n => LinearMap.ker (LinearMap.proj (Fin.last n))
  have hK : ∀ n, Module.finrank ℂ (K n) = n := fun n => by
    have e := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (Fin.last n) : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    rw [LinearMap.range_eq_top.2 (Function.surjective_eval _), finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at e
    exact Nat.add_left_cancel (e.trans (add_comm n 1))
  let U : ∀ v : Fin 2, Submodule ℂ (Fin ((![3, 2] : Fin 2 → ℕ) v) → ℂ) :=
    Fin.cons (K 2) (Fin.cons (K 1) finZeroElim)
  have hl : ∀ (e : Fin 2) (u : Fin 3 → ℂ), u 2 = 0 → (Matrix.vecMul u
      ((FramedCoordinateRing.gen ℂ kronecker ![3, 2] (.inl e)).map x :) : Fin 2 → ℂ) 1 = 0 := by
    refine Fin.forall_fin_two.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rw [h0]
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, hu]
    · rw [h1]
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have h' : ∑ v : Fin 2, (![2, -3] : Fin 2 → ℤ) v * (Module.finrank ℂ (U v) : ℤ) < 0 := by
    refine hs U ?_ ⟨(0 : Fin 2), fun e => ?_⟩ ⟨(0 : Fin 2), fun e => ?_⟩
    · rintro (e | e) u hu
      · exact hl e u hu
      · rw [h, Matrix.vecMul_zero]
        exact zero_mem _
    · have e' := hK 2
      rw [show K 2 = ⊥ from e, finrank_bot] at e'
      exact absurd e' (by norm_num)
    · have e' := hK 2
      rw [show K 2 = ⊤ from e, finrank_top, Module.finrank_fin_fun] at e'
      exact absurd e' (by norm_num)
  rw [Fin.sum_univ_two, show Module.finrank ℂ (U 0) = 2 from hK 2,
    show Module.finrank ℂ (U 1) = 1 from hK 1] at h'
  norm_num at h'

end QuantumGroup.StabilitySanity

end
