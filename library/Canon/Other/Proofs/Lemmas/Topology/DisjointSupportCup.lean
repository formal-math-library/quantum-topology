import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse
import Canon.Other.Proofs.Lemmas.Topology.LocalCocycle
import Canon.Other.Proofs.Lemmas.GroupTheory.HeisenbergRelation

/-!
# Maps to the circle with disjoint supports

Two maps to the circle, one of which is `1` at every point, are locally a translation along one of
the two coordinate lines of the real Heisenberg group, so their degrees extend to a homomorphism
of the fundamental group into that group. If the loops `aᵢ, bᵢ` satisfy `∏ [aᵢ, bᵢ] = 1`, it
follows that `∑ (deg f aᵢ deg g bᵢ - deg f bᵢ deg g aᵢ) = 0`.

## Main results

* `Canon.cup_eq_zero_of_disjoint_supports`
-/

noncomputable section

open Set Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon

/-- The angle from one point of the circle to another, in turns. -/
private def turn (a b : Circle) : ℝ := Complex.arg ((b / a : Circle) : ℂ) / (2 * π)

private lemma arg_small {w : Circle} (h : 0 < (w : ℂ).re) :
    |Complex.arg (w : ℂ)| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)

private lemma turn_eq_sub {z a b : Circle} (ha : 0 < ((a / z : Circle) : ℂ).re)
    (hb : 0 < ((b / z : Circle) : ℂ).re) : turn a b = turn z b - turn z a := by
  have h : b / a = Circle.exp (Complex.arg ((b / z : Circle) : ℂ) -
      Complex.arg ((a / z : Circle) : ℂ)) := by
    rw [Circle.exp_sub, Circle.exp_arg, Circle.exp_arg, div_div_div_cancel_right]
  have h1 := abs_lt.1 (arg_small ha)
  have h2 := abs_lt.1 (arg_small hb)
  unfold turn
  rw [h, Circle.arg_exp (by linarith) (by linarith), sub_div]

variable {X : Type*} [TopologicalSpace X]

/-- Where one of two maps to the circle is `1` at every point, the cup product of their degrees
vanishes on a surface relation. -/
theorem cup_eq_zero_of_disjoint_supports {n : ℕ} (f g : C(X, Circle))
    (h : ∀ y, f y = 1 ∨ g y = 1) {x : X} (a b : Fin n → FundamentalGroup X x)
    (hrel : FreeGroup.lift (fun p : Fin n × Fin 2 => ![a p.1, b p.1] p.2)
      (SurfaceWord.orientableWord n) = 1) :
    ∑ i, ((windingHom f x (a i)).toAdd * (windingHom g x (b i)).toAdd -
      (windingHom f x (b i)).toAdd * (windingHom g x (a i)).toAdd) = 0 := by
  classical
  set f' := collapse.comp f
  set g' := collapse.comp g
  -- near every point one of the collapsed maps is one
  have hnear : ∀ z, ∃ W : Set X, IsOpen W ∧ z ∈ W ∧
      ((∀ w ∈ W, f' w = 1) ∨ ∀ w ∈ W, g' w = 1) := by
    have hlt : Real.cos 2 < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl Real.two_le_pi (by norm_num)
    intro z
    rcases h z with hz | hz
    · exact ⟨{w | Real.cos 2 < (f w : ℂ).re}, isOpen_lt continuous_const (by fun_prop),
        by simp [hz, hlt], Or.inl fun w hw => collapse_eq_one hw.le⟩
    · exact ⟨{w | Real.cos 2 < (g w : ℂ).re}, isOpen_lt continuous_const (by fun_prop),
        by simp [hz, hlt], Or.inr fun w hw => collapse_eq_one hw.le⟩
  choose W hWo hWm hW using hnear
  let U : X → Set X := fun z => W z ∩
    {w | 0 < ((f' w / f' z : Circle) : ℂ).re ∧ 0 < ((g' w / g' z : Circle) : ℂ).re}
  have hUo : ∀ z, IsOpen (U z) := fun z => (hWo z).inter
    ((isOpen_lt (g := fun w => ((f' w / f' z : Circle) : ℂ).re) continuous_const
      (by fun_prop)).inter
      (isOpen_lt (g := fun w => ((g' w / g' z : Circle) : ℂ).re) continuous_const (by fun_prop)))
  have hUm : ∀ z, z ∈ U z := fun z => ⟨hWm z, by simp, by simp⟩
  let τ : X → X → HeisenbergTriple ℝ := fun c d => ⟨turn (f' c) (f' d), turn (g' c) (g' d), 0⟩
  have hτ : ∀ z, ∀ c ∈ U z, ∀ d ∈ U z, ∀ e ∈ U z, τ c d * τ d e = τ c e := by
    intro z c hc d hd e he
    have hf := fun {p q : X} (hp : p ∈ U z) (hq : q ∈ U z) => turn_eq_sub hp.2.1 hq.2.1
    have hg := fun {p q : X} (hp : p ∈ U z) (hq : q ∈ U z) => turn_eq_sub hp.2.2 hq.2.2
    have hone : turn (f' c) (f' d) = 0 ∨ turn (g' d) (g' e) = 0 := by
      rcases hW z with hw | hw
      · exact Or.inl (by simp [hw c hc.1, hw d hd.1, turn])
      · exact Or.inr (by simp [hw d hd.1, hw e he.1, turn])
    ext
    · show turn (f' c) (f' d) + turn (f' d) (f' e) = turn (f' c) (f' e)
      rw [hf hc hd, hf hd he, hf hc he]; ring
    · show turn (g' c) (g' d) + turn (g' d) (g' e) = turn (g' c) (g' e)
      rw [hg hc hd, hg hd he, hg hc he]; ring
    · show 0 + 0 + turn (f' c) (f' d) * turn (g' d) (g' e) = 0
      rcases hone with h0 | h0 <;> simp [h0]
  obtain ⟨Φ, hΦ, hΦs⟩ := exists_isPathCharacter_of_localCocycle hUo hUm τ hτ
  -- the two projections are the changes of lifts
  have key : ∀ (F : C(X, Circle)) (p : HeisenbergTriple ℝ → ℝ), (∀ u v, p (u * v) = p u + p v) →
      (∀ c d, p (τ c d) = turn (F c) (F d)) →
      (∀ z, ∀ w ∈ U z, 0 < ((F w / F z : Circle) : ℂ).re) →
      ∀ q :
        Path x x,
        p (Φ (mk q)) = ((windingHom F x (FundamentalGroup.fromPath (mk q))).toAdd : ℝ) := by
    intro F p hp hpτ hF q
    obtain ⟨k, L, hL, hd⟩ := exists_lift_loop F q
    let V : I → Set I := fun s => q ⁻¹' U (q s) ∩ {t | |L t - L s| < π / 2}
    have hVo : ∀ s, IsOpen (V s) := fun s => ((hUo _).preimage q.continuous).inter
      (isOpen_lt (f := fun t => |L t - L s|) (by fun_prop) continuous_const)
    have hVm : ∀ s, s ∈ V s := fun s => ⟨hUm _, show |L s - L s| < π / 2 by simp [pi_pos]⟩
    let qc : C(I, X) := q.toContinuousMap
    let A : ∀ {s t : I}, Path.Homotopic.Quotient s t → Multiplicative ℝ := fun γ =>
      Multiplicative.ofAdd (p (Φ (γ.map qc)))
    let B : ∀ {s t : I}, Path.Homotopic.Quotient s t → Multiplicative ℝ := fun {s t} _ =>
      Multiplicative.ofAdd ((L t - L s) / (2 * π))
    have hAB := fun {s t : I} (γ : Path.Homotopic.Quotient s t) =>
      IsPathCharacter.ext hVo hVm (Φ := @A) (Ψ := @B)
        (fun γ δ => by
          show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
          induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
          induction δ using Path.Homotopic.Quotient.ind with | mk δ => ?_
          rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
            Path.Homotopic.Quotient.mk_trans]
          exact congrArg Multiplicative.ofAdd ((congrArg p (hΦ _ _)).trans (hp _ _)))
        (fun γ δ => by
          show Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
          rw [← ofAdd_add]; congr 1; ring)
        (fun s {c d} δ hδ => by
          have hc : c ∈ V s := hδ ⟨0, δ.source⟩
          have hd' : d ∈ V s := hδ ⟨1, δ.target⟩
          show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
          congr 1
          rw [← Path.Homotopic.Quotient.mk_map, hΦs (q s) _ (by
            rintro _ ⟨u, rfl⟩
            exact (hδ ⟨u, rfl⟩).1), hpτ]
          show turn (F (q c)) (F (q d)) = _
          rw [turn_eq_sub (hF _ _ hc.1) (hF _ _ hd'.1)]
          have harg : ∀ t ∈ q ⁻¹' U (q s) ∩ {t | |L t - L s| < π / 2},
              turn (F (q s)) (F (q t)) = (L t - L s) / (2 * π) := fun t ht => by
            have := abs_lt.1 (show |L t - L s| < π / 2 from ht.2)
            rw [turn, show F (q t) / F (q s) = Circle.exp (L t - L s) by
              rw [Circle.exp_sub, hL, hL], Circle.arg_exp (by linarith [pi_pos])
                (by linarith [pi_pos])]
          show turn (F (q s)) (F (q d)) - turn (F (q s)) (F (q c)) = _
          rw [harg c hc, harg d hd']; ring) γ
    have h01 :=
      Multiplicative.ofAdd.injective (hAB (mk (⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : I) 1)))
    rw [windingHom_of_lift F q L hL hd, toAdd_ofAdd]
    have hval : (L 1 - L 0) / (2 * π) = (k : ℝ) := by rw [hd]; field_simp
    rw [← hval, ← h01]
    generalize_proofs
    have gen : ∀ {c d : X} (e₁ : c = x) (e₂ : d = x) (P : Path c d) (Q : Path x x),
        (∀ s, P s = Q s) → p (Φ (mk P)) = p (Φ (mk Q)) := by
      rintro c d rfl rfl P Q hPQ
      rw [Path.ext (funext hPQ)]
    rw [← Path.Homotopic.Quotient.mk_map]
    exact (gen q.source q.target _ q fun s => rfl).symm
  let H : FundamentalGroup X x →* HeisenbergTriple ℝ :=
    MonoidHom.mk' (fun γ => (Φ (FundamentalGroup.toPath γ))⁻¹) fun γ δ => by
      rw [← mul_inv_rev]
      exact congrArg (·⁻¹) (hΦ _ _)
  have hx : ∀ γ, (H γ).x = -((windingHom f x γ).toAdd : ℝ) := fun γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk q => ?_
    show -(Φ (mk q)).x = _
    rw [key f' (·.x) (fun u v => rfl) (fun c d => rfl) (fun z w hw => hw.2.1) q,
      windingHom_collapse]
  have hy : ∀ γ, (H γ).y = -((windingHom g x γ).toAdd : ℝ) := fun γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk q => ?_
    show -(Φ (mk q)).y = _
    rw [key g' (·.y) (fun u v => rfl) (fun c d => rfl) (fun z w hw => hw.2.2) q,
      windingHom_collapse]
  have h0 := HeisenbergTriple.sum_det_eq_zero H _ hrel
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx, hy, neg_mul_neg] at h0
  exact_mod_cast h0

end Canon

end
