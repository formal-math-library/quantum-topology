import Canon.RingTheory.WeylAlgebra.QHolonomic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace QHolonomicWidening

open QWeylAlgebra Polynomial

variable {K : Type*} [Field K]

/-- For `ι = Fin 1`, `M = K` and a unit `p` that is not a root of unity, the constant function
`1` has homological dimension `d(A_1/I_1) = 1`: the image of `F_m` in `A_1/I_1` has dimension
`m + 1`, the functions `n ↦ p^{a n}`, `a ≤ m`, being linearly independent.
Checks: qt-def-q-holonomic-function. -/
theorem homologicalDimension_annihilatorIdeal_const_one (p : Kˣ)
    (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    homologicalDimension (annihilatorIdeal (actNat (q := p) K)
      (fun _ : Fin 1 → ℕ => (1 : K))) = 1 := by
  let g : ℕ → (Fin 1 → ℕ) → K := fun a n => ((p : K) ^ a) ^ (n 0)
  have hg0 : g 0 = fun _ => (1 : K) := by
    funext n
    simp [g]
  rw [← hg0]
  have hQ : ∀ (i : Fin 1) (a : ℕ),
      actNat K (Q i : QWeylAlgebra K p (Fin 1)) (g a) = g (a + 1) := by
    intro i a
    obtain rfl := Subsingleton.elim i 0
    funext n
    have h : actNat K (Q 0 : QWeylAlgebra K p (Fin 1)) (g a) n =
        ((p ^ n 0 : Kˣ) : K) • g a n := by
      simp [actNat, actOn, Q, ops]
    rw [h]
    simp only [g, smul_eq_mul, Units.val_pow_eq_pow_val]
    ring
  have hE : ∀ (i : Fin 1) (a : ℕ),
      actNat K (E i : QWeylAlgebra K p (Fin 1)) (g a) = ((p : K) ^ a) • g a := by
    intro i a
    obtain rfl := Subsingleton.elim i 0
    funext n
    have h : actNat K (E 0 : QWeylAlgebra K p (Fin 1)) (g a) n = g a (n + Pi.single 0 1) := by
      simp [actNat, actOn, E, ops]
    rw [h]
    simp only [g, Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    ring
  let V : ℕ → Submodule K ((Fin 1 → ℕ) → K) := fun m =>
    Submodule.span K (Set.range fun a : Fin (m + 1) => g a)
  have hgV : ∀ (m a : ℕ), a ≤ m → g a ∈ V m := fun m a ha =>
    Submodule.subset_span ⟨⟨a, by omega⟩, rfl⟩
  have hVle : ∀ m, V m ≤ V (m + 1) := fun m => Submodule.span_le.2 (by
    rintro _ ⟨a, rfl⟩
    exact hgV (m + 1) a (by have := a.isLt; omega))
  have hQV : ∀ (m : ℕ) (i : Fin 1),
      V m ≤ (V (m + 1)).comap (actNat K (Q i : QWeylAlgebra K p (Fin 1))) := fun m i =>
    Submodule.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      show actNat K (Q i : QWeylAlgebra K p (Fin 1)) (g a) ∈ V (m + 1)
      rw [hQ]
      exact hgV (m + 1) (a + 1) (by have := a.isLt; omega))
  have hEV : ∀ (m : ℕ) (i : Fin 1),
      V m ≤ (V m).comap (actNat K (E i : QWeylAlgebra K p (Fin 1))) := fun m i =>
    Submodule.span_le.2 (by
      rintro _ ⟨a, rfl⟩
      show actNat K (E i : QWeylAlgebra K p (Fin 1)) (g a) ∈ V m
      rw [hE]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  have key : ∀ (m : ℕ), ∀ s ∈ (1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E) :
      Submodule K (QWeylAlgebra K p (Fin 1))), ∀ v ∈ V m, actNat K s v ∈ V (m + 1) := by
    intro m s hs v hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hs
    rw [map_add, LinearMap.add_apply]
    refine add_mem ?_ ?_
    · obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hy
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ (hVle m hv)
    · clear hs
      induction hz using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hQV m i hv
        · exact hVle m (hEV m i hv)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, LinearMap.add_apply]
        exact add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ hx
  have upper : ∀ (m : ℕ), ∀ P ∈ degFiltration (p := p) (ι := Fin 1) m,
      actNat K P (g 0) ∈ V m := by
    intro m
    induction m with
    | zero =>
      intro P hP
      unfold degFiltration at hP
      rw [pow_zero] at hP
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hP
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ _ (hgV 0 0 le_rfl)
    | succ m ih =>
      intro P hP
      unfold degFiltration at hP ih
      rw [pow_succ'] at hP
      refine Submodule.mul_induction_on hP (fun s hs t ht => ?_) (fun a b ha hb => ?_)
      · rw [map_mul, Module.End.mul_apply]
        exact key m s hs _ (ih t ht)
      · rw [map_add, LinearMap.add_apply]
        exact add_mem ha hb
  have hQpow : ∀ a : ℕ, actNat K ((Q 0 : QWeylAlgebra K p (Fin 1)) ^ a) (g 0) = g a := by
    intro a
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ', map_mul, Module.End.mul_apply, ih, hQ]
  have hmem : ∀ (m a : ℕ), a ≤ m →
      (Q 0 : QWeylAlgebra K p (Fin 1)) ^ a ∈ degFiltration (p := p) (ι := Fin 1) m := by
    intro m a ha
    unfold degFiltration
    set S : Submodule K (QWeylAlgebra K p (Fin 1)) :=
      1 ⊔ Submodule.span K (Set.range Q ∪ Set.range E)
    have hQS : (Q 0 : QWeylAlgebra K p (Fin 1)) ∈ S :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨0, rfl⟩))
    have h1 : (1 : QWeylAlgebra K p (Fin 1)) ∈ S ^ (m - a) := by
      simpa using Submodule.pow_mem_pow S
        (Submodule.mem_sup_left (Submodule.one_le.1 le_rfl) :
          (1 : QWeylAlgebra K p (Fin 1)) ∈ S) (m - a)
    have := Submodule.mul_mem_mul (Submodule.pow_mem_pow S hQS a) h1
    rwa [mul_one, ← pow_add, Nat.add_sub_cancel' ha] at this
  have hinjp : Function.Injective fun n : ℕ => p ^ n :=
    injective_pow_iff_not_isOfFinOrder.2 fun h => by
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact hp n hn h1
  let χ : ℕ → (Multiplicative ℕ →* K) := fun a => powersHom K ((p : K) ^ a)
  have hχ : Function.Injective χ := by
    intro a b h
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    have h2 : (p : K) ^ a = (p : K) ^ b := by simpa [χ] using h1
    apply hinjp
    ext
    simpa using h2
  have hind : LinearIndependent K g := by
    have hlin := (linearIndependent_monoidHom (Multiplicative ℕ) K).comp χ hχ
    let φ : (Multiplicative ℕ → K) →ₗ[K] ((Fin 1 → ℕ) → K) :=
      LinearMap.funLeft K K (fun n : Fin 1 → ℕ => Multiplicative.ofAdd (n 0))
    have hφ : LinearMap.ker φ = ⊥ := LinearMap.ker_eq_bot.2
      (LinearMap.funLeft_injective_of_surjective _ _
        (fun n : Fin 1 → ℕ => Multiplicative.ofAdd (n 0))
        (fun k => ⟨fun _ => Multiplicative.toAdd k, rfl⟩))
    have h3 := hlin.map' φ hφ
    have hg : g = ⇑φ ∘ (fun f : Multiplicative ℕ →* K => (f : Multiplicative ℕ → K)) ∘ χ := by
      funext a n
      simp [g, φ, χ, LinearMap.funLeft_apply]
    rw [hg]
    exact h3
  set J := (annihilatorIdeal (actNat (q := p) K) (g 0)).restrictScalars K with hJ
  let ev : QWeylAlgebra K p (Fin 1) →ₗ[K] ((Fin 1 → ℕ) → K) :=
    (LinearMap.applyₗ (g 0)).comp (actNat (q := p) K).toLinearMap
  have hker : LinearMap.ker ev = J := by
    ext P
    rw [LinearMap.mem_ker, hJ, Submodule.restrictScalars_mem]
    exact Iff.rfl
  have hinj : Function.Injective (J.liftQ ev hker.ge) :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ hker.le)
  have hfin : ∀ m,
      Module.finrank K ((degFiltration (p := p) (ι := Fin 1) m).map J.mkQ) = m + 1 := by
    intro m
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _), ← Submodule.map_comp,
      Submodule.liftQ_mkQ]
    have hmap : (degFiltration (p := p) (ι := Fin 1) m).map ev = V m := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨P, hP, rfl⟩
        exact upper m P hP
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨Q 0 ^ (a : ℕ), hmem m a (by have := a.isLt; omega), hQpow a⟩
    rw [hmap]
    have hc := finrank_span_eq_card (R := K)
      (hind.comp (fun a : Fin (m + 1) => (a : ℕ)) Fin.val_injective)
    rw [Fintype.card_fin] at hc
    exact hc
  unfold homologicalDimension
  refine le_antisymm (iInf₂_le_of_le (X + C 1)
    (Filter.Eventually.of_forall fun m => by rw [hfin]; simp)
    (by rw [degree_X_add_C]; rfl)) ?_
  refine le_iInf₂ fun P hP => ?_
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hP
  have hPe : P = X + C 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ ((Set.Ici_infinite N).image Nat.cast_injective.injOn)
    rintro _ ⟨m, hm, rfl⟩
    show eval (m : ℚ) P = eval (m : ℚ) (X + C 1)
    rw [← hN m hm, hfin]
    simp
  rw [hPe, degree_X_add_C]
  rfl

/-- A nonzero q-holonomic function attaining Bernstein's bound: for a unit `p` that is not a root
of unity, the constant function `1` on `ℕ^1` with values in `K` is q-holonomic, with
`d(M_1) = 1 = r` (`homologicalDimension_annihilatorIdeal_const_one`).
Checks: qt-def-q-holonomic-function. -/
theorem isQHolonomic_const_one (p : Kˣ) (hp : ∀ n : ℕ, 0 < n → p ^ n ≠ 1) :
    (fun _ : Fin 1 → ℕ => (1 : K)) ≠ 0 ∧ IsQHolonomic p (fun _ : Fin 1 → ℕ => (1 : K)) := by
  refine ⟨fun h => by simpa using congrFun h 0, ?_⟩
  unfold IsQHolonomic
  rw [homologicalDimension_annihilatorIdeal_const_one p hp]
  simp

end QHolonomicWidening
