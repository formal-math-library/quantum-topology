import Canon.Other.Proofs.Lemmas.QuantumGroup.Alcove.ClassReduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColourExact
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColourNegligible
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ColouredTypeOne

/-!
# Coloured numbers as functions of the classes of the colours

The number of a coloured closed braid, as a function of the module at one component, is additive on
short exact sequences and zero at negligible modules. So relations among the classes of Weyl
modules that hold for all such functions hold in each colour of the number.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_equiv`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_sum_prod_of_classes`
-/

noncomputable section

open TensorProduct Function

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

section Equiv

variable {J : Type} [Fintype J] {V V' : J → Type}
  [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]
  [∀ j, AddCommGroup (V' j)] [∀ j, Module k (V' j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V' j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V' j)]

omit [Fintype J] in
/-- Colours with isomorphic modules give the same number. -/
theorem IsColouredInvariant.eq_of_equiv (hD : D.IsFiniteType) {n : ℕ} {β : BraidGroup n}
    {colour : Fin n → J} (e : ∀ j, V j ≃ₗ[LusztigSpecialisation D ζ] V' j) {x x' : k}
    (hx : IsColouredInvariant D ζ s V β colour x)
    (hx' : IsColouredInvariant D ζ s V' β colour x') : x = x' := by
  classical
  obtain ⟨-, hfd, -, -, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  obtain ⟨-, hfd', -, -, word', R', ρ', hR', hρ', rfl⟩ := hx'.exists_eq_trace
  let ι := LinearEquiv.piCongrRight e
  let E : (⨂[k] _ : Fin n, ∀ j, V j) ≃ₗ[k] ⨂[k] _ : Fin n, ∀ j, V' j :=
    PiTensorProduct.congr fun _ => ι.restrictScalars k
  have hE : E.toLinearMap =
      PiTensorProduct.map fun _ : Fin n => ι.toLinearMap.restrictScalars k :=
    PiTensorProduct.ext <| MultilinearMap.ext fun v => by simp [E]
  have hP : (PiTensorProduct.map fun p => colouredPivot D ζ V' (colour p)) ∘ₗ E.toLinearMap =
      E.toLinearMap ∘ₗ PiTensorProduct.map fun p => colouredPivot D ζ V (colour p) := by
    rw [hE, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    refine congrArg _ (funext fun p => LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, colouredPivot_apply]
    refine funext fun l => ?_
    show _ = e l (Pi.single (colour p) (pivotalElement D ζ • v (colour p)) l)
    rcases eq_or_ne l (colour p) with rfl | hl
    · simp [ι]
    · simp [Pi.single_eq_of_ne hl]
  have hB : (ρ' β : Module.End k _) ∘ₗ E.toLinearMap =
      E.toLinearMap ∘ₗ (ρ β : Module.End k _) := by
    rw [hE]
    exact braidHom_comp_map hD ι.toLinearMap hR hR' hρ hρ' β
  refine (LinearMap.trace_conj' (R := k) (M := ⨂[k] _ : Fin n, ∀ j, V j) _ E).symm.trans ?_
  refine congrArg _ (LinearMap.ext fun z => ?_)
  obtain ⟨z, rfl⟩ := E.surjective z
  rw [LinearEquiv.conj_apply_apply, E.symm_apply_apply, Module.End.mul_apply, Module.End.mul_apply,
    show (PiTensorProduct.map fun p => colouredPivot D ζ V' (colour p)) (E z) = E _ from
      LinearMap.congr_fun hP z]
  exact (LinearMap.congr_fun hB _).symm

end Equiv

/-- A function of tuples that expands in each entry expands in all of them. -/
theorem eq_sum_prod_of_update {W A : Type*} [Fintype A] {R : Type*} [CommSemiring R]
    (a : W → A → R) (u : A → W) {N : ℕ} (F : (Fin N → W) → R)
    (hF : ∀ i g, F g = ∑ n, a (g i) n * F (Function.update g i (u n))) (g : Fin N → W) :
    F g = ∑ h : Fin N → A, (∏ i, a (g i) (h i)) * F (u ∘ h) := by
  induction N with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg F (Subsingleton.elim _ _)
  | succ N ih =>
    rw [hF 0 g, ← Fin.cons_self_tail g, ← (Fin.consEquiv fun _ => A).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fin.cons_zero, Fin.update_cons_zero, ih (fun t => F (Fin.cons (u n) t)) (fun i t => ?_)
      (Fin.tail g), Finset.mul_sum]
    · refine Finset.sum_congr rfl fun h _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc]
      exact congrArg (fun t => a (g 0) n * (_ * F t)) (Fin.comp_cons u n h).symm
    · simpa only [Fin.cons_succ, ← Fin.cons_update] using hF i.succ (Fin.cons (u n) t)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- **A coloured number factors through the classes of the colours.** If each Weyl module has
coefficients at a family of Weyl modules for every function additive on short exact sequences of
modules of type one and zero at negligible ones, the number of a braid with one colour to each
component is the same combination, in every colour, of the numbers at the family. -/
theorem IsColouredInvariant.eq_sum_prod_of_classes (hD : D.IsFiniteType) {A : Type} [Fintype A]
    (u : A → I → ℕ) (a : (I → ℕ) → A → k)
    (ha : ∀ Φ : FinDimModule k (LusztigSpecialisation D ζ) → k,
      (∀ (A B C : FinDimModule k (LusztigSpecialisation D ζ))
        (f : A →ₗ[LusztigSpecialisation D ζ] B) (g : B →ₗ[LusztigSpecialisation D ζ] C),
        IsTypeOne D ζ B → Function.Injective f → Function.Surjective g →
          Function.Exact f g → Φ B = Φ A + Φ C) →
      (∀ X : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ X →
        IsNegligibleModule (isPivotalElement_pivotalElement (k := k) (ζ := ζ) hD) X → Φ X = 0) →
      ∀ w, Φ (weylFinDimModule D ζ hD w) = ∑ n, a w n * Φ (weylFinDimModule D ζ hD (u n)))
    {m : ℕ} {β : BraidGroup m} {f : Fin m → J} (hsurj : Function.Surjective f)
    (hf : ∀ p q, f p = f q ↔ (BraidGroup.toPerm β).SameCycle p q) {g : J → I → ℕ} {x : k}
    (hx : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β f x)
    {value : (J → A) → k}
    (hvalue : ∀ h, IsColouredInvariant D ζ s (fun j => WeylModule D ζ (u (h j))) β f (value h)) :
    x = ∑ h : J → A, (∏ j, a (g j) (h j)) * value h := by
  classical
  obtain ⟨-, -, -, hc, word, R, ρ, hR, -, -⟩ := hx.exists_eq_trace
  obtain ⟨hs, hw, -, -, -⟩ := id hR
  have hfd : ∀ w, FiniteDimensional k (WeylModule D ζ w) := fun w => finiteDimensional_weylModule hD
  -- the numbers at Weyl modules
  choose F hF using fun g : J → I → ℕ => exists_isColouredInvariant_of_isTypeOne hD hs
    (V := fun j => WeylModule D ζ (g j)) (fun j => isTypeOne_weylModule D ζ (g j)) β f hc
  have hFu : ∀ g {y : k}, IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β f y →
      F g = y := fun g y hy =>
    IsColouredInvariant.eq_of_equiv hD (fun _ => LinearEquiv.refl _ _) (hF g) hy
  -- the expansion in one colour
  have step : ∀ j₀ g, F g = ∑ n, a (g j₀) n * F (Function.update g j₀ (u n)) := by
    intro j₀ g
    let φ : Option {j // j ≠ j₀} → J := fun o => o.elim j₀ Subtype.val
    have hφ : Function.Injective φ := by
      rintro (_ | ⟨i, hi⟩) (_ | ⟨j, hj⟩) h
      · rfl
      · exact absurd h.symm hj
      · exact absurd h hi
      · exact congrArg some (Subtype.ext h)
    let c : Fin m → Option {j // j ≠ j₀} := fun p =>
      if h : f p = j₀ then none else some ⟨f p, h⟩
    have hφc : φ ∘ c = f := funext fun p => by
      by_cases h : f p = j₀ <;> simp [φ, c, h]
    have hcc : ∀ p, c (BraidGroup.toPerm β p) = c p := fun p => hφ <| by
      rw [← Function.comp_apply (f := φ), hφc, ← Function.comp_apply (f := φ) (x := p), hφc, hc]
    let fam : FinDimModule k (LusztigSpecialisation D ζ) → Option {j // j ≠ j₀} →
        FinDimModule k (LusztigSpecialisation D ζ) :=
      fun X o => o.elim X fun j => weylFinDimModule D ζ hD (g j.1)
    have hfam : ∀ X : FinDimModule k (LusztigSpecialisation D ζ), IsTypeOne D ζ X →
        ∀ o, IsTypeOne D ζ (fam X o) := fun X hX o => by
      cases o with
      | none => exact hX
      | some j => exact isTypeOne_weylModule D ζ (g j.1)
    let Φ : FinDimModule k (LusztigSpecialisation D ζ) → k := fun X =>
      if hX : IsTypeOne D ζ X then (exists_isColouredInvariant_of_isTypeOne hD hs
        (V := fun o => fam X o) (hfam X hX) β c hcc).choose else 0
    have hΦ : ∀ X : FinDimModule k (LusztigSpecialisation D ζ), ∀ hX : IsTypeOne D ζ X,
        IsColouredInvariant D ζ s (fun o => fam X o) β c (Φ X) := fun X hX => by
      simp only [Φ, dif_pos hX]
      exact (exists_isColouredInvariant_of_isTypeOne hD hs
        (V := fun o => fam X o) (hfam X hX) β c hcc).choose_spec
    obtain ⟨p₀, hp₀⟩ := hsurj j₀
    have hc₀ : c p₀ = none := dif_pos hp₀
    have hΦw : ∀ w, Φ (weylFinDimModule D ζ hD w) = F (Function.update g j₀ w) := fun w => by
      have e : ∀ o, Nonempty ((fam (weylFinDimModule D ζ hD w) o) ≃ₗ[LusztigSpecialisation D ζ]
          WeylModule D ζ (Function.update g j₀ w (φ o))) := fun o => by
        cases o with
        | none => rw [show φ none = j₀ from rfl, Function.update_self]; exact ⟨LinearEquiv.refl _ _⟩
        | some j =>
          rw [show φ (some j) = j.1 from rfl, Function.update_of_ne j.2]
          exact ⟨LinearEquiv.refl _ _⟩
      obtain ⟨y, hy⟩ := exists_isColouredInvariant_of_isTypeOne hD hs
        (V := fun o => WeylModule D ζ (Function.update g j₀ w (φ o)))
        (fun o => isTypeOne_weylModule D ζ _) β c hcc
      refine (IsColouredInvariant.eq_of_equiv hD (fun o => (e o).some)
        (hΦ (weylFinDimModule D ζ hD w) (isTypeOne_weylModule D ζ w)) hy).trans ?_
      exact hy.eq_of_rename hD φ (hφc.symm ▸ hF _)
    have h := ha Φ (fun A B C f₁ g₁ hB hf₁ hg₁ hfg => ?_) (fun X hX hneg => ?_) (g j₀)
    · simpa only [hΦw, Function.update_eq_self] using h
    · let f' : ∀ o, fam A o →ₗ[LusztigSpecialisation D ζ] fam B o
        | none => f₁
        | some _ => LinearMap.id
      let g' : ∀ o, fam B o →ₗ[LusztigSpecialisation D ζ] fam C o
        | none => g₁
        | some _ => LinearMap.id
      exact (hΦ B hB).eq_add_of_exact hD ⟨p₀, hc₀⟩
        (fun p q hp hq => (hf p q).1 (by
          rw [← hφc, Function.comp_apply, Function.comp_apply, hp, hq]))
        f' g' hf₁ hfg hg₁
        (fun o ho => by
          cases o with
          | none => exact absurd rfl ho
          | some j => exact ⟨Function.bijective_id, Function.bijective_id⟩)
        (hΦ A ((hB.submodule (LinearMap.range f₁)).of_surjective
          (f := (LinearEquiv.ofInjective f₁ hf₁).symm.toLinearMap)
          (LinearEquiv.ofInjective f₁ hf₁).symm.surjective))
        (hΦ C (hB.of_surjective hg₁))
    · exact (hΦ X hX).eq_zero_of_isNegligibleModule hD (p₀ := p₀) (by rw [hc₀]; exact hneg)
  -- all colours
  let ε := Fintype.equivFin J
  rw [← hFu g hx, show F g = F ((g ∘ ε.symm) ∘ ε) by rw [comp_assoc, ε.symm_comp_self, comp_id],
    eq_sum_prod_of_update a u (fun t => F (t ∘ ε))
      (fun i t => by
        simpa [Function.update_comp_equiv] using step (ε.symm i) (t ∘ ε)) (g ∘ ε.symm),
    ← (Equiv.arrowCongr ε (Equiv.refl A)).sum_comp]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← ε.prod_comp]
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.coe_refl, id_eq]
  congr 1
  rw [show (u ∘ (ε.arrowCongr (Equiv.refl A)) h) ∘ ε = fun j => u (h j) from
    funext fun j => by simp [Equiv.arrowCongr]]
  exact hFu _ (hvalue h)

end Canon.LusztigSpecialisation

end
