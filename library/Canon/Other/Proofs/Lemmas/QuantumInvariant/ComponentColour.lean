import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourAdditivity
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.DoubletPowers

/-!
# The colour of one component of a closed word

As a function of the module on one component the weighted trace of a closed word is invariant
under isomorphisms and additive on submodules and quotients, so it depends on the weights alone.
For the powers of the two-dimensional module threaded by the Chebyshev polynomial it is the sum
over the two one-dimensional modules with weights `r` and `-r`.

## Main definitions

* `Canon.UnrolledWeightModule.withColour`

## Main results

* `Canon.UnrolledWeightModule.closedTrace_chebyshev`
-/

noncomputable section

open CategoryTheory MonoidalCategory Polynomial
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord

variable {r : ℕ} [r.AtLeastTwo] {κ : Type} (V : κ → UnrolledWeightModule r)

/-- The modules of the labels, with `W` at the further label. -/
def withColour (W : UnrolledWeightModule r) : Option κ → UnrolledWeightModule r
  | none => W
  | some k => V k

/-- A morphism at the further label, the identity at the others. -/
def withColourHom {W W' : UnrolledWeightModule r} (f : W ⟶ W') :
    ∀ k, withColour V W k ⟶ withColour V W' k
  | none => f
  | some k => 𝟙 (V k)

/-- A linear map at the further label, the identity at the others. -/
def withColourLinear {W W' : UnrolledWeightModule r} (f : W.obj →ₗ[ℂ] W'.obj) :
    ∀ k, (withColour V W k).obj →ₗ[ℂ] (withColour V W' k).obj
  | none => f
  | some _ => LinearMap.id

variable {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → Option κ) (hw : topColours c w = c)

/-- Isomorphic colours give the same weighted trace. -/
theorem closedTrace_withColour_iso {W W' : UnrolledWeightModule r} (i : W ≅ W') :
    closedTrace (withColour V W) w c hw = closedTrace (withColour V W') w c hw :=
  closedTrace_iso (fun
    | none => i
    | some k => Iso.refl (V k)) w c hw

/-- **The weighted trace is additive in the colour of one component.** -/
theorem closedTrace_withColour_add (hne : ∃ a, c a = none)
    (hcycle : ∀ S : Fin (n + 1) → Bool, (∀ a, c a ≠ none → S a = true) → topColours S w = S →
      ∀ a b, c a = none → c b = none → S a = S b)
    (X : UnrolledWeightModule r) (p : Submodule ℂ X.obj)
    (hp : ∀ u : UnrolledQuantumGroup.Carrier r, ∀ x ∈ p, X.obj.action u x ∈ p) :
    closedTrace (withColour V X) w c hw = closedTrace (withColour V (subObject p hp)) w c hw +
      closedTrace (withColour V (quotientObject p hp)) w c hw := by
  let ι : subObject p hp ⟶ X :=
    ObjectProperty.homMk ⟨FGModuleCat.ofHom p.subtype, fun _ => rfl⟩
  let π : X ⟶ quotientObject p hp := ObjectProperty.homMk ⟨FGModuleCat.ofHom p.mkQ, fun _ => rfl⟩
  obtain ⟨s, hs⟩ := p.mkQ.exists_rightInverse_of_surjective p.range_mkQ
  let ρ : X.obj →ₗ[ℂ] p := (LinearMap.id - s ∘ₗ p.mkQ).codRestrict p fun x => by
    rw [← Submodule.Quotient.mk_eq_zero p, ← Submodule.mkQ_apply, LinearMap.sub_apply, map_sub]
    show p.mkQ x - (p.mkQ ∘ₗ s) (p.mkQ x) = 0
    rw [hs]
    exact sub_self _
  have hρ : ρ ∘ₗ p.subtype = LinearMap.id := LinearMap.ext fun x => Subtype.ext (by
    show (x : X.obj) - s (p.mkQ x) = x
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero p).2 x.2, map_zero, sub_zero])
  refine closedTrace_add (V := withColour V X) (V' := withColour V (subObject p hp))
    (V'' := withColour V (quotientObject p hp)) w c hw none hne hcycle (withColourHom V ι)
    (withColourHom V π) (withColourLinear V ρ) (withColourLinear V s) (fun k => ?_) (fun k => ?_)
    ?_ ?_ fun k hk => ?_
  · cases k
    · exact hρ
    · rfl
  · cases k
    · exact hs
    · rfl
  · exact LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero p).2 x.2
  · refine LinearMap.ext fun (x : X.obj) => ?_
    show (x - s (p.mkQ x)) + s (p.mkQ x) = x
    exact sub_add_cancel _ _
  · obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 hk
    exact ⟨rfl, rfl⟩

/-- **The powers of the two-dimensional module threaded by `C r` colour a component as the two
lines do.** -/
theorem closedTrace_chebyshev (hne : ∃ a, c a = none)
    (hcycle : ∀ S : Fin (n + 1) → Bool, (∀ a, c a ≠ none → S a = true) → topColours S w = S →
      ∀ a b, c a = none → c b = none → S a = S b) :
    ∑ j ∈ Finset.range ((Chebyshev.C ℂ (r : ℤ)).natDegree + 1), (Chebyshev.C ℂ (r : ℤ)).coeff j *
        closedTrace (withColour V (doubletPower r j)) w c hw =
      closedTrace (withColour V (lineModule r 1)) w c hw +
        closedTrace (withColour V (lineModule r (-1))) w c hw := by
  let d := (Chebyshev.C ℂ (r : ℤ)).natDegree
  let a : Fin (d + 1) ⊕ Fin 2 → ℂ := Sum.elim (fun j => (Chebyshev.C ℂ (r : ℤ)).coeff j) fun _ => -1
  let W : Fin (d + 1) ⊕ Fin 2 → UnrolledWeightModule r :=
    Sum.elim (fun j => doubletPower r j) ![lineModule r 1, lineModule r (-1)]
  have h := sum_mul_eq_zero_of_weightDim (F := fun X => closedTrace (withColour V X) w c hw)
    (fun X Y i => closedTrace_withColour_iso V w c hw i)
    (closedTrace_withColour_add V w c hw hne hcycle) a W fun μ => by
      have e := sum_coeff_mul_weightDim_doubletPower (r := r) μ
      rw [← Fin.sum_univ_eq_sum_range
        (fun j => (Chebyshev.C ℂ (r : ℤ)).coeff j * (weightDim (doubletPower r j) μ : ℂ))] at e
      simp [a, W, Fintype.sum_sum_type, Fin.sum_univ_two, e, d]
  simp only [a, W, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← Fin.sum_univ_eq_sum_range (fun j => (Chebyshev.C ℂ (r : ℤ)).coeff j *
    closedTrace (withColour V (doubletPower r j)) w c hw)]
  linear_combination h

end Canon.UnrolledWeightModule
