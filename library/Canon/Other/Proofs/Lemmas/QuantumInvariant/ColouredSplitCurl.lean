import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredMarkov
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredModule
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TypeOne.Knot
import Canon.Other.Proofs.QuantumInvariant.ColourValue

/-!
# Coloured numbers of a braid beside a curl

A strand beside a braid multiplies the coloured number by the quantum dimension of its colour, and
colours may be renamed. Hence, at every parameter, a braid beside a curl of a new colour has the
product of the two coloured numbers.

## Main results

* `Canon.LusztigSpecialisation.IsColouredInvariant.widen`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_of_rename`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_mul_of_splitCurl`
-/

noncomputable section

open TensorProduct

namespace Canon.EnhancedYangBaxterOperator

attribute [local instance] free_tensorPower

/-- The trace of an operator beside a new strand against maps on the places. -/
theorem trace_snocEquiv_mul_map {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] {n : ℕ}
    (X : Module.End k (⨂[k] _ : Fin n, V)) {Y : Module.End k (⨂[k] _ : Fin (n + 1), V)}
    (hY : (snocEquiv n).conj Y = X.rTensor V) (f : Fin (n + 1) → Module.End k V) :
    LinearMap.trace k (⨂[k] _ : Fin (n + 1), V) (Y * PiTensorProduct.map f) =
      LinearMap.trace k (⨂[k] _ : Fin n, V) (X * PiTensorProduct.map fun i => f i.castSucc) *
        LinearMap.trace k V (f (Fin.last n)) := by
  rw [← LinearMap.trace_conj' _ (snocEquiv n), Module.End.mul_eq_comp, LinearEquiv.conj_comp,
    hY, snocEquiv_conj_map, LinearMap.rTensor_comp_map, LinearMap.trace_tensorProduct']
  rfl

end Canon.EnhancedYangBaxterOperator

namespace Canon.LusztigSpecialisation

open BraidGroup (toPerm_inclusion_castSucc toPerm_inclusion_last)

variable {I : Type*} [Fintype I] {D : CartanDatum I} {J : Type*} [Fintype J] {g : J → I → ℕ}
  {k : Type} [Field k] [CharZero k] {ζ s : kˣ}

/-- A new strand beside a braid multiplies the coloured number by the quantum dimension of its
colour. -/
theorem IsColouredInvariant.widen (hD : D.IsFiniteType) {n : ℕ} {β : BraidGroup n}
    {colour : Fin n → J} {x : k}
    (hx : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β colour x) (j : J) :
    IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j))
      (BraidGroup.inclusion n.le_succ β) (Fin.snoc colour j)
      (x * D.weylQuantumDimension ζ (g j)) := by
  classical
  obtain ⟨-, hfd, hV, hc, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  have : ∀ j, FiniteDimensional k (WeylModule D ζ (g j)) := fun j => finiteDimensional_weylModule hD
  obtain ⟨hs, hw, hT, -, -⟩ := id hR
  obtain rfl := hR.eq_of_isFiniteType hD (isRMatrixAction_rMatrixOperator hD hw hT hT hs)
  obtain ⟨ρ', hρ'⟩ := hR.exists_braidHom_weylProduct g hD
    (bijective_rMatrixOperator (s := s) hD hw hT hT) (n + 1)
  refine .of_trace ⟨hD, hfd, hV, fun p => ?_, word, _, ρ', hR, hρ', ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last p with ⟨q, rfl⟩ | rfl
    · rw [toPerm_inclusion_castSucc _ β]
      simpa using hc q
    · rw [toPerm_inclusion_last _ β]
  · rw [EnhancedYangBaxterOperator.trace_snocEquiv_mul_map _
      (EnhancedYangBaxterOperator.snocEquiv_conj_inclusion hρ hρ' β)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, trace_colouredPivot]
    rfl

/-- Colours may be renamed along any map, as the number only sees the module on each strand. -/
theorem IsColouredInvariant.eq_of_rename {J' : Type*} [Fintype J'] (hD : D.IsFiniteType)
    (φ : J' → J) {n : ℕ} {β : BraidGroup n} {colour : Fin n → J'}
    {x y : k} (hx : IsColouredInvariant D ζ s (fun i => WeylModule D ζ (g (φ i))) β colour x)
    (hy : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j)) β (φ ∘ colour) y) :
    x = y := by
  classical
  obtain ⟨-, -, -, hc, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  obtain ⟨-, -, -, -, word', R', ρ', hR', hρ', rfl⟩ := hy.exists_eq_trace
  have : ∀ j, FiniteDimensional k (WeylModule D ζ (g j)) := fun j => finiteDimensional_weylModule hD
  obtain ⟨hs, hw, -, -, -⟩ := id hR
  obtain ⟨-, -, hT', -, -⟩ := id hR'
  have hR'' := isRMatrixAction_rMatrixOperator hD hw hT' hT' hs
  obtain rfl := hR'.eq_of_isFiniteType hD hR''
  let ι : (∀ i, WeylModule D ζ (g (φ i))) →ₗ[LusztigSpecialisation D ζ]
      (∀ j, WeylModule D ζ (g j)) :=
    ∑ i, LinearMap.single _ (fun j => WeylModule D ζ (g j)) (φ i) ∘ₗ LinearMap.proj i
  let π : (∀ j, WeylModule D ζ (g j)) →ₗ[k] (∀ i, WeylModule D ζ (g (φ i))) :=
    LinearMap.pi fun i => LinearMap.proj (φ i)
  have hι₀ : ∀ i a, ι (Pi.single i a) =
      Pi.single (M := fun j => WeylModule D ζ (g j)) (φ i) a := fun i a => by
    simp only [ι, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.coe_single]
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
    simp
  set ι' := ι.restrictScalars k
  have hP : ∀ i, colouredPivot D ζ (fun j => WeylModule D ζ (g j)) (φ i) =
      ι' ∘ₗ colouredPivot D ζ (fun i => WeylModule D ζ (g (φ i))) i ∘ₗ π :=
    fun i => LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, colouredPivot_apply]
      exact (hι₀ i _).symm
  let I' : (⨂[k] _ : Fin n, ∀ i, WeylModule D ζ (g (φ i))) →ₗ[k]
      ⨂[k] _ : Fin n, ∀ j, WeylModule D ζ (g j) := PiTensorProduct.map fun _ => ι'
  have hcomm : ∀ i, (ρ' (BraidGroup.σ i) : Module.End k _) ∘ₗ I' =
      I' ∘ₗ (ρ (BraidGroup.σ i) : Module.End k _) := fun i => by
    rw [hρ, hρ']
    refine pairMap_mul_map_of_comp _ ι' (TensorProduct.ext' fun a b => ?_)
    have h := LinearMap.congr_fun (hR.comp_map hR'' ι ι) (a ⊗ₜ b)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
    rw [h]
    exact (TensorProduct.map_comm _ _ _).symm
  have hall : ∀ γ : BraidGroup n, (ρ' γ : Module.End k _) ∘ₗ I' =
      I' ∘ₗ (ρ γ : Module.End k _) := fun γ => by
    induction γ using BraidGroup.induction_on with
    | one => simp only [map_one, Units.val_one]; rfl
    | σ_mul i b hb =>
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Module.End.mul_eq_comp,
        LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc]
      rfl
    | inv_σ_mul i b hb =>
      have h : (((ρ' (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ) : Module.End k _) ∘ₗ I' =
          I' ∘ₗ (((ρ (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ) : Module.End k _) :=
        LinearMap.ext fun z => by
          have e := LinearMap.congr_fun (hcomm i)
            ((((ρ (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ) : Module.End k _) z)
          simp only [LinearMap.comp_apply, ← Module.End.mul_apply, Units.mul_inv,
            Module.End.one_apply] at e ⊢
          rw [← e, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_inv, map_inv,
        Module.End.mul_eq_comp, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc, h,
        LinearMap.comp_assoc]
      rfl
  have hK : (PiTensorProduct.map fun p =>
      colouredPivot D ζ (fun j => WeylModule D ζ (g j)) ((φ ∘ colour) p)) =
      I' ∘ₗ (PiTensorProduct.map fun p =>
        colouredPivot D ζ (fun i => WeylModule D ζ (g (φ i))) (colour p)) ∘ₗ
      PiTensorProduct.map fun _ => π := by
    rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    exact congrArg _ (funext fun p => hP (colour p))
  -- on the colours of the strands `π` is a left inverse of `ι'`
  set K := PiTensorProduct.map fun p =>
    colouredPivot D ζ (fun i => WeylModule D ζ (g (φ i))) (colour p) with hK'
  set X := (PiTensorProduct.map fun _ : Fin n => π) ∘ₗ I'
  let e : J' → Module.End k (∀ i, WeylModule D ζ (g (φ i))) := fun i =>
    LinearMap.single k (fun i => WeylModule D ζ (g (φ i))) i ∘ₗ LinearMap.proj i
  set E := PiTensorProduct.map fun p => e (colour p) with hE'
  have hEK : E * K = K := by
    rw [hE', hK', Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
    exact congrArg _ (funext fun p => LinearMap.ext fun v => by
      simp [e, colouredPivot_apply])
  have hKXE : K * (X * E) = K := by
    simp only [X, I', hE', hK', Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
    exact congrArg _ (funext fun p => LinearMap.ext fun v => by
      simp [e, π, ι', colouredPivot_apply, hι₀])
  have hKρ : (ρ β : Module.End k _) * K = K * (ρ β : Module.End k _) := by
    rw [hK', hR.braidHom_mul_map_colouredPivot hD hρ β colour]
    exact congrArg (fun c : Fin n → J' => PiTensorProduct.map (fun p =>
      colouredPivot D ζ (fun i => WeylModule D ζ (g (φ i))) (c p)) * (ρ β : Module.End k _))
      (funext fun p => by simpa using (hc ((BraidGroup.toPerm β).symm p)).symm)
  conv_rhs => rw [Module.End.mul_eq_comp, hK, ← LinearMap.comp_assoc, hall, LinearMap.comp_assoc]
  refine Eq.trans ?_ (LinearMap.trace_comp_comm' _ I').symm
  simp only [LinearMap.comp_assoc, ← Module.End.mul_eq_comp]
  calc LinearMap.trace k _ ((ρ β : Module.End k _) * K)
      = LinearMap.trace k _ ((ρ β : Module.End k _) * (K * (X * E))) := by rw [hKXE]
    _ = LinearMap.trace k _ (K * (ρ β : Module.End k _) * X * E) := by
        rw [← mul_assoc _ K, hKρ, ← mul_assoc]
    _ = LinearMap.trace k _ ((E * K) * ((ρ β : Module.End k _) * X)) := by
        rw [LinearMap.trace_mul_comm]; simp only [mul_assoc]
    _ = LinearMap.trace k _ ((ρ β : Module.End k _) * (K * X)) := by
        rw [hEK, ← mul_assoc, ← hKρ, mul_assoc]

/-- At every parameter a braid beside a curl of a new colour has the product of the two coloured
numbers. -/
theorem IsColouredInvariant.eq_mul_of_splitCurl (hD : D.IsFiniteType)
    (hs : s ^ D.weightDenominator = ζ) {J' : Type*} [Fintype J'] {φ : J' → J}
    {n : ℕ} {β : BraidGroup n} {colour : Fin n → J'} (j : J) (o : Bool)
    {xB xA xC : k}
    (hB : IsColouredInvariant D ζ s (fun j => WeylModule D ζ (g j))
      (BraidGroup.stabilization n.succ_pos (BraidGroup.inclusion n.le_succ β) o)
      (Fin.snoc (Fin.snoc (φ ∘ colour) j) j) xB)
    (hA : IsColouredInvariant D ζ s (fun i => WeylModule D ζ (g (φ i))) β colour xA)
    (hC : IsColouredInvariant D ζ s (fun _ : Unit => WeylModule D ζ (g j))
      (BraidGroup.stabilization (n := 1) Nat.one_pos 1 o) (fun _ => ()) xC) :
    xB = xA * xC := by
  classical
  have hcol : ∀ p, (φ ∘ colour) (BraidGroup.toPerm β p) = (φ ∘ colour) p :=
    fun p => congrArg φ (hA.2.2.2.1 p)
  obtain ⟨x, hx⟩ := exists_isColouredInvariant_weylModule g hD hs β (φ ∘ colour) hcol
  obtain rfl := hA.eq_of_rename hD φ hx
  clear hA
  set ζ₀ : (RatFunc ℚ)ˣ := qVar ^ D.weightDenominator with hζ₀
  have hq : Function.Injective (evalLaurent (qVar : (RatFunc ℚ)ˣ)) := by
    simpa using evalLaurent_qVar_pow_injective one_pos
  have hζ₀inj : Function.Injective (evalLaurent ζ₀) :=
    evalLaurent_qVar_pow_injective D.weightDenominator_pos
  obtain ⟨z, hz⟩ := exists_isColouredInvariant_weylModule g hD (s := qVar) hζ₀.symm β
    (φ ∘ colour) hcol
  have hzB := (hz.widen hD j).stabilisation hζ₀inj hD hζ₀.symm o
  simp only [Fin.snoc_last] at hzB
  obtain ⟨u, hu⟩ := exists_isColouredInvariant_weylModule (fun _ : Unit => g j) hD (s := qVar)
    hζ₀.symm (1 : BraidGroup 1) (fun _ => ()) fun _ => rfl
  have hzC := hu.stabilisation hζ₀inj hD hζ₀.symm o
  rw [show Fin.snoc (α := fun _ => Unit) (fun _ : Fin 1 => ()) () = fun _ => () from rfl,
    hu.eq_prod_one, Fin.prod_univ_one] at hzC
  obtain ⟨P, d, hP⟩ := exists_fraction_isColouredInvariant g hD
    (BraidGroup.stabilization n.succ_pos (BraidGroup.inclusion n.le_succ β) o)
    (Fin.snoc (Fin.snoc (φ ∘ colour) j) j)
  obtain ⟨P₁, d₁, hP₁⟩ := exists_fraction_isColouredInvariant g hD β (φ ∘ colour)
  obtain ⟨P₂, d₂, hP₂⟩ := exists_fraction_isColouredInvariant (fun _ : Unit => g j) hD
    (BraidGroup.stabilization (n := 1) Nat.one_pos 1 o) (fun _ => ())
  have hcross : P * d₁ * d₂ = P₁ * P₂ * d := hq <| by
    simp only [map_mul]
    rw [← (hP _ _ _ hzB).2, ← (hP₁ _ _ _ hz).2, ← (hP₂ _ _ _ hzC).2, CartanDatum.weylQuantumDimension, CartanDatum.quantumDimension]
    ring
  obtain ⟨hd, e⟩ := hP _ _ _ hB
  obtain ⟨hd₁, e₁⟩ := hP₁ _ _ _ hx
  obtain ⟨hd₂, e₂⟩ := hP₂ _ _ _ hC
  refine mul_right_cancel₀ (mul_ne_zero hd (mul_ne_zero hd₁ hd₂)) ?_
  calc xB * (evalLaurent s d * (evalLaurent s d₁ * evalLaurent s d₂))
      = evalLaurent s (P * d₁ * d₂) := by simp only [map_mul, ← e]; ring
    _ = evalLaurent s (P₁ * P₂ * d) := by rw [hcross]
    _ = _ := by simp only [map_mul, ← e₁, ← e₂]; ring

end Canon.LusztigSpecialisation

end
