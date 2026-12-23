import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Operator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.PlacesSpan
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TypeOne.Knot

/-!
# Coloured numbers are additive along exact sequences in one colour

A map of modules intertwines the actions of the braid groups by R-matrices. So, for a short exact
sequence at the colour of one component, the trace of the braid against the pivots is triangular
in the splitting of the strands of that component: the mixed blocks do not meet the diagonal, as
the braid permutes these strands in one cycle, and the two remaining blocks are the numbers of
the submodule and of the quotient.

## Main results

* `Canon.LusztigSpecialisation.braidHom_comp_map`
* `Canon.LusztigSpecialisation.IsColouredInvariant.eq_add_of_exact`
-/

noncomputable section

open TensorProduct Function

namespace Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I}

section Hom

variable {A B W : Type} [AddCommGroup A] [Module k A] [Module (LusztigSpecialisation D ζ) A]
  [IsScalarTower k (LusztigSpecialisation D ζ) A] [AddCommGroup B] [Module k B]
  [Module (LusztigSpecialisation D ζ) B] [IsScalarTower k (LusztigSpecialisation D ζ) B]
  [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
  [IsScalarTower k (LusztigSpecialisation D ζ) W]
  [FiniteDimensional k A] [FiniteDimensional k B] [FiniteDimensional k W]

omit [FiniteDimensional k A] in
/-- A map of modules intertwines the actions of the braid groups by R-matrices. -/
theorem braidHom_comp_map (hD : D.IsFiniteType) (e : A →ₗ[LusztigSpecialisation D ζ] W)
    {word' : List I} {R : A ⊗[k] A →ₗ[k] A ⊗[k] A} {R' : W ⊗[k] W →ₗ[k] W ⊗[k] W}
    (hR : IsRMatrixAction D ζ s word A A R) (hR' : IsRMatrixAction D ζ s word' W W R') {n : ℕ}
    {ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, A))ˣ}
    {ρ' : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, W))ˣ}
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, A)) =
      pairMap ((TensorProduct.comm k A A).toLinearMap ∘ₗ R)
        (EnhancedYangBaxterOperator.left_ne_right i))
    (hρ' : ∀ i, (ρ' (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, W)) =
      pairMap ((TensorProduct.comm k W W).toLinearMap ∘ₗ R')
        (EnhancedYangBaxterOperator.left_ne_right i)) (γ : BraidGroup n) :
    (ρ' γ : Module.End k _) ∘ₗ PiTensorProduct.map (fun _ : Fin n => e.restrictScalars k) =
      PiTensorProduct.map (fun _ : Fin n => e.restrictScalars k) ∘ₗ
        (ρ γ : Module.End k _) := by
  classical
  obtain ⟨hs, hw, -, -, -⟩ := id hR
  obtain ⟨-, -, hW, -, -⟩ := id hR'
  have hR'' := isRMatrixAction_rMatrixOperator hD hw hW hW hs
  obtain rfl := hR'.eq_of_isFiniteType hD hR''
  set E : (⨂[k] _ : Fin n, A) →ₗ[k] ⨂[k] _ : Fin n, W :=
    PiTensorProduct.map fun _ : Fin n => e.restrictScalars k
  have hcomm : ∀ i, (ρ' (BraidGroup.σ i) : Module.End k _) ∘ₗ E =
      E ∘ₗ (ρ (BraidGroup.σ i) : Module.End k _) := fun i => by
    rw [hρ, hρ']
    refine pairMap_mul_map_of_comp _ (e.restrictScalars k) (TensorProduct.ext' fun a b => ?_)
    have h := LinearMap.congr_fun (hR.comp_map hR'' e e) (a ⊗ₜ b)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
    rw [h]
    exact (TensorProduct.map_comm _ _ _).symm
  induction γ using BraidGroup.induction_on with
  | one => simp only [map_one, Units.val_one]; rfl
  | σ_mul i b hb =>
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc, hcomm, LinearMap.comp_assoc]
    rfl
  | inv_σ_mul i b hb =>
    have h : (((ρ' (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ) : Module.End k _) ∘ₗ E =
        E ∘ₗ (((ρ (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ) : Module.End k _) :=
      LinearMap.ext fun z => by
        have h := LinearMap.congr_fun (hcomm i)
          ((((ρ (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ) : Module.End k _) z)
        simp only [LinearMap.comp_apply, ← Module.End.mul_apply, Units.mul_inv,
          Module.End.one_apply] at h ⊢
        rw [← h, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul, map_inv, map_inv,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, hb, ← LinearMap.comp_assoc, h,
      LinearMap.comp_assoc]
    rfl

omit [FiniteDimensional k B] in
/-- The swap after the R-matrix and its inverse carry products of elements of the images of two
maps of modules to combinations of such products, exchanged. -/
theorem comm_rMatrix_tmul_mem (hD : D.IsFiniteType) (hw : D.IsLongestWord word)
    (hs : s ^ D.weightDenominator = ζ) (hA : IsTypeOne D ζ A) (hB : IsTypeOne D ζ B)
    (hW : IsTypeOne D ζ W) (e : A →ₗ[LusztigSpecialisation D ζ] W)
    (f : B →ₗ[LusztigSpecialisation D ζ] W) (c : (W ⊗[k] W) ≃ₗ[k] (W ⊗[k] W))
    (hc : c.toLinearMap = (TensorProduct.comm k W W).toLinearMap ∘ₗ rMatrixOperator word s hW hW)
    (a : A) (b : B) :
    c (e a ⊗ₜ f b) ∈ Submodule.map₂ (TensorProduct.mk k W W)
        (LinearMap.range (f.restrictScalars k)) (LinearMap.range (e.restrictScalars k)) ∧
      c.symm (f b ⊗ₜ e a) ∈ Submodule.map₂ (TensorProduct.mk k W W)
        (LinearMap.range (e.restrictScalars k)) (LinearMap.range (f.restrictScalars k)) := by
  let c₀ := (LinearEquiv.ofBijective _
    (bijective_rMatrixOperator (s := s) hD hw hA hB)).trans (TensorProduct.comm k A B)
  have hnat : ∀ z, c (TensorProduct.map (e.restrictScalars k) (f.restrictScalars k) z) =
      TensorProduct.map (f.restrictScalars k) (e.restrictScalars k) (c₀ z) := fun z => by
    have h := LinearMap.congr_fun ((isRMatrixAction_rMatrixOperator hD hw hA hB hs).comp_map
      (isRMatrixAction_rMatrixOperator hD hw hW hW hs) e f) z
    rw [show c _ = _ from LinearMap.congr_fun hc _]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h ⊢
    rw [h]
    exact (TensorProduct.map_comm _ _ _).symm
  have hmem : ∀ {P Q : Type} [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]
      (p : P →ₗ[k] W) (q : Q →ₗ[k] W) (z : P ⊗[k] Q), TensorProduct.map p q z ∈
        Submodule.map₂ (TensorProduct.mk k W W) (LinearMap.range p) (LinearMap.range q) := by
    intro P Q _ _ _ _ p q z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      exact Submodule.apply_mem_map₂ (f := TensorProduct.mk k W W) ⟨x, rfl⟩ ⟨y, rfl⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  constructor
  · have h := hnat (a ⊗ₜ b)
    rw [TensorProduct.map_tmul] at h
    exact h ▸ hmem _ _ _
  · have h := hnat (c₀.symm (b ⊗ₜ a))
    rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul, ← LinearEquiv.eq_symm_apply] at h
    exact h ▸ hmem _ _ _

end Hom

variable {J : Type} [Fintype J] [DecidableEq J] {V V' V'' : J → Type}
  [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] [∀ j, Module (LusztigSpecialisation D ζ) (V j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V j)]
  [∀ j, AddCommGroup (V' j)] [∀ j, Module k (V' j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V' j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V' j)]
  [∀ j, AddCommGroup (V'' j)] [∀ j, Module k (V'' j)]
  [∀ j, Module (LusztigSpecialisation D ζ) (V'' j)]
  [∀ j, IsScalarTower k (LusztigSpecialisation D ζ) (V'' j)]

omit [Fintype J] in
/-- **A coloured number is additive along a short exact sequence of the modules at one colour.**
The positions of that colour form one cycle of the braid, and the maps are bijective at the other
colours. -/
theorem IsColouredInvariant.eq_add_of_exact (hD : D.IsFiniteType) {n : ℕ} {β : BraidGroup n}
    {colour : Fin n → J} {j₀ : J} (hj₀ : ∃ p, colour p = j₀)
    (hcycle : ∀ p q, colour p = j₀ → colour q = j₀ → (BraidGroup.toPerm β).SameCycle p q)
    (f : ∀ j, V' j →ₗ[LusztigSpecialisation D ζ] V j)
    (g : ∀ j, V j →ₗ[LusztigSpecialisation D ζ] V'' j)
    (hf : Function.Injective (f j₀)) (hfg : Function.Exact (f j₀) (g j₀))
    (hg : Function.Surjective (g j₀))
    (hother : ∀ j, j ≠ j₀ → Function.Bijective (f j) ∧ Function.Bijective (g j))
    {x x' x'' : k} (hx : IsColouredInvariant D ζ s V β colour x)
    (hx' : IsColouredInvariant D ζ s V' β colour x')
    (hx'' : IsColouredInvariant D ζ s V'' β colour x'') : x = x' + x'' := by
  obtain ⟨-, hfd, hV, hc, word, R, ρ, hR, hρ, rfl⟩ := hx.exists_eq_trace
  obtain ⟨-, hfd', hV', -, word', R', ρ', hR', hρ', rfl⟩ := hx'.exists_eq_trace
  obtain ⟨-, hfd'', -, -, word'', R'', ρ'', hR'', hρ'', rfl⟩ := hx''.exists_eq_trace
  obtain ⟨hs, hw, hT, -, -⟩ := id hR
  obtain ⟨-, -, hT', -, -⟩ := id hR'
  -- linear left inverses of the inclusions and sections of the projections
  have hfinj : ∀ j, Function.Injective (f j) := fun j => by
    by_cases e : j = j₀
    · exact e ▸ hf
    · exact (hother j e).1.1
  choose r hr using fun j => ((f j).restrictScalars k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hfinj j))
  have hrf : ∀ j y, r j (f j y) = y := fun j y => LinearMap.congr_fun (hr j) y
  choose s₀ hs₀ using fun j => ((g j).restrictScalars k).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (by
      by_cases e : j = j₀
      · exact e ▸ hg
      · exact (hother j e).2.2))
  let t : ∀ j, V'' j →ₗ[k] V j := fun j =>
    if j = j₀ then (LinearMap.id - (f j).restrictScalars k ∘ₗ r j) ∘ₗ s₀ j else s₀ j
  have hsplit : ∀ v, f j₀ (r j₀ v) + t j₀ (g j₀ v) = v := fun v => by
    obtain ⟨y, hy⟩ := (hfg (v - s₀ j₀ (g j₀ v))).1 (by
      rw [map_sub, show g j₀ (s₀ j₀ (g j₀ v)) = g j₀ v from LinearMap.congr_fun (hs₀ j₀) _,
        sub_self])
    have e : v = f j₀ y + s₀ j₀ (g j₀ v) := by rw [hy, sub_add_cancel]
    simp only [t, if_pos, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.coe_restrictScalars]
    conv_lhs => enter [1]; rw [e, map_add, map_add, hrf]
    conv_rhs => rw [e]
    abel
  have hgt : ∀ j y, g j (t j y) = y := fun j y => by
    have h := LinearMap.congr_fun (hs₀ j) y
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.id_apply] at h
    by_cases e : j = j₀
    · subst e
      simp only [t, if_pos, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.coe_restrictScalars, map_sub, h, hfg.apply_apply_eq_zero, sub_zero]
    · simp only [t, if_neg e, h]
  have hfr : ∀ j, j ≠ j₀ → ∀ v, f j (r j v) = v := fun j e v => by
    obtain ⟨y, rfl⟩ := (hother j e).1.2 v
    rw [hrf]
  have htg : ∀ j, j ≠ j₀ → ∀ v, t j (g j v) = v := fun j e v => (hother j e).2.1 (hgt j _)
  -- the maps on the sums of all colours
  let ι : (∀ j, V' j) →ₗ[LusztigSpecialisation D ζ] (∀ j, V j) :=
    LinearMap.pi fun j => f j ∘ₗ LinearMap.proj j
  let π : (∀ j, V j) →ₗ[LusztigSpecialisation D ζ] (∀ j, V'' j) :=
    LinearMap.pi fun j => g j ∘ₗ LinearMap.proj j
  set ι' := ι.restrictScalars k
  set π' := π.restrictScalars k
  let r' : (∀ j, V j) →ₗ[k] (∀ j, V' j) := LinearMap.pi fun j => r j ∘ₗ LinearMap.proj j
  let t' : (∀ j, V'' j) →ₗ[k] (∀ j, V j) := LinearMap.pi fun j => t j ∘ₗ LinearMap.proj j
  let a : J → Module.End k (∀ l, V l) := fun j =>
    LinearMap.single k V j ∘ₗ ((f j).restrictScalars k ∘ₗ r j) ∘ₗ LinearMap.proj j
  let b : J → Module.End k (∀ l, V l) := fun j =>
    LinearMap.single k V j ∘ₗ (t j ∘ₗ (g j).restrictScalars k) ∘ₗ LinearMap.proj j
  set P := colouredPivot D ζ V
  have ha : ∀ j v, a j v = Pi.single j (f j (r j (v j))) := fun j v => rfl
  have hb : ∀ j v, b j v = Pi.single j (t j (g j (v j))) := fun j v => rfl
  have hsum : ∀ v, a j₀ v + b j₀ v = Pi.single j₀ (v j₀) := fun v => by
    rw [ha, hb, ← Pi.single_add, hsplit]
  have hab : ∀ j, j ≠ j₀ → ∀ v, b j v = a j v := fun j e v => by
    rw [ha, hb, htg j e, hfr j e]
  -- the two blocks that stay
  have hPa : ∀ j, P j ∘ₗ a j = ι' ∘ₗ colouredPivot D ζ V' j ∘ₗ r' := fun j => by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, P, colouredPivot_apply, ha, Pi.single_eq_same]
    refine funext fun l => ?_
    show _ = f l (Pi.single (M := V') j (pivotalElement D ζ • r j (v j)) l)
    rcases eq_or_ne l j with rfl | hl
    · simp
    · simp [Pi.single_eq_of_ne hl]
  have hPb : ∀ j, P j ∘ₗ b j = (P j ∘ₗ t') ∘ₗ π' := fun j => by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, P, colouredPivot_apply, hb, Pi.single_eq_same]
    rfl
  have hπP : ∀ j, π' ∘ₗ P j ∘ₗ t' = colouredPivot D ζ V'' j := fun j => by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, P, colouredPivot_apply]
    refine funext fun l => ?_
    show g l (Pi.single (M := V) j (pivotalElement D ζ • t j (v j)) l) = _
    rcases eq_or_ne l j with rfl | hl
    · simp [hgt]
    · simp [Pi.single_eq_of_ne hl]
  have hrι : r' ∘ₗ ι' = LinearMap.id := LinearMap.ext fun v => funext fun l => hrf l (v l)
  -- the expansion over the choices of a block on every strand
  let m : Fin n → Module.End k (∀ l, V l) := fun p => a (colour p)
  let m' : Fin n → Module.End k (∀ l, V l) := fun p => if colour p = j₀ then b j₀ else 0
  let term : Finset (Fin n) → k := fun S => LinearMap.trace k _
    ((ρ β : Module.End k _) * (PiTensorProduct.map (fun p => P (colour p)) *
      PiTensorProduct.map (S.piecewise m m')))
  have hP : ∀ p, P (colour p) = P (colour p) ∘ₗ (m + m') p := fun p => by
    refine LinearMap.ext fun v => ?_
    simp only [Pi.add_apply, LinearMap.comp_apply, LinearMap.add_apply, m, m']
    by_cases e : colour p = j₀
    · rw [if_pos e, e, hsum]
      simp [P, colouredPivot_apply]
    · rw [if_neg e, LinearMap.zero_apply, add_zero, ha, hfr _ e]
      simp [P, colouredPivot_apply]
  have hexp : LinearMap.trace k _ ((ρ β : Module.End k _) *
      PiTensorProduct.map (fun p => P (colour p))) = ∑ S : Finset (Fin n), term S := by
    have hm : PiTensorProduct.map (m + m') = ∑ S : Finset (Fin n),
        PiTensorProduct.map (S.piecewise m m') := by
      have h := (PiTensorProduct.mapMultilinear k (fun _ : Fin n => ∀ l, V l)
        (fun _ : Fin n => ∀ l, V l)).map_add_univ m m'
      simpa only [PiTensorProduct.mapMultilinear_apply] using h
    rw [show (fun p => P (colour p)) = fun p => P (colour p) ∘ₗ (m + m') p from funext hP,
      PiTensorProduct.map_comp, hm, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.mul_sum,
      map_sum]
  let S₀ : Finset (Fin n) := Finset.univ.filter fun p => colour p ≠ j₀
  have hS₀ : (Finset.univ : Finset (Fin n)) ≠ S₀ := fun e => by
    obtain ⟨p, hp⟩ := hj₀
    have h := Finset.mem_univ p
    rw [e, Finset.mem_filter] at h
    exact h.2 hp
  refine hexp.trans ?_
  rw [Fintype.sum_eq_add Finset.univ S₀ hS₀ fun S ⟨h₁, h₂⟩ => ?_]
  · congr 1
    · -- the submodules
      have h : PiTensorProduct.map (fun p => P (colour p)) *
          PiTensorProduct.map ((Finset.univ : Finset (Fin n)).piecewise m m') =
            PiTensorProduct.map (fun _ : Fin n => ι') ∘ₗ
              (PiTensorProduct.map (fun p => colouredPivot D ζ V' (colour p)) ∘ₗ
                PiTensorProduct.map (fun _ : Fin n => r')) := by
        rw [Finset.piecewise_univ, Module.End.mul_eq_comp, ← PiTensorProduct.map_comp,
          ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        exact congrArg _ (funext fun p => hPa (colour p))
      show LinearMap.trace k _ ((ρ β).val * _) = _
      rw [h, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
        braidHom_comp_map hD ι hR' hR hρ' hρ β, LinearMap.comp_assoc,
        LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.comp_assoc,
        ← PiTensorProduct.map_comp, hrι, PiTensorProduct.map_id, LinearMap.comp_id]
      rfl
    · -- the quotients
      have h : PiTensorProduct.map (fun p => P (colour p)) *
          PiTensorProduct.map (S₀.piecewise m m') =
            PiTensorProduct.map (fun p => P (colour p) ∘ₗ t') ∘ₗ
              PiTensorProduct.map (fun _ : Fin n => π') := by
        rw [Module.End.mul_eq_comp, ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
        refine congrArg _ (funext fun p => ?_)
        by_cases e : colour p = j₀
        · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [S₀, e])]
          simp only [m', if_pos e]
          rw [e, hPb]
        · rw [Finset.piecewise_eq_of_mem _ _ _ (by simp [S₀, e])]
          rw [show m p = b (colour p) from LinearMap.ext fun v => (hab _ e v).symm, hPb]
      show LinearMap.trace k _ ((ρ β).val * _) = _
      rw [h, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
        ← LinearMap.comp_assoc, ← braidHom_comp_map hD π hR hR'' hρ hρ'' β, LinearMap.comp_assoc,
        ← PiTensorProduct.map_comp]
      exact congrArg (fun F => LinearMap.trace k _ ((ρ'' β).val ∘ₗ PiTensorProduct.map F))
        (funext fun p => hπP (colour p))
  · -- the mixed blocks
    by_cases hoff : ∀ p, colour p ≠ j₀ → p ∈ S
    swap
    · push Not at hoff
      obtain ⟨p, hp, hpS⟩ := hoff
      have : PiTensorProduct.map (S.piecewise m m') = 0 := by
        rw [← PiTensorProduct.mapMultilinear_apply]
        refine MultilinearMap.map_coord_zero _ p ?_
        simp [Finset.piecewise_eq_of_notMem _ _ _ hpS, m', hp]
      show LinearMap.trace k _ _ = 0
      rw [this, mul_zero, mul_zero, map_zero]
    obtain ⟨p₀, hp₀, hp₀'⟩ : ∃ p, (colour p = j₀ ∧ p ∈ S) ∧ BraidGroup.toPerm β p ∉ S := by
      obtain ⟨p₁, hp₁, hp₁'⟩ : ∃ p, colour p = j₀ ∧ p ∈ S := by
        by_contra! hne
        exact h₂ (Finset.ext fun p => by
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h e => hne p e h, hoff p⟩)
      by_contra! hstep
      refine h₁ (Finset.eq_univ_of_forall fun q => ?_)
      by_cases hq : colour q = j₀
      · obtain ⟨i, -, rfl⟩ := (hcycle p₁ q hp₁ hq).exists_pow_eq'
        clear hq
        suffices colour ((BraidGroup.toPerm β ^ i) p₁) = j₀ ∧
            (BraidGroup.toPerm β ^ i) p₁ ∈ S from this.2
        induction i with
        | zero => exact ⟨hp₁, hp₁'⟩
        | succ i ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ⟨(hc _).trans ih.1, hstep _ ⟨ih.1, ih.2⟩⟩
      · exact hoff q hq
    -- the submodules that the marks name
    let M : (Fin n → Bool) → Fin n → Submodule k (∀ l, V l) := fun u p =>
      if u p then LinearMap.range ι' else ⊤
    let u : Fin n → Bool := fun p => decide (colour p = j₀ ∧ p ∈ S)
    have hbij := bijective_rMatrixOperator (s := s) hD hw hT hT
    obtain rfl := hR.eq_of_isFiniteType hD (isRMatrixAction_rMatrixOperator hD hw hT hT hs)
    let cR := (LinearEquiv.ofBijective _ hbij).trans
      (TensorProduct.comm k (∀ l, V l) (∀ l, V l))
    have hgen : ∀ i (u : Fin n → Bool) z, z ∈ placesSpan (M u) →
        (ρ (BraidGroup.σ i) : Module.End k _) z ∈
            placesSpan (M (u ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i))) ∧
          ((ρ (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ).val z ∈
            placesSpan (M (u ∘ Equiv.swap (BraidGroup.left i) (BraidGroup.right i))) := by
      intro i u z hz
      have hpair : ∀ a b : Bool, ∀ v ∈ (if a then LinearMap.range ι' else ⊤),
          ∀ w ∈ (if b then LinearMap.range ι' else ⊤),
          cR (v ⊗ₜ w) ∈ Submodule.map₂ (TensorProduct.mk k _ _)
              (if b then LinearMap.range ι' else ⊤) (if a then LinearMap.range ι' else ⊤) ∧
            cR.symm (w ⊗ₜ v) ∈ Submodule.map₂ (TensorProduct.mk k _ _)
              (if a then LinearMap.range ι' else ⊤) (if b then LinearMap.range ι' else ⊤) := by
        have htop : LinearMap.range ((LinearMap.id : (∀ l, V l) →ₗ[LusztigSpecialisation D ζ]
            (∀ l, V l)).restrictScalars k) = ⊤ := LinearMap.range_eq_top.2 fun v => ⟨v, rfl⟩
        intro a b v hv w hw'
        cases a <;> cases b <;>
          simp only [Bool.false_eq_true, if_false, if_true] at hv hw' ⊢
        · have := comm_rMatrix_tmul_mem hD hw hs hT hT hT LinearMap.id LinearMap.id cR rfl v w
          rw [htop] at this
          exact this
        · obtain ⟨w, rfl⟩ := hw'
          have := comm_rMatrix_tmul_mem hD hw hs hT hT' hT LinearMap.id ι cR rfl v w
          rw [htop] at this
          exact this
        · obtain ⟨v, rfl⟩ := hv
          have := comm_rMatrix_tmul_mem hD hw hs hT' hT hT ι LinearMap.id cR rfl v w
          rw [htop] at this
          exact this
        · obtain ⟨v, rfl⟩ := hv
          obtain ⟨w, rfl⟩ := hw'
          exact comm_rMatrix_tmul_mem hD hw hs hT' hT' hT ι ι cR rfl v w
      constructor
      · rw [hρ]
        exact pairMap_mem_placesSpan (M := M u) _ (fun v hv w hw' => (hpair _ _ v hv w hw').1) hz
      · rw [show ((ρ (BraidGroup.σ i))⁻¹ : (Module.End k _)ˣ).val =
            pairMap cR.symm.toLinearMap (EnhancedYangBaxterOperator.left_ne_right i) from
          Units.inv_eq_of_mul_eq_one_right (by
            rw [hρ]
            show pairMap cR.toLinearMap _ * _ = 1
            rw [← pairMap_mul, Module.End.mul_eq_comp, LinearEquiv.comp_coe,
              LinearEquiv.symm_trans_self]
            exact pairMap_one _)]
        exact pairMap_mem_placesSpan (M := M u) _ (fun v hv w hw' => (hpair _ _ w hw' v hv).2) hz
    have hmove : ∀ (γ : BraidGroup n) (u : Fin n → Bool) z, z ∈ placesSpan (M u) →
        (ρ γ : Module.End k _) z ∈
          placesSpan (M (u ∘ (BraidGroup.toPerm γ).symm)) := by
      intro γ
      induction γ using BraidGroup.induction_on with
      | one =>
        intro u z hz
        simp only [map_one, Units.val_one, Module.End.one_apply]
        exact hz
      | σ_mul i c hc' =>
        intro u z hz
        rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply, BraidGroup.toPerm_σ]
        exact (hgen i _ _ (hc' u z hz)).1
      | inv_σ_mul i c hc' =>
        intro u z hz
        rw [map_mul, map_mul, Units.val_mul, Module.End.mul_apply, map_inv, map_inv,
          BraidGroup.toPerm_σ]
        exact (hgen i _ _ (hc' u z hz)).2
    set q := S.piecewise m m'
    set Q := PiTensorProduct.map q
    set X : Module.End k (⨂[k] _ : Fin n, ∀ l, V l) :=
      (ρ β : Module.End k _) * (PiTensorProduct.map (fun p => P (colour p)) * Q)
    have hQQ : Q * Q = Q := by
      rw [Module.End.mul_eq_comp, ← PiTensorProduct.map_comp]
      refine congrArg _ (funext fun p => LinearMap.ext fun v => ?_)
      by_cases hpS : p ∈ S
      · simp [q, Finset.piecewise_eq_of_mem _ _ _ hpS, m, ha, hrf]
      · have e : colour p = j₀ := by_contra fun e => hpS (hoff p e)
        simp [q, Finset.piecewise_eq_of_notMem _ _ _ hpS, m', e, hb, hgt]
    have hQX : Q * X = 0 := LinearMap.ext fun z => by
      refine map_eq_zero_of_mem_placesSpan (M := M (u ∘ (BraidGroup.toPerm β).symm))
        (BraidGroup.toPerm β p₀) ?_ (hmove β u _ ?_)
      · intro w hw'
        have hu : u p₀ = true := by simp [u, hp₀]
        simp only [M, Function.comp_apply, Equiv.symm_apply_apply, hu, if_true] at hw'
        obtain ⟨w, rfl⟩ := hw'
        have e : colour (BraidGroup.toPerm β p₀) = j₀ := (hc p₀).trans hp₀.1
        rw [show q (BraidGroup.toPerm β p₀) = b j₀ by
          simp [q, Finset.piecewise_eq_of_notMem _ _ _ hp₀', m', e], hb]
        show Pi.single j₀ (t j₀ (g j₀ (f j₀ (w j₀)))) = 0
        rw [hfg.apply_apply_eq_zero, map_zero, Pi.single_zero]
      · show (PiTensorProduct.map (fun p => P (colour p)) ∘ₗ Q) z ∈ _
        rw [← PiTensorProduct.map_comp]
        refine map_mem_placesSpan (fun p w => ?_) z
        by_cases hp : colour p = j₀ ∧ p ∈ S
        · simp only [M, u, hp, and_self, decide_true, if_true, q,
            Finset.piecewise_eq_of_mem _ _ _ hp.2, m]
          rw [hPa]
          exact ⟨_, rfl⟩
        · simp only [M, u, hp, decide_false, Bool.false_eq_true, if_false]
          exact Submodule.mem_top
    show LinearMap.trace k _ X = 0
    have hX : X = X * Q := by simp only [X, mul_assoc, hQQ]
    rw [hX, LinearMap.trace_mul_comm, hQX, map_zero]

end Canon.LusztigSpecialisation

end
