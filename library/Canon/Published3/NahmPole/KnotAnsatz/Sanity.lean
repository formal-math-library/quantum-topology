/-
Tests of the ansatz for the fields along a knot.
-/
import Canon.Gauge.KapustinWitten.Sanity
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Torus
import Canon.Published3.NahmPole.KnotAnsatz
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for the ansatz along a knot

With the fields of the ansatz the Kapustin–Witten equations say `ΔQ = -(i / 2) [φ, φ*]`.  For
`SU(2)` the fields and this equation are those of the source, whose exact solution is one.  The
model solutions of the library have fields of this form.
-/

noncomputable section

namespace Published3.KnotAnsatzSanity

open KapustinWitten KapustinWitten.Sanity
open scoped Matrix Matrix.Norms.Frobenius

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The exterior covariant derivative of a one-form at a point, from the jets. -/
def extDeriv (A φ : OneJet (Matrix n n ℂ)) (κ l : Fin 4) : Matrix n n ℂ :=
  φ.2 κ l - φ.2 l κ + (A.1 κ * φ.1 l - φ.1 l * A.1 κ) - (A.1 l * φ.1 κ - φ.1 κ * A.1 l)

/-- In flat space the equations are seven: six for the two-form and one for the divergence. -/
theorem jetEquations_one_eq_zero_iff (A φ : OneJet (Matrix n n ℂ)) :
    jetEquations 1 0 A φ = 0 ↔
      (∀ p ∈ [((0, 1), (2, 3)), ((0, 2), (3, 1)), ((0, 3), (1, 2)), ((2, 3), (0, 1)),
          ((3, 1), (0, 2)), ((1, 2), ((0, 3) : Fin 4 × Fin 4))],
        A.2 p.1.1 p.1.2 - A.2 p.1.2 p.1.1 + (A.1 p.1.1 * A.1 p.1.2 - A.1 p.1.2 * A.1 p.1.1) -
          (φ.1 p.1.1 * φ.1 p.1.2 - φ.1 p.1.2 * φ.1 p.1.1) + extDeriv A φ p.2.1 p.2.2 = 0) ∧
      ∑ μ, (φ.2 μ μ + (A.1 μ * φ.1 μ - φ.1 μ * A.1 μ)) = 0 := by
  have hs := starTwo_one (extDeriv A φ) fun a b => by simp only [extDeriv]; abel
  have hX : ∀ a b, (jetEquations 1 0 A φ).1 a b = A.2 a b - A.2 b a +
    (A.1 a * A.1 b - A.1 b * A.1 a) -
      (φ.1 a * φ.1 b - φ.1 b * φ.1 a) + starTwo 1 (extDeriv A φ) a b := fun a b => rfl
  have hd : (jetEquations 1 0 A φ).2 = ∑ μ, (φ.2 μ μ + (A.1 μ * φ.1 μ - φ.1 μ * A.1 μ)) := by
    simp only [jetEquations, divergence, Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add,
      inv_one, Matrix.one_apply, ite_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have sk := equations_skew (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 A φ
  rw [Prod.ext_iff, hd]
  refine and_congr ⟨fun h p hp => ?_, fun h => funext fun a => funext fun b => ?_⟩ Iff.rfl
  · have h' : ∀ a b, (jetEquations 1 0 A φ).1 a b = 0 := fun a b => congrFun (congrFun h a) b
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [hX, hs.1] using h' 0 1
    · simpa only [hX, hs.2.1] using h' 0 2
    · simpa only [hX, hs.2.2.1] using h' 0 3
    · simpa only [hX, hs.2.2.2.1] using h' 2 3
    · simpa only [hX, hs.2.2.2.2.1] using h' 3 1
    · simpa only [hX, hs.2.2.2.2.2] using h' 1 2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have e1 : (jetEquations 1 0 A φ).1 0 1 = 0 := by rw [hX, hs.1]; exact h1
    have e2 : (jetEquations 1 0 A φ).1 0 2 = 0 := by rw [hX, hs.2.1]; exact h2
    have e3 : (jetEquations 1 0 A φ).1 0 3 = 0 := by rw [hX, hs.2.2.1]; exact h3
    have e4 : (jetEquations 1 0 A φ).1 2 3 = 0 := by rw [hX, hs.2.2.2.1]; exact h4
    have e5 : (jetEquations 1 0 A φ).1 3 1 = 0 := by rw [hX, hs.2.2.2.2.1]; exact h5
    have e6 : (jetEquations 1 0 A φ).1 1 2 = 0 := by rw [hX, hs.2.2.2.2.2]; exact h6
    have sk' : ∀ a b, (jetEquations 1 0 A φ).1 a b = 0 → (jetEquations 1 0 A φ).1 b a = 0 :=
      fun a b h => by rw [sk.1, h, neg_zero]
    fin_cases a <;> fin_cases b
    exacts [sk.2 0, e1, e2, e3, sk' _ _ e1, sk.2 1, e6, sk' _ _ e5, sk' _ _ e2, sk' _ _ e6, sk.2 2,
      e4, sk' _ _ e3, e5, sk' _ _ e4, sk.2 3]

/-- A purely algebraic form of the reduction. -/
theorem jetEquations_eq_zero_iff {D : Fin 4 → Matrix n n ℂ} {S : Fin 4 → Fin 4 → Matrix n n ℂ}
    {φ ψ : Matrix n n ℂ} {dφ dψ : Fin 4 → Matrix n n ℂ}
    (hD : ∀ μ ν, D μ * D ν = D ν * D μ) (hS : ∀ μ ν, S μ ν = S ν μ) (hS0 : ∀ μ, S 0 μ = 0)
    (h0 : dφ 0 = 0) (h0' : dψ 0 = 0)
    (h3 : dφ 3 = Complex.I • (D 3 * φ - φ * D 3))
    (h3' : dψ 3 = -Complex.I • (D 3 * ψ - ψ * D 3))
    (h12 : dφ 1 + Complex.I • dφ 2 = Complex.I • (D 1 * φ - φ * D 1) - (D 2 * φ - φ * D 2))
    (h12' : dψ 1 - Complex.I • dψ 2 = -Complex.I • (D 1 * ψ - ψ * D 1) - (D 2 * ψ - ψ * D 2)) :
    jetEquations 1 0 (![0, D 2, -D 1, 0], fun μ => ![0, S μ 2, -S μ 1, 0])
      (![D 3, (1 / 2 : ℂ) • (φ - ψ), (Complex.I / 2) • (φ + ψ), 0],
        fun μ => ![S μ 3, (1 / 2 : ℂ) • (dφ μ - dψ μ), (Complex.I / 2) • (dφ μ + dψ μ), 0]) = 0 ↔
      S 1 1 + S 2 2 + S 3 3 = -(Complex.I / 2) • (φ * ψ - ψ * φ) := by
  rw [jetEquations_one_eq_zero_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, extDeriv,
    Matrix.cons_val, Fin.sum_univ_four, hS0, h0, h0', h3, h3']
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
    mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, smul_zero, sub_self, mul_neg,
      neg_mul] at *
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  refine ⟨fun ⟨⟨_, _, _, _, _, h6⟩, _⟩ => ?_, fun h => ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rw [hD 2 1] at h6
    linear_combination (norm := skip) (-1 : ℂ) • h6
    match_scalars <;> ring
  · match_scalars <;>
      first | ring1 | linear_combination (1 / 2 : ℂ) * hI | linear_combination (-1 / 2 : ℂ) * hI
  · match_scalars <;> ring
  · linear_combination (norm := skip) (Complex.I / 2) • h12 + (Complex.I / 2) • h12'
    match_scalars <;>
      first | ring1 | linear_combination (1 / 2 : ℂ) * hI | linear_combination (-1 / 2 : ℂ) * hI
  · rw [hD 3 2, hS 3 1]
    match_scalars <;> ring
  · rw [hD 3 1, hS 3 2]
    match_scalars <;> ring
  · rw [hD 2 1]
    linear_combination (norm := skip) (-1 : ℂ) • h
    match_scalars <;> ring
  · linear_combination (norm := skip) (1 / 2 : ℂ) • h12 - (1 / 2 : ℂ) • h12'
    match_scalars <;> ring

omit [DecidableEq n] in
/-- A linear condition that holds for the values of the potential holds for its derivatives. -/
theorem linear_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Coord → Matrix n n ℂ} (L : Matrix n n ℂ →ₗ[ℝ] F) (hL : ∀ w, L (Q w) = 0) {z : Coord}
    (hQ : DifferentiableAt ℝ Q z) (v : Coord) : L (fderiv ℝ Q z v) = 0 := by
  have h := (L.toContinuousLinearMap.hasFDerivAt (x := Q z)).comp z hQ.hasFDerivAt
  have h0 : (L.toContinuousLinearMap ∘ Q) = fun _ => 0 := funext hL
  rw [h0] at h
  exact congrArg (fun M : Coord →L[ℝ] F => M v) (h.unique (hasFDerivAt_const 0 z))

/-- The complex coordinate across the knot, as a linear map. -/
def zetaCLM : Coord →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2)

theorem zetaCLM_apply (z : Coord) : zetaCLM z = ⟨z 1, z 2⟩ := by
  apply Complex.ext <;> simp [zetaCLM]

omit [DecidableEq n] in
/-- The derivative of the off-diagonal component. -/
theorem hasFDerivAt_knotRootField (α : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (e : ι → Matrix n n ℂ) (m : ι → ℕ)
    {Q : Coord → Matrix n n ℂ} {z : Coord} (hQ : DifferentiableAt ℝ Q z) :
    DifferentiableAt ℝ (knotRootField α e m Q) z ∧ ∀ v, fderiv ℝ (knotRootField α e m Q) z v =
      ∑ a, ((m a * zetaCLM z ^ (m a - 1) * zetaCLM v - zetaCLM z ^ m a * α a (fderiv ℝ Q z v)) *
        Real.exp (-α a (Q z))) • e a := by
  have h : ∀ a, ∃ C : Coord →L[ℝ] ℂ, HasFDerivAt (fun w : Coord =>
      (⟨w 1, w 2⟩ : ℂ) ^ m a * Real.exp (-α a (Q w))) C z ∧ ∀ v, C v =
        (m a * zetaCLM z ^ (m a - 1) * zetaCLM v - zetaCLM z ^ m a * α a (fderiv ℝ Q z v)) *
          Real.exp (-α a (Q z)) := fun a => by
    have h1 := (zetaCLM.hasFDerivAt (x := z)).pow (m a)
    have h2 : HasFDerivAt (fun w => α a (Q w))
        ((α a).toContinuousLinearMap.comp (fderiv ℝ Q z)) z :=
      ((α a).toContinuousLinearMap.hasFDerivAt (x := Q z)).comp z hQ.hasFDerivAt
    have h3 := (Complex.ofRealCLM.hasFDerivAt).comp z h2.neg.exp
    refine ⟨_, (h1.mul h3).congr_of_eventuallyEq (.of_forall fun w => ?_), fun v => ?_⟩
    · simp [zetaCLM_apply]
    · simp
      ring
  choose C hC hCv using h
  have hd : DifferentiableAt ℝ (knotRootField α e m Q) z :=
    DifferentiableAt.fun_sum fun a _ => (hC a).differentiableAt.smul_const (e a)
  refine ⟨hd, fun v => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    ((hC a).comp_hasDerivAt_of_eq 0 hline (by simp)).smul_const (e a)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  exact (h2.unique h1).trans (Finset.sum_congr rfl fun a _ => by rw [hCv])

omit [DecidableEq n] in
/-- The conjugate transpose has the conjugate transposes as derivatives. -/
theorem fderiv_conjTranspose {φ : Coord → Matrix n n ℂ} {z : Coord} (hφ : DifferentiableAt ℝ φ z) :
    DifferentiableAt ℝ (fun w => (φ w)ᴴ) z ∧
      ∀ v, fderiv ℝ (fun w => (φ w)ᴴ) z v = (fderiv ℝ φ z v)ᴴ := by
  let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := fun M => Mᴴ
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c M => by simp }
  have h : HasFDerivAt (fun w => (φ w)ᴴ) (L.toContinuousLinearMap.comp (fderiv ℝ φ z)) z :=
    (L.toContinuousLinearMap.hasFDerivAt (x := φ z)).comp z hφ.hasFDerivAt
  exact ⟨h.differentiableAt, fun v => congrArg (fun M : Coord →L[ℝ] Matrix n n ℂ => M v) h.fderiv⟩

/-- Second derivatives are symmetric, and vanish in a direction along which the function is
constant. -/
theorem fderiv_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Coord → F} {z : Coord}
    (hQ : ContDiffAt ℝ 2 Q z) (v w : Coord) :
    DifferentiableAt ℝ (fun x => fderiv ℝ Q x v) z ∧
      fderiv ℝ (fun x => fderiv ℝ Q x v) z w = fderiv ℝ (fun x => fderiv ℝ Q x w) z v ∧
      ((∀ x (s : ℝ), Q (x + s • v) = Q x) → fderiv ℝ (fun x => fderiv ℝ Q x v) z w = 0) := by
  have hQ2 : ContDiffAt ℝ 1 (fderiv ℝ Q) z := hQ.fderiv_right (by norm_num)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ Q) z := hQ2.differentiableAt (by simp)
  have hS : ∀ v w, fderiv ℝ (fun x => fderiv ℝ Q x v) z w = fderiv ℝ (fderiv ℝ Q) z w v :=
    fun v w => by
    rw [fderiv_clm_apply hd2 (differentiableAt_const _)]
    simp
  refine ⟨hd2.clm_apply (differentiableAt_const _), ?_, fun h => ?_⟩
  · rw [hS, hS]
    exact (hQ.isSymmSndFDerivAt (by simp)) _ _
  · have h1 : (fun x => fderiv ℝ Q x v) =ᶠ[nhds z] fun _ => 0 := by
      refine (hQ.eventually (by simp)).mono fun x hx => ?_
      have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have h1 := (hx.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      have h2 : (Q ∘ fun t : ℝ => x + t • v) = fun _ => Q x := funext fun t => h x t
      rw [h2] at h1
      exact h1.unique (hasDerivAt_const 0 (Q x))
    rw [h1.fderiv_eq, fderiv_const_apply, zero_apply]

/-- **The reduction of the equations.**  Let the potential `Q` have commuting skew-hermitian values
and not depend on `x⁰`, and let `eₐ` be root vectors, `[Q, eₐ] = i αₐ(Q) eₐ`.  Then the fields of
the ansatz solve the Kapustin–Witten equations at a point exactly if `ΔQ = -(i / 2) [φ, φ*]` there.
-/
theorem kapustinWitten_iff {α : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {e : ι → Matrix n n ℂ} {m : ι → ℕ}
    {Q : Coord → Matrix n n ℂ} {z : Coord} (hQ : ContDiffAt ℝ 2 Q z)
    (hcomm : ∀ w w', Q w * Q w' = Q w' * Q w) (hskew : ∀ w, (Q w)ᴴ = -Q w)
    (h0 : ∀ w (s : ℝ), Q (w + s • Pi.single 0 1) = Q w)
    (hroot : ∀ a w, Q w * e a - e a * Q w = (Complex.I * α a (Q w)) • e a) :
    jetEquations 1 0 (jet (knotConnection Q) z) (jet (knotHiggs (knotRootField α e m Q) Q) z) = 0 ↔
      ∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single μ 1)) z (Pi.single μ 1) =
        -(Complex.I / 2) • (knotRootField α e m Q z * (knotRootField α e m Q z)ᴴ -
          (knotRootField α e m Q z)ᴴ * knotRootField α e m Q z) := by
  set φ := knotRootField α e m Q with hφ
  have hQ1 : ∀ᶠ w in nhds z, DifferentiableAt ℝ Q w :=
    (hQ.eventually (by simp)).mono fun w hw => hw.differentiableAt (by simp)
  have hd := hQ1.self_of_nhds
  set D : Fin 4 → Matrix n n ℂ := fun μ => fderiv ℝ Q z (Pi.single μ 1) with hD
  set S : Fin 4 → Fin 4 → Matrix n n ℂ := fun μ ν =>
    fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single ν 1)) z (Pi.single μ 1) with hS
  have hsymm : ∀ μ ν, S μ ν = S ν μ := fun μ ν => (fderiv_fderiv hQ _ _).2.1
  have hS0 : ∀ μ, S 0 μ = 0 := fun μ => (hsymm 0 μ).trans ((fderiv_fderiv hQ _ _).2.2 h0)
  have hD0 : D 0 = 0 := by
    have hl : HasDerivAt (fun t : ℝ => z + t • (Pi.single 0 1 : Coord)) (Pi.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Coord)).const_add z
    have h1 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have h2 : (Q ∘ fun t : ℝ => z + t • (Pi.single 0 1 : Coord)) = fun _ => Q z :=
      funext fun t => h0 z t
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const 0 (Q z))
  have hDQ : ∀ μ w, D μ * Q w - Q w * D μ = 0 := fun μ w =>
    linear_fderiv ((LinearMap.mulRight ℝ (Q w)) - (LinearMap.mulLeft ℝ (Q w)))
      (fun w' => sub_eq_zero.2 (hcomm w' w)) hd _
  have hDD : ∀ μ ν, D μ * D ν = D ν * D μ := fun μ ν => sub_eq_zero.1 <|
    linear_fderiv ((LinearMap.mulLeft ℝ (D μ)) - (LinearMap.mulRight ℝ (D μ))) (hDQ μ) hd _
  have hDe : ∀ μ a, D μ * e a - e a * D μ = (Complex.I * α a (D μ)) • e a := fun μ a => by
    let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
      { toFun := fun X => X * e a - e a * X - (Complex.I * α a X) • e a
        map_add' := fun X Y => by
          simp only [add_mul, mul_add, map_add, Complex.ofReal_add, add_smul]
          abel
        map_smul' := fun c X => by
          simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, Complex.ofReal_mul,
            RingHom.id_apply, smul_sub, ← mul_assoc, mul_comm Complex.I (c : ℂ)]
          simp only [mul_assoc, mul_smul (c : ℂ), Complex.coe_smul] }
    exact sub_eq_zero.1 (linear_fderiv L (fun w => sub_eq_zero.2 (hroot a w)) hd _)
  have hDs : ∀ μ, (D μ)ᴴ = -D μ := fun μ => by
    let L : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ :=
      { toFun := fun M => Mᴴ + M
        map_add' := fun X Y => by rw [Matrix.conjTranspose_add]; abel
        map_smul' := fun c M => by simp }
    exact eq_neg_of_add_eq_zero_left
      (linear_fderiv L (fun w => by simp [L, hskew w]) hd _)
  obtain ⟨hdφ, hφv⟩ := hasFDerivAt_knotRootField α e m hd
  obtain ⟨-, hψv⟩ := fderiv_conjTranspose hdφ
  have hφD : ∀ μ, D μ * φ z - φ z * D μ = ∑ a, (Complex.I * (zetaCLM z ^ m a * α a (D μ)) *
      Real.exp (-α a (Q z))) • e a := fun μ => by
    simp only [hφ, knotRootField, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, hDe, smul_smul, zetaCLM_apply]
    exact Finset.sum_congr rfl fun a _ => by congr 1; ring
  have hz : zetaCLM (Pi.single 0 1) = 0 ∧ zetaCLM (Pi.single 1 1) = 1 ∧
      zetaCLM (Pi.single 2 1) = Complex.I ∧ zetaCLM (Pi.single 3 1) = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [zetaCLM_apply] <;> apply Complex.ext <;> simp
  have e0 : fderiv ℝ φ z (Pi.single 0 1) = 0 := by
    rw [hφv]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : α a (fderiv ℝ Q z (Pi.single 0 1)) = 0 := (congrArg (α a) hD0).trans (map_zero _)
    simp [hz.1, this]
  have e3 : fderiv ℝ φ z (Pi.single 3 1) = Complex.I • (D 3 * φ z - φ z * D 3) := by
    rw [hφv, hφD, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, hz.2.2.2]
    congr 1
    linear_combination (-zetaCLM z ^ m a * α a (D 3) * Real.exp (-α a (Q z)) : ℂ) * Complex.I_sq
  have e12 : fderiv ℝ φ z (Pi.single 1 1) + Complex.I • fderiv ℝ φ z (Pi.single 2 1) =
      Complex.I • (D 1 * φ z - φ z * D 1) - (D 2 * φ z - φ z * D 2) := by
    rw [hφv, hφv, hφD, hφD, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, smul_smul, ← add_smul, ← sub_smul, hz.2.1, hz.2.2.1]
    congr 1
    linear_combination ((m a * zetaCLM z ^ (m a - 1) - zetaCLM z ^ m a * α a (D 1)) *
      Real.exp (-α a (Q z)) : ℂ) * Complex.I_sq
  have hbr : ∀ μ, (D μ * φ z - φ z * D μ)ᴴ = D μ * (φ z)ᴴ - (φ z)ᴴ * D μ := fun μ => by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hDs, mul_neg,
      neg_mul]
    abel
  have hjA : jet (knotConnection Q) z = (![0, D 2, -D 1, 0], fun μ => ![0, S μ 2, -S μ 1, 0]) := by
    refine Prod.ext rfl (funext fun μ => funext fun ν => ?_)
    fin_cases ν
    · exact congrArg (fun M : Coord →L[ℝ] Matrix n n ℂ => M (Pi.single μ 1)) (fderiv_const_apply 0)
    · rfl
    · exact congrArg (fun M : Coord →L[ℝ] Matrix n n ℂ => M (Pi.single μ 1))
        (fderiv_fun_neg (f := fun w => fderiv ℝ Q w (Pi.single 1 1)))
    · exact congrArg (fun M : Coord →L[ℝ] Matrix n n ℂ => M (Pi.single μ 1)) (fderiv_const_apply 0)
  have hdψ := (fderiv_conjTranspose hdφ).1
  have hjφ : jet (knotHiggs φ Q) z = (![D 3, (1 / 2 : ℂ) • (φ z - (φ z)ᴴ),
      (Complex.I / 2) • (φ z + (φ z)ᴴ), 0], fun μ => ![S μ 3,
      (1 / 2 : ℂ) • (fderiv ℝ φ z (Pi.single μ 1) - (fderiv ℝ φ z (Pi.single μ 1))ᴴ),
      (Complex.I / 2) • (fderiv ℝ φ z (Pi.single μ 1) + (fderiv ℝ φ z (Pi.single μ 1))ᴴ), 0]) := by
    refine Prod.ext rfl (funext fun μ => funext fun ν => ?_)
    fin_cases ν
    · rfl
    · refine (congrArg (fun M : Coord →L[ℝ] Matrix n n ℂ => M (Pi.single μ 1))
        (((hdφ.hasFDerivAt.sub hdψ.hasFDerivAt).const_smul (1 / 2 : ℂ)).fderiv)).trans ?_
      exact congrArg (fun X => (1 / 2 : ℂ) • (fderiv ℝ φ z (Pi.single μ 1) - X)) (hψv _)
    · refine (congrArg (fun M : Coord →L[ℝ] Matrix n n ℂ => M (Pi.single μ 1))
        (((hdφ.hasFDerivAt.add hdψ.hasFDerivAt).const_smul (Complex.I / 2)).fderiv)).trans ?_
      exact congrArg (fun X => (Complex.I / 2) • (fderiv ℝ φ z (Pi.single μ 1) + X)) (hψv _)
    · exact congrArg (fun M : Coord →L[ℝ] Matrix n n ℂ => M (Pi.single μ 1)) (fderiv_const_apply 0)
  rw [hjA, hjφ, jetEquations_eq_zero_iff hDD hsymm hS0 (φ := φ z) (ψ := (φ z)ᴴ)
    (dφ := fun μ => fderiv ℝ φ z (Pi.single μ 1))
    (dψ := fun μ => (fderiv ℝ φ z (Pi.single μ 1))ᴴ) e0
    (by rw [e0, Matrix.conjTranspose_zero]) e3 ?_ e12 ?_]
  · simp [S, add_assoc]
  · rw [e3, Matrix.conjTranspose_smul, hbr]
    simp
  · have := congrArg Matrix.conjTranspose e12
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hbr, hbr] at this
    simpa [← sub_eq_add_neg] using this


omit [Fintype n] [DecidableEq n] in
/-- **The components across the knot.**  They combine to the field `φ`, and they are the only
skew-hermitian matrices that do. -/
theorem knotHiggs_unique (φ Q : Coord → Matrix n n ℂ) (z : Coord) :
    (knotHiggs φ Q z 1 - Complex.I • knotHiggs φ Q z 2 = φ z ∧
      (knotHiggs φ Q z 1)ᴴ = -knotHiggs φ Q z 1 ∧ (knotHiggs φ Q z 2)ᴴ = -knotHiggs φ Q z 2) ∧
      ∀ a b : Matrix n n ℂ, aᴴ = -a → bᴴ = -b → a - Complex.I • b = φ z →
        a = knotHiggs φ Q z 1 ∧ b = knotHiggs φ Q z 2 := by
  have hI := Complex.I_mul_I
  refine ⟨⟨?_, ?_, ?_⟩, fun a b ha hb h => ?_⟩
  · simp only [knotHiggs, Matrix.cons_val, smul_smul, mul_div_assoc', hI]
    module
  · simp [knotHiggs, Matrix.conjTranspose_smul, ← smul_neg]
  · simp [knotHiggs, Matrix.conjTranspose_smul, add_comm, neg_div]
  · simp only [knotHiggs, Matrix.cons_val, ← h, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      ha, hb, Complex.star_def, Complex.conj_I]
    constructor
    · module
    · linear_combination (norm := module) hI • b

/-- The derivative of a linear potential. -/
theorem fderiv_linear (L : Coord →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (z u : Coord) :
    fderiv ℝ L z u = L u :=
  congrArg (fun M : Coord →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => M u)
    (L.toContinuousLinearMap.hasFDerivAt (x := z)).fderiv

/-- The connection of a linear potential. -/
theorem connection_linear (L : Coord →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (z : Coord) :
    knotConnection L z = ![0, L (Pi.single 2 1), -L (Pi.single 1 1), 0] := by
  simp only [knotConnection, fderiv_linear]

/-- The Higgs field of a linear potential, with the raising operator across the knot. -/
theorem higgs_linear (L : Coord →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (z : Coord) :
    knotHiggs (fun _ => !![0, 1; 0, 0]) L z =
      ![L (Pi.single 3 1), !![0, 1 / 2; -(1 / 2), 0], !![0, Complex.I / 2; Complex.I / 2, 0],
        0] := by
  have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 0; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : (1 / 2 : ℂ) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) - !![0, 0; 1, 0]) =
      !![0, 1 / 2; -(1 / 2), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 : (Complex.I / 2) • ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) + !![0, 0; 1, 0]) =
      !![0, Complex.I / 2; Complex.I / 2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [knotHiggs, fderiv_linear, h, h1, h2]

/-- A value of the off-diagonal component, at `ζ = 1 + i`. -/
theorem field_value :
    knotRootField
      (fun _ : Unit => Complex.reLm ∘ₗ Matrix.entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2))
      (fun _ => !![0, 1; 0, 0]) (fun _ => 2) (fun _ => !![1, 0; 0, -1]) ![0, 1, 1, 0] =
        !![0, 2 * Complex.I * Real.exp (-1); 0, 0] := by
  have h : (⟨1, 1⟩ : ℂ) ^ 2 = 2 * Complex.I := by
    apply Complex.ext <;> norm_num [sq]
  simp [knotRootField, h]

/-- The potential `-i v / 2 · diag (1, -1)` of the source for `SU(2)`. -/
def potential (v : Coord → ℝ) (z : Coord) : Matrix (Fin 2) (Fin 2) ℂ :=
  v z • !![-(Complex.I / 2), 0; 0, Complex.I / 2]

/-- The root of `SU(2)`. -/
def root : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
  (2 : ℝ) • Complex.imLm ∘ₗ (Matrix.entryLinearMap ℝ ℂ 0 0)

/-- The off-diagonal component for `SU(2)`. -/
def field (r : ℕ) (v : Coord → ℝ) : Coord → Matrix (Fin 2) (Fin 2) ℂ :=
  knotRootField (fun _ : Unit => root) (fun _ => !![0, 1; 0, 0]) (fun _ => r) (potential v)

theorem root_potential (v : Coord → ℝ) (z : Coord) : root (potential v z) = -v z := by
  simp [root, potential]
  ring

theorem fderiv_potential {v : Coord → ℝ} {z : Coord} (hv : DifferentiableAt ℝ v z) (u : Coord) :
    fderiv ℝ (potential v) z u = fderiv ℝ v z u • !![-(Complex.I / 2), 0; 0, Complex.I / 2] :=
  congrArg (fun M : Coord →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => M u)
    (hv.hasFDerivAt.smul_const (!![-(Complex.I / 2), 0; 0, Complex.I / 2] :
      Matrix (Fin 2) (Fin 2) ℂ)).fderiv

/-- **The connection of the source for `SU(2)`**: `A₁ + i A₂ = -(∂₁ + i ∂₂) v / 2 · diag (1, -1)`.
-/
theorem connection_su2 {v : Coord → ℝ} {z : Coord} (hv : DifferentiableAt ℝ v z) :
    knotConnection (potential v) z 1 + Complex.I • knotConnection (potential v) z 2 =
      (-((fderiv ℝ v z (Pi.single 1 1) + Complex.I * fderiv ℝ v z (Pi.single 2 1)) / 2)) •
        !![(1 : ℂ), 0; 0, -1] := by
  simp only [knotConnection, Matrix.cons_val, fderiv_potential hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp <;> ring

/-- **The first component of the Higgs field of the source for `SU(2)`**:
`Φ₀ = -i ∂_y v / 2 · diag (1, -1)`. -/
theorem higgs_su2 (φ : Coord → Matrix (Fin 2) (Fin 2) ℂ) {v : Coord → ℝ} {z : Coord}
    (hv : DifferentiableAt ℝ v z) :
    knotHiggs φ (potential v) z 0 =
      (-(Complex.I * fderiv ℝ v z (Pi.single 3 1) / 2)) • !![(1 : ℂ), 0; 0, -1] := by
  simp only [knotHiggs, Matrix.cons_val, fderiv_potential hv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The off-diagonal component of the source for `SU(2)`**: `φ = ζʳ exp v` times the raising
operator. -/
theorem field_su2 (r : ℕ) (v : Coord → ℝ) (z : Coord) :
    field r v z = ((⟨z 1, z 2⟩ : ℂ) ^ r * Real.exp (v z)) • !![0, 1; 0, 0] := by
  simp [field, knotRootField, root_potential]

/-- **The equation of the source for `SU(2)`**: the fields solve the Kapustin–Witten equations
exactly where `-(∂₁² + ∂₂² + ∂_y²) v + |ζ|²ʳ exp (2 v) = 0`. -/
theorem su2_iff (r : ℕ) {v : Coord → ℝ} {z : Coord} (hv : ContDiffAt ℝ 2 v z)
    (h0 : ∀ w (s : ℝ), v (w + s • Pi.single 0 1) = v w) :
    jetEquations 1 0 (jet (knotConnection (potential v)) z)
        (jet (knotHiggs (field r v) (potential v)) z) = 0 ↔
      -∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ v w (Pi.single μ 1)) z (Pi.single μ 1) +
        ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z) = 0 := by
  set T : Matrix (Fin 2) (Fin 2) ℂ := !![-(Complex.I / 2), 0; 0, Complex.I / 2] with hT
  have hQ : ContDiffAt ℝ 2 (potential v) z := hv.smul contDiffAt_const
  have hd : ∀ᶠ w in nhds z, ∀ u : Coord, fderiv ℝ (potential v) w u = fderiv ℝ v w u • T :=
    (hv.eventually (by simp)).mono fun w hw => fderiv_potential (hw.differentiableAt (by simp))
  have hdd : ∀ u : Coord, fderiv ℝ (fun w => fderiv ℝ (potential v) w u) z u =
      fderiv ℝ (fun w => fderiv ℝ v w u) z u • T := fun u => by
    have h1 : (fun w => fderiv ℝ (potential v) w u) =ᶠ[nhds z] fun w => fderiv ℝ v w u • T :=
      hd.mono fun w hw => hw u
    rw [h1.fderiv_eq]
    exact congrArg (fun M : Coord →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => M u)
      (((fderiv_fderiv hv u u).1.hasFDerivAt.smul_const T).fderiv)
  rw [field, kapustinWitten_iff hQ]
  · simp only [hdd, ← Finset.sum_smul]
    set L := ∑ μ ∈ {1, 2, 3}, fderiv ℝ (fun w => fderiv ℝ v w (Pi.single μ 1)) z (Pi.single μ 1)
    have hφ := field_su2 r v z
    rw [field] at hφ
    set c := (⟨z 1, z 2⟩ : ℂ) ^ r * Real.exp (v z)
    have hc : c * star c = ((‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_pow, ← pow_mul, mul_comm r 2,
        ← Real.exp_nat_mul]
      norm_cast
    set k := ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z)
    have hE : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 0; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hR : -(Complex.I / 2) • (c • !![0, 1; 0, 0] * (c • !![0, 1; 0, 0])ᴴ -
        (c • !![0, 1; 0, 0])ᴴ * c • !![0, 1; 0, 0]) = k • T := by
      rw [Matrix.conjTranspose_smul, hE, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (star c),
        hc]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hT, -smul_eq_mul] <;> simp <;> ring
    rw [hφ, hR, neg_add_eq_zero]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).im) h
    simpa [hT] using this
  · intro w w'
    simp only [potential, smul_mul_smul_comm, mul_comm (v w)]
  · intro w
    ext i j
    fin_cases i <;> fin_cases j <;> simp [potential, neg_div]
  · intro w s
    simp [potential, h0]
  · intro _ w
    rw [root_potential]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [potential]
    ring

/-- **The exact solution of the source for `SU(2)`**, `v = -r log |ζ| - log y`, off the knot. -/
theorem su2_exact (r : ℕ) {z : Coord} (hz : (⟨z 1, z 2⟩ : ℂ) ≠ 0) (hy : 0 < z 3) :
    jetEquations 1 0
      (jet (knotConnection
        (potential fun w => -r * Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ - Real.log (w 3))) z)
      (jet (knotHiggs (field r fun w => -r * Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ - Real.log (w 3))
        (potential fun w => -r * Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ - Real.log (w 3))) z) = 0 := by
  have hn : ∀ w : Coord, Real.log ‖(⟨w 1, w 2⟩ : ℂ)‖ = Real.log (w 1 ^ 2 + w 2 ^ 2) / 2 :=
    fun w => by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Real.log_sqrt (by positivity)]
  simp only [hn]
  set ρ : Coord → ℝ := fun w => w 1 ^ 2 + w 2 ^ 2 with hρ
  set v : Coord → ℝ := fun w => -r * (Real.log (ρ w) / 2) - Real.log (w 3) with hv
  have hρz : 0 < ρ z := by
    have := Complex.normSq_pos.2 hz
    simpa [Complex.normSq_apply, hρ, sq] using this
  have hc : ContDiff ℝ 2 ρ := by fun_prop
  have hp : ∀ (μ : Fin 4) (w : Coord), HasFDerivAt (fun w : Coord => w μ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) w :=
        fun μ w => hasFDerivAt_apply μ w
  have hdρ : ∀ w, HasFDerivAt ρ
      ((2 * w 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
      (2 * w 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) w := fun w => by
    refine (((hp 1 w).pow 2).add ((hp 2 w).pow 2)).congr_fderiv ?_
    simp
  have hnear : ∀ᶠ w in nhds z, 0 < ρ w ∧ 0 < w 3 :=
    ((hc.continuous.tendsto z).eventually (lt_mem_nhds hρz)).and
      (((continuous_apply (3 : Fin 4)).tendsto z).eventually (lt_mem_nhds hy))
  have h1 : ∀ᶠ w in nhds z, ∀ u : Coord, fderiv ℝ v w u =
      -r * ((ρ w)⁻¹ * (w 1 * u 1 + w 2 * u 2)) - (w 3)⁻¹ * u 3 := hnear.mono fun w hw u => by
    have := ((((hdρ w).log hw.1.ne').mul_const (1 / 2)).const_mul (-r : ℝ)).sub
      ((hp 3 w).log hw.2.ne')
    have h2 : HasFDerivAt v _ w := this.congr_of_eventuallyEq (.of_forall fun w => by
      simp only [hv, Pi.sub_apply]
      ring)
    rw [h2.fderiv]
    simp
    ring
  have h2 : ∀ᶠ w in nhds z, ContDiffAt ℝ 2 v w := hnear.mono fun w hw =>
    (contDiffAt_const.mul ((hc.contDiffAt.log hw.1.ne').div_const 2)).sub
      ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.log hw.2.ne')
  refine (su2_iff r h2.self_of_nhds fun w s => by simp [hv, hρ]).2 ?_
  have h3 : ∀ u : Coord, fderiv ℝ (fun w => fderiv ℝ v w u) z u =
      -r * ((ρ z)⁻¹ * (u 1 ^ 2 + u 2 ^ 2) - 2 * (z 1 * u 1 + z 2 * u 2) ^ 2 / ρ z ^ 2) +
        (z 3 ^ 2)⁻¹ * u 3 ^ 2 := fun u => by
    have h4 : (fun w => fderiv ℝ v w u) =ᶠ[nhds z] fun w =>
      -r * ((ρ w)⁻¹ * (w 1 * u 1 + w 2 * u 2)) - (w 3)⁻¹ * u 3 := h1.mono fun w hw => hw u
    have h5 := (((((hasDerivAt_inv hρz.ne').comp_hasFDerivAt z (hdρ z)).mul
      (((hp 1 z).mul_const (u 1)).add ((hp 2 z).mul_const (u 2)))).const_mul (-r : ℝ)).sub
        (((hasDerivAt_inv hy.ne').comp_hasFDerivAt z (hp 3 z)).mul_const (u 3)))
    rw [h4.fderiv_eq]
    refine (congrArg (fun M : Coord →L[ℝ] ℝ => M u) h5.fderiv).trans ?_
    simp
    field_simp
    ring
  have h6 : ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ (2 * r) * Real.exp (2 * v z) = (z 3 ^ 2)⁻¹ := by
    have h7 : ‖(⟨z 1, z 2⟩ : ℂ)‖ ^ 2 = ρ z := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [hρ, sq]
    have h8 : 2 * v z = -(r * Real.log (ρ z)) - 2 * Real.log (z 3) := by
      simp only [hv]
      ring
    rw [pow_mul, h7, h8, Real.exp_sub, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hρz,
      ← Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log hy]
    field_simp
  rw [h6]
  simp [h3]
  have : ρ z = z 1 ^ 2 + z 2 ^ 2 := rfl
  field_simp
  rw [this]
  ring

/-- With the potential zero and without a knot the fields are constant and solve nothing. -/
theorem su2_zero (z : Coord) :
    jetEquations 1 0 (jet (knotConnection (potential 0)) z)
      (jet (knotHiggs (field 0 0) (potential 0)) z) ≠ 0 := by
  rw [Ne, su2_iff (v := 0) 0 contDiffAt_const fun _ _ => rfl]
  simp

/-- **The model solutions of the library have these fields.**  Here `t₁ - i t₂ = ∑ₐ eₐ` for root
vectors `eₐ` of the simple roots `αₐ`, and `mₐ = αₐ(H)` for the label `H`. -/
theorem exists_eq_of_isModelKnotSolution {G : Submonoid (Matrix n n ℂ)} {t : Fin 3 → Matrix n n ℂ}
    {H : Matrix n n ℂ} {A Φ : Coord → Fin 4 → Matrix n n ℂ} (h : IsModelKnotSolution G t H A Φ)
    (hG : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), Xᴴ = -X)
    {α : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {e : ι → Matrix n n ℂ} {m : ι → ℕ}
    (hroot : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
      X * e a - e a * X = (Complex.I * α a X) • e a)
    (he : t 1 - Complex.I • t 2 = ∑ a, e a) (hm : ∀ a, α a H = m a) :
    ∃ Q : Coord → Matrix n n ℂ, ∀ z : Coord, 0 < z 3 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 →
      A z = knotConnection Q z ∧ Φ z = knotHiggs (knotRootField α e m Q) Q z := by
  obtain ⟨⟨-, hH, hHt, -⟩, -, -, heq, Q, -, hQ, -, hform⟩ := h
  refine ⟨Q, fun z hz hr => ?_⟩
  obtain ⟨⟨a0, a3, p3, a1, a2, p0⟩, hφ⟩ := hform z hz
  have hζ : (⟨z 1, z 2⟩ : ℂ) ≠ 0 := fun h0 => hr (by simp [Complex.ext_iff] at h0; simp [h0])
  have hφ' : Φ z 1 - Complex.I • Φ z 2 = knotRootField α e m Q z := by
    rw [hφ hr, he, knotRootField]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 := exp_mul_mul_exp_neg (A := (-Complex.I * Complex.log ⟨z 1, z 2⟩) • H) (e := e a)
      (c := m a * Complex.log ⟨z 1, z 2⟩) (by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hroot a H hH hHt, hm, smul_smul]
        congr 1
        push_cast
        linear_combination (-(m a * Complex.log ⟨z 1, z 2⟩)) * Complex.I_mul_I)
    have h2 := exp_mul_mul_exp_neg (A := Complex.I • Q z) (e := e a)
      (c := ((-α a (Q z) : ℝ) : ℂ)) (by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hroot a _ (hQ z hz).1 (hQ z hz).2.1,
          smul_smul]
        congr 1
        push_cast
        linear_combination (α a (Q z)) * Complex.I_mul_I)
    rw [Complex.exp_nat_mul, Complex.exp_log hζ] at h1
    have h3 : (Complex.I * Complex.log ⟨z 1, z 2⟩) • H =
      -((-Complex.I * Complex.log ⟨z 1, z 2⟩) • H) := by rw [neg_mul, neg_smul, neg_neg]
    rw [h3, Complex.ofReal_exp]
    calc _ = NormedSpace.exp (Complex.I • Q z) *
          (NormedSpace.exp ((-Complex.I * Complex.log ⟨z 1, z 2⟩) • H) * e a *
            NormedSpace.exp (-((-Complex.I * Complex.log ⟨z 1, z 2⟩) • H))) *
          NormedSpace.exp (-(Complex.I • Q z)) := by simp only [mul_assoc]
      _ = _ := by rw [h1, mul_smul_comm, smul_mul_assoc, h2, smul_smul]
  obtain ⟨h1, h2⟩ := (knotHiggs_unique (knotRootField α e m Q) Q z).2 _ _ (hG _ ((heq z hz).1 1).2)
    (hG _ ((heq z hz).1 2).2) hφ'
  constructor <;> funext μ <;> fin_cases μ
  exacts [a0, a1, a2, a3, p0, h1, h2, p3]

end Published3.KnotAnsatzSanity
end
