import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.LevelKirbyShell
import Canon.Other.Proofs.Lemmas.Skein.Threading.SignTransparency
import Canon.Other.Proofs.Lemmas.Skein.Slide.ProjectionBridge
import Canon.Other.Proofs.QuantumInvariant.WRT.LinkInManifold

/-!
# An odd colour linking a characteristic sublink oddly has trace zero

Let some of the surgery components of a diagram link every surgery component an even number of
times, each with itself by its framing, and the other components an odd number of times in all.
At level `2r` the factor `T_r` on those components multiplies the surgery sum by one constant and
changes the sign of an odd colour, so the normalised trace in an odd colour is zero.

## Main results

* `Canon.LinkDiagram.IsNormalisedTrace.eq_zero_of_linking_parity`
-/

noncomputable section

open Function Polynomial
open scoped Manifold

namespace Canon

/-- The Chebyshev polynomial `S` of degree `n` has the parity of `n`. -/
lemma chebyshevS_comp_neg_X (R : Type*) [CommRing R] (n : ℕ) :
    (Chebyshev.S R n).comp (-X) = (-1 : R[X]) ^ n * Chebyshev.S R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₁ ih₂ =>
    rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two, sub_comp,
      mul_comp, X_comp, ih₁, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, ih₂]
    ring

namespace LinkDiagram

open Skein Skein.SpaceBracket

variable {D : LinkDiagram}

open Classical in
/-- The bracket with the marked components coloured by the Kirby colour as a threaded bracket. -/
theorem IsProjectionVia.bracketEval_partialKirbyBracket_eq {F : Link}
    {strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ}
    (h : D.IsProjectionVia F strand) (hF : F.IsGeneric) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1) (S : Finset D.Component) (a : ℂˣ) (r : ℕ)
    (j : ℕ) :
    bracketEval a (D.partialKirbyBracket S (r - 1) fun _ => j) =
      threadValue a (F.blackboard hF.immersed).toFramedLink fun i : Fin F.numComponents =>
        if e.symm i ∈ S then levelKirbyColour a (2 * r) else Chebyshev.S ℂ (j : ℤ) := by
  set N := r - 1
  have hω : levelKirbyColour a (2 * r) =
      ∑ c : Fin N, bracketEval a (unknotColourValue c) • Chebyshev.S ℂ ((c : ℕ) : ℤ) := by
    rw [levelKirbyColour_eq_sum, show (2 * r - 1) / 2 = N by omega, Finset.sum_range]
    simp [bhmvColour]
  let ι : Fin F.numComponents → Type := fun i => {_u : Unit // e.symm i ∈ S} → Fin N
  let w : ∀ i, ι i → ℂ := fun i g =>
    if hi : e.symm i ∈ S then bracketEval a (unknotColourValue (g ⟨(), hi⟩)) else 1
  let col : ∀ i, ι i → ℤ := fun i g =>
    if hi : e.symm i ∈ S then ((g ⟨(), hi⟩ : ℕ) : ℤ) else (j : ℤ)
  have hP : (fun i : Fin F.numComponents =>
      if e.symm i ∈ S then levelKirbyColour a (2 * r) else Chebyshev.S ℂ (j : ℤ)) =
      fun i => ∑ g : ι i, w i g • Chebyshev.S ℂ (col i g) := funext fun i => by
    by_cases hi : e.symm i ∈ S
    · have : Unique {_u : Unit // e.symm i ∈ S} := ⟨⟨⟨(), hi⟩⟩, fun _ => rfl⟩
      rw [if_pos hi, hω]
      refine (Fintype.sum_equiv (Equiv.funUnique {_u : Unit // e.symm i ∈ S} (Fin N)) _ _
        fun g => ?_).symm
      simp only [w, col, dif_pos hi]
      rfl
    · have : IsEmpty {_u : Unit // e.symm i ∈ S} := ⟨fun u => hi u.2⟩
      rw [if_neg hi, Fintype.sum_unique]
      simp [w, col, hi]
  rw [hP]
  refine Eq.trans ?_ (spaceBracket_threadEach a (F.blackboard hF.immersed).toFramedLink _)
  refine Eq.trans ?_ (congrArg (spaceBracket a) (SkeinModule.threadEach_sum
    (o := standardOrientation 3) (A := a) (F.blackboard hF.immersed).toFramedLink w
    fun i g => Chebyshev.S ℂ (col i g))).symm
  rw [map_sum, partialKirbyBracket, map_sum]
  let Ψ : (∀ i, ι i) ≃ (S → Fin N) :=
    { toFun := fun G x => G (e x.1) ⟨(), by simp [x.2]⟩
      invFun := fun f i u => f ⟨e.symm i, u.2⟩
      left_inv := fun G => funext fun i => funext fun u => by
        have key : ∀ i i', i = i' → ∀ u u', G i u = G i' u' := by
          rintro i _ rfl ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩
          rfl
        exact key _ _ (e.apply_symm_apply i) _ _
      right_inv := fun f => funext fun x => by simp }
  refine (Fintype.sum_equiv Ψ _ _ fun G => ?_).symm
  rw [map_smul, smul_eq_mul, map_mul, map_prod]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (Fintype.prod_equiv e (fun x => w (e x) (G (e x))) (fun i => w i (G i))
      fun x => rfl).symm.trans ?_
    rw [← Fintype.prod_subset (s := S) (f := fun x => w (e x) (G (e x)))
      fun x hx => by_contra fun hS => hx (by simp [w, hS]), ← Finset.prod_coe_sort S]
    refine Finset.prod_congr rfl fun x _ => ?_
    simp only [w, e.symm_apply_apply, dif_pos x.2]
    rfl
  · rw [spaceBracket_threadEach]
    refine (h.evalAt_coloredBracket_eq a hF e he fun i => col i (G i)).symm.trans ?_
    refine congrArg (fun c => bracketEval a (D.coloredBracket c)) (funext fun x => ?_)
    simp only [comp_apply, col, e.symm_apply_apply]
    by_cases hx : x ∈ S <;> simp [hx, Ψ]

open Classical in
/-- If marked components link each marked component evenly and the others oddly in all, the
normalised trace in an odd colour is zero. -/
theorem IsNormalisedTrace.eq_zero_of_linking_parity {F : Link}
    {strand : Fin D.numCrossings × Bool → Fin F.numComponents × ℝ}
    (h : D.IsProjectionVia F strand) (hF : F.IsGeneric) (e : D.Component ≃ Fin F.numComponents)
    (he : ∀ v, e (D.componentAt v) = (strand v).1) {S : Finset D.Component} {n p : ℕ} {a : ℂˣ}
    {x : ℂ} (ht : D.IsNormalisedTrace S n p a x) (hn : Even n) (X : Finset D.Component)
    (hXS : X ⊆ S)
    (heven : ∀ k ∈ S, Even (∑ i ∈ X, (F.blackboard hF.immersed).linkingMatrix (e k) (e i)))
    (hodd : Odd (∑ k ∈ Sᶜ, ∑ i ∈ X, (F.blackboard hF.immersed).linkingMatrix (e k) (e i))) :
    x = 0 := by
  obtain ⟨⟨h1, hp, hpe, ha⟩, h0, hx⟩ := ht
  obtain ⟨r, rfl⟩ := hpe
  rw [show (r + r) / 2 - 1 = r - 1 by omega] at h0 hx
  set B := F.blackboard hF.immersed
  have hA : (a : ℂ) ^ (2 * r) = -1 :=
    (ha.pow (a := 2 * r) (b := 2) (by omega) (by omega)).eq_neg_one_of_two_right
  have hA4 : a ^ (4 * r) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, show 4 * r = 2 * r * 2 by omega, pow_mul, hA]
    norm_num)
  have hreg : ((a ^ (2 : ℤ) : ℂˣ) : ℂ) - ((a ^ (-2 : ℤ) : ℂˣ) : ℂ) ≠ 0 := fun h0 =>
    one_ne_zero (sq_sub_sq_inv_regular_of_isPrimitiveRoot (p := r + r) (by omega) ha 1
      (by rw [h0, zero_mul]))
  -- the weights of the colours are symmetric up to the sign of the level
  set w : ℕ → ℂ := fun c => bracketEval a (unknotColourValue c) with hw
  have hsym : ∀ c < r - 1, w (r - 2 - c) = (-1) ^ r * w c := fun c hc => by
    refine mul_left_cancel₀ hreg ?_
    have hval : ∀ m : ℕ, (((a ^ (2 : ℤ) : ℂˣ) : ℂ) - ((a ^ (-2 : ℤ) : ℂˣ) : ℂ)) * w m =
        (-1 : ℂ) ^ m * ((a : ℂ) ^ (2 * m + 2) - ((a : ℂ) ^ (2 * m + 2))⁻¹) := fun m => by
      have := ProductToSum.mul_eval_chebyshevS a (m : ℤ)
      simp only [hw, bracketEval_unknotColourValue, Units.val_zpow_eq_zpow_val] at this ⊢
      rw [this, zpow_neg, show (2 * (m : ℤ) + 2) = ((2 * m + 2 : ℕ) : ℤ) by push_cast; ring]
      simp only [zpow_natCast, Units.val_neg, Units.val_one]
    rw [mul_left_comm, hval, hval]
    have hpow : (a : ℂ) ^ (2 * (r - 2 - c) + 2) * (a : ℂ) ^ (2 * c + 2) = -1 := by
      rw [← pow_add, show 2 * (r - 2 - c) + 2 + (2 * c + 2) = 2 * r by omega, hA]
    rw [eq_neg_of_add_eq_zero_left (a := (a : ℂ) ^ (2 * (r - 2 - c) + 2))
      (b := ((a : ℂ) ^ (2 * c + 2))⁻¹) (by
        refine mul_right_cancel₀ (pow_ne_zero (2 * c + 2) a.ne_zero) ?_
        rw [add_mul, zero_mul, inv_mul_cancel₀ (pow_ne_zero _ a.ne_zero), hpow]
        ring), inv_neg, inv_inv]
    have hs : (-1 : ℂ) ^ (r - 2 - c) = (-1) ^ r * (-1) ^ c := by
      rw [← pow_add, show r + c = r - 2 - c + 2 * (c + 1) by omega, pow_add, pow_mul]
      norm_num
    rw [hs]
    ring
  -- the colours
  set ω := levelKirbyColour a (2 * r)
  set l : ℂ := -2 * (-1) ^ r
  have hdvd : Chebyshev.S ℂ ((r : ℤ) - 1) ∣ Chebyshev.C ℂ (r : ℤ) * ω - l • ω := by
    have := dvd_chebyshevC_mul_colourSum_sub r w hsym
    rwa [show ω = ∑ c ∈ Finset.range (r - 1), w c • Chebyshev.S ℂ (c : ℤ) by
      simp only [ω, hw]
      rw [levelKirbyColour_eq_sum, show (2 * r - 1) / 2 = r - 1 by omega]
      simp [bhmvColour]]
  let P : ℕ → Fin B.toFramedLink.numComponents → ℂ[X] := fun j i =>
    if e.symm i ∈ S then ω else Chebyshev.S ℂ (j : ℤ)
  set T : Finset (Fin B.toFramedLink.numComponents) := X.map e.toEmbedding with hT
  have hTX : ∀ i, i ∈ T ↔ e.symm i ∈ X := fun i => Finset.mem_map_equiv
  obtain ⟨τ, hτ⟩ := B.exists_threadValue_chebyshev_mul_set (r := r) hA T
  let ε : Fin B.toFramedLink.numComponents → ℤ := fun i => ∑ k ∈ T, B.linkingMatrix i k
  have hε : ∀ k, ε (e k) = ∑ i ∈ X, B.linkingMatrix (e k) (e i) := fun k => Finset.sum_map ..
  let σ : ℕ → Fin B.toFramedLink.numComponents → ℂ := fun j i =>
    if e.symm i ∈ S then 1 else ((-1 : ℂ) ^ ε i) ^ j
  have key : ∀ j, (∏ i, if i ∈ T then l else 1) * threadValue a B.toFramedLink (P j) =
      τ * (∏ i, σ j i) * threadValue a B.toFramedLink (P j) := fun j => by
    rw [← threadValue_smul, mul_assoc, ← threadValue_smul]
    refine Eq.trans ?_ (Eq.trans (hτ (P j)) (congrArg (τ * threadValue a B.toFramedLink ·)
      (funext fun i => ?_)))
    · refine threadValue_eq_of_dvd_sub (r := r) (by omega) hA4 (fun h' => hreg (sub_eq_zero.2 h'))
        _ fun i => ?_
      by_cases hi : i ∈ T
      · rw [if_pos hi, if_pos hi]
        simp only [P, if_pos (hXS ((hTX i).1 hi))]
        exact dvd_sub_comm.1 hdvd
      · simp [hi]
    · show (P j i).comp (C ((-1 : ℂ) ^ ε i) * Polynomial.X) = σ j i • P j i
      by_cases hi : e.symm i ∈ S
      · have hev : Even (ε i) := by
          rw [← e.apply_symm_apply i, hε]
          exact heven _ hi
        simp [σ, P, hi, hev.neg_one_zpow]
      · rcases Int.even_or_odd (ε i) with hev | hod
        · simp [σ, P, hi, hev.neg_one_zpow]
        · simp [σ, P, hi, hod.neg_one_zpow, chebyshevS_comp_neg_X, smul_eq_C_mul]
  have hj : ∏ i, σ (n - 1) i = -1 := by
    have hodd' : Odd (n - 1) := Nat.Even.sub_odd (by omega) hn odd_one
    have hkey : ∀ t : Finset D.Component,
        ∏ k ∈ t, ((-1 : ℂ) ^ ε (e k)) ^ (n - 1) = ((-1 : ℂ) ^ ∑ k ∈ t, ε (e k)) ^ (n - 1) :=
      fun t => by
        induction t using Finset.induction_on with
        | empty => simp
        | insert k t hk ih =>
          rw [Finset.prod_insert hk, Finset.sum_insert hk, zpow_add₀ (by norm_num), mul_pow, ih]
    calc ∏ i, σ (n - 1) i = ∏ k, σ (n - 1) (e k) := (e.prod_comp _).symm
      _ = ∏ k ∈ Sᶜ, ((-1 : ℂ) ^ ε (e k)) ^ (n - 1) := by
        rw [← Fintype.prod_subset (s := Sᶜ) fun k hk => Finset.mem_compl.2 fun hS =>
          hk (by simp [σ, hS])]
        exact Finset.prod_congr rfl fun k hk => by simp [σ, Finset.mem_compl.1 hk]
      _ = -1 := by
        rw [hkey, Finset.sum_congr rfl fun k _ => hε k, hodd.neg_one_zpow, hodd'.neg_one_pow]
  have hsigma0 : ∏ i, σ 0 i = 1 := Finset.prod_eq_one fun i _ => by simp [σ]
  have hb : ∀ j, bracketEval a (D.partialKirbyBracket S (r - 1) fun _ => j) =
      threadValue a B.toFramedLink (P j) := fun j =>
    h.bracketEval_partialKirbyBracket_eq hF e he S a r j
  rw [hb] at h0 hx
  have k0 := key 0
  rw [hsigma0, mul_one] at k0
  have hl : ∏ i, (if i ∈ T then l else 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => by
    split_ifs <;> simp [l]
  have k1 := key (n - 1)
  rw [hj, ← mul_right_cancel₀ h0 k0] at k1
  rw [hx, hb, show threadValue a B.toFramedLink (P (n - 1)) = 0 from
    (mul_eq_zero.1 (show (2 * ∏ i, if i ∈ T then l else 1) * _ = 0 by
      linear_combination k1)).resolve_left (mul_ne_zero two_ne_zero hl), zero_div]

end LinkDiagram

end Canon

end
