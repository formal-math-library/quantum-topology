import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeSquare
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.InvariantCongruence

/-!
# The R-matrix with antipodes in its legs

At a crossing the antipode acts on the legs of the upward strands. Modulo the relations the
result is the R-matrix or its inverse conjugated by powers of the balanced element: each antipode
inverts, as `(S ⊗ id) R = R⁻¹`, `(S ⊗ S) R = R` and `S² = Ad g`.

## Main definitions

* `Canon.FormalQuantumGroup.legTwist`: the antipode in chosen legs of the square.
* `Canon.FormalQuantumGroup.balancedSubring`: the ring of `g^{±1}` in the legs.

## Main statements

* `Canon.FormalQuantumGroup.exists_legTwist_crossing`: the twisted crossing elements.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] (d : I → kˣ)

/-- The antipode in the chosen legs of the square. -/
def legTwist (upi upj : Bool) :
    PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₗ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k) :=
  if upi then
    if upj then HAdic.applyAt ((cubeRight d (commute_inLeg (I := I) (k := k))).comp HAdic.leg13) 1
    else antipodeFirstMap d
  else if upj then
    (HAdic.flip (k := k)).toLinearMap ∘ₗ antipodeFirstMap d ∘ₗ (HAdic.flip (k := k)).toLinearMap
  else LinearMap.id

/-- The antipode on upward strands. -/
def strandTwist (up : Bool) : PowerSeries (Free I k) →ₗ[k] PowerSeries (Free I k) :=
  if up then antipodeLinear d else LinearMap.id

/-- The twist of a product of series in the legs. -/
theorem legTwist_legs (upi upj : Bool) (u v : PowerSeries (Free I k)) :
    legTwist d upi upj (legSeries 0 u * legSeries 1 v) =
      legSeries 0 (strandTwist d upi u) * legSeries 1 (strandTwist d upj v) := by
  cases upi <;> cases upj
  · rfl
  · simp [legTwist, strandTwist, antipodeLinear_apply, flip_legSeries, antipodeFirstMap_apply,
      antipodeFirst_legs]
  · simp [legTwist, strandTwist, antipodeLinear_apply, antipodeFirstMap_apply, antipodeFirst_legs]
  · simp only [legTwist, strandTwist, if_true, HAdic.applyAt_apply, antipodeLinear_apply]
    exact antipodeBoth_legs d u v

theorem legTwist_true_true (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    legTwist d true true u = antipodeBoth d u := by
  simp [legTwist, antipodeBoth]

theorem legTwist_true_false (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    legTwist d true false u = antipodeFirst d u := by
  simp [legTwist, antipodeFirstMap_apply]

theorem legTwist_false_true (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    legTwist d false true u = HAdic.flip (antipodeFirst d (HAdic.flip (k := k) u)) := by
  simp [legTwist, antipodeFirstMap_apply]

theorem legTwist_X_mul (upi upj : Bool) (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    legTwist d upi upj (X * u) = X * legTwist d upi upj u := by
  have h13 : HAdic.leg13 (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) = X := mapAlgHom_X _
  have hF : ∀ w : PowerSeries (⨂[k] _ : Fin 2, Free I k),
      antipodeFirstMap d (X * w) = X * antipodeFirstMap d w := fun w ↦ by
    simp only [antipodeFirstMap, HAdic.applyOpAt_apply, AlgHom.comp_apply]
    rw [map_mul, h13, cubeLeft_X_mul]
  have hflip : HAdic.flip (k := k) (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) = X := by
    rw [HAdic.flip]
    exact mapAlgHom_X _
  cases upi <;> cases upj
  · rfl
  · simp [legTwist, hflip, hF]
  · simp [legTwist, hF]
  · simp only [legTwist, if_true, HAdic.applyAt_apply, AlgHom.comp_apply]
    rw [map_mul, h13, cubeRight_X_mul]

/-- A coefficient of a twist only uses the coefficients up to its degree. -/
theorem coeff_legTwist_congr (upi upj : Bool) {u v : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    {K : ℕ} (h : ∀ m < K, coeff m u = coeff m v) {m : ℕ} (hm : m < K) :
    coeff m (legTwist d upi upj u) = coeff m (legTwist d upi upj v) := by
  obtain ⟨w, hw⟩ := (X_pow_dvd_iff (n := K) (φ := u - v)).2 fun i hi ↦ by
    rw [map_sub, h i hi, sub_self]
  have e : ∀ p w, legTwist d upi upj (X ^ p * w) = X ^ p * legTwist d upi upj w := fun p w ↦ by
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ', mul_assoc, legTwist_X_mul, ih, mul_assoc]
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hw, e, coeff_X_pow_mul', if_neg (by omega)]

/-- Linear maps that commute with `ℏ` and are congruent on constants in the legs are congruent
modulo the relations. -/
theorem sub_mem_relationIdeal_of_legs {a : I → I → ℤ}
    {L M : PowerSeries (⨂[k] _ : Fin 2, Free I k) →ₗ[k] PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hL : ∀ w, L (X * w) = X * L w) (hM : ∀ w, M (X * w) = X * M w)
    (h : ∀ x y, L (legSeries 0 (C x) * legSeries 1 (C y)) -
      M (legSeries 0 (C x) * legSeries 1 (C y)) ∈ relationIdeal d a 2)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) : L u - M u ∈ relationIdeal d a 2 := by
  refine (TwoSidedIdeal.mem_iInf _).2 fun N ↦ ?_
  refine mem_of_apply_C (U := _) (N := N) (TwoSidedIdeal.subset_span (Or.inr rfl)) (L - M)
    (fun w ↦ by simp [hL, hM, mul_sub]) (fun b ↦ ?_) u
  induction b using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [C_smul, map_smul, C_tprod_two]
    exact HAdic.smul_mem_ideal _ r ((TwoSidedIdeal.mem_iInf _).1 (h _ _) N)
  | add x y hx hy => rw [map_add, map_add]; exact TwoSidedIdeal.add_mem _ hx hy

section Data

variable {d} [Fintype I] [DecidableEq I] {D : CartanDatum I} {w : List I}

variable (d D w) in
/-- The subring generated by the powers of the balanced element in the legs. -/
def balancedSubring : Subring (PowerSeries (⨂[k] _ : Fin 2, Free I k)) :=
  Subring.closure {x | ∃ (l : Fin 2) (e : ℤ), legSeries l (balancedSeries D d w e) = x}

variable (hS : IsStandardData D d w)

include hS

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
theorem symmetrizes_scaling (i j : I) : (d i : k) * D.a i j = d j * D.a j i := by
  rw [hS.coe_scaling, hS.coe_scaling]
  exact_mod_cast congrArg (fun n : ℤ ↦ (n : k)) (D.symmetrizable i j)

/-- The crossing series is the universal R-matrix. -/
theorem isStandardRMatrix_rMatrixSeries :
    IsStandardRMatrix D.a d (rMatrixSeries D d w hS) := by
  have e : rMatrixSeries D d w hS = universalRMatrix D.a d w := by
    obtain ⟨u, hu⟩ := isUnit_quasiRMatrix D.a d w
    have hQ : constantCoeff (quasiRMatrix D.a d w) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, quasiRMatrix, coeff_mk]
      refine (Fintype.sum_eq_single (fun _ ↦ 0)
        fun n hn ↦ absurd (funext fun r ↦ Fin.fin_one_eq_zero (n r)) hn).trans ?_
      simp [quasiRTerm, invFactorial, qFactorial, scalarSeries]
    refine u.isUnit.mul_right_cancel ?_
    rw [hu, rMatrixSeries, mul_assoc, PowerSeries.invOfUnit_mul _ 1 (by rw [hQ]; rfl), mul_one,
      universalRMatrix_mul_quasiRMatrix]
  rw [e]
  exact isUniversalR_universalRMatrix hS.isFiniteType (symmetrizes_scaling hS) hS.isLongestWord

omit [Fintype I] [DecidableEq I] in
/-- Twists respect the relations. -/
theorem legTwist_mem (upi upj : Bool) {u : PowerSeries (⨂[k] _ : Fin 2, Free I k)}
    (hu : u ∈ relationIdeal d D.a 2) : legTwist d upi upj u ∈ relationIdeal d D.a 2 := by
  have hsym := symmetrizes_scaling hS
  have hoff : ∀ i j, i ≠ j → D.a i j ≤ 0 := fun _ _ h ↦ D.a_nonpos h
  have hF : ∀ {u}, u ∈ relationIdeal d D.a 2 →
      antipodeFirst d u ∈ relationIdeal d D.a 2 := fun {u} hu ↦ by
    rw [antipodeFirst, HAdic.leg13]
    exact cubeLeft_mem d hsym hoff (mapAlgHom_placeLegs_mem _ hu) 1
  have hflip : ∀ {u}, u ∈ relationIdeal d D.a 2 →
      HAdic.flip (k := k) u ∈ relationIdeal d D.a 2 := fun {u} hu ↦
    mapAlgHom_placeLegs_mem _ hu
  cases upi <;> cases upj
  · exact hu
  · rw [legTwist_false_true]
    exact hflip (hF (hflip hu))
  · rw [legTwist_true_false]
    exact hF hu
  · rw [legTwist_true_true, antipodeBoth, HAdic.leg13]
    exact cubeRight_mem d hsym hoff (mapAlgHom_placeLegs_mem _ hu) 1

/-- Two twists make a twist, up to conjugation by the balanced element in the legs twisted
twice. -/
theorem legTwist_legTwist_sub_mem (a b a' b' : Bool)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    legTwist d a b (legTwist d a' b' u) -
      legSeries 0 (if a && a' then balancedSeries D d w 1 else 1) *
        legSeries 1 (if b && b' then balancedSeries D d w 1 else 1) *
        legTwist d (a != a') (b != b') u *
        (legSeries 0 (if a && a' then balancedSeries D d w (-1) else 1) *
          legSeries 1 (if b && b' then balancedSeries D d w (-1) else 1)) ∈
      relationIdeal d D.a 2 := by
  set G := legSeries (k := k) (0 : Fin 2) (if a && a' then balancedSeries D d w 1 else 1) *
    legSeries (k := k) 1 (if b && b' then balancedSeries D d w 1 else 1) with hG
  set G' := legSeries (k := k) (0 : Fin 2) (if a && a' then balancedSeries D d w (-1) else 1) *
    legSeries (k := k) 1 (if b && b' then balancedSeries D d w (-1) else 1) with hG'
  refine sub_mem_relationIdeal_of_legs d (L := legTwist d a b ∘ₗ legTwist d a' b')
    (M := seriesMulRight (k := k) G' ∘ₗ HAdic.seriesMulLeft (k := k) G ∘ₗ legTwist d (a != a')
      (b != b'))
    (fun v ↦ by simp [legTwist_X_mul]) (fun v ↦ by
      simp only [LinearMap.comp_apply, legTwist_X_mul, HAdic.seriesMulLeft_apply,
        seriesMulRight_apply]
      rw [← mul_assoc G, (PowerSeries.commute_X G).eq]
      simp [mul_assoc]) (fun x y ↦ ?_) u
  have hleg : ∀ (s s' : Bool) (z : Free I k),
      strandTwist d s (strandTwist d s' (C z)) -
        (if s && s' then balancedSeries D d w 1 else 1) * strandTwist d (s != s') (C z) *
          (if s && s' then balancedSeries D d w (-1) else 1) ∈ definingIdeal D.a d := by
    intro s s' z
    cases s <;> cases s' <;> simp [strandTwist]
    exact mk_eq_mk_iff.1
      (mk_antipode_antipode d D hS.isFiniteType hS.isLongestWord (symmetrizes_scaling hS) z)
  simp only [LinearMap.comp_apply, legTwist_legs, HAdic.seriesMulLeft_apply, seriesMulRight_apply]
  set p := strandTwist d a (strandTwist d a' (C x))
  set q := strandTwist d b (strandTwist d b' (C y))
  have e : ∀ g₀ g₁ u₀ u₁ h₀ h₁ : PowerSeries (Free I k),
      legSeries (k := k) (0 : Fin 2) g₀ * legSeries 1 g₁ * (legSeries 0 u₀ * legSeries 1 u₁) *
        (legSeries 0 h₀ * legSeries 1 h₁) =
        legSeries 0 (g₀ * u₀ * h₀) * legSeries 1 (g₁ * u₁ * h₁) := by
    intro g₀ g₁ u₀ u₁ h₀ h₁
    have hc : ∀ u v : PowerSeries (Free I k), legSeries (k := k) (1 : Fin 2) v * legSeries 0 u =
        legSeries (k := k) 0 u * legSeries 1 v := fun u v ↦ (commute_legSeries u v).eq.symm
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (legSeries 1 g₁) (legSeries 0 u₀), hc, mul_assoc,
      ← mul_assoc (legSeries 1 u₁) (legSeries 0 h₀), hc, mul_assoc,
      ← mul_assoc (legSeries 1 g₁) (legSeries 0 h₀), hc, mul_assoc]
  rw [hG, hG', e]
  have hmem : ∀ (l : Fin 2) {r : PowerSeries (Free I k)}, r ∈ definingIdeal D.a d →
      legSeries (k := k) l r ∈ relationIdeal d D.a 2 := fun l {r} hr ↦
    HAdic.map_mem_closedSpan (S := {r | Rel d D.a r})
      (T := {z | ∃ (i : Fin 2) (r : _), Rel d D.a r ∧ legSeries (k := k) i r = z})
      (legSeries (k := k) l).toRingHom
      (by simp [legSeries, mapAlgHom_apply, PowerSeries.map_X])
      (fun r hr ↦ HAdic.subset_closedSpan _ ⟨l, r, hr, rfl⟩) hr
  have := TwoSidedIdeal.add_mem _
    (TwoSidedIdeal.mul_mem_right _ _ (legSeries (k := k) (1 : Fin 2) q) (hmem 0 (hleg a a' x)))
    (TwoSidedIdeal.mul_mem_left _ (legSeries (k := k) (0 : Fin 2)
      ((if a && a' then balancedSeries D d w 1 else 1) * strandTwist d (a != a') (C x) *
        (if a && a' then balancedSeries D d w (-1) else 1))) _ (hmem 1 (hleg b b' y)))
  convert this using 1
  simp only [map_sub, p, q, sub_mul, mul_sub]
  abel

/-- The crossing elements with antipodes in their legs are the R-matrix or its inverse, as the
number of antipodes says, conjugated by powers of the balanced element. -/
theorem exists_legTwist_crossing (o upi upj : Bool) :
    ∃ G ∈ balancedSubring d D w, ∃ G' ∈ balancedSubring d D w,
      legTwist d upi upj (if o then rMatrixSeries D d w hS else rMatrixInvSeries D d w hS) -
        G * (if o == (upi == upj) then rMatrixSeries D d w hS else rMatrixInvSeries D d w hS) *
          G' ∈ relationIdeal d D.a 2 := by
  set R := rMatrixSeries D d w hS
  set R' := rMatrixInvSeries D d w hS
  set U := relationIdeal d D.a 2
  obtain ⟨hR'R, hRR'⟩ := rMatrixInvSeries_mul_rMatrixSeries D d w hS
  have hstd := isStandardRMatrix_rMatrixSeries hS
  have hBoth : legTwist d true true R - R ∈ U := by
    rw [legTwist_true_true]
    exact antipodeBoth_sub_mem hS.isFiniteType hstd
  have hFirst : legTwist d true false R - R' ∈ U := by
    have := TwoSidedIdeal.mul_mem_right _ _ R' (antipodeFirst_mul_mem hS.isFiniteType hstd)
    rw [legTwist_true_false]
    rwa [sub_mul, mul_assoc, hRR', mul_one, one_mul] at this
  -- conjugation keeps congruences
  have conj : ∀ {G G' u v}, u - v ∈ U → G * u * G' - G * v * G' ∈ U := fun {G G' u v} h ↦ by
    rw [← sub_mul, ← mul_sub]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ h)
  have trans : ∀ {u v x}, u - v ∈ U → v - x ∈ U → u - x ∈ U := fun {u v x} h h' ↦ by
    simpa using TwoSidedIdeal.add_mem _ h h'
  have lift : ∀ {a b u v}, u - v ∈ U → legTwist d a b u - legTwist d a b v ∈ U :=
    fun {a b u v} h ↦ by simpa using legTwist_mem hS a b h
  set g := fun s : Bool ↦ if s then balancedSeries D d w 1 else 1
  set g' := fun s : Bool ↦ if s then balancedSeries D d w (-1) else 1
  have hG : ∀ (f : Bool → PowerSeries (Free I k)) (s t : Bool), (f = g ∨ f = g') →
      legSeries (k := k) (0 : Fin 2) (f s) * legSeries 1 (f t) ∈ balancedSubring d D w := by
    intro f s t hf
    refine mul_mem ?_ ?_ <;> cases s <;> cases t <;> rcases hf with rfl | rfl <;>
      simp [g, g', one_mem] <;> exact Subring.subset_closure ⟨_, _, rfl⟩
  -- the value on `R`
  have hRval : ∀ a b, ∃ G ∈ balancedSubring d D w, ∃ G' ∈ balancedSubring d D w,
      legTwist d a b R - G * (if a == b then R else R') * G' ∈ U := fun a b ↦ by
    cases a <;> cases b
    · exact ⟨1, one_mem _, 1, one_mem _, by simp [legTwist]⟩
    · refine ⟨_, hG g false true (Or.inl rfl), _, hG g' false true (Or.inr rfl),
        trans (trans ?_ (legTwist_legTwist_sub_mem hS false true true true R)) (conj hFirst)⟩
      simpa using TwoSidedIdeal.neg_mem _ (lift hBoth)
    · exact ⟨1, one_mem _, 1, one_mem _, by simpa using hFirst⟩
    · exact ⟨1, one_mem _, 1, one_mem _, by simpa using hBoth⟩
  cases o
  · obtain ⟨G, hGm, G', hGm', hv⟩ := hRval (upi != true) upj
    refine ⟨legSeries 0 (g upi) * legSeries 1 (g false) * G,
      mul_mem (hG g upi false (Or.inl rfl)) hGm, G' * (legSeries 0 (g' upi) *
        legSeries 1 (g' false)),
      mul_mem hGm' (hG g' upi false (Or.inr rfl)), ?_⟩
    have h₁ : legTwist d upi upj R' - legTwist d upi upj (legTwist d true false R) ∈ U := by
      simpa using TwoSidedIdeal.neg_mem _ (lift hFirst)
    have h₂ := legTwist_legTwist_sub_mem hS upi upj true false R
    have h₃ := conj (G := legSeries (k := k) (0 : Fin 2) (g upi) * legSeries 1 (g false))
      (G' := legSeries (k := k) (0 : Fin 2) (g' upi) * legSeries 1 (g' false)) hv
    have := trans (trans h₁ h₂) (by simpa [g, g'] using h₃)
    cases upi <;> cases upj <;> simpa [g, g', mul_assoc] using this
  · simpa using hRval upi upj

end Data

end Canon.FormalQuantumGroup

end
