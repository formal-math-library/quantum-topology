/-
Effective stability from computable coefficients and an explicit threshold.
-/
import Canon.Knot.Alternating
import Canon.Lemmas.Diagram.CodeWord
import Canon.Lemmas.StandardForms.JonesTail.LimitCoefficients
import Canon.StandardForms.JonesTail
import Canon.StandardForms.JonesTail.Proofs.DiagramThreshold

/-!
# Computing the limits from a diagram

When the coefficients of a normalised sequence of a link are a primitive recursive function of the
code of each of its reduced alternating diagrams and the sequence is stable from `diagramThreshold`
on, the places from which the errors have the coefficients of the limits, the lists of terms of
the limits, and those of the truncations of `∑ Φ i x ^ i` are computable functions of the diagram.

## Main results

* `StandardForms.JonesTail.exists_effective`.
* `StandardForms.JonesTail.ratioCoeff_eq`: the coefficients of the quotient by
  `1 + q + ... + q ^ n`.
-/

open scoped Manifold LaurentSeries
open Finset Diagram ColoredJones.Tail Primrec

namespace StandardForms.JonesTail

/-- The threshold of order `k`, read off the code of a diagram. -/
def codeThreshold (c : List ℕ) (k : ℕ) : ℕ :=
  diagramThreshold c.headI (c.length - 1 - 5 * c.headI) k

/-- The place from which the error before the limit of order `k` has its coefficients below `d`,
read off the code of a diagram. -/
def codePlace (c : List ℕ) (k : ℕ) (d : ℤ) : ℕ :=
  codeThreshold c k + (d + codeThreshold c k).toNat

/-- The code of a diagram gives its threshold. -/
theorem codeThreshold_codeList (D : PD) (k : ℕ) :
    codeThreshold D.codeList k = diagramThreshold D.numCrossings D.loops k := by
  have h1 : D.codeList.headI = D.numCrossings := rfl
  have h2 := PD.CodeWord.length_codeList D
  rw [codeThreshold, h1, show D.codeList.length - 1 - 5 * D.numCrossings = D.loops by omega]

/-- The threshold is primitive recursive in the code and the order. -/
theorem primrec_codeThreshold : Primrec₂ codeThreshold := by
  have hn : Primrec fun q : List ℕ × ℕ => q.1.headI := list_headI.comp fst
  have hfact : Primrec Nat.factorial :=
    (nat_rec₁ 1 (nat_mul.comp (succ.comp fst) snd).to₂).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simpa [Nat.factorial] using congrArg ((n + 1) * ·) ih
  have hl : Primrec fun q : List ℕ × ℕ => q.1.length - 1 - 5 * q.1.headI :=
    nat_sub.comp (nat_sub.comp (list_length.comp fst) (const 1)) (nat_mul.comp (const 5) hn)
  have hk : Primrec fun q : List ℕ × ℕ => q.2 := snd
  have hsq : ∀ {u : List ℕ × ℕ → ℕ}, Primrec u → Primrec fun q => u q ^ 2 :=
    fun hu => (nat_mul.comp hu hu).of_eq fun q => (sq _).symm
  have hm : Primrec fun q : List ℕ × ℕ => 2 * q.1.headI := nat_mul.comp (const 2) hn
  have hK : Primrec fun q : List ℕ × ℕ => (2 * q.1.headI).factorial := hfact.comp hm
  have hlam : Primrec fun q : List ℕ × ℕ => 8 * q.1.headI ^ 2 := nat_mul.comp (const 8) (hsq hn)
  have hR : Primrec fun q : List ℕ × ℕ => circleRadius (2 * q.1.headI).factorial q.2 :=
    nat_mul.comp (succ.comp hK) (succ.comp hk)
  have hk2 : Primrec fun q : List ℕ × ℕ => q.2 + 2 := nat_add.comp hk (const 2)
  have hdef : Primrec fun q : List ℕ × ℕ =>
      weightDefect (2 * q.1.headI).factorial (8 * q.1.headI ^ 2) (q.2 + 2) :=
    nat_add.comp (nat_mul.comp (hsq hK) (hsq (nat_add.comp hlam (nat_mul.comp (const 4) hk2))))
      (nat_mul.comp (const 2) (hsq hk2))
  exact nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp hdef
    (nat_mul.comp hm (nat_add.comp (nat_add.comp (nat_mul.comp (nat_mul.comp (const 2) hm) (hsq hR))
      (nat_mul.comp hm hR)) (const 1))))
    (nat_mul.comp (succ.comp hk) (nat_add.comp (nat_add.comp
      (nat_add.comp hk2 (nat_mul.comp (const 2) hR)) (const 1)) (const 1))))
    hk) (const 1)) hl

/-- The place is primitive recursive in the code, the order and the exponent. -/
theorem primrec_codePlace :
    Primrec fun q : List ℕ × ℕ × ℤ => codePlace q.1 q.2.1 q.2.2 :=
  have hB : Primrec fun q : List ℕ × ℕ × ℤ => codeThreshold q.1 q.2.1 :=
    primrec_codeThreshold.comp fst (fst.comp snd)
  nat_add.comp hB (int_toNat.comp (int_add.comp (snd.comp snd) (primrec_int_natCast.comp hB)))

/-- **Effective stability.** A normalisation `f` of the coloured Jones polynomials whose sequence,
for every alternating link, is stable with the limit formula, has its coefficients given by a
primitive recursive `co` of the codes of the reduced alternating diagrams and is stable from
their thresholds on, has computable places, lists of terms and truncations. -/
theorem exists_effective {co : List ℕ → ℕ → ℤ → ℤ}
    (hco : Primrec fun q : List ℕ × ℕ × ℤ => co q.1 q.2.1 q.2.2)
    (f : (D : Diagram.PD) → D.Orientation → ℕ → RatFunc ℚ)
    (hf : ∀ (l : ℕ) [NeZero l]
        (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
        L.IsAlternating → ∃ (J : ℕ → Polynomial ℤ) (Φ : ℕ → ℤ⸨X⸩),
          (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
            LinkPoly.IsLowestNormalisation (f D o n) (J n)) ∧
          QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ ∧
          (∀ i : ℕ, QSeries.QTendsto (fun n => HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
            (((J n : PowerSeries ℤ) : ℤ⸨X⸩) -
              ∑ j ∈ Finset.range i, Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)) (Φ i)) ∧
          ∀ (D : Diagram.PD) (o : D.Orientation),
            D.IsDiagramOf o L → D.IsAlternating → D.IsReduced →
            (∀ n e, co D.codeList n e = ((J n : PowerSeries ℤ) : ℤ⸨X⸩).coeff e) ∧
            ∀ k, StableFrom k (diagramThreshold D.numCrossings D.loops k)
              (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩))) :
    ∃ (N : Diagram.PD → ℕ × ℤ → ℕ) (C : Diagram.PD → ℕ × ℤ → List (ℤ × ℤ))
      (F : Diagram.PD → ℕ × ℤ → List (ℕ × ℤ × ℤ)),
      IsComputableOnDiagrams N ∧ IsComputableOnDiagrams C ∧ IsComputableOnDiagrams F ∧
      ∀ (l : ℕ) [NeZero l]
        (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l),
        L.IsAlternating → ∃ (J : ℕ → Polynomial ℤ) (Φ : ℕ → ℤ⸨X⸩),
          (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
            LinkPoly.IsLowestNormalisation (f D o n) (J n)) ∧
          QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ ∧
          (∀ i : ℕ, QSeries.QTendsto (fun n => HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
            (((J n : PowerSeries ℤ) : ℤ⸨X⸩) -
              ∑ j ∈ Finset.range i, Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)) (Φ i)) ∧
          ∀ (D : Diagram.PD) (o : D.Orientation),
            D.IsDiagramOf o L → D.IsAlternating → D.IsReduced →
            (∀ (i : ℕ) (d : ℤ) (n : ℕ), N D (i, d) ≤ n → ∀ e < d,
              (HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
                (((J n : PowerSeries ℤ) : ℤ⸨X⸩) - ∑ j ∈ Finset.range i,
                  Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)).coeff e = (Φ i).coeff e) ∧
            (∀ (i : ℕ) (d e x : ℤ),
              (e, x) ∈ C D (i, d) ↔ e < d ∧ x ≠ 0 ∧ (Φ i).coeff e = x) ∧
            ∀ (m : ℕ) (d : ℤ) (i : ℕ) (e x : ℤ), (i, e, x) ∈ F D (m, d) ↔
              i < m ∧ e < d ∧ x ≠ 0 ∧ (PowerSeries.coeff i (PowerSeries.mk Φ)).coeff e = x := by
  set N₀ : List ℕ → ℕ × ℤ → ℕ := fun c a => codePlace c a.1 a.2 with hN₀
  set C₀ : List ℕ → ℕ × ℤ → List (ℤ × ℤ) := fun c a =>
    limitTerms (fun j e => codePlace c j (e + 1)) (co c) (codeThreshold c a.1) a.1 a.2 with hC₀
  set F₀ : List ℕ → ℕ × ℤ → List (ℕ × ℤ × ℤ) := fun c a =>
    (List.range a.1).flatMap fun i => (C₀ c (i, a.2)).map fun p => (i, p.1, p.2) with hF₀
  have hNp : Primrec₂ N₀ := primrec_codePlace.to₂
  have hCp : Primrec₂ C₀ :=
    (primrec_limitTerms (thr' := fun c j e => codePlace c j (e + 1))
      (primrec_codePlace.comp (fst.pair ((fst.comp snd).pair
        (int_add.comp (snd.comp snd) (const 1))))) hco primrec_codeThreshold).to₂
  have hFp : Primrec₂ F₀ :=
    (list_flatMap (list_range.comp (fst.comp snd))
      (list_map (hCp.comp (fst.comp fst) (snd.pair (snd.comp (snd.comp fst))))
        ((snd.comp fst).pair ((fst.comp snd).pair (snd.comp snd))).to₂).to₂).to₂
  refine ⟨fun D => N₀ D.codeList, fun D => C₀ D.codeList, fun D => F₀ D.codeList,
    ⟨N₀, hNp.to_comp, fun _ _ => rfl⟩, ⟨C₀, hCp.to_comp, fun _ _ => rfl⟩,
    ⟨F₀, hFp.to_comp, fun _ _ => rfl⟩, fun l _ L hL => ?_⟩
  obtain ⟨J, Φ, hJ, hΦ, hlim, hD⟩ := hf l L hL
  refine ⟨J, Φ, hJ, hΦ, hlim, fun D o hDo ha hr => ?_⟩
  obtain ⟨hcoef, hst⟩ := hD D o hDo ha hr
  have hlow : ∀ (i : ℕ) (e : ℤ), e < -(codeThreshold D.codeList i : ℤ) → (Φ i).coeff e = 0 :=
    fun i e he => ((hst i).of_limits hΦ).1 i le_rfl e (by rwa [codeThreshold_codeList] at he)
  have hplace : ∀ (i : ℕ) (d : ℤ) (n : ℕ), codePlace D.codeList i d ≤ n → ∀ e < d,
      (HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
        (((J n : PowerSeries ℤ) : ℤ⸨X⸩) - ∑ j ∈ Finset.range i,
          Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)).coeff e = (Φ i).coeff e :=
    fun i d n hn => by
      simp only [codePlace, codeThreshold_codeList] at hn
      exact ((hst i).of_limits hΦ).2 d n (by omega) (by omega)
  have hrec : ∀ (j : ℕ) (e : ℤ), (Φ j).coeff e =
      co D.codeList (codePlace D.codeList j (e + 1))
          (e + j * ((codePlace D.codeList j (e + 1) : ℤ) + 1)) -
        ∑ i ∈ Finset.range j, (Φ i).coeff
          (e + ((j - i : ℕ) : ℤ) * ((codePlace D.codeList j (e + 1) : ℤ) + 1)) := by
    intro j e
    rw [← hplace j (e + 1) _ le_rfl e (by omega)]
    generalize codePlace D.codeList j (e + 1) = n
    rw [hcoef, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    refine congrArg₂ (· - ·) (congrArg _ (by push_cast; ring)) (sum_congr rfl fun i hi => ?_)
    show (Φ i * qPow ((i * (n + 1) : ℕ) : ℤ)).coeff _ = _
    rw [coeff_mul_qPow]
    refine congrArg _ ?_
    push_cast [(Finset.mem_range.1 hi).le]
    ring
  have hC : ∀ (i : ℕ) (d e x : ℤ),
      (e, x) ∈ C₀ D.codeList (i, d) ↔ e < d ∧ x ≠ 0 ∧ (Φ i).coeff e = x :=
    fun i d e x => mem_limitTerms (Φ := fun j e => (Φ j).coeff e) hrec
      (fun e he => hlow i e he) d e x
  refine ⟨hplace, hC, fun m d i e x => ?_⟩
  simp only [hF₀, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
    PowerSeries.coeff_mk]
  constructor
  · rintro ⟨i', hi', ⟨e', x'⟩, hp, rfl, rfl, rfl⟩
    exact ⟨hi', (hC i' d e' x').1 hp⟩
  · rintro ⟨hi, h⟩
    exact ⟨i, hi, (e, x), (hC i d e x).2 h, rfl, rfl, rfl⟩

/-- The coefficient at `i` of the quotient by `1 + q + ... + q ^ n` of the polynomial with the
coefficients `g`. -/
def ratioCoeff (g : ℕ → ℤ) (n i : ℕ) : ℤ :=
  ((List.range (i + 1)).map fun t => if t * (n + 1) ≤ i then
    g (i - t * (n + 1)) - (if i - t * (n + 1) = 0 then 0 else g (i - t * (n + 1) - 1))
    else 0).sum

/-- `StandardForms.JonesTail.ratioCoeff` undoes the product by `1 + q + ... + q ^ n`. -/
theorem ratioCoeff_eq {J J₀ : Polynomial ℤ} {n : ℕ}
    (h : J₀ = (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * J) (i : ℕ) :
    ratioCoeff J₀.coeff n i = J.coeff i := by
  set u : ℕ → ℤ := fun j => J₀.coeff j - (if j = 0 then 0 else J₀.coeff (j - 1)) with hu
  have hd : ∀ j, u j = J.coeff j - (if n + 1 ≤ j then J.coeff (j - (n + 1)) else 0) := by
    intro j
    have h1 := congrArg (fun p : Polynomial ℤ => p.coeff j)
      (show (1 - Polynomial.X) * J₀ = J - Polynomial.X ^ (n + 1) * J by
        rw [h, ← mul_assoc, mul_neg_geom_sum, sub_mul, one_mul])
    simp only [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul'] at h1
    rw [← h1, hu]
    rcases j with _ | j <;> simp
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have e : ∀ j, ratioCoeff J₀.coeff n j = ∑ t ∈ Finset.range (j + 1),
        if t * (n + 1) ≤ j then u (j - t * (n + 1)) else 0 := fun j => by
      rw [ratioCoeff, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rw [e, Finset.sum_range_succ', zero_mul, if_pos (Nat.zero_le i), Nat.sub_zero, hd i]
    by_cases hi : n + 1 ≤ i
    · have h2 : ∑ t ∈ Finset.range i,
          (if (t + 1) * (n + 1) ≤ i then u (i - (t + 1) * (n + 1)) else 0) =
          ∑ t ∈ Finset.range (i - (n + 1) + 1),
            if t * (n + 1) ≤ i - (n + 1) then u (i - (n + 1) - t * (n + 1)) else 0 := by
        refine ((Finset.sum_subset ?_ fun t _ ht => ?_).symm.trans
          (Finset.sum_congr rfl fun t _ => ?_))
        · intro t ht
          simp only [Finset.mem_range] at ht ⊢
          omega
        · refine if_neg fun hle => ht (Finset.mem_range.2 ?_)
          rw [Nat.succ_mul] at hle
          have : t ≤ t * (n + 1) := Nat.le_mul_of_pos_right t (Nat.succ_pos n)
          omega
        · rw [Nat.succ_mul]
          by_cases hle : t * (n + 1) + (n + 1) ≤ i
          · rw [if_pos hle, if_pos (by omega)]
            congr 1
            omega
          · rw [if_neg hle, if_neg (by omega)]
      rw [h2, ← e, ih _ (by omega), if_pos hi]
      ring
    · rw [Finset.sum_eq_zero fun t _ => if_neg fun hle => hi ?_, if_neg hi]
      · ring
      · exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos t)) hle

/-- The coefficient of the quotient is primitive recursive in the data. -/
theorem primrec_ratioCoeff {α : Type*} [Primcodable α] {g : α → ℕ → ℤ} {n i : α → ℕ}
    (hg : Primrec₂ g) (hn : Primrec n) (hi : Primrec i) :
    Primrec fun a => ratioCoeff (g a) (n a) (i a) := by
  have hp : Primrec fun y : α × ℕ => y.2 * (n y.1 + 1) :=
    nat_mul.comp snd (succ.comp (hn.comp fst))
  have hd : Primrec fun y : α × ℕ => i y.1 - y.2 * (n y.1 + 1) :=
    nat_sub.comp (hi.comp fst) hp
  exact primrec_int_list_sum.comp (list_map (list_range.comp (succ.comp hi))
    (Primrec.ite (nat_le.comp hp (hi.comp fst))
      (int_sub.comp (hg.comp fst hd) (Primrec.ite (Primrec.eq.comp hd (const 0)) (const 0)
        (hg.comp fst (nat_sub.comp hd (const 1)))))
      (const 0)).to₂)

end StandardForms.JonesTail
