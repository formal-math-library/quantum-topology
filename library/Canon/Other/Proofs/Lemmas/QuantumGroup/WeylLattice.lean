import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Transport
import Canon.Other.Proofs.Lemmas.QuantumGroup.GenericSpecialisation
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegerForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule

/-!
# The lattice of a Weyl module over `ℤ[s, s⁻¹]`

At a transcendental `ζ = s ^ L` the vectors `F^(w) v_λ` of the Weyl module span a finitely
generated module over `ℤ[s, s⁻¹]` that is stable under Lusztig's form over `ℤ[q, q⁻¹]`; in
particular the Weyl modules of finite type are finite-dimensional.

## Main definitions

* `Canon.laurentSubring s`: the subring `ℤ[s, s⁻¹]`.
* `Canon.LusztigSpecialisation.weylLattice`: the lattice.
-/

noncomputable section

open Finsupp

namespace Canon

section LaurentSubring

variable {k : Type*} [Field k]

/-- The subring `ℤ[s, s⁻¹]` of a field. -/
def laurentSubring (s : kˣ) : Subring k :=
  (LaurentPolynomial.eval₂ (Int.castRingHom k) s).range

variable {s ζ : kˣ} {L : ℕ}

lemma zpow_mem_laurentSubring (a : ℤ) : ((s ^ a : kˣ) : k) ∈ laurentSubring s :=
  ⟨LaurentPolynomial.T a, LaurentPolynomial.eval₂_T _ _ a⟩

lemma pow_zpow_mem_laurentSubring (hs : s ^ L = ζ) (a : ℤ) :
    ((ζ ^ a : kˣ) : k) ∈ laurentSubring s := by
  rw [← hs, ← zpow_natCast, ← zpow_mul]
  exact zpow_mem_laurentSubring _

/-- A value in `ℤ[s, s⁻¹]` of a function of a unit that commutes with ring maps, at a power
of `s`. -/
lemma map_mem_laurentSubring (hs : s ^ L = ζ) (d : ℕ)
    (f : ∀ {R : Type} [CommRing R], Rˣ → R) (g : kˣ → k)
    (h : ∀ u : (LaurentPolynomial ℤ)ˣ,
      LaurentPolynomial.eval₂ (Int.castRingHom k) s (f u) =
        g (Units.map (LaurentPolynomial.eval₂ (Int.castRingHom k) s : _ →* k) u)) :
    g (ζ ^ d) ∈ laurentSubring s := by
  refine ⟨f ((LaurentPolynomial.isUnit_T 1).unit ^ (L * d)), ?_⟩
  rw [h, map_pow]
  congr 1
  refine Units.ext ?_
  simp [← hs, pow_mul]

lemma qChoose_mem_laurentSubring (hs : s ^ L = ζ) (d : ℕ) (m : ℤ) (t : ℕ) :
    qChoose (ζ ^ d) m t ∈ laurentSubring s :=
  map_mem_laurentSubring hs d (fun u => qChoose u m t) (fun u => qChoose u m t) fun _ =>
    map_qChoose _ _ m t

lemma qFactorial_mem_laurentSubring (hs : s ^ L = ζ) (d n : ℕ) :
    qFactorial (ζ ^ d) n ∈ laurentSubring s :=
  map_mem_laurentSubring hs d (fun u => qFactorial u n) (fun u => qFactorial u n) fun _ =>
    map_qFactorial _ _ n

end LaurentSubring

open QuantumGroup lusztigForm

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ}

namespace QuantumGroup

/-- In finite type `V(λ)` is finite-dimensional. -/
lemma finiteDimensional_highestWeightModule (hD : D.IsFiniteType) :
    FiniteDimensional (RatFunc ℚ) (HighestWeightModule D n) := by
  set l : I → ℤ := fun i => (n i : ℤ)
  have hl : D.weightLattice.IsDominant l := fun i => Int.natCast_nonneg _
  have hv : highestWeightVector D n ∈ weightSpace D qVar (HighestWeightModule D n) l :=
    mem_weightSpace.2 fun i => Ki_smul_highestWeightVector i
  have hker : singularSubmodule D qVar l ≤
      LinearMap.ker (Verma.desc hv E_smul_highestWeightVector) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    show Verma.desc hv E_smul_highestWeightVector (singularVector D qVar l i) = 0
    rw [singularVector, Verma.desc_mk, negHom_theta_pow, Int.toNat_natCast]
    exact F_pow_smul_highestWeightVector i
  have := finiteDimensional_dominantModule (k := RatFunc ℚ) hl NegativeHalf.qVar_pow_ne_one hD
  refine Module.Finite.of_surjective
    (((singularSubmodule D qVar l).liftQ _ hker).restrictScalars (RatFunc ℚ)) fun w => ?_
  obtain ⟨u, rfl⟩ := HighestWeightModule.mk_surjective w
  refine ⟨u • (singularSubmodule D qVar l).mkQ (Verma.mk D qVar l 1), ?_⟩
  rw [LinearMap.coe_restrictScalars, map_smul, Submodule.mkQ_apply, Submodule.liftQ_apply,
    Verma.desc_mk, map_one, one_smul, HighestWeightModule.mk_eq_smul]

end QuantumGroup

namespace lusztigForm

/-- In finite type only finitely many degrees carry non-zero vectors `F^(w) v_λ`. -/
lemma finite_fDegree [Finite I] (hD : D.IsFiniteType) :
    {η | ∃ w, fDegree w = η ∧ fVector D n w ≠ 0}.Finite := by
  have := finiteDimensional_highestWeightModule (n := n) hD
  refine ((finite_weights (D := D) (V := HighestWeightModule D n)
    NegativeHalf.qVar_pow_ne_one).preimage
    (f := fun η => (fun i => (n i : ℤ)) - D.weightLattice.rootHom η) fun a _ b _ e =>
      hD.rootHom_injective (sub_right_injective e)).subset ?_
  rintro _ ⟨w, rfl, hw⟩
  exact (Submodule.ne_bot_iff _).2
    ⟨_, QuantumGroup.mem_weightSpace.2 fun i => Ki_smul_fVector i w, hw⟩

lemma fMonomial_filter (w : List (I × ℕ)) :
    fMonomial D (w.filter fun x => x.2 ≠ 0) = fMonomial D w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases eq_or_ne x.2 0 with h | h
    · have e : dividedF D x.1 x.2 = 1 := Subtype.ext (by
        simp [lusztigForm.dividedF, QuantumGroup.dividedF, h, qFactorial_zero])
      rw [List.filter_cons_of_neg (by simpa using h), ih, fMonomial, fMonomial, List.map_cons,
        List.prod_cons, e, one_mul]
    · rw [List.filter_cons_of_pos (by simpa using h), fMonomial, List.map_cons, List.prod_cons,
        fMonomial, List.map_cons, List.prod_cons, ← fMonomial, ih]
      rfl

lemma fDegree_sum [Fintype I] (w : List (I × ℕ)) :
    ∑ i, fDegree w i = ((w.map Prod.snd).sum : ℕ) := by
  induction w with
  | nil => simp [fDegree]
  | cons x w ih =>
    classical
    simp [fDegree_cons, Finset.sum_add_distrib, ih, Finsupp.single_apply]

/-- In finite type finitely many products of divided powers give every non-zero `F^(w) v_λ`. -/
lemma exists_finite_words [Finite I] (hD : D.IsFiniteType) :
    ∃ W : Set (List (I × ℕ)), W.Finite ∧
      ∀ w, fVector D n w ≠ 0 → ∃ w' ∈ W, fMonomial D w' = fMonomial D w := by
  cases nonempty_fintype I
  obtain ⟨N, hN⟩ := ((finite_fDegree (n := n) hD).image
    fun η : I →₀ ℤ => (∑ i, η i).toNat).bddAbove
  refine ⟨(fun l : List (I × Fin (N + 1)) => l.map fun x => (x.1, (x.2 : ℕ))) ''
    {l | l.length ≤ N}, (List.finite_length_le _ _).image _, fun w hw => ?_⟩
  set w' := w.filter fun x => x.2 ≠ 0
  have hw' : fVector D n w' ≠ 0 := by rwa [fVector, fMonomial_filter]
  have hsum : (w'.map Prod.snd).sum ≤ N := by
    have := hN ⟨fDegree w', ⟨w', rfl, hw'⟩, rfl⟩
    simp only [fDegree_sum, Int.toNat_natCast] at this
    exact this
  have hle : ∀ x ∈ w', x.2 ≤ N := fun x hx =>
    (List.single_le_sum (by simp) _ (List.mem_map_of_mem hx)).trans hsum
  have hlen : w'.length ≤ N := by
    refine le_trans ?_ hsum
    have := List.card_nsmul_le_sum (w'.map Prod.snd) 1 fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := (List.mem_filter.1 hx).2
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    simpa using this
  refine ⟨w', ⟨w'.attach.map fun x => (x.1.1, ⟨x.1.2, Nat.lt_succ_of_le (hle _ x.2)⟩),
    by simpa using hlen, ?_⟩, fMonomial_filter w⟩
  simp [List.map_map, Function.comp_def, List.attach_map_subtype_val]

end lusztigForm

namespace LusztigSpecialisation

variable {k : Type*} [Field k] [CharZero k] {ζ : kˣ}

variable (D ζ n) in
/-- The `ℤ[s, s⁻¹]`-span of the vectors `F^(w) v_λ` in a Weyl module. -/
def weylLattice (s : kˣ) : Submodule (laurentSubring s) (WeylModule D ζ n) :=
  Submodule.span (laurentSubring s)
    (Set.range fun w => ofForm D ζ (fMonomial D w) • weylVector D ζ n)

variable {s : kˣ} {L : ℕ}

lemma fMonomial_smul_mem_weylLattice (w : List (I × ℕ)) :
    ofForm D ζ (fMonomial D w) • weylVector D ζ n ∈ weylLattice D n ζ s :=
  Submodule.subset_span ⟨w, rfl⟩

lemma smul_mem_weylLattice {c : k} (hc : c ∈ laurentSubring s) {x : WeylModule D ζ n}
    (hx : x ∈ weylLattice D n ζ s) : c • x ∈ weylLattice D n ζ s :=
  (weylLattice D n ζ s).smul_mem (⟨c, hc⟩ : laurentSubring s) hx

variable (hs : s ^ L = ζ)

lemma smul_mem_weylLattice_of {a : LusztigSpecialisation D ζ}
    (h : ∀ w, a • ofForm D ζ (fMonomial D w) • weylVector D ζ n ∈ weylLattice D n ζ s)
    {x : WeylModule D ζ n} (hx : x ∈ weylLattice D n ζ s) :
    a • x ∈ weylLattice D n ζ s := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨w, rfl⟩ := hx; exact h w
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Subring.smul_def, smul_comm]
    exact smul_mem_weylLattice c.2 ha

lemma dividedF_smul_mem_weylLattice (i : I) (r : ℕ) {x : WeylModule D ζ n}
    (hx : x ∈ weylLattice D n ζ s) :
    ofForm D ζ (lusztigForm.dividedF D i r) • x ∈ weylLattice D n ζ s :=
  smul_mem_weylLattice_of (fun w => by
    rw [← mul_smul, ← map_mul]
    exact fMonomial_smul_mem_weylLattice ((i, r) :: w)) hx

include hs in
lemma kBinom_smul_mem_weylLattice (i : I) (c : ℤ) (t : ℕ) {x : WeylModule D ζ n}
    (hx : x ∈ weylLattice D n ζ s) :
    ofForm D ζ (lusztigForm.kBinom D i c t) • x ∈ weylLattice D n ζ s :=
  smul_mem_weylLattice_of (fun w => by
    rw [ofForm_smul_fMonomial (u := lusztigForm.kBinom D i c t) (w := w)
      (c := qChoose (laurentQ ^ D.d i) (fWeight D n w i + c) t) (kBinom_smul_fVector i c t w),
      map_qChoose, map_pow, evalLaurent_map_laurentQ]
    exact smul_mem_weylLattice (qChoose_mem_laurentSubring hs _ _ _)
      (fMonomial_smul_mem_weylLattice w)) hx

include hs in
lemma dividedE_smul_mem_weylLattice (i : I) (r : ℕ) {x : WeylModule D ζ n}
    (hx : x ∈ weylLattice D n ζ s) :
    ofForm D ζ (lusztigForm.dividedE D i r) • x ∈ weylLattice D n ζ s := by
  refine smul_mem_weylLattice_of (fun w => ?_) hx
  clear hx
  induction w generalizing r with
  | nil =>
    have h1 : fMonomial D ([] : List (I × ℕ)) = 1 := rfl
    rw [h1, map_one, one_smul]
    rcases eq_or_ne r 0 with rfl | hr
    · rw [show lusztigForm.dividedE D i 0 = 1 from Subtype.ext (by
        simp [lusztigForm.dividedE, QuantumGroup.dividedE, qFactorial_zero]), map_one, one_smul]
      simpa [h1] using fMonomial_smul_mem_weylLattice (D := D) (ζ := ζ) (n := n) (s := s) []
    · rw [dividedE_smul_weylVector i hr]; exact zero_mem _
  | cons y w ih =>
    obtain ⟨j, t⟩ := y
    rw [fMonomial, List.map_cons, List.prod_cons, ← fMonomial, ← mul_smul, ← map_mul, ← mul_assoc]
    rcases eq_or_ne i j with rfl | h
    · have e : lusztigForm.dividedE D i r * lusztigForm.dividedF D i t =
          ∑ a ∈ Finset.range (min r t + 1), lusztigForm.dividedF D i (t - a) *
            lusztigForm.kBinom D i (2 * (a : ℤ) - r - t) a * lusztigForm.dividedE D i (r - a) := by
        refine Subtype.ext ?_
        simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum]
        exact QuantumGroup.dividedE_mul_dividedF r t
      rw [e, Finset.sum_mul, map_sum, Finset.sum_smul]
      refine sum_mem fun a _ => ?_
      rw [map_mul, map_mul, map_mul, mul_smul, mul_smul, mul_smul]
      exact dividedF_smul_mem_weylLattice i _ (kBinom_smul_mem_weylLattice hs i _ _ (ih _))
    · rw [show lusztigForm.dividedE D i r * lusztigForm.dividedF D j t =
          lusztigForm.dividedF D j t * lusztigForm.dividedE D i r from
        Subtype.ext (dividedE_mul_dividedF_of_ne h r t), map_mul, map_mul, mul_smul, mul_smul]
      exact dividedF_smul_mem_weylLattice j _ (ih r)

variable (hζ : Function.Injective (evalLaurent ζ))

include hs in
/-- The lattice is stable under Lusztig's form over `ℤ[q, q⁻¹]`. -/
theorem genericAction_mem_weylLattice {u : GenericQuantumGroup D} (hu : u ∈ integerForm D)
    {x : WeylModule D ζ n} (hx : x ∈ weylLattice D n ζ s) :
    genericAction D hζ (WeylModule D ζ n) u x ∈ weylLattice D n ζ s := by
  induction hu using Subring.closure_induction generalizing x with
  | mem u hu =>
    rcases hu with ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩) | ⟨a, rfl⟩
    · exact (genericAction_coe hζ (lusztigForm.dividedE D i r) x).symm ▸
        dividedE_smul_mem_weylLattice hs i r hx
    · exact (genericAction_coe hζ (lusztigForm.dividedF D i r) x).symm ▸
        dividedF_smul_mem_weylLattice i r hx
    · rw [genericAction_K]
      refine smul_mem_weylLattice_of (fun w => ?_) hx
      rw [← genericAction_K hζ,
        genericAction_K_apply hζ (fMonomial_smul_weylVector_mem_weightSpace D ζ n w)]
      exact smul_mem_weylLattice (pow_zpow_mem_laurentSubring hs _)
        (fMonomial_smul_mem_weylLattice w)
    · rw [genericAction_smul, map_one, LinearMap.smul_apply, map_qVar_zpow]
      exact smul_mem_weylLattice (pow_zpow_mem_laurentSubring hs _) hx
  | zero => simp
  | one => simpa using hx
  | add a b _ _ ha hb => rw [map_add]; exact add_mem (ha hx) (hb hx)
  | neg a _ ha => rw [map_neg]; exact neg_mem (ha hx)
  | mul a b _ _ ha hb => rw [map_mul]; exact ha (hb hx)

variable (s) in
/-- The lattice spans the Weyl module. -/
lemma span_weylLattice : Submodule.span k (weylLattice D n ζ s : Set (WeylModule D ζ n)) = ⊤ :=
  eq_top_iff.2 (span_fMonomial_smul_weylVector.ge.trans (Submodule.span_mono Submodule.subset_span))

variable [Finite I]

/-- The lattice is finitely generated. -/
theorem weylLattice_fg (hD : D.IsFiniteType) : (weylLattice D n ζ s).FG := by
  obtain ⟨W, hW, hcov⟩ := lusztigForm.exists_finite_words (n := n) hD
  refine Submodule.fg_def.2 ⟨(fun w => ofForm D ζ (fMonomial D w) • weylVector D ζ n) '' W,
    hW.image _, le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨w, rfl⟩
  rcases eq_or_ne (fVector D n w) 0 with h | h
  · have e := ofForm_smul_weylVector_eq (ζ := ζ) (u := fMonomial D w) (c := 0)
      (by rw [map_zero, zero_smul]; exact h)
    simp [e]
  · obtain ⟨w', hw', e⟩ := hcov w h
    exact Submodule.subset_span ⟨w', hw', by simp only [e]⟩

/-- In finite type the Weyl modules are finite-dimensional. -/
theorem finiteDimensional_weylModule (hD : D.IsFiniteType) :
    FiniteDimensional k (WeylModule D ζ n) := by
  obtain ⟨S, hS, hspan⟩ := Submodule.fg_def.1 (weylLattice_fg (ζ := ζ) (n := n) (s := 1) hD)
  refine ⟨Submodule.fg_def.2 ⟨S, hS, ?_⟩⟩
  rw [← Submodule.span_span_of_tower (laurentSubring (1 : kˣ)) k S, hspan, span_weylLattice]

end LusztigSpecialisation

end Canon

end
