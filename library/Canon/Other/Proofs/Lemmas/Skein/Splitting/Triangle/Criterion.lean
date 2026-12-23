import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL2.Filtration
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.SquareAlgebra
import Mathlib.RingTheory.OrzechProperty

/-!
# Free modules recognised inside the tensor square of the quantum coordinate algebra

The value at `1 ⊗ 1` of a word in the entries of the two copies of `O_q(SL(2))` lies in the
filtration by the numbers of entries of each copy, whatever their order. A family indexed by pairs
of degrees, with as many members in each pair as there are tensors of basis monomials, whose
values span the filtration is therefore linearly independent, and the module it spans is mapped
isomorphically onto the tensor square.
-/

noncomputable section

open Finset TensorProduct Submodule

namespace Canon.QuantumTrace

open CoordinateSL2 (basisMonomial monomialDegree degreeSpan)
open Skein.BigonSkeinAlgebra (standardEntry)

variable {R : Type*} [CommRing R] (ω : Rˣ)

/-- The tensors of combinations with at most `P.1` and at most `P.2` factors. -/
def squareSpan (P : ℕ × ℕ) : Submodule R (CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)) :=
  map₂ (TensorProduct.mk R (CoordinateSL2 (ω ^ 4)) (CoordinateSL2 (ω ^ 4)))
    (degreeSpan (ω ^ 4) P.1) (degreeSpan (ω ^ 4) P.2)

/-- A standard entry has degree one. -/
theorem standardEntry_mem_degreeSpan (p q : ℤˣ) :
    standardEntry (ω ^ 4) p q ∈ degreeSpan (ω ^ 4) 1 := by
  unfold standardEntry
  split_ifs <;> exact CoordinateSL2.gen_mem_degreeSpan _

/-- An algebra map carries the combinations of products of at most `k` generators into a
filtration that contains its values on the entries in the first step. -/
theorem map_degreeSpan_le {A : Type*} [Ring A] [Algebra R A]
    (ψ : CoordinateSL2 (ω ^ 4) →ₐ[R] A)
    (S : ℕ → Submodule R A) (hmono : Monotone S) (h1 : (1 : A) ∈ S 0)
    (hmul : ∀ {a b : ℕ} {x y : A}, x ∈ S a → y ∈ S b → x * y ∈ S (a + b))
    (hentry : ∀ p t, ψ (standardEntry (ω ^ 4) p t) ∈ S 1) {k : ℕ} {z : CoordinateSL2 (ω ^ 4)}
    (hz : z ∈ degreeSpan (ω ^ 4) k) : ψ z ∈ S k := by
  have hgen : ∀ e : CoordinateSL2.Entry, ψ (CoordinateSL2.gen e) ∈ S 1 := fun e => by
    obtain rfl | rfl | rfl | rfl := e.eq_or
    exacts [by simpa [standardEntry] using hentry 1 1, by simpa [standardEntry] using hentry 1 (-1),
      by simpa [standardEntry] using hentry (-1) 1,
      by simpa [standardEntry] using hentry (-1) (-1)]
  have hpow : ∀ (e : CoordinateSL2.Entry) (n j : ℕ) x,
      ψ x ∈ S j → ψ (x * CoordinateSL2.gen e ^ n) ∈ S (j + n) := fun e n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro j x hx
      rw [pow_succ (CoordinateSL2.gen e), ← mul_assoc, map_mul]
      exact hmul (a := j + n) (ih j x hx) (hgen e)
  refine (show degreeSpan (ω ^ 4) k ≤ (S k).comap ψ.toLinearMap from span_le.2 fun y hy => ?_) hz
  rw [← CoordinateSL2.monomialsUpTo_eq_image] at hy
  change ψ y ∈ S k
  obtain ⟨l, m, n, hk, rfl | ⟨-, rfl⟩⟩ := hy <;> rw [← one_mul (CoordinateSL2.gen _ ^ l)] <;>
    exact hmono (show 0 + l + m + n ≤ k by omega)
      (hpow _ n _ _ (hpow _ m _ _ (hpow _ l 0 1 (by rw [map_one]; exact h1))))

/-- The exchange map keeps the degree. -/
theorem exchange_mem_degreeSpan {k : ℕ} {z : CoordinateSL2 (ω ^ 4)}
    (hz : z ∈ degreeSpan (ω ^ 4) k) (p b : ℤˣ) : exchange ω z p b ∈ degreeSpan (ω ^ 4) k := by
  let S : ℕ → Submodule R (Matrix ℤˣ ℤˣ (CoordinateSL2 (ω ^ 4))) := fun j =>
    (Submodule.pi Set.univ fun _ => Submodule.pi Set.univ fun _ => degreeSpan (ω ^ 4) j).comap
      (Matrix.ofLinearEquiv R).symm.toLinearMap
  have h : exchange ω z ∈ S k := by
    refine map_degreeSpan_le ω (exchange ω) S
      (fun i j h M hM => fun a _ b _ => CoordinateSL2.degreeSpan_mono h (hM a trivial b trivial))
      (fun a _ b _ => ?_) (fun {i j x y} hx hy a _ b _ => ?_) (fun y q a _ b _ => ?_) hz
    · show (1 : Matrix ℤˣ ℤˣ (CoordinateSL2 (ω ^ 4))) a b ∈ _
      rw [Matrix.one_apply]
      split_ifs
      exacts [CoordinateSL2.one_mem_degreeSpan, zero_mem _]
    · show (x * y) a b ∈ _
      rw [Matrix.mul_apply]
      exact sum_mem fun c _ =>
        CoordinateSL2.mul_mem_degreeSpan (hx a trivial c trivial) (hy c trivial b trivial)
    · show exchange ω (standardEntry (ω ^ 4) y q) a b ∈ _
      rw [exchange_standardEntry]
      exact sum_mem fun c _ => Submodule.smul_mem _ _ (standardEntry_mem_degreeSpan ω _ _)
  exact h p trivial b trivial

/-- An entry of the first copy raises the first degree by one. -/
theorem squareLeft_standardEntry_mem {P : ℕ × ℕ} (p q : ℤˣ)
    {x : CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)} (hx : x ∈ squareSpan ω P) :
    squareLeft ω (standardEntry (ω ^ 4) p q) x ∈ squareSpan ω (P.1 + 1, P.2) := by
  refine (show squareSpan ω P ≤ (squareSpan ω (P.1 + 1, P.2)).comap
    (squareLeft ω (standardEntry (ω ^ 4) p q)) from map₂_le.2 fun z hz w hw => ?_) hx
  rw [mem_comap, TensorProduct.mk_apply, squareLeft_tmul]
  refine apply_mem_map₂ _ ?_ hw
  rw [add_comm]
  exact CoordinateSL2.mul_mem_degreeSpan (standardEntry_mem_degreeSpan ω p q) hz

/-- An entry of the second copy raises the second degree by one. -/
theorem squareRight_standardEntry_mem {P : ℕ × ℕ} (p q : ℤˣ)
    {x : CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)} (hx : x ∈ squareSpan ω P) :
    squareRight ω (standardEntry (ω ^ 4) p q) x ∈ squareSpan ω (P.1, P.2 + 1) := by
  refine (show squareSpan ω P ≤ (squareSpan ω (P.1, P.2 + 1)).comap
    (squareRight ω (standardEntry (ω ^ 4) p q)) from map₂_le.2 fun z hz w hw => ?_) hx
  rw [mem_comap, TensorProduct.mk_apply, squareRight_standardEntry, squareEntry_tmul]
  refine sum_mem fun b _ => apply_mem_map₂ _ (exchange_mem_degreeSpan ω hz p b) ?_
  rw [add_comm]
  exact CoordinateSL2.mul_mem_degreeSpan (standardEntry_mem_degreeSpan ω _ q) hw

/-- The value of a row sends `1 ⊗ 1` into the filtration at the numbers of its ends on the two
sides, whatever their order. -/
theorem rowValue_mem_squareSpan (E : List (Bool × ℤˣ)) (f : VertexModel.State R ℤˣ) :
    rowValue (squareWeights ω) E f (1 ⊗ₜ 1) ∈
      squareSpan ω (E.countP fun e => !e.1, E.countP fun e => e.1) := by
  induction E generalizing f with
  | nil =>
    rw [rowValue_nil, LinearMap.smul_apply, Module.End.one_apply]
    exact Submodule.smul_mem _ _ (apply_mem_map₂ _ CoordinateSL2.one_mem_degreeSpan
      CoordinateSL2.one_mem_degreeSpan)
  | cons e E ih =>
    rw [rowValue_cons, LinearMap.sum_apply]
    refine sum_mem fun t _ => ?_
    obtain ⟨b, x⟩ := e
    rw [Module.End.mul_apply]
    cases b
    · simpa [squareWeights] using squareLeft_standardEntry_mem ω x t (ih _)
    · simpa [squareWeights] using squareRight_standardEntry_mem ω t x (ih _)

/-- The tensor of two basis monomials. -/
def squareMonomial (i : (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ)) :
    CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4) :=
  basisMonomial i.1 ⊗ₜ basisMonomial i.2

/-- The pair of degrees of a pair of monomials. -/
def squareDegree (i : (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ)) : ℕ × ℕ :=
  (monomialDegree i.1, monomialDegree i.2)

/-- The filtration is spanned by the tensors of basis monomials of those degrees. -/
theorem squareSpan_eq_span (P : ℕ × ℕ) :
    squareSpan ω P = span R (squareMonomial ω '' {i | squareDegree i ≤ P}) := by
  rw [squareSpan, degreeSpan, degreeSpan, map₂_span_span, Set.image2_image_left,
    Set.image2_image_right]
  congr 1
  ext x
  simp [squareMonomial, squareDegree, Prod.le_def, and_assoc]

/-- The tensors of basis monomials are linearly independent. -/
theorem linearIndependent_squareMonomial :
    LinearIndependent R (squareMonomial ω) := by
  let B : Module.Basis (ℤ × ℕ × ℕ) R (CoordinateSL2 (ω ^ 4)) :=
    .mk CoordinateSL2.linearIndependent_basisMonomial
      (by rw [CoordinateSL2.range_basisMonomial, CoordinateSL2.span_canonicalBasis])
  convert (B.tensorProduct B).linearIndependent using 1
  · funext i
    simp [B, squareMonomial, Module.Basis.tensorProduct_apply']
  · exact Module.ext rfl

/-- The tensors of basis monomials span the tensor square. -/
theorem span_squareMonomial : span R (Set.range (squareMonomial ω)) = ⊤ := by
  have h : span R (Set.range (basisMonomial (q := ω ^ 4))) = ⊤ := by
    rw [CoordinateSL2.range_basisMonomial, CoordinateSL2.span_canonicalBasis]
  rw [show Set.range (squareMonomial ω) = Set.image2
      (TensorProduct.mk R (CoordinateSL2 (ω ^ 4)) (CoordinateSL2 (ω ^ 4)) · ·)
      (Set.range basisMonomial) (Set.range basisMonomial) from (Set.image2_range _ _ _).symm,
    ← map₂_span_span, h, TensorProduct.map₂_mk_top_top_eq_top]

/-- Where there are as many vectors as monomials and they span the same submodule, the vectors
are linearly independent. -/
theorem linearIndependent_of_span_eq_span {M S T : Type*} [AddCommGroup M] [Module R M] [Finite T]
    {v : S → M} {w : T → M} (e : S ≃ T) (hw : LinearIndependent R w)
    (h : span R (Set.range v) = span R (Set.range w)) : LinearIndependent R v := by
  let B := Module.Basis.span hw
  let v' : S → span R (Set.range w) := fun s => ⟨v s, h ▸ subset_span ⟨s, rfl⟩⟩
  let φ : span R (Set.range w) →ₗ[R] span R (Set.range w) := B.constr R (v' ∘ e.symm)
  have hrange : LinearMap.range φ = ⊤ := by
    rw [Module.Basis.constr_range, Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    refine (Submodule.map_injective_of_injective (injective_subtype _)) ?_
    rw [map_span, ← Set.range_comp, map_subtype_top]
    exact h
  have : Module.Finite R (span R (Set.range w)) :=
    Module.Finite.span_of_finite R (Set.finite_range w)
  have hinj : Function.Injective φ :=
    OrzechProperty.injective_of_surjective_endomorphism φ (LinearMap.range_eq_top.1 hrange)
  have hv : v' = φ ∘ B ∘ e := by
    funext s
    simp [φ]
  have := ((B.linearIndependent.comp e e.injective).map' φ (LinearMap.ker_eq_bot.2 hinj))
  rw [← hv] at this
  exact this.map' (span R (Set.range w)).subtype (ker_subtype _)

variable {M ι : Type*} [AddCommGroup M] [Module R M] {D : ι → M} {β : ι → ℕ × ℕ}
  {f : M →ₗ[R] CoordinateSL2 (ω ^ 4) ⊗[R] CoordinateSL2 (ω ^ 4)}

/-- A family with as many members in each pair of degrees as there are tensors of monomials, whose
values span the filtration, is linearly independent, and if it spans its module, that module is
carried isomorphically onto the tensor square. -/
theorem bijective_of_span_squareSpan
    (hcard : ∀ P : ℕ × ℕ, Nat.card {x // β x = P} = (P.1 + 1) ^ 2 * (P.2 + 1) ^ 2)
    (hle : ∀ x, f (D x) ∈ squareSpan ω (β x))
    (hge : ∀ i, squareMonomial ω i ∈ (span R (D '' {x | β x ≤ squareDegree i})).map f)
    (hspan : span R (Set.range D) = ⊤) :
    LinearIndependent R D ∧ Function.Bijective f := by
  classical
  have hT : ∀ P : ℕ × ℕ, Nat.card {i // squareDegree i = P} =
      (P.1 + 1) ^ 2 * (P.2 + 1) ^ 2 := fun P => by
    rw [Nat.card_congr ((Equiv.subtypeEquivRight fun i => by
        simp [squareDegree, Prod.ext_iff]).trans
      (Equiv.subtypeProdEquivProd (p := fun i => monomialDegree i = P.1)
        (q := fun i => monomialDegree i = P.2))),
      Nat.card_prod, CoordinateSL2.natCard_monomialDegree, CoordinateSL2.natCard_monomialDegree]
  have hfinS : ∀ P, Finite {x // β x = P} := fun P =>
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hfinT : ∀ P, Finite {i // squareDegree i = P} := fun P =>
    Nat.finite_of_card_ne_zero (by rw [hT]; positivity)
  let e : ι ≃ (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ) :=
    Equiv.ofFiberEquiv fun P => Classical.choice <| by
      have := hfinS P
      have := hfinT P
      exact Nonempty.intro (Finite.equivFinOfCardEq (hcard P) |>.trans
        (Finite.equivFinOfCardEq (hT P)).symm)
  have he : ∀ x, squareDegree (e x) = β x := fun x => Equiv.ofFiberEquiv_map _ x
  -- on each bounded piece the values and the monomials span the same
  have hLI : LinearIndependent R (f ∘ D) := by
    refine linearIndependent_iff'.2 fun s c hc x hx => ?_
    obtain ⟨P, hP⟩ : ∃ P : ℕ × ℕ, ∀ x ∈ s, β x ≤ P :=
      ⟨s.sup β, fun x hx => Finset.le_sup hx⟩
    let eP : {x // β x ≤ P} ≃ {i // squareDegree i ≤ P} :=
      e.subtypeEquiv fun x => by rw [he]
    have : Finite {i // squareDegree i ≤ P} := by
      refine Finite.of_surjective
        (fun q : Σ Q : Set.Iic P, {i // squareDegree i = Q.1} =>
          (⟨q.2.1, le_of_eq_of_le q.2.2 q.1.2⟩ : {i // squareDegree i ≤ P}))
        fun i => ⟨⟨⟨squareDegree i.1, i.2⟩, i.1, rfl⟩, rfl⟩
    have hli : LinearIndependent R fun x : {x // β x ≤ P} => f (D x) := by
      refine linearIndependent_of_span_eq_span eP
        ((linearIndependent_squareMonomial ω).comp _ Subtype.val_injective) ?_
      rw [show Set.range (squareMonomial ω ∘ Subtype.val) =
        squareMonomial ω '' {i | squareDegree i ≤ P}
            by rw [Set.range_comp, Subtype.range_coe_subtype]]
      refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
      · rintro _ ⟨⟨x, hx⟩, rfl⟩
        rw [← squareSpan_eq_span]
        have h := hle x
        rw [squareSpan_eq_span] at h ⊢
        exact span_mono (Set.image_mono fun i hi => le_trans hi hx) h
      · rintro _ ⟨i, hi, rfl⟩
        obtain ⟨z, hz, hzi⟩ := hge i
        rw [← hzi]
        refine (show span R (D '' {x | β x ≤ squareDegree i}) ≤
          (span R (Set.range fun x : {x // β x ≤ P} => f (D x))).comap f from
            span_le.2 ?_) hz
        rintro _ ⟨y, hy, rfl⟩
        exact subset_span ⟨⟨y, le_trans hy hi⟩, rfl⟩
    have h0 := linearIndependent_iff'.1 hli (s.subtype fun x => β x ≤ P) (fun y => c y) <| by
      rw [← hc, Finset.sum_subtype_eq_sum_filter (f := fun y => c y • f (D y)),
        Finset.filter_true_of_mem hP]
      rfl
    exact h0 ⟨x, hP x hx⟩ (by simpa using hx)
  refine ⟨LinearIndependent.of_comp f hLI, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, ← disjoint_top, ← hspan, disjoint_comm]
    exact Submodule.range_ker_disjoint hLI
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← span_squareMonomial ω, span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨z, -, hz⟩ := hge i
    exact ⟨z, hz⟩

end Canon.QuantumTrace
