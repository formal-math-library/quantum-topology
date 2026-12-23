/-
Tests of the Kohno–Drinfeld representation.
-/
import Canon.StrandChord.KohnoDrinfeld
import Canon.Lemmas.StrandChord.ChordSum

/-!
# Tests of the Kohno–Drinfeld representation

The crossed product and the completed algebra of horizontal chord diagrams; the values of the
Knizhnik–Zamolodchikov associator at horizontal chords; the images of the generators of the
braid group, their terms of low degree and the image of a full twist; the permutation of the
image of a braid.
-/

namespace StrandChord

namespace KohnoDrinfeldSanity

open Braid BraidGroup CompletedChordAlgebra KohnoDrinfeld

/-! ### The crossed product and the algebra of horizontal chord diagrams -/

/-- The product of the crossed product: `(D₁, s₁) (D₂, s₂) = (D₁ * s₁(D₂), s₁ s₂)`. -/
theorem single_mul_single (n : ℕ) (s₁ s₂ : Equiv.Perm (Fin n))
    (D₁ D₂ : CompletedHorizontalAlgebra ℂ (Fin n)) :
    (SkewMonoidAlgebra.single s₁ D₁ * SkewMonoidAlgebra.single s₂ D₂ :
        SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n))) =
      SkewMonoidAlgebra.single (s₁ * s₂) (D₁ * s₁ • D₂) :=
  SkewMonoidAlgebra.single_mul_single

/-- A permutation of the strands moves the two ends of a chord: `τ(Ω_jk) = Ω_{τ j, τ k}`. -/
theorem smul_chord (n : ℕ) (τ : Equiv.Perm (Fin n)) {j k : Fin n} (h : j ≠ k) :
    τ • GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        ⟨ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k),
          ChordAlgebra.of_chord_mem_horizontalPart ℂ h⟩ =
      GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        ⟨ChordAlgebra.of ℂ (Fin n) (Diagram.chord (τ j) (τ k)),
          ChordAlgebra.of_chord_mem_horizontalPart ℂ (τ.injective.ne h)⟩ := by
  refine GradedCompletion.ext fun d => ?_
  rw [CompletedHorizontalAlgebra.component_smul, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · exact ChordAlgebra.pull_symm_of_chord ℂ τ h
  · exact map_zero _

/-- The chord between two different strands is a horizontal diagram with one chord. -/
theorem of_chord_mem_horizontalPart (n : ℕ) {j k : Fin n} (h : j ≠ k) :
    ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k) ∈ ChordAlgebra.horizontalPart ℂ (Fin n) 1 :=
  ChordAlgebra.of_chord_mem_horizontalPart ℂ h

/-- A stack of two chords between different strands is a horizontal diagram with two
chords. -/
theorem of_chord_mul_chord_mem_horizontalPart (n : ℕ) {j k l m : Fin n} (h : j ≠ k)
    (h' : l ≠ m) :
    ChordAlgebra.of ℂ (Fin n) (Diagram.chord j k * Diagram.chord l m) ∈
      ChordAlgebra.horizontalPart ℂ (Fin n) 2 := by
  rw [map_mul]
  exact SetLike.mul_mem_graded (ChordAlgebra.of_chord_mem_horizontalPart ℂ h)
    (ChordAlgebra.of_chord_mem_horizontalPart ℂ h')

/-- On one strand there is no horizontal diagram with one chord. -/
theorem horizontalPart_one_strand : ChordAlgebra.horizontalPart ℂ (Fin 1) 1 = ⊥ := by
  unfold ChordAlgebra.horizontalPart
  rw [pow_one, Submodule.span_eq_bot]
  rintro _ ⟨i, j, hij, -⟩
  exact absurd (Subsingleton.elim i j) hij

/-- The chord with both ends on one strand is not horizontal. -/
theorem of_chord_self_notMem_horizontalPart (n : ℕ) (j : Fin n) :
    ChordAlgebra.of ℂ (Fin n) (Diagram.chord j j) ∉ ChordAlgebra.horizontalPart ℂ (Fin n) 1 := by
  intro h
  have h1 := ChordAlgebra.pull_mem_horizontalPart ℂ (fun _ : Fin 1 => some j) 1 _ h
  rw [horizontalPart_one_strand, Submodule.mem_bot, ChordAlgebra.pull_of_chord_self] at h1
  have hf : Finset.univ.filter (fun _ : Fin 1 => some j = some j) = {0} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => trivial⟩
  rw [hf, Finset.sum_singleton, Finset.sum_singleton] at h1
  exact ChordAlgebra.of_ne_zero ℂ (Fin 1) _ h1

/-- The completed algebra of horizontal chord diagrams is a part of the completed algebra of
all chord diagrams on the same strands. -/
theorem toCompleted_injective (n : ℕ) :
    Function.Injective (CompletedHorizontalAlgebra.toCompleted ℂ (Fin n)) :=
  CompletedHorizontalAlgebra.toCompleted_injective ℂ (Fin n)

/-! ### The associator at horizontal chords -/

/-- On three strands `Φ(u₁₂, u₂₃)` is the Knizhnik–Zamolodchikov associator. -/
theorem toCompleted_phi_three :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin 3)
        (phi
          ⟨ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1),
            ChordAlgebra.of_chord_mem_horizontalPart ℂ (by decide)⟩
          ⟨ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2),
            ChordAlgebra.of_chord_mem_horizontalPart ℂ (by decide)⟩) =
      kzAssociator := by
  refine GradedCompletion.ext fun d => ?_
  unfold phi kzAssociator evalChords
  rw [CompletedHorizontalAlgebra.component_toCompleted, GradedCompletion.component_map,
    GradedCompletion.component_map]

/-- In the completed algebra of all chord diagrams `Φ_i` is the Knizhnik–Zamolodchikov
associator with its first strand replaced by the strands before `i` and its other two strands
placed on the strands `i` and `i + 1`. -/
theorem toCompleted_phiAt (n : ℕ) (i : Fin (n - 1)) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (phiAt n i) =
      pull ℂ (fun c : Fin n => if c.val < i.val then some (0 : Fin 3) else
        if c.val = i.val then some 1 else if c.val = i.val + 1 then some 2 else none)
        kzAssociator :=
  KohnoDrinfeld.toCompleted_phiAt n i

/-- The normalisation: `Φ(a, b) = 1 + (a b - b a) / 24 + (terms of degree at least three)`. -/
theorem component_phi (n : ℕ) (a b : ChordAlgebra.horizontalPart ℂ (Fin n) 1) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0 (phi a b) = 1 ∧
      GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1 (phi a b) =
        0 ∧
      GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 2 (phi a b) =
        (24 : ℂ)⁻¹ • ((a : ChordAlgebra ℂ (Fin n)) * b - b * a) :=
  ⟨component_zero_phi a b, component_one_phi a b, component_two_phi a b⟩

/-- The associator at two commuting elements is `1`. -/
theorem phi_of_commute (n : ℕ) (a b : ChordAlgebra.horizontalPart ℂ (Fin n) 1)
    (h : (a : ChordAlgebra ℂ (Fin n)) * b = b * a) : phi a b = 1 :=
  KohnoDrinfeld.phi_of_commute a b h

/-- For the first generator `Φ_i = 1`. -/
theorem phiAt_zero (n : ℕ) (i : Fin (n - 1)) (hi : i.val = 0) : phiAt n i = 1 :=
  phiAt_of_val_eq_zero i hi

/-- The element `Φ_i` is invertible, its constant term being `1`: the inverse in the image of
a generator is never a default value. -/
theorem isUnit_phiAt (n : ℕ) (i : Fin (n - 1)) : IsUnit (phiAt n i) :=
  GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_phi _ _)

/-- The associator is not `1` on three strands: `Φ(u₁₂, u₂₃)` has the term
`(u₁₂ u₂₃ - u₂₃ u₁₂) / 24` of degree two, which is not zero. -/
theorem phiAt_three_ne_one : phiAt 3 1 ≠ 1 := by
  intro h
  have h2 := component_two_phiAt_three
  rw [h, GradedCompletion.component_one, if_neg (by decide)] at h2
  refine ChordAlgebra.of_chord_commutator_ne_zero ℂ two_ne_zero ?_
  have h24 : (24 : ℂ)⁻¹ ≠ 0 := by norm_num
  exact (smul_eq_zero.mp h2.symm).resolve_left h24

/-! ### The images of the generators -/

/-- The generator `σ i` goes to the pair of `Φ_i⁻¹ exp(Ω_{i,i+1} / 2) s_i(Φ_i)` and the
transposition `s_i`. -/
theorem rep_σ (n : ℕ) (i : Fin (n - 1)) :
    kohnoDrinfeldRep n (σ i) =
      SkewMonoidAlgebra.single (adjSwap n i) (kohnoDrinfeldRep.gen n i) :=
  liftMonoid_σ _ _ _ _ i

/-- The image of `σ i` with the inverse of `Φ_i` written as the inverse of a unit: `Φ_i` is
the underlying element of a unit `u`, and `σ i` goes to the pair of
`u⁻¹ exp(Ω_{i,i+1} / 2) s_i(Φ_i)` and the transposition `s_i`. -/
theorem rep_σ_unit (n : ℕ) (i : Fin (n - 1)) :
    ∃ u : (CompletedHorizontalAlgebra ℂ (Fin n))ˣ, (u : CompletedHorizontalAlgebra ℂ (Fin n)) =
        phiAt n i ∧ (kohnoDrinfeldRep n (σ i) =
      SkewMonoidAlgebra.single (adjSwap n i)
        (((u⁻¹ : (CompletedHorizontalAlgebra ℂ (Fin n))ˣ) : CompletedHorizontalAlgebra ℂ (Fin n)) *
          GradedCompletion.exp ((2 : ℂ)⁻¹ •
            GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
              (KohnoDrinfeld.chord n i)) *
          (adjSwap n i • (u : CompletedHorizontalAlgebra ℂ (Fin n))))) := by
  obtain ⟨u, hu⟩ := isUnit_phiAt n i
  refine ⟨u, hu, ?_⟩
  rw [rep_σ, ← Ring.inverse_unit u, hu]
  rfl

/-- The first component of the image of the first generator is `exp(Ω / 2)`, for the chord `Ω`
between the first two strands. -/
theorem gen_zero (n : ℕ) (i : Fin (n - 1)) (hi : i.val = 0) :
    kohnoDrinfeldRep.gen n i =
      GradedCompletion.exp ((2 : ℂ)⁻¹ •
        GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
          (KohnoDrinfeld.chord n i)) := by
  unfold kohnoDrinfeldRep.gen
  rw [phiAt_of_val_eq_zero i hi, Ring.inverse_one, one_mul, smul_one, mul_one]

/-- The image of the first generator: `ρ(σ₁) = (exp(Ω₁₂ / 2), s₁)`. -/
theorem rep_σ_zero (n : ℕ) (i : Fin (n - 1)) (hi : i.val = 0) :
    kohnoDrinfeldRep n (σ i) =
      SkewMonoidAlgebra.single (adjSwap n i)
        (GradedCompletion.exp ((2 : ℂ)⁻¹ •
          GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
            (KohnoDrinfeld.chord n i))) := by
  rw [rep_σ, gen_zero n i hi]

/-- In the completed algebra of all chord diagrams the first component of the image of `σ i`
is `Φ_i⁻¹ R_{i,i+1} s_i(Φ_i)`, where `Φ_i` is the associator with its first strand replaced by
the strands before `i` and `R_{i,i+1} = exp(u_{i,i+1} / 2)`. -/
theorem toCompleted_gen (n : ℕ) (i : Fin (n - 1)) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (kohnoDrinfeldRep.gen n i) =
      Ring.inverse (pull ℂ (BraidRep.cab n i.val) kzAssociator) *
        (rMatrix ℂ (left n i) (right n i)).val *
        permute ℂ (adjSwap n i) (pull ℂ (BraidRep.cab n i.val) kzAssociator) := by
  have h0 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      (phiAt n i) = 1 := component_zero_phi _ _
  unfold kohnoDrinfeldRep.gen
  rw [map_mul, map_mul, CompletedHorizontalAlgebra.toCompleted_smul,
    KohnoDrinfeld.toCompleted_phiAt]
  congr 2
  · unfold CompletedHorizontalAlgebra.toCompleted
    rw [KZAssociator.map_inverse _ _ h0]
    show Ring.inverse (CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (phiAt n i)) = _
    rw [KohnoDrinfeld.toCompleted_phiAt]
  · unfold CompletedHorizontalAlgebra.toCompleted
    rw [GradedCompletion.map_exp]
    show GradedCompletion.exp (CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) _) = _
    rw [toCompleted_half_chord]
    rfl

/-- The image of a generator agrees with the braid group representation of the
Knizhnik–Zamolodchikov associator on all chord diagrams. -/
theorem toCompleted_gen_eq_left_braidRep (n : ℕ) (i : Fin (n - 1)) :
    CompletedHorizontalAlgebra.toCompleted ℂ (Fin n) (kohnoDrinfeldRep.gen n i) =
      (braidRep kzAssociator_isAssociator n (σ i)).left.val := by
  rw [kohnoDrinfeldRep.toCompleted_gen, braidRep, braidRepOfPair_σ]

/-- The first component of the image of a generator begins with `1`. -/
theorem component_zero_gen (n : ℕ) (i : Fin (n - 1)) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      (kohnoDrinfeldRep.gen n i) = 1 := by
  have h0 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      (phiAt n i) = 1 := component_zero_phi _ _
  unfold kohnoDrinfeldRep.gen
  rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul,
    KZAssociator.component_zero_inverse h0, GradedCompletion.component_zero_exp,
    CompletedHorizontalAlgebra.component_smul, h0, map_one, one_mul, one_mul]

/-- The term of degree one of the first component of the image of `σ i` is half the chord
between the strands `i` and `i + 1`. -/
theorem component_one_gen (n : ℕ) (i : Fin (n - 1)) :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        (kohnoDrinfeldRep.gen n i) =
      (2 : ℂ)⁻¹ • ChordAlgebra.of ℂ (Fin n) (Diagram.chord (left n i) (right n i)) := by
  have h0 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      (phiAt n i) = 1 := component_zero_phi _ _
  have h1 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
      (phiAt n i) = 0 := component_one_phi _ _
  unfold kohnoDrinfeldRep.gen
  rw [component_one_mul_exp_mul _ _ (KZAssociator.component_zero_inverse h0)
      (by rw [CompletedHorizontalAlgebra.component_smul, h0, map_one]),
    component_one_inverse h0 h1, CompletedHorizontalAlgebra.component_smul, h1, map_zero,
    zero_add, add_zero]
  rfl

/-- On three strands the term of degree two of the first component of the image of the second
generator is `u₂₃² / 8 - (u₁₂ u₂₃ - u₂₃ u₁₂) / 12`: the two associators contribute the
commutator. -/
theorem component_two_gen_three :
    GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2
        (kohnoDrinfeldRep.gen 3 1) =
      (8 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)) -
        (12 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
          ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
            ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) := by
  have h0 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 0
      (phiAt 3 1) = 1 := component_zero_phi _ _
  have h1 : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 1
      (phiAt 3 1) = 0 := component_one_phi _ _
  unfold kohnoDrinfeldRep.gen
  rw [component_two_mul_exp_mul _ _ (KZAssociator.component_zero_inverse h0)
      (component_one_inverse h0 h1)
      (by rw [CompletedHorizontalAlgebra.component_smul, h0, map_one])
      (by rw [CompletedHorizontalAlgebra.component_smul, h1, map_zero]),
    component_two_inverse h0 h1, CompletedHorizontalAlgebra.component_smul,
    component_two_phiAt_three, map_smul, pull_adjSwap_commutator_three]
  show -((24 : ℂ)⁻¹ • _) + ((2 : ℂ)⁻¹ ^ 2 / 2) • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2)) + (24 : ℂ)⁻¹ • -_ = _
  rw [smul_neg, show ((2 : ℂ)⁻¹ ^ 2 / 2) = (8 : ℂ)⁻¹ from by norm_num,
    show (12 : ℂ)⁻¹ = (24 : ℂ)⁻¹ + (24 : ℂ)⁻¹ from by norm_num, add_smul]
  abel

/-- The image of the square of the first generator, a full twist of the first two strands, is
the pair of `exp(Ω)` and the identity, for the chord `Ω` between the two strands. -/
theorem rep_σ_mul_σ_zero (n : ℕ) (i : Fin (n - 1)) (hi : i.val = 0) :
    kohnoDrinfeldRep n (σ i * σ i) =
      SkewMonoidAlgebra.single 1
        (GradedCompletion.exp
          (GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
            (KohnoDrinfeld.chord n i))) := by
  have hx : GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0
      ((2 : ℂ)⁻¹ • GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        (KohnoDrinfeld.chord n i)) = 0 := by
    rw [map_smul, GradedCompletion.component_ofHomogeneous, if_neg (by decide), smul_zero]
  have hs : adjSwap n i •
      ((2 : ℂ)⁻¹ • GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        (KohnoDrinfeld.chord n i)) =
      (2 : ℂ)⁻¹ • GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
        (KohnoDrinfeld.chord n i) := by
    refine GradedCompletion.ext fun d => ?_
    rw [CompletedHorizontalAlgebra.component_smul, map_smul, map_smul,
      GradedCompletion.component_ofHomogeneous]
    split_ifs
    · show _ • ChordAlgebra.pull ℂ _
        (ChordAlgebra.of ℂ (Fin n) (Diagram.chord (left n i) (right n i))) = _
      rw [ChordAlgebra.pull_symm_of_chord ℂ _ (left_ne_right n i), adjSwap_eq,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Diagram.chord_comm (left_ne_right n i).symm]
      rfl
    · rw [map_zero]
  have he : adjSwap n i • GradedCompletion.exp ((2 : ℂ)⁻¹ •
        GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
          (KohnoDrinfeld.chord n i)) =
      GradedCompletion.exp ((2 : ℂ)⁻¹ •
        GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
          (KohnoDrinfeld.chord n i)) := by
    rw [CompletedHorizontalAlgebra.smul_def, CompletedHorizontalAlgebra.permute,
      GradedCompletion.map_exp]
    exact congrArg GradedCompletion.exp hs
  rw [map_mul, rep_σ_zero n i hi, SkewMonoidAlgebra.single_mul_single, he, adjSwap_eq,
    Equiv.swap_mul_self, ← pow_two, ← GradedCompletion.exp_nsmul hx, two_nsmul, ← add_smul,
    show (2 : ℂ)⁻¹ + 2⁻¹ = 1 from by norm_num, one_smul]

/-! ### The image of a braid -/

/-- The image of a braid is the pair of an invertible element of the completed algebra of
horizontal chord diagrams and the permutation of the braid. -/
theorem rep_eq_single (n : ℕ) (β : BraidGroup n) :
    ∃ a : CompletedHorizontalAlgebra ℂ (Fin n), IsUnit a ∧
      kohnoDrinfeldRep n β = SkewMonoidAlgebra.single (toPerm n β) a := by
  have hβ : β ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨kohnoDrinfeldRep.gen n i,
      GradedCompletion.isUnit_of_component_zero_eq_one _ (component_zero_gen n i), ?_⟩
    rw [rep_σ, toPerm, lift_σ]
  | one => exact ⟨1, isUnit_one, by rw [map_one, map_one]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a * toPerm n x • b, ha.mul ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := hb
      refine ⟨⟨toPerm n x • (u : CompletedHorizontalAlgebra ℂ (Fin n)),
        toPerm n x • ((u⁻¹ : (CompletedHorizontalAlgebra ℂ (Fin n))ˣ) :
          CompletedHorizontalAlgebra ℂ (Fin n)), ?_, ?_⟩, rfl⟩
      · rw [← smul_mul', Units.mul_inv, smul_one]
      · rw [← smul_mul', Units.inv_mul, smul_one]
    · rw [map_mul, map_mul, hxa, hyb, SkewMonoidAlgebra.single_mul_single]
  | inv x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨u, rfl⟩ := ha
    refine ⟨(toPerm n x)⁻¹ • ((u⁻¹ : (CompletedHorizontalAlgebra ℂ (Fin n))ˣ) :
      CompletedHorizontalAlgebra ℂ (Fin n)), ?_, ?_⟩
    · refine ⟨⟨(toPerm n x)⁻¹ • ((u⁻¹ : (CompletedHorizontalAlgebra ℂ (Fin n))ˣ) :
          CompletedHorizontalAlgebra ℂ (Fin n)),
        (toPerm n x)⁻¹ • (u : CompletedHorizontalAlgebra ℂ (Fin n)), ?_, ?_⟩, rfl⟩
      · rw [← smul_mul', Units.inv_mul, smul_one]
      · rw [← smul_mul', Units.mul_inv, smul_one]
    · have h1 : SkewMonoidAlgebra.single (toPerm n x)⁻¹
            ((toPerm n x)⁻¹ • ((u⁻¹ : (CompletedHorizontalAlgebra ℂ (Fin n))ˣ) :
              CompletedHorizontalAlgebra ℂ (Fin n))) * kohnoDrinfeldRep n x = 1 := by
        rw [hxa, SkewMonoidAlgebra.single_mul_single, inv_mul_cancel, ← smul_mul',
          Units.inv_mul, smul_one]
        rfl
      have h2 : kohnoDrinfeldRep n x * kohnoDrinfeldRep n x⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      rw [map_inv (toPerm n) x]
      calc kohnoDrinfeldRep n x⁻¹ = 1 * kohnoDrinfeldRep n x⁻¹ := (one_mul _).symm
        _ = _ := by rw [← h1, mul_assoc, h2, mul_one]

/-- On the pure braids the representation is a homomorphism to the completed algebra of
horizontal chord diagrams: the images of two pure braids are pairs with the identity, and their
first components are multiplied. -/
theorem rep_mul_of_toPerm_eq_one (n : ℕ) (β γ : BraidGroup n) (hβ : toPerm n β = 1)
    (hγ : toPerm n γ = 1) :
    ∃ a b : CompletedHorizontalAlgebra ℂ (Fin n),
      kohnoDrinfeldRep n β = SkewMonoidAlgebra.single 1 a ∧
        kohnoDrinfeldRep n γ = SkewMonoidAlgebra.single 1 b ∧
        kohnoDrinfeldRep n (β * γ) = SkewMonoidAlgebra.single 1 (a * b) := by
  obtain ⟨a, -, ha⟩ := rep_eq_single n β
  obtain ⟨b, -, hb⟩ := rep_eq_single n γ
  rw [hβ] at ha
  rw [hγ] at hb
  refine ⟨a, b, ha, hb, ?_⟩
  rw [map_mul, ha, hb, SkewMonoidAlgebra.single_mul_single, one_mul, one_smul]

/-- The images of two neighbouring generators satisfy the braid relation. -/
theorem rep_braid (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    kohnoDrinfeldRep n (σ i) * kohnoDrinfeldRep n (σ j) * kohnoDrinfeldRep n (σ i) =
      kohnoDrinfeldRep n (σ j) * kohnoDrinfeldRep n (σ i) * kohnoDrinfeldRep n (σ j) := by
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, σ_braid h]

/-! ### What the representation is not -/

/-- The image of a generator is not the unit: its permutation is a transposition. -/
theorem rep_σ_ne_one (n : ℕ) (i : Fin (n - 1)) : kohnoDrinfeldRep n (σ i) ≠ 1 := by
  intro h
  have h1 := congrArg (fun x => SkewMonoidAlgebra.coeff x 1) h
  simp only [rep_σ, SkewMonoidAlgebra.coeff_one, Finsupp.single_eq_same] at h1
  rw [SkewMonoidAlgebra.coeff_single_apply, if_neg] at h1
  · have h2 := congrArg (GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 0) h1
    rw [map_zero, GradedCompletion.component_zero_one] at h2
    exact zero_ne_one (α := ℂ)
      (by simpa using congrArg (ChordAlgebra.augmentation ℂ (Fin n)) h2)
  · rw [adjSwap_eq, Equiv.swap_eq_one_iff]
    exact left_ne_right n i

/-- The image of a full twist of the first two strands is not the unit: the representation does
not factor through the symmetric group. -/
theorem rep_σ_mul_σ_zero_ne_one (n : ℕ) (i : Fin (n - 1)) (hi : i.val = 0) :
    kohnoDrinfeldRep n (σ i * σ i) ≠ 1 := by
  intro h
  rw [rep_σ_mul_σ_zero n i hi] at h
  have h1 := SkewMonoidAlgebra.single_injective _ h
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin n)) 1) h1
  rw [GradedCompletion.component_one_exp, GradedCompletion.component_ofHomogeneous_self,
    GradedCompletion.component_one, if_neg (by decide)] at h2
  exact ChordAlgebra.of_ne_zero ℂ (Fin n) _ h2

/-- The associators cannot be left out: on three strands the first component of the image of
the second generator is not `exp(Ω₂₃ / 2)`. -/
theorem gen_three_ne_exp :
    kohnoDrinfeldRep.gen 3 1 ≠
      GradedCompletion.exp ((2 : ℂ)⁻¹ •
        GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin 3)) 1
          (KohnoDrinfeld.chord 3 1)) := by
  intro h
  have h2 := congrArg (GradedCompletion.component (ChordAlgebra.horizontalPart ℂ (Fin 3)) 2) h
  have he := component_two_mul_exp_mul (𝒜 := ChordAlgebra.horizontalPart ℂ (Fin 3))
    (X := 1) (Y := 1) (2 : ℂ)⁻¹ (KohnoDrinfeld.chord 3 1)
    GradedCompletion.component_zero_one
    (by rw [GradedCompletion.component_one, if_neg (by decide)])
    GradedCompletion.component_zero_one
    (by rw [GradedCompletion.component_one, if_neg (by decide)])
  rw [one_mul, mul_one, GradedCompletion.component_one, if_neg (by decide), zero_add,
    add_zero] at he
  rw [component_two_gen_three, he,
    show ((2 : ℂ)⁻¹ ^ 2 / 2) = (8 : ℂ)⁻¹ from by norm_num] at h2
  refine ChordAlgebra.of_chord_commutator_ne_zero ℂ two_ne_zero ?_
  have h12 : (12 : ℂ)⁻¹ ≠ 0 := by norm_num
  have h3 : (12 : ℂ)⁻¹ • (ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1) *
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) -
    ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 1 2) *
      ChordAlgebra.of ℂ (Fin 3) (Diagram.chord 0 1)) = 0 := sub_eq_self.mp h2
  exact (smul_eq_zero.mp h3).resolve_left h12

end KohnoDrinfeldSanity

end StrandChord
