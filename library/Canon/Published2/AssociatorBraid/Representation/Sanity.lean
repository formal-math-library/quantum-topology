/-
Tests for the braid group representation of a Drinfeld associator.
-/
import Canon.Lemmas.Links2.AssociatorBraid.BraidRep
import Canon.Published2.AssociatorBraid.Crossing.Sanity
import Canon.Published2.AssociatorBraid.Representation
import Canon.StrandChord.KohnoDrinfeld

/-!
# Tests for `Published2.AssociatorBraid.representation`

* The permutation of the image of a braid is the permutation of the braid.
* The first generator goes to `exp(t / 2)` with a transposition.
* In the algebra of all chord diagrams on strands it is the representation of an associator of
  chord diagrams.
* For the Knizhnik–Zamolodchikov associator it is the Kohno–Drinfeld representation
  `StrandChord.kohnoDrinfeldRep`, whose values are series of classes of chord diagrams.
-/

namespace Published2.AssociatorBraidSanity

open AssociatorBraid ChordDiagram ChordDiagram.HorizontalAlgebra Braid Braid.BraidGroup

section General

variable {k : Type*} [CommRing k] [Algebra ℚ k]
  {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}

/-- The permutation of the image of a braid is the permutation of the braid. -/
theorem representation_right (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) {n : ℕ}
    (β : BraidGroup n) : (representation hΦ n β).right = toPerm n β := by
  have h : SemidirectProduct.rightHom.comp (representation hΦ n) = toPerm n :=
    hom_ext fun i => by
      rw [MonoidHom.comp_apply, representation, toPerm, lift_σ, lift_σ]
      rfl
  exact DFunLike.congr_fun h β

/-- The first generator goes to `exp(t / 2)`, for the chord `t` between the first two strands, with
their transposition. -/
theorem representation_σ_zero (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) (n : ℕ) :
    (representation hΦ (n + 2) (σ ⟨0, by omega⟩)).left.val =
        GradedCompletion.exp (algebraMap ℚ k 2⁻¹ •
          GradedCompletion.ofHomogeneous (gradedPart k (n + 2)) 1
            ⟨chord k 0 1 (by simp), chord_mem_gradedPart_one _ _ _⟩) ∧
      (representation hΦ (n + 2) (σ ⟨0, by omega⟩)).right = Equiv.swap 0 1 := by
  rw [representation, lift_σ]
  exact crossing_zero hΦ n

/-- Read in the algebra of all chord diagrams on `n` strands, the series of a braid is its series
for the associator `Φ(t₀₁, t₁₂)` of chord diagrams on three strands. -/
theorem representation_left (hΦ : Associator.IsDrinfeldAssociator (1 : k) Φ) {n : ℕ}
    (β : BraidGroup n) :
    Published2.HorizontalChords.toCompletedChordAlgebra k n (representation hΦ n β).left.val =
      (StrandChord.braidRep (StrandChord.isAssociator_evalChords hΦ) n β).left.val :=
  toCompletedChordAlgebra_representation hΦ β

end General

section KnizhnikZamolodchikov

open StrandChord

/-- The algebra map that sends the chord between two strands to the class of the diagram with this
chord. -/
private noncomputable def toStrands (n : ℕ) : HorizontalAlgebra ℂ n →ₐ[ℂ] ChordAlgebra ℂ (Fin n) :=
  liftFamily (fun i j => ChordAlgebra.of ℂ (Fin n) (Diagram.chord i j))
    (fun i j => by
      by_cases h : i = j
      · rw [h]
      · rw [Diagram.chord_comm h])
    (fun _ _ _ => ChordAlgebra.of_chord_mul_add)
    (fun _ _ _ _ => ChordAlgebra.of_chord_mul_comm)

private theorem toStrands_mem (n d : ℕ) (a : HorizontalAlgebra ℂ n) (ha : a ∈ gradedPart ℂ n d) :
    toStrands n a ∈ ChordAlgebra.horizontalPart ℂ (Fin n) d := by
  have h1 : ∀ c : Chord n, toStrands n (ι ℂ c) ∈ ChordAlgebra.horizontalPart ℂ (Fin n) 1 := by
    intro c
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    rw [toStrands]
    erw [liftFamily_chord]
    exact ChordAlgebra.of_chord_mem_horizontalPart ℂ h
  have h : gradedPart ℂ n d ≤
      (ChordAlgebra.horizontalPart ℂ (Fin n) d).comap (toStrands n).toLinearMap := by
    rw [gradedPart, Submodule.span_le]
    rintro _ ⟨w, rfl, rfl⟩
    change toStrands n (ofWord ℂ w) ∈ ChordAlgebra.horizontalPart ℂ (Fin n) w.length
    clear ha
    induction w with
    | nil =>
      rw [ofWord_nil, map_one]
      exact SetLike.GradedOne.one_mem
    | cons c w ih =>
      rw [ofWord_cons, map_mul, List.length_cons, add_comm]
      exact SetLike.mul_mem_graded (h1 c) ih
  exact h ha

private theorem toStrands_permute {n : ℕ} (π : Equiv.Perm (Fin n)) (a : HorizontalAlgebra ℂ n) :
    toStrands n (permute ℂ π a) =
      ChordAlgebra.pull ℂ (fun c => some (π.symm c)) (toStrands n a) := by
  have h : (toStrands n).comp (permute ℂ π) =
      (ChordAlgebra.pull ℂ fun c => some (π.symm c)).comp (toStrands n) := by
    refine algHom_ext fun c => ?_
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    change toStrands n (permute ℂ π (chord ℂ i j h)) =
      ChordAlgebra.pull ℂ _ (toStrands n (chord ℂ i j h))
    rw [permute_chord, toStrands, liftFamily_chord, liftFamily_chord,
      ChordAlgebra.pull_symm_of_chord ℂ π h]
  exact AlgHom.congr_fun h a

/-- The value of the rescaled Knizhnik–Zamolodchikov series, read in the classes of diagrams. -/
private theorem map_toStrands_value {n : ℕ} (a b : gradedPart ℂ n 1) :
    GradedCompletion.map (toStrands n) (toStrands_mem n)
        (value Associator.isDrinfeldAssociator_one_rescale_phi a b).val =
      KohnoDrinfeld.phi ⟨toStrands n a, toStrands_mem n 1 _ a.2⟩
        ⟨toStrands n b, toStrands_mem n 1 _ b.2⟩ := by
  have h := Associator.map_eval (toStrands n) KZ.phi
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (a : HorizontalAlgebra ℂ n))
    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (b : HorizontalAlgebra ℂ n))
  rw [← Associator.eval_rescale, map_smul, map_smul] at h
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, KohnoDrinfeld.phi, GradedCompletion.component_map]
  have hd := congrArg (PowerSeries.coeff d) h
  rw [PowerSeries.coeff_map, Associator.coeff_eval] at hd
  exact hd

/-- The image of the exponential of half a combination of chords. -/
private theorem map_toStrands_expHalf {n : ℕ} (a : gradedPart ℂ n 1) :
    GradedCompletion.map (toStrands n) (toStrands_mem n) (expHalf a).val =
      GradedCompletion.exp ((2 : ℂ)⁻¹ •
        GradedCompletion.ofHomogeneous (ChordAlgebra.horizontalPart ℂ (Fin n)) 1
          ⟨toStrands n a, toStrands_mem n 1 _ a.2⟩) := by
  refine (GradedCompletion.map_exp _ _ _).trans (congrArg GradedCompletion.exp ?_)
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, map_smul, map_smul, map_smul,
    GradedCompletion.component_ofHomogeneous, GradedCompletion.component_ofHomogeneous,
    map_inv₀, map_ofNat]
  split_ifs
  · rfl
  · rw [map_zero]

/-- The image of a series with permuted strands. -/
private theorem map_toStrands_relabel {n : ℕ} (π : Equiv.Perm (Fin n))
    (x : GradedCompletion (gradedPart ℂ n)) :
    GradedCompletion.map (toStrands n) (toStrands_mem n) (relabel ℂ π x) =
      π • GradedCompletion.map (toStrands n) (toStrands_mem n) x := by
  refine GradedCompletion.ext fun d => ?_
  rw [GradedCompletion.component_map, CompletedHorizontalAlgebra.component_smul,
    GradedCompletion.component_map, relabel, GradedCompletion.component_map, toStrands_permute]

/-- The homomorphism from the pairs of a series and a permutation to the crossed product. -/
private noncomputable def toCrossed (n : ℕ) :
    (GradedCompletion (gradedPart ℂ n))ˣ ⋊[relabelUnits ℂ n] Equiv.Perm (Fin n) →*
      SkewMonoidAlgebra (CompletedHorizontalAlgebra ℂ (Fin n)) (Equiv.Perm (Fin n)) where
  toFun p := SkewMonoidAlgebra.single p.right
    (GradedCompletion.map (toStrands n) (toStrands_mem n) p.left.val)
  map_one' := by
    rw [SemidirectProduct.one_left, SemidirectProduct.one_right, Units.val_one, map_one]
    rfl
  map_mul' p q := by
    rw [SkewMonoidAlgebra.single_mul_single, SemidirectProduct.mul_right,
      SemidirectProduct.mul_left, Units.val_mul, map_mul]
    congr 2
    exact map_toStrands_relabel _ _

/-- The image of the element of a crossing. -/
private theorem toCrossed_crossing (n : ℕ) (i : Fin (n - 1)) :
    GradedCompletion.map (toStrands n) (toStrands_mem n)
        (crossing Associator.isDrinfeldAssociator_one_rescale_phi n i).left.val =
      kohnoDrinfeldRep.gen n i := by
  obtain ⟨c, hc⟩ : ∃ c, c = chordSum ℂ (Finset.Iio (KohnoDrinfeld.left n i))
    {KohnoDrinfeld.left n i} := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = chordSum ℂ {KohnoDrinfeld.left n i} {KohnoDrinfeld.right n i} :=
    ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = value Associator.isDrinfeldAssociator_one_rescale_phi c t := ⟨_, rfl⟩
  have ht' : (⟨toStrands n t, toStrands_mem n 1 _ t.2⟩ :
      ChordAlgebra.horizontalPart ℂ (Fin n) 1) = KohnoDrinfeld.chord n i := by
    refine Subtype.ext ?_
    rw [ht, chordSum_singleton (KohnoDrinfeld.left_ne_right n i)]
    exact liftFamily_chord _ _ _ _ _ _ _
  have hc' : (⟨toStrands n c, toStrands_mem n 1 _ c.2⟩ :
      ChordAlgebra.horizontalPart ℂ (Fin n) 1) = KohnoDrinfeld.fan n i := by
    refine Subtype.ext ?_
    change toStrands n c = ChordAlgebra.chordSum ℂ (KohnoDrinfeld.left n i)
    rw [hc, coe_chordSum, map_sum, ChordAlgebra.chordSum,
      show Finset.univ.filter (· < KohnoDrinfeld.left n i) = Finset.Iio (KohnoDrinfeld.left n i) by
        ext; simp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_singleton, coe_pairChord (Finset.mem_Iio.mp hj).ne]
    exact liftFamily_chord _ _ _ _ _ _ _
  have h1 : GradedCompletion.map (toStrands n) (toStrands_mem n) P.val =
      KohnoDrinfeld.phiAt n i := by
    rw [hP, map_toStrands_value, hc', ht']
    rfl
  have h2 : GradedCompletion.map (toStrands n) (toStrands_mem n) P⁻¹.val =
      Ring.inverse (KohnoDrinfeld.phiAt n i) := by
    rw [← h1]
    exact (Ring.inverse_unit (Units.map
      (GradedCompletion.map (toStrands n) (toStrands_mem n)).toMonoidHom P)).symm
  have h3 : (crossing Associator.isDrinfeldAssociator_one_rescale_phi n i).left.val =
      P⁻¹.val * (expHalf t).val * relabel ℂ (adjSwap n i) P.val := by
    rw [hP, hc, ht, crossing, associatorUnit_cab _ (by omega) (by omega),
      blockBraiding_pair (by omega) (by omega)]
    rfl
  rw [h3, map_mul, map_mul, h2, map_toStrands_expHalf, ht', map_toStrands_relabel, h1]
  rfl

/-- For the Knizhnik–Zamolodchikov associator, with both variables divided by `2πi`, the
representation is the Kohno–Drinfeld representation: the image of a braid under the latter is the
pair of the first component of its image under the former, read in the classes of chord diagrams,
and the permutation of the braid. -/
theorem exists_kohnoDrinfeldRep_eq (n : ℕ) :
    ∃ (f : HorizontalAlgebra ℂ n →ₐ[ℂ] ChordAlgebra ℂ (Fin n))
      (hf : ∀ d, ∀ a ∈ gradedPart ℂ n d, f a ∈ ChordAlgebra.horizontalPart ℂ (Fin n) d),
      (∀ (i j : Fin n) (h : i ≠ j),
        f (chord ℂ i j h) = ChordAlgebra.of ℂ (Fin n) (Diagram.chord i j)) ∧
      ∀ β : BraidGroup n, kohnoDrinfeldRep n β = SkewMonoidAlgebra.single (toPerm n β)
        (GradedCompletion.map f hf
          (representation Associator.isDrinfeldAssociator_one_rescale_phi n β).left.val) := by
  refine ⟨toStrands n, toStrands_mem n, fun i j h => liftFamily_chord _ _ _ _ i j h, fun β => ?_⟩
  have key : (toCrossed n).comp
      (representation Associator.isDrinfeldAssociator_one_rescale_phi n) = kohnoDrinfeldRep n := by
    have h : ((toCrossed n).comp (representation
        Associator.isDrinfeldAssociator_one_rescale_phi n)).toHomUnits =
          (kohnoDrinfeldRep n).toHomUnits := by
      refine hom_ext fun i => Units.ext ?_
      rw [MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, representation,
        lift_σ, kohnoDrinfeldRep, liftMonoid_σ, ← toCrossed_crossing]
      rfl
    exact MonoidHom.ext fun β => congrArg Units.val (DFunLike.congr_fun h β)
  rw [← key, ← representation_right Associator.isDrinfeldAssociator_one_rescale_phi β]
  rfl

end KnizhnikZamolodchikov

end Published2.AssociatorBraidSanity
