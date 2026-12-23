import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.SimpleModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.Even

/-!
# Low degrees in the simple module of a dominant weight

The kernel of `y ↦ y v` from the half to the simple module of a dominant weight `l` with highest
weight vector `v` meets no degree `η` with `η i ≤ l i` for every `i`: in those degrees the weight
spaces of the module are those of the Verma module, and the monomials in the root vectors of a word
give bases of them.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V] {l : I → ℤ}

/-- Over the root lattice the image of the half in the `F i` is `negHom`. -/
lemma negImage_rootLattice : negImage D.rootLattice q = negHom D q :=
  Pos.hom_ext fun i => by simp

/-- Over the root lattice the image of the half in the `E i` is `posHom`. -/
lemma posImage_rootLattice : posImage D.rootLattice q = posHom D q :=
  Pos.hom_ext fun i => by simp

/-- The singular submodule consists of combinations of left multiples of the `θ_i ^ (l_i + 1)`. -/
lemma singularSubmodule_le_iSup (hl : D.weightLattice.IsDominant l)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {x : Verma D q l} (hx : x ∈ singularSubmodule D q l) :
    (Verma.mk D q l).symm x ∈
      ⨆ i, LinearMap.range (LinearMap.mulRight k (theta D q i ^ ((l i).toNat + 1))) := by
  have hle : singularSubmodule D q l ≤
      ⨆ i, LinearMap.range (Verma.desc (singularVector_spec hl hq i).1
        (singularVector_spec hl hq i).2) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i ⟨Verma.mk D q _ 1, by simp [Verma.desc_mk]⟩
  refine Submodule.iSup_induction _ (motive := fun z => (Verma.mk D q l).symm z ∈ _) (hle hx)
    ?_ (by simp) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
  rintro i _ ⟨z, rfl⟩
  obtain ⟨y, rfl⟩ := (Verma.mk D q _).surjective z
  rw [Verma.desc_mk, singularVector, Verma.negHom_smul, LinearEquiv.symm_apply_apply]
  exact Submodule.mem_iSup_of_mem i ⟨y, rfl⟩

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq

/-- The singular submodule has no component in a degree `η` with `η i ≤ l i` for all `i`. -/
lemma degreeProj_eq_zero_of_mem_singularSubmodule (hl : D.weightLattice.IsDominant l)
    {x : Verma D q l} (hx : x ∈ singularSubmodule D q l) {η : I →₀ ℤ} (hη : ∀ i, η i ≤ l i) :
    Pos.degreeProj D q η ((Verma.mk D q l).symm x) = 0 := by
  refine Submodule.iSup_induction _ (motive := fun z => Pos.degreeProj D q η z = 0)
    (singularSubmodule_le_iSup hl hq hx) ?_ (map_zero _)
    fun a b ha hb => by rw [map_add, ha, hb, add_zero]
  rintro i _ ⟨y, rfl⟩
  rw [LinearMap.mulRight_apply,
    Pos.degreeProj_mul (pow_mem_degreePart (Pos.theta_mem_degreePart i) _)]
  have h := Pos.degreeProj_mem (η - ((l i).toNat + 1) • single i (1 : ℤ)) y
  rw [Pos.degreePart_eq_bot, Submodule.mem_bot] at h
  · rw [h, zero_mul]
  · intro h0
    have h1 := h0 i
    have h2 := hη i
    simp only [coe_sub, Pi.sub_apply, Finsupp.smul_apply, single_eq_same, coe_zero,
      Pi.zero_apply, nsmul_eq_mul, mul_one] at h1
    have := hl i
    omega

variable (hD : D.IsFiniteType) {v : V} {w : List I}

include hD

section Simple

variable [FiniteDimensional k V] [IsSimpleModule (QuantumGroup D.rootLattice q) V]
  (hv : IsHighestWeightVector D q V l v)

include hv

/-- An element of the half that kills the highest weight vector of a simple module has no component
in a degree `η` with `η i ≤ l i` for all `i`. -/
lemma degreeProj_eq_zero_of_negHom_smul_eq_zero {y : Pos D q} (hy : negHom D q y • v = 0)
    {η : I →₀ ℤ} (hη : ∀ i, η i ≤ l i) : Pos.degreeProj D q η y = 0 := by
  have hl := isDominant_of_singular hq hv
  obtain ⟨e⟩ := nonempty_equiv_dominantModule hq hD hv
  obtain ⟨hg, hgE, hgen⟩ := generator_spec (D := D) (q := q) (l := l)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (mem_span_of_mem_weightSpace hg hgE hgen hD hq
    (smul_mem_weightSpace_map e.toLinearMap hv.2.1))
  have hc0 : c ≠ 0 := fun h => hv.1 (e.injective (by
    rw [map_zero]; simpa [h] using hc.symm))
  have h := congrArg e hy
  rw [map_smul, map_zero, show e v = c • (singularSubmodule D q l).mkQ (Verma.mk D q l 1) from
    hc.symm, smul_comm, smul_eq_zero, or_iff_right hc0, ← map_smul, Verma.negHom_smul, mul_one,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  simpa using degreeProj_eq_zero_of_mem_singularSubmodule hq hl h hη

/-- Independent elements of the half, each in a degree below `l`, stay independent on the highest
weight vector. -/
theorem linearIndependent_negHom_smul {ι : Type*} {u : ι → Pos D q} {deg : ι → I →₀ ℤ}
    (hu : LinearIndependent k u) (hdeg : ∀ t, u t ∈ Pos.degreePart D q (deg t))
    (hle : ∀ t i, deg t i ≤ l i) : LinearIndependent k fun t => negHom D q (u t) • v := by
  rw [linearIndependent_iff'] at hu ⊢
  intro s c hc
  refine hu s c ?_
  set y := ∑ t ∈ s, c t • u t with hydef
  have hy : negHom D q y • v = 0 := by
    rw [hydef, map_sum, Finset.sum_smul]
    simpa [smul_assoc] using hc
  obtain ⟨T, hT⟩ := Pos.exists_sum_degreeProj y
  rw [← hT]
  refine Finset.sum_eq_zero fun η _ => ?_
  by_cases hη : ∀ i, η i ≤ l i
  · exact degreeProj_eq_zero_of_negHom_smul_eq_zero hq hD hv hy hη
  · rw [hydef, map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [map_smul, Pos.degreeProj_of_mem_ne (hdeg t) fun e => hη fun i => by
      rw [← e]; exact hle t i, smul_zero]

/-- The monomials in the root vectors in the `F i` of degree below `l` are independent on the
highest weight vector. -/
theorem linearIndependent_pbwF_smul (hw : D.IsReducedWord w) :
    LinearIndependent k fun m : {m : Fin w.length → ℕ //
        ∀ i, (∑ r, m r • D.wordRoot w r) i ≤ l i} =>
      pbwF D.rootLattice q w m.1 • v := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw
  exact (linearIndependent_and_span_smul
    (linearIndependent_negHom_smul hq hD hv
      (B.linearIndependent_decreasing.comp _ Subtype.val_injective)
      (fun m => decreasingMonomial_mem_degreePart B.mem_degree m.1) fun m => m.2)
    fun m => by
      obtain ⟨c, hc, e⟩ := exists_pbwF_eq_smul (R := D.rootLattice) hq B hD hw m.1
      exact ⟨c, hc, by rw [e, negImage_rootLattice, smul_assoc]; rfl⟩).1

/-- The monomials in the divided powers of the root vectors in the `F i` of degree below `l` are
independent on the highest weight vector. -/
theorem linearIndependent_pbwDividedF_smul (hw : D.IsReducedWord w) :
    LinearIndependent k fun m : {m : Fin w.length → ℕ //
        ∀ i, (∑ r, m r • D.wordRoot w r) i ≤ l i} =>
      pbwDividedF D.rootLattice q w m.1 • v := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw
  exact (linearIndependent_and_span_smul
    (linearIndependent_negHom_smul hq hD hv
      (B.linearIndependent_decreasing.comp _ Subtype.val_injective)
      (fun m => decreasingMonomial_mem_degreePart B.mem_degree m.1) fun m => m.2)
    fun m => by
      obtain ⟨c, hc, e⟩ := exists_pbwDividedF_eq_smul (R := D.rootLattice) hq B hD hw m.1
      exact ⟨c, hc, by rw [e, negImage_rootLattice, smul_assoc]; rfl⟩).1

/-- The exchanged monomials in the root vectors in the `E i` of degree below `l` are independent on
the highest weight vector. -/
theorem linearIndependent_flipHom_pbwE_smul (hw : D.IsReducedWord w) :
    LinearIndependent k fun m : {m : Fin w.length → ℕ //
        ∀ i, (∑ r, m r • D.wordRoot w r) i ≤ l i} =>
      flipHom D.rootLattice q (pbwE D.rootLattice q w m.1) • v := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw
  have e : ∀ m, flipHom D.rootLattice q (pbwE D.rootLattice q w m) =
      negHom D q (increasingMonomial B.vec m) := fun m => by
    rw [pbwE_eq B, posImage_rootLattice, flipHom_posHom]
  simp only [e]
  exact linearIndependent_negHom_smul hq hD hv
    (B.linearIndependent_increasing.comp _ Subtype.val_injective)
    (fun m => increasingMonomial_mem_degreePart B.mem_degree m.1) fun m => m.2

/-- The exchanged monomials in the divided powers of the root vectors in the `E i` of degree below
`l` are independent on the highest weight vector. -/
theorem linearIndependent_flipHom_pbwDividedE_smul (hw : D.IsReducedWord w) :
    LinearIndependent k fun m : {m : Fin w.length → ℕ //
        ∀ i, (∑ r, m r • D.wordRoot w r) i ≤ l i} =>
      flipHom D.rootLattice q (pbwDividedE D.rootLattice q w m.1) • v := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw
  exact (linearIndependent_and_span_smul
    (linearIndependent_negHom_smul hq hD hv
      (B.linearIndependent_decreasing.comp _ Subtype.val_injective)
      (fun m => decreasingMonomial_mem_degreePart B.mem_degree m.1) fun m => m.2)
    fun m => by
      obtain ⟨c, hc, e⟩ := exists_pbwDividedE_eq_smul (R := D.rootLattice) hq B m.1
      exact ⟨c, hc, by rw [e, posImage_rootLattice, map_smul, flipHom_posHom, smul_assoc]; rfl⟩).1

end Simple

section Generated

variable (hv : v ∈ weightSpace D q V l)
  (hE : ∀ i, (E i : QuantumGroup D.rootLattice q) • v = 0)
  (hgen : Submodule.span (QuantumGroup D.rootLattice q) {v} = ⊤)

include hv hE hgen

/-- The monomials of degree `η` in the root vectors of a word of the longest element span the
weight space `l - η` of a module generated by its highest weight vector. -/
theorem span_pbwF_smul_eq_weightSpace (hw : D.IsLongestWord w) (η : I →₀ ℤ) :
    Submodule.span k (Set.range fun m : {m : Fin w.length → ℕ //
        ∑ r, m r • D.wordRoot w r = η} => pbwF D.rootLattice q w m.1 • v) =
      weightSpace D q V (l - D.weightLattice.rootHom η) := by
  obtain ⟨B⟩ := nonempty_wordBasis hq hD hw.1
  have hdeg := fun m => decreasingMonomial_mem_degreePart B.mem_degree m
  have hmon : ∀ m, ∃ c : k, c ≠ 0 ∧ pbwF D.rootLattice q w m • v =
      c • negHom D q (decreasingMonomial B.vec m) • v := fun m => by
    obtain ⟨c, hc, e⟩ := exists_pbwF_eq_smul (R := D.rootLattice) hq B hD hw.1 m
    exact ⟨c, hc, by rw [e, negImage_rootLattice, smul_assoc]⟩
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨⟨m, rfl⟩, rfl⟩
    obtain ⟨c, -, e⟩ := hmon m
    dsimp only
    rw [e]
    exact Submodule.smul_mem _ c (negHom_smul_mem_weightSpace hv (hdeg m))
  · obtain ⟨y, hy, rfl⟩ := exists_negHom_smul hv hE hgen hD hq hx
    have hy' : y ∈ Submodule.span k (Set.range (decreasingMonomial B.vec)) := by
      rw [span_decreasing_eq_top B (B.adjoin_eq_top hD hw)]; trivial
    rw [← Pos.degreeProj_of_mem hy]
    clear hy hx
    induction hy' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, rfl⟩ := hz
      by_cases h : ∑ r, m r • D.wordRoot w r = η
      · rw [Pos.degreeProj_of_mem (h ▸ hdeg m)]
        obtain ⟨c, hc, e⟩ := hmon m
        have := Submodule.smul_mem _ c⁻¹ (Submodule.subset_span (R := k) (s := Set.range
          fun m : {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} =>
            pbwF D.rootLattice q w m.1 • v) ⟨⟨m, h⟩, rfl⟩)
        dsimp only at this
        rwa [e, inv_smul_smul₀ hc] at this
      · simp [Pos.degreeProj_of_mem_ne (hdeg m) h]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, add_smul]; exact add_mem ha hb
    | smul c a _ ha => rw [map_smul, map_smul, smul_assoc]; exact Submodule.smul_mem _ c ha

end Generated

/-- In a degree below `l` the monomials in the root vectors of a word of the longest element form a
basis of the weight space of the simple module of highest weight `l`. -/
theorem linearIndependent_and_span_pbwF_smul [FiniteDimensional k V]
    [IsSimpleModule (QuantumGroup D.rootLattice q) V] (hv : IsHighestWeightVector D q V l v)
    (hw : D.IsLongestWord w) {η : I →₀ ℤ} (hη : ∀ i, η i ≤ l i) :
    (LinearIndependent k fun m : {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} =>
        pbwF D.rootLattice q w m.1 • v) ∧
      Submodule.span k (Set.range fun m : {m : Fin w.length → ℕ //
          ∑ r, m r • D.wordRoot w r = η} => pbwF D.rootLattice q w m.1 • v) =
        weightSpace D q V (l - D.weightLattice.rootHom η) :=
  ⟨by
    let f : {m : Fin w.length → ℕ // ∑ r, m r • D.wordRoot w r = η} →
        {m : Fin w.length → ℕ // ∀ i, (∑ r, m r • D.wordRoot w r) i ≤ l i} :=
      fun m => ⟨m.1, fun i => by rw [m.2]; exact hη i⟩
    have hf : Function.Injective f := fun a b h => Subtype.ext (Subtype.mk.inj h)
    exact (linearIndependent_pbwF_smul hq hD hv hw.1).comp f hf,
    span_pbwF_smul_eq_weightSpace hq hD hv.2.1 hv.2.2
      (IsSimpleModule.span_singleton_eq_top _ hv.1) hw η⟩

end Canon.QuantumGroup

end
