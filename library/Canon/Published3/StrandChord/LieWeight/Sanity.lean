/-
Tests for the weight system of a Lie algebra on chord diagrams on strands.
-/
import Canon.ChordDiagram.LieWeightSystem.Sanity
import Canon.Lemmas.Links3.StrandChord.LieWeight
import Canon.Lemmas.StrandChord.ClosureChords
import Canon.Published3.StrandChord.LieWeight

/-!
# Tests for `Canon.Published3.StrandChord.LieWeight`

* `chord_eq_tprod`: a chord between two strands goes to the Casimir tensor of the form.
* `trace_eq_lieWeightSystem`: for one strand, the trace in a representation is the weight system of
  the closed diagram on a circle.
* `crossed`: for a three-dimensional Lie algebra with the brackets of `so₃`, times a number `t`, two
  crossed chords on a strand go to `c² + t² c`, where `c` is the value of one chord.
-/

noncomputable section

namespace Published3.StrandLieWeightSanity

open StrandChord
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}

/-- A chord between two different strands goes to the Casimir tensor on these strands. -/
theorem chord_eq_tprod {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    strandLieWeight B hB b hb ι (ChordAlgebra.of K ι (Diagram.chord i j)) =
      ∑ k, ⨂ₜ[K] x : ι, if x = i ∨ x = j then UniversalEnvelopingAlgebra.ι K (b k) else 1 := by
  rw [strandLieWeight_chord]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.tprod_mul_tprod]
  refine congrArg _ (funext fun x => ?_)
  rw [Pi.mul_apply, MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_apply,
    Pi.mulSingle_apply]
  by_cases h1 : x = i
  · simp [h1, hij]
  · by_cases h2 : x = j <;> simp [h1, h2, hij.symm]

/-- Two chords on one strand whose end points alternate. -/
def crossedDiagram : Diagram (Fin 1) :=
  Diagram.ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}

/-- The value at two crossed chords: the factors alternate like the end points. -/
theorem crossedDiagram_eq_sum {b : Module.Basis κ K L}
    {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0} :
    strandLieWeight B hB b hb (Fin 1) (ChordAlgebra.of K (Fin 1) crossedDiagram) =
      ∑ k, ∑ j, PiTensorProduct.singleAlgHom (0 : Fin 1) (UniversalEnvelopingAlgebra.ι K (b j) *
        UniversalEnvelopingAlgebra.ι K (b k) * UniversalEnvelopingAlgebra.ι K (b j) *
          UniversalEnvelopingAlgebra.ι K (b k)) := by
  have hv : Raw.IsValid ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) := by
    decide
  have hn : ∀ p ∈ Raw.points ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))),
      p.2 < 4 := by decide
  have hv' : Raw.IsValid (insert s((0, 1), (0, 3)) ∅ : Finset (Sym2 (Fin 1 × ℕ))) := by decide
  rw [strandLieWeight_of, strandLieWeight.value_eq_stateSum, crossedDiagram,
    strandLieWeight.stateSum_ofRaw _ hv (n := fun _ => 4) hn,
    strandLieWeight.stateSum_insert _ hv (by decide)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← insert_empty_eq, strandLieWeight.stateSum_insert _ hv' (Finset.notMem_empty _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [strandLieWeight.stateSum_empty, strandLieWeight.word, PiTensorProduct.singleAlgHom_apply]
  refine congrArg _ (funext fun x => ?_)
  obtain rfl := Subsingleton.elim x 0
  simp [strandLieWeight.put, List.range_succ, mul_assoc]

/-- The identity behind `crossed`, for three elements of an algebra. -/
theorem sum_alternating {A : Type*} [Ring A] [Algebra K A] {y : Fin 3 → A} {t : K}
    (h01 : y 0 * y 1 - y 1 * y 0 = t • y 2) (h12 : y 1 * y 2 - y 2 * y 1 = t • y 0)
    (h20 : y 2 * y 0 - y 0 * y 2 = t • y 1) :
    ∑ k, ∑ j, y j * y k * y j * y k = (∑ k, y k * y k) ^ 2 + t ^ 2 • ∑ k, y k * y k := by
  have h : (∑ k, ∑ j, y j * y k * y j * y k) - (∑ k, y k * y k) ^ 2 =
      y 1 * (y 0 * y 1 - y 1 * y 0) * y 0 - y 0 * (y 0 * y 1 - y 1 * y 0) * y 1 +
        (y 2 * (y 1 * y 2 - y 2 * y 1) * y 1 - y 1 * (y 1 * y 2 - y 2 * y 1) * y 2) +
        (y 0 * (y 2 * y 0 - y 0 * y 2) * y 2 - y 2 * (y 2 * y 0 - y 0 * y 2) * y 0) := by
    simp only [Fin.sum_univ_three]
    noncomm_ring
  have h' : y 1 * y 2 * y 0 - y 0 * y 2 * y 1 + (y 2 * y 0 * y 1 - y 1 * y 0 * y 2) +
      (y 0 * y 1 * y 2 - y 2 * y 1 * y 0) =
        (y 1 * y 2 - y 2 * y 1) * y 0 + (y 2 * y 0 - y 0 * y 2) * y 1 +
          (y 0 * y 1 - y 1 * y 0) * y 2 := by
    noncomm_ring
  rw [← sub_eq_iff_eq_add', h, h01, h12, h20, Fin.sum_univ_three]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [h01, h12, h20] at h'
  rw [← smul_sub, ← smul_sub, ← smul_sub, ← smul_add, ← smul_add, h']
  simp only [smul_mul_assoc, smul_add, smul_smul, pow_two]

/-- In a Lie algebra with an orthonormal basis whose brackets are those of `so₃` times `t`, two
crossed chords on one strand go to `c² + t² c`, where `c` is the value of a single chord. For `sl₂`
with the trace form, where `t² = -2`, this is `c (c - 2)`. -/
theorem crossed {b : Module.Basis (Fin 3) K L}
    {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0} {t : K} (h01 : ⁅b 0, b 1⁆ = t • b 2)
    (h12 : ⁅b 1, b 2⁆ = t • b 0) (h20 : ⁅b 2, b 0⁆ = t • b 1) :
    strandLieWeight B hB b hb (Fin 1) (ChordAlgebra.of K (Fin 1) crossedDiagram) =
      strandLieWeight B hB b hb (Fin 1) (ChordAlgebra.of K (Fin 1) (Diagram.chord 0 0)) ^ 2 +
        t ^ 2 • strandLieWeight B hB b hb (Fin 1)
          (ChordAlgebra.of K (Fin 1) (Diagram.chord 0 0)) := by
  have hlie : ∀ {i j k : Fin 3}, ⁅b i, b j⁆ = t • b k →
      UniversalEnvelopingAlgebra.ι K (b i) * UniversalEnvelopingAlgebra.ι K (b j) -
        UniversalEnvelopingAlgebra.ι K (b j) * UniversalEnvelopingAlgebra.ι K (b i) =
          t • UniversalEnvelopingAlgebra.ι K (b k) := fun h => by
    rw [← Ring.lie_def, ← LieHom.map_lie, h, map_smul]
  rw [crossedDiagram_eq_sum, strandLieWeight_chord]
  simp only [← map_mul, ← map_sum]
  rw [← map_pow, ← map_smul, ← map_add]
  exact congrArg _ (sum_alternating (hlie h01) (hlie h12) (hlie h20))

/-- For one strand, the trace in a representation is the value of the weight system on circles at
the diagram that arises when the strand is closed. -/
theorem trace_eq_lieWeightSystem {b : Module.Basis κ K L}
    {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0} {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) (x : ChordAlgebra K (Fin 1)) :
    LinearMap.trace K V (UniversalEnvelopingAlgebra.lift K ρ
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1) (strandLieWeight B hB b hb (Fin 1) x))) =
      ChordDiagram.lieWeightSystem B hB b hb ρ 1 (ChordAlgebra.closure K [0] x) := by
  suffices h : LinearMap.trace K V ∘ₗ (UniversalEnvelopingAlgebra.lift K ρ).toLinearMap ∘ₗ
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap ∘ₗ
        (strandLieWeight B hB b hb (Fin 1)).toLinearMap =
      ChordDiagram.lieWeightSystem B hB b hb ρ 1 ∘ₗ ChordAlgebra.closure K [0] from
    LinearMap.congr_fun h x
  refine LinearMap.ext_on_range (ChordAlgebra.span_range_of K) fun D => ?_
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by simp [Subsingleton.elim s 0]
  have hcircle : ChordDiagram.lieWeightSystem B hB b hb ρ 1
      (ChordAlgebra.closure K [0] (ChordAlgebra.of K (Fin 1) D)) =
        ChordDiagram.lieStateSum b ρ fun _ : Fin 1 => D.closureWord [0] := by
    rw [ChordAlgebra.closure_of K ho]
    change Finsupp.linearCombination K (ChordDiagram.OnCircles.lift
      (ChordDiagram.lieStateSum (m := 1) b ρ)) (Finsupp.single _ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    exact ChordDiagram.OnCircles.lift_mk _
      (fun u r _ => ChordDiagram.lieStateSum_rotate _ ρ u r)
      (fun u f _ hf => ChordDiagram.lieStateSum_map _ ρ u f hf) _
  have hstrand : LinearMap.trace K V (UniversalEnvelopingAlgebra.lift K ρ
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1) (strandLieWeight.value b D))) =
        ∑ σ : D.chords → κ, LinearMap.trace K V (((List.range (D.count 0)).reverse.map fun h =>
          strandLieWeight.label (fun k => ρ (b k)) D.chords σ 1 (0, h)).prod) := by
    rw [strandLieWeight.value_eq_stateSum, strandLieWeight.stateSum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [strandLieWeight.word, PiTensorProduct.subsingletonEquiv_apply_tprod, map_list_prod,
      List.map_map]
    congr 2
    refine List.map_congr_left fun h _ => ?_
    rw [Function.comp_apply, strandLieWeight.label, strandLieWeight.label]
    split_ifs
    · exact UniversalEnvelopingAlgebra.lift_ι_apply K ρ _
    · exact map_one _
  change LinearMap.trace K V (UniversalEnvelopingAlgebra.lift K ρ
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1) (strandLieWeight B hB b hb (Fin 1)
      (ChordAlgebra.of K (Fin 1) D)))) = ChordDiagram.lieWeightSystem B hB b hb ρ 1
        (ChordAlgebra.closure K [0] (ChordAlgebra.of K (Fin 1) D))
  rw [strandLieWeight_of, hstrand, hcircle]
  set W := D.strandLetters 0 with hW
  have hat : ∀ (c : D.chords) h, ((0 : Fin 1), h) ∈ c.1 →
      ChordDiagram.chordsAt D.chords ((0 : Fin 1), h) = {c.1} := by
    intro c h hc
    ext d
    simp only [ChordDiagram.chordsAt, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hd => D.isValid_chords.eq_of_mem hd.1 c.2 hd.2 hc, fun hd => hd ▸ ⟨c.2, hc⟩⟩
  have hend : ∀ c : D.chords, ∃ h < D.count 0, ((0 : Fin 1), h) ∈ c.1 := by
    intro c
    have h1 := Sym2.out_fst_mem c.1
    have h2 : c.1.out.1 = ((0 : Fin 1), c.1.out.1.2) := Prod.ext (Subsingleton.elim _ _) rfl
    rw [h2] at h1
    exact ⟨_, (D.mem_points_iff 0 _).1 (Raw.mem_points.2 ⟨_, c.2, h1⟩), h1⟩
  have hmem : ∀ c : D.chords, {c.1} ∈ W := by
    intro c
    obtain ⟨h, hh, hc⟩ := hend c
    rw [hW, Diagram.strandLetters, List.mem_map]
    exact ⟨h, by simpa using hh, hat c h hc⟩
  have hword : D.closureWord [0] = (List.range (D.count 0)).reverse.map fun h =>
      W.idxOf (ChordDiagram.chordsAt D.chords ((0 : Fin 1), h)) := by
    rw [Diagram.closureWord_eq_firstPlaces ho (List.nodup_singleton 0)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ChordDiagram.firstPlaces]
    rw [← hW]
    conv_lhs => rw [hW, Diagram.strandLetters, List.map_map]
    rfl
  set w : Fin 1 → List ℕ := fun _ => D.closureWord [0] with hw
  have hflat : ∀ a, a ∈ (ChordDiagram.flat w).toFinset ↔ ∃ c : D.chords, W.idxOf {c.1} = a := by
    intro a
    rw [List.mem_toFinset, ChordDiagram.mem_flat]
    simp only [hw, hword, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨-, h, hh, rfl⟩
      obtain ⟨c, hc, hch⟩ := Raw.mem_points.1 ((D.mem_points_iff 0 h).2 hh)
      exact ⟨⟨c, hc⟩, by rw [hat ⟨c, hc⟩ h hch]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨h, hh, hc⟩ := hend c
      exact ⟨0, h, hh, by rw [hat c h hc]⟩
  let e : D.chords ≃ (ChordDiagram.flat w).toFinset :=
    Equiv.ofBijective (fun c => ⟨W.idxOf {c.1}, (hflat _).2 ⟨c, rfl⟩⟩)
      ⟨fun c d h => Subtype.ext (Finset.singleton_injective
        ((List.idxOf_inj (hmem c)).1 (congrArg Subtype.val h))), fun a =>
          let ⟨c, hc⟩ := (hflat a.1).1 a.2
          ⟨c, Subtype.ext hc⟩⟩
  rw [ChordDiagram.lieStateSum_eq b ρ w rfl]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl κ)) _ _ fun σ => ?_
  rw [ChordDiagram.traceProd, Fin.prod_univ_one, ChordDiagram.stateOps, show w 0 = _ from hword,
    List.map_map]
  congr 2
  refine List.map_congr_left fun h hh => ?_
  rw [List.mem_reverse, List.mem_range] at hh
  obtain ⟨c, hc, hch⟩ := Raw.mem_points.1 ((D.mem_points_iff 0 h).2 hh)
  have h1 : W.idxOf (ChordDiagram.chordsAt D.chords ((0 : Fin 1), h)) = (e ⟨c, hc⟩).1 := by
    rw [hat ⟨c, hc⟩ h hch]
    rfl
  rw [strandLieWeight.label_eq D.isValid_chords hc hch, Function.comp_apply, h1,
    dif_pos (e ⟨c, hc⟩).2]
  simp

section SlTwo

open Complex LieAlgebra.SpecialLinear ChordDiagram.LieWeightSystemSanity

/-- **The source's case:** for `sl₂` with its Killing form two crossed chords on a strand go to
`c² - c / 2`, where `c` is the value of a single chord, the Casimir element. -/
theorem slTwo_crossed :
    strandLieWeight (killingForm ℂ (sl (Fin 2) ℂ)) (LieModule.traceForm_lieInvariant ℂ _ _)
        slTwoBasis killingForm_slTwoBasis (Fin 1) (ChordAlgebra.of ℂ (Fin 1) crossedDiagram) =
      strandLieWeight (killingForm ℂ (sl (Fin 2) ℂ)) (LieModule.traceForm_lieInvariant ℂ _ _)
          slTwoBasis killingForm_slTwoBasis (Fin 1)
          (ChordAlgebra.of ℂ (Fin 1) (Diagram.chord 0 0)) ^ 2 -
        (2 : ℂ)⁻¹ • strandLieWeight (killingForm ℂ (sl (Fin 2) ℂ))
          (LieModule.traceForm_lieInvariant ℂ _ _) slTwoBasis killingForm_slTwoBasis (Fin 1)
          (ChordAlgebra.of ℂ (Fin 1) (Diagram.chord 0 0)) := by
  have hbr : ∀ {i j k : Fin 3}, (slTwoBasis i).val * (slTwoBasis j).val -
      (slTwoBasis j).val * (slTwoBasis i).val = (I * rootEight / 4) • (slTwoBasis k).val →
        ⁅slTwoBasis i, slTwoBasis j⁆ = (I * rootEight / 4) • slTwoBasis k := fun h =>
    Subtype.ext h
  have h8 : rootEight ≠ 0 := rootEight_ne_zero
  have h8' : rootEight ^ 2 = 8 := (pow_two _).trans rootEight_mul_self
  rw [crossed (t := I * rootEight / 4) (hbr ?_) (hbr ?_) (hbr ?_), sub_eq_add_neg, ← neg_smul]
  · congr 2
    rw [div_pow, mul_pow, h8', I_sq]
    norm_num
  all_goals
    rw [slTwoBasis_val, slTwoBasis_val, slTwoBasis_val]
    ext a c
    fin_cases a <;> fin_cases c <;> simp <;> field_simp <;> ring_nf <;> simp [h8', I_sq]

end SlTwo

end Published3.StrandLieWeightSanity

end
